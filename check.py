"""Build and audit OddZeta v3.0.0 with an existing, read-only Mathlib build.

Example: python -B check.py --jobs 4 OddZeta
         python -B check.py OddZeta.V3.Example
         python -B check.py --audit
The normal Lake build remains available for an independent checkout.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
LIB = ROOT / '.lake/build/lib/lean'
ML = Path(os.getenv('ODDZETA_MATHLIB', 'D:/Lean4/mathlib')).resolve()
REVISION = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
LOG = ROOT / 'Reports'
IMP = re.compile(r'^(?:public\s+)?import\s+(?:all\s+)?(OddZeta(?:\.[\w]+)*)', re.M)
FATAL = re.compile(rb'(?im)(?:^|\s)(?:PANIC at\b|uncaught exception\b|error:|warning:)')


def clean_output(data, *, import_only=False):
    """Fail closed on compiler panics even when Lean returns zero (v3.0.0)."""
    return (import_only or bool(data.strip())) and FATAL.search(data) is None


def setup():
    os.chdir(ROOT)
    rev = subprocess.check_output(['git', '-C', str(ML), 'rev-parse', 'HEAD'], text=True).strip()
    if rev != REVISION:
        raise ValueError(f'Mathlib revision {rev} does not match {REVISION}')
    paths = [LIB, ML / '.lake/build/lib/lean']
    for p in sorted((ML / '.lake/packages').iterdir()):
        q = p / '.lake/build/lib/lean'
        if q.is_dir():
            paths.append(q)
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str, paths))
    os.environ['LEAN_NUM_THREADS'] = os.getenv('ODDZETA_THREADS', '2')
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    if not version.startswith('Lean (version 4.36.0,'):
        raise ValueError(version)
    print(version, 'Mathlib', rev[:12], flush=True)
    LOG.mkdir(exist_ok=True)


def relative(mod, ext):
    return Path(*mod.split('.')).with_suffix(ext)


def build(mod, fingerprint, fresh):
    src = relative(mod, '.lean')
    target = LIB / relative(mod, '.olean')
    target.parent.mkdir(exist_ok=True, parents=True)
    stamp = target.with_suffix('.checked')
    log = LOG / ('lint-' + mod + '.txt')
    if (not fresh and target.exists() and log.exists() and stamp.exists()
            and stamp.read_text().strip() == fingerprint
            and clean_output(log.read_bytes(), import_only=mod == 'OddZeta')):
        return 'reuse'
    stamp.write_text('')
    cmd = ['lean', '-DwarningAsError=true', '-o', str(target), str(src)]
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_bytes(p.stdout)
    if (p.returncode or not clean_output(p.stdout, import_only=mod == 'OddZeta')
            or not target.is_file()):
        print(p.stdout.decode('utf-8', 'replace')[:3400], flush=True)
        raise RuntimeError(mod + ' failed. See ' + str(log))
    stamp.write_text(fingerprint)
    return 'ok'


def main():
    args = argparse.ArgumentParser()
    args.add_argument('modules', nargs='*')
    args.add_argument('--jobs', type=int, default=2)
    args.add_argument('--fresh', action='store_true')
    args.add_argument('--audit', action='store_true')
    a = args.parse_args()
    setup()
    todo, hashes = {}, {}

    def add(m):
        if m in hashes:
            return hashes[m]
        src = relative(m, '.lean').read_bytes()
        ds = IMP.findall(src.decode('utf-8-sig'))
        dep = ''.join(add(n) for n in ds)
        hashes[m] = hashlib.sha256(src + (REVISION + dep).encode()).hexdigest()
        todo[m] = set(ds)
        return hashes[m]

    for m in a.modules or ['OddZeta']:
        add(m)
    if a.audit:
        add('OddZeta')
    running, done, errors = {}, set(), set()
    total = len(todo)
    start = time.monotonic()
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        while todo or running:
            for m in list(todo):
                if len(running) >= a.jobs:
                    break
                if todo[m] <= done:
                    running[ex.submit(build, m, hashes[m], a.fresh)] = m
                    del todo[m]
            if not running:
                break
            for job in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                m = running.pop(job)
                try:
                    result = job.result()
                except Exception as e:
                    errors.add(m)
                    print('ERROR', e, flush=True)
                else:
                    done.add(m)
                    if result == 'ok':
                        print(f'{len(done)}/{total} {m} {time.monotonic()-start:.1f}s', flush=True)
    print(f'{len(done)}/{total} compiled or up-to-date, {len(todo)} blocked, {len(errors)} failed', flush=True)
    if errors or todo:
        return 1
    if a.audit:
        if {str(f.with_suffix('')).replace(os.sep, '.') for f in Path('OddZeta').rglob('*.lean')} - done:
            raise RuntimeError('A module is missing from the aggregate import')
        p = subprocess.run(['lean', '-DwarningAsError=true', 'Audit.lean'],
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (LOG / 'audit.txt').write_bytes(p.stdout)
        print(p.stdout[:900].decode('utf-8', 'replace'), flush=True)
        if p.returncode or not clean_output(p.stdout):
            return p.returncode or 1
        (LOG / 'inputs.json').write_text(json.dumps(hashes, indent=2, sort_keys=True))
    return 0


if __name__ == '__main__':
    sys.exit(main())
