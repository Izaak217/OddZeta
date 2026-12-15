# OddZeta v2 verification record

15 December 2026 · Release v2 · Lean 4.36.0 · [Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

[Results by section](../PaperIndex.md) · [Printed statements](index-statements.txt) · [Module ledger](modules.tsv) · [Axiom report](lint-Audit.txt) · [Finite examples](Examples.md)

## Release identification

The Git tag `v2` identifies the formalization for the second version of the paper. The Lake package version is `2.0.0`. The 432 Lean files, compiler selection and all dependency pins match [the checked evaluation build](https://github.com/Izaak217/OddZeta/tree/v0.3.1) (0.3.1+eval.1) byte for byte. Of the 434 inputs, only the package version field in `lakefile.toml` changed. Earlier version numbers inside individual source comments record their history. The checks below were run on those same Lean sources. We compared their hashes and the archived reports again for v2.

## What passed

| Check | Result |
| --- | --- |
| Library | 430 of 430 modules compiled from the packaged sources |
| Local linting | 16 linters per module, zero reported errors |
| Aggregate import | `OddZeta.lean` imported all 430 modules |
| Declaration scan | 9,048 constants, including 7,407 theorem entries |
| Logical dependencies | Only `propext`, `Classical.choice` and `Quot.sound` were found |
| Selected endpoints | 98 type queries and 158 individual axiom queries in [Audit.lean](../Audit.lean) |
| Companion index | All 183 distinct linked names resolved in the compiled library |

Each module counts once, including those recompiled after the evaluation changes. The declaration totals include generated names, so they do not measure the number of mathematical results in the paper.

## Procedure

The first pass extracted 434 inputs to a new directory without project build artifacts. These comprised the 430 library modules, the root import file, the audit file, `lakefile.toml` and `lean-toolchain`. The implementation used the [recorded compiler](lean-version.txt) and the prebuilt installation of the pinned Mathlib revision. We checked the revision and the tracked Mathlib source tree against Git. The Lean search path contained the new project directory, the Mathlib build directory and the build directories of its dependencies. The Mathlib build itself was reused.

The local run invoked Lean directly in dependency order. For each module it ran the equivalent of the first command below with `NAME` replaced by the module name. We then compiled the root import and ran the audit synchronously.

```sh
lean -j2 -DwarningAsError=true -o OddZeta/NAME.olean OddZeta/NAME.lean
lean -j2 -DwarningAsError=true -o OddZeta.olean OddZeta.lean
lean -j1 -DElab.async=false -DwarningAsError=true Audit.lean
```

### Verification of the evaluation build

Three source files changed after the first complete build. In `SearchEval` and `SearchMatrix` we added `@[macro_inline]` to the two coefficient caches. In `PhaseCumulants` we added a table of previous moments and a proof that [the compiled evaluator](../OddZeta/PhaseCumulants.lean#L139) equals the original function at every order. The library statements indexed in the paper were unchanged.

A separate directory held the evaluation build. We traced all direct and transitive project imports and recompiled the three changed modules and their 72 dependents. The other 355 modules have identical sources and build artifacts to the first complete build and import none of those 75 modules. We checked both build histories against the source digests and dependency order, compiled the root import again and reran the full audit. The 183 printed types and the 158 individual logical axiom reports agree with the first build. The counts above apply to the evaluation build.

### Reproduction

For reproduction using Lake and its environment, start with the instructions in the [README](../README.md#reproducing-the-checks). Each library module contains `#lint+ docBlameThm`. The ledger records the SHA-256 hashes of both the source and the corresponding text file in [the lint directory](lint/). The report for an individual module `OddZeta/NAME.lean` is named `lint/lint-NAME.txt`. [Congruences](lint/lint-Congruences.txt) also emits an informational suggestion about a tactic before its zero-error lint summary. The proof is checked by the kernel.

The audit traverses each declaration of every imported project module, rejects project axioms and unsafe declarations, and checks the logical axioms used by each proof. A separate pass imported `OddZeta` and ran `#check` on each distinct indexed name, in order of first appearance. The printed statements preserve Lean's output with blank lines between entries. The [examples](Examples.md) use separate Lean inputs with the same compiled library.

## Scope

Formal results with hypotheses establish implications. They do not supply the geometric data and fixed line test (G), the subspace theorem for curve periods (C), or the fixed-degree transcendence measure (W). In particular, the audit does not establish those inputs by counting logical axioms. See the [premise descriptions](../README.md#mathematical-premises) and the types in the statement file. The complete bit complexity analysis in Appendix A remains a paper proof. The Lean program was not benchmarked against that asymptotic bound.

## Integrity

The [manifest](../SHA256SUMS.txt) covers the package except itself. The SHA-256 of the manifest lines restricted to the 434 inputs is `15d4a90da2c9bebf0c2ad48c4f6c71840b9dc29edcedb61e13025dc72ecd005a`. To reproduce this value, keep the lines for the Lean sources, `lakefile.toml` and `lean-toolchain` in their printed order and hash their UTF-8 bytes with LF endings, including the final newline. No machine-specific path or compiled Lean artifact is required.
