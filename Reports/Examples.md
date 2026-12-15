# Reproducing the finite examples

Each code block is a separate Lean file, followed by its output with Lean 4.36.0. Run each from the package root after the build described in the [README](../README.md), for example with `lake env lean -j1 -DElab.async=false -DwarningAsError=true Example.lean`. The elements of a finite set can print in a different order. The examples check evaluations on small inputs. They give no estimate of the threshold for the asymptotic statements or the running time of the full search.

## One index for two coordinates

Take a block starting at $X=4$. Use one ordinary coordinate of order three and one polynomial coordinate of order seven at base two. The required parts supported on $S=\{2\}$ are $D=4$ for the index and $(1,2)$ for the rounded values. The graph requires the first rounded value to be coprime both to the index and to the second rounded value.

```lean
import OddZeta.RaysExecutable
open OddZeta OddZeta.Asym.Ray

def mixedPair : Fin 2 → Label :=
  ![.inr ⟨3, by decide, 1, rfl⟩, .inl (⟨2, by decide⟩, ⟨4, by decide⟩)]
def mixedEdges : Finset (Option (Fin 2) × Option (Fin 2)) :=
  {(none, some 0), (some 0, some 1)}
def mixedAt (P : ℕ) : ℕ :=
  Executable.choose mixedPair mixedEdges {⟨2, by decide⟩} 4 4 ![1,P]

#eval (Executable.values mixedPair 4 0, Executable.values mixedPair 4 1)
#eval (Executable.gridDen 4 1 4 2, OddZeta.SingleRow.center 7 2 4)
#eval (mixedAt 2, mixedAt 1)
```

```text
(168985188387859313 / 35145006019200000, 350560122358711824756811 / 231498188938076594688000)
(230539333248000000000, 88253338509000000000)
(4, 0)
```

Only $n=4$ in $[4,8)$ has the required part $D$. The trials round to $5$ and $2$. The two gcds are one and the corrected denominator divided by the height center equals $128/49$, between $1/4$ and $4$. Changing the second prescribed part to $1$ excludes this row. Zero is the selector's return value when its candidate set is empty. This checks the choice of a common row in a small example with a different ordinary order from the opening example in the paper.

## Ordinary selection, signed grid corrections and denominators

Here `k` denotes the order minus three and `A` is the base minus one. The ordinary calls first omit all restrictions, then ask for odd coprime integers. The grid calls compare three sets of parameters, including a single grid at composite base four. The signed grid multiplier matters at odd indices.

```lean
import OddZeta.RaysExecutable
open OddZeta OddZeta.Asym.Ray

#eval (Search.row 0 1 1, Search.row 4 2 2)
#eval [2, 3, 4].map fun X =>
  Executable.choose (fun _ : Unit => .inr ⟨3, by decide, 1, rfl⟩)
    ∅ ∅ X 1 (fun _ => 1)
#eval [2, 3, 4, 5, 6].map fun X =>
  Executable.choose (fun _ : Unit => .inr ⟨3, by decide, 1, rfl⟩)
    {(none, some ())} {⟨2, by decide⟩} X 1 (fun _ => 1)
#eval Executable.gridTrial 1 2 3 3
#eval Executable.gridDen 1 2 3 3
#eval Executable.gridTrial 4 1 3 3
#eval Executable.gridDen 4 1 3 2
#eval Executable.gridTrial 2 3 4 3
#eval Executable.gridDen 2 3 3 1
#eval Executable.opening 2
```

```text
(5 / 4, 152423077 / 151165440)
[3, 5, 5]
[0, 0, 0, 9, 9]
106738115047 / 36236475000
215080427520000
373070787325256694399595997 / 240172226017423044871680000
559872000000000
2189664919133783587 / 1781019692561229120
8101609917943094784000000
0
```

For comparison, direct pole expansion and rational harmonic sums give $5/4$ and $152423077/151165440$ in the first test. The three grid trials round to $3,2,1$ in that order. The final call uses order seven for both coordinates. On $[2,4)$ the ordinary trial rounds to $n$ and fails coprimality with $n$.

## Matrix evaluation and the correction set

The first test checks all five entries of the row and kernel at $(n,N)=(8,11)$. The next tests compare slopes, grid spacings and a binomial coefficient. For a proposed start the two-correction procedure can retain a second integer. At $(8,16)$ the anchor is zero, the residual modulus is $3125$ and the residue is $126$. The two returned corrections are $0$ and $-1$. These are values of the correction procedure at a supplied start. The batch search first applies its own restrictions on starting points.

```lean
import OddZeta.SearchMatrixBatch
open OddZeta.Search

#eval let v := Split.evaluate 11 8
      (List.range 5).map (fun i => decide (v.rowAt i = row i 8 11 ∧
        v.coeffAt i = (state 4 11 8).1 i))
#eval decide (Split.slopeAt 8 11 = OddZeta.Search.slope 8 11)
#eval (Split.grid 7, Q 7, Split.choose 11 8)
#eval [(7,8), (3,3), (8,16)].map fun z : ℕ × ℕ =>
  (Split.rounded z.1 z.2, Split.corrections z.1 z.2 (Split.rounded z.1 z.2))
#eval let b : Box := ⟨7,9,8,14⟩
      (Split.trial b (row 0 9 13) (row 1 9 13) 1, Split.points b)
```

```text
[true, true, true, true, true]
true
(571608344707575791616, 571608344707575791616, 75582)
[(0, {0}), (-2, {-2}), (0, {0, -1})]
((9, 13), ∅)
```

The last line tests two separate operations on the same box. Starting from the exact third- and fourth-order rows, the parity-one inverse finds $(9,13)$. The full box search returns no admissible point. Inversion from a supplied pair of row values does not impose the denominator test.

## Cached moments

The compiler uses the equality proved in `moment5_compiled`. The evaluation lists the coefficients of $n^{-4}$ for moments zero through eight. It then computes the rational phase approximation at $n=2$, with delay zero, and checks the proposed integer $2$. Direct rational expansion gives the same fraction. The proposed integer fails the test.

```lean
import OddZeta.PhaseSignal
open OddZeta.Search.Phase
#print axioms moment5_compiled
#eval (List.range 9).map fun i => moment5 i 4
#eval let t := signal 1 0
      t.value 2
#eval decide ((2:ℚ)^7 * (approx 2 0 - 2)^2 ≤ 1)
```

```text
'OddZeta.Search.Phase.moment5_compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
[0, -1 / 32, 1 / 16, 63 / 4, 659 / 2, 3135 / 2, 3450, 3780, 1680]
1267057533416187432530721679 / 689654866293599677734375000
false
```

## Complete searches on short ranges

The two implementations agree at the cutoffs $Y=2$ and $Y=8$. The returned triples have the form $(n,N,a)$. The inequalities for the approximation cost are sufficient for inclusion at all sufficiently large orders. They are not asserted for each member of the returned set.

```lean
import OddZeta.SearchMatrixBatch
open OddZeta.Search
#eval Split.batch 2
#eval (decide (Split.batch 2 = batch 2))
```

```text
{(1, 1, -4)}
true
```

```lean
import OddZeta.SearchMatrixBatch
open OddZeta.Search
#eval let b := Split.batch 8
      (b, decide (b = batch 8))
```

```text
({(1, 1, -4)}, true)
```

The general equality at every cutoff is [`Search.Split.batch_eq`](../OddZeta/SearchMatrixBatch.lean). The theorem [`Search.Split.bounded_list`](../OddZeta/SearchMatrixBatch.lean#L130) uses the fixed-degree measure (W) for the bounds on output size.
