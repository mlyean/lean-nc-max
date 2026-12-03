module

meta import NCMax.Computable

/-!
# §1. Sanity check of the definitions

This file evaluates the definitions of `NCMax.Defs` on all set partitions of $[n]$ for small $n$.
It uses the computable versions `mC` and `mOddC` of $m$ and $m_{\mathrm{odd}}$, which are proved
equal to `m` and `mOdd` in `NCMax.Computable`. It is not part of the proof.

* For $1\le n\le9$ it prints $n$, the number of set partitions of $[n]$, the maxima of
  $\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda)$ and of
  $\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)$ over the $3$-noncrossing
  $\Lambda\vdash[n]$, then $\nu(n)$ and $K_n$. Both maxima equal $\nu(n)$, and
  $K_1,\dots,K_9=1,1,1,2,5,1,8,4,3$.
* For $1\le n\le7$ it prints the extremal set partitions of $[n]$, which agree with Table 2.

## Main definitions

* `partitionsOf`, `partsOf`: all set partitions of a list, and their parts as finsets.
* `table`: the statistics of every set partition of $[n]$.
* `summary`, `extremal`: the data printed by the two `#eval`s.

## Implementation notes

* The file is not part of the default build, since it takes about 15 s. Run it with
  `lake env lean NCMax/Check.lean`.
* The definitions are `meta`, so that `#eval` can run them under the module system.
-/

namespace NCMax.Check

open Finset

/-- All set partitions of a list of distinct elements, as lists of blocks. -/
meta def partitionsOf : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | x :: xs => (partitionsOf xs).flatMap fun p ↦
      ([x] :: p) :: (List.range p.length).map fun i ↦ p.modify i (x :: ·)

/-- The parts of a list-of-blocks partition, as a finset of finsets. -/
meta def partsOf (p : List (List ℕ)) : Finset (Finset ℕ) := (p.map List.toFinset).toFinset

/-- For each set partition $\Lambda$ of $[n]$, the tuple
$(\Lambda,\lvert\mathsf{Arc}(\Lambda)\rvert,m(\Lambda),m_{\mathrm{odd}}(\Lambda),c)$, where the
boolean $c$ says whether $\mathsf{Arc}(\Lambda)$ is $3$-crossing. -/
meta def table (n : ℕ) : List (List (List ℕ) × ℕ × ℕ × ℕ × Bool) :=
  (partitionsOf ((List.range n).map (· + 1))).map fun p ↦
    let A := arcsOf (partsOf p)
    (p, A.card, mC A, mOddC A, decide (IsThreeCrossing A))

/-- The tuple $(n,B_n,M,M_{\mathrm{odd}},\nu(n),K_n)$, where $B_n$ is the number of set partitions
of $[n]$, and $M$ and $M_{\mathrm{odd}}$ are the maxima of
$\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda)$ and of
$\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)$ over the $3$-noncrossing
$\Lambda\vdash[n]$. -/
meta def summary (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let t := (table n).filter fun r ↦ !r.2.2.2.2
  let f := fun (r : List (List ℕ) × ℕ × ℕ × ℕ × Bool) ↦ r.2.1 + r.2.2.1
  let g := fun (r : List (List ℕ) × ℕ × ℕ × ℕ × Bool) ↦ r.2.1 + r.2.2.2.1
  (n, (table n).length, (t.map f).foldl max 0, (t.map g).foldl max 0, nu n,
    (t.filter fun r ↦ g r = nu n).length)

/-- The extremal set partitions of $[n]$, with each block sorted and the blocks ordered by their
minima. -/
meta def extremal (n : ℕ) : List (List (List ℕ)) :=
  ((table n).filter fun r ↦ !r.2.2.2.2 && r.2.1 + r.2.2.2.1 == nu n).map fun r ↦
    (r.1.map fun b ↦ b.mergeSort (· ≤ ·)).mergeSort fun a b ↦ decide (a.headD 0 ≤ b.headD 0)

#eval (List.range 9).map fun n ↦ summary (n + 1)

#eval (List.range 7).map fun n ↦ extremal (n + 1)

end NCMax.Check
