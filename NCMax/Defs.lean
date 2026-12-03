module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition

/-!
# §1. Definitions

This file contains the definitions from §1 of the paper that are needed to state Theorems 1.2
and 1.3.

Let $\Lambda$ be a set partition of $[n]=\{1,\dots,n\}$, written $\Lambda\vdash[n]$. An *arc*
of $\Lambda$ is a pair $(i,j)$ with $i<j$ that are consecutive in some part of $\Lambda$, and
$\mathsf{Arc}(\Lambda)$ is the set of arcs. $\Lambda$ is *$3$-noncrossing* if there are no arcs
$(i,i'),(j,j'),(k,k')$ with $i<j<k<i'<j'<k'$. For $k\ge1$, a *$k$-chain* is a sequence
$i_0<i_1<\dots<i_{k+2}$ with $(i_j,i_{j+2})\in\mathsf{Arc}(\Lambda)$ for $0\le j\le k$, and a
chain is *maximal* if it cannot be extended on either side. Then $m(\Lambda)$ and
$m_{\mathrm{odd}}(\Lambda)$ are the numbers of maximal chains and of maximal chains of odd length
$k$. A $3$-noncrossing $\Lambda\vdash[n]$ is *extremal* if
$\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)=\nu(n)=\lfloor n(n+6)/12\rfloor$, and
$K_n$ is the number of extremal set partitions of $[n]$.

## Main definitions

* `Arc`: the set of arcs $\mathsf{Arc}(\Lambda)$.
* `IsThreeCrossing`, `IsThreeNoncrossing`: $3$-crossing sets of arcs and $3$-noncrossing set
  partitions.
* `IsChainSeq`, `chainLength`, `IsMaxChain`: $k$-chains, their length $k$, and maximal chains.
* `m`, `mOdd`: the statistics $m$ and $m_{\mathrm{odd}}$.
* `nu`: $\nu(n)$.
* `IsExtremal`, `K`: extremal set partitions of $[n]$ and their number $K_n$.

## Implementation notes

* Set partitions are `Finpartition S` for a finite set $S\subseteq\mathbb N$. A set partition of
  $[n]$ is a `Finpartition (Finset.Icc 1 n)`.
* All the statistics depend only on the set of arcs, so they are defined for an arbitrary finite
  set `A : Finset (ℕ × ℕ)` and applied to `A = Arc Λ`.
* A $k$-chain is a strictly increasing `List ℕ` of length $k+3\ge4$.
* `m`, `mOdd` and `K` are `Set.ncard` of the corresponding sets, which are finite.
* The definitions used in the main theorems are repeated verbatim in `Challenge.lean`.
  Comparator checks that the statements proved in `Solution.lean` agree with those of
  `Challenge.lean`.
-/

@[expose] public section

namespace NCMax

open Finset

/-- The arcs of a family of parts: the pairs $(i,j)$ with $i<j$ that are consecutive in some
part $X$, i.e. $i,j\in X$ and no element of $X$ lies strictly between $i$ and $j$. -/
def arcsOf (parts : Finset (Finset ℕ)) : Finset (ℕ × ℕ) :=
  parts.biUnion fun X => (X ×ˢ X).filter fun p => p.1 < p.2 ∧ ∀ x ∈ X, ¬ (p.1 < x ∧ x < p.2)

/-- $\mathsf{Arc}(\Lambda)$, the set of arcs of a set partition $\Lambda$: the pairs $(i,j)$ with
$i<j$ that are consecutive in some part of $\Lambda$. -/
def Arc {S : Finset ℕ} (Λ : Finpartition S) : Finset (ℕ × ℕ) := arcsOf Λ.parts

/-- A set $A$ of arcs is $3$-crossing if it contains three arcs $(i,i'),(j,j'),(k,k')$ with
$i<j<k<i'<j'<k'$. -/
def IsThreeCrossing (A : Finset (ℕ × ℕ)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < a.2 ∧ a.2 < b.2 ∧ b.2 < c.2

/-- Whether a finite set of arcs is $3$-crossing is decidable. -/
instance (A : Finset (ℕ × ℕ)) : Decidable (IsThreeCrossing A) := by
  unfold IsThreeCrossing; infer_instance

/-- A set partition $\Lambda$ is $3$-noncrossing if $\mathsf{Arc}(\Lambda)$ is not
$3$-crossing. -/
def IsThreeNoncrossing {S : Finset ℕ} (Λ : Finpartition S) : Prop := ¬ IsThreeCrossing (Arc Λ)

/-- A $k$-chain of a set $A$ of arcs, for some $k\ge1$: a list $[i_0,i_1,\dots,i_{k+2}]$ with
$i_0<i_1<\dots<i_{k+2}$ and $(i_j,i_{j+2})\in A$ for all $0\le j\le k$. The length $k$ is
`chainLength l` $=$ `l.length - 3`, so a chain is a list of length at least $4$. -/
def IsChainSeq (A : Finset (ℕ × ℕ)) (l : List ℕ) : Prop :=
  4 ≤ l.length ∧ l.Pairwise (· < ·) ∧ ∀ (j : ℕ) (h : j + 2 < l.length),
    (l[j]'(Nat.lt_of_le_of_lt (Nat.le_add_right j 2) h), l[j + 2]) ∈ A

/-- The length $k$ of a $k$-chain $l=[i_0,\dots,i_{k+2}]$, i.e. `l.length - 3`. -/
def chainLength (l : List ℕ) : ℕ := l.length - 3

/-- A maximal chain: a chain $l$ that cannot be extended to a longer chain on either side, i.e.
neither `x :: l` nor `l ++ [x]` is a chain for any $x$. -/
def IsMaxChain (A : Finset (ℕ × ℕ)) (l : List ℕ) : Prop :=
  IsChainSeq A l ∧ (∀ x, ¬ IsChainSeq A (x :: l)) ∧ (∀ x, ¬ IsChainSeq A (l ++ [x]))

/-- $m(A)$, the number of maximal chains of $A$. For $A=\mathsf{Arc}(\Lambda)$ this is
$m(\Lambda)$. -/
noncomputable def m (A : Finset (ℕ × ℕ)) : ℕ := {l : List ℕ | IsMaxChain A l}.ncard

/-- $m_{\mathrm{odd}}(A)$, the number of maximal chains of $A$ of odd length. For
$A=\mathsf{Arc}(\Lambda)$ this is $m_{\mathrm{odd}}(\Lambda)$. -/
noncomputable def mOdd (A : Finset (ℕ × ℕ)) : ℕ :=
  {l : List ℕ | IsMaxChain A l ∧ Odd (chainLength l)}.ncard

/-- $\nu(n)=\lfloor n(n+6)/12\rfloor$. -/
def nu (n : ℕ) : ℕ := n * (n + 6) / 12

/-- A set partition $\Lambda\vdash[n]$ is extremal if it is $3$-noncrossing and
$\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)=\nu(n)$. -/
def IsExtremal (n : ℕ) (Λ : Finpartition (Icc 1 n)) : Prop :=
  IsThreeNoncrossing Λ ∧ (Arc Λ).card + mOdd (Arc Λ) = nu n

/-- $K_n$, the number of extremal set partitions $\Lambda\vdash[n]$. -/
noncomputable def K (n : ℕ) : ℕ := {Λ : Finpartition (Icc 1 n) | IsExtremal n Λ}.ncard

end NCMax

end
