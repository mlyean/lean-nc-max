module

public import Mathlib.Data.Finset.Sort
public import NCMax.Defs

/-!
# Decidable reformulations of the definitions

The statistics $m(A)$ and $m_{\mathrm{odd}}(A)$ are defined in `NCMax.Defs` as `Set.ncard` of
sets of lists. Every entry of a chain of $A$ is an endpoint of an arc of $A$, and a chain is
strictly increasing, so it is determined by its set of entries. Hence maximal chains correspond
to certain subsets of the finite set of endpoints, and $m(A)$, $m_{\mathrm{odd}}(A)$ are
cardinalities of explicit finsets. This makes them computable.

## Main definitions

* `verts`: the set of endpoints of the arcs of $A$.
* `decIsChainSeq`, `decIsMaxChain`: decidability of being a chain and a maximal chain.
* `mC`, `mOddC`: computable versions of $m$ and $m_{\mathrm{odd}}$.
* `maxChains`: the finset of maximal chains of $A$.

## Main statements

* `m_eq_mC`, `mOdd_eq_mOddC`: $m=$ `mC` and $m_{\mathrm{odd}}=$ `mOddC`.
* `m_eq_card_maxChains`: $m(A)$ is the cardinality of `maxChains A`.

## Implementation notes

These reformulations are used by `#eval` in `NCMax.Check`, and by the proofs that count maximal
chains (e.g. `m_eq_sum_mPair`).
-/

@[expose] public section

namespace NCMax

open Finset

variable (A : Finset (ℕ × ℕ))

/-- The endpoints of the arcs in $A$: all $i$ and $j$ with $(i,j)\in A$. -/
def verts : Finset ℕ := A.image Prod.fst ∪ A.image Prod.snd

/-- `IsChainSeq` with the quantifier over indices $j$ bounded by a `Fin` type, so that it is
decidable. -/
lemma isChainSeq_iff_fin (l : List ℕ) : IsChainSeq A l ↔
    4 ≤ l.length ∧ l.Pairwise (· < ·) ∧
      ∀ j : Fin (l.length - 2),
        (l[(j : ℕ)]'(by lia [j.isLt]), l[(j : ℕ) + 2]'(by lia [j.isLt])) ∈ A :=
  and_congr_right' <| and_congr_right' ⟨fun h j ↦ h j (by lia [j.isLt]),
    fun h j hj ↦ h ⟨j, by lia⟩⟩

/-- Being a chain of $A$ is decidable. -/
instance decIsChainSeq : DecidablePred (IsChainSeq A) := fun l ↦
  decidable_of_iff _ (isChainSeq_iff_fin A l).symm

variable {A}

/-- The first entry of a chain is a left endpoint of an arc of $A$. -/
lemma fst_mem_of_isChainSeq_cons {x : ℕ} {l : List ℕ} (h : IsChainSeq A (x :: l)) :
    x ∈ A.image Prod.fst := by
  obtain ⟨h1, -, h3⟩ := h
  exact mem_image.2 ⟨_, h3 0 (by simp only [List.length_cons] at h1 ⊢; lia), rfl⟩

/-- The last entry of a chain is a right endpoint of an arc of $A$. -/
lemma snd_mem_of_isChainSeq_append {x : ℕ} {l : List ℕ} (h : IsChainSeq A (l ++ [x])) :
    x ∈ A.image Prod.snd := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [List.length_append, List.length_singleton] at h1
  refine mem_image.2 ⟨_, h3 (l.length - 2) (by simp; lia), ?_⟩
  simp [show l.length - 2 + 2 = l.length by lia]

/-- Every entry of a chain of $A$ is an endpoint of an arc of $A$. -/
lemma mem_verts_of_isChainSeq {l : List ℕ} (h : IsChainSeq A l) {x : ℕ} (hx : x ∈ l) :
    x ∈ verts A := by
  obtain ⟨h1, -, h3⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  unfold verts
  by_cases hi2 : i + 2 < l.length
  · exact mem_union_left _ (mem_image.2 ⟨_, h3 i hi2, rfl⟩)
  · refine mem_union_right _ (mem_image.2 ⟨_, h3 (i - 2) (by lia), ?_⟩)
    simp only [show i - 2 + 2 = i by lia]

variable (A)

/-- In the definition of a maximal chain, it suffices to check extensions by endpoints of arcs of
$A$ (left endpoints on the left, right endpoints on the right). -/
lemma isMaxChain_iff (l : List ℕ) : IsMaxChain A l ↔
    IsChainSeq A l ∧ (∀ x ∈ A.image Prod.fst, ¬ IsChainSeq A (x :: l)) ∧
      (∀ x ∈ A.image Prod.snd, ¬ IsChainSeq A (l ++ [x])) := by
  unfold IsMaxChain
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun x _ ↦ h2 x, fun x _ ↦ h3 x⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun x hx ↦ h2 x (fst_mem_of_isChainSeq_cons hx) hx,
      fun x hx ↦ h3 x (snd_mem_of_isChainSeq_append hx) hx⟩

/-- Being a maximal chain of $A$ is decidable. -/
instance decIsMaxChain : DecidablePred (IsMaxChain A) := fun l ↦
  decidable_of_iff _ (isMaxChain_iff A l).symm

/-- A strictly increasing list is the sorted list of its entries. -/
lemma sort_toFinset_eq {l : List ℕ} (h : l.Pairwise (· < ·)) : l.toFinset.sort = l :=
  List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _) h.sortedLT (by simp)

/-- The finset of maximal chains of $A$. -/
def maxChains : Finset (List ℕ) :=
  ((verts A).powerset.filter fun T ↦ IsMaxChain A T.sort).image fun T ↦ T.sort

/-- `maxChains A` consists exactly of the maximal chains of $A$. -/
lemma mem_maxChains {l : List ℕ} : l ∈ maxChains A ↔ IsMaxChain A l := by
  unfold maxChains
  simp only [mem_image, mem_filter, mem_powerset]
  constructor
  · rintro ⟨T, ⟨-, h⟩, rfl⟩; exact h
  · intro hl
    have hs := sort_toFinset_eq hl.1.2.1
    refine ⟨l.toFinset, ⟨fun x hx ↦ mem_verts_of_isChainSeq hl.1 (List.mem_toFinset.1 hx), ?_⟩,
      hs⟩
    rwa [hs]

/-- The number of maximal chains with a property $Q$ is the number of elements of `maxChains A`
with property $Q$. -/
lemma ncard_maxChain_eq_card_filter (Q : List ℕ → Prop) [DecidablePred Q] :
    {l : List ℕ | IsMaxChain A l ∧ Q l}.ncard = ((maxChains A).filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext l
  simp [mem_maxChains]

/-- The number of maximal chains $l$ with a property $Q(l)$ is the number of sets $T$ of endpoints
of $A$ whose increasing enumeration is such a chain. -/
lemma ncard_maxChain_eq (Q : List ℕ → Prop) [DecidablePred Q] :
    {l : List ℕ | IsMaxChain A l ∧ Q l}.ncard =
      ((verts A).powerset.filter fun T ↦ IsMaxChain A T.sort ∧ Q T.sort).card := by
  rw [ncard_maxChain_eq_card_filter, maxChains, filter_image, filter_filter,
    card_image_of_injective _ fun T T' h ↦ by simpa using congrArg List.toFinset h]

/-- A computable version of $m(A)$: the number of sets $T$ of endpoints of $A$ whose increasing
enumeration is a maximal chain. -/
def mC : ℕ := ((verts A).powerset.filter fun T ↦ IsMaxChain A T.sort).card

/-- A computable version of $m_{\mathrm{odd}}(A)$: the number of sets $T$ of endpoints of $A$
whose increasing enumeration is a maximal chain of odd length. -/
def mOddC : ℕ :=
  ((verts A).powerset.filter fun T ↦ IsMaxChain A T.sort ∧ Odd (chainLength T.sort)).card

/-- $m(A)=$ `mC A`. -/
lemma m_eq_mC : m A = mC A := by
  simpa only [m, mC, and_true] using ncard_maxChain_eq A fun _ ↦ True

/-- $m_{\mathrm{odd}}(A)=$ `mOddC A`. -/
lemma mOdd_eq_mOddC : mOdd A = mOddC A :=
  ncard_maxChain_eq A fun l ↦ Odd (chainLength l)

/-- $m(A)$ is the cardinality of the finset `maxChains A`. -/
lemma m_eq_card_maxChains : m A = (maxChains A).card := by
  simpa [m] using ncard_maxChain_eq_card_filter A fun _ ↦ True

end NCMax

end
