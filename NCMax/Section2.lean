module

public import NCMax.Basic.PairWord

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Qify
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Intervals

/-!
# §2. Two parts

Let $\Lambda$ be a set partition and $X,Y\in\Lambda$ distinct parts, with
$\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$ (Definition 2.1; `pairType X Y`, defined in
`NCMax.Basic.PairWord`). A maximal chain $i_0<i_1<\dots$ *involves* the parts containing $i_0$
and $i_1$, and $m(X,Y)$ is the number of maximal chains involving $X$ and $Y$. Then
$m(\Lambda)=\sum m(X,Y)$ over $\{X,Y\}\in\binom{\Lambda}{2}$, and Lemma 2.2 computes $m(X,Y)$
from $\mathsf{type}(X,Y)$. The slack of $\{X,Y\}$ is
$s(X,Y)=\tfrac12(\lvert X\rvert+\lvert Y\rvert)-m(X,Y)-1$.

## Main definitions

* `Involves`, `mPair`: chains involving $X$ and $Y$, and $m(X,Y)$.
* `mFormula`: the right-hand side of Lemma 2.2 as a function of $\rho$.
* `slack`: the slack $s(X,Y)\in\mathbb Q$.
* `pairsOf`: the pairs $\{X,Y\}\in\binom{\Lambda}{2}$.

## Main statements

* `lemma_2_2`: **Lemma 2.2.** $m(X,Y)=1+\#\{3\le i\le k-2\mid\rho_i\ge2\}$ if $k\ge4$, and
  $m(X,Y)=0$ otherwise.
* `lemma_2_3`: **Lemma 2.3.** $s(X,Y)\in\tfrac12\mathbb Z$ and $s(X,Y)\ge0$.
* `lemma_2_4`: **Lemma 2.4.** $s(X,Y)=0$ iff $\lvert X\rvert=\lvert Y\rvert=1$ or
  $\mathsf{type}(X,Y)=(1,1,2,\dots,2,1,1)$.
* `m_eq_sum_mPair`: $m(\Lambda)=\sum_{\{X,Y\}\in\binom{\Lambda}{2}}m(X,Y)$.

## Implementation notes

* Set partitions are of an arbitrary finite set $S\subseteq\mathbb N$ (`Finpartition S`), not
  only of $[n]$.
* The step "without loss of generality $\Lambda=\{X,Y\}$" in the proof of Lemma 2.2 is a
  restriction: $m(X,Y)$ equals $m$ of the arcs of $X$ and $Y$ alone (`mPair_eq_m_pairArcs`).
  The facts asserted in that proof, $m=\lvert V\rvert-\lvert E\rvert$, $\lvert V\rvert=k-3$ and
  $\lvert E\rvert=\#\{3\le i\le k-2\mid\rho_i=1\}$, are proved in `NCMax.Basic.Chains`,
  `NCMax.Basic.Runs` and `NCMax.Basic.PairWord`.
* $\mathsf{type}(X,Y)$ is a Lean list, which is $0$-indexed: the paper's $\rho_i$ is
  `(pairType X Y).getD (i - 1) 0`.
* $s(X,Y)\in\tfrac12\mathbb Z$ is stated as $s(X,Y)=z/2$ for some $z\in\mathbb Z$.
* Sums over $\binom{\Lambda}{2}$ are sums over `pairsOf Λ`, which lists each unordered pair
  $\{X,Y\}$ once, as the ordered pair $(X,Y)$ with $\min X<\min Y$.
-/

@[expose] public section

namespace NCMax

open Finset

variable {S : Finset ℕ}

/-- A chain $l=[i_0,i_1,\dots]$ *involves* the parts $X$ and $Y$ if $i_0$ and $i_1$ lie in $X$
and $Y$, in some order. -/
def Involves (X Y : Finset ℕ) (l : List ℕ) : Prop :=
  (l.getD 0 0 ∈ X ∧ l.getD 1 0 ∈ Y) ∨ (l.getD 0 0 ∈ Y ∧ l.getD 1 0 ∈ X)

/-- $m(X,Y)$: the number of maximal chains of $\Lambda$ involving $X$ and $Y$. -/
noncomputable def mPair (Λ : Finpartition S) (X Y : Finset ℕ) : ℕ :=
  {l : List ℕ | IsMaxChain (Arc Λ) l ∧ Involves X Y l}.ncard

/-! ### Restricting to two parts -/

/-- A chain of $A$ is a chain of every $B\supseteq A$. -/
lemma IsChainSeq.mono {A B : Finset (ℕ × ℕ)} (hAB : A ⊆ B) {l : List ℕ}
    (h : IsChainSeq A l) : IsChainSeq B l :=
  ⟨h.1, h.2.1, fun j hj ↦ hAB (h.2.2 j hj)⟩

/-- The arcs of a part $X\in\Lambda$ are arcs of $\Lambda$. -/
lemma arcsIn_subset_Arc (Λ : Finpartition S) {X : Finset ℕ} (hX : X ∈ Λ.parts) :
    arcsIn X ⊆ Arc Λ := fun _ ha ↦ mem_arcsOf.2 ⟨X, hX, ha⟩

/-- An arc of $\Lambda$ whose left endpoint lies in the part $X$ is an arc of $X$. -/
lemma mem_arcsIn_of_fst_mem (Λ : Finpartition S) {X : Finset ℕ} (hX : X ∈ Λ.parts)
    {a : ℕ × ℕ} (ha : a ∈ Arc Λ) (h : a.1 ∈ X) : a ∈ arcsIn X := by
  obtain ⟨Z, hZ, haZ⟩ := mem_arcsOf.1 ha
  exact Λ.eq_of_mem_parts hZ hX (mem_arcsIn.1 haZ).1 h ▸ haZ

/-- An arc of $\Lambda$ whose right endpoint lies in the part $X$ is an arc of $X$. -/
lemma mem_arcsIn_of_snd_mem (Λ : Finpartition S) {X : Finset ℕ} (hX : X ∈ Λ.parts)
    {a : ℕ × ℕ} (ha : a ∈ Arc Λ) (h : a.2 ∈ X) : a ∈ arcsIn X := by
  obtain ⟨Z, hZ, haZ⟩ := mem_arcsOf.1 ha
  exact Λ.eq_of_mem_parts hZ hX (mem_arcsIn.1 haZ).2.1 h ▸ haZ

/-- A chain $[i_0,i_1,\dots]$ of $\Lambda$ with $i_0\in P$ and $i_1\in Q$ only uses arcs of the
parts $P$ and $Q$. -/
lemma IsChainSeq.restrict (Λ : Finpartition S) {P Q : Finset ℕ} (hP : P ∈ Λ.parts)
    (hQ : Q ∈ Λ.parts) {l : List ℕ} (h : IsChainSeq (Arc Λ) l)
    (h0 : l[0]'(by lia [h.1]) ∈ P) (h1 : l[1]'(by lia [h.1]) ∈ Q) :
    IsChainSeq (arcsIn P ∪ arcsIn Q) l := by
  have key : ∀ j (hj : j < l.length), l[j] ∈ (if j % 2 = 0 then P else Q) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      match j, ih with
      | 0, _ => simpa using h0
      | 1, _ => simpa using h1
      | j + 2, ih =>
        have hprev := ih j (by lia) (by lia)
        have ha := h.getElem_mem j hj
        rw [show (j + 2) % 2 = j % 2 by lia]
        split_ifs at hprev ⊢
        · exact (mem_arcsIn.1 (mem_arcsIn_of_fst_mem Λ hP ha hprev)).2.1
        · exact (mem_arcsIn.1 (mem_arcsIn_of_fst_mem Λ hQ ha hprev)).2.1
  refine ⟨h.1, h.2.1, fun j hj ↦ ?_⟩
  have hj' := key j (by lia)
  split_ifs at hj'
  · exact mem_union_left _ (mem_arcsIn_of_fst_mem Λ hP (h.getElem_mem j hj) hj')
  · exact mem_union_right _ (mem_arcsIn_of_fst_mem Λ hQ (h.getElem_mem j hj) hj')

lemma getD_eq_getElem_of_chain {A : Finset (ℕ × ℕ)} {l : List ℕ} (h : IsChainSeq A l) (i : ℕ)
    (hi : i < 4) : l.getD i 0 = l[i]'(by lia [h.1]) :=
  List.getD_eq_getElem _ _ _

/-- A chain of $\Lambda$ involving $X$ and $Y$ is a chain of the two-part partition $\{X,Y\}$. -/
lemma IsChainSeq.restrict_pair (Λ : Finpartition S) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) {l : List ℕ} (h : IsChainSeq (Arc Λ) l) (hl : Involves X Y l) :
    IsChainSeq (pairArcs X Y) l := by
  unfold Involves at hl
  rw [getD_eq_getElem_of_chain h 0 (by lia), getD_eq_getElem_of_chain h 1 (by lia)] at hl
  rcases hl with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact h.restrict Λ hX hY h0 h1
  · rw [pairArcs, union_comm]
    exact h.restrict Λ hY hX h0 h1

/-- For disjoint $X,Y$, a chain of $\{X,Y\}$ involves $X$ and $Y$. -/
lemma IsChainSeq.involves {X Y : Finset ℕ} (hXY : Disjoint X Y) {l : List ℕ}
    (h : IsChainSeq (pairArcs X Y) l) : Involves X Y l := by
  have hl := h.1
  have ha := h.getElem_mem 0 (by lia)
  have hb := h.getElem_mem 1 (by lia)
  have hcol := decide_ne_of_cross hXY ha hb (h.lt (i := 0) (j := 1) (by lia) (by lia))
    (h.lt (i := 1) (j := 2) (by lia) (by lia))
  have h0 := mem_pairArcs_fst_mem ha
  have h1 := mem_pairArcs_fst_mem hb
  simp only at hcol h0 h1
  unfold Involves
  rw [getD_eq_getElem_of_chain h 0 (by lia), getD_eq_getElem_of_chain h 1 (by lia)]
  by_cases hx : l[0] ∈ X
  · exact Or.inl ⟨hx, h1.resolve_left (by simpa [hx] using hcol)⟩
  · exact Or.inr ⟨h0.resolve_left hx, by simpa [hx] using hcol⟩

/-- Restricting to two parts (the "without loss of generality $\Lambda=\{X,Y\}$" in the proof of
Lemma 2.2): for distinct parts $X,Y\in\Lambda$, $m(X,Y)$ is the number of maximal chains of the
two-part partition $\{X,Y\}$. -/
lemma mPair_eq_m_pairArcs (Λ : Finpartition S) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) : mPair Λ X Y = m (pairArcs X Y) := by
  have hsub : pairArcs X Y ⊆ Arc Λ :=
    union_subset (arcsIn_subset_Arc Λ hX) (arcsIn_subset_Arc Λ hY)
  unfold mPair m
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hc, hleft, hright⟩, hinv⟩
    refine ⟨hc.restrict_pair Λ hX hY hinv, fun x hx ↦ hleft x (hx.mono hsub),
      fun x hx ↦ hright x (hx.mono hsub)⟩
  · rintro ⟨hc, hleft, hright⟩
    have hinv := hc.involves (Λ.disjoint hX hY hXY)
    have hl := hc.1
    refine ⟨⟨hc.mono hsub, fun x hx ↦ hleft x (hx.restrict_pair Λ hX hY ?_),
      fun x hx ↦ hright x (hx.restrict_pair Λ hX hY ?_)⟩, hinv⟩
    · -- a left extension of `l` in `Λ` involves `X, Y`
      have ha := hx.getElem_mem 0 (by simp; lia)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha
      unfold Involves at hinv ⊢
      rw [getD_eq_getElem_of_chain hc 0 (by lia), getD_eq_getElem_of_chain hc 1 (by lia)]
        at hinv
      rw [getD_eq_getElem_of_chain hx 0 (by lia), getD_eq_getElem_of_chain hx 1 (by lia)]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rcases hinv with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inr ⟨(mem_arcsIn.1 (mem_arcsIn_of_snd_mem Λ hY ha h1)).1, h0⟩
      · exact Or.inl ⟨(mem_arcsIn.1 (mem_arcsIn_of_snd_mem Λ hX ha h1)).1, h0⟩
    · unfold Involves at hinv ⊢
      rwa [List.getD_append _ _ _ _ (by lia), List.getD_append _ _ _ _ (by lia)]

/-! ### Lemma 2.2 -/

/-- The right-hand side of Lemma 2.2: for $\rho=(\rho_1,\dots,\rho_k)$ ($1$-indexed, as in the
paper), $1+\#\{3\le i\le k-2\mid\rho_i\ge2\}$ if $k\ge4$, and $0$ otherwise. -/
def mFormula (ρ : List ℕ) : ℕ :=
  if 4 ≤ ρ.length then 1 + ((Icc 3 (ρ.length - 2)).filter fun i ↦ 2 ≤ ρ.getD (i - 1) 0).card
  else 0

/-- For disjoint $X,Y$, $m$ of the two-part partition $\{X,Y\}$ is given by the formula
of Lemma 2.2 applied to $\mathsf{type}(X,Y)$. -/
lemma m_pairArcs_eq (X Y : Finset ℕ) (hXY : Disjoint X Y) :
    m (pairArcs X Y) = mFormula (pairType X Y) := by
  have key := m_add_card_crEdges (isArcSystem_pairArcs hXY)
  rw [card_crEdges_pair hXY, card_Cr_pair hXY, card_valid_pair, card_valid] at key
  rw [pairType]
  set ρ := runs (pairWord X Y)
  have hpos := runs_pos (pairWord X Y)
  unfold mFormula
  split_ifs with hk
  · -- `#{3..k-2} = #{ρ_i = 1} + #{ρ_i ≥ 2}`
    have hsplit := card_filter_add_card_filter_not (s := Icc 3 (ρ.length - 2))
      (fun i ↦ ρ.getD (i - 1) 0 = 1)
    have hneg : ((Icc 3 (ρ.length - 2)).filter fun i ↦ ¬ ρ.getD (i - 1) 0 = 1) =
        (Icc 3 (ρ.length - 2)).filter fun i ↦ 2 ≤ ρ.getD (i - 1) 0 := by
      refine filter_congr fun i hi ↦ ?_
      rw [mem_Icc] at hi
      rw [List.getD_eq_getElem _ _ (show i - 1 < ρ.length by lia)]
      lia [hpos _ (List.getElem_mem (show i - 1 < ρ.length by lia))]
    rw [hneg, Nat.card_Icc] at hsplit
    lia
  · rw [filter_eq_empty_iff.2 fun i hi ↦ by rw [mem_Icc] at hi; lia] at key
    simp at key
    lia

/-- **Lemma 2.2.** Let $X,Y\in\Lambda$ be distinct parts, and let
$\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$. Then
$$m(X,Y)=\begin{cases}1+\#\{3\le i\le k-2\mid\rho_i\ge2\}&\text{if }k\ge4,\\
0&\text{otherwise.}\end{cases}$$
Here $\rho_i$ is `(pairType X Y).getD (i - 1) 0`. -/
theorem lemma_2_2 (Λ : Finpartition S) {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) :
    mPair Λ X Y =
      if 4 ≤ (pairType X Y).length then
        1 + ((Icc 3 ((pairType X Y).length - 2)).filter
          fun i ↦ 2 ≤ (pairType X Y).getD (i - 1) 0).card
      else 0 := by
  rw [mPair_eq_m_pairArcs Λ hX hY hXY, m_pairArcs_eq X Y (Λ.disjoint hX hY hXY)]
  rfl

/-! ### The slack: Lemmas 2.3 and 2.4 -/

/-- The sum of a list as a sum over its indices. -/
lemma sum_eq_sum_range_getD (ρ : List ℕ) : ρ.sum = ∑ i ∈ range ρ.length, ρ.getD i 0 := by
  induction ρ with
  | nil => simp
  | cons r ρ ih => rw [List.length_cons, sum_range_succ', List.sum_cons, ih]; simp [add_comm]

/-- Splitting the sum of $\rho=(\rho_1,\dots,\rho_k)$ with $k=m+4$ as
$\rho_1+\rho_2+(\rho_3+\dots+\rho_{k-2})+\rho_{k-1}+\rho_k$ (stated with $0$-indexed `getD`). -/
lemma sum_split (ρ : List ℕ) (m : ℕ) (hk : ρ.length = m + 4) :
    ρ.sum = ρ.getD 0 0 + ρ.getD 1 0 + (∑ j ∈ Ico 2 (m + 2), ρ.getD j 0) +
      ρ.getD (m + 2) 0 + ρ.getD (m + 3) 0 := by
  rw [sum_eq_sum_range_getD, hk, show m + 4 = (m + 3) + 1 by lia, sum_range_succ,
    show m + 3 = (m + 2) + 1 by lia, sum_range_succ, ← sum_range_add_sum_Ico _
      (show 2 ≤ m + 2 by lia)]
  simp [sum_range_succ]

/-- The count in Lemma 2.2, reindexed from $1$-indexed ($3\le i\le m+2$) to $0$-indexed
($2\le j<m+2$). -/
lemma card_filter_Icc_eq (ρ : List ℕ) (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Icc 3 (m + 2)).filter fun i ↦ P (ρ.getD (i - 1) 0)).card =
      ((Ico 2 (m + 2)).filter fun j ↦ P (ρ.getD j 0)).card := by
  refine card_nbij' (· - 1) (· + 1) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    fun j _ ↦ by simp
  · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq, mem_Ico] at hi ⊢
    exact ⟨⟨by lia, by lia⟩, hi.2⟩
  · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq, mem_Ico] at hj ⊢
    exact ⟨⟨by lia, by lia⟩, by simpa using hj.2⟩
  · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hi
    simp only; lia

/-- All entries of a list of positive numbers are $\ge1$ (with `getD`). -/
lemma one_le_getD {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) (i : ℕ) (hi : i < ρ.length) :
    1 ≤ ρ.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)

/-- `mFormula` for a list of length $m+4$, with the interior indices shifted to start at $0$. -/
lemma mFormula_of_length {ρ : List ℕ} {m : ℕ} (hm : ρ.length = m + 4) :
    mFormula ρ = 1 + ((Ico 2 (m + 2)).filter fun j ↦ 2 ≤ ρ.getD j 0).card := by
  rw [mFormula, ite_eq_left (by lia), hm, show m + 4 - 2 = m + 2 by lia,
    card_filter_Icc_eq ρ m (2 ≤ ·)]

/-- For any $g\colon\mathbb N\to\mathbb N$ and finite $s$,
$2\cdot\#\{j\in s\mid g(j)\ge2\}\le\sum_{j\in s}g(j)$. This bounds the interior terms
$\rho_3+\dots+\rho_{k-2}\ge2\cdot\#\{3\le i\le k-2\mid\rho_i\ge2\}$. -/
lemma two_mul_card_le_sum (g : ℕ → ℕ) (s : Finset ℕ) :
    2 * (s.filter fun j ↦ 2 ≤ g j).card ≤ ∑ j ∈ s, g j := by
  calc 2 * (s.filter fun j ↦ 2 ≤ g j).card
      = ∑ j ∈ s, (if 2 ≤ g j then 2 else 0) := by
        rw [sum_ite, sum_const, sum_const_zero]; simp [mul_comm]
    _ ≤ ∑ j ∈ s, g j := sum_le_sum fun j _ ↦ by split_ifs <;> lia

/-- The inequality (3) in the proof of Lemma 2.3: if all $\rho_i>0$ and $\sum_i\rho_i\ge2$, then
$\sum_i\rho_i\ge2+2M$, where $M=$ `mFormula ρ`. For $\rho=\mathsf{type}(X,Y)$ this is
$\lvert X\rvert+\lvert Y\rvert\ge2+2m(X,Y)$. -/
lemma two_add_two_mul_mFormula_le (ρ : List ℕ) (hpos : ∀ r ∈ ρ, 0 < r) (h2 : 2 ≤ ρ.sum) :
    2 + 2 * mFormula ρ ≤ ρ.sum := by
  by_cases hk : 4 ≤ ρ.length
  · obtain ⟨m, hm⟩ : ∃ m, ρ.length = m + 4 := ⟨ρ.length - 4, by lia⟩
    have g := one_le_getD hpos
    rw [mFormula_of_length hm, sum_split ρ m hm]
    lia [two_mul_card_le_sum (fun j ↦ ρ.getD j 0) (Ico 2 (m + 2)), g 0 (by lia), g 1 (by lia),
      g (m + 2) (by lia), g (m + 3) (by lia)]
  · rw [mFormula, ite_eq_right hk]; lia

/-- The entries of $(1,1,2,\dots,2)\mathbin{+\!\!+}\sigma$ with $a$ twos: $1$ at ($0$-based)
indices $0,1$, then $2$ up to index $a+1$, then the entries of $\sigma$. -/
lemma getD_11_rep (a : ℕ) (σ : List ℕ) (i : ℕ) :
    ([1, 1] ++ List.replicate a 2 ++ σ).getD i 0 =
      if i < 2 then 1 else if i < a + 2 then 2 else σ.getD (i - a - 2) 0 := by
  rw [List.append_assoc]
  by_cases h1 : i < 2
  · rw [List.getD_append _ _ _ _ (by simpa using h1), ite_eq_left h1]
    interval_cases i <;> simp
  rw [List.getD_append_right _ _ _ _ (by simp; lia), ite_eq_right h1]
  simp only [List.length_cons, List.length_nil, zero_add]
  by_cases h2 : i < a + 2
  · rw [List.getD_append _ _ _ _ (by simp; lia), ite_eq_left h2]
    simp [show i - 2 < a by lia]
  rw [List.getD_append_right _ _ _ _ (by simp; lia), ite_eq_right h2, List.length_replicate,
    Nat.sub_right_comm]

/-- The entries of $(1,1,2,\dots,2,1,1)$ with $r$ twos: the entry at ($0$-based) index $i<r+4$ is
$2$ if $2\le i<r+2$, and $1$ otherwise. -/
lemma special_getD (r i : ℕ) (hi : i < r + 4) :
    ([1, 1] ++ List.replicate r 2 ++ [1, 1]).getD i 0 = if 2 ≤ i ∧ i < r + 2 then 2 else 1 := by
  rw [getD_11_rep]
  have : i - r - 2 < 2 := by lia
  split_ifs <;> try lia
  interval_cases h : i - r - 2 <;> simp

/-- The equality case behind Lemma 2.4: if all $\rho_i>0$, $k\ge4$ and
$\sum_i\rho_i=2+2M$ with $M=$ `mFormula ρ`, then $\rho=(1,1,2,\dots,2,1,1)$ with $k-4$ twos. -/
lemma eq_of_sum_eq_two_add_two_mul_mFormula (ρ : List ℕ) (hpos : ∀ r ∈ ρ, 0 < r)
    (hk : 4 ≤ ρ.length) (h : ρ.sum = 2 + 2 * mFormula ρ) :
    ρ = [1, 1] ++ List.replicate (ρ.length - 4) 2 ++ [1, 1] := by
  obtain ⟨m, hm⟩ : ∃ m, ρ.length = m + 4 := ⟨ρ.length - 4, by lia⟩
  have g := one_le_getD hpos
  rw [mFormula_of_length hm, sum_split ρ m hm] at h
  -- termwise comparison in the interior
  have hint : ∑ j ∈ Ico 2 (m + 2), (if 2 ≤ ρ.getD j 0 then 2 else 0) =
      2 * ((Ico 2 (m + 2)).filter fun j ↦ 2 ≤ ρ.getD j 0).card := by
    rw [sum_ite, sum_const, sum_const_zero]; simp [mul_comm]
  have hle : ∀ j ∈ Ico 2 (m + 2), (if 2 ≤ ρ.getD j 0 then 2 else 0) ≤ ρ.getD j 0 :=
    fun j _ ↦ by split_ifs <;> lia
  have hsum := sum_le_sum hle
  have h0 := g 0 (by lia); have h1 := g 1 (by lia)
  have h2 := g (m + 2) (by lia); have h3 := g (m + 3) (by lia)
  have hterm := (sum_eq_sum_iff_of_le hle).1 (by lia)
  refine List.ext_getElem (by simp; lia) fun i hi hi' ↦ ?_
  have hgi := g i hi
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hi', hm,
    show m + 4 - 4 = m by lia, special_getD m i (by lia)]
  split_ifs with hc
  · have := hterm i (mem_Ico.2 hc)
    split_ifs at this <;> lia
  · rcases (show i = 0 ∨ i = 1 ∨ i = m + 2 ∨ i = m + 3 by lia) with rfl | rfl | rfl | rfl <;>
      lia

/-- The formula of Lemma 2.2 for $(1,1,2,\dots,2,1,1)$ with $r$ twos gives $1+r$. -/
lemma mFormula_special (r : ℕ) :
    mFormula ([1, 1] ++ List.replicate r 2 ++ [1, 1]) = 1 + r := by
  unfold mFormula
  have hl : ([1, 1] ++ List.replicate r 2 ++ [1, 1]).length = r + 4 := by simp
  rw [ite_eq_left (by lia), hl, show r + 4 - 2 = r + 2 by lia]
  congr 1
  rw [card_filter_Icc_eq _ r (2 ≤ ·), filter_true_of_mem fun j hj ↦ by
    have hj := mem_Ico.1 hj
    rw [special_getD r j (by lia), ite_eq_left hj]]
  simp

/-- The sum of $(1,1,2,\dots,2,1,1)$ with $r$ twos is $4+2r$. -/
lemma sum_special (r : ℕ) : ([1, 1] ++ List.replicate r 2 ++ [1, 1]).sum = 4 + 2 * r := by
  simp [List.sum_replicate]; ring

/-- For disjoint $X,Y$, the entries of $\mathsf{type}(X,Y)$ sum to
$\lvert X\rvert+\lvert Y\rvert$. -/
lemma sum_pairType {X Y : Finset ℕ} (hXY : Disjoint X Y) :
    (pairType X Y).sum = X.card + Y.card := by
  rw [pairType, sum_runs, length_pairWord, length_sort, card_union_of_disjoint hXY]

/-- The slack of the pair $\{X,Y\}$:
$s(X,Y)=\tfrac12(\lvert X\rvert+\lvert Y\rvert)-m(X,Y)-1\in\mathbb Q$. -/
noncomputable def slack (Λ : Finpartition S) (X Y : Finset ℕ) : ℚ :=
  ((X.card : ℚ) + Y.card) / 2 - mPair Λ X Y - 1

/-- $\lvert X\rvert+\lvert Y\rvert=2s(X,Y)+2m(X,Y)+2$, in $\mathbb Q$. -/
lemma card_add_card_eq_slack (Λ : Finpartition S) (X Y : Finset ℕ) :
    ((X.card : ℚ) + Y.card) = 2 * slack Λ X Y + 2 * mPair Λ X Y + 2 := by
  unfold slack; ring

/-- **Lemma 2.3.** For distinct parts $X,Y\in\Lambda$, the slack $s(X,Y)\in\tfrac12\mathbb Z$ is
nonnegative. Membership in $\tfrac12\mathbb Z$ is stated as $s(X,Y)=z/2$ for some
$z\in\mathbb Z$. -/
theorem lemma_2_3 (Λ : Finpartition S) {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) : 0 ≤ slack Λ X Y ∧ ∃ z : ℤ, slack Λ X Y = z / 2 := by
  have hd : Disjoint X Y := Λ.disjoint hX hY hXY
  have hle := two_add_two_mul_mFormula_le (pairType X Y) (runs_pos _) (by
    rw [sum_pairType hd]
    lia [(Λ.nonempty_of_mem_parts hX).card_pos, (Λ.nonempty_of_mem_parts hY).card_pos])
  rw [sum_pairType hd, ← m_pairArcs_eq X Y hd, ← mPair_eq_m_pairArcs Λ hX hY hXY] at hle
  refine ⟨?_, (X.card : ℤ) + Y.card - 2 * mPair Λ X Y - 2, ?_⟩
  · qify at hle
    unfold slack
    linarith
  · unfold slack; push_cast; ring

/-- **Lemma 2.4.** For distinct parts $X,Y\in\Lambda$, $s(X,Y)=0$ if and only if either
$\lvert X\rvert=\lvert Y\rvert=1$ or $\mathsf{type}(X,Y)=(1,1,2,\dots,2,1,1)$ with $r\ge0$ twos. -/
theorem lemma_2_4 (Λ : Finpartition S) {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) :
    slack Λ X Y = 0 ↔ (X.card = 1 ∧ Y.card = 1) ∨
      ∃ r, pairType X Y = [1, 1] ++ List.replicate r 2 ++ [1, 1] := by
  have hd : Disjoint X Y := Λ.disjoint hX hY hXY
  have hm : mPair Λ X Y = mFormula (pairType X Y) := lemma_2_2 Λ hX hY hXY
  have hsum := sum_pairType hd
  have hX1 := (Λ.nonempty_of_mem_parts hX).card_pos
  have hY1 := (Λ.nonempty_of_mem_parts hY).card_pos
  have hs0 : slack Λ X Y = 0 ↔ X.card + Y.card = 2 + 2 * mPair Λ X Y := by
    rw [← Nat.cast_inj (R := ℚ)]
    unfold slack
    push_cast
    constructor <;> intro <;> linarith
  rw [hs0, hm]
  constructor
  · intro h
    by_cases hk : 4 ≤ (pairType X Y).length
    · exact .inr ⟨_, eq_of_sum_eq_two_add_two_mul_mFormula _ (runs_pos _) hk (by lia)⟩
    · rw [mFormula, ite_eq_right hk] at h
      lia
  · rintro (⟨h1, h2⟩ | ⟨r, hr⟩)
    · have hk : ¬ 4 ≤ (pairType X Y).length := fun hk ↦ by
        lia [List.length_le_sum_of_one_le (pairType X Y) (runs_pos _)]
      rw [mFormula, ite_eq_right hk]; lia
    · rw [hr, sum_special] at hsum
      rw [hr, mFormula_special]
      lia

/-! ### $m(\Lambda)$ as a sum over pairs of parts -/

/-- The unordered pairs $\{X,Y\}\in\binom{\Lambda}{2}$ of distinct parts of $\Lambda$, each listed
once as the ordered pair $(X,Y)$ with $\min X<\min Y$. Sums over `pairsOf Λ` are the sums over
$\{X,Y\}\in\binom{\Lambda}{2}$ of the paper. -/
def pairsOf (Λ : Finpartition S) : Finset (Finset ℕ × Finset ℕ) :=
  Λ.parts.offDiag.filter fun p ↦ p.1.min < p.2.min

/-- Disjoint sets, the first of them nonempty, have different minima. -/
lemma min_ne_of_disjoint {X Y : Finset ℕ} (hX : X.Nonempty) (hXY : Disjoint X Y) :
    X.min ≠ Y.min := by
  intro h
  obtain ⟨a, ha⟩ := Finset.min_of_nonempty hX
  exact Finset.disjoint_left.1 hXY (mem_of_min ha) (mem_of_min (h ▸ ha))

/-- Involving $X$ and $Y$ is symmetric in $X$ and $Y$. -/
lemma Involves.symm {X Y : Finset ℕ} {l : List ℕ} (h : Involves X Y l) : Involves Y X l := by
  unfold Involves at *; tauto

/-- $m(X,Y)=m(Y,X)$. -/
lemma mPair_comm (Λ : Finpartition S) (X Y : Finset ℕ) : mPair Λ X Y = mPair Λ Y X := by
  unfold mPair
  congr 1
  ext l
  exact ⟨fun h ↦ ⟨h.1, h.2.symm⟩, fun h ↦ ⟨h.1, h.2.symm⟩⟩

/-- The first two entries $i_0,i_1$ of a chain of $\Lambda$ lie in distinct parts of $\Lambda$
(the arcs $(i_0,i_2)$ and $(i_1,i_3)$ cross, so they lie in different parts). -/
lemma IsChainSeq.part_ne (Λ : Finpartition S) {l : List ℕ} (h : IsChainSeq (Arc Λ) l) :
    ∃ X ∈ Λ.parts, ∃ Y ∈ Λ.parts, X ≠ Y ∧ l.getD 0 0 ∈ X ∧ l.getD 1 0 ∈ Y := by
  have hl := h.1
  obtain ⟨X, hX, haX⟩ := mem_arcsOf.1 (h.getElem_mem 0 (by lia))
  obtain ⟨Y, hY, hbY⟩ := mem_arcsOf.1 (h.getElem_mem 1 (by lia))
  rw [getD_eq_getElem_of_chain h 0 (by lia), getD_eq_getElem_of_chain h 1 (by lia)]
  refine ⟨X, hX, Y, hY, ?_, (mem_arcsIn.1 haX).1, (mem_arcsIn.1 hbY).1⟩
  rintro rfl
  exact arcsIn_not_cross haX hbY ⟨h.lt (i := 0) (j := 1) (by lia) (by lia),
    h.lt (i := 1) (j := 2) (by lia) (by lia), h.lt (i := 2) (j := 3) (by lia) (by lia)⟩

open Classical in
/-- Each maximal chain involves exactly one pair of parts, so
$$m(\Lambda)=\sum_{\{X,Y\}\in\binom{\Lambda}{2}}m(X,Y).$$ -/
theorem m_eq_sum_mPair (Λ : Finpartition S) :
    m (Arc Λ) = ∑ p ∈ pairsOf Λ, mPair Λ p.1 p.2 := by
  -- the pair of parts of a maximal chain, ordered by minimum
  let f : List ℕ → Finset ℕ × Finset ℕ := fun l ↦
    if (Λ.part (l.getD 0 0)).min < (Λ.part (l.getD 1 0)).min then
      (Λ.part (l.getD 0 0), Λ.part (l.getD 1 0))
    else (Λ.part (l.getD 1 0), Λ.part (l.getD 0 0))
  rw [m_eq_card_maxChains, card_eq_sum_card_fiberwise (f := f) (t := pairsOf Λ)]
  · refine sum_congr rfl fun p hp ↦ ?_
    unfold mPair
    rw [ncard_maxChain_eq_card_filter]
    congr 1
    refine filter_congr fun l hl ↦ ?_
    rw [mem_maxChains] at hl
    obtain ⟨hpd, hpmin⟩ := mem_filter.1 hp
    obtain ⟨hp1, hp2, hp12⟩ := mem_offDiag.1 hpd
    obtain ⟨X, hX, Y, hY, hXY, h0, h1⟩ := hl.1.part_ne Λ
    have e0 := Λ.part_eq_of_mem hX h0
    have e1 := Λ.part_eq_of_mem hY h1
    simp only [f, e0, e1]
    constructor
    · intro hfp
      split_ifs at hfp <;> subst hfp
      exacts [Or.inl ⟨h0, h1⟩, Or.inr ⟨h0, h1⟩]
    · rintro (⟨h0', h1'⟩ | ⟨h0', h1'⟩)
      · obtain rfl := Λ.eq_of_mem_parts hX hp1 h0 h0'
        obtain rfl := Λ.eq_of_mem_parts hY hp2 h1 h1'
        rw [ite_eq_left hpmin]
      · obtain rfl := Λ.eq_of_mem_parts hX hp2 h0 h0'
        obtain rfl := Λ.eq_of_mem_parts hY hp1 h1 h1'
        rw [ite_eq_right (not_lt.2 hpmin.le)]
  · intro l hl
    rw [mem_coe, mem_maxChains] at hl
    rw [mem_coe]
    obtain ⟨X, hX, Y, hY, hXY, h0, h1⟩ := hl.1.part_ne Λ
    have e0 := Λ.part_eq_of_mem hX h0
    have e1 := Λ.part_eq_of_mem hY h1
    have hmin := min_ne_of_disjoint (Λ.nonempty_of_mem_parts hX) (Λ.disjoint hX hY hXY)
    simp only [f, e0, e1, pairsOf, mem_filter, mem_offDiag]
    split_ifs with h
    · exact ⟨⟨hX, hY, hXY⟩, h⟩
    · exact ⟨⟨hY, hX, hXY.symm⟩, lt_of_le_of_ne (not_lt.1 h) (Ne.symm hmin)⟩

end NCMax

end
