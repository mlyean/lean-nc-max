module

public import NCMax.Section5
public import NCMax.Section6

import Mathlib.Data.List.GetD
import NCMax.Basic.Merge
import Mathlib.Tactic.IntervalCases

/-!
# §7. Configuration of outer arcs

Throughout, $n\ge8$ and $\Lambda\vdash[n]$ is extremal. An *outer arc* is an arc that is maximal
in the nesting order (Definition 7.1). The rainbows of $\Lambda$ are exactly the sets of arcs at
or below an outer arc, so there are as many rainbows as outer arcs. Let
$(a_1,b_1),\dots,(a_r,b_r)$ be the outer arcs, with $a_1<\dots<a_r$, and set $a_{r+1}=n$ and
$b_0=1$. Consecutive outer arcs cross (Lemma 7.4), every arc lies in the rainbow of a unique outer
arc (Lemma 7.8), and the outer arcs determine $\Lambda$ (Lemma 7.10).

## Main definitions

* `outerArcs`: the outer arcs of $\Lambda$ (Definition 7.1).
* `belowArcs`: the arcs at or below a given arc in the nesting order.
* `numOuter`, `oa`, `ob`: the number $r$ of outer arcs, and the endpoints $a_k$ and $b_k$ of the
  $k$-th outer arc, with $a_{r+1}=n$ and $b_0=1$.
* `InRainbow`: condition (iii) of Lemma 7.8, $a_k\le i<j\le b_k$.

## Main statements

* `isRainbow_iff`, `ncard_rainbows`: the rainbows are the sets `belowArcs Λ o` for the outer arcs
  $o$, so the number of rainbows is the number of outer arcs.
* `lemma_7_2`: **Lemma 7.2.** $\Lambda$ has at least $3$ rainbows.
* `lemma_7_3`: **Lemma 7.3.** If $1\le k\le n-2$, then $\nu(k+1)+\nu(n-k)<\nu(n)$.
* `lemma_7_4`: **Lemma 7.4.** Let $(a_1,b_1),(a_2,b_2)$ be outer arcs with $a_1<a_2$ such that
  there is no outer arc $(a,b)$ with $a_1<a<a_2$. Then $a_1<a_2<b_1<b_2$.
* `lemma_7_5`: **Lemma 7.5.** Let $(a_1,b_1),(a_2,b_2)$ be outer arcs with $a_1<a_2<b_1<b_2$.
  Then (i) every arc $(i,j)$ nested under $(a_2,b_2)$ has $i\le b_1$; (ii) every arc $(i,j)$
  nested under $(a_1,b_1)$ has $j\ge a_2$.
* `lemma_7_6`: **Lemma 7.6.** If $(a_1,b_1),(a_2,b_2),(a_3,b_3)$ are outer arcs with
  $a_1<a_2<b_1<a_3<b_2<b_3$, then $b_1+1=a_3$.
* `remark_7_7`: **Remark 7.7.** Three consecutive outer arcs satisfy
  $a_1<a_2<b_1<a_3<b_2<b_3$.
* `lemma_7_8`: **Lemma 7.8.** For every arc $(i,j)$ there is a unique $1\le k\le r$ satisfying
  the equivalent conditions (i) $a_k\le i<a_{k+1}$, (ii) $b_{k-1}<j\le b_k$,
  (iii) $a_k\le i<j\le b_k$; and then $i-a_k=b_k-j$.
* `remark_7_9`: **Remark 7.9.** $a_1=1$ and $b_r=n$.
* `lemma_7_10`, `lemma_7_10_Arc`: **Lemma 7.10.** For $1\le k\le r$, the rainbow containing
  $(a_k,b_k)$ has exactly $\min(a_{k+1}-a_k,b_k-b_{k-1})$ arcs, and
  $$\mathsf{Arc}(\Lambda)=\bigcup_{k=1}^r\{(a_k+i,b_k-i) :
    0\le i<\min(a_{k+1}-a_k,b_k-b_{k-1})\}.$$

## Implementation notes

* *Rainbows.* The paper uses implicitly that rainbows correspond to outer arcs. This is proved here
  (`isRainbow_iff`, `ncard_rainbows`) using Corollary 5.2. In Lemma 7.10, "the rainbow containing
  $(a_k,b_k)$" is `belowArcs Λ (oa Λ k, ob Λ k)`.
* *Lemma 7.4.* The characterization
  $a_2=\min\{i\ge a_1 : (i,j)\in\mathsf{Arc}(\Lambda)\text{ for some }j>b_1\}$ is a separate lemma
  (`lemma_7_4_min`), which proves the lower bound that is needed. The step "add the arc
  $(b_1,b_1+1)$" is `merge_contra`. The split at $a_2$ restricts $\Lambda$ to $[1,a_2]$ and
  $[a_2,n]$ (`Finpartition.restrict`, `Arc_restrict`), and uses
  $m_{\mathrm{odd}}(A_1\cup A_2)\le m(A_1)+m(A_2)$ when no arc of $A_1$ crosses an arc of $A_2$
  (`mOdd_union_le`).
* *Remark 7.7* is proved as a lemma, in the direction used later: consecutive outer arcs satisfy
  the inequalities.
* *Lemma 7.8* is proved from the fact that an arc lies below at most one outer arc
  (`outer_above_unique`), because the arcs below an outer arc $(a,b)$ all have endpoint sum $a+b$
  (`nested_rainbow`).
* *Lemma 7.10.* In the middle case $2\le k\le r-1$, adding the missing arc $(x,y)$ works because
  the arcs crossing $(x,y)$ lie in the rainbows $k\pm1$, so that no $3$-crossing or $2$-chain is
  created (`add_arc_contra`, `lemma_7_10_middle`). The cases $k=1$ and $k=r$ use Lemma 7.5
  directly (`lemma_7_10_key`).
-/

@[expose] public section

namespace NCMax

open Finset

variable {n : ℕ} {Λ : Finpartition (Icc 1 n)}

/-! ### Outer arcs and rainbows -/

/-- The nesting order `Nested` is decidable. -/
instance : DecidableRel Nested := fun a b ↦ by unfold Nested; infer_instance

/-- **Definition 7.1.** The outer arcs of $\Lambda$: the arcs that are maximal in the nesting
order. -/
def outerArcs {S : Finset ℕ} (Λ : Finpartition S) : Finset (ℕ × ℕ) :=
  (Arc Λ).filter fun a ↦ ∀ b ∈ Arc Λ, ¬ Nested a b

/-- The arcs of $\Lambda$ at or below $o$ in the nesting order. For an outer arc $o$ of an
extremal $\Lambda\vdash[n]$ with $n\ge8$, this is the rainbow containing $o$ (`isRainbow_iff`). -/
def belowArcs {S : Finset ℕ} (Λ : Finpartition S) (o : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Arc Λ).filter fun a ↦ a = o ∨ Nested a o

/-- An arc $a$ is outer if and only if it is not nested under any arc of $\Lambda$. -/
lemma mem_outerArcs {S : Finset ℕ} {Λ : Finpartition S} {a : ℕ × ℕ} :
    a ∈ outerArcs Λ ↔ a ∈ Arc Λ ∧ ∀ b ∈ Arc Λ, ¬ Nested a b :=
  mem_filter

/-- An arc $a$ is at or below $o$ if and only if $a=o$ or $a$ is nested under $o$. -/
lemma mem_belowArcs {S : Finset ℕ} {Λ : Finpartition S} {o a : ℕ × ℕ} :
    a ∈ belowArcs Λ o ↔ a ∈ Arc Λ ∧ (a = o ∨ Nested a o) :=
  mem_filter

/-- The nesting order is transitive. -/
lemma Nested.trans {a b c : ℕ × ℕ} (h1 : Nested a b) (h2 : Nested b c) : Nested a c :=
  ⟨lt_trans h2.1 h1.1, lt_trans h1.2 h2.2⟩

/-- The nesting order is irreflexive. -/
lemma Nested.irrefl (a : ℕ × ℕ) : ¬ Nested a a := fun h ↦ lt_irrefl _ h.1

/-- The nesting order is asymmetric. -/
lemma Nested.asymm {a b : ℕ × ℕ} (h1 : Nested a b) (h2 : Nested b a) : False :=
  lt_asymm h1.1 h2.1

/-- Every arc of $\Lambda$ is an outer arc or is nested under an outer arc. -/
lemma exists_outer_above {S : Finset ℕ} (Λ : Finpartition S) {a : ℕ × ℕ} (ha : a ∈ Arc Λ) :
    ∃ o ∈ outerArcs Λ, a = o ∨ Nested a o := by
  induction h : a.1 using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    by_cases hout : ∀ b ∈ Arc Λ, ¬ Nested a b
    · exact ⟨a, mem_outerArcs.2 ⟨ha, hout⟩, Or.inl rfl⟩
    · push Not at hout
      obtain ⟨b, hb, hab⟩ := hout
      obtain ⟨o, ho, hbo⟩ := ih b.1 (h ▸ hab.1) hb rfl
      exact ⟨o, ho, Or.inr (hbo.elim (· ▸ hab) hab.trans)⟩

/-- Two arcs of the same part are not nested. -/
lemma not_nested_of_same_part {X : Finset ℕ} {a b : ℕ × ℕ} (ha : a ∈ arcsIn X)
    (hb : b ∈ arcsIn X) : ¬ Nested a b := by
  rintro ⟨h1, h2⟩
  obtain ⟨ha1, -, ha12, -⟩ := mem_arcsIn.1 ha
  exact (mem_arcsIn.1 hb).2.2.2 a.1 ha1 ⟨h1, by lia⟩

/-- Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. For every arc $o$, the arcs at or below
$o$ are pairwise comparable in the nesting order (Corollary 5.2). -/
lemma belowArcs_chain (hn : 8 ≤ n) (h : IsExtremal n Λ) {o : ℕ × ℕ} (ho : o ∈ Arc Λ) :
    ∀ a ∈ belowArcs Λ o, ∀ b ∈ belowArcs Λ o, a = b ∨ Nested a b ∨ Nested b a := by
  intro a ha b hb
  rw [mem_belowArcs] at ha hb
  rcases ha with ⟨ha, rfl | hao⟩ <;> rcases hb with ⟨hb, rfl | hbo⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hbo)
  · exact Or.inr (Or.inl hao)
  have hE := (isExtremal_iff_isExtremalS Λ).1 h
  have hn' : 8 ≤ (Icc 1 n).card := by simpa using hn
  have hAS := isArcSystem_Arc Λ
  obtain ⟨o1, o2⟩ := o
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨hao1, hao2⟩ := hao
  obtain ⟨hbo1, hbo2⟩ := hbo
  have la : a1 < a2 := hAS.lt (a1, a2) ha
  have lb : b1 < b2 := hAS.lt (b1, b2) hb
  rcases lt_trichotomy a1 b1 with h1 | rfl | h1
  · have := cor_5_2 hn' hE ho ha hb ⟨hao1, by lia⟩ ⟨by lia, hao2⟩ ⟨hbo1, by lia⟩
      ⟨by lia, hbo2⟩ h1
    exact Or.inr (Or.inr ⟨by lia, by lia⟩)
  · exact Or.inl (hAS.left_inj _ ha _ hb rfl)
  · have := cor_5_2 hn' hE ho hb ha ⟨hbo1, by lia⟩ ⟨by lia, hbo2⟩ ⟨hao1, by lia⟩
      ⟨by lia, hao2⟩ h1
    exact Or.inr (Or.inl ⟨by lia, by lia⟩)

/-- Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. The rainbows of $\Lambda$ are exactly
the sets `belowArcs Λ o` of arcs at or below an outer arc $o$. -/
lemma isRainbow_iff (hn : 8 ≤ n) (h : IsExtremal n Λ) (R : Finset (ℕ × ℕ)) :
    IsRainbow Λ R ↔ ∃ o ∈ outerArcs Λ, R = belowArcs Λ o := by
  constructor
  · rintro ⟨hsub, hch, hmax⟩
    -- `R` is nonempty
    have hne : R.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      -- `Arc Λ` is nonempty, so `R = ∅` is not maximal
      obtain ⟨a, ha⟩ : (Arc Λ).Nonempty := by
        rw [← ne_empty_iff_nonempty]
        intro hA
        have := card_Arc Λ
        have h4 := prop_4_1_iv (by simpa using (by lia : 2 ≤ n))
          ((isExtremal_iff_isExtremalS Λ).1 h)
        rw [hA, card_empty, zero_add, Nat.card_Icc] at this
        rw [abs_le, Nat.card_Icc] at h4
        lia
      simpa using hmax {a} (by simpa using ha) (empty_subset _) (by simp)
    -- the top `t` of `R`: the arc with the smallest left endpoint
    obtain ⟨t, ht, htmin⟩ := exists_min_image R Prod.fst hne
    have htop : ∀ a ∈ R, a = t ∨ Nested a t := fun a ha ↦
      (hch a ha t ht).imp_right fun h1 ↦ h1.resolve_right fun h2 ↦ (htmin a ha).not_gt h2.1
    -- `t` is outer
    have hout : ∀ b ∈ Arc Λ, ¬ Nested t b := by
      intro b hb htb
      have below_b : ∀ y ∈ R, Nested y b := fun y hy ↦ (htop y hy).elim (· ▸ htb) (·.trans htb)
      have hR' := hmax (insert b R) (insert_subset hb hsub) (subset_insert _ _) (by
        intro x hx y hy
        rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (below_b y hy'))
        · exact Or.inr (Or.inl (below_b x hx'))
        · exact hch x hx' y hy')
      rcases htop b (hR' ▸ mem_insert_self b R) with rfl | hbt
      · exact Nested.irrefl _ htb
      · exact hbt.asymm htb
    exact ⟨t, mem_outerArcs.2 ⟨hsub ht, hout⟩, (hmax _ (filter_subset _ _)
      (fun a ha ↦ mem_belowArcs.2 ⟨hsub ha, htop a ha⟩) (belowArcs_chain hn h (hsub ht))).symm⟩
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨hoA, hout⟩ := mem_outerArcs.1 ho
    refine ⟨filter_subset _ _, belowArcs_chain hn h hoA, fun R' hR' hsub hch ↦
      le_antisymm (fun a ha ↦ mem_belowArcs.2 ⟨hR' ha, ?_⟩) hsub⟩
    exact (hch a ha o (hsub (mem_belowArcs.2 ⟨hoA, Or.inl rfl⟩))).imp_right
      (·.resolve_right (hout a (hR' ha)))

/-- Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. The number of rainbows of $\Lambda$ is
the number of outer arcs. -/
lemma ncard_rainbows (hn : 8 ≤ n) (h : IsExtremal n Λ) :
    {R | IsRainbow Λ R}.ncard = (outerArcs Λ).card := by
  have : {R | IsRainbow Λ R} = (outerArcs Λ).image (belowArcs Λ) := by
    ext R
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, isRainbow_iff hn h]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  rw [this, Set.ncard_coe_finset, card_image_of_injOn]
  intro o ho o' ho' he
  obtain ⟨hoA, hout⟩ := mem_outerArcs.1 ho
  have hmem : o ∈ belowArcs Λ o' := he ▸ mem_belowArcs.2 ⟨hoA, Or.inl rfl⟩
  exact (mem_belowArcs.1 hmem).2.resolve_right (hout o' (mem_outerArcs.1 ho').1)

/-! ### Lemma 7.2 -/

/-- **Lemma 7.2.** If $n\ge8$, every extremal $\Lambda\vdash[n]$ has at least $3$ rainbows. -/
theorem lemma_7_2 (hn : 8 ≤ n) (h : IsExtremal n Λ) : 3 ≤ {R | IsRainbow Λ R}.ncard := by
  classical
  rw [ncard_rainbows hn h]
  by_contra! hr
  have hE := (isExtremal_iff_isExtremalS Λ).1 h
  have hcard : (Icc 1 n).card = n := by simp
  have hn2 : 2 ≤ (Icc 1 n).card := by lia
  -- each part has at most `r + 1 ≤ 3` elements: its arcs lie below distinct outer arcs
  have hpart : ∀ X ∈ Λ.parts, X.card ≤ 3 := by
    intro X hX
    have hle : (arcsIn X).card ≤ (outerArcs Λ).card := by
      choose! f hf hfa using fun a (ha : a ∈ Arc Λ) ↦ exists_outer_above Λ ha
      refine card_le_card_of_injOn f (fun a ha ↦ hf a (arcsIn_mem_Arc hX ha))
        fun a ha b hb hab ↦ ?_
      have ha' := arcsIn_mem_Arc hX ha
      have hb' := arcsIn_mem_Arc hX hb
      exact (belowArcs_chain hn h (mem_outerArcs.1 (hf b hb')).1 a
        (mem_belowArcs.2 ⟨ha', hab ▸ hfa a ha'⟩) b (mem_belowArcs.2 ⟨hb', hfa b hb'⟩)).resolve_right
        (not_or.2 ⟨not_nested_of_same_part ha hb, not_nested_of_same_part hb ha⟩)
    rw [card_arcsIn] at hle
    lia
  -- so `n ≤ 2 ℓ + 1`, contradicting `ℓ ≤ ⌈n/3⌉`
  have h3 := prop_4_1_iii hn2 hE
  have h4 := prop_4_1_iv hn2 hE
  rw [abs_le, hcard] at h4
  have hodd1 : ellOdd Λ ≤ 1 := by split_ifs at h3 <;> lia
  have hsum : ∑ X ∈ Λ.parts, X.card ≤ 2 * ellEven Λ + 3 * ellOdd Λ := by
    rw [ellEven, ellOdd, evenParts, ← sum_filter_add_sum_filter_not Λ.parts (Even ·.card)]
    simp only [Nat.not_even_iff_odd]
    have e1 := sum_le_card_nsmul (Λ.parts.filter (Even ·.card)) (fun X ↦ X.card) 2 fun X hX ↦ by
      obtain ⟨hX, k, hk⟩ := mem_filter.1 hX
      lia [hpart X hX]
    have e2 := sum_le_card_nsmul (Λ.parts.filter (Odd ·.card)) (fun X ↦ X.card) 3
      fun X hX ↦ hpart X (mem_filter.1 hX).1
    rw [smul_eq_mul] at e1 e2
    lia
  lia [ellEven_add_ellOdd Λ, Λ.sum_card_parts]

/-! ### Lemma 7.3 -/

/-- **Lemma 7.3.** If $n\ge8$ and $1\le k\le n-2$, then $\nu(k+1)+\nu(n-k)<\nu(n)$. -/
theorem lemma_7_3 (hn : 8 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    nu (k + 1) + nu (n - k) < nu n := by
  by_cases hsmall : n ≤ 11
  · interval_cases n <;> interval_cases k <;> decide
  · -- `12 (ν(n) - ν(k+1) - ν(n-k)) ≥ 2k(n-1-k) - 7 - 7 > 0`
    obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 2) := ⟨n - k - 2, by lia⟩
    have d1 := twelve_mul_nu_add_dfun (k + (m + 2))
    have d2 := twelve_mul_nu_add_dfun (k + 1)
    have d3 := twelve_mul_nu_add_dfun (m + 2)
    have e1 := lemma_4_4 (k + (m + 2))
    have e2 := lemma_4_4 (k + 1)
    have e3 := lemma_4_4 (m + 2)
    rw [show k + (m + 2) - k = m + 2 by lia]
    have key : (k + (m + 2)) * (k + (m + 2) + 6) + 7 =
        (k + 1) * (k + 1 + 6) + (m + 2) * (m + 2 + 6) + 2 * k * (m + 1) := by ring
    have hkm : 2 * (k + m) ≤ 2 * k * (m + 1) := by nlinarith
    generalize (k + (m + 2)) * (k + (m + 2) + 6) = A at *
    generalize (k + 1) * (k + 1 + 6) = B at *
    generalize (m + 2) * (m + 2 + 6) = C at *
    generalize 2 * k * (m + 1) = D at *
    lia

/-! ### Rainbows below an arc (repeated Proposition 6.1) -/

/-- Proposition 6.1, applied repeatedly. Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. If
the arc $(i,j)$ is nested under the arc $(p,q)$, then $i+j=p+q$, and $(p+s,q-s)$ is an arc for
every $0\le s\le i-p$. -/
lemma nested_rainbow (hn : 8 ≤ n) (h : IsExtremal n Λ) {a b : ℕ × ℕ} (ha : a ∈ Arc Λ)
    (hb : b ∈ Arc Λ) (hab : Nested a b) :
    a.1 + a.2 = b.1 + b.2 ∧ ∀ s ≤ a.1 - b.1, (b.1 + s, b.2 - s) ∈ Arc Λ := by
  induction hk : a.1 - b.1 using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    -- the arcs strictly above `a`, at or below `b`; pick `c` with the largest left endpoint
    set M := (Arc Λ).filter fun c ↦ Nested a c ∧ (c = b ∨ Nested c b)
    obtain ⟨c, hcM, hcmax⟩ := exists_max_image M Prod.fst ⟨b, mem_filter.2 ⟨hb, hab, Or.inl rfl⟩⟩
    obtain ⟨hc, hac, hcb⟩ := mem_filter.1 hcM
    -- `c` covers `a`
    have hcov : Covers Λ a c := by
      refine ⟨ha, hc, hac.1, hac.2, fun p hp hp' ↦ ?_⟩
      have hpM : p ∈ M := by
        refine mem_filter.2 ⟨hp, ⟨hp'.2.1, hp'.2.2.1⟩, Or.inr ?_⟩
        rcases hcb with rfl | hcb
        · exact ⟨hp'.1, hp'.2.2.2⟩
        · exact ⟨lt_trans hcb.1 hp'.1, lt_trans hp'.2.2.2 hcb.2⟩
      lia [hcmax p hpM]
    obtain ⟨e1, e2⟩ := prop_6_1 hn h hcov
    have hcA := Arc_le_Icc Λ hc
    rcases hcb with rfl | hcb
    · refine ⟨by lia, fun s hs ↦ ?_⟩
      obtain rfl | rfl : s = 0 ∨ s = 1 := by lia
      · simpa using hc
      · rwa [show c.1 + 1 = a.1 by lia, show c.2 - 1 = a.2 by lia]
    · have := hcb.1
      obtain ⟨f1, f2⟩ := ih (c.1 - b.1) (by lia) hc hcb rfl
      refine ⟨by lia, fun s hs ↦ ?_⟩
      rcases Nat.lt_or_ge s (c.1 - b.1 + 1) with h1 | h1
      · exact f2 s (by lia)
      · obtain rfl : s = a.1 - b.1 := by lia
        rwa [show b.1 + (a.1 - b.1) = a.1 by lia, show b.2 - (a.1 - b.1) = a.2 by lia]

/-- Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. If an arc $(i,j)$ is not outer, then
$(i-1,j+1)$ is an arc, and $i\ge2$. -/
lemma arc_above_of_not_outer (hn : 8 ≤ n) (h : IsExtremal n Λ) {a : ℕ × ℕ} (ha : a ∈ Arc Λ)
    (hno : a ∉ outerArcs Λ) : (a.1 - 1, a.2 + 1) ∈ Arc Λ ∧ 1 ≤ a.1 - 1 := by
  obtain ⟨o, ho, rfl | hao⟩ := exists_outer_above Λ ha
  · exact absurd ho hno
  have hoA := (mem_outerArcs.1 ho).1
  obtain ⟨e, hs⟩ := nested_rainbow hn h ha hoA hao
  have := hao.1
  have := (Arc_le_Icc Λ hoA).1
  refine ⟨?_, by lia⟩
  convert hs (a.1 - 1 - o.1) (by lia) using 2 <;> lia

/-! ### Restriction to an interval and subadditivity -/

/-- The arcs of the restriction of $\Lambda$ to a subset $T\subseteq S$ that is convex in $S$
(it contains every element of $S$ between two of its elements) are the arcs of $\Lambda$ with
both endpoints in $T$. -/
lemma Arc_restrict {S T : Finset ℕ} (Λ : Finpartition S) (hT : T ≤ S)
    (hconv : ∀ x ∈ T, ∀ y ∈ T, ∀ z, x < z → z < y → z ∈ S → z ∈ T) :
    Arc (Λ.restrict hT) = (Arc Λ).filter fun a ↦ a.1 ∈ T ∧ a.2 ∈ T := by
  ext a
  simp only [Arc, mem_arcsOf, Finpartition.parts_restrict, mem_erase, mem_image, mem_filter]
  constructor
  · rintro ⟨_, ⟨-, X, hX, rfl⟩, ha⟩
    simp only [mem_arcsIn, mem_inter] at ha
    obtain ⟨⟨ha1, hT1⟩, ⟨ha2, hT2⟩, h12, hno⟩ := ha
    refine ⟨⟨X, hX, mem_arcsIn.2 ⟨ha1, ha2, h12, fun x hx hb ↦ ?_⟩⟩, hT1, hT2⟩
    exact hno x ⟨hx, hconv _ hT1 _ hT2 x hb.1 hb.2 (Λ.le hX hx)⟩ hb
  · rintro ⟨⟨X, hX, ha⟩, h1, h2⟩
    obtain ⟨ha1, ha2, h12, hno⟩ := mem_arcsIn.1 ha
    refine ⟨X ⊓ T, ⟨fun hbot ↦ ?_, X, hX, rfl⟩, mem_arcsIn.2 ⟨mem_inter.2 ⟨ha1, h1⟩,
      mem_inter.2 ⟨ha2, h2⟩, h12, fun x hx ↦ hno x (mem_inter.1 hx).1⟩⟩
    simpa [hbot] using show a.1 ∈ X ⊓ T by simp [ha1, h1]

/-- If no arc of $A_1$ crosses an arc of $A_2$, every chain of $A_1\cup A_2$ is a chain of
$A_1$ or a chain of $A_2$. -/
lemma isChainSeq_union {A₁ A₂ : Finset (ℕ × ℕ)}
    (hcr : ∀ a ∈ A₁, ∀ b ∈ A₂, ¬ Crosses a b) {l : List ℕ} (h : IsChainSeq (A₁ ∪ A₂) l) :
    IsChainSeq A₁ l ∨ IsChainSeq A₂ l := by
  have hl := h.1
  -- consecutive arcs of a chain cross, so they lie on the same side
  have side : ∀ j (hj : j + 3 < l.length), ((l[j], l[j + 2]) ∈ A₁ ↔ (l[j + 1], l[j + 3]) ∈ A₁) := by
    intro j hj
    have c : Crosses (l[j], l[j + 2]) (l[j + 1], l[j + 3]) :=
      Or.inl ⟨h.lt (by lia) (by lia), h.lt (by lia) (by lia), h.lt (by lia) (by lia)⟩
    exact ⟨fun h1 ↦ (mem_union.1 (h.getElem_mem (j + 1) (by lia))).resolve_right
      (hcr _ h1 _ · c), fun h2 ↦ (mem_union.1 (h.getElem_mem j (by lia))).resolve_right
      (hcr _ h2 _ · c.symm)⟩
  have all : ∀ j (hj : j + 2 < l.length), ((l[j], l[j + 2]) ∈ A₁ ↔ (l[0], l[2]) ∈ A₁) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [← side j (by lia), ih (by lia)]
  by_cases h0 : (l[0], l[2]) ∈ A₁
  · exact Or.inl ⟨h.1, h.2.1, fun j hj ↦ (all j hj).2 h0⟩
  · exact Or.inr ⟨h.1, h.2.1, fun j hj ↦
      (mem_union.1 (h.getElem_mem j hj)).resolve_left fun h1 ↦ h0 ((all j hj).1 h1)⟩

/-- If no arc of $A_1$ crosses an arc of $A_2$, every maximal chain of $A_1\cup A_2$ is a
maximal chain of $A_1$ or a maximal chain of $A_2$. -/
lemma isMaxChain_union {A₁ A₂ : Finset (ℕ × ℕ)}
    (hcr : ∀ a ∈ A₁, ∀ b ∈ A₂, ¬ Crosses a b) {l : List ℕ} (h : IsMaxChain (A₁ ∪ A₂) l) :
    IsMaxChain A₁ l ∨ IsMaxChain A₂ l := by
  obtain ⟨hc, hl, hr⟩ := h
  rcases isChainSeq_union hcr hc with h1 | h1
  · exact Or.inl ⟨h1, fun x hx ↦ hl x (hx.mono subset_union_left),
      fun x hx ↦ hr x (hx.mono subset_union_left)⟩
  · exact Or.inr ⟨h1, fun x hx ↦ hl x (hx.mono subset_union_right),
      fun x hx ↦ hr x (hx.mono subset_union_right)⟩

/-- $m_{\mathrm{odd}}(A_1\cup A_2)\le m(A_1)+m(A_2)$ if no arc of $A_1$ crosses an arc of
$A_2$. -/
lemma mOdd_union_le {A₁ A₂ : Finset (ℕ × ℕ)} (hcr : ∀ a ∈ A₁, ∀ b ∈ A₂, ¬ Crosses a b) :
    mOdd (A₁ ∪ A₂) ≤ m A₁ + m A₂ := by
  rw [mOdd_eq_mOddC, m_eq_card_maxChains, m_eq_card_maxChains]
  unfold mOddC
  calc _ ≤ ((maxChains A₁ ∪ maxChains A₂).image fun l ↦ l.toFinset).card := by
        apply card_le_card_of_injOn (fun T ↦ T)
        · intro T hT
          simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hT
          obtain ⟨-, hmax, -⟩ := hT
          simp only [coe_image, coe_union, Set.mem_image, Set.mem_union, mem_coe,
            mem_maxChains]
          exact ⟨T.sort, isMaxChain_union hcr hmax, by simp⟩
        · exact fun _ _ _ _ h ↦ h
    _ ≤ (maxChains A₁ ∪ maxChains A₂).card := card_image_le
    _ ≤ _ := card_union_le _ _

/-! ### Lemma 7.4 -/

/-- A superset of a $3$-crossing set of arcs is $3$-crossing. -/
lemma isThreeCrossing_mono {A B : Finset (ℕ × ℕ)} (hAB : A ⊆ B) (h : IsThreeCrossing A) :
    IsThreeCrossing B := by
  obtain ⟨a, ha, b, hb, c, hc, h'⟩ := h
  exact ⟨a, hAB ha, b, hAB hb, c, hAB hc, h'⟩

/-- If $(a_1,b_1)$ and $(a_2,b_2)$ are outer arcs with $a_1<a_2$, then $b_1<b_2$. -/
lemma outer_right_lt (hAS : IsArcSystem (Arc Λ)) {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : (a₁, b₁) ∈ outerArcs Λ) (h2 : (a₂, b₂) ∈ outerArcs Λ) (h12 : a₁ < a₂) : b₁ < b₂ := by
  rcases lt_trichotomy b₁ b₂ with h | rfl | h
  · exact h
  · exact absurd (Prod.mk.inj (hAS.right_inj _ (mem_outerArcs.1 h1).1 _ (mem_outerArcs.1 h2).1
      rfl)).1 h12.ne
  · exact absurd ⟨h12, h⟩ ((mem_outerArcs.1 h2).2 _ (mem_outerArcs.1 h1).1)

variable (hn : 8 ≤ n) (h : IsExtremal n Λ)
include hn h

/-- The characterization
$a_2=\min\{i\ge a_1 : (i,j)\in\mathsf{Arc}(\Lambda)\text{ for some }j>b_1\}$ in the proof of
Lemma 7.4, in the form of a lower bound. Let $(a_1,b_1)$ be an outer arc such that no outer arc
$(a,b)$ has $a_1<a<a_2$. If $(i,j)\in\mathsf{Arc}(\Lambda)$ with $i\ge a_1$ and $j>b_1$, then
$i\ge a_2$. -/
lemma lemma_7_4_min {a₁ b₁ a₂ : ℕ} (h1 : (a₁, b₁) ∈ outerArcs Λ)
    (hcons : ∀ o ∈ outerArcs Λ, ¬ (a₁ < o.1 ∧ o.1 < a₂)) {i j : ℕ} (hij : (i, j) ∈ Arc Λ)
    (hi : a₁ ≤ i) (hj : b₁ < j) : a₂ ≤ i := by
  classical
  have hAS := isArcSystem_Arc Λ
  by_contra! hlt
  have hex : ∃ t, ∃ u, (t, u) ∈ Arc Λ ∧ a₁ ≤ t ∧ b₁ < u ∧ t < a₂ := ⟨i, j, hij, hi, hj, hlt⟩
  obtain ⟨u, hpu, hp1, hpu1, hp2⟩ := Nat.find_spec hex
  set p := Nat.find hex
  have hpa : a₁ < p := hp1.lt_of_ne fun h' ↦
    hpu1.ne (Prod.mk.inj (hAS.left_inj _ (mem_outerArcs.1 h1).1 _ hpu h')).2
  by_cases hout : (p, u) ∈ outerArcs Λ
  · exact hcons _ hout ⟨hpa, hp2⟩
  · obtain ⟨habove, -⟩ := arc_above_of_not_outer hn h hpu hout
    lia [Nat.find_min' hex ⟨u + 1, habove, by lia, by lia, by lia⟩]

/-- **Lemma 7.4.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. Let $(a_1,b_1),(a_2,b_2)$
be outer arcs with $a_1<a_2$ such that there is no outer arc $(a,b)$ with $a_1<a<a_2$. Then
$a_1<a_2<b_1<b_2$. -/
theorem lemma_7_4 {a₁ b₁ a₂ b₂ : ℕ} (h1 : (a₁, b₁) ∈ outerArcs Λ) (h2 : (a₂, b₂) ∈ outerArcs Λ)
    (h12 : a₁ < a₂) (hcons : ∀ o ∈ outerArcs Λ, ¬ (a₁ < o.1 ∧ o.1 < a₂)) :
    a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂ := by
  classical
  have hAS := isArcSystem_Arc Λ
  have hE := (isExtremal_iff_isExtremalS Λ).1 h
  have hcard : (Icc 1 n).card = n := by simp
  have hA1 := (mem_outerArcs.1 h1).1
  have hA2 := (mem_outerArcs.1 h2).1
  have hb12 := outer_right_lt hAS h1 h2 h12
  have r1 := Arc_le_Icc Λ hA1
  have r2 := Arc_le_Icc Λ hA2
  have hmin := fun {i j : ℕ} ↦ lemma_7_4_min hn h (a₂ := a₂) h1 hcons (i := i) (j := j)
  refine ⟨h12, ?_, hb12⟩
  by_contra! hba
  -- there is an arc starting at `b₁`
  obtain ⟨d, hd⟩ : ∃ d, (b₁, d) ∈ Arc Λ := by
    by_contra! hno
    -- no arc ends at `b₁ + 1` either
    have hno' : ∀ c, (c, b₁ + 1) ∉ Arc Λ := by
      intro c hc
      have hcA : 1 ≤ c ∧ c < b₁ + 1 ∧ b₁ + 1 ≤ n := Arc_le_Icc Λ hc
      rcases lt_trichotomy c a₁ with h3 | rfl | h3
      · exact (mem_outerArcs.1 h1).2 _ hc ⟨h3, by simp⟩
      · exact absurd (Prod.mk.inj (hAS.left_inj _ hA1 _ hc rfl)).2 (by lia)
      · obtain h4 | rfl := (show c ≤ b₁ by lia).lt_or_eq
        · lia [hmin hc h3.le (by lia)]
        · exact hno _ hc
    -- so `b₁ = max` of its part and `b₁ + 1 = min` of its part: merge them
    obtain ⟨Z, hZ, hb1Z⟩ := exists_part (Λ := Λ) (show b₁ ∈ Icc 1 n by rw [mem_Icc]; lia)
    obtain ⟨Y, hY, hb1Y⟩ := exists_part (Λ := Λ) (show b₁ + 1 ∈ Icc 1 n by rw [mem_Icc]; lia)
    have hZmax := le_of_no_arc_right hb1Z fun c hc' ↦ hno c (arcsIn_mem_Arc hZ hc')
    have hYmin := ge_of_no_arc_left hb1Y fun c hc' ↦ hno' c (arcsIn_mem_Arc hY hc')
    have hYZ : Y ≠ Z := by rintro rfl; lia [hZmax _ hb1Y]
    exact merge_contra hE hY hZ hYZ hb1Z hb1Y hZmax hYmin (by lia) (fun x _ hx ↦ by lia)
  -- hence `a₂ = b₁`
  have hdA : 1 ≤ b₁ ∧ b₁ < d ∧ d ≤ n := Arc_le_Icc Λ hd
  have hab : a₂ = b₁ := by lia [hmin hd (by lia) (by lia)]
  -- no arc straddles `a₂`
  have hsplit : ∀ c ∈ Arc Λ, c.2 ≤ a₂ ∨ a₂ ≤ c.1 := by
    intro c hc
    by_contra! hcon
    rcases Nat.lt_or_ge c.1 a₁ with h3 | h3
    · exact (mem_outerArcs.1 h1).2 _ hc ⟨h3, by simp only; lia⟩
    · lia [hmin (show (c.1, c.2) ∈ Arc Λ from hc) h3 (by lia)]
  -- restrict to `[1, a₂]` and `[a₂, n]`
  have hT1 : Icc 1 a₂ ≤ Icc 1 n := Icc_subset_Icc le_rfl (by lia)
  have hT2 : Icc a₂ n ≤ Icc 1 n := Icc_subset_Icc (by lia) le_rfl
  have conv : ∀ {lo hi : ℕ}, ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, ∀ z, x < z → z < y →
      z ∈ Icc 1 n → z ∈ Icc lo hi := fun x hx y hy z h3 h4 _ ↦ by
    rw [mem_Icc] at hx hy ⊢; lia
  set Λ₁ := Λ.restrict hT1
  set Λ₂ := Λ.restrict hT2
  have hA₁ := Arc_restrict Λ hT1 conv
  have hA₂ := Arc_restrict Λ hT2 conv
  have hunion : Arc Λ = Arc Λ₁ ∪ Arc Λ₂ := by
    rw [hA₁, hA₂, ← filter_or]
    refine (filter_true_of_mem fun c hc ↦ ?_).symm
    simp only [mem_Icc]
    lia [Arc_le_Icc Λ hc, hsplit c hc]
  have hdisj : Disjoint (Arc Λ₁) (Arc Λ₂) := by
    rw [hA₁, hA₂, Finset.disjoint_left]
    intro c hc1 hc2
    simp only [mem_filter, mem_Icc] at hc1 hc2
    lia [hAS.lt _ hc1.1]
  have hcr : ∀ c ∈ Arc Λ₁, ∀ e ∈ Arc Λ₂, ¬ Crosses c e := by
    intro c hc e he hce
    rw [hA₁] at hc; rw [hA₂] at he
    simp only [mem_filter, mem_Icc] at hc he
    unfold Crosses at hce; lia
  have hnc : ∀ {B : Finset (ℕ × ℕ)}, B ⊆ Arc Λ → ¬ IsThreeCrossing B :=
    fun hB h3 ↦ hE.1 (isThreeCrossing_mono hB h3)
  have u1 := upper_bound Λ₁ (hnc (by rw [hA₁]; exact filter_subset _ _))
  have u2 := upper_bound Λ₂ (hnc (by rw [hA₂]; exact filter_subset _ _))
  rw [show (Icc 1 a₂).card = a₂ by simp] at u1
  rw [show (Icc a₂ n).card = n - (a₂ - 1) by simp; lia] at u2
  have hmo := mOdd_union_le hcr
  rw [← hunion] at hmo
  have hext := hE.2
  rw [hcard] at hext
  have h73 := lemma_7_3 hn (k := a₂ - 1) (by lia) (by lia)
  rw [show a₂ - 1 + 1 = a₂ by lia] at h73
  lia [show (Arc Λ).card = (Arc Λ₁).card + (Arc Λ₂).card by
    rw [hunion, card_union_of_disjoint hdisj]]

/-! ### Lemma 7.5 -/

omit hn h in
/-- Reflection by $x\mapsto n+1-x$ preserves the nesting order. -/
lemma nested_reflArc {a b : ℕ × ℕ} (ha : a.2 ≤ n) (hb : b.2 ≤ n) (ha' : a.1 ≤ a.2)
    (hb' : b.1 ≤ b.2) :
    Nested (reflArc (n + 1) a) (reflArc (n + 1) b) ↔ Nested a b := by
  unfold Nested reflArc; simp only; lia

omit hn h in
/-- The reflection of an outer arc of $\Lambda$ is an outer arc of the reflection of
$\Lambda$. -/
lemma reflArc_mem_outerArcs_reflectIcc {o : ℕ × ℕ} (ho : o ∈ outerArcs Λ) :
    reflArc (n + 1) o ∈ outerArcs (reflectIcc Λ) := by
  have hoA := (mem_outerArcs.1 ho).1
  refine mem_outerArcs.2 ⟨reflArc_mem_Arc_reflectIcc Λ hoA, fun b hb hnest ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := mem_Arc_reflectIcc Λ hb
  rw [nested_reflArc (Arc_le_Icc Λ hoA).2.2 (Arc_le_Icc Λ hc).2.2
    (Arc_le_Icc Λ hoA).2.1.le (Arc_le_Icc Λ hc).2.1.le] at hnest
  exact (mem_outerArcs.1 ho).2 c hc hnest

/-- **Lemma 7.5 (i).** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. Let
$(a_1,b_1),(a_2,b_2)$ be outer arcs with $a_1<a_2<b_1<b_2$. If an arc $(i,j)$ is nested under
$(a_2,b_2)$, then $i\le b_1$. -/
lemma lemma_7_5_i {a₁ b₁ a₂ b₂ i j : ℕ} (h1 : (a₁, b₁) ∈ outerArcs Λ)
    (h2 : (a₂, b₂) ∈ outerArcs Λ) (o1 : a₁ < a₂) (o2 : a₂ < b₁) (o3 : b₁ < b₂)
    (hij : (i, j) ∈ Arc Λ) (hnest : Nested (i, j) (a₂, b₂)) : i ≤ b₁ := by
  have hE := (isExtremal_iff_isExtremalS Λ).1 h
  have hn' : 8 ≤ (Icc 1 n).card := by simp; lia
  have hAS := isArcSystem_Arc Λ
  have hA1 := (mem_outerArcs.1 h1).1
  have hA2 := (mem_outerArcs.1 h2).1
  unfold Nested at hnest; simp only at hnest
  by_contra hib; push Not at hib
  -- the arcs `(b₁, d)` and `(b₁ + 1, d - 1)` of the rainbow of `(a₂, b₂)`
  obtain ⟨-, hs⟩ := nested_rainbow hn h hij hA2 (by unfold Nested; exact hnest)
  simp only at hs
  have e1 := hs (b₁ - a₂) (by lia)
  have e2 := hs (b₁ - a₂ + 1) (by lia)
  rw [show a₂ + (b₁ - a₂) = b₁ by lia] at e1
  rw [show a₂ + (b₁ - a₂ + 1) = b₁ + 1 by lia,
    show b₂ - (b₁ - a₂ + 1) = b₂ - (b₁ - a₂) - 1 by lia] at e2
  set d := b₂ - (b₁ - a₂)
  have hdA := Arc_le_Icc Λ e2
  simp only at hdA
  -- the parts `X ∋ a₁, b₁, d` and `Y ∋ b₁ + 1, d - 1`
  obtain ⟨X, hX, h1X⟩ := Arc_part Λ hA1
  obtain ⟨X', hX', h2X⟩ := Arc_part Λ e1
  have eX : X' = X :=
    part_eq_of_mem_of_mem hX' hX (mem_arcsIn.1 h2X).1 (mem_arcsIn.1 h1X).2.1
  rw [eX] at h2X
  obtain ⟨Y, hY, hYarc⟩ := Arc_part Λ e2
  have hx1 := mem_arcsIn.1 h1X
  have hx2 := mem_arcsIn.1 h2X
  have hy := mem_arcsIn.1 hYarc
  simp only at hx1 hx2 hy
  have hXY : X ≠ Y := by
    rintro rfl; exact hx2.2.2.2 (b₁ + 1) hy.1 ⟨by lia, by lia⟩
  -- `b₁ + 1 = min Y`
  have hymin : ∀ y ∈ Y, b₁ + 1 ≤ y := ge_of_no_arc_left hy.1 fun y' hy'arc ↦ by
    have hya := mem_arcsIn.1 hy'arc
    simp only at hya
    have hyA := arcsIn_mem_Arc hY hy'arc
    rcases lt_trichotomy y' a₁ with h3 | rfl | h3
    · exact (mem_outerArcs.1 h1).2 _ hyA ⟨h3, by simp only; lia⟩
    · exact ne_of_mem_parts hX hY hXY hx1.1 hya.1 rfl
    · rcases lt_trichotomy y' a₂ with h4 | rfl | h4
      · exact hE.1 ⟨(a₁, b₁), hA1, (y', b₁ + 1), hyA, (a₂, b₂), hA2, h3, h4, o2,
          by lia, by lia⟩
      · lia [(Prod.mk.inj (hAS.left_inj _ hyA _ hA2 rfl)).2]
      · rcases lt_trichotomy y' b₁ with h5 | rfl | h5
        · exact prop_5_1_i hn' hE hA2 hyA e2 h4 (by lia) hy.2.2.1 (by lia)
        · exact ne_of_mem_parts hX hY hXY hx1.2.1 hya.1 rfl
        · lia
  -- `type(X, Y)` starts with two runs of length `≥ 2`, so has at most `3` parts
  have hd' : Disjoint X Y := Λ.disjoint hX hY hXY
  by_cases hlen : 4 ≤ (pairType X Y).length
  · lia [((lemma_5_5 hE (lemma_5_3 hn' hE) hX hY hXY).2.2 hlen).1, first_two_runs_ge' hd' hx1.1
      hx1.2.1 hy.1 hy.2.1 hx1.2.2.1 (by lia) hy.2.2.1 hymin
      (fun x hx hb ↦ hx2.2.2.2 x hx ⟨by lia, by lia⟩) hlen]
  · have hX2 := (lemma_5_4 hE hX hY hXY (by rw [lemma_2_2 Λ hX hY hXY, ite_eq_right hlen])).1
    have := card_le_card
      (show {a₁, b₁, d} ⊆ X by simp [insert_subset_iff, hx1.1, hx1.2.1, hx2.2.1])
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; lia),
      card_pair (by lia)] at this
    lia

/-- **Lemma 7.5.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. Let
$(a_1,b_1),(a_2,b_2)$ be outer arcs with $a_1<a_2<b_1<b_2$. Then
(i) if $(i,j)$ is an arc nested under $(a_2,b_2)$, then $i\le b_1$;
(ii) if $(i,j)$ is an arc nested under $(a_1,b_1)$, then $j\ge a_2$. -/
theorem lemma_7_5 {a₁ b₁ a₂ b₂ : ℕ} (h1 : (a₁, b₁) ∈ outerArcs Λ)
    (h2 : (a₂, b₂) ∈ outerArcs Λ) (o1 : a₁ < a₂) (o2 : a₂ < b₁) (o3 : b₁ < b₂) :
    (∀ i j, (i, j) ∈ Arc Λ → Nested (i, j) (a₂, b₂) → i ≤ b₁) ∧
      (∀ i j, (i, j) ∈ Arc Λ → Nested (i, j) (a₁, b₁) → a₂ ≤ j) := by
  refine ⟨fun i j hij hnest ↦ lemma_7_5_i hn h h1 h2 o1 o2 o3 hij hnest, fun i j hij hnest ↦ ?_⟩
  -- (ii) is (i) for the reflection
  obtain ⟨-, -, hb2⟩ : 1 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ n := Arc_le_Icc Λ (mem_outerArcs.1 h2).1
  obtain ⟨hi, hij', hj⟩ : 1 ≤ i ∧ i < j ∧ j ≤ n := Arc_le_Icc Λ hij
  obtain ⟨hai, hjb⟩ : a₁ < i ∧ j < b₁ := hnest
  lia [lemma_7_5_i hn ((isExtremal_reflectIcc Λ).2 h) (a₁ := n + 1 - b₂) (b₁ := n + 1 - a₂)
    (a₂ := n + 1 - b₁) (b₂ := n + 1 - a₁) (i := n + 1 - j) (j := n + 1 - i)
    (reflArc_mem_outerArcs_reflectIcc h2) (reflArc_mem_outerArcs_reflectIcc h1)
    (by lia) (by lia) (by lia) (reflArc_mem_Arc_reflectIcc Λ hij)
    (show n + 1 - b₁ < n + 1 - j ∧ n + 1 - i < n + 1 - a₁ by lia)]

/-! ### Remark 7.7 and Lemma 7.6 -/

/-- **Remark 7.7** (proved here as a lemma, in one direction). Let $n\ge8$ and let
$\Lambda\vdash[n]$ be extremal. Let $(a_1,b_1),(a_2,b_2),(a_3,b_3)$ be consecutive outer arcs:
$a_1<a_2<a_3$, and no outer arc has its left endpoint strictly between $a_1$ and $a_2$ or strictly
between $a_2$ and $a_3$. Then $a_1<a_2<b_1<a_3<b_2<b_3$. -/
theorem remark_7_7 {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} (h1 : (a₁, b₁) ∈ outerArcs Λ)
    (h2 : (a₂, b₂) ∈ outerArcs Λ) (h3 : (a₃, b₃) ∈ outerArcs Λ) (o12 : a₁ < a₂) (o23 : a₂ < a₃)
    (c12 : ∀ o ∈ outerArcs Λ, ¬ (a₁ < o.1 ∧ o.1 < a₂))
    (c23 : ∀ o ∈ outerArcs Λ, ¬ (a₂ < o.1 ∧ o.1 < a₃)) :
    a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < a₃ ∧ a₃ < b₂ ∧ b₂ < b₃ := by
  have hE := (isExtremal_iff_isExtremalS Λ).1 h
  obtain ⟨-, p1, p2⟩ := lemma_7_4 hn h h1 h2 o12 c12
  obtain ⟨-, q1, q2⟩ := lemma_7_4 hn h h2 h3 o23 c23
  have hA1 := (mem_outerArcs.1 h1).1
  have hA2 := (mem_outerArcs.1 h2).1
  have hA3 := (mem_outerArcs.1 h3).1
  refine ⟨o12, p1, lt_of_not_ge fun h4 ↦ ?_, q1, q2⟩
  obtain h4 | rfl := h4.lt_or_eq
  · exact hE.1 ⟨(a₁, b₁), hA1, (a₂, b₂), hA2, (a₃, b₃), hA3, o12, o23, h4, p2, q2⟩
  · exact hE.not_two_chain (by simp; lia) hA1 hA2 hA3 o12 p1 q1 q2

/-- Every element $x\in[n]$ lies in a part with another element (Proposition 4.1 (i)). -/
lemma exists_other_in_part {x : ℕ} (hx : x ∈ Icc 1 n) :
    ∃ X ∈ Λ.parts, x ∈ X ∧ ∃ y ∈ X, y ≠ x := by
  obtain ⟨X, hX, hxX⟩ := exists_part (Λ := Λ) hx
  exact ⟨X, hX, hxX, exists_mem_ne (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨(card_pos.2 ⟨x, hxX⟩).ne',
    prop_4_1_i (by simp; lia) ((isExtremal_iff_isExtremalS Λ).1 h) X hX⟩) x⟩

/-- Every $x\in[n]$ is an endpoint of an arc: some arc ends at $x$ or some arc starts at $x$. -/
lemma exists_arc_at {x : ℕ} (hx : x ∈ Icc 1 n) :
    (∃ c, (c, x) ∈ Arc Λ) ∨ ∃ e, (x, e) ∈ Arc Λ := by
  obtain ⟨X, hX, hxX, y, hy, hyx⟩ := exists_other_in_part hn h hx
  rcases lt_or_gt_of_ne hyx with hyl | hyr
  · obtain ⟨c, hc, -⟩ := exists_arc_left hxX hy hyl
    exact .inl ⟨c, arcsIn_mem_Arc hX hc⟩
  · obtain ⟨e, he, -⟩ := exists_arc_right hxX hy hyr
    exact .inr ⟨e, arcsIn_mem_Arc hX he⟩

/-- **Lemma 7.6.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. Let
$(a_1,b_1),(a_2,b_2),(a_3,b_3)$ be outer arcs with $a_1<a_2<b_1<a_3<b_2<b_3$. Then
$b_1+1=a_3$. -/
theorem lemma_7_6 {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} (h1 : (a₁, b₁) ∈ outerArcs Λ)
    (h2 : (a₂, b₂) ∈ outerArcs Λ) (h3 : (a₃, b₃) ∈ outerArcs Λ) (o1 : a₁ < a₂) (o2 : a₂ < b₁)
    (o3 : b₁ < a₃) (o4 : a₃ < b₂) (o5 : b₂ < b₃) : b₁ + 1 = a₃ := by
  have hE := (isExtremal_iff_isExtremalS Λ).1 h
  have hAS := isArcSystem_Arc Λ
  have hA1 := (mem_outerArcs.1 h1).1
  have hA2 := (mem_outerArcs.1 h2).1
  have hA3 := (mem_outerArcs.1 h3).1
  obtain ⟨-, -, hb3⟩ : 1 ≤ a₃ ∧ a₃ < b₃ ∧ b₃ ≤ n := Arc_le_Icc Λ hA3
  by_contra hne
  have hlt : b₁ + 1 < a₃ := by lia
  -- `b₁ + 1` is not a singleton: an arc starts or ends at it
  rcases exists_arc_at hn h (x := b₁ + 1) (by rw [mem_Icc]; lia) with ⟨f, hfA⟩ | ⟨e, heA⟩
  · -- an arc `(f, b₁ + 1)`
    obtain ⟨-, hf1, -⟩ := Arc_le_Icc Λ hfA
    rcases lt_trichotomy f a₂ with h4 | rfl | h4
    · rcases lt_trichotomy f a₁ with h5 | rfl | h5
      · exact (mem_outerArcs.1 h1).2 _ hfA ⟨h5, b₁.lt_add_one⟩
      · lia [(Prod.mk.inj (hAS.left_inj _ hA1 _ hfA rfl)).2]
      · exact hE.1 ⟨(a₁, b₁), hA1, (f, b₁ + 1), hfA, (a₂, b₂), hA2, h5, h4, o2, by lia,
          by lia⟩
    · lia [(Prod.mk.inj (hAS.left_inj _ hA2 _ hfA rfl)).2]
    · lia [(lemma_7_5 hn h h2 h3 (by lia) o4 o5).2 f (b₁ + 1) hfA ⟨h4, by simp only; lia⟩]
  · -- an arc `(b₁ + 1, e)`
    obtain ⟨-, he1, -⟩ := Arc_le_Icc Λ heA
    rcases lt_trichotomy e b₂ with h4 | rfl | h4
    · lia [(lemma_7_5 hn h h1 h2 o1 o2 (by lia)).1 (b₁ + 1) e heA ⟨by simp only; lia, h4⟩]
    · lia [(Prod.mk.inj (hAS.right_inj _ hA2 _ heA rfl)).1]
    · rcases lt_trichotomy e b₃ with h5 | rfl | h5
      · exact hE.1 ⟨(a₂, b₂), hA2, (b₁ + 1, e), heA, (a₃, b₃), hA3, by lia, hlt, o4, h4, h5⟩
      · lia [(Prod.mk.inj (hAS.right_inj _ hA3 _ heA rfl)).1]
      · exact (mem_outerArcs.1 h3).2 _ heA ⟨hlt, h5⟩

/-! ### Indexing the outer arcs -/

omit hn h in
/-- The left endpoints $a_1<\dots<a_r$ of the outer arcs, as a sorted list. -/
def outerLefts (Λ : Finpartition (Icc 1 n)) : List ℕ := ((outerArcs Λ).image Prod.fst).sort

/-- The right endpoint $j$ of the arc $(x,j)$ starting at $x$, if there is one (arcs have
distinct left endpoints). -/
def rightOf (Λ : Finpartition (Icc 1 n)) (x : ℕ) : ℕ := ((Arc Λ).filter (·.1 = x)).sup Prod.snd

/-- $r$, the number of outer arcs of $\Lambda$ (the number of rainbows, by
`ncard_rainbows`). -/
def numOuter (Λ : Finpartition (Icc 1 n)) : ℕ := (outerArcs Λ).card

/-- $a_k$, the left endpoint of the $k$-th outer arc for $1\le k\le r$, where the outer arcs are
ordered by their left endpoints; and $a_{r+1}=n$. -/
def oa (Λ : Finpartition (Icc 1 n)) (k : ℕ) : ℕ := (outerLefts Λ).getD (k - 1) n

/-- $b_k$, the right endpoint of the $k$-th outer arc for $1\le k\le r$; and $b_0=1$. -/
def ob (Λ : Finpartition (Icc 1 n)) (k : ℕ) : ℕ := if k = 0 then 1 else rightOf Λ (oa Λ k)

omit hn h in
/-- If $(x,y)\in\mathsf{Arc}(\Lambda)$, then `rightOf Λ x = y`. -/
lemma rightOf_eq {x y : ℕ} (hxy : (x, y) ∈ Arc Λ) : rightOf Λ x = y := by
  have hAS := isArcSystem_Arc Λ
  rw [rightOf, show (Arc Λ).filter (·.1 = x) = {(x, y)} from eq_singleton_iff_unique_mem.2
    ⟨mem_filter.2 ⟨hxy, rfl⟩, fun c hc ↦
      hAS.left_inj _ (mem_filter.1 hc).1 _ hxy (mem_filter.1 hc).2⟩, sup_singleton]

omit hn h in
/-- There are $r$ left endpoints $a_1,\dots,a_r$. -/
lemma length_outerLefts : (outerLefts Λ).length = numOuter Λ := by
  rw [outerLefts, length_sort, numOuter, card_image_of_injOn fun _ ha _ hb ↦
    (isArcSystem_Arc Λ).left_inj _ (mem_outerArcs.1 ha).1 _ (mem_outerArcs.1 hb).1]

omit hn h in
/-- The list $a_1,\dots,a_r$ is strictly increasing. -/
lemma outerLefts_pairwise : (outerLefts Λ).Pairwise (· < ·) := (sortedLT_sort _).pairwise

omit hn h in
/-- $x$ is one of $a_1,\dots,a_r$ if and only if some outer arc starts at $x$. -/
lemma mem_outerLefts {x : ℕ} : x ∈ outerLefts Λ ↔ ∃ y, (x, y) ∈ outerArcs Λ := by
  simp [outerLefts]

omit hn h in
/-- For $1\le k\le r$, $(a_k,b_k)$ is an outer arc. -/
lemma oa_mem_outer {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ numOuter Λ) :
    (oa Λ k, ob Λ k) ∈ outerArcs Λ := by
  have hlen := length_outerLefts (Λ := Λ)
  obtain ⟨y, hy⟩ := mem_outerLefts.1 (show oa Λ k ∈ outerLefts Λ by
    rw [oa, List.getD_eq_getElem _ _ (by lia)]; exact List.getElem_mem _)
  rwa [ob, ite_eq_right (by lia), rightOf_eq (mem_outerArcs.1 hy).1]

omit hn h in
/-- $a_k<a_{k'}$ for $1\le k<k'\le r$. -/
lemma oa_lt_oa {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k < k') (hk' : k' ≤ numOuter Λ) :
    oa Λ k < oa Λ k' := by
  have hlen := length_outerLefts (Λ := Λ)
  unfold oa
  rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
  exact List.pairwise_iff_getElem.1 outerLefts_pairwise _ _ (by lia) (by lia) (by lia)

omit hn h in
private lemma oa_le_oa {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') (hk' : k' ≤ numOuter Λ) :
    oa Λ k ≤ oa Λ k' := by
  obtain rfl | h := hkk'.eq_or_lt
  exacts [le_rfl, (oa_lt_oa hk h hk').le]

omit hn h in
/-- $a_{r+1}=n$. -/
lemma oa_succ_numOuter : oa Λ (numOuter Λ + 1) = n := by
  rw [oa, List.getD_eq_default _ _ (by rw [length_outerLefts]; lia)]

omit hn h in
/-- Every outer arc is $(a_k,b_k)$ for some $1\le k\le r$. -/
lemma outer_eq_oa {o : ℕ × ℕ} (ho : o ∈ outerArcs Λ) :
    ∃ k, 1 ≤ k ∧ k ≤ numOuter Λ ∧ o = (oa Λ k, ob Λ k) := by
  obtain ⟨t, ht, hto⟩ := List.getElem_of_mem (mem_outerLefts.2 ⟨o.2, ho⟩)
  have hlen := length_outerLefts (Λ := Λ)
  refine ⟨t + 1, by lia, by lia, ?_⟩
  have e : oa Λ (t + 1) = o.1 := by rw [oa, Nat.add_sub_cancel, List.getD_eq_getElem _ _ ht, hto]
  rw [ob, ite_eq_right (by lia), e, rightOf_eq (mem_outerArcs.1 ho).1]

omit hn h in
/-- For $1\le k<r$, the outer arcs $(a_k,b_k)$ and $(a_{k+1},b_{k+1})$ are consecutive: no outer
arc has its left endpoint strictly between $a_k$ and $a_{k+1}$. -/
lemma outer_consecutive {k : ℕ} (hk : 1 ≤ k) (hkr : k < numOuter Λ) :
    ∀ o ∈ outerArcs Λ, ¬ (oa Λ k < o.1 ∧ o.1 < oa Λ (k + 1)) := by
  rintro o ho ⟨h1, h2⟩
  obtain ⟨m, hm1, hmr, rfl⟩ := outer_eq_oa ho
  rcases lt_trichotomy m k with h3 | rfl | h3
  · exact (oa_lt_oa hm1 h3 hkr.le).not_gt h1
  · exact h1.false
  · obtain h4 | rfl := (show k + 1 ≤ m from h3).lt_or_eq
    · exact (oa_lt_oa (by lia) h4 hmr).not_gt h2
    · exact h2.false

omit hn h in
/-- $b_k<b_{k'}$ for $1\le k<k'\le r$. -/
lemma ob_lt_ob {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k < k') (hk' : k' ≤ numOuter Λ) :
    ob Λ k < ob Λ k' :=
  outer_right_lt (isArcSystem_Arc Λ) (oa_mem_outer hk (by lia))
    (oa_mem_outer (by lia) hk') (oa_lt_oa hk hkk' hk')

omit hn h in
/-- $b_0=1$. -/
lemma ob_zero : ob Λ 0 = 1 := by simp [ob]

omit hn h in
/-- $1\le a_k<b_k\le n$ for $1\le k\le r$. -/
lemma oa_ob_bounds {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) :
    1 ≤ oa Λ k ∧ oa Λ k < ob Λ k ∧ ob Λ k ≤ n :=
  Arc_le_Icc Λ (mem_outerArcs.1 (oa_mem_outer hk hkr)).1

omit hn h in
private lemma ob_le_ob {k k' : ℕ} (hkk' : k ≤ k') (hk' : k' ≤ numOuter Λ) :
    ob Λ k ≤ ob Λ k' := by
  obtain rfl | h := hkk'.eq_or_lt
  · exact le_rfl
  obtain rfl | hk := k.eq_zero_or_pos
  · rw [ob_zero]; exact (oa_ob_bounds h hk').1.trans (oa_ob_bounds h hk').2.1.le
  · exact (ob_lt_ob hk h hk').le

/-- Consecutive outer arcs cross (Lemma 7.4): $a_{k+1}<b_k<b_{k+1}$ for $1\le k<r$. -/
lemma oa_cross {k : ℕ} (hk : 1 ≤ k) (hkr : k < numOuter Λ) :
    oa Λ (k + 1) < ob Λ k ∧ ob Λ k < ob Λ (k + 1) :=
  (lemma_7_4 hn h (oa_mem_outer hk hkr.le) (oa_mem_outer (by lia) hkr)
    (oa_lt_oa hk (by lia) hkr) (outer_consecutive hk hkr)).2

/-- $b_{k-1}+1=a_{k+1}$ for $2\le k<r$ (Remark 7.7 and Lemma 7.6). -/
lemma ob_succ_eq {k : ℕ} (hk : 2 ≤ k) (hkr : k < numOuter Λ) :
    ob Λ (k - 1) + 1 = oa Λ (k + 1) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by lia⟩
  rw [Nat.add_sub_cancel]
  have h1 := oa_mem_outer (Λ := Λ) (k := k) (by lia) (by lia)
  have h2 := oa_mem_outer (Λ := Λ) (k := k + 1) (by lia) hkr.le
  have h3 := oa_mem_outer (Λ := Λ) (k := k + 1 + 1) (by lia) hkr
  obtain ⟨p1, p2, p3, p4, p5⟩ := remark_7_7 hn h h1 h2 h3 (oa_lt_oa (by lia) k.lt_add_one hkr.le)
    (oa_lt_oa (by lia) (k + 1).lt_add_one hkr) (outer_consecutive (by lia) (by lia))
    (outer_consecutive (by lia) hkr)
  exact lemma_7_6 hn h h1 h2 h3 p1 p2 p3 p4 p5

/-- An arc lies at or below at most one outer arc. Indeed, the arcs at or below an outer arc
$(a,b)$ have endpoint sum $a+b$ (`nested_rainbow`), and distinct outer arcs have distinct
endpoint sums. -/
lemma outer_above_unique {c o o' : ℕ × ℕ} (hc : c ∈ Arc Λ) (ho : o ∈ outerArcs Λ)
    (ho' : o' ∈ outerArcs Λ) (h1 : c = o ∨ Nested c o) (h2 : c = o' ∨ Nested c o') : o = o' := by
  have hAS := isArcSystem_Arc Λ
  have sum : ∀ {q}, q ∈ outerArcs Λ → (c = q ∨ Nested c q) → c.1 + c.2 = q.1 + q.2 := by
    rintro q hq (rfl | h3)
    · rfl
    · exact (nested_rainbow hn h hc (mem_outerArcs.1 hq).1 h3).1
  have s1 := sum ho h1
  have s2 := sum ho' h2
  rcases lt_trichotomy o.1 o'.1 with h3 | h3 | h3
  · lia [outer_right_lt hAS (a₁ := o.1) (b₁ := o.2) (a₂ := o'.1) (b₂ := o'.2) ho ho' h3]
  · exact hAS.left_inj _ (mem_outerArcs.1 ho).1 _ (mem_outerArcs.1 ho').1 h3
  · lia [outer_right_lt hAS (a₁ := o'.1) (b₁ := o'.2) (a₂ := o.1) (b₂ := o.2) ho' ho h3]

/-- $r\ge3$: there are at least $3$ outer arcs (Lemma 7.2 and `ncard_rainbows`). -/
lemma numOuter_ge_three : 3 ≤ numOuter Λ := by
  simpa only [numOuter, ncard_rainbows hn h] using lemma_7_2 hn h

/-- **Remark 7.9.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. Then $a_1=1$ and
$b_r=n$. -/
theorem remark_7_9 : oa Λ 1 = 1 ∧ ob Λ (numOuter Λ) = n := by
  have hr := numOuter_ge_three hn h
  -- the arc starting at `1` and the arc ending at `n`
  constructor
  · obtain ⟨c, hc⟩ := (exists_arc_at hn h (x := 1) (by simp; lia)).resolve_left
      fun ⟨c, hc⟩ ↦ by lia [Arc_le_Icc Λ hc]
    obtain ⟨o, ho, hco⟩ := exists_outer_above Λ hc
    obtain ⟨k, hk1, hkr, rfl⟩ := outer_eq_oa ho
    have hle : oa Λ k ≤ 1 := hco.elim (fun h3 ↦ (Prod.mk.inj h3).1.ge) (fun h3 ↦ h3.1.le)
    obtain rfl | hk := hk1.eq_or_lt
    · exact le_antisymm hle (oa_ob_bounds le_rfl hkr).1
    · exact absurd (oa_ob_bounds le_rfl (by lia)).1 ((oa_lt_oa le_rfl hk hkr).trans_le hle).not_ge
  · obtain ⟨c, hc⟩ := (exists_arc_at hn h (x := n) (by simp; lia)).resolve_right
      fun ⟨c, hc⟩ ↦ by lia [Arc_le_Icc Λ hc]
    obtain ⟨o, ho, hco⟩ := exists_outer_above Λ hc
    obtain ⟨k, hk1, hkr, rfl⟩ := outer_eq_oa ho
    have hge : n ≤ ob Λ k := hco.elim (fun h3 ↦ (Prod.mk.inj h3).2.le) (fun h3 ↦ h3.2.le)
    obtain rfl | hk := hkr.eq_or_lt
    · exact le_antisymm (oa_ob_bounds hk1 le_rfl).2.2 hge
    · exact absurd (hge.trans_lt (ob_lt_ob hk1 hk le_rfl))
        (oa_ob_bounds (by lia) le_rfl).2.2.not_gt

/-! ### Lemma 7.8 -/

/-- Condition (iii) of Lemma 7.8 for the arc $(i,j)$: $a_k\le i<j\le b_k$. -/
def InRainbow (Λ : Finpartition (Icc 1 n)) (k : ℕ) (c : ℕ × ℕ) : Prop :=
  oa Λ k ≤ c.1 ∧ c.1 < c.2 ∧ c.2 ≤ ob Λ k

omit hn h in
/-- For an arc $c$ and $1\le k\le r$, condition (iii) of Lemma 7.8 holds if and only if $c$ is
$(a_k,b_k)$ or nested under $(a_k,b_k)$. -/
lemma inRainbow_iff_below {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) {c : ℕ × ℕ}
    (hc : c ∈ Arc Λ) : InRainbow Λ k c ↔ (c = (oa Λ k, ob Λ k) ∨ Nested c (oa Λ k, ob Λ k)) := by
  have hAS := isArcSystem_Arc Λ
  have ho := (mem_outerArcs.1 (oa_mem_outer hk hkr)).1
  have hb := oa_ob_bounds (Λ := Λ) hk hkr
  unfold InRainbow Nested
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases eq_or_lt_of_le h1 with h4 | h4
    · left; exact hAS.left_inj _ hc _ ho h4.symm
    · rcases eq_or_lt_of_le h3 with h5 | h5
      · simp [hAS.right_inj _ hc _ ho h5] at h4
      · right; exact ⟨h4, h5⟩
  · rintro (rfl | ⟨h4, h5⟩)
    · simp only; lia
    · simp only at h4 h5; lia [hAS.lt _ hc]

/-- Condition (iii) of Lemma 7.8 holds for at most one $1\le k\le r$. -/
lemma inRainbow_unique {k k' : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) (hk' : 1 ≤ k')
    (hkr' : k' ≤ numOuter Λ) {c : ℕ × ℕ} (hc : c ∈ Arc Λ) (h1 : InRainbow Λ k c)
    (h2 : InRainbow Λ k' c) : k = k' := by
  obtain ⟨e, -⟩ := Prod.mk.inj (outer_above_unique hn h hc (oa_mem_outer hk hkr)
    (oa_mem_outer hk' hkr') ((inRainbow_iff_below hk hkr hc).1 h1)
    ((inRainbow_iff_below hk' hkr' hc).1 h2))
  by_contra hne
  rcases lt_or_gt_of_ne hne with h3 | h3
  · exact (oa_lt_oa hk h3 hkr').ne e
  · exact (oa_lt_oa hk' h3 hkr).ne' e

omit hn h in
/-- Condition (iii) of Lemma 7.8 holds for some $1\le k\le r$. -/
lemma inRainbow_exists {c : ℕ × ℕ} (hc : c ∈ Arc Λ) :
    ∃ k, 1 ≤ k ∧ k ≤ numOuter Λ ∧ InRainbow Λ k c := by
  obtain ⟨o, ho, hco⟩ := exists_outer_above Λ hc
  obtain ⟨k, hk1, hkr, rfl⟩ := outer_eq_oa ho
  exact ⟨k, hk1, hkr, (inRainbow_iff_below hk1 hkr hc).2 hco⟩

/-- (iii) $\Rightarrow$ (i) and (ii) in Lemma 7.8: if $a_k\le i<j\le b_k$, then $i<a_{k+1}$ and
$b_{k-1}<j$. -/
lemma inRainbow_bounds {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) {c : ℕ × ℕ}
    (hc : c ∈ Arc Λ) (hin : InRainbow Λ k c) :
    c.1 < oa Λ (k + 1) ∧ ob Λ (k - 1) < c.2 := by
  have hcb := Arc_le_Icc Λ hc
  refine ⟨?_, ?_⟩
  · obtain rfl | hkr' := hkr.eq_or_lt
    · rw [oa_succ_numOuter]; lia
    · by_contra! hge
      lia [inRainbow_unique hn h hk hkr (by lia) hkr' hc hin
        ⟨hge, hin.2.1, hin.2.2.trans (ob_lt_ob hk k.lt_add_one hkr').le⟩]
  · obtain rfl | hk' := hk.eq_or_lt
    · rw [ob_zero]; lia
    · by_contra! hle
      lia [inRainbow_unique hn h hk hkr (by lia) (by lia) hc hin
        ⟨(oa_le_oa (by lia) (Nat.sub_le k 1) hkr).trans hin.1, hin.2.1, hle⟩]

/-- **Lemma 7.8.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal, with outer arcs
$(a_1,b_1),\dots,(a_r,b_r)$, $a_1<\dots<a_r$, and set $a_{r+1}=n$, $b_0=1$. Let
$(i,j)\in\mathsf{Arc}(\Lambda)$. For $1\le k\le r$, the conditions
(i) $a_k\le i<a_{k+1}$,
(ii) $b_{k-1}<j\le b_k$,
(iii) $a_k\le i<j\le b_k$
are equivalent. There is a unique $1\le k\le r$ satisfying them, and for this $k$,
$i-a_k=b_k-j$. -/
theorem lemma_7_8 {i j : ℕ} (hij : (i, j) ∈ Arc Λ) :
    (∀ k, 1 ≤ k → k ≤ numOuter Λ →
      ((oa Λ k ≤ i ∧ i < oa Λ (k + 1)) ↔ InRainbow Λ k (i, j)) ∧
      ((ob Λ (k - 1) < j ∧ j ≤ ob Λ k) ↔ InRainbow Λ k (i, j))) ∧
    ∃ k, 1 ≤ k ∧ k ≤ numOuter Λ ∧ InRainbow Λ k (i, j) ∧
      (∀ k', 1 ≤ k' → k' ≤ numOuter Λ → InRainbow Λ k' (i, j) → k' = k) ∧
      i - oa Λ k = ob Λ k - j := by
  obtain ⟨m, hm1, hmr, hm⟩ := inRainbow_exists hij
  obtain ⟨b1, b2⟩ : i < oa Λ (m + 1) ∧ ob Λ (m - 1) < j := inRainbow_bounds hn h hm1 hmr hij hm
  have ⟨hmin, hlt, hmax⟩ : oa Λ m ≤ i ∧ i < j ∧ j ≤ ob Λ m := hm
  refine ⟨fun k hk hkr ↦ ⟨⟨fun ⟨h1, h2⟩ ↦ ?_, fun hk' ↦ ?_⟩, ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hk' ↦ ?_⟩⟩,
    m, hm1, hmr, hm, fun k' hk' hkr' hin ↦ inRainbow_unique hn h hk' hkr' hm1 hmr hij hin hm, ?_⟩
  · -- (i) ⇒ (iii): the intervals `[a_k, a_{k+1})` are disjoint
    suffices k = m by subst this; exact hm
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · lia [oa_le_oa (Λ := Λ) (show 1 ≤ k + 1 by lia) h3 hmr]
    · lia [oa_le_oa (Λ := Λ) (show 1 ≤ m + 1 by lia) h3 hkr]
  · exact ⟨hk'.1, (inRainbow_bounds hn h hk hkr hij hk').1⟩
  · -- (ii) ⇒ (iii): the intervals `(b_{k-1}, b_k]` are disjoint
    suffices k = m by subst this; exact hm
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · lia [ob_le_ob (Λ := Λ) (show k ≤ m - 1 by lia) (by lia)]
    · lia [ob_le_ob (Λ := Λ) (show m ≤ k - 1 by lia) (by lia)]
  · exact ⟨(inRainbow_bounds hn h hk hkr hij hk').2, hk'.2.2⟩
  · -- `i - a_m = b_m - j`
    obtain h3 | h3 := (inRainbow_iff_below hm1 hmr hij).1 hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3; lia
    · lia [(nested_rainbow hn h hij (mem_outerArcs.1 (oa_mem_outer hm1 hmr)).1 h3).1]

/-! ### Adding an arc $(x,y)$ -/

omit hn h in
/-- $\mathsf{Cr}$ is monotone: $A\subseteq B$ implies $\mathsf{Cr}(A)\subseteq\mathsf{Cr}(B)$. -/
lemma Cr_mono {A B : Finset (ℕ × ℕ)} (hAB : A ⊆ B) : Cr A ⊆ Cr B := by
  intro v hv
  obtain ⟨j, l, h1, h2, h3⟩ := mem_Cr.1 hv
  exact mem_Cr.2 ⟨j, l, hAB h1, hAB h2, h3⟩

omit hn h in
/-- For an arc system $A$ without $2$-chains, $m_{\mathrm{odd}}(A)=\lvert\mathsf{Cr}(A)\rvert$:
every maximal chain is a $1$-chain, i.e. a single crossing. -/
lemma mOdd_eq_card_Cr {A : Finset (ℕ × ℕ)} (hA : IsArcSystem A)
    (hno : ∀ l, IsChainSeq A l → l.length = 4) : mOdd A = (Cr A).card := by
  have hE : crEdges A = ∅ := eq_empty_iff_forall_notMem.2 fun ⟨_, _⟩ he ↦ by
    obtain ⟨-, -, -, _, _, hc⟩ := mem_crEdges.1 he
    simpa using hno _ hc
  rw [← m_add_card_crEdges hA, hE, card_empty, add_zero, mOdd, m]
  congr 1
  ext l
  exact and_iff_left_of_imp fun hl ↦ by rw [chainLength, hno l hl.1]; decide

/-- Adding a missing arc contradicts extremality. Let $n\ge8$ and let $\Lambda\vdash[n]$ be
extremal. Let $x<y$ with $(x,y)\notin\mathsf{Arc}(\Lambda)$, where $x=\max Z$ and $y=\min Y$ for
parts $Z,Y\in\Lambda$. Then $\mathsf{Arc}(\Lambda)\cup\{(x,y)\}$ has a $3$-crossing or a
$2$-chain. (Otherwise merging $Z$ and $Y$ adds the arc $(x,y)$ and does not decrease
$m_{\mathrm{odd}}$.) -/
lemma add_arc_contra {x y : ℕ} (hxy : x < y) (hnot : (x, y) ∉ Arc Λ) {Z Y : Finset ℕ}
    (hZ : Z ∈ Λ.parts) (hY : Y ∈ Λ.parts) (hxZ : x ∈ Z) (hyY : y ∈ Y)
    (hZmax : ∀ z ∈ Z, z ≤ x) (hYmin : ∀ w ∈ Y, y ≤ w)
    (h3 : ¬ IsThreeCrossing (insert (x, y) (Arc Λ)))
    (h2 : ∀ l, IsChainSeq (insert (x, y) (Arc Λ)) l → l.length = 4) : False := by
  have hE := (isExtremal_iff_isExtremalS Λ).1 h
  have hYZ : Y ≠ Z := by rintro rfl; lia [hZmax y hyY]
  set Λ' := mergeParts Λ hY hZ hYZ
  have hA' := Arc_mergeParts Λ hY hZ hYZ hxZ hyY hZmax hYmin hxy
  have hub := upper_bound Λ' (by rwa [IsThreeNoncrossing, hA'])
  have hm' := mOdd_eq_card_Cr (A := Arc Λ') (isArcSystem_Arc Λ') (by rwa [hA'])
  have hmle := mOdd_le_m (Arc Λ')
  rw [hA'] at hm' hmle
  rw [hA', card_insert_of_notMem hnot] at hub
  lia [hE.2, card_le_card (Cr_mono (subset_insert (x, y) (Arc Λ))),
    mOdd_eq_card_Cr (A := Arc Λ) (isArcSystem_Arc Λ)
      fun _ hl ↦ hE.no_two_chain (by simp; lia) hl]

/-! ### Lemma 7.10 -/

/-- Arcs in the same rainbow do not cross: if two arcs both satisfy condition (iii) of
Lemma 7.8 for the same $k$, they do not cross. -/
lemma not_crosses_same_rainbow {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) {c c' : ℕ × ℕ}
    (hc : c ∈ Arc Λ) (hc' : c' ∈ Arc Λ) (h1 : InRainbow Λ k c) (h2 : InRainbow Λ k c') :
    ¬ Crosses c c' := by
  have := belowArcs_chain hn h (mem_outerArcs.1 (oa_mem_outer hk hkr)).1 c
    (mem_belowArcs.2 ⟨hc, (inRainbow_iff_below hk hkr hc).1 h1⟩) c'
    (mem_belowArcs.2 ⟨hc', (inRainbow_iff_below hk hkr hc').1 h2⟩)
  unfold Crosses Nested at *
  rcases this with rfl | h3 | h3 <;> lia

/-- The arcs of rainbow $k$ are $(a_k+t,b_k-t)$ with $t<\min(a_{k+1}-a_k,b_k-b_{k-1})$: if an
arc $c=(i,j)$ satisfies $a_k\le i<j\le b_k$, then $c=(a_k+t,b_k-t)$ for $t=i-a_k$, and
$t<a_{k+1}-a_k$ and $t<b_k-b_{k-1}$. -/
lemma inRainbow_form {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) {c : ℕ × ℕ} (hc : c ∈ Arc Λ)
    (hin : InRainbow Λ k c) :
    c = (oa Λ k + (c.1 - oa Λ k), ob Λ k - (c.1 - oa Λ k)) ∧
      c.1 - oa Λ k < oa Λ (k + 1) - oa Λ k ∧ c.1 - oa Λ k < ob Λ k - ob Λ (k - 1) := by
  obtain ⟨-, m, hm1, hmr, hm, -, hid⟩ := lemma_7_8 hn h (i := c.1) (j := c.2) hc
  obtain rfl := inRainbow_unique hn h hk hkr hm1 hmr hc hin hm
  obtain ⟨b1, b2⟩ := inRainbow_bounds hn h hk hkr hc hin
  obtain ⟨h1, h2, h3⟩ := hin
  exact ⟨Prod.ext (by simp only; lia) (by simp only; lia), by lia, by lia⟩

/-- Lemma 7.10, middle case $2\le k\le r-1$: with $p=\min(a_{k+1}-a_k,b_k-b_{k-1})$, the last
arc $(a_k+p-1,b_k-p+1)$ of rainbow $k$ exists. -/
lemma lemma_7_10_middle {k : ℕ} (hk : 2 ≤ k) (hkr : k < numOuter Λ) :
    let p := min (oa Λ (k + 1) - oa Λ k) (ob Λ k - ob Λ (k - 1))
    (oa Λ k + (p - 1), ob Λ k - (p - 1)) ∈ Arc Λ := by
  intro p
  have hE := (isExtremal_iff_isExtremalS Λ).1 h
  have hk1 : 1 ≤ k := by lia
  -- the outer arcs `k - 1, k, k + 1` and the relations between them
  have o1 := oa_lt_oa (Λ := Λ) (show 1 ≤ k - 1 by lia) (show k - 1 < k by lia) hkr.le
  have o2 := oa_lt_oa (Λ := Λ) hk1 (show k < k + 1 by lia) hkr
  obtain ⟨c1, c2⟩ := oa_cross hn h (k := k - 1) (by lia) (by lia)
  rw [show k - 1 + 1 = k by lia] at c1 c2
  obtain ⟨c3, c4⟩ := oa_cross hn h hk1 hkr
  have hsucc := ob_succ_eq hn h hk hkr
  -- `b_{k-2} < a_k` and `b_k < a_{k+2}`
  have hlow : ob Λ (k - 2) < oa Λ k := by
    obtain rfl | hk3 := hk.eq_or_lt
    · rw [ob_zero]
      exact (oa_ob_bounds le_rfl (by lia)).1.trans_lt (oa_lt_oa le_rfl one_lt_two hkr.le)
    · have := ob_succ_eq hn h (k := k - 1) (by lia) (by lia)
      rw [show k - 1 - 1 = k - 2 by lia, show k - 1 + 1 = k by lia] at this; lia
  have hhigh : ob Λ k < oa Λ (k + 2) := by
    obtain he | hlt := (show k + 1 ≤ numOuter Λ from hkr).eq_or_lt
    · rw [show k + 2 = numOuter Λ + 1 by lia, oa_succ_numOuter]
      exact (ob_lt_ob hk1 k.lt_add_one hkr).trans_le (oa_ob_bounds (by lia) hkr).2.2
    · have := ob_succ_eq hn h (k := k + 1) (by lia) hlt
      rw [Nat.add_sub_cancel] at this
      exact Nat.lt_of_succ_le this.le
  have hp1 : 1 ≤ p := by simp only [p]; lia
  set x := oa Λ k + (p - 1)
  set y := ob Λ k - (p - 1)
  have hx1 : oa Λ k ≤ x := by simp [x]
  have hx2 : x ≤ ob Λ (k - 1) := by simp only [x, p]; lia
  have hy1 : oa Λ (k + 1) ≤ y := by simp only [y, p]; lia
  have hy2 : y ≤ ob Λ k := by simp [y]
  by_contra hnot
  -- no arc starts at `x` and no arc ends at `y`
  have hxs : ∀ w, (x, w) ∉ Arc Λ := fun w hw ↦ by
    have hin := ((lemma_7_8 hn h hw).1 k hk1 hkr.le).1.1 ⟨hx1, by lia⟩
    obtain ⟨he, -, -⟩ := inRainbow_form hn h hk1 hkr.le hw hin
    simp only [show x - oa Λ k = p - 1 by lia] at he
    exact hnot (he ▸ hw)
  have hye : ∀ v, (v, y) ∉ Arc Λ := fun v hv ↦ by
    have hin := ((lemma_7_8 hn h hv).1 k hk1 hkr.le).2.1 ⟨by lia, hy2⟩
    obtain ⟨h1, h2⟩ : v = oa Λ k + (v - oa Λ k) ∧ y = ob Λ k - (v - oa Λ k) :=
      Prod.mk.inj (inRainbow_form hn h hk1 hkr.le hv hin).1
    exact hnot (by rwa [show x = v by lia])
  -- the parts of `x` and `y`
  have hb := oa_ob_bounds (Λ := Λ) hk1 hkr.le
  obtain ⟨Z, hZ, hxZ⟩ := exists_part (Λ := Λ) (show x ∈ Icc 1 n by rw [mem_Icc]; lia)
  obtain ⟨Y, hY, hyY⟩ := exists_part (Λ := Λ) (show y ∈ Icc 1 n by rw [mem_Icc]; lia)
  have hZmax := le_of_no_arc_right hxZ fun w hw ↦ hxs w (arcsIn_mem_Arc hZ hw)
  have hYmin := ge_of_no_arc_left hyY fun v hv ↦ hye v (arcsIn_mem_Arc hY hv)
  -- arcs crossing `(x, y)` from the left lie in rainbow `k - 1`, from the right in `k + 1`
  have left : ∀ u v, (u, v) ∈ Arc Λ → u < x → x < v → v < y → InRainbow Λ (k - 1) (u, v) := by
    intro u v hc h1 h2 h3
    obtain ⟨m, hm1, hmr, hm⟩ := inRainbow_exists hc
    suffices m = k - 1 by subst this; exact hm
    have hm' : oa Λ m ≤ u ∧ u < v ∧ v ≤ ob Λ m := hm
    have hmk : m ≤ k := by
      by_contra! hc'
      lia [oa_le_oa (Λ := Λ) (show 1 ≤ k + 1 by lia) hc' hmr]
    have hmk' : k - 1 ≤ m := by
      by_contra! hc'
      lia [ob_le_ob (Λ := Λ) (show m ≤ k - 2 by lia) (by lia)]
    obtain rfl | hlt := hmk.eq_or_lt
    · have := congrArg Prod.snd (inRainbow_form hn h hk1 hkr.le hc hm).1
      simp only at this
      lia
    · lia
  have right : ∀ u v, (u, v) ∈ Arc Λ → x < u → u < y → y < v → InRainbow Λ (k + 1) (u, v) := by
    intro u v hc h1 h2 h3
    obtain ⟨m, hm1, hmr, hm⟩ := inRainbow_exists hc
    suffices m = k + 1 by subst this; exact hm
    have hm' : oa Λ m ≤ u ∧ u < v ∧ v ≤ ob Λ m := hm
    have b1 : u < oa Λ (m + 1) := (inRainbow_bounds hn h hm1 hmr hc hm).1
    have hmk : k ≤ m := by
      by_contra! hc'
      lia [oa_le_oa (Λ := Λ) (show 1 ≤ m + 1 by lia) hc' hkr.le]
    have hmk' : m ≤ k + 1 := by
      by_contra! hc'
      lia [oa_le_oa (Λ := Λ) (show 1 ≤ k + 2 by lia) hc' hmr]
    obtain rfl | hlt := hmk.eq_or_lt
    · have := (inRainbow_form hn h hk1 hkr.le hc hm).2
      simp only at this
      lia
    · lia
  -- rainbows `k - 1` and `k + 1` do not cross
  have sep : ∀ {u v u' v'}, InRainbow Λ (k - 1) (u, v) → InRainbow Λ (k + 1) (u', v') → v < u' :=
    fun h1 h2 ↦ Nat.lt_of_succ_le ((Nat.succ_le_succ h1.2.2).trans (hsucc.le.trans h2.1))
  have hkm1 : 1 ≤ k - 1 := by lia
  have hkp1 : k + 1 ≤ numOuter Λ := hkr
  refine add_arc_contra hn h (by lia) hnot hZ hY hxZ hyY hZmax hYmin ?_ ?_
  · -- no `3`-crossing
    rintro ⟨⟨a₁, a₂⟩, ha, ⟨b₁, b₂⟩, hb, ⟨c₁, c₂⟩, hc, h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    have hx : ∀ {d : ℕ × ℕ}, d ∈ insert (x, y) (Arc Λ) → d ≠ (x, y) → d ∈ Arc Λ :=
      fun hd hne ↦ (mem_insert.1 hd).resolve_left hne
    by_cases ea : (a₁, a₂) = (x, y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ea
      have hb' := hx hb (by simp; lia)
      have hc' := hx hc (by simp; lia)
      exact not_crosses_same_rainbow hn h (by lia) hkp1 hb' hc'
        (right _ _ hb' h1 (h2.trans h3) h4) (right _ _ hc' (h1.trans h2) h3 (h4.trans h5))
        (Or.inl ⟨h2, h3.trans h4, h5⟩)
    by_cases eb : (b₁, b₂) = (x, y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eb
      exact (sep (left _ _ (hx ha ea) h1 (h2.trans h3) h4)
        (right _ _ (hx hc (by simp; lia)) h2 (h3.trans h4) h5)).asymm h3
    by_cases ec : (c₁, c₂) = (x, y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ec
      exact not_crosses_same_rainbow hn h hkm1 (by lia) (hx ha ea) (hx hb eb)
        (left _ _ (hx ha ea) (h1.trans h2) h3 (h4.trans h5))
        (left _ _ (hx hb eb) h2 (h3.trans h4) h5) (Or.inl ⟨h1, h2.trans h3, h4⟩)
    exact hE.1 ⟨_, hx ha ea, _, hx hb eb, _, hx hc ec, h1, h2, h3, h4, h5⟩
  · -- no `2`-chain
    intro l hl
    by_contra hlen
    have hl5 : 5 ≤ l.length := by lia [hl.1]
    have m0 := hl.getElem_mem 0 (by lia)
    have m1 := hl.getElem_mem 1 (by lia)
    have m2 := hl.getElem_mem 2 (by lia)
    have q1 := hl.lt (i := 0) (j := 1) (by lia) (by lia)
    have q2 := hl.lt (i := 1) (j := 2) (by lia) (by lia)
    have q3 := hl.lt (i := 2) (j := 3) (by lia) (by lia)
    have q4 := hl.lt (i := 3) (j := 4) (by lia) (by lia)
    simp only [Nat.zero_add, show 1 + 2 = 3 from rfl] at m0 m1 m2
    set i₀ := l[0]; set i₁ := l[1]; set i₂ := l[2]; set i₃ := l[3]; set i₄ := l[4]
    have e22 : oa Λ (k + 1 + 1) = oa Λ (k + 2) := rfl
    have e21 : ob Λ (k - 1 - 1) = ob Λ (k - 2) := by rw [show k - 1 - 1 = k - 2 by lia]
    by_cases e0 : (i₀, i₂) = (x, y)
    · simp only [Prod.mk.injEq] at e0
      have b' := (mem_insert.1 m1).resolve_left (by simp; lia)
      have c' := (mem_insert.1 m2).resolve_left (by simp; lia)
      exact not_crosses_same_rainbow hn h (by lia) hkp1 b' c'
        (right _ _ b' (by lia) (by lia) (by lia))
        (((lemma_7_8 hn h c').1 (k + 1) (by lia) hkp1).1.1 ⟨by lia, by lia⟩)
        (Or.inl ⟨q2, q3, q4⟩)
    by_cases e2 : (i₂, i₄) = (x, y)
    · simp only [Prod.mk.injEq] at e2
      have a' := (mem_insert.1 m0).resolve_left e0
      have b' := (mem_insert.1 m1).resolve_left (by simp; lia)
      exact not_crosses_same_rainbow hn h hkm1 (by lia) a' b'
        (((lemma_7_8 hn h a').1 (k - 1) hkm1 (by lia)).2.1 ⟨by lia, by lia⟩)
        (left _ _ b' (by lia) (by lia) (by lia)) (Or.inl ⟨q1, q2, q3⟩)
    by_cases e1 : (i₁, i₃) = (x, y)
    · simp only [Prod.mk.injEq] at e1
      exact lt_irrefl _ (sep (left _ _ ((mem_insert.1 m0).resolve_left e0) (by lia) (by lia)
        (by lia)) (right _ _ ((mem_insert.1 m2).resolve_left e2) (by lia) (by lia)
        (by lia)))
    exact hE.not_two_chain (by simp; lia) ((mem_insert.1 m0).resolve_left e0)
      ((mem_insert.1 m1).resolve_left e1) ((mem_insert.1 m2).resolve_left e2) q1 q2 q3 q4

/-- The last arc of rainbow $k$, for $1\le k\le r$: with $p=\min(a_{k+1}-a_k,b_k-b_{k-1})$, the
arc $(a_k+p-1,b_k-p+1)$ exists. -/
lemma lemma_7_10_key {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) :
    (oa Λ k + (min (oa Λ (k + 1) - oa Λ k) (ob Λ k - ob Λ (k - 1)) - 1),
      ob Λ k - (min (oa Λ (k + 1) - oa Λ k) (ob Λ k - ob Λ (k - 1)) - 1)) ∈ Arc Λ := by
  set p := min (oa Λ (k + 1) - oa Λ k) (ob Λ k - ob Λ (k - 1)) with hpdef
  have hAS := isArcSystem_Arc Λ
  have hr := numOuter_ge_three hn h
  obtain ⟨ha1, hbr⟩ := remark_7_9 hn h
  obtain rfl | hk2 := hk.eq_or_lt
  · -- `k = 1`
    have n1 : oa Λ (1 + 1) = oa Λ 2 := rfl
    have n2 : ob Λ (1 - 1) = 1 := ob_zero
    have n3 : ob Λ (1 + 1) = ob Λ 2 := rfl
    obtain ⟨c1, c1'⟩ := oa_cross hn h (k := 1) le_rfl (by lia)
    have hb1 := oa_ob_bounds (Λ := Λ) le_rfl (by lia)
    have hp : p = oa Λ 2 - oa Λ 1 := by rw [hpdef]; lia
    set x := oa Λ 2 - 1
    have hx : oa Λ 1 ≤ x := Nat.le_sub_one_of_lt (oa_lt_oa le_rfl one_lt_two (by lia))
    -- an arc starts at `x`
    obtain ⟨w, hw⟩ : ∃ w, (x, w) ∈ Arc Λ := by
      obtain he | hlt := hx.eq_or_lt
      · exact ⟨ob Λ 1, by rw [← he]; exact (mem_outerArcs.1 (oa_mem_outer le_rfl (by lia))).1⟩
      refine (exists_arc_at hn h (x := x) (by rw [mem_Icc]; lia)).resolve_left
        fun ⟨c, hcA⟩ ↦ ?_
      obtain ⟨hc1, hcx, -⟩ : 1 ≤ c ∧ c < x ∧ x ≤ n := Arc_le_Icc Λ hcA
      obtain he | hlt' := (show oa Λ 1 ≤ c by lia).eq_or_lt
      · lia [(Prod.mk.inj (hAS.left_inj _ hcA _
          (mem_outerArcs.1 (oa_mem_outer le_rfl (by lia))).1 he.symm)).2]
      · lia [(lemma_7_5 hn h (oa_mem_outer le_rfl (by lia))
          (oa_mem_outer (show 1 ≤ 2 by lia) (by lia)) (oa_lt_oa le_rfl (by lia)
          (by lia)) c1 c1').2 c x hcA ⟨hlt', by lia⟩]
    have hin := ((lemma_7_8 hn h hw).1 1 le_rfl (by lia)).1.1 ⟨hx, by lia⟩
    obtain ⟨-, h2⟩ : x = oa Λ 1 + (x - oa Λ 1) ∧ w = ob Λ 1 - (x - oa Λ 1) :=
      Prod.mk.inj (inRainbow_form hn h le_rfl (by lia) hw hin).1
    rwa [show oa Λ 1 + (p - 1) = x by lia, show ob Λ 1 - (p - 1) = w by lia]
  obtain hkeq | hkr' := hkr.eq_or_lt
  · -- `k = r`
    obtain ⟨c1, c2⟩ := oa_cross hn h (k := k - 1) (by lia) (by lia)
    rw [show k - 1 + 1 = k by lia] at c1 c2
    have hbr' := oa_ob_bounds (Λ := Λ) hk hkr
    have hbk : ob Λ k = n := by rw [hkeq]; exact hbr
    have hak : oa Λ (k + 1) = n := by rw [hkeq]; exact oa_succ_numOuter
    have hp : p = ob Λ k - ob Λ (k - 1) := by rw [hpdef, hak]; lia
    set y := ob Λ (k - 1) + 1
    -- an arc ends at `y`
    obtain ⟨v, hv⟩ : ∃ v, (v, y) ∈ Arc Λ := by
      obtain he | hlt := (show y ≤ ob Λ k by lia).eq_or_lt
      · exact ⟨oa Λ k, by rw [he]; exact (mem_outerArcs.1 (oa_mem_outer hk hkr)).1⟩
      refine (exists_arc_at hn h (x := y) (by rw [mem_Icc]; lia)).resolve_right
        fun ⟨e, heA⟩ ↦ ?_
      obtain ⟨-, hye, hen⟩ : 1 ≤ y ∧ y < e ∧ e ≤ n := Arc_le_Icc Λ heA
      obtain he' | hlt' := (show e ≤ ob Λ k by lia).eq_or_lt
      · lia [(Prod.mk.inj (hAS.right_inj _ heA _
          (mem_outerArcs.1 (oa_mem_outer hk hkr)).1 he')).1]
      · lia [(lemma_7_5 hn h (oa_mem_outer (show 1 ≤ k - 1 by lia) (by lia))
          (oa_mem_outer hk hkr) (oa_lt_oa (by lia) (by lia) hkr) c1 c2).1 y e heA
          ⟨by lia, hlt'⟩]
    have hin := ((lemma_7_8 hn h hv).1 k hk hkr).2.1 ⟨by lia, by lia⟩
    obtain ⟨h1, h2⟩ : v = oa Λ k + (v - oa Λ k) ∧ y = ob Λ k - (v - oa Λ k) :=
      Prod.mk.inj (inRainbow_form hn h hk hkr hv hin).1
    rwa [show oa Λ k + (p - 1) = v by lia, show ob Λ k - (p - 1) = y by lia]
  · exact lemma_7_10_middle hn h (by lia) hkr'

/-- **Lemma 7.10.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. For $1\le k\le r$, the
rainbow containing $(a_k,b_k)$, i.e. the set of arcs at or below $(a_k,b_k)$, consists of the arcs
$(a_k+i,b_k-i)$ with $0\le i<\min(a_{k+1}-a_k,b_k-b_{k-1})$. In particular, it has exactly
$\min(a_{k+1}-a_k,b_k-b_{k-1})$ arcs. -/
theorem lemma_7_10 {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) :
    belowArcs Λ (oa Λ k, ob Λ k) =
        (range (min (oa Λ (k + 1) - oa Λ k) (ob Λ k - ob Λ (k - 1)))).image
          (fun t ↦ (oa Λ k + t, ob Λ k - t)) ∧
      (belowArcs Λ (oa Λ k, ob Λ k)).card =
        min (oa Λ (k + 1) - oa Λ k) (ob Λ k - ob Λ (k - 1)) := by
  set p := min (oa Λ (k + 1) - oa Λ k) (ob Λ k - ob Λ (k - 1))
  have hoA := (mem_outerArcs.1 (oa_mem_outer (Λ := Λ) hk hkr)).1
  have hkey := lemma_7_10_key hn h hk hkr
  have hbd := oa_ob_bounds (Λ := Λ) hk hkr
  obtain ⟨b1, b2⟩ : oa Λ k < oa Λ (k + 1) ∧ ob Λ (k - 1) < ob Λ k :=
    inRainbow_bounds hn h hk hkr hoA ((inRainbow_iff_below hk hkr hoA).2 (Or.inl rfl))
  have hp1 : 1 ≤ p := le_min (by lia) (by lia)
  have hkb := Arc_le_Icc Λ hkey
  simp only at hkb
  have heq : belowArcs Λ (oa Λ k, ob Λ k) = (range p).image fun t ↦ (oa Λ k + t, ob Λ k - t) := by
    ext c
    rw [mem_belowArcs, mem_image]
    constructor
    · rintro ⟨hc, hco⟩
      obtain ⟨he, ht1, ht2⟩ :=
        inRainbow_form hn h hk hkr hc ((inRainbow_iff_below hk hkr hc).2 hco)
      exact ⟨c.1 - oa Λ k, mem_range.2 (by simp only [p]; lia), he.symm⟩
    · rintro ⟨t, ht, rfl⟩
      rw [mem_range] at ht
      obtain rfl | ht0 := t.eq_zero_or_pos
      · simpa using hoA
      obtain ⟨-, hs⟩ := nested_rainbow hn h hkey hoA ⟨by simp only; lia, by simp only; lia⟩
      simp only at hs
      exact ⟨hs t (by lia), Or.inr ⟨by simp only; lia, by simp only; lia⟩⟩
  refine ⟨heq, ?_⟩
  rw [heq, card_image_of_injective _ fun s t hst ↦ Nat.add_left_cancel (congrArg Prod.fst hst),
    card_range]

/-- **Lemma 7.10**, the description of all arcs: for $n\ge8$ and extremal $\Lambda\vdash[n]$,
$$\mathsf{Arc}(\Lambda)=\bigcup_{k=1}^r\{(a_k+i,b_k-i) :
  0\le i<\min(a_{k+1}-a_k,b_k-b_{k-1})\}.$$ -/
theorem lemma_7_10_Arc :
    Arc Λ = (Icc 1 (numOuter Λ)).biUnion fun k ↦
      (range (min (oa Λ (k + 1) - oa Λ k) (ob Λ k - ob Λ (k - 1)))).image
        (fun t ↦ (oa Λ k + t, ob Λ k - t)) := by
  ext c
  rw [mem_biUnion]
  refine ⟨fun hc ↦ ?_, fun ⟨k, hk, hck⟩ ↦ ?_⟩
  · obtain ⟨k, hk, hkr, hin⟩ := inRainbow_exists hc
    refine ⟨k, mem_Icc.2 ⟨hk, hkr⟩, ?_⟩
    rw [← (lemma_7_10 hn h hk hkr).1]
    exact mem_belowArcs.2 ⟨hc, (inRainbow_iff_below hk hkr hc).1 hin⟩
  · obtain ⟨hk1, hkr⟩ := mem_Icc.1 hk
    rw [← (lemma_7_10 hn h hk1 hkr).1] at hck
    exact (mem_belowArcs.1 hck).1

end NCMax

end
