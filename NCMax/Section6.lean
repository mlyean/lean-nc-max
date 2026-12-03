module

public import NCMax.Basic.Reflect

import Mathlib.Data.List.GetD
import NCMax.Basic.Merge
import NCMax.Section5

/-!
# §6. Rainbows

From this file on, set partitions are set partitions $\Lambda\vdash[n]$ of
$[n]=\{1,\dots,n\}$, as in the paper. Nesting is a strict partial order on
$\mathsf{Arc}(\Lambda)$: $(k,l)<(i,j)$ if $i<k<l<j$. Its covering relation is written
$(k,l)\lessdot(i,j)$. Proposition 6.1 shows that in an extremal $\Lambda\vdash[n]$ with $n\ge8$,
covering arcs are adjacent: if $(k,l)\lessdot(i,j)$ then $(k,l)=(i+1,j-1)$. A rainbow is a
maximal chain of $\mathsf{Arc}(\Lambda)$ in the nesting order.

## Main definitions

* `reflectIcc`: the reflection $i\mapsto n+1-i$ of a set partition of $[n]$.
* `Covers`: the covering relation $(k,l)\lessdot(i,j)$ of the nesting order.
* `Nested`: the nesting order $(k,l)<(i,j)$.
* `IsRainbow`: rainbows (Definition 6.2).

## Main statements

* `prop_6_1`: **Proposition 6.1.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. If
  $(k,l)\lessdot(i,j)$, then $k=i+1$ and $l=j-1$.

## Implementation notes

* §§6–8 are stated for set partitions of $[n]$, i.e. `Finpartition (Finset.Icc 1 n)`, as in the
  paper, since they use positions such as $k=i+1$ (and later $a_1=1$). The results of §§2–5,
  which are stated for set partitions of an arbitrary finite set $S\subseteq\mathbb N$, are applied
  with $S=[n]$.
* The paper's "by symmetry" is reflection by `reflectIcc`: the case $l<j-1$ of Proposition 6.1
  is the case $i<k-1$ applied to the reflection of $\Lambda$.
* The step "add the arc $(k-1,k)$", which contradicts extremality, is `merge_contra`.
* Where the paper writes $\mathsf{type}(Y,Z)=(\dots,2,2)$, the proof uses that the last two
  entries of $\mathsf{type}(Y,Z)$ sum to at least $4$ (`last_two_runs_ge`, the reflection of
  `first_two_runs_ge'` from §5).
-/

@[expose] public section

namespace NCMax

open Finset

variable {n : ℕ}

/-! ### Reflection of $[n]$ -/

/-- Every element of $[n]$ is at most $n+1$; this is the bound needed to reflect by
$x\mapsto n+1-x$. -/
lemma Icc_le (n : ℕ) : ∀ x ∈ Icc 1 n, x ≤ n + 1 := fun _ hx ↦ (mem_Icc.1 hx).2.trans n.le_succ

/-- The reflection $x\mapsto n+1-x$ maps $[n]$ onto itself. -/
lemma reflSet_Icc (n : ℕ) : reflSet (n + 1) (Icc 1 n) = Icc 1 n := by
  ext y
  rw [mem_reflSet (Icc_le n), mem_Icc, mem_Icc]
  lia

/-- The reflection of a set partition $\Lambda\vdash[n]$ under $i\mapsto n+1-i$, again as a set
partition of $[n]$. -/
def reflectIcc (Λ : Finpartition (Icc 1 n)) : Finpartition (Icc 1 n) :=
  (Λ.reflect (Icc_le n)).copy (reflSet_Icc n)

/-- The parts of the reflection of $\Lambda\vdash[n]$ are the reflections
$\{n+1-x : x\in X\}$ of the parts $X$ of $\Lambda$. -/
lemma reflectIcc_parts (Λ : Finpartition (Icc 1 n)) :
    (reflectIcc Λ).parts = Λ.parts.image (reflSet (n + 1)) := rfl

/-- The arcs of the reflection of $\Lambda\vdash[n]$ are the reflected arcs
$(n+1-j,n+1-i)$, $(i,j)\in\mathsf{Arc}(\Lambda)$. -/
lemma Arc_reflectIcc (Λ : Finpartition (Icc 1 n)) :
    Arc (reflectIcc Λ) = (Arc Λ).image (reflArc (n + 1)) :=
  Arc_reflect Λ (Icc_le n)

/-- The reflection of $\Lambda\vdash[n]$ is extremal if and only if $\Lambda$ is extremal. -/
lemma isExtremal_reflectIcc (Λ : Finpartition (Icc 1 n)) :
    IsExtremal n (reflectIcc Λ) ↔ IsExtremal n Λ := by
  rw [isExtremal_iff_isExtremalS, isExtremal_iff_isExtremalS,
    ← isExtremalS_reflect_iff Λ (Icc_le n)]
  unfold IsExtremalS IsThreeNoncrossing
  rw [show Arc (reflectIcc Λ) = Arc (Λ.reflect (Icc_le n)) from rfl,
    card_reflect_ground (Icc_le n)]

/-- If $(i,j)\in\mathsf{Arc}(\Lambda)$, then $(n+1-j,n+1-i)$ is an arc of the reflection of
$\Lambda$. -/
lemma reflArc_mem_Arc_reflectIcc (Λ : Finpartition (Icc 1 n)) {a : ℕ × ℕ} (ha : a ∈ Arc Λ) :
    reflArc (n + 1) a ∈ Arc (reflectIcc Λ) :=
  Arc_reflectIcc Λ ▸ mem_image_of_mem _ ha

/-- Every arc $(i,j)$ of $\Lambda\vdash[n]$ satisfies $1\le i<j\le n$. -/
lemma Arc_le_Icc (Λ : Finpartition (Icc 1 n)) {a : ℕ × ℕ} (ha : a ∈ Arc Λ) :
    1 ≤ a.1 ∧ a.1 < a.2 ∧ a.2 ≤ n := by
  obtain ⟨X, hX, haX⟩ := Arc_part Λ ha
  obtain ⟨h1, h2, h12, -⟩ := mem_arcsIn.1 haX
  exact ⟨(mem_Icc.1 (Λ.le hX h1)).1, h12, (mem_Icc.1 (Λ.le hX h2)).2⟩

/-- The arcs of the reflection are the reflections of the arcs: every arc of the reflection of
$\Lambda$ is $(n+1-j,n+1-i)$ for some $(i,j)\in\mathsf{Arc}(\Lambda)$. -/
lemma mem_Arc_reflectIcc (Λ : Finpartition (Icc 1 n)) {a : ℕ × ℕ}
    (ha : a ∈ Arc (reflectIcc Λ)) : ∃ b ∈ Arc Λ, a = reflArc (n + 1) b :=
  (mem_image.1 (Arc_reflectIcc Λ ▸ ha)).imp fun _ hb ↦ ⟨hb.1, hb.2.symm⟩

/-! ### Rainbows -/

/-- The covering relation of the nesting order: `Covers Λ (k, l) (i, j)` means
$(k,l)\lessdot(i,j)$, i.e. $(k,l),(i,j)\in\mathsf{Arc}(\Lambda)$, $i<k<l<j$, and there is no arc
$(p,q)$ with $i<p<k<l<q<j$. -/
def Covers {S : Finset ℕ} (Λ : Finpartition S) (inner outer : ℕ × ℕ) : Prop :=
  inner ∈ Arc Λ ∧ outer ∈ Arc Λ ∧ outer.1 < inner.1 ∧ inner.2 < outer.2 ∧
    ∀ p ∈ Arc Λ, ¬ (outer.1 < p.1 ∧ p.1 < inner.1 ∧ inner.2 < p.2 ∧ p.2 < outer.2)

/-- The nesting order: `Nested (k, l) (i, j)` means $(k,l)<(i,j)$, i.e. $i<k$ and $l<j$ (so
$i<k<l<j$ for arcs). -/
def Nested (inner outer : ℕ × ℕ) : Prop := outer.1 < inner.1 ∧ inner.2 < outer.2

/-- **Definition 6.2.** A rainbow of $\Lambda$ is a maximal chain of $\mathsf{Arc}(\Lambda)$ in
the nesting order: a set $R\subseteq\mathsf{Arc}(\Lambda)$ of pairwise comparable arcs that is not
contained in a larger such set. -/
def IsRainbow {S : Finset ℕ} (Λ : Finpartition S) (R : Finset (ℕ × ℕ)) : Prop :=
  R ⊆ Arc Λ ∧ (∀ a ∈ R, ∀ b ∈ R, a = b ∨ Nested a b ∨ Nested b a) ∧
    ∀ R' ⊆ Arc Λ, R ⊆ R' → (∀ a ∈ R', ∀ b ∈ R', a = b ∨ Nested a b ∨ Nested b a) → R' = R

/-! ### The last two runs -/

/-- The reflection of `first_two_runs_ge'`. Let $y_1<y_2<x_1<x_2$ with $y_1,y_2\in Y$ and
$x_1,x_2\in X$, where $y_2=\max Y$ and no element of $X$ lies strictly between $y_1$ and $y_2$.
If $\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$ with $k\ge4$, then $\rho_{k-1}+\rho_k\ge4$. -/
lemma last_two_runs_ge {X Y : Finset ℕ} (hXY : Disjoint X Y) {x₁ x₂ y₁ y₂ : ℕ}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (o1 : y₁ < y₂) (o2 : y₂ < x₁)
    (o3 : x₁ < x₂) (hmax : ∀ y ∈ Y, y ≤ y₂) (hgap : ∀ x ∈ X, ¬ (y₁ < x ∧ x < y₂))
    (hk : 4 ≤ (pairType X Y).length) :
    4 ≤ (pairType X Y).getD ((pairType X Y).length - 2) 0 +
      (pairType X Y).getD ((pairType X Y).length - 1) 0 := by
  set N := (X ∪ Y).sup id
  have hXN : ∀ x ∈ X, x ≤ N := fun x hx ↦ le_sup (f := id) (mem_union_left _ hx)
  have hYN : ∀ y ∈ Y, y ≤ N := fun y hy ↦ le_sup (f := id) (mem_union_right _ hy)
  have hR := pairType_reflSet hXN hYN
  have b1 := hXN x₂ hx₂
  have b2 := hYN y₂ hy₂
  have := first_two_runs_ge' (disjoint_reflSet hXN hYN hXY) (sub_mem_reflSet (N := N) hx₂)
    (sub_mem_reflSet hx₁) (sub_mem_reflSet hy₂) (sub_mem_reflSet hy₁) (by lia) (by lia)
    (by lia)
    (fun y hy ↦ by
      rw [mem_reflSet hYN] at hy
      lia [hmax _ hy.2])
    (fun x hx _ ↦ by
      rw [mem_reflSet hXN] at hx
      exact hgap _ hx.2 ⟨by lia, by lia⟩)
    (by rwa [hR, List.length_reverse])
  rwa [hR, List.getD_reverse 0 (by lia), List.getD_reverse 1 (by lia), Nat.sub_zero,
    Nat.sub_sub, add_comm] at this

/-! ### Proposition 6.1 -/

variable {Λ : Finpartition (Icc 1 n)}

/-- The main case of Proposition 6.1: if $n\ge8$, $\Lambda\vdash[n]$ is extremal and
$(k,l)\lessdot(i,j)$, then $k=i+1$. -/
lemma prop_6_1_aux (hn : 8 ≤ n) (h : IsExtremal n Λ) {i j k l : ℕ}
    (hcov : Covers Λ (k, l) (i, j)) : k = i + 1 := by
  obtain ⟨hkl, hij, o1, o2, hno⟩ := hcov
  simp only at o1 o2 hno
  have hE := (isExtremal_iff_isExtremalS Λ).1 h
  have hn' : 8 ≤ (Icc 1 n).card := by simpa using hn
  have hAS := isArcSystem_Arc Λ
  obtain ⟨Y, hY, hkl'⟩ := Arc_part Λ hkl
  obtain ⟨hkY, hlY, hkl_lt, -⟩ : k ∈ Y ∧ l ∈ Y ∧ k < l ∧ _ := mem_arcsIn.1 hkl'
  obtain ⟨hi1, -, hjn⟩ : 1 ≤ i ∧ i < j ∧ j ≤ n := Arc_le_Icc Λ hij
  by_contra hne
  -- the part `Z` of `c = k - 1`
  set c := k - 1
  obtain ⟨Z, hZ, hcZ⟩ := exists_part (Λ := Λ) (x := c) (mem_Icc.2 ⟨by lia, by lia⟩)
  -- `c = max Z`
  have hcmax : ∀ z ∈ Z, z ≤ c := le_of_no_arc_right hcZ fun c' hcc' ↦ by
    have hcc'_lt : c < c' := (mem_arcsIn.1 hcc').2.2.1
    have hA := arcsIn_mem_Arc hZ hcc'
    rcases lt_trichotomy c' l with h1 | rfl | h1
    · rcases eq_or_ne c' k with rfl | h2
      · exact prop_5_1_i hn' hE hij hA hkl (by lia) (by lia) hkl_lt o2
      · exact prop_5_1_iii hn' hE hij hA hkl (by lia) (by lia) (by lia) h1 o2
    · lia [(Prod.mk.inj (hAS.right_inj _ hA _ hkl rfl)).1]
    · rcases lt_trichotomy c' j with h2 | rfl | h2
      · exact hno _ hA ⟨by lia, by lia, h1, h2⟩
      · lia [(Prod.mk.inj (hAS.right_inj _ hA _ hij rfl)).1]
      · exact prop_5_1_iv hn' hE hkl hij hA (by lia) (by lia) hkl_lt o2 h2
  -- an arc `(p, c)` of `Z`, with `p < i`
  obtain ⟨z, hz, hzc⟩ : ∃ z ∈ Z, z ≠ c := by
    by_contra! hall
    exact prop_4_1_i (by lia) hE Z hZ
      (card_eq_one.2 ⟨c, eq_singleton_iff_unique_mem.2 ⟨hcZ, hall⟩⟩)
  obtain ⟨p, hpc, -⟩ := exists_arc_left hcZ hz ((hcmax z hz).lt_of_ne hzc)
  obtain ⟨-, -, hpc_lt, -⟩ : p ∈ Z ∧ c ∈ Z ∧ p < c ∧ _ := mem_arcsIn.1 hpc
  have hpA := arcsIn_mem_Arc hZ hpc
  have hpi : p < i := by
    rcases lt_trichotomy p i with h1 | rfl | h1
    · exact h1
    · lia [(Prod.mk.inj (hAS.left_inj _ hpA _ hij rfl)).2]
    · exact (prop_5_1_ii hn' hE hij hpA hkl h1 hpc_lt (by lia) hkl_lt o2).elim
  have hYZ : Y ≠ Z := by
    rintro rfl
    lia [hcmax k hkY]
  -- `k = min Y`
  have hkmin : ∀ y ∈ Y, k ≤ y := ge_of_no_arc_left hkY fun q hqk ↦ by
    obtain ⟨hqY, -, hqk_lt, hqgap⟩ : q ∈ Y ∧ k ∈ Y ∧ q < k ∧ _ := mem_arcsIn.1 hqk
    have hqA := arcsIn_mem_Arc hY hqk
    rcases lt_trichotomy q i with h1 | rfl | h1
    · rcases lt_trichotomy q p with h2 | rfl | h2
      · -- `type(Y, Z)` ends with two runs of length `≥ 2`
        by_cases hlen : 4 ≤ (pairType Y Z).length
        · have := last_two_runs_ge (X := Y) (Y := Z) (Λ.disjoint hY hZ hYZ) hkY hlY
            (mem_arcsIn.1 hpc).1 hcZ hpc_lt (by lia) hkl_lt hcmax
            (fun y hy _ ↦ hqgap y hy ⟨by lia, by lia⟩) hlen
          lia [((lemma_5_5 hE (lemma_5_3 hn' hE) hY hZ hYZ).2.2 hlen).2]
        · have hm : mPair Λ Y Z = 0 := by rw [lemma_2_2 Λ hY hZ hYZ, ite_eq_right hlen]
          have := card_le_card (show {q, k, l} ⊆ Y by simp [insert_subset_iff, *])
          rw [card_insert_of_notMem (by simp; lia), card_pair (by lia),
            (lemma_5_4 hE hY hZ hYZ hm).1] at this
          lia
      · lia [(Prod.mk.inj (hAS.left_inj _ hpA _ hqA rfl)).2]
      · exact h.1 ⟨(p, c), hpA, (q, k), hqA, (i, j), hij, h2, h1, by lia, by lia,
          by lia⟩
    · lia [(Prod.mk.inj (hAS.left_inj _ hqA _ hij rfl)).2]
    · exact prop_5_1_i hn' hE hij hqA hkl h1 hqk_lt hkl_lt o2
  -- adding the arc `(k - 1, k)` contradicts extremality
  exact merge_contra hE hY hZ hYZ hcZ hkY hcmax hkmin (by lia) (fun _ _ _ ↦ by lia)

/-- **Proposition 6.1.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. Let
$(i,j),(k,l)\in\mathsf{Arc}(\Lambda)$ be such that $(k,l)\lessdot(i,j)$. Then $k=i+1$ and
$l=j-1$. -/
theorem prop_6_1 (hn : 8 ≤ n) (h : IsExtremal n Λ) {i j k l : ℕ}
    (hcov : Covers Λ (k, l) (i, j)) : k = i + 1 ∧ l = j - 1 := by
  refine ⟨prop_6_1_aux hn h hcov, ?_⟩
  -- reflect
  obtain ⟨hkl, hij, o1, o2, hno⟩ := hcov
  simp only at o1 o2 hno
  obtain ⟨-, -, hjn⟩ : 1 ≤ i ∧ i < j ∧ j ≤ n := Arc_le_Icc Λ hij
  obtain ⟨hk1, hkl', -⟩ : 1 ≤ k ∧ k < l ∧ l ≤ n := Arc_le_Icc Λ hkl
  have hcov' : Covers (reflectIcc Λ) (n + 1 - l, n + 1 - k) (n + 1 - j, n + 1 - i) := by
    refine ⟨reflArc_mem_Arc_reflectIcc Λ hkl, reflArc_mem_Arc_reflectIcc Λ hij,
      by simp only; lia, by simp only; lia, fun a ha hb'' ↦ ?_⟩
    obtain ⟨b, hbA, rfl⟩ := mem_Arc_reflectIcc Λ ha
    simp only [reflArc] at hb''
    exact hno b hbA ⟨by lia, by lia, by lia, by lia [Arc_le_Icc Λ hbA]⟩
  lia [prop_6_1_aux hn ((isExtremal_reflectIcc Λ).2 h) hcov']

end NCMax

end
