module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Rat.Floor
public import NCMax.Section2

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Bool.Count
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Qify

/-!
# §3. The upper bound

For a set partition $\Lambda$ of a finite set $S\subseteq\mathbb N$ with $n=\lvert S\rvert$, let
$V(\Lambda)$ be the set of parts of even cardinality, and $E(\Lambda)$ the set of
$\{X,Y\}\in\binom{\Lambda}{2}$ with $\lvert X\rvert,\lvert Y\rvert\ge2$ and $s(X,Y)=0$. By
Lemma 3.1, $G(\Lambda)=(V(\Lambda),E(\Lambda))$ is a graph, and by Lemma 3.2 it is triangle-free
when $\Lambda$ is $3$-noncrossing. Lemma 3.3 writes
$n(n+6)-12(\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda))$ as a sum of terms which, by Mantel's
theorem, are nonnegative. This proves Theorem 1.2.

## Main definitions

* `evenParts`, `edgesE`, `graphG`: $V(\Lambda)$, $E(\Lambda)$ and $G(\Lambda)$.
* `ell`, `ellEven`, `ellOdd`: $\ell(\Lambda)$, $\ell_{\mathrm{even}}(\Lambda)$ and
  $\ell_{\mathrm{odd}}(\Lambda)$.
* `sigma`: $\sigma(X,Y)=\max(0,\lceil s(X,Y)\rceil-1)$.
* `removeSingletons`: $\Lambda$ without its singleton parts.

## Main statements

* `lemma_3_1`: **Lemma 3.1.** If $\{X,Y\}\in E(\Lambda)$, then $\lvert X\rvert$ and
  $\lvert Y\rvert$ are even.
* `lemma_3_2`: **Lemma 3.2.** If $\Lambda$ is $3$-noncrossing, then $G(\Lambda)$ is
  triangle-free.
* `lemma_3_3`: **Lemma 3.3.** If $\Lambda$ has no singletons, then
  $n(n+6)-12(\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda))
  =(n-3\ell)^2+3\ell_{\mathrm{odd}}^2+3(\ell_{\mathrm{even}}^2-4\lvert E(\Lambda)\rvert)
  +12\sum\sigma(X,Y)$.
* `four_mul_card_edgesE_le`: Mantel's theorem for $G(\Lambda)$: if $\Lambda$ is $3$-noncrossing,
  then $4\lvert E(\Lambda)\rvert\le\ell_{\mathrm{even}}(\Lambda)^2$.
* `upper_bound`: **Theorem 1.2** (second inequality), for any finite ground set $S$: if
  $\Lambda$ is $3$-noncrossing, then
  $\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda)\le\nu(\lvert S\rvert)$.

## Implementation notes

* Set partitions are of an arbitrary finite set $S\subseteq\mathbb N$, and $n=\lvert S\rvert$.
  Theorem 1.2 for $[n]$ is deduced in `Solution.lean`.
* `lemma_3_1` only assumes $\lvert X\rvert\ge2$; then $\lvert Y\rvert\ge2$ follows from
  Lemma 2.4.
* `graphG` is a `SimpleGraph` on the subtype of even parts, with $X\sim Y$ iff
  $\{X,Y\}\in E(\Lambda)$. Lemma 3.1 is what makes the edges of `graphG` correspond to
  $E(\Lambda)$ (`card_edgesE_eq`).
* Lemma 3.3 is stated in $\mathbb Z$ and proved in $\mathbb Q$, from the per-pair identity
  $2\sigma(X,Y)=2s(X,Y)-2+[\lvert X\rvert+\lvert Y\rvert\text{ odd}]+2[s(X,Y)=0]$
  (`two_mul_sigma`) and the counts of pairs.
* Mantel's theorem is the case $r=2$ of Turán's theorem in Mathlib
  (`SimpleGraph.CliqueFree.card_edgeFinset_le`, `SimpleGraph.turanNumber_two`), instead of
  the reference in the paper.
* In the proof of Theorem 1.2, "removing singletons" replaces $\Lambda$ by its restriction to the
  union of its non-singleton parts (`removeSingletons`), which has the same arcs, and uses that
  $\nu$ is monotone (`nu_mono`).
-/

@[expose] public section

namespace NCMax

open Finset

variable {S : Finset ℕ}

/-! ### Counting the letters of `expand` -/

/-- `expand` of a concatenation $\rho\rho'$: the second part starts with the color of run
$\lvert\rho\rvert$. -/
lemma expand_append (c : Bool) (ρ ρ' : List ℕ) :
    expand c (ρ ++ ρ') = expand c ρ ++ expand (runColor c ρ.length) ρ' := by
  induction ρ generalizing c with
  | nil => simp [expand, runColor]
  | cons r ρ ih =>
    simp only [List.cons_append, expand, ih, List.append_assoc, List.length_cons, runColor_succ]

/-- The number of letters $b$ in `expand c (r :: ρ)`: the first run contributes $r$ if $c=b$. -/
lemma count_expand_cons (b c : Bool) (r : ℕ) (ρ : List ℕ) :
    (expand c (r :: ρ)).count b = (if c = b then r else 0) + (expand (!c) ρ).count b := by
  simp only [expand, List.count_append, List.count_replicate]
  split_ifs <;> simp_all

/-- In `expand c (2, …, 2)`, each letter occurs an even number of times. -/
lemma even_count_expand_replicate_two (b c : Bool) (r : ℕ) :
    Even ((expand c (List.replicate r 2)).count b) := by
  induction r generalizing c with
  | zero => simp [expand]
  | succ r ih =>
    rw [List.replicate_succ, count_expand_cons]
    split_ifs
    · exact even_two.add (ih (!c))
    · simpa using ih (!c)

/-- In the word with run lengths $(1,1,2,\dots,2,1,1)$, each letter occurs an even number of
times. -/
lemma even_count_expand_special (b c : Bool) (r : ℕ) :
    Even ((expand c ([1, 1] ++ List.replicate r 2 ++ [1, 1])).count b) := by
  have h : ∀ c', (expand c' [1, 1]).count b = 1 := by
    intro c'; cases b <;> cases c' <;> rfl
  rw [expand_append, expand_append, List.count_append, List.count_append, h, h]
  obtain ⟨k, hk⟩ := even_count_expand_replicate_two b (runColor c [1, 1].length) r
  exact ⟨k + 1, by lia⟩

/-- $\lvert X\rvert$ is the number of letters `true` in the color word of $\{X,Y\}$. -/
lemma count_true_pairWord {X Y : Finset ℕ} : (pairWord X Y).count true = X.card := by
  unfold pairWord
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hnd : ((pairList X Y).filter ((fun x ↦ x == true) ∘ fun x ↦ decide (x ∈ X))).Nodup :=
    pairList_pairwise.imp ne_of_lt |>.filter _
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter]
  congr 1
  ext x
  simp

/-- For disjoint $X,Y$, $\lvert Y\rvert$ is the number of letters `false` in the color word of
$\{X,Y\}$. -/
lemma count_false_pairWord {X Y : Finset ℕ} (hXY : Disjoint X Y) :
    (pairWord X Y).count false = Y.card := by
  have h := List.count_true_add_count_false (pairWord X Y)
  rw [count_true_pairWord, length_pairWord, length_sort, card_union_of_disjoint hXY] at h
  lia

/-! ### Lemma 3.1 -/

/-- $V(\Lambda)$: the parts of $\Lambda$ of even cardinality. -/
def evenParts (Λ : Finpartition S) : Finset (Finset ℕ) := Λ.parts.filter fun X ↦ Even X.card

/-- $E(\Lambda)$: the pairs $\{X,Y\}\in\binom{\Lambda}{2}$ with $\lvert X\rvert,\lvert Y\rvert\ge2$
and $s(X,Y)=0$, as a subset of `pairsOf Λ`. -/
noncomputable def edgesE (Λ : Finpartition S) : Finset (Finset ℕ × Finset ℕ) := by
  classical
  exact (pairsOf Λ).filter fun p ↦ 2 ≤ p.1.card ∧ 2 ≤ p.2.card ∧ slack Λ p.1 p.2 = 0

/-- For distinct parts $X,Y$ with $\lvert X\rvert\ge2$ and $s(X,Y)=0$,
$\mathsf{type}(X,Y)=(1,1,2,\dots,2,1,1)$ (by Lemma 2.4). -/
lemma pairType_special (Λ : Finpartition S) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) (hX2 : 2 ≤ X.card) (hs : slack Λ X Y = 0) :
    ∃ r, pairType X Y = [1, 1] ++ List.replicate r 2 ++ [1, 1] :=
  ((lemma_2_4 Λ hX hY hXY).1 hs).resolve_left fun h ↦ by lia

/-- **Lemma 3.1.** If $\{X,Y\}\in E(\Lambda)$, then $\lvert X\rvert$ and $\lvert Y\rvert$ are even.

Stated for distinct parts $X,Y\in\Lambda$ with $\lvert X\rvert\ge2$ and $s(X,Y)=0$; the
hypothesis $\lvert Y\rvert\ge2$ of the paper is not needed. -/
theorem lemma_3_1 (Λ : Finpartition S) {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) (hX2 : 2 ≤ X.card) (hs : slack Λ X Y = 0) :
    Even X.card ∧ Even Y.card := by
  obtain ⟨r, hr⟩ := pairType_special Λ hX hY hXY hX2 hs
  have hw := eq_expand_runs (pairWord X Y)
  rw [← pairType, hr] at hw
  rw [← count_true_pairWord (Y := Y), ← count_false_pairWord (X := X) (Y := Y)
    (Λ.disjoint hX hY hXY), hw]
  exact ⟨even_count_expand_special _ _ _, even_count_expand_special _ _ _⟩

/-! ### Lemma 3.2 -/

/-- The slack is symmetric: $s(X,Y)=s(Y,X)$. -/
lemma slack_comm (Λ : Finpartition S) (X Y : Finset ℕ) : slack Λ X Y = slack Λ Y X := by
  unfold slack; rw [mPair_comm]; ring

/-- The letter at position $t$ of the color word of $\{X,Y\}$ is the color of the run $j$ of
$\mathsf{type}(X,Y)$ containing $t$ ($0$-indexed). -/
lemma pairWord_getElem_run {X Y : Finset ℕ} {j t : ℕ} (h1 : psum (pairType X Y) j ≤ t)
    (h2 : t < psum (pairType X Y) (j + 1)) (ht : t < (pairWord X Y).length) :
    (pairWord X Y)[t] = runColor ((pairWord X Y).headD false) j := by
  rw [List.getElem_of_eq (eq_expand_runs _)]
  exact getElem_expand h1 h2 _

/-- Let $X,Y$ be disjoint with $\min X<\min Y$, and suppose $\mathsf{type}(X,Y)$ starts with
$(1,1)$ and has length at least $4$. Then the first arcs $(x_1,x_2)$ of $X$ and $(y_1,y_2)$ of $Y$
(starting at $x_1=\min X$ and $y_1=\min Y$) cross: $x_1<y_1<x_2<y_2$. -/
lemma first_arcs_cross {X Y : Finset ℕ} (hXY : Disjoint X Y) {ρ : List ℕ}
    (hρ : pairType X Y = 1 :: 1 :: ρ) (hρ2 : 2 ≤ ρ.length)
    (hmin : ∃ x ∈ X, ∀ y ∈ Y, x < y) :
    ∃ a ∈ arcsIn X, ∃ b ∈ arcsIn Y, (∀ x ∈ X, a.1 ≤ x) ∧ (∀ y ∈ Y, b.1 ≤ y) ∧
      a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2 := by
  have hpos : ∀ r ∈ ρ, 0 < r := fun r hr ↦
    runs_pos (pairWord X Y) r (by rw [← pairType, hρ]; simp [hr])
  have hlen : 4 ≤ (pairList X Y).length := by
    have := sum_runs (pairWord X Y)
    rw [← pairType, hρ, length_pairWord, List.sum_cons, List.sum_cons] at this
    lia [List.length_le_sum_of_one_le ρ hpos]
  have hlenW : 4 ≤ (pairWord X Y).length := by rwa [length_pairWord]
  -- `L[0] ∈ X`
  have h0 : (pairList X Y)[0] ∈ X := by
    obtain ⟨x, hx, hxy⟩ := hmin
    refine (pairList_getElem_mem _).resolve_right fun h ↦ ?_
    obtain ⟨s, hs, rfl⟩ := exists_pairList_idx (Y := Y) (Or.inl hx)
    lia [(pairList_lt_iff hs (by lia)).1 (hxy _ h)]
  have hc : (pairWord X Y).headD false = true := by
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem (by lia),
      Option.getD_some, pairWord_getElem]
    simpa using h0
  -- colors of positions `1` and `2`
  have hp3 : 2 < psum (pairType X Y) (2 + 1) := by
    rw [hρ]
    have := psum_lt_psum hpos (show 0 < 1 by lia) (by lia)
    simp only [psum_cons_succ, psum_zero] at this ⊢
    lia
  have c1 : (pairWord X Y)[1]'(by lia) = false := by
    rw [pairWord_getElem_run (j := 1) (by rw [hρ]; simp) (by rw [hρ]; simp), hc]; rfl
  have c2 : (pairWord X Y)[2]'(by lia) = true := by
    rw [pairWord_getElem_run (j := 2) (by rw [hρ]; simp) hp3, hc]; rfl
  rw [pairWord_getElem] at c1 c2
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at c1 c2
  have hL1Y : (pairList X Y)[1] ∈ Y := (pairList_getElem_mem (by lia)).resolve_left c1
  -- the arc `(L[0], L[2])` of `X`
  have ha : ((pairList X Y)[0], (pairList X Y)[2]) ∈ arcsIn X := by
    refine mem_arcsIn.2 ⟨h0, c2, (pairList_lt_iff _ _).2 (by lia), fun x hx hb ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := exists_pairList_idx (Y := Y) (Or.inl hx)
    obtain rfl : s = 1 := by
      lia [(pairList_lt_iff (by lia) hs).1 hb.1, (pairList_lt_iff hs (by lia)).1 hb.2]
    exact disjoint_left.1 hXY hx hL1Y
  -- `Y` has at least two elements: count the letters `false`
  obtain ⟨y, hy, hy1⟩ : ∃ y ∈ Y, (pairList X Y)[1] < y := by
    by_contra! hno
    have hY1 : Y = {(pairList X Y)[1]} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hL1Y, fun y hy ↦ ?_⟩
      obtain ⟨s, hs, rfl⟩ := exists_pairList_idx (X := X) (Or.inr hy)
      have h2 : ¬ 1 < s := fun h ↦ ((pairList_lt_iff (by lia) hs).2 h).not_ge (hno _ hy)
      have h3 : s ≠ 0 := by rintro rfl; exact disjoint_left.1 hXY h0 hy
      obtain rfl : s = 1 := by lia
      rfl
    have hcount := count_false_pairWord hXY
    rw [eq_expand_runs (pairWord X Y), ← pairType, hρ, hc, hY1, card_singleton] at hcount
    obtain ⟨r, r', ρ', rfl⟩ : ∃ r r' ρ', ρ = r :: r' :: ρ' := by
      match ρ, hρ2 with | r :: r' :: ρ', _ => exact ⟨r, r', ρ', rfl⟩
    simp only [count_expand_cons, Bool.not_true, Bool.not_false, Bool.true_eq_false, ite_true,
      ite_false] at hcount
    lia [hpos r' (by simp)]
  obtain ⟨y₂, hb⟩ : ∃ y₂, ((pairList X Y)[1], y₂) ∈ arcsIn Y :=
    ⟨_, arcsIn_of_gt hL1Y ⟨y, mem_filter.2 ⟨hy, hy1⟩⟩⟩
  refine ⟨_, ha, _, hb, fun x hx ↦ ?_, fun y hy ↦ ?_, (pairList_lt_iff _ _).2 (by lia),
    (pairList_lt_iff _ _).2 (by lia), ?_⟩
  · obtain ⟨s, hs, rfl⟩ := exists_pairList_idx (Y := Y) (Or.inl hx)
    exact not_lt.1 fun h ↦ Nat.not_lt_zero _ ((pairList_lt_iff hs _).1 h)
  · obtain ⟨s, hs, rfl⟩ := exists_pairList_idx (X := X) (Or.inr hy)
    refine not_lt.1 fun h ↦ disjoint_left.1 hXY h0 ?_
    obtain rfl : s = 0 := by lia [(pairList_lt_iff hs (by lia)).1 h]
    exact hy
  · -- `L[2] < y₂`
    obtain ⟨-, hy₂, hy₂1, -⟩ : _ ∧ y₂ ∈ Y ∧ (pairList X Y)[1] < y₂ ∧ _ := mem_arcsIn.1 hb
    obtain ⟨s, hs, rfl⟩ := exists_pairList_idx (X := X) (Or.inr hy₂)
    have : s ≠ 2 := by rintro rfl; exact disjoint_left.1 hXY c2 hy₂
    exact (pairList_lt_iff (by lia) hs).2 (by lia [(pairList_lt_iff (by lia) hs).1 hy₂1])

/-- $P$ comes before $Q$: some $p\in P$ is smaller than every element of $Q$. For nonempty $P$
this means $\min P<\min Q$. -/
def Before (P Q : Finset ℕ) : Prop := ∃ p ∈ P, ∀ q ∈ Q, p < q

/-- `Before` is transitive. -/
lemma Before.trans {P Q R : Finset ℕ} (h1 : Before P Q) (h2 : Before Q R) :
    Before P R := by
  obtain ⟨p, hp, hpq⟩ := h1
  obtain ⟨q, hq, hqr⟩ := h2
  exact ⟨p, hp, fun r hr ↦ (hpq q hq).trans (hqr r hr)⟩

/-- `Before` is asymmetric. -/
lemma Before.not_symm {P Q : Finset ℕ} (h1 : Before P Q) (h2 : Before Q P) : False := by
  obtain ⟨p, hp, hpq⟩ := h1
  obtain ⟨q, hq, hqp⟩ := h2
  exact lt_asymm (hpq q hq) (hqp p hp)

/-- Of two disjoint nonempty sets, one comes before the other. -/
lemma before_or_before {P Q : Finset ℕ} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hPQ : Disjoint P Q) : Before P Q ∨ Before Q P := by
  rcases lt_trichotomy (P.min' hP) (Q.min' hQ) with h | h | h
  · exact Or.inl ⟨_, P.min'_mem hP, fun q hq ↦ h.trans_le (Q.min'_le q hq)⟩
  · exact absurd (h ▸ Q.min'_mem hQ) (Finset.disjoint_left.1 hPQ (P.min'_mem hP))
  · exact Or.inr ⟨_, Q.min'_mem hQ, fun p hp ↦ h.trans_le (P.min'_le p hp)⟩

/-- For distinct parts $X,Y$ with $\lvert X\rvert\ge2$, $s(X,Y)=0$ and $\min X<\min Y$, the first
arcs $(x_1,x_2)$ of $X$ and $(y_1,y_2)$ of $Y$ satisfy $x_1<y_1<x_2<y_2$. -/
lemma first_arcs_cross_of_slack (Λ : Finpartition S) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) (hX2 : 2 ≤ X.card) (hs : slack Λ X Y = 0)
    (hb : Before X Y) :
    ∃ a ∈ arcsIn X, ∃ b ∈ arcsIn Y, (∀ x ∈ X, a.1 ≤ x) ∧ (∀ y ∈ Y, b.1 ≤ y) ∧
      a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2 := by
  obtain ⟨r, hr⟩ := pairType_special Λ hX hY hXY hX2 hs
  exact first_arcs_cross (Λ.disjoint hX hY hXY) (ρ := List.replicate r 2 ++ [1, 1])
    (by rw [hr]; rfl) (by simp) hb

/-- The first arc of a part (the arc starting at its minimum) is unique. -/
lemma first_arc_unique {X : Finset ℕ} {a a' : ℕ × ℕ} (ha : a ∈ arcsIn X) (ha' : a' ∈ arcsIn X)
    (h : ∀ x ∈ X, a.1 ≤ x) (h' : ∀ x ∈ X, a'.1 ≤ x) : a = a' :=
  arcsIn_left_inj ha ha' (le_antisymm (h _ (mem_arcsIn.1 ha').1) (h' _ (mem_arcsIn.1 ha).1))

/-- Three distinct parts $X,Y,Z$ with $\lvert X\rvert,\lvert Y\rvert\ge2$, pairwise of slack $0$,
and $\min X<\min Y<\min Z$, give a $3$-crossing: the first arcs $(x_1,x_2),(y_1,y_2),(z_1,z_2)$
satisfy $x_1<y_1<z_1<x_2<y_2<z_2$. -/
lemma isThreeCrossing_of_triangle (Λ : Finpartition S) {X Y Z : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hZ : Z ∈ Λ.parts) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hX2 : 2 ≤ X.card) (hY2 : 2 ≤ Y.card)
    (sXY : slack Λ X Y = 0) (sXZ : slack Λ X Z = 0) (sYZ : slack Λ Y Z = 0)
    (bXY : Before X Y) (bXZ : Before X Z) (bYZ : Before Y Z) : IsThreeCrossing (Arc Λ) := by
  obtain ⟨a, ha, b, hb, ha1, hb1, h1, h2, h3⟩ :=
    first_arcs_cross_of_slack Λ hX hY hXY hX2 sXY bXY
  obtain ⟨a', ha', c, hc, ha1', hc1, h1', h2', h3'⟩ :=
    first_arcs_cross_of_slack Λ hX hZ hXZ hX2 sXZ bXZ
  obtain ⟨b', hb', c', hc', hb1', hc1', h1'', h2'', h3''⟩ :=
    first_arcs_cross_of_slack Λ hY hZ hYZ hY2 sYZ bYZ
  obtain rfl := first_arc_unique ha ha' ha1 ha1'
  obtain rfl := first_arc_unique hb hb' hb1 hb1'
  obtain rfl := first_arc_unique hc hc' hc1 hc1'
  exact ⟨a, mem_arcsOf.2 ⟨X, hX, ha⟩, b, mem_arcsOf.2 ⟨Y, hY, hb⟩, c,
    mem_arcsOf.2 ⟨Z, hZ, hc⟩, h1, h1'', h2', h3, h3''⟩

/-- The graph $G(\Lambda)$: its vertices are the elements of $V(\Lambda)$ (the parts of even
cardinality), and $X\sim Y$ iff $X\ne Y$, $\lvert X\rvert,\lvert Y\rvert\ge2$ and $s(X,Y)=0$, i.e.
$\{X,Y\}\in E(\Lambda)$. -/
def graphG (Λ : Finpartition S) : SimpleGraph {X // X ∈ evenParts Λ} where
  Adj X Y := X.1 ≠ Y.1 ∧ 2 ≤ X.1.card ∧ 2 ≤ Y.1.card ∧ slack Λ X.1 Y.1 = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, by rw [slack_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Elements of $V(\Lambda)$ are parts of $\Lambda$. -/
lemma mem_parts_of_mem_evenParts {Λ : Finpartition S} {X : Finset ℕ} (h : X ∈ evenParts Λ) :
    X ∈ Λ.parts := (mem_filter.1 h).1

/-- A triangle $X,Y,Z$ of $G(\Lambda)$ with $\min X<\min Y<\min Z$ gives a $3$-crossing. -/
private lemma isThreeCrossing_of_adj {Λ : Finpartition S} {X Y Z : {X // X ∈ evenParts Λ}}
    (hXY : (graphG Λ).Adj X Y) (hXZ : (graphG Λ).Adj X Z) (hYZ : (graphG Λ).Adj Y Z)
    (bXY : Before X.val Y.val) (bXZ : Before X.val Z.val) (bYZ : Before Y.val Z.val) :
    IsThreeCrossing (Arc Λ) :=
  isThreeCrossing_of_triangle Λ (mem_parts_of_mem_evenParts X.property)
    (mem_parts_of_mem_evenParts Y.property) (mem_parts_of_mem_evenParts Z.property) hXY.1 hXZ.1
    hYZ.1 hXY.2.1 hYZ.2.1 hXY.2.2.2 hXZ.2.2.2 hYZ.2.2.2 bXY bXZ bYZ

/-- **Lemma 3.2.** If $\Lambda$ is $3$-noncrossing, then $G(\Lambda)$ is triangle-free, i.e. has
no $3$-clique. -/
theorem lemma_3_2 (Λ : Finpartition S) (hΛ : IsThreeNoncrossing Λ) : (graphG Λ).CliqueFree 3 := by
  intro t ht
  obtain ⟨X, Y, Z, hXY, hXZ, hYZ, -⟩ := SimpleGraph.is3Clique_iff.1 ht
  apply hΛ
  have ne (P : {X // X ∈ evenParts Λ}) : P.val.Nonempty :=
    Λ.nonempty_of_mem_parts (mem_parts_of_mem_evenParts P.property)
  have key {P Q} (h : (graphG Λ).Adj P Q) : Before P.val Q.val ∨ Before Q.val P.val :=
    before_or_before (ne P) (ne Q) (Λ.disjoint (mem_parts_of_mem_evenParts P.property)
      (mem_parts_of_mem_evenParts Q.property) h.1)
  rcases key hXY with bXY | bYX <;> rcases key hXZ with bXZ | bZX <;>
    rcases key hYZ with bYZ | bZY
  · exact isThreeCrossing_of_adj hXY hXZ hYZ bXY bXZ bYZ
  · exact isThreeCrossing_of_adj hXZ hXY hYZ.symm bXZ bXY bZY
  · exact (bZX.not_symm (bXY.trans bYZ)).elim
  · exact isThreeCrossing_of_adj hXZ.symm hYZ.symm hXY bZX bZY bXY
  · exact isThreeCrossing_of_adj hXY.symm hYZ hXZ bYX bYZ bXZ
  · exact (bXZ.not_symm (bZY.trans bYX)).elim
  · exact isThreeCrossing_of_adj hYZ hXY.symm hXZ.symm bYZ bYX bZX
  · exact isThreeCrossing_of_adj hYZ.symm hXZ.symm hXY.symm bZY bZX bYX

/-! ### Sums over pairs of parts -/

/-- A sum over the off-diagonal of $s\times s$ is the sum over $s\times s$ minus the sum over the
diagonal. -/
lemma sum_offDiag_eq {α : Type*} [DecidableEq α] (s : Finset α) (f : α × α → ℚ) :
    ∑ p ∈ s.offDiag, f p = ∑ x ∈ s, ∑ y ∈ s, f (x, y) - ∑ x ∈ s, f (x, x) := by
  rw [← sum_product, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag s)]
  simp

/-- For a symmetric $g$, the sum over unordered pairs $\{X,Y\}\in\binom{\Lambda}{2}$ is half the
sum over ordered pairs of distinct parts. -/
lemma two_mul_sum_pairsOf (Λ : Finpartition S) (g : Finset ℕ → Finset ℕ → ℚ)
    (hg : ∀ X Y, g X Y = g Y X) :
    2 * ∑ p ∈ pairsOf Λ, g p.1 p.2 = ∑ p ∈ Λ.parts.offDiag, g p.1 p.2 := by
  classical
  rw [← sum_filter_add_sum_filter_not Λ.parts.offDiag (fun p ↦ p.1.min < p.2.min)]
  have : ∑ p ∈ Λ.parts.offDiag.filter (fun p ↦ ¬ p.1.min < p.2.min), g p.1 p.2 =
      ∑ p ∈ pairsOf Λ, g p.1 p.2 := by
    refine sum_nbij' Prod.swap Prod.swap (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ hg _ _)
    · simp only [mem_filter, mem_offDiag, pairsOf] at hp ⊢
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
      exact ⟨⟨h2, h1, h3.symm⟩, (not_lt.1 h4).lt_of_ne
        (min_ne_of_disjoint (Λ.nonempty_of_mem_parts h1) (Λ.disjoint h1 h2 h3)).symm⟩
    · simp only [mem_filter, mem_offDiag, pairsOf] at hp ⊢
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
      exact ⟨⟨h2, h1, h3.symm⟩, not_lt.2 h4.le⟩
  rw [this, pairsOf]; ring

/-- $\ell(\Lambda)$, the number of parts of $\Lambda$. -/
def ell (Λ : Finpartition S) : ℕ := Λ.parts.card
/-- $\ell_{\mathrm{even}}(\Lambda)=\lvert V(\Lambda)\rvert$, the number of parts of even
cardinality. -/
def ellEven (Λ : Finpartition S) : ℕ := (evenParts Λ).card
/-- $\ell_{\mathrm{odd}}(\Lambda)$, the number of parts of odd cardinality. -/
def ellOdd (Λ : Finpartition S) : ℕ := (Λ.parts.filter fun X ↦ Odd X.card).card

/-- $\ell_{\mathrm{even}}(\Lambda)+\ell_{\mathrm{odd}}(\Lambda)=\ell(\Lambda)$. -/
lemma ellEven_add_ellOdd (Λ : Finpartition S) : ellEven Λ + ellOdd Λ = ell Λ := by
  unfold ellEven ellOdd ell evenParts
  rw [← card_filter_add_card_filter_not (s := Λ.parts) (fun X ↦ Even X.card)]
  congr 2
  ext X; simp [Nat.not_even_iff_odd]

/-- $\lvert\mathsf{Arc}(\Lambda)\rvert=n-\ell(\Lambda)$, in the form
$\lvert\mathsf{Arc}(\Lambda)\rvert+\ell(\Lambda)=\lvert S\rvert$. -/
lemma card_Arc (Λ : Finpartition S) : (Arc Λ).card + ell Λ = S.card := by
  rw [Arc, card_arcsOf Λ.disjoint, ell, ← Λ.sum_card_parts, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl fun X hX ↦ Nat.sub_add_cancel (Λ.nonempty_of_mem_parts hX).card_pos

/-- $\sigma(X,Y)=\max(0,\lceil s(X,Y)\rceil-1)\in\mathbb Z$. -/
noncomputable def sigma (Λ : Finpartition S) (X Y : Finset ℕ) : ℤ :=
  max 0 (⌈slack Λ X Y⌉ - 1)

/-- The per-pair identity in the proof of Lemma 3.3: for distinct parts $X,Y\in\Lambda$, in
$\mathbb Q$,
$$2\sigma(X,Y)=2s(X,Y)-2+[\lvert X\rvert+\lvert Y\rvert\text{ odd}]+2[s(X,Y)=0],$$
where $[P]$ is $1$ if $P$ holds and $0$ otherwise. -/
lemma two_mul_sigma (Λ : Finpartition S) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) :
    (2 * sigma Λ X Y : ℚ) = 2 * slack Λ X Y - 2 + (if Odd (X.card + Y.card) then 1 else 0) +
      2 * (if slack Λ X Y = 0 then 1 else 0) := by
  obtain ⟨hs0, z, hz⟩ := lemma_2_3 Λ hX hY hXY
  have hz0 : 0 ≤ z := by qify; linarith
  have hzint : z = (X.card : ℤ) + Y.card - 2 * mPair Λ X Y - 2 := by
    qify
    linear_combination -card_add_card_eq_slack Λ X Y - 2 * hz
  unfold sigma
  rw [hz]
  rcases Int.even_or_odd' z with ⟨k, rfl | rfl⟩
  · -- `z = 2k`
    rw [show ((2 * k : ℤ) : ℚ) / 2 = k by push_cast; ring, Int.ceil_intCast,
      ite_eq_right (by rw [Nat.odd_iff]; lia)]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [ite_eq_right (Int.cast_ne_zero.2 hk0), max_eq_right (by lia)]
      push_cast; ring
  · -- `z = 2k + 1`
    have hk : ⌈((2 * k + 1 : ℤ) : ℚ) / 2⌉ = k + 1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    rw [hk, ite_eq_left (by rw [Nat.odd_iff]; lia),
      ite_eq_right (div_ne_zero (Int.cast_ne_zero.2 (by lia)) two_ne_zero),
      max_eq_right (by lia)]
    push_cast; ring

/-! ### Lemma 3.3 -/

/-- $\sum_{X,Y\in\Lambda}(\lvert X\rvert+\lvert Y\rvert)=2\ell(\Lambda)\,n$, summing over all
ordered pairs. -/
lemma sum_sum_card_add (Λ : Finpartition S) :
    ∑ X ∈ Λ.parts, ∑ Y ∈ Λ.parts, ((X.card : ℚ) + Y.card) = 2 * ell Λ * S.card := by
  have hn : (S.card : ℚ) = ∑ X ∈ Λ.parts, (X.card : ℚ) := by
    rw [← Λ.sum_card_parts]; push_cast; rfl
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← hn]
  unfold ell; ring

/-- The number of ordered pairs $(X,Y)$ of parts with $\lvert X\rvert+\lvert Y\rvert$ odd is
$2\ell_{\mathrm{odd}}(\Lambda)\ell_{\mathrm{even}}(\Lambda)$. -/
lemma sum_sum_odd (Λ : Finpartition S) :
    ∑ X ∈ Λ.parts, ∑ Y ∈ Λ.parts, (if Odd (X.card + Y.card) then (1 : ℚ) else 0) =
      2 * ellOdd Λ * ellEven Λ := by
  have inner : ∀ X ∈ Λ.parts, ∑ Y ∈ Λ.parts, (if Odd (X.card + Y.card) then (1 : ℚ) else 0) =
      if Even X.card then (ellOdd Λ : ℚ) else ellEven Λ := fun X _ ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    split_ifs with hX
    · unfold ellOdd; congr 2
      refine filter_congr fun Y _ ↦ ?_
      rw [Nat.odd_add']; simp [hX]
    · unfold ellEven evenParts; congr 2
      refine filter_congr fun Y _ ↦ ?_
      rw [Nat.odd_add]; simp [Nat.not_even_iff_odd.1 hX]
  rw [sum_congr rfl inner, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  unfold ellEven ellOdd evenParts
  simp only [Nat.not_even_iff_odd]
  ring

/-- **Lemma 3.3.** Let $\Lambda$ be a set partition of $S$ without singletons, and let
$n=\lvert S\rvert$. Then
$$n(n+6)-12\bigl(\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda)\bigr)
=(n-3\ell(\Lambda))^2+3\ell_{\mathrm{odd}}(\Lambda)^2
+3\bigl(\ell_{\mathrm{even}}(\Lambda)^2-4\lvert E(\Lambda)\rvert\bigr)
+12\sum_{\{X,Y\}\in\binom{\Lambda}{2}}\sigma(X,Y).$$
The identity is stated in $\mathbb Z$. -/
theorem lemma_3_3 (Λ : Finpartition S) (hns : ∀ X ∈ Λ.parts, X.card ≠ 1) :
    ((S.card : ℤ) * (S.card + 6)) - 12 * ((Arc Λ).card + m (Arc Λ)) =
      ((S.card : ℤ) - 3 * ell Λ) ^ 2 + 3 * (ellOdd Λ : ℤ) ^ 2 +
        3 * ((ellEven Λ : ℤ) ^ 2 - 4 * (edgesE Λ).card) +
        12 * ∑ p ∈ pairsOf Λ, sigma Λ p.1 p.2 := by
  qify
  set P := pairsOf Λ
  have hsym := two_mul_sum_pairsOf Λ
  -- `F1`: `|Arc| + ℓ = n`
  have F1 : ((Arc Λ).card : ℚ) + ell Λ = S.card := by exact_mod_cast card_Arc Λ
  -- `F2`: `m = Σ m(X, Y)`
  have F2 : (m (Arc Λ) : ℚ) = ∑ p ∈ P, (mPair Λ p.1 p.2 : ℚ) := by
    rw [m_eq_sum_mPair]; push_cast; rfl
  -- `F3`: `Σ (|X| + |Y|) = (ℓ - 1) n`
  have F3 : 2 * ∑ p ∈ P, ((p.1.card : ℚ) + p.2.card) = 2 * ell Λ * S.card - 2 * S.card := by
    rw [hsym (fun X Y ↦ (X.card : ℚ) + Y.card) (fun X Y ↦ add_comm _ _),
      sum_offDiag_eq Λ.parts (fun p ↦ (p.1.card : ℚ) + p.2.card)]
    simp only
    rw [sum_sum_card_add]
    have : ∑ x ∈ Λ.parts, ((x.card : ℚ) + x.card) = 2 * S.card := by
      rw [← Λ.sum_card_parts, Nat.cast_sum, mul_sum]; simp only [two_mul]
    rw [this]
  -- `F4`: `#P = ℓ(ℓ - 1)/2`
  have F4 : 2 * (P.card : ℚ) = (ell Λ : ℚ) ^ 2 - ell Λ := by
    have := hsym (fun _ _ ↦ (1 : ℚ)) (fun _ _ ↦ rfl)
    rw [sum_offDiag_eq] at this
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [this, ell]; ring
  -- `F5`: `#{odd pairs} = ℓ_odd ℓ_even`
  have F5 : 2 * ∑ p ∈ P, (if Odd (p.1.card + p.2.card) then (1 : ℚ) else 0) =
      2 * ellOdd Λ * ellEven Λ := by
    rw [hsym (fun X Y ↦ if Odd (X.card + Y.card) then (1 : ℚ) else 0)
      (fun X Y ↦ by rw [add_comm]),
      sum_offDiag_eq Λ.parts (fun p ↦ if Odd (p.1.card + p.2.card) then (1 : ℚ) else 0)]
    simp only
    rw [sum_sum_odd]
    have : ∀ x ∈ Λ.parts, (if Odd (x.card + x.card) then (1 : ℚ) else 0) = 0 :=
      fun x _ ↦ ite_eq_right (Nat.not_odd_iff_even.2 ⟨x.card, rfl⟩)
    rw [sum_congr rfl this, sum_const_zero, sub_zero]
  -- `F6`: `#{pairs with s = 0} = |E(Λ)|`
  have F6 : ∑ p ∈ P, (if slack Λ p.1 p.2 = 0 then (1 : ℚ) else 0) = (edgesE Λ).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, edgesE]
    congr 2
    refine filter_congr fun p hp ↦ ?_
    obtain ⟨h1, h2, -⟩ := mem_offDiag.1 (mem_filter.1 hp).1
    exact ⟨fun h ↦ ⟨by lia [hns _ h1, (Λ.nonempty_of_mem_parts h1).card_pos],
      by lia [hns _ h2, (Λ.nonempty_of_mem_parts h2).card_pos], h⟩, fun h ↦ h.2.2⟩
  -- `F7`, `F8`: summing the per-pair identities
  have F8 : 2 * ∑ p ∈ P, (sigma Λ p.1 p.2 : ℚ) =
      ∑ p ∈ P, (2 * slack Λ p.1 p.2 - 2 +
        (if Odd (p.1.card + p.2.card) then (1 : ℚ) else 0) +
        2 * (if slack Λ p.1 p.2 = 0 then 1 else 0)) := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 (mem_filter.1 hp).1
    exact two_mul_sigma Λ h1 h2 h3
  have F7 : 2 * ∑ p ∈ P, slack Λ p.1 p.2 =
      ∑ p ∈ P, ((p.1.card : ℚ) + p.2.card) - 2 * ∑ p ∈ P, (mPair Λ p.1 p.2 : ℚ) -
        2 * P.card := by
    rw [mul_sum, mul_sum, mul_comm (2 : ℚ) (P.card : ℚ), ← nsmul_eq_mul, ← sum_const,
      ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ ↦ by unfold slack; ring
  have F6' : ∑ p ∈ P, 2 * (if slack Λ p.1 p.2 = 0 then (1 : ℚ) else 0) =
      2 * (edgesE Λ).card := by rw [← mul_sum, F6]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum] at F8
  have hℓ : (ellEven Λ : ℚ) + ellOdd Λ = ell Λ := by exact_mod_cast ellEven_add_ellOdd Λ
  rw [F2]
  linear_combination (-6 : ℚ) * F8 + (-6 : ℚ) * F7 + (-6 : ℚ) * F6' + (-3 : ℚ) * F3 +
    12 * F4 + (-3 : ℚ) * F5 + (-12 : ℚ) * F1 +
    (-3 : ℚ) * ((ell Λ : ℚ) + ellOdd Λ + ellEven Λ) * hℓ

/-! ### Mantel's theorem for $G(\Lambda)$ -/

/-- $\lvert E(\Lambda)\rvert$ is the number of edges of $G(\Lambda)$ (this uses Lemma 3.1). -/
lemma card_edgesE_eq (Λ : Finpartition S) [DecidableRel (graphG Λ).Adj]
    [Fintype (graphG Λ).edgeSet] : (edgesE Λ).card = (graphG Λ).edgeFinset.card := by
  set C : Finset ℕ → Finset ℕ → Prop :=
    fun X Y ↦ 2 ≤ X.card ∧ 2 ≤ Y.card ∧ slack Λ X Y = 0 with hC
  -- ordered pairs with property `C`
  have h1 : 2 * (edgesE Λ).card = (Λ.parts.offDiag.filter fun p ↦ C p.1 p.2).card := by
    qify
    have := two_mul_sum_pairsOf Λ (fun X Y ↦ if C X Y then (1 : ℚ) else 0) fun X Y ↦ by
      simp only [hC]; rw [slack_comm]; congr 1; exact propext and_left_comm
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_one] at this
    rw [← this, edgesE]
  -- darts of `G(Λ)`
  have h2 : Fintype.card (graphG Λ).Dart = (Λ.parts.offDiag.filter fun p ↦ C p.1 p.2).card := by
    rw [← card_univ]
    refine card_bij (fun d _ ↦ (d.fst.val, d.snd.val)) (fun d _ ↦ ?_) (fun d _ d' _ h ↦ ?_)
      (fun p hp ↦ ?_)
    · obtain ⟨hne, hX2, hY2, hs⟩ := d.adj
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨mem_parts_of_mem_evenParts d.fst.property,
        mem_parts_of_mem_evenParts d.snd.property, hne⟩, hX2, hY2, hs⟩
    · simp only [Prod.mk.injEq] at h
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    · obtain ⟨hpd, hX2, hY2, hs⟩ := mem_filter.1 hp
      obtain ⟨hX, hY, hXY⟩ := mem_offDiag.1 hpd
      obtain ⟨eX, eY⟩ := lemma_3_1 Λ hX hY hXY hX2 hs
      exact ⟨⟨(⟨p.1, mem_filter.2 ⟨hX, eX⟩⟩, ⟨p.2, mem_filter.2 ⟨hY, eY⟩⟩),
        ⟨hXY, hX2, hY2, hs⟩⟩, mem_univ _, rfl⟩
  have h3 : Fintype.card (graphG Λ).Dart = 2 * (graphG Λ).edgeFinset.card := by
    convert (graphG Λ).dart_card_eq_twice_card_edges using 3
    ext e; simp
  lia

/-- Mantel's theorem applied to $G(\Lambda)$: if $\Lambda$ is $3$-noncrossing, then
$4\lvert E(\Lambda)\rvert\le\ell_{\mathrm{even}}(\Lambda)^2$. It follows from Lemma 3.2 and the
case $r=2$ of Turán's theorem in Mathlib. -/
lemma four_mul_card_edgesE_le (Λ : Finpartition S) (hΛ : IsThreeNoncrossing Λ) :
    4 * (edgesE Λ).card ≤ ellEven Λ ^ 2 := by
  classical
  have hM := (lemma_3_2 Λ hΛ).card_edgeFinset_le (r := 2)
  rw [SimpleGraph.turanNumber_two, Fintype.card_coe] at hM
  rw [card_edgesE_eq Λ, ellEven]
  lia [Nat.div_mul_le_self ((evenParts Λ).card ^ 2) 4]

/-! ### Theorem 1.2 -/

/-- Theorem 1.2 for $3$-noncrossing set partitions without singletons, in the form
$12(\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda))\le n(n+6)$. -/
lemma upper_bound_of_no_singletons (Λ : Finpartition S) (hΛ : IsThreeNoncrossing Λ)
    (hns : ∀ X ∈ Λ.parts, X.card ≠ 1) :
    12 * ((Arc Λ).card + m (Arc Λ)) ≤ S.card * (S.card + 6) := by
  have hid := lemma_3_3 Λ hns
  have hE : (4 : ℤ) * (edgesE Λ).card ≤ (ellEven Λ : ℤ) ^ 2 := by
    exact_mod_cast four_mul_card_edgesE_le Λ hΛ
  zify
  linarith [show 0 ≤ ∑ p ∈ pairsOf Λ, sigma Λ p.1 p.2 from sum_nonneg fun p _ ↦ le_max_left _ _,
    sq_nonneg ((S.card : ℤ) - 3 * ell Λ), sq_nonneg (ellOdd Λ : ℤ)]

/-- Removing the singletons of a set partition: the restriction of $\Lambda$ to the union of its
parts with at least two elements. -/
def removeSingletons (Λ : Finpartition S) :
    Finpartition ((Λ.parts.filter fun X ↦ X.card ≠ 1).sup id) :=
  Λ.ofSubset (filter_subset _ _) rfl

/-- Removing singletons does not change the arcs. -/
lemma Arc_removeSingletons (Λ : Finpartition S) : Arc (removeSingletons Λ) = Arc Λ := by
  ext a
  simp only [Arc, removeSingletons, Finpartition.ofSubset, mem_arcsOf, mem_filter]
  constructor
  · rintro ⟨X, ⟨hX, -⟩, ha⟩; exact ⟨X, hX, ha⟩
  · rintro ⟨X, hX, ha⟩
    refine ⟨X, ⟨hX, fun h1 ↦ ?_⟩, ha⟩
    obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    obtain ⟨hu, hv, huv, -⟩ := mem_arcsIn.1 ha
    exact huv.ne ((mem_singleton.1 hu).trans (mem_singleton.1 hv).symm)

/-- $\nu$ is monotone. -/
lemma nu_mono {a b : ℕ} (h : a ≤ b) : nu a ≤ nu b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by lia))

/-- **Theorem 1.2** (second inequality, for set partitions of any finite $S\subseteq\mathbb N$). If
$\Lambda$ is $3$-noncrossing, then
$$\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda)\le\nu(\lvert S\rvert).$$ -/
theorem upper_bound (Λ : Finpartition S) (hΛ : IsThreeNoncrossing Λ) :
    (Arc Λ).card + m (Arc Λ) ≤ nu S.card := by
  have hA := Arc_removeSingletons Λ
  have h := upper_bound_of_no_singletons (removeSingletons Λ)
    (by rwa [IsThreeNoncrossing, hA]) fun X hX ↦ (mem_filter.1 hX).2
  rw [hA] at h
  calc (Arc Λ).card + m (Arc Λ) ≤ nu ((Λ.parts.filter fun X ↦ X.card ≠ 1).sup id).card := by
        unfold nu; rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith
    _ ≤ nu S.card := nu_mono (card_le_card ((sup_mono (filter_subset _ _)).trans Λ.sup_parts.le))

end NCMax

end
