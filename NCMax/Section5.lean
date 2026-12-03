module

public import NCMax.Basic.Reflect

import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Qify

/-!
# §5. Forbidden configurations

Let $\Lambda$ be an extremal set partition of a finite set $S\subseteq\mathbb N$ with
$n=\lvert S\rvert\ge8$, and let $(a,b)\in\mathsf{Arc}(\Lambda)$. Proposition 5.1 forbids four
configurations of two further arcs $(i,j),(k,l)$ relative to $(a,b)$. As a consequence
(Corollary 5.2), two arcs nested under a common arc are nested. The proofs use Lemmas 5.3–5.5,
which restrict $\mathsf{type}(X,Y)$ for pairs of parts of an extremal set partition.

## Main definitions

* `Crosses`: two arcs cross.
* `IsFirstArc`, `IsLastArc`: the first and the last arc of a part.
* `outer1`, `outer2`, `innerExcess`: for $\rho=(\rho_1,\dots,\rho_k)$, the sums
  $\rho_1+\rho_2$ and $\rho_{k-1}+\rho_k$, and the interior excess
  $\sum_{i=3}^{k-2}(\rho_i-2[\rho_i\ge2])$.

## Main statements

* `lemma_5_3`: **Lemma 5.3.** If $n\ge8$ and $\Lambda$ is extremal, then
  $\ell_{\mathrm{even}}(\Lambda)\ge2$.
* `lemma_5_4`: **Lemma 5.4.** Let $\Lambda$ be extremal and let $X,Y\in\Lambda$ be distinct. If
  $m(X,Y)=0$, then $\lvert X\rvert=\lvert Y\rvert=2$ and $s(X,Y)=1$.
* `lemma_5_5`: **Lemma 5.5.** Let $\Lambda$ be extremal with $\ell_{\mathrm{even}}(\Lambda)\ge2$,
  and let $X,Y\in\Lambda$ be distinct with $\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$. Then
  (i) $\rho_i\le2$ for $1\le i\le k$; (ii) $\rho_i=2$ for $3\le i\le k-2$; (iii) if $k\ge4$, then
  $\rho_1+\rho_2\le3$ and $\rho_{k-1}+\rho_k\le3$.
* `prop_5_1` (and `prop_5_1_i`–`prop_5_1_iv`): **Proposition 5.1.** Let $n\ge8$, let $\Lambda$ be
  extremal, and let $(a,b),(i,j),(k,l)\in\mathsf{Arc}(\Lambda)$. Then none of the following holds:
  (i) $a<i<j=k<l<b$; (ii) $a<i<j<k<l<b$; (iii) $a<i<k<j<l<b$; (iv) $i<k<a<b<j<l$.
* `cor_5_2`: **Corollary 5.2.** Let $n\ge8$, let $\Lambda$ be extremal, and fix
  $(a,b)\in\mathsf{Arc}(\Lambda)$. Let $(i,j),(k,l)\in\mathsf{Arc}(\Lambda)$ with $a<i,j,k,l<b$. If
  $i<k$, then $a<i<k<l<j<b$.

The file also contains a toolkit for these proofs: extremal set partitions have no $2$-chains
(`IsExtremalS.no_two_chain`); three pairwise crossing arcs form a $3$-crossing
(`isThreeCrossing_of_crosses`); $m(X,Y)=0$ if $X$ and $Y$ do not alternate
(`mPair_eq_zero_of_not_alternate`); three elements of $X$ with no element of $Y$ between them give
an entry $\ge3$ of $\mathsf{type}(X,Y)$ (`exists_run_ge_three`); if $x_1<x_2<\min Y<y_2$ with
$x_1,x_2\in X$, $y_2\in Y$ and no element of $X$ between $\min Y$ and $y_2$, then
$\rho_1+\rho_2\ge4$ for $\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$ with $k\ge4$
(`first_two_runs_ge'`, the paper's $\mathsf{type}(X,Y)=(2,2,\dots)$ in Proposition 5.1 (ii)); and
if $X\ne Y$ are parts with $\lvert X\rvert\ge2$ and $s(X,Y)=0$, then the first arcs of $X$ and $Y$
cross, and so do their last arcs (`arcs_cross_of_slack_zero`).

## Implementation notes

* As in §4, the results are stated for set partitions of an arbitrary finite set
  $S\subseteq\mathbb N$, with $n=\lvert S\rvert$.
* $\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$ is the list `pairType X Y`, indexed from $0$:
  $\rho_i$ is `(pairType X Y).getD (i - 1) 0`.
* The paper's "by symmetry" is proved by reflecting by $x\mapsto N-x$ (`Finpartition.reflect`):
  for last arcs in Lemma 5.5 (`last_arcs_cross_of_type`), for the case $j=\max X$ of
  Proposition 5.1 (ii), and for the case $\lvert Y\rvert=2$ of Proposition 5.1 (iii).
* Gaps of the paper filled here:
  * In Lemma 5.5, in the case $s(X,Y)=\tfrac12$, the type of the pair $\{X,Z\}$ has at least $4$
    parts and $s(X,Z)=\tfrac12$ (`lemma_5_5_half_case`).
  * In Proposition 5.1 (ii), only $\rho_1,\rho_2\ge2$ is visible (the paper writes
    $\mathsf{type}(X,Y)=(2,2,\dots)$), and $\rho_2\ge2$ needs part (i) (`prop_5_1_ii_aux`).
  * Each use of Lemma 5.5 cites Lemma 5.3 for its hypothesis $\ell_{\mathrm{even}}(\Lambda)\ge2$.
-/

@[expose] public section

namespace NCMax

open Finset

variable {S : Finset ℕ} {Λ : Finpartition S}

/-! ### Chains in extremal set partitions -/

/-- For every chain $l$ of $A$, there is a maximal chain of $A$ at least as long as $l$ (in the
proof, an extension of $l$). -/
lemma exists_isMaxChain_length_ge {A : Finset (ℕ × ℕ)} {l : List ℕ} (h : IsChainSeq A l) :
    ∃ l', IsMaxChain A l' ∧ l.length ≤ l'.length := by
  classical
  set P : ℕ → Prop := fun t ↦ ∃ q, IsChainSeq A q ∧ (∃ p s, q = p ++ l ++ s) ∧ q.length = t
  have hP : P l.length := ⟨l, h, ⟨[], [], by simp⟩, rfl⟩
  have hbound : ∀ t, P t → t ≤ (verts A).card := fun _ ⟨_, hq, _, ht⟩ ↦ ht ▸ hq.length_le
  obtain ⟨q, hq, ⟨p, s, hps⟩, hlen⟩ := Nat.findGreatest_spec (hbound _ hP) hP
  have key : ¬ P (q.length + 1) := fun h' ↦ by
    lia [Nat.le_findGreatest (hbound _ h') h']
  exact ⟨q, ⟨hq, fun x hx ↦ key ⟨x :: q, hx, ⟨x :: p, s, by simp [hps]⟩, by simp⟩,
    fun x hx ↦ key ⟨q ++ [x], hx, ⟨p, s ++ [x], by simp [hps]⟩, by simp⟩⟩,
    by lia [Nat.le_findGreatest (hbound _ hP) hP]⟩

/-- If $n\ge2$, an extremal set partition has no $2$-chains: every chain is a $1$-chain, i.e.
a list of $4$ elements. -/
lemma IsExtremalS.no_two_chain (hn : 2 ≤ S.card) (h : IsExtremalS Λ) {l : List ℕ}
    (hl : IsChainSeq (Arc Λ) l) : l.length = 4 := by
  obtain ⟨l', hl', hlen⟩ := exists_isMaxChain_length_ge hl
  have := prop_4_1_vi hn h hl'
  unfold chainLength at this
  lia [hl.1]

/-- If $n\ge2$, an extremal set partition has no $2$-chain $x_0<x_1<x_2<x_3<x_4$: the arcs
$(x_0,x_2),(x_1,x_3),(x_2,x_4)$ cannot all occur. -/
lemma IsExtremalS.not_two_chain (hn : 2 ≤ S.card) (h : IsExtremalS Λ) {x₀ x₁ x₂ x₃ x₄ : ℕ}
    (h1 : (x₀, x₂) ∈ Arc Λ) (h2 : (x₁, x₃) ∈ Arc Λ) (h3 : (x₂, x₄) ∈ Arc Λ)
    (o1 : x₀ < x₁) (o2 : x₁ < x₂) (o3 : x₂ < x₃) (o4 : x₃ < x₄) : False := by
  have hc : IsChainSeq (Arc Λ) [x₀, x₁, x₂, x₃, x₄] := by
    refine ⟨by simp, ?_, fun j hj ↦ ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
        false_imp_iff, imp_true_iff, List.Pairwise.nil, and_true]
      lia
    · simp only [List.length_cons, List.length_nil] at hj
      match j, hj with
      | 0, _ => simpa using h1
      | 1, _ => simpa using h2
      | 2, _ => simpa using h3
  simpa using h.no_two_chain hn hc

/-! ### Crossing arcs -/

/-- Two arcs $(i,j),(k,l)$ cross (in either order): $i<k<j<l$ or $k<i<l<j$. -/
def Crosses (a b : ℕ × ℕ) : Prop :=
  (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2)

/-- Crossing is symmetric. -/
lemma Crosses.symm {a b : ℕ × ℕ} (h : Crosses a b) : Crosses b a := by
  unfold Crosses at *; tauto

/-- Three pairwise crossing arcs of $A$ form a $3$-crossing. -/
lemma isThreeCrossing_of_crosses {A : Finset (ℕ × ℕ)} {a b c : ℕ × ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c) :
    IsThreeCrossing A := by
  unfold Crosses at hab hac hbc
  -- sort the three arcs by their left endpoints
  rcases hab with hab | hab <;> rcases hac with hac | hac <;> rcases hbc with hbc | hbc
  all_goals first
    | exact ⟨a, ha, b, hb, c, hc, by lia, by lia, by lia, by lia, by lia⟩
    | exact ⟨a, ha, c, hc, b, hb, by lia, by lia, by lia, by lia, by lia⟩
    | exact ⟨b, hb, a, ha, c, hc, by lia, by lia, by lia, by lia, by lia⟩
    | exact ⟨b, hb, c, hc, a, ha, by lia, by lia, by lia, by lia, by lia⟩
    | exact ⟨c, hc, a, ha, b, hb, by lia, by lia, by lia, by lia, by lia⟩
    | exact ⟨c, hc, b, hb, a, ha, by lia, by lia, by lia, by lia, by lia⟩

/-- An arc of a part $X\in\Lambda$ is an arc of $\Lambda$. -/
lemma arcsIn_mem_Arc {X : Finset ℕ} (hX : X ∈ Λ.parts) {a : ℕ × ℕ} (ha : a ∈ arcsIn X) :
    a ∈ Arc Λ := mem_arcsOf.2 ⟨X, hX, ha⟩

/-- `mem_arcsIn` for an arc given as a pair $(u,v)$, with the projections reduced. -/
private lemma mem_arcsIn' {X : Finset ℕ} {u v : ℕ} (h : (u, v) ∈ arcsIn X) :
    u ∈ X ∧ v ∈ X ∧ u < v ∧ ∀ x ∈ X, ¬ (u < x ∧ x < v) :=
  mem_arcsIn.1 h

/-! ### The part of an element -/

/-- Every arc of $\Lambda$ is an arc of some part $X\in\Lambda$. -/
lemma Arc_part (Λ : Finpartition S) {a : ℕ × ℕ} (ha : a ∈ Arc Λ) :
    ∃ X ∈ Λ.parts, a ∈ arcsIn X := mem_arcsOf.1 ha

/-- Two parts of $\Lambda$ with a common element are equal. -/
lemma part_eq_of_mem_of_mem {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts) {x : ℕ}
    (hxX : x ∈ X) (hxY : x ∈ Y) : X = Y :=
  Λ.eq_of_mem_parts hX hY hxX hxY

/-- Every element of the ground set $S$ lies in a part of $\Lambda$. -/
lemma exists_part {x : ℕ} (hx : x ∈ S) : ∃ X ∈ Λ.parts, x ∈ X := Λ.exists_mem hx

/-- If $x<y$ are elements of $X$ (so $x$ is not the largest element of $X$), then $X$ has an
arc $(x,x')$ starting at $x$, with $x'\le y$. -/
lemma exists_arc_right {X : Finset ℕ} {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) (hxy : x < y) :
    ∃ x', (x, x') ∈ arcsIn X ∧ x' ≤ y := by
  have hne : (X.filter (x < ·)).Nonempty := ⟨y, mem_filter.2 ⟨hy, hxy⟩⟩
  exact ⟨_, arcsIn_of_gt hx hne, (X.filter (x < ·)).min'_le y (mem_filter.2 ⟨hy, hxy⟩)⟩

/-- If $y<x$ are elements of $X$ (so $x$ is not the smallest element of $X$), then $X$ has an
arc $(x',x)$ ending at $x$, with $y\le x'$. -/
lemma exists_arc_left {X : Finset ℕ} {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) (hyx : y < x) :
    ∃ x', (x', x) ∈ arcsIn X ∧ y ≤ x' := by
  have hne : (X.filter (· < x)).Nonempty := ⟨y, mem_filter.2 ⟨hy, hyx⟩⟩
  exact ⟨_, arcsIn_of_lt hx hne, (X.filter (· < x)).le_max' y (mem_filter.2 ⟨hy, hyx⟩)⟩

/-- If no arc of $X$ starts at $x\in X$, then $x=\max X$. -/
lemma le_of_no_arc_right {X : Finset ℕ} {x : ℕ} (hx : x ∈ X)
    (h : ∀ y, (x, y) ∈ arcsIn X → False) : ∀ z ∈ X, z ≤ x := fun z hz ↦ by
  by_contra! hc
  obtain ⟨y, hy, -⟩ := exists_arc_right hx hz hc
  exact h y hy

/-- If no arc of $X$ ends at $x\in X$, then $x=\min X$. -/
lemma ge_of_no_arc_left {X : Finset ℕ} {x : ℕ} (hx : x ∈ X)
    (h : ∀ y, (y, x) ∈ arcsIn X → False) : ∀ z ∈ X, x ≤ z := fun z hz ↦ by
  by_contra! hc
  obtain ⟨y, hy, -⟩ := exists_arc_left hx hz hc
  exact h y hy

/-! ### Alternation and long runs in $\mathsf{type}(X,Y)$ -/

/-- If $\mathsf{type}(X,Y)$ has at least $4$ parts, then $X$ and $Y$ alternate: there are
$x_1<y_1<x_2<y_2$ with $x_1,x_2$ in one of $X,Y$ and $y_1,y_2$ in the other. -/
lemma alternate_of_four_le {X Y : Finset ℕ}
    (hk : 4 ≤ (pairType X Y).length) :
    ∃ x₁ x₂ y₁ y₂, ((x₁ ∈ X ∧ x₂ ∈ X ∧ y₁ ∈ Y ∧ y₂ ∈ Y) ∨ (x₁ ∈ Y ∧ x₂ ∈ Y ∧ y₁ ∈ X ∧ y₂ ∈ X)) ∧
      x₁ < y₁ ∧ y₁ < x₂ ∧ x₂ < y₂ := by
  set ρ := pairType X Y
  have hpos : ∀ r ∈ ρ, 0 < r := runs_pos (pairWord X Y)
  have hsum : ρ.sum = (pairList X Y).length := by
    rw [show ρ = runs (pairWord X Y) from rfl, sum_runs, length_pairWord]
  have hlt := fun {i j} (h : i < j) (hj : j ≤ ρ.length) ↦ psum_lt_psum hpos h hj
  have hle := psum_le_sum ρ 4
  have h4 := hlt (show 3 < 4 by lia) hk
  -- the first letters of runs `0, 1, 2, 3`
  have col : ∀ j, j < 4 → ∃ ht : psum ρ j < (pairList X Y).length,
      decide ((pairList X Y)[psum ρ j] ∈ X) = runColor ((pairWord X Y).headD false) j := by
    intro j hj
    have ht : psum ρ j < (pairList X Y).length := by
      lia [psum_mono ρ (show j ≤ 3 by lia)]
    refine ⟨ht, ?_⟩
    rw [← pairWord_getElem (by simpa using ht)]
    exact pairWord_getElem_run le_rfl (hlt (by lia) (by lia)) _
  obtain ⟨t0, c0⟩ := col 0 (by lia)
  obtain ⟨t1, c1⟩ := col 1 (by lia)
  obtain ⟨t2, c2⟩ := col 2 (by lia)
  obtain ⟨t3, c3⟩ := col 3 (by lia)
  refine ⟨_, _, _, _, ?_, (pairList_lt_iff t0 t1).2 (hlt (by lia) (by lia)),
    (pairList_lt_iff t1 t2).2 (hlt (by lia) (by lia)),
    (pairList_lt_iff t2 t3).2 (hlt (by lia) (by lia))⟩
  unfold runColor at c0 c1 c2 c3
  simp only [Nat.zero_mod, ite_true, Nat.one_mod, Nat.reduceMod, one_ne_zero, ite_false]
    at c0 c1 c2 c3
  cases hc : (pairWord X Y).headD false <;> rw [hc] at c0 c1 c2 c3 <;>
    simp only [Bool.not_false, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not]
      at c0 c1 c2 c3
  · exact Or.inr ⟨(pairList_getElem_mem t0).resolve_left c0,
      (pairList_getElem_mem t2).resolve_left c2, c1, c3⟩
  · exact Or.inl ⟨c0, c2, (pairList_getElem_mem t1).resolve_left c1,
      (pairList_getElem_mem t3).resolve_left c3⟩

/-- If distinct parts $X,Y\in\Lambda$ do not alternate (there are no $x_1<y_1<x_2<y_2$ with
$x_1,x_2$ in one of $X,Y$ and $y_1,y_2$ in the other), then $m(X,Y)=0$. -/
lemma mPair_eq_zero_of_not_alternate {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y)
    (h : ∀ x₁ x₂ y₁ y₂, ((x₁ ∈ X ∧ x₂ ∈ X ∧ y₁ ∈ Y ∧ y₂ ∈ Y) ∨
      (x₁ ∈ Y ∧ x₂ ∈ Y ∧ y₁ ∈ X ∧ y₂ ∈ X)) → x₁ < y₁ → y₁ < x₂ → x₂ < y₂ → False) :
    mPair Λ X Y = 0 := by
  rw [lemma_2_2 Λ hX hY hXY, ite_eq_right]
  intro hk
  obtain ⟨x₁, x₂, y₁, y₂, hm, o1, o2, o3⟩ := alternate_of_four_le hk
  exact h x₁ x₂ y₁ y₂ hm o1 o2 o3

/-- If all elements of $Y$ lie strictly between the endpoints of an arc $(a,b)$ of $X$, then $X$
and $Y$ do not alternate. -/
lemma not_alternate_of_inside {X Y : Finset ℕ} {a b : ℕ} (hab : (a, b) ∈ arcsIn X)
    (hY : ∀ y ∈ Y, a < y ∧ y < b) :
    ∀ x₁ x₂ y₁ y₂, ((x₁ ∈ X ∧ x₂ ∈ X ∧ y₁ ∈ Y ∧ y₂ ∈ Y) ∨
      (x₁ ∈ Y ∧ x₂ ∈ Y ∧ y₁ ∈ X ∧ y₂ ∈ X)) → x₁ < y₁ → y₁ < x₂ → x₂ < y₂ → False := by
  obtain ⟨-, -, -, hb⟩ := mem_arcsIn' hab
  rintro x₁ x₂ y₁ y₂ (⟨-, h2, h3, h4⟩ | ⟨h1, h2, h3, -⟩) o1 o2 o3
  · exact hb x₂ h2 ⟨(hY _ h3).1.trans o2, o3.trans (hY _ h4).2⟩
  · exact hb y₁ h3 ⟨(hY _ h1).1.trans o1, o2.trans (hY _ h2).2⟩

/-- Let $X,Y$ be disjoint. Three elements $u<v<w$ of $X$ with no element of $Y$ between $u$
and $w$ give an entry $\ge3$ of $\mathsf{type}(X,Y)$, i.e. a run of length at least $3$. -/
lemma exists_run_ge_three {X Y : Finset ℕ} (hXY : Disjoint X Y) {u v w : ℕ} (hu : u ∈ X)
    (hv : v ∈ X) (hw : w ∈ X) (huv : u < v) (hvw : v < w)
    (hno : ∀ y ∈ Y, ¬ (u < y ∧ y < w)) : ∃ r ∈ pairType X Y, 3 ≤ r := by
  set ρ := pairType X Y
  have hpos : ∀ r ∈ ρ, 0 < r := runs_pos (pairWord X Y)
  have hsum : ρ.sum = (pairList X Y).length := by
    rw [show ρ = runs (pairWord X Y) from rfl, sum_runs, length_pairWord]
  obtain ⟨s, hs, rfl⟩ := exists_pairList_idx (X := X) (Y := Y) (Or.inl hu)
  obtain ⟨s', hs', rfl⟩ := exists_pairList_idx (X := X) (Y := Y) (Or.inl hv)
  obtain ⟨s'', hs'', rfl⟩ := exists_pairList_idx (X := X) (Y := Y) (Or.inl hw)
  have h1 := (pairList_lt_iff hs hs').1 huv
  have h2 := (pairList_lt_iff hs' hs'').1 hvw
  obtain ⟨j, hj, hj1, hj2⟩ := exists_run ρ (show s < ρ.sum by lia)
  -- position `s''` is still in run `j`
  have hin : s'' < psum ρ (j + 1) := by
    by_contra! hge
    have hp : psum ρ (j + 1) < (pairList X Y).length := by lia
    have hjk : j + 1 < ρ.length := by
      by_contra hc
      lia [psum_of_le_length (ρ := ρ) (show ρ.length ≤ j + 1 by lia)]
    have hlt := psum_lt_psum hpos (show j + 1 < j + 2 by lia) (by lia)
    have c1 : (pairWord X Y)[psum ρ (j + 1)]'(by simpa using hp) =
        runColor ((pairWord X Y).headD false) (j + 1) :=
      pairWord_getElem_run le_rfl hlt _
    have c0 : (pairWord X Y)[s]'(by simpa using hs) = runColor ((pairWord X Y).headD false) j :=
      pairWord_getElem_run hj1 hj2 _
    rw [pairWord_getElem] at c0 c1
    have hsX : decide ((pairList X Y)[s] ∈ X) = true := by simpa using hu
    have hne : runColor ((pairWord X Y).headD false) (j + 1) ≠
        runColor ((pairWord X Y).headD false) j := by
      rw [Ne, runColor_eq_iff]; lia
    have hY : (pairList X Y)[psum ρ (j + 1)] ∈ Y := by
      rcases pairList_getElem_mem (X := X) (Y := Y) hp with h | h
      · exact absurd (c1.symm.trans ((decide_eq_true h).trans (c0.symm.trans hsX).symm)) hne
      · exact h
    rcases Nat.lt_or_ge (psum ρ (j + 1)) s'' with hlt' | hge'
    · exact hno _ hY ⟨(pairList_lt_iff hs hp).2 (by lia), (pairList_lt_iff hp hs'').2 hlt'⟩
    · obtain rfl : psum ρ (j + 1) = s'' := by lia
      exact disjoint_left.1 hXY hw hY
  refine ⟨ρ[j], List.getElem_mem hj, ?_⟩
  lia [psum_succ (ρ := ρ) hj]

/-! ### Symmetry of $\mathsf{type}$ -/

/-- Swapping the two colors of the two-colored word with run lengths $\rho$ and first color $c$
gives the word with run lengths $\rho$ and first color $\lnot c$. -/
lemma map_not_expand (c : Bool) (ρ : List ℕ) : (expand c ρ).map not = expand (!c) ρ := by
  induction ρ generalizing c with
  | nil => rfl
  | cons r ρ ih => simp [expand, ih, List.map_replicate]

/-- Swapping the two colors of a word does not change its run lengths. -/
lemma runs_map_not (w : List Bool) : runs (w.map not) = runs w := by
  conv_lhs => rw [eq_expand_runs w, map_not_expand]
  exact runs_expand _ (runs_pos w)

/-- For disjoint $X,Y$, $\mathsf{type}(Y,X)=\mathsf{type}(X,Y)$. -/
lemma pairType_comm {X Y : Finset ℕ} (hXY : Disjoint X Y) : pairType Y X = pairType X Y := by
  unfold pairType
  rw [← runs_map_not (pairWord X Y)]
  congr 1
  unfold pairWord pairList
  rw [union_comm, List.map_map]
  refine List.map_congr_left fun z hz ↦ ?_
  rcases mem_union.1 ((mem_sort _).1 hz) with h | h
  · simp [h, disjoint_left.1 hXY h]
  · simp [h, disjoint_right.1 hXY h]

/-! ### First and last arcs -/

/-- `IsFirstArc X α`: $\alpha$ is the first arc of $X$, i.e. the arc of $X$ starting at
$\min X$. -/
def IsFirstArc (X : Finset ℕ) (a : ℕ × ℕ) : Prop := a ∈ arcsIn X ∧ ∀ x ∈ X, a.1 ≤ x

/-- `IsLastArc X β`: $\beta$ is the last arc of $X$, i.e. the arc of $X$ ending at
$\max X$. -/
def IsLastArc (X : Finset ℕ) (a : ℕ × ℕ) : Prop := a ∈ arcsIn X ∧ ∀ x ∈ X, x ≤ a.2

/-- A part has at most one first arc. -/
lemma IsFirstArc.unique {X : Finset ℕ} {a b : ℕ × ℕ} (ha : IsFirstArc X a) (hb : IsFirstArc X b) :
    a = b := first_arc_unique ha.1 hb.1 ha.2 hb.2

/-- A part has at most one last arc. -/
lemma IsLastArc.unique {X : Finset ℕ} {a b : ℕ × ℕ} (ha : IsLastArc X a) (hb : IsLastArc X b) :
    a = b :=
  arcsIn_right_inj ha.1 hb.1 (le_antisymm (hb.2 _ (mem_arcsIn.1 ha.1).2.1)
    (ha.2 _ (mem_arcsIn.1 hb.1).2.1))

/-- Let $X,Y$ be disjoint and nonempty. If $\mathsf{type}(X,Y)$ starts with $(1,1)$ and has at
least $4$ parts, then the first arcs of $X$ and $Y$ cross. -/
lemma first_arcs_cross_of_type {X Y : Finset ℕ} (hXY : Disjoint X Y) (hX : X.Nonempty)
    (hY : Y.Nonempty) {ρ : List ℕ} (hρ : pairType X Y = 1 :: 1 :: ρ) (hρ2 : 2 ≤ ρ.length) :
    ∃ a b, IsFirstArc X a ∧ IsFirstArc Y b ∧ Crosses a b := by
  rcases before_or_before hX hY hXY with hb | hb
  · obtain ⟨a, ha, b, hb', h1, h2, h3, h4, h5⟩ := first_arcs_cross hXY hρ hρ2 hb
    exact ⟨a, b, ⟨ha, h1⟩, ⟨hb', h2⟩, Or.inl ⟨h3, h4, h5⟩⟩
  · rw [← pairType_comm hXY] at hρ
    obtain ⟨b, hb', a, ha, h1, h2, h3, h4, h5⟩ := first_arcs_cross hXY.symm hρ hρ2 hb
    exact ⟨a, b, ⟨ha, h2⟩, ⟨hb', h1⟩, Or.inr ⟨h3, h4, h5⟩⟩

/-- Let $X,Y$ be disjoint and nonempty. If $\mathsf{type}(X,Y)$ ends with $(1,1)$ and has at
least $4$ parts, then the last arcs of $X$ and $Y$ cross. This is the reflection of
`first_arcs_cross_of_type`. -/
lemma last_arcs_cross_of_type {X Y : Finset ℕ} (hXY : Disjoint X Y) (hX : X.Nonempty)
    (hY : Y.Nonempty) {ρ : List ℕ} (hρ : pairType X Y = ρ ++ [1, 1]) (hρ2 : 2 ≤ ρ.length) :
    ∃ a b, IsLastArc X a ∧ IsLastArc Y b ∧ Crosses a b := by
  set N := (X ∪ Y).sup id
  have hXN : ∀ x ∈ X, x ≤ N := fun _ hx ↦ le_sup (f := id) (mem_union_left _ hx)
  have hYN : ∀ y ∈ Y, y ≤ N := fun _ hy ↦ le_sup (f := id) (mem_union_right _ hy)
  have hρR : pairType (reflSet N X) (reflSet N Y) = 1 :: 1 :: ρ.reverse := by
    rw [pairType_reflSet hXN hYN, hρ]; simp
  obtain ⟨a', b', ⟨ha', ha1⟩, ⟨hb', hb1⟩, hc⟩ := first_arcs_cross_of_type
    (disjoint_reflSet hXN hYN hXY) (hX.image _) (hY.image _) hρR (by simpa using hρ2)
  rw [arcsIn_reflSet hXN, mem_image] at ha'
  rw [arcsIn_reflSet hYN, mem_image] at hb'
  obtain ⟨a, ha, rfl⟩ := ha'
  obtain ⟨b, hb, rfl⟩ := hb'
  refine ⟨a, b, ⟨ha, fun x hx ↦ ?_⟩, ⟨hb, fun y hy ↦ ?_⟩, ?_⟩
  · have h1 := ha1 _ (sub_mem_reflSet (N := N) hx)
    simp only [reflArc] at h1; lia [hXN x hx]
  · have h1 := hb1 _ (sub_mem_reflSet (N := N) hy)
    simp only [reflArc] at h1; lia [hYN y hy]
  · unfold Crosses at hc ⊢; simp only [reflArc] at hc
    lia [hXN _ (mem_arcsIn.1 ha).2.1, hYN _ (mem_arcsIn.1 hb).2.1, (mem_arcsIn.1 ha).2.2.1,
      (mem_arcsIn.1 hb).2.2.1]

/-- Let $X\ne Y$ be parts of $\Lambda$ with $\lvert X\rvert\ge2$ and $s(X,Y)=0$. Then the first
arcs of $X$ and $Y$ cross, and the last arcs of $X$ and $Y$ cross. -/
lemma arcs_cross_of_slack_zero {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) (hX2 : 2 ≤ X.card) (hs : slack Λ X Y = 0) :
    (∃ a b, IsFirstArc X a ∧ IsFirstArc Y b ∧ Crosses a b) ∧
      (∃ a b, IsLastArc X a ∧ IsLastArc Y b ∧ Crosses a b) := by
  obtain ⟨r, hr⟩ := pairType_special Λ hX hY hXY hX2 hs
  have hd : Disjoint X Y := Λ.disjoint hX hY hXY
  exact ⟨first_arcs_cross_of_type hd (Λ.nonempty_of_mem_parts hX) (Λ.nonempty_of_mem_parts hY)
      (ρ := List.replicate r 2 ++ [1, 1]) (by rw [hr]; rfl) (by simp),
    last_arcs_cross_of_type hd (Λ.nonempty_of_mem_parts hX) (Λ.nonempty_of_mem_parts hY)
      (ρ := [1, 1] ++ List.replicate r 2) hr (by simp)⟩

/-- Pairwise crossing arcs of three parts of $\Lambda$ form a $3$-crossing of
$\mathsf{Arc}(\Lambda)$. This is applied to first arcs or to last arcs. -/
lemma isThreeCrossing_of_arcs {X Y Z : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hZ : Z ∈ Λ.parts) {a b c : ℕ × ℕ} (ha : a ∈ arcsIn X) (hb : b ∈ arcsIn Y) (hc : c ∈ arcsIn Z)
    (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c) : IsThreeCrossing (Arc Λ) :=
  isThreeCrossing_of_crosses (arcsIn_mem_Arc hX ha) (arcsIn_mem_Arc hY hb) (arcsIn_mem_Arc hZ hc)
    hab hac hbc

/-! ### Neighbors in $G(\Lambda)$ -/

/-- A part of even size (a vertex of $G(\Lambda)$) has at least $2$ elements. -/
lemma two_le_card_of_mem_evenParts {X : Finset ℕ} (hX : X ∈ evenParts Λ) : 2 ≤ X.card := by
  obtain ⟨hX, k, hk⟩ := mem_filter.1 hX
  lia [(Λ.nonempty_of_mem_parts hX).card_pos]

/-- Let $n\ge2$ and let $\Lambda$ be extremal with $\ell_{\mathrm{even}}(\Lambda)\ge2$. For
every even part $P$, there is an even part $Z$ adjacent in $G(\Lambda)$ to every even part on the
side of $P$: for each even part $Q$ with $Q=P$ or $s(P,Q)\ne0$, we have $Q\ne Z$ and
$s(Q,Z)=0$. -/
lemma exists_common_neighbor (hn : 2 ≤ S.card) (h : IsExtremalS Λ) (hℓ : 2 ≤ ellEven Λ)
    {P : Finset ℕ} (hP : P ∈ evenParts Λ) :
    ∃ Z ∈ evenParts Λ, ∀ Q ∈ evenParts Λ, (Q = P ∨ slack Λ P Q ≠ 0) →
      Q ≠ Z ∧ slack Λ Q Z = 0 := by
  classical
  obtain ⟨side, hadj, h0, h1⟩ := prop_4_1_v hn h
  -- the side of `P`
  have hsame : ∀ Q (hQ : Q ∈ evenParts Λ), (Q = P ∨ slack Λ P Q ≠ 0) →
      side ⟨Q, hQ⟩ = side ⟨P, hP⟩ := by
    rintro Q hQ (rfl | hs)
    · rfl
    · by_contra hne
      exact hs (by rw [slack_comm]; exact ((hadj ⟨Q, hQ⟩ ⟨P, hP⟩).2 hne).2.2.2)
  -- the other side is nonempty
  obtain ⟨⟨Z, hZV⟩, hZ⟩ : ∃ Z, side Z = !side ⟨P, hP⟩ := by
    by_contra! hno
    have key : (univ.filter fun X ↦ side X = !side ⟨P, hP⟩) = ∅ :=
      filter_eq_empty_iff.2 fun X _ ↦ hno X
    cases hp : side ⟨P, hP⟩ <;> simp only [hp, Bool.not_false, Bool.not_true] at key <;>
      simp only [key, card_empty] at h0 h1 <;> lia
  refine ⟨Z, hZV, fun Q hQ hside ↦ ?_⟩
  obtain ⟨hQZ, -, -, hs⟩ := (hadj ⟨Q, hQ⟩ ⟨Z, hZV⟩).2 (by simp [hsame Q hQ hside, hZ])
  exact ⟨hQZ, hs⟩

/-! ### Lemmas 5.3 and 5.4 -/

/-- **Lemma 5.3.** If $n\ge8$, every extremal set partition $\Lambda$ has
$\ell_{\mathrm{even}}(\Lambda)\ge2$. The paper's consequence that both parts of the complete
bipartite graph $G(\Lambda)$ are nonempty is used via `exists_common_neighbor`. -/
theorem lemma_5_3 (hn : 8 ≤ S.card) (h : IsExtremalS Λ) : 2 ≤ ellEven Λ := by
  have h3 := prop_4_1_iii (by lia) h
  have := abs_le.1 (prop_4_1_iv (by lia) h)
  have := ellEven_add_ellOdd Λ
  split_ifs at h3 with ho
  · -- `n` odd, so `n ≥ 9`
    lia [show S.card ≠ 8 from fun h8 ↦ absurd (h8 ▸ ho) (by decide)]
  · lia

/-- If $\Lambda$ has two distinct parts, then $n\ge2$. -/
lemma two_le_card_of_two_parts {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) : 2 ≤ S.card := by
  have := card_le_card (show X ∪ Y ⊆ S from union_subset (Λ.le hX) (Λ.le hY))
  rw [card_union_of_disjoint (s := X) (t := Y) (Λ.disjoint hX hY hXY)] at this
  lia [(Λ.nonempty_of_mem_parts hX).card_pos, (Λ.nonempty_of_mem_parts hY).card_pos]

/-- **Lemma 5.4.** Let $\Lambda$ be extremal and let $X,Y\in\Lambda$ be distinct parts. If
$m(X,Y)=0$, then $\lvert X\rvert=\lvert Y\rvert=2$ and $s(X,Y)=1$. -/
theorem lemma_5_4 (h : IsExtremalS Λ) {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) (hm : mPair Λ X Y = 0) : X.card = 2 ∧ Y.card = 2 ∧ slack Λ X Y = 1 := by
  have hn := two_le_card_of_two_parts hX hY hXY
  have hc := card_add_card_eq_slack Λ X Y
  rw [hm, Nat.cast_zero, mul_zero, add_zero] at hc
  have : X.card + Y.card ≤ 4 := by
    qify
    linarith [prop_4_1_ii hn h hX hY hXY]
  obtain ⟨hX2, hY2⟩ : X.card = 2 ∧ Y.card = 2 := by
    lia [prop_4_1_i hn h X hX, prop_4_1_i hn h Y hY, (Λ.nonempty_of_mem_parts hX).card_pos,
      (Λ.nonempty_of_mem_parts hY).card_pos]
  refine ⟨hX2, hY2, ?_⟩
  rw [hX2, hY2, Nat.cast_ofNat] at hc
  linarith

/-! ### Lemma 5.5 -/

/-- A run is at most the number of letters of its color: in the two-colored word with run
lengths $\rho$, the run $\rho_{j+1}$ (`ρ[j]`) is at most the number of letters of its color. -/
lemma getElem_le_count_expand (c : Bool) (ρ : List ℕ) (j : ℕ) (hj : j < ρ.length) :
    ρ[j] ≤ (expand c ρ).count (runColor c j) := by
  induction ρ generalizing c j with
  | nil => simp at hj
  | cons r ρ ih =>
    rw [count_expand_cons]
    match j with
    | 0 => simp [runColor]
    | j + 1 =>
      have := ih (!c) j (by simpa using hj)
      rw [runColor_succ] at this
      simp only [List.getElem_cons_succ]
      lia

/-- The first outer pair $\rho_1+\rho_2$ of $\rho=(\rho_1,\dots,\rho_k)$. -/
def outer1 (ρ : List ℕ) : ℕ := ρ.getD 0 0 + ρ.getD 1 0
/-- The last outer pair $\rho_{k-1}+\rho_k$ of $\rho=(\rho_1,\dots,\rho_k)$. -/
def outer2 (ρ : List ℕ) : ℕ := ρ.getD (ρ.length - 2) 0 + ρ.getD (ρ.length - 1) 0
/-- The interior excess $\sum_{i=3}^{k-2}(\rho_i-2[\rho_i\ge2])$ of $\rho=(\rho_1,\dots,\rho_k)$,
where $[\cdot]$ is the Iverson bracket. -/
def innerExcess (ρ : List ℕ) : ℕ :=
  ∑ j ∈ Ico 2 (ρ.length - 2), (ρ.getD j 0 - if 2 ≤ ρ.getD j 0 then 2 else 0)

/-- The decomposition behind the inequality (3) in the proof of Lemma 2.3 (`lemma_2_3`). If
$\rho$ has positive entries and $k\ge4$, then
$$\sum_{i=1}^k\rho_i+2=2m+(\rho_1+\rho_2)+(\rho_{k-1}+\rho_k)
  +\sum_{i=3}^{k-2}(\rho_i-2[\rho_i\ge2]),$$
where $m$ is the formula of Lemma 2.2 (`lemma_2_2`) for $m(X,Y)$ (`mFormula ρ`). Moreover
$\rho_1+\rho_2\ge2$ and $\rho_{k-1}+\rho_k\ge2$. -/
lemma excess_decomp (ρ : List ℕ) (hpos : ∀ r ∈ ρ, 0 < r) (hk : 4 ≤ ρ.length) :
    ρ.sum + 2 = 2 * mFormula ρ + outer1 ρ + outer2 ρ + innerExcess ρ ∧
      2 ≤ outer1 ρ ∧ 2 ≤ outer2 ρ := by
  obtain ⟨m, hm⟩ : ∃ m, ρ.length = m + 4 := ⟨ρ.length - 4, by lia⟩
  have g := one_le_getD hpos
  unfold outer1 outer2 innerExcess
  rw [mFormula_of_length hm, sum_split ρ m hm, hm, show m + 4 - 2 = m + 2 by lia,
    show m + 4 - 1 = m + 3 by lia]
  have hsplit : ∑ j ∈ Ico 2 (m + 2), ρ.getD j 0 = ∑ j ∈ Ico 2 (m + 2),
      (if 2 ≤ ρ.getD j 0 then 2 else 0) +
      ∑ j ∈ Ico 2 (m + 2), (ρ.getD j 0 - if 2 ≤ ρ.getD j 0 then 2 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> lia
  have hint : ∑ j ∈ Ico 2 (m + 2), (if 2 ≤ ρ.getD j 0 then 2 else 0) =
      2 * ((Ico 2 (m + 2)).filter fun j ↦ 2 ≤ ρ.getD j 0).card := by
    rw [sum_ite, sum_const, sum_const_zero]; simp [mul_comm]
  refine ⟨?_, ?_, ?_⟩ <;>
    lia [g 0 (by lia), g 1 (by lia), g (m + 2) (by lia), g (m + 3) (by lia)]

/-- If $\rho$ has positive entries and its interior excess vanishes, then $\rho_i=2$ for
$3\le i\le k-2$. -/
lemma interior_of_innerExcess_eq_zero (ρ : List ℕ) (hpos : ∀ r ∈ ρ, 0 < r)
    (h : innerExcess ρ = 0) : ∀ i ∈ Icc 3 (ρ.length - 2), ρ.getD (i - 1) 0 = 2 := by
  intro i hi
  rw [mem_Icc] at hi
  have hz := (sum_eq_zero_iff.1 h) (i - 1) (mem_Ico.2 ⟨by lia, by lia⟩)
  split_ifs at hz <;> lia [one_le_getD hpos (i - 1) (by lia)]

/-- If $\rho$ has positive entries, $k\ge4$ and $\rho_1+\rho_2=2$, then $\rho$ is $(1,1)$
followed by at least $2$ entries. -/
lemma eq_cons_of_outer1 {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) (hk : 4 ≤ ρ.length)
    (h : outer1 ρ = 2) : ∃ rest, ρ = 1 :: 1 :: rest ∧ 2 ≤ rest.length := by
  match ρ, hk with
  | a :: b :: rest, hk =>
    have := hpos a (by simp); have := hpos b (by simp)
    simp only [outer1, List.getD_cons_zero, List.getD_cons_succ, List.length_cons] at h hk
    exact ⟨rest, by congr <;> lia, by lia⟩

/-- If $\rho$ has positive entries, $k\ge4$ and $\rho_{k-1}+\rho_k=2$, then $\rho$ is at least
$2$ entries followed by $(1,1)$. -/
lemma eq_append_of_outer2 {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) (hk : 4 ≤ ρ.length)
    (h : outer2 ρ = 2) : ∃ rest, ρ = rest ++ [1, 1] ∧ 2 ≤ rest.length := by
  have h1 := hpos _ (List.getElem_mem (show ρ.length - 2 < ρ.length by lia))
  have h2 := hpos _ (List.getElem_mem (show ρ.length - 1 < ρ.length by lia))
  unfold outer2 at h
  rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)] at h
  refine ⟨ρ.take (ρ.length - 2), ?_, by simp; lia⟩
  conv_lhs => rw [← List.take_append_drop (ρ.length - 2) ρ]
  congr 1
  refine List.ext_getElem (by simp; lia) fun i hi _ ↦ ?_
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by lia
  · simp; lia
  · simp only [show ρ.length - 2 + 1 = ρ.length - 1 by lia, List.getElem_cons_succ,
      List.getElem_cons_zero]; lia

/-- Let $X\ne Y$ be parts with $\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$, $k\ge4$. Then
$$\lvert X\rvert+\lvert Y\rvert+2=2m(X,Y)+(\rho_1+\rho_2)+(\rho_{k-1}+\rho_k)
  +\sum_{i=3}^{k-2}(\rho_i-2[\rho_i\ge2]),$$
$\rho_1+\rho_2\ge2$ and $\rho_{k-1}+\rho_k\ge2$; if $\rho_1+\rho_2=2$, the first arcs of $X$ and
$Y$ cross; and if $\rho_{k-1}+\rho_k=2$, the last arcs of $X$ and $Y$ cross. -/
lemma pair_data {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) (hk : 4 ≤ (pairType X Y).length) :
    X.card + Y.card + 2 = 2 * mPair Λ X Y + outer1 (pairType X Y) + outer2 (pairType X Y) +
        innerExcess (pairType X Y) ∧
      2 ≤ outer1 (pairType X Y) ∧ 2 ≤ outer2 (pairType X Y) ∧
      (outer1 (pairType X Y) = 2 → ∃ a b, IsFirstArc X a ∧ IsFirstArc Y b ∧ Crosses a b) ∧
      (outer2 (pairType X Y) = 2 → ∃ a b, IsLastArc X a ∧ IsLastArc Y b ∧ Crosses a b) := by
  have hd : Disjoint X Y := Λ.disjoint hX hY hXY
  have hpos := runs_pos (pairWord X Y)
  obtain ⟨hdec, h1, h2⟩ := excess_decomp (pairType X Y) hpos hk
  rw [sum_pairType hd] at hdec
  have hm : mPair Λ X Y = mFormula (pairType X Y) := lemma_2_2 Λ hX hY hXY
  refine ⟨by rwa [hm], h1, h2, fun ho ↦ ?_, fun ho ↦ ?_⟩
  · obtain ⟨rest, hr, hr2⟩ := eq_cons_of_outer1 hpos hk ho
    exact first_arcs_cross_of_type hd (Λ.nonempty_of_mem_parts hX)
      (Λ.nonempty_of_mem_parts hY) hr hr2
  · obtain ⟨rest, hr, hr2⟩ := eq_append_of_outer2 hpos hk ho
    exact last_arcs_cross_of_type hd (Λ.nonempty_of_mem_parts hX)
      (Λ.nonempty_of_mem_parts hY) hr hr2

/-- For distinct parts $X,Y$ of an extremal $\Lambda$,
$2+2m(X,Y)\le\lvert X\rvert+\lvert Y\rvert\le4+2m(X,Y)$, i.e. $0\le s(X,Y)\le1$ (Lemma 2.3,
`lemma_2_3`, and Proposition 4.1 (ii)). -/
lemma card_bounds (h : IsExtremalS Λ) {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) :
    2 + 2 * mPair Λ X Y ≤ X.card + Y.card ∧ X.card + Y.card ≤ 4 + 2 * mPair Λ X Y := by
  constructor <;> qify <;> linarith [prop_4_1_ii (two_le_card_of_two_parts hX hY hXY) h hX hY hXY,
    (lemma_2_3 Λ hX hY hXY).1, card_add_card_eq_slack Λ X Y]

/-- If $n\ge2$ and $\Lambda$ is extremal, two distinct parts of $\Lambda$ cannot both have odd
size, since $\ell_{\mathrm{odd}}(\Lambda)\le1$ (Proposition 4.1 (iii)). -/
lemma not_both_odd (hn : 2 ≤ S.card) (h : IsExtremalS Λ) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) (oX : Odd X.card) (oY : Odd Y.card) : False := by
  have h3 := prop_4_1_iii hn h
  have : 2 ≤ ellOdd Λ := by
    rw [ellOdd, ← card_pair hXY]
    exact card_le_card (by simp [insert_subset_iff, hX, hY, oX, oY])
  split_ifs at h3 <;> lia

/-- In an extremal $\Lambda$, if each part has at most one arc with property `P`, then the
`P`-arcs of three parts cannot pairwise cross, since they would form a $3$-crossing. -/
private lemma not_cross₃ (P : Finset ℕ → ℕ × ℕ → Prop) (hP : ∀ {X a}, P X a → a ∈ arcsIn X)
    (hu : ∀ {X a b}, P X a → P X b → a = b) (h : IsExtremalS Λ) {X Y Z : Finset ℕ}
    (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts) (hZ : Z ∈ Λ.parts)
    (hXY : ∃ a b, P X a ∧ P Y b ∧ Crosses a b)
    (hXZ : ∃ a c, P X a ∧ P Z c ∧ Crosses a c)
    (hYZ : ∃ b c, P Y b ∧ P Z c ∧ Crosses b c) : False := by
  obtain ⟨a, b, ha, hb, hab⟩ := hXY
  obtain ⟨a', c, ha', hc, hac⟩ := hXZ
  obtain ⟨b', c', hb', hc', hbc⟩ := hYZ
  obtain rfl := hu ha ha'
  obtain rfl := hu hb hb'
  obtain rfl := hu hc hc'
  exact h.1 (isThreeCrossing_of_arcs hX hY hZ (hP ha) (hP hb) (hP hc) hab hac hbc)

/-- The last step of the case $s(P,Q)=\tfrac12$ of Lemma 5.5, where
$(\rho_1,\rho_2)=(\rho_{k-1},\rho_k)=(1,1)$. Let $\Lambda$ be extremal with
$\ell_{\mathrm{even}}(\Lambda)\ge2$, and let $P\ne Q$ be parts with $\lvert P\rvert$ odd and
$\lvert Q\rvert$ even. Then the first arcs of $P$ and $Q$ and the last arcs of $P$ and $Q$ cannot
both cross. -/
lemma lemma_5_5_half_case (h : IsExtremalS Λ) (hℓ : 2 ≤ ellEven Λ) {P Q : Finset ℕ}
    (hP : P ∈ Λ.parts) (hQ : Q ∈ Λ.parts) (hPQ : P ≠ Q) (oP : Odd P.card) (eQ : Even Q.card)
    (hfirst : ∃ a b, IsFirstArc P a ∧ IsFirstArc Q b ∧ Crosses a b)
    (hlast : ∃ a b, IsLastArc P a ∧ IsLastArc Q b ∧ Crosses a b) : False := by
  have hQV : Q ∈ evenParts Λ := mem_filter.2 ⟨hQ, eQ⟩
  obtain ⟨Z, hZV, hZ⟩ := exists_common_neighbor (two_le_card_of_two_parts hP hQ hPQ) h hℓ hQV
  obtain ⟨hQZ, sQZ⟩ := hZ Q hQV (Or.inl rfl)
  obtain ⟨hZ, eZ⟩ := mem_filter.1 hZV
  have hPZ : P ≠ Z := by rintro rfl; exact Nat.not_even_iff_odd.2 oP eZ
  obtain ⟨hf1, hl1⟩ := arcs_cross_of_slack_zero hQ hZ hQZ (two_le_card_of_mem_evenParts hQV) sQZ
  -- the pair `(P, Z)`: `type(P, Z)` has at least `4` parts, and `|P| + |Z|` is odd
  have hk : 4 ≤ (pairType P Z).length := by
    by_contra hk
    exact absurd ((lemma_5_4 h hP hZ hPZ (by rw [lemma_2_2 Λ hP hZ hPZ, ite_eq_right hk])).1 ▸ oP)
      (by decide)
  obtain ⟨hdec, ho1, ho2, hf, hl⟩ := pair_data hP hZ hPZ hk
  obtain ⟨-, hup⟩ := card_bounds h hP hZ hPZ
  obtain ⟨t, ht⟩ := oP.add_even eZ
  obtain ho | ho : outer1 (pairType P Z) = 2 ∨ outer2 (pairType P Z) = 2 := by lia
  exacts [not_cross₃ IsFirstArc And.left IsFirstArc.unique h hP hQ hZ hfirst (hf ho) hf1,
    not_cross₃ IsLastArc And.left IsLastArc.unique h hP hQ hZ hlast (hl ho) hl1]

/-- **Lemma 5.5.** Let $\Lambda$ be extremal with $\ell_{\mathrm{even}}(\Lambda)\ge2$, and let
$X,Y\in\Lambda$ be distinct parts with $\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$. Then
(i) $\rho_i\le2$ for $1\le i\le k$;
(ii) $\rho_i=2$ for $3\le i\le k-2$;
(iii) if $k\ge4$, then $\rho_1+\rho_2\le3$ and $\rho_{k-1}+\rho_k\le3$.
Here $\rho_i$ is `(pairType X Y).getD (i - 1) 0`. -/
theorem lemma_5_5 (h : IsExtremalS Λ) (hℓ : 2 ≤ ellEven Λ) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) :
    (∀ r ∈ pairType X Y, r ≤ 2) ∧
      (∀ i ∈ Icc 3 ((pairType X Y).length - 2), (pairType X Y).getD (i - 1) 0 = 2) ∧
      (4 ≤ (pairType X Y).length →
        (pairType X Y).getD 0 0 + (pairType X Y).getD 1 0 ≤ 3 ∧
        (pairType X Y).getD ((pairType X Y).length - 2) 0 +
          (pairType X Y).getD ((pairType X Y).length - 1) 0 ≤ 3) := by
  have hn := two_le_card_of_two_parts hX hY hXY
  have hd : Disjoint X Y := Λ.disjoint hX hY hXY
  set ρ := pairType X Y with hρ
  have hpos : ∀ r ∈ ρ, 0 < r := runs_pos (pairWord X Y)
  by_cases hk : 4 ≤ ρ.length
  · obtain ⟨hdec, ho1, ho2, hf, hl⟩ := pair_data hX hY hXY hk
    rw [← hρ] at hdec ho1 ho2 hf hl
    obtain ⟨hlow, hup⟩ := card_bounds h hX hY hXY
    -- it suffices that `O₁, O₂ ≤ 3` and the interior excess vanishes
    suffices key : outer1 ρ ≤ 3 ∧ outer2 ρ ≤ 3 ∧ innerExcess ρ = 0 by
      obtain ⟨k1, k2, k3⟩ := key
      have hint := interior_of_innerExcess_eq_zero ρ hpos k3
      have g := one_le_getD hpos
      simp only [outer1, outer2] at k1 k2
      refine ⟨fun r hr ↦ ?_, hint, fun _ ↦ ⟨k1, k2⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      rw [← List.getD_eq_getElem _ 0 hj]
      by_cases hj1 : j < 2
      · interval_cases j <;> lia [g 0 (by lia), g 1 (by lia)]
      by_cases hj2 : j < ρ.length - 2
      · exact (hint (j + 1) (mem_Icc.2 ⟨by lia, by lia⟩)).le
      rcases (show j = ρ.length - 2 ∨ j = ρ.length - 1 by lia) with rfl | rfl <;>
        lia [g (ρ.length - 2) (by lia), g (ρ.length - 1) (by lia)]
    -- the three values of `2 s(X, Y)`
    obtain e | e | e : X.card + Y.card = 2 + 2 * mPair Λ X Y ∨
        X.card + Y.card = 3 + 2 * mPair Λ X Y ∨ X.card + Y.card = 4 + 2 * mPair Λ X Y := by
      lia
    · lia
    · -- `s = 1/2`: the interior excess vanishes, else `(ρ₁, ρ₂) = (ρ_{k-1}, ρ_k) = (1, 1)`
      by_contra hcon
      have o1 : outer1 ρ = 2 := by lia
      have o2 : outer2 ρ = 2 := by lia
      have hodd : Odd (X.card + Y.card) := ⟨mPair Λ X Y + 1, by lia⟩
      rcases Nat.even_or_odd X.card with eX | oX
      · obtain ⟨a, b, ha, hb, hab⟩ := hf o1
        obtain ⟨a', b', ha', hb', hab'⟩ := hl o2
        exact lemma_5_5_half_case h hℓ hY hX hXY.symm ((Nat.odd_add'.1 hodd).2 eX) eX
          ⟨b, a, hb, ha, hab.symm⟩ ⟨b', a', hb', ha', hab'.symm⟩
      · exact lemma_5_5_half_case h hℓ hX hY hXY oX ((Nat.odd_add.1 hodd).1 oX) (hf o1) (hl o2)
    · -- `s = 1`: `X, Y` are even and on the same side of `G(Λ)`
      have hev : Even (X.card + Y.card) := ⟨mPair Λ X Y + 2, by lia⟩
      by_cases oX : Odd X.card
      · exact (not_both_odd hn h hX hY hXY oX ((Nat.even_add'.1 hev).1 oX)).elim
      have eX := Nat.not_odd_iff_even.1 oX
      have hXV : X ∈ evenParts Λ := mem_filter.2 ⟨hX, eX⟩
      have hYV : Y ∈ evenParts Λ := mem_filter.2 ⟨hY, (Nat.even_add.1 hev).1 eX⟩
      have hs1 : slack Λ X Y ≠ 0 := fun hs ↦ by
        qify at e
        linarith [card_add_card_eq_slack Λ X Y]
      obtain ⟨Z, hZV, hZ⟩ := exists_common_neighbor hn h hℓ hXV
      obtain ⟨hXZ, sXZ⟩ := hZ X hXV (Or.inl rfl)
      obtain ⟨hYZ, sYZ⟩ := hZ Y hYV (Or.inr hs1)
      have hZp := mem_parts_of_mem_evenParts hZV
      obtain ⟨hf1, hl1⟩ :=
        arcs_cross_of_slack_zero hX hZp hXZ (two_le_card_of_mem_evenParts hXV) sXZ
      obtain ⟨hf2, hl2⟩ :=
        arcs_cross_of_slack_zero hY hZp hYZ (two_le_card_of_mem_evenParts hYV) sYZ
      lia [fun ho ↦ not_cross₃ IsFirstArc And.left IsFirstArc.unique h hX hY hZp (hf ho) hf1 hf2,
        fun ho ↦ not_cross₃ IsLastArc And.left IsLastArc.unique h hX hY hZp (hl ho) hl1 hl2]
  · -- `k ≤ 3`: `m(X, Y) = 0`, so `|X| = |Y| = 2`
    obtain ⟨hX2, hY2, -⟩ :=
      lemma_5_4 h hX hY hXY (by rw [lemma_2_2 Λ hX hY hXY, ite_eq_right hk])
    refine ⟨fun r hr ↦ ?_, fun i hi ↦ by rw [mem_Icc] at hi; lia, fun h4 ↦ absurd h4 hk⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hle := getElem_le_count_expand ((pairWord X Y).headD false) ρ j hj
    rw [show expand _ ρ = pairWord X Y from (eq_expand_runs _).symm] at hle
    generalize runColor ((pairWord X Y).headD false) j = b at hle
    cases b
    · rw [count_false_pairWord hd] at hle; lia
    · rw [count_true_pairWord] at hle; lia
/-! ### Helpers for Proposition 5.1 -/

/-- A run of length at least $3$ contradicts Lemma 5.5 (i). Let $\Lambda$ be extremal with
$\ell_{\mathrm{even}}(\Lambda)\ge2$, and let $X\ne Y$ be parts. Then there are no $u<v<w$ in $X$
with no element of $Y$ strictly between $u$ and $w$. -/
lemma no_long_run (h : IsExtremalS Λ) (hℓ : 2 ≤ ellEven Λ) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) {u v w : ℕ} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (huv : u < v) (hvw : v < w) (hno : ∀ y ∈ Y, ¬ (u < y ∧ y < w)) : False := by
  obtain ⟨r, hr, h3⟩ := exists_run_ge_three (Λ.disjoint hX hY hXY) hu hv hw huv hvw hno
  lia [(lemma_5_5 h hℓ hX hY hXY).1 r hr]

/-- A set $A$ with $\lvert A\rvert=2$ containing distinct elements $a,b$ is $\{a,b\}$. -/
lemma eq_pair_of_card_two {A : Finset ℕ} (hA : A.card = 2) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) : A = {a, b} :=
  (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb]) (by rw [card_pair hab, hA])).symm

/-- Let $n\ge2$ and let $\Lambda$ be extremal. In $G(\Lambda)$, non-adjacency of even
parts is transitive, since non-adjacent vertices lie on the same side (Proposition 4.1 (v)):
if $s(P,Q)\ne0$ and $s(P,R)\ne0$, then $s(Q,R)\ne0$. -/
lemma slack_ne_zero_trans (hn : 2 ≤ S.card) (h : IsExtremalS Λ) {P Q R : Finset ℕ}
    (hP : P ∈ evenParts Λ) (hQ : Q ∈ evenParts Λ) (hR : R ∈ evenParts Λ)
    (hQR : Q ≠ R) (sPQ : slack Λ P Q ≠ 0) (sPR : slack Λ P R ≠ 0) :
    slack Λ Q R ≠ 0 := by
  obtain ⟨side, hadj, -, -⟩ := prop_4_1_v hn h
  have nadj : ∀ {X Y} (hX : X ∈ evenParts Λ) (hY : Y ∈ evenParts Λ), slack Λ X Y ≠ 0 →
      side ⟨X, hX⟩ = side ⟨Y, hY⟩ := fun _ _ hs ↦ not_not.1 fun hne ↦ hs ((hadj _ _).2 hne).2.2.2
  exact fun hs ↦ (hadj ⟨Q, hQ⟩ ⟨R, hR⟩).1
    ⟨hQR, two_le_card_of_mem_evenParts hQ, two_le_card_of_mem_evenParts hR, hs⟩
    ((nadj hP hQ sPQ).symm.trans (nadj hP hR sPR))

/-- $\mathsf{type}(\{i,j\},\{k,l\})=(1,1,1,1)$ for $i<k<j<l$. -/
lemma pairType_interleaved {i j k l : ℕ} (o1 : i < k) (o2 : k < j) (o3 : j < l) :
    pairType {i, j} {k, l} = [1, 1, 1, 1] := by
  have hL : pairList ({i, j} : Finset ℕ) {k, l} = [i, k, j, l] := by
    refine List.SortedLT.eq_of_mem_iff (sortedLT_sort _) ?_ fun x ↦ by simp; tauto
    rw [List.sortedLT_iff_pairwise]
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      false_imp_iff, imp_true_iff, List.Pairwise.nil, and_true]
    lia
  unfold pairType pairWord
  rw [hL]
  simp only [List.map_cons, List.map_nil]
  rw [decide_eq_true (by simp), decide_eq_false (by simp; lia), decide_eq_true (by simp),
    decide_eq_false (by simp; lia)]
  rfl

/-- Let $X,Y$ be disjoint, and let $t_0<t_1<\dots$ be the elements of $X\cup Y$
(`pairList X Y`). Suppose that $t_0,\dots,t_{p-1}\in X$ and $t_p,t_{p+1}\in Y$ for some $p\ge2$.
If $\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$ with $k\ge4$, then $\rho_1+\rho_2\ge4$. -/
lemma first_two_runs_ge {X Y : Finset ℕ} (hXY : Disjoint X Y) {p : ℕ} (hp2 : 2 ≤ p)
    (hlen : p + 1 < (pairList X Y).length)
    (hlow : ∀ t (ht : t < p), (pairList X Y)[t]'(by lia) ∈ X)
    (hp : (pairList X Y)[p] ∈ Y) (hp' : (pairList X Y)[p + 1] ∈ Y)
    (hk : 4 ≤ (pairType X Y).length) :
    4 ≤ (pairType X Y).getD 0 0 + (pairType X Y).getD 1 0 := by
  set ρ := pairType X Y
  have hpos : ∀ r ∈ ρ, 0 < r := runs_pos (pairWord X Y)
  have hsum : ρ.sum = (pairList X Y).length := by
    rw [show ρ = runs (pairWord X Y) from rfl, sum_runs, length_pairWord]
  set c := (pairWord X Y).headD false
  have col : ∀ t j (ht : t < (pairList X Y).length), psum ρ j ≤ t → t < psum ρ (j + 1) →
      decide ((pairList X Y)[t] ∈ X) = runColor c j := by
    intro t j ht h1 h2
    rw [← pairWord_getElem (by simpa using ht)]
    exact pairWord_getElem_run h1 h2 _
  have hlt := fun {i j} (h : i < j) (hj : j ≤ ρ.length) ↦ psum_lt_psum hpos h hj
  have p1 := hlt (show 0 < 1 by lia) (by lia)
  have p2 := hlt (show 1 < 2 by lia) (by lia)
  have p3 := hlt (show 2 < 3 by lia) (by lia)
  simp only [psum_zero] at p1
  have hc : c = true :=
    (col 0 0 (by lia) (by simp) (by lia)).symm.trans (decide_eq_true (hlow 0 (by lia)))
  -- `ρ₁ = p`
  have hρ0 : psum ρ 1 = p := by
    rcases lt_trichotomy (psum ρ 1) p with hl | he | hg
    · exact absurd (col (psum ρ 1) 1 (by lia) le_rfl (by lia))
        (by simp [hc, hlow _ hl, runColor])
    · exact he
    · exact absurd (col p 0 (by lia) (by simp) hg)
        (by simp [hc, disjoint_right.1 hXY hp, runColor])
  -- `ρ₂ ≥ 2`
  have hρ1 : p + 2 ≤ psum ρ 2 := by
    by_contra hcon
    exact absurd (col (p + 1) 2 hlen (by lia) (by lia [show psum ρ (2 + 1) = psum ρ 3 from rfl]))
      (by simp [hc, disjoint_right.1 hXY hp', runColor])
  have e1 : psum ρ 1 = psum ρ 0 + ρ[0] := psum_succ (ρ := ρ) (j := 0) (by lia)
  simp only [psum_zero, zero_add] at e1
  rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
  lia [psum_succ (ρ := ρ) (j := 1) (by lia)]

/-- Element version of `first_two_runs_ge`. Let $x_1<x_2<y_1<y_2$ with $x_1,x_2\in X$ and
$y_1,y_2\in Y$, where $y_1=\min Y$ and no element of $X$ lies strictly between $y_1$ and $y_2$. If
$\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$ with $k\ge4$, then $\rho_1+\rho_2\ge4$. -/
lemma first_two_runs_ge' {X Y : Finset ℕ} (hXY : Disjoint X Y) {x₁ x₂ y₁ y₂ : ℕ}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (o1 : x₁ < x₂) (o2 : x₂ < y₁)
    (o3 : y₁ < y₂) (hmin : ∀ y ∈ Y, y₁ ≤ y) (hgap : ∀ x ∈ X, ¬ (y₁ < x ∧ x < y₂))
    (hk : 4 ≤ (pairType X Y).length) :
    4 ≤ (pairType X Y).getD 0 0 + (pairType X Y).getD 1 0 := by
  obtain ⟨p, hp, hpy⟩ := exists_pairList_idx (X := X) (Y := Y) (Or.inr hy₁)
  obtain ⟨p1, hp1, hp1x⟩ := exists_pairList_idx (X := X) (Y := Y) (Or.inl hx₁)
  obtain ⟨p2, hp2, hp2x⟩ := exists_pairList_idx (X := X) (Y := Y) (Or.inl hx₂)
  obtain ⟨p3, hp3, hp3y⟩ := exists_pairList_idx (X := X) (Y := Y) (Or.inr hy₂)
  have q1 := (pairList_lt_iff hp1 hp2).1 (by rwa [hp1x, hp2x])
  have q2 := (pairList_lt_iff hp2 hp).1 (by rwa [hp2x, hpy])
  have q3 := (pairList_lt_iff hp hp3).1 (by rwa [hpy, hp3y])
  refine first_two_runs_ge hXY (p := p) (by lia) (by lia) (fun t ht ↦ ?_)
    (by rw [hpy]; exact hy₁) ?_ hk
  · refine (pairList_getElem_mem (X := X) (Y := Y) (t := t) (by lia)).resolve_right fun h1 ↦ ?_
    exact (hpy ▸ (pairList_lt_iff (show t < _ by lia) hp).2 ht).not_ge (hmin _ h1)
  · refine (pairList_getElem_mem (X := X) (Y := Y) (t := p + 1) (by lia)).resolve_left
      fun h1 ↦ hgap _ h1 ⟨hpy ▸ (pairList_lt_iff hp (show p + 1 < _ by lia)).2 (by lia), ?_⟩
    refine lt_of_le_of_ne ?_ fun he ↦ disjoint_left.1 hXY (he ▸ h1) hy₂
    obtain hlt | rfl : p + 1 < p3 ∨ p3 = p + 1 := by lia
    · exact hp3y ▸ ((pairList_lt_iff (by lia) hp3).2 hlt).le
    · exact hp3y.le

/-- Lemma 5.4 for a part $Y$ lying strictly inside an arc $(a,b)$ of another part $X$: then
$\lvert X\rvert=\lvert Y\rvert=2$ and $s(X,Y)=1$. -/
private lemma lemma_5_4_of_inside (h : IsExtremalS Λ) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) {a b : ℕ} (hab : (a, b) ∈ arcsIn X)
    (hin : ∀ y ∈ Y, a < y ∧ y < b) : X.card = 2 ∧ Y.card = 2 ∧ slack Λ X Y = 1 :=
  lemma_5_4 h hX hY hXY
    (mPair_eq_zero_of_not_alternate hX hY hXY (not_alternate_of_inside hab hin))

private lemma mem_evenParts_of_card_two {X : Finset ℕ} (hX : X ∈ Λ.parts) (h2 : X.card = 2) :
    X ∈ evenParts Λ :=
  mem_filter.2 ⟨hX, by rw [h2]; decide⟩

private lemma two_le_card_of_mem_arcsIn {X : Finset ℕ} {u v : ℕ} (h : (u, v) ∈ arcsIn X) :
    2 ≤ X.card := by
  obtain ⟨hu, hv, huv, -⟩ := mem_arcsIn' h
  rw [← card_pair huv.ne]
  exact card_le_card (by simp [insert_subset_iff, hu, hv])

/-! ### Proposition 5.1 -/

variable (hn : 8 ≤ S.card) (h : IsExtremalS Λ)
include hn h

/-- **Proposition 5.1 (i).** Let $n\ge8$ and let $\Lambda$ be extremal. There are no arcs
$(a,b),(i,j),(j,l)\in\mathsf{Arc}(\Lambda)$ with $a<i<j<l<b$. -/
theorem prop_5_1_i {a b i j l : ℕ} (hab : (a, b) ∈ Arc Λ) (hij : (i, j) ∈ Arc Λ)
    (hjl : (j, l) ∈ Arc Λ) (o1 : a < i) (o2 : i < j) (o3 : j < l) (o4 : l < b) : False := by
  obtain ⟨A, hA, hab'⟩ := Arc_part Λ hab
  obtain ⟨X, hX, hij'⟩ := Arc_part Λ hij
  obtain ⟨X', hX', hjl'⟩ := Arc_part Λ hjl
  obtain ⟨-, -, -, hA'⟩ := mem_arcsIn' hab'
  obtain ⟨hiX, hjX, -⟩ := mem_arcsIn' hij'
  obtain ⟨hjX', hlX', -⟩ := mem_arcsIn' hjl'
  obtain rfl := part_eq_of_mem_of_mem hX hX' hjX hjX'
  have hAX : A ≠ X := by rintro rfl; exact hA' i hiX ⟨o1, by lia⟩
  exact no_long_run h (lemma_5_3 hn h) hX hA hAX.symm hiX hjX hlX' o2 o3 fun y hy _ ↦
    hA' y hy ⟨by lia, by lia⟩

/-- Let $n\ge8$, let $\Lambda$ be extremal, and let $(a,b)\in\mathsf{Arc}(\Lambda)$. If $(i,j)$
is an arc of a part $X$ with $a<i$, then no $x\in X$ satisfies $j<x<b$ (Proposition 5.1 (i)). -/
lemma no_later_inside {a b i j x : ℕ} {X : Finset ℕ} (hab : (a, b) ∈ Arc Λ)
    (hX : X ∈ Λ.parts) (hij : (i, j) ∈ arcsIn X) (o1 : a < i) (hx : x ∈ X) (hjx : j < x)
    (hxb : x < b) : False := by
  obtain ⟨-, hj, hij', -⟩ := mem_arcsIn' hij
  obtain ⟨j', hjj', hj'x⟩ := exists_arc_right hj hx hjx
  exact prop_5_1_i hn h hab (arcsIn_mem_Arc hX hij) (arcsIn_mem_Arc hX hjj') o1 hij'
    (mem_arcsIn' hjj').2.2.1 (by lia)

/-- The symmetric version of `no_later_inside`: if $(k,l)$ is an arc of a part $Y$ with $l<b$,
then no $y\in Y$ satisfies $a<y<k$. -/
lemma no_earlier_inside {a b k l y : ℕ} {Y : Finset ℕ} (hab : (a, b) ∈ Arc Λ)
    (hY : Y ∈ Λ.parts) (hkl : (k, l) ∈ arcsIn Y) (o4 : l < b) (hy : y ∈ Y) (hyk : y < k)
    (hay : a < y) : False := by
  obtain ⟨hk, -, hkl', -⟩ := mem_arcsIn' hkl
  obtain ⟨k', hk'k, hyk'⟩ := exists_arc_left hk hy hyk
  exact prop_5_1_i hn h hab (arcsIn_mem_Arc hY hk'k) (arcsIn_mem_Arc hY hkl) (by lia)
    (mem_arcsIn' hk'k).2.2.1 hkl' o4

omit hn h in
/-- The first and the last arc of a two-element part $\{a,b\}$ are $(a,b)$. -/
lemma isFirstArc_isLastArc_pair {A : Finset ℕ} {a b : ℕ} (hA : A = {a, b})
    (hab : (a, b) ∈ arcsIn A) : IsFirstArc A (a, b) ∧ IsLastArc A (a, b) := by
  refine ⟨⟨hab, fun x hx ↦ ?_⟩, hab, fun x hx ↦ ?_⟩ <;>
  · rw [hA, mem_insert, mem_singleton] at hx
    obtain rfl | rfl := hx <;> simp [(mem_arcsIn' hab).2.2.1.le]

/-- Proposition 5.1 (ii) in the case $k=\min Y$, where $Y$ is the part containing $k$. -/
lemma prop_5_1_ii_aux {a b i j k l : ℕ} (hab : (a, b) ∈ Arc Λ) (hij : (i, j) ∈ Arc Λ)
    (hkl : (k, l) ∈ Arc Λ) (o1 : a < i) (o2 : i < j) (o3 : j < k) (o4 : k < l) (o5 : l < b)
    (hmin : ∀ Y ∈ Λ.parts, k ∈ Y → ∀ y ∈ Y, k ≤ y) : False := by
  have hℓ := lemma_5_3 hn h
  obtain ⟨A, hA, hab'⟩ := Arc_part Λ hab
  obtain ⟨X, hX, hij'⟩ := Arc_part Λ hij
  obtain ⟨Y, hY, hkl'⟩ := Arc_part Λ hkl
  obtain ⟨haA, hbA, -, hA'⟩ := mem_arcsIn' hab'
  obtain ⟨hiX, hjX, -⟩ := mem_arcsIn' hij'
  obtain ⟨hkY, hlY, -⟩ := mem_arcsIn' hkl'
  have hAX : A ≠ X := by rintro rfl; exact hA' i hiX ⟨o1, by lia⟩
  have hAY : A ≠ Y := by rintro rfl; exact hA' k hkY ⟨by lia, by lia⟩
  have hXY : X ≠ Y := by rintro rfl; exact no_later_inside hn h hab hX hij' o1 hkY o3 (by lia)
  have hd : Disjoint X Y := Λ.disjoint hX hY hXY
  -- `m(X, Y) = 0`, via Lemma 5.5 (iii)
  have hm : mPair Λ X Y = 0 := by
    rw [lemma_2_2 Λ hX hY hXY, ite_eq_right]
    intro h4
    lia [((lemma_5_5 h hℓ hX hY hXY).2.2 h4).1, first_two_runs_ge' hd hiX hjX hkY hlY o2 o3 o4
      (hmin Y hY hkY) (fun x hx _ ↦ no_later_inside hn h hab hX hij' o1 hx (by lia) (by lia)) h4]
  obtain ⟨hX2, hY2, sXY⟩ := lemma_5_4 h hX hY hXY hm
  have eX := eq_pair_of_card_two hX2 hiX hjX (by lia)
  have eY := eq_pair_of_card_two hY2 hkY hlY (by lia)
  -- `m(A, X) = m(A, Y) = 0`
  obtain ⟨hA2, -, sAX⟩ := lemma_5_4_of_inside h hA hX hAX hab' fun x hx ↦ by
    rw [eX, mem_insert, mem_singleton] at hx; lia
  obtain ⟨-, -, sAY⟩ := lemma_5_4_of_inside h hA hY hAY hab' fun x hx ↦ by
    rw [eY, mem_insert, mem_singleton] at hx; lia
  have eA := eq_pair_of_card_two hA2 haA hbA (by lia)
  -- a common neighbour `Z` of `A, X, Y`
  have hAV := mem_evenParts_of_card_two hA hA2
  obtain ⟨Z, hZV, hZ⟩ := exists_common_neighbor (by lia) h hℓ hAV
  obtain ⟨hAZ, sAZ⟩ := hZ A hAV (Or.inl rfl)
  obtain ⟨hXZ, sXZ⟩ := hZ X (mem_evenParts_of_card_two hX hX2) (Or.inr (sAX ▸ one_ne_zero))
  obtain ⟨hYZ, sYZ⟩ := hZ Y (mem_evenParts_of_card_two hY hY2) (Or.inr (sAY ▸ one_ne_zero))
  have hZp := mem_parts_of_mem_evenParts hZV
  obtain ⟨⟨a1, c1, ha1, hc1, x1⟩, -⟩ := arcs_cross_of_slack_zero hA hZp hAZ (by lia) sAZ
  obtain ⟨⟨a2, c2, ha2, hc2, x2⟩, -⟩ := arcs_cross_of_slack_zero hX hZp hXZ (by lia) sXZ
  obtain ⟨⟨a3, c3, ha3, hc3, x3⟩, -⟩ := arcs_cross_of_slack_zero hY hZp hYZ (by lia) sYZ
  obtain rfl := ha1.unique (isFirstArc_isLastArc_pair eA hab').1
  obtain rfl := ha2.unique (isFirstArc_isLastArc_pair eX hij').1
  obtain rfl := ha3.unique (isFirstArc_isLastArc_pair eY hkl').1
  obtain rfl := hc2.unique hc1
  obtain rfl := hc3.unique hc1
  simp only [Crosses] at x1 x2 x3
  lia

omit hn h in
/-- If $(i,j)\in\mathsf{Arc}(\Lambda)$, then $(N-j,N-i)$ is an arc of the reflection of
$\Lambda$ by $x\mapsto N-x$. -/
lemma reflArc_mem_Arc_reflect {S : Finset ℕ} (Λ : Finpartition S) {N : ℕ}
    (hS : ∀ x ∈ S, x ≤ N) {a : ℕ × ℕ} (ha : a ∈ Arc Λ) :
    reflArc N a ∈ Arc (Λ.reflect hS) := by
  rw [Arc_reflect]; exact mem_image_of_mem _ ha

omit hn h in
/-- Every element of $S$ is at most $\max S$ (`S.sup id`). -/
lemma ground_le {S : Finset ℕ} : ∀ x ∈ S, x ≤ S.sup id := fun _ hx ↦ le_sup (f := id) hx

omit hn h in
/-- The part of the reflection containing $N-x$ is the reflection of the part $X\ni x$, where
$N=\max S$. -/
private lemma eq_reflSet_of_mem {X Y : Finset ℕ} {x : ℕ} (hX : X ∈ Λ.parts) (hx : x ∈ X)
    (hY : Y ∈ (Λ.reflect (ground_le (S := S))).parts) (hxY : S.sup id - x ∈ Y) :
    Y = reflSet (S.sup id) X := by
  obtain ⟨X0, hX0, rfl⟩ := mem_reflect_parts Λ ground_le hY
  have hx0 := ((mem_reflSet (parts_le Λ ground_le hX0)).1 hxY).2
  rw [Nat.sub_sub_self (ground_le x (Λ.le hX hx))] at hx0
  rw [part_eq_of_mem_of_mem hX hX0 hx hx0]

/-- **Proposition 5.1 (ii).** Let $n\ge8$ and let $\Lambda$ be extremal. There are no arcs
$(a,b),(i,j),(k,l)\in\mathsf{Arc}(\Lambda)$ with $a<i<j<k<l<b$. -/
theorem prop_5_1_ii {a b i j k l : ℕ} (hab : (a, b) ∈ Arc Λ) (hij : (i, j) ∈ Arc Λ)
    (hkl : (k, l) ∈ Arc Λ) (o1 : a < i) (o2 : i < j) (o3 : j < k) (o4 : k < l) (o5 : l < b) :
    False := by
  obtain ⟨A, hA, hab'⟩ := Arc_part Λ hab
  obtain ⟨X, hX, hij'⟩ := Arc_part Λ hij
  obtain ⟨Y, hY, hkl'⟩ := Arc_part Λ hkl
  obtain ⟨haA, hbA, -, hA'⟩ := mem_arcsIn' hab'
  obtain ⟨hiX, hjX, -⟩ := mem_arcsIn' hij'
  have hkY := (mem_arcsIn' hkl').1
  have hAY : A ≠ Y := by rintro rfl; exact hA' k hkY ⟨by lia, by lia⟩
  have hAX : A ≠ X := by rintro rfl; exact hA' i hiX ⟨o1, by lia⟩
  by_cases hkmin : ∀ y ∈ Y, k ≤ y
  · refine prop_5_1_ii_aux hn h hab hij hkl o1 o2 o3 o4 o5 fun Y' hY' hkY' ↦ ?_
    obtain rfl := part_eq_of_mem_of_mem hY hY' hkY hkY'
    exact hkmin
  -- otherwise there is an arc `(k', k)` with `k' < a`
  push Not at hkmin
  obtain ⟨y, hy, hyk⟩ := hkmin
  obtain ⟨k', hk'k, -⟩ := exists_arc_left hkY hy hyk
  obtain ⟨hk', -, hk'k', -⟩ := mem_arcsIn' hk'k
  have hk'a : k' < a := by
    rcases lt_trichotomy k' a with h1 | rfl | h1
    · exact h1
    · exact absurd (part_eq_of_mem_of_mem hA hY haA hk') hAY
    · exact (no_earlier_inside hn h hab hY hkl' o5 hk' hk'k' h1).elim
  -- then `j = max X`, or there is a `3`-crossing
  have hjmax : ∀ x ∈ X, x ≤ j := le_of_no_arc_right hjX fun j' hjj' ↦ by
    obtain ⟨-, hj', hjj'', -⟩ := mem_arcsIn' hjj'
    rcases lt_trichotomy j' b with h1 | rfl | h1
    · exact no_later_inside hn h hab hX hij' o1 hj' hjj'' h1
    · exact absurd (part_eq_of_mem_of_mem hA hX hbA hj') hAX
    · exact h.1 ⟨(k', k), arcsIn_mem_Arc hY hk'k, (a, b), hab, (j, j'), arcsIn_mem_Arc hX hjj',
        hk'a, by lia, by lia, by lia, h1⟩
  -- reflect: in the reflection, the role of `k = min Y` is played by `N - j`
  set N := S.sup id
  have hS := ground_le (S := S)
  have hbN := hS b (Λ.le hA hbA)
  refine prop_5_1_ii_aux (Λ := Λ.reflect hS) (by rwa [card_reflect_ground hS])
    ((isExtremalS_reflect_iff Λ hS).2 h) (reflArc_mem_Arc_reflect Λ hS hab)
    (reflArc_mem_Arc_reflect Λ hS hkl) (reflArc_mem_Arc_reflect Λ hS hij)
    (a := N - b) (i := N - l) (j := N - k) (k := N - j) (l := N - i)
    (by lia) (by lia) (by lia) (by lia) (by lia) fun Y' hY' hjY' y hy ↦ ?_
  obtain rfl := eq_reflSet_of_mem hX hjX hY' hjY'
  have := (mem_reflSet (parts_le Λ hS hX)).1 hy
  lia [hjmax _ this.2]

omit hn h in
/-- A finite set with more than $2$ elements contains elements $u<v<w$. -/
lemma exists_three_sorted {T : Finset ℕ} (hT : 2 < T.card) :
    ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, u < v ∧ v < w := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 hT
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  all_goals first
    | exact ⟨x, hx, y, hy, z, hz, by lia, by lia⟩
    | exact ⟨x, hx, z, hz, y, hy, by lia, by lia⟩
    | exact ⟨y, hy, x, hx, z, hz, by lia, by lia⟩
    | exact ⟨y, hy, z, hz, x, hx, by lia, by lia⟩
    | exact ⟨z, hz, x, hx, y, hy, by lia, by lia⟩
    | exact ⟨z, hz, y, hy, x, hx, by lia, by lia⟩

/-- Let $n\ge8$, let $\Lambda$ be extremal, and let $P\ne Q$ be parts. If no element of $Q$ lies
strictly between two elements of $T\subseteq P$, then $\lvert T\rvert\le2$ (Lemma 5.5 (i)). -/
lemma card_le_two_of_no_between {P Q T : Finset ℕ} (hP : P ∈ Λ.parts) (hQ : Q ∈ Λ.parts)
    (hPQ : P ≠ Q) (hT : T ⊆ P) (hno : ∀ q ∈ Q, ∀ u ∈ T, ∀ w ∈ T, ¬ (u < q ∧ q < w)) :
    T.card ≤ 2 := by
  by_contra hc
  obtain ⟨u, hu, v, hv, w, hw, huv, hvw⟩ := exists_three_sorted (T := T) (by lia)
  exact no_long_run h (lemma_5_3 hn h) hP hQ hPQ (hT hu) (hT hv) (hT hw) huv hvw
    fun q hq ↦ hno q hq u hu w hw

/-- If all elements of $Q$ are less than $t$, then at most two elements of $P$ are $\ge t$. -/
lemma card_filter_ge_le_two {P Q : Finset ℕ} (hP : P ∈ Λ.parts) (hQ : Q ∈ Λ.parts)
    (hPQ : P ≠ Q) {t : ℕ} (hno : ∀ q ∈ Q, q < t) : (P.filter (t ≤ ·)).card ≤ 2 :=
  card_le_two_of_no_between hn h hP hQ hPQ (filter_subset _ _) fun q hq u hu _ _ hb ↦ by
    lia [hno q hq, (mem_filter.1 hu).2]

/-- If all elements of $Q$ are greater than $t$, then at most two elements of $P$ are $\le t$. -/
lemma card_filter_le_le_two {P Q : Finset ℕ} (hP : P ∈ Λ.parts) (hQ : Q ∈ Λ.parts)
    (hPQ : P ≠ Q) {t : ℕ} (hno : ∀ q ∈ Q, t < q) : (P.filter (· ≤ t)).card ≤ 2 :=
  card_le_two_of_no_between hn h hP hQ hPQ (filter_subset _ _) fun q hq _ _ w hw hb ↦ by
    lia [hno q hq, (mem_filter.1 hw).2]

omit hn h in
/-- Elements of distinct parts of $\Lambda$ are distinct. -/
lemma ne_of_mem_parts {P Q : Finset ℕ} (hP : P ∈ Λ.parts) (hQ : Q ∈ Λ.parts) (hPQ : P ≠ Q)
    {x y : ℕ} (hx : x ∈ P) (hy : y ∈ Q) : x ≠ y := by
  rintro rfl; exact hPQ (Λ.eq_of_mem_parts hP hQ hx hy)

/-- In the configuration $a<i<k<j<l<b$ of Proposition 5.1 (iii), $k=\min Y$, where $Y$ is the
part containing $k$. -/
private lemma min_of_iii {a b i j k l : ℕ} {A Y : Finset ℕ} (hab : (a, b) ∈ Arc Λ)
    (hij : (i, j) ∈ Arc Λ) (hA : A ∈ Λ.parts) (haA : a ∈ A) (hAY : A ≠ Y) (hY : Y ∈ Λ.parts)
    (hkl : (k, l) ∈ arcsIn Y) (o1 : a < i) (o2 : i < k) (o3 : k < j) (o4 : j < l)
    (o5 : l < b) : ∀ y ∈ Y, k ≤ y := ge_of_no_arc_left (mem_arcsIn' hkl).1 fun k' hk'k ↦ by
  obtain ⟨hk', -, hk'k', -⟩ := mem_arcsIn' hk'k
  rcases lt_trichotomy k' a with h1 | rfl | h1
  · exact h.not_two_chain (by lia) (arcsIn_mem_Arc hY hk'k) hij (arcsIn_mem_Arc hY hkl)
      (by lia) o2 o3 o4
  · exact ne_of_mem_parts hA hY hAY haA hk' rfl
  · exact no_earlier_inside hn h hab hY hkl o5 hk' hk'k' h1

/-- If $(k,l)$ is an arc of $Y$ with $k=\min Y$, and all elements of another part $X$ are
smaller than $l$, then $\lvert Y\rvert\le3$ (Lemma 5.5 (i)). -/
private lemma card_le_three_of_min {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) {k l : ℕ} (hkl : (k, l) ∈ arcsIn Y) (hkmin : ∀ y ∈ Y, k ≤ y)
    (hXl : ∀ x ∈ X, x < l) : Y.card ≤ 3 := by
  obtain ⟨-, -, -, hY'⟩ := mem_arcsIn' hkl
  have hsub : Y ⊆ insert k (Y.filter (l ≤ ·)) := fun y hy ↦ by
    simp only [mem_insert, mem_filter, hy, true_and]
    by_contra! hc
    exact hY' y hy ⟨by lia [hkmin y hy], by lia⟩
  lia [card_le_card hsub,
    card_insert_le k (Y.filter (l ≤ ·)),
    card_filter_ge_le_two hn h hY hX hXY.symm hXl]

/-- Proposition 5.1 (iii) in the case where the part containing $i$ has two elements. -/
lemma prop_5_1_iii_aux {a b i j k l : ℕ} (hab : (a, b) ∈ Arc Λ) (hij : (i, j) ∈ Arc Λ)
    (hkl : (k, l) ∈ Arc Λ) (o1 : a < i) (o2 : i < k) (o3 : k < j) (o4 : j < l) (o5 : l < b)
    (hX2 : ∀ X ∈ Λ.parts, i ∈ X → X.card = 2) : False := by
  have hℓ := lemma_5_3 hn h
  have hn2 : 2 ≤ S.card := by lia
  obtain ⟨A, hA, hab'⟩ := Arc_part Λ hab
  obtain ⟨X, hX, hij'⟩ := Arc_part Λ hij
  obtain ⟨Y, hY, hkl'⟩ := Arc_part Λ hkl
  obtain ⟨haA, hbA, -, hA'⟩ := mem_arcsIn' hab'
  obtain ⟨hiX, hjX, -, hX'⟩ := mem_arcsIn' hij'
  obtain ⟨hkY, hlY, -, hY'⟩ := mem_arcsIn' hkl'
  have hAX : A ≠ X := by rintro rfl; exact hA' i hiX ⟨o1, by lia⟩
  have hAY : A ≠ Y := by rintro rfl; exact hA' k hkY ⟨by lia, by lia⟩
  have hXY : X ≠ Y := by rintro rfl; exact hX' k hkY ⟨o2, o3⟩
  have hkmin := min_of_iii hn h hab hij hA haA hAY hY hkl' o1 o2 o3 o4 o5
  have eX := eq_pair_of_card_two (hX2 X hX hiX) hiX hjX (by lia)
  -- `m(A, X) = 0`, so `A = {a, b}` and `s(A, X) = 1`
  obtain ⟨hA2, hXc, sAX⟩ := lemma_5_4_of_inside h hA hX hAX hab' fun x hx ↦ by
    rw [eX, mem_insert, mem_singleton] at hx; lia
  have eA := eq_pair_of_card_two hA2 haA hbA (by lia)
  -- `|Y| ≤ 3`: the elements of `Y` other than `k` are at least `l`
  have hYle := card_le_three_of_min hn h hX hY hXY hkl' hkmin fun x hx ↦ by
    rw [eX, mem_insert, mem_singleton] at hx; lia
  have hAV := mem_evenParts_of_card_two hA hA2
  have hXV := mem_evenParts_of_card_two hX hXc
  have sAX' : slack Λ A X ≠ 0 := sAX ▸ one_ne_zero
  obtain hY2 | hY3 : Y.card = 2 ∨ Y.card = 3 := by
    lia [two_le_card_of_mem_arcsIn hkl']
  · -- `|Y| = 2`: `s(X, Y) = 0`, but `X, Y` are both non-adjacent to `A`
    have eY := eq_pair_of_card_two hY2 hkY hlY (by lia)
    obtain ⟨-, -, sAY⟩ := lemma_5_4_of_inside h hA hY hAY hab' fun x hx ↦ by
      rw [eY, mem_insert, mem_singleton] at hx; lia
    exact slack_ne_zero_trans hn2 h hAV hXV (mem_evenParts_of_card_two hY hY2) hXY sAX'
      (sAY ▸ one_ne_zero) ((lemma_2_4 Λ hX hY hXY).2
        (.inr ⟨0, by rw [eX, eY, pairType_interleaved o2 o3 o4]; rfl⟩))
  · -- `|Y| = 3`: `Y = {k, l, p}` with an arc `(l, p)`, `p > b`
    obtain ⟨q, hq, hql⟩ : ∃ q ∈ Y, l < q := by
      by_contra! hno
      have : Y ⊆ {k, l} := fun y hy ↦ by
        simp only [mem_insert, mem_singleton]
        by_contra! hc
        exact hY' y hy ⟨by lia [hkmin y hy], by lia [hno y hy]⟩
      lia [(card_le_card this).trans card_le_two]
    obtain ⟨p, hlp, -⟩ := exists_arc_right hlY hq hql
    obtain ⟨-, hpY, hlp', -⟩ := mem_arcsIn' hlp
    have hpb : b < p := by
      by_contra! h1
      obtain h1 | rfl := h1.lt_or_eq
      exacts [prop_5_1_i hn h hab hkl (arcsIn_mem_Arc hY hlp) (by lia) (by lia) hlp' h1,
        ne_of_mem_parts hA hY hAY hbA hpY rfl]
    -- a common neighbour `Z` of `A` and `X`; its last arc `(z₁, z₂)`
    obtain ⟨Z, hZV, hZ⟩ := exists_common_neighbor hn2 h hℓ hAV
    obtain ⟨hAZ, sAZ⟩ := hZ A hAV (Or.inl rfl)
    obtain ⟨hXZ, sXZ⟩ := hZ X hXV (Or.inr sAX')
    obtain ⟨hZp, eZ⟩ := mem_filter.1 hZV
    have hYZ : Y ≠ Z := by rintro rfl; exact absurd (hY3 ▸ eZ) (by decide)
    obtain ⟨-, ⟨a1, c, ha1, hc, x1⟩⟩ := arcs_cross_of_slack_zero hA hZp hAZ (by lia) sAZ
    obtain ⟨-, ⟨a2, c', ha2, hc', x2⟩⟩ := arcs_cross_of_slack_zero hX hZp hXZ (by lia) sXZ
    obtain rfl := ha1.unique (isFirstArc_isLastArc_pair eA hab').2
    obtain rfl := ha2.unique (isFirstArc_isLastArc_pair eX hij').2
    obtain rfl := hc'.unique hc
    obtain ⟨z₁, z₂⟩ := c'
    obtain ⟨hz1, hz2, -, hZ'⟩ := mem_arcsIn' hc.1
    simp only [Crosses] at x1 x2
    -- long runs `k < l < p` of `Y` with no element of `Z` in between
    have longrun : (∀ z ∈ Z, ¬ (k < z ∧ z < p)) → False :=
      no_long_run h hℓ hY hZp hYZ hkY hlY hpY (by lia) hlp'
    rcases x1 with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;> rcases x2 with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
    · -- `a < z₁ < b < z₂` and `i < z₁ < j < z₂`
      rcases lt_or_gt_of_ne (ne_of_mem_parts hY hZp hYZ hpY hz2) with s2 | s2
      · rcases lt_or_gt_of_ne (ne_of_mem_parts hY hZp hYZ hkY hz1) with s1 | s1
        · exact h.1 ⟨(i, j), hij, (k, l), hkl, (z₁, z₂), arcsIn_mem_Arc hZp hc.1,
            by lia, by lia, by lia, by lia, by lia⟩
        · exact longrun fun z hz' hb' ↦ hZ' z hz' ⟨by lia, by lia⟩
      · exact h.1 ⟨(a, b), hab, (z₁, z₂), arcsIn_mem_Arc hZp hc.1, (l, p),
          arcsIn_mem_Arc hY hlp, by lia, by lia, by lia, by lia, by lia⟩
    · lia
    · lia
    · -- `z₁ < a < z₂ < b` and `z₁ < i < z₂ < j`
      rcases lt_or_gt_of_ne (ne_of_mem_parts hY hZp hYZ hkY hz2) with s1 | s1
      · exact h.1 ⟨(z₁, z₂), arcsIn_mem_Arc hZp hc.1, (i, j), hij, (k, l), hkl,
          by lia, by lia, by lia, by lia, by lia⟩
      · exact longrun fun z hz' hb' ↦ by lia [hc.2 z hz']

/-- **Proposition 5.1 (iii).** Let $n\ge8$ and let $\Lambda$ be extremal. There are no arcs
$(a,b),(i,j),(k,l)\in\mathsf{Arc}(\Lambda)$ with $a<i<k<j<l<b$. -/
theorem prop_5_1_iii {a b i j k l : ℕ} (hab : (a, b) ∈ Arc Λ) (hij : (i, j) ∈ Arc Λ)
    (hkl : (k, l) ∈ Arc Λ) (o1 : a < i) (o2 : i < k) (o3 : k < j) (o4 : j < l) (o5 : l < b) :
    False := by
  have hn2 : 2 ≤ S.card := by lia
  obtain ⟨A, hA, hab'⟩ := Arc_part Λ hab
  obtain ⟨X, hX, hij'⟩ := Arc_part Λ hij
  obtain ⟨Y, hY, hkl'⟩ := Arc_part Λ hkl
  obtain ⟨haA, hbA, -, hA'⟩ := mem_arcsIn' hab'
  obtain ⟨hiX, hjX, -, hX'⟩ := mem_arcsIn' hij'
  obtain ⟨hkY, hlY, -⟩ := mem_arcsIn' hkl'
  have hAX : A ≠ X := by rintro rfl; exact hA' i hiX ⟨o1, by lia⟩
  have hAY : A ≠ Y := by rintro rfl; exact hA' k hkY ⟨by lia, by lia⟩
  have hXY : X ≠ Y := by rintro rfl; exact hX' k hkY ⟨o2, o3⟩
  -- `j = max X` and `k = min Y`
  have hjmax : ∀ x ∈ X, x ≤ j := le_of_no_arc_right hjX fun j' hjj' ↦ by
    obtain ⟨-, hj', hjj'', -⟩ := mem_arcsIn' hjj'
    rcases lt_trichotomy j' b with h1 | rfl | h1
    · exact no_later_inside hn h hab hX hij' o1 hj' hjj'' h1
    · exact ne_of_mem_parts hA hX hAX hbA hj' rfl
    · exact h.not_two_chain hn2 hij hkl (arcsIn_mem_Arc hX hjj') o2 o3 o4 (by lia)
  have hkmin := min_of_iii hn h hab hij hA haA hAY hY hkl' o1 o2 o3 o4 o5
  -- `|X|, |Y| ≤ 3`
  have hXle : X.card ≤ 3 := by
    have hsub : X ⊆ insert j (X.filter (· ≤ i)) := fun x hx ↦ by
      simp only [mem_insert, mem_filter, hx, true_and]
      by_contra! hc
      exact hX' x hx ⟨by lia, by lia [hjmax x hx]⟩
    lia [card_le_card hsub, card_insert_le j (X.filter (· ≤ i)),
      card_filter_le_le_two hn h hX hY hXY (t := i) fun y hy ↦ by lia [hkmin y hy]]
  have hYle := card_le_three_of_min hn h hX hY hXY hkl' hkmin fun x hx ↦ by
    lia [hjmax x hx]
  have hX2 := two_le_card_of_mem_arcsIn hij'
  have hY2 := two_le_card_of_mem_arcsIn hkl'
  by_cases hXc : X.card = 2
  · exact prop_5_1_iii_aux hn h hab hij hkl o1 o2 o3 o4 o5 fun X' hX' hiX' ↦ by
      obtain rfl := part_eq_of_mem_of_mem hX hX' hiX hiX'; exact hXc
  have hYc : Y.card = 2 := by
    by_contra hYc
    exact not_both_odd hn2 h hX hY hXY ⟨1, by lia⟩ ⟨1, by lia⟩
  -- reflect: the part of `N - l` is the reflection of `Y`, with two elements
  set N := S.sup id
  have hS := ground_le (S := S)
  have hbN := hS b (Λ.le hA hbA)
  refine prop_5_1_iii_aux (Λ := Λ.reflect hS) (by rwa [card_reflect_ground hS])
    ((isExtremalS_reflect_iff Λ hS).2 h) (reflArc_mem_Arc_reflect Λ hS hab)
    (reflArc_mem_Arc_reflect Λ hS hkl) (reflArc_mem_Arc_reflect Λ hS hij)
    (a := N - b) (i := N - l) (j := N - k) (k := N - j) (l := N - i)
    (by lia) (by lia) (by lia) (by lia) (by lia) fun X' hX' hlX' ↦ ?_
  obtain rfl := eq_reflSet_of_mem hY hlY hX' hlX'
  rwa [card_reflSet (parts_le Λ hS hY)]

/-- **Proposition 5.1 (iv).** Let $n\ge8$ and let $\Lambda$ be extremal. There are no arcs
$(a,b),(i,j),(k,l)\in\mathsf{Arc}(\Lambda)$ with $i<k<a<b<j<l$. -/
theorem prop_5_1_iv {a b i j k l : ℕ} (hab : (a, b) ∈ Arc Λ) (hij : (i, j) ∈ Arc Λ)
    (hkl : (k, l) ∈ Arc Λ) (o1 : i < k) (o2 : k < a) (o3 : a < b) (o4 : b < j) (o5 : j < l) :
    False := by
  have hn2 : 2 ≤ S.card := by lia
  obtain ⟨A, hA, hab'⟩ := Arc_part Λ hab
  obtain ⟨X, hX, hij'⟩ := Arc_part Λ hij
  obtain ⟨Y, hY, hkl'⟩ := Arc_part Λ hkl
  obtain ⟨haA, hbA, -, hA'⟩ := mem_arcsIn' hab'
  obtain ⟨hiX, hjX, -, hX'⟩ := mem_arcsIn' hij'
  obtain ⟨hkY, hlY, -, hY'⟩ := mem_arcsIn' hkl'
  have hAX : A ≠ X := by rintro rfl; exact hX' a haA ⟨by lia, by lia⟩
  have hAY : A ≠ Y := by rintro rfl; exact hY' a haA ⟨by lia, by lia⟩
  have hXY : X ≠ Y := by rintro rfl; exact hX' k hkY ⟨o1, by lia⟩
  -- `a = min A` and `b = max A`, so `A = {a, b}`
  have hamin : ∀ x ∈ A, a ≤ x := ge_of_no_arc_left haA fun a' ha'a ↦ by
    obtain ⟨ha', -, ha'a', -⟩ := mem_arcsIn' ha'a
    rcases lt_trichotomy a' i with h1 | rfl | h1
    · exact h.1 ⟨(a', a), arcsIn_mem_Arc hA ha'a, (i, j), hij, (k, l), hkl,
        h1, o1, o2, by lia, o5⟩
    · exact ne_of_mem_parts hA hX hAX ha' hiX rfl
    rcases lt_trichotomy a' k with h2 | rfl | h2
    · exact prop_5_1_i hn h hij (arcsIn_mem_Arc hA ha'a) hab h1 ha'a' o3 o4
    · exact ne_of_mem_parts hA hY hAY ha' hkY rfl
    · exact prop_5_1_i hn h hkl (arcsIn_mem_Arc hA ha'a) hab h2 ha'a' o3 (by lia)
  have hbmax : ∀ x ∈ A, x ≤ b := le_of_no_arc_right hbA fun b' hbb' ↦ by
    obtain ⟨-, hb', hbb'', -⟩ := mem_arcsIn' hbb'
    rcases lt_trichotomy b' j with h1 | rfl | h1
    · exact prop_5_1_i hn h hij hab (arcsIn_mem_Arc hA hbb') (by lia) o3 hbb'' h1
    · exact ne_of_mem_parts hA hX hAX hb' hjX rfl
    rcases lt_trichotomy b' l with h2 | rfl | h2
    · exact prop_5_1_i hn h hkl hab (arcsIn_mem_Arc hA hbb') o2 o3 hbb'' h2
    · exact ne_of_mem_parts hA hY hAY hb' hlY rfl
    · exact h.1 ⟨(i, j), hij, (k, l), hkl, (b, b'), arcsIn_mem_Arc hA hbb',
        o1, by lia, o4, o5, h2⟩
  -- `m(X, A) = m(Y, A) = 0`
  have inside : ∀ {u v : ℕ}, u < a → b < v → ∀ x ∈ A, u < x ∧ x < v := fun hu hv x hx ↦ by
    lia [hamin x hx, hbmax x hx, hA' x hx]
  obtain ⟨hX2, hA2, sXA⟩ := lemma_5_4_of_inside h hX hA hAX.symm hij' (inside (by lia) o4)
  obtain ⟨hY2, -, sYA⟩ := lemma_5_4_of_inside h hY hA hAY.symm hkl' (inside o2 (by lia))
  have eX := eq_pair_of_card_two hX2 hiX hjX (by lia)
  have eY := eq_pair_of_card_two hY2 hkY hlY (by lia)
  exact slack_ne_zero_trans hn2 h (mem_evenParts_of_card_two hA hA2)
    (mem_evenParts_of_card_two hX hX2) (mem_evenParts_of_card_two hY hY2) hXY
    (by rw [slack_comm, sXA]; norm_num) (by rw [slack_comm, sYA]; norm_num)
    ((lemma_2_4 Λ hX hY hXY).2
      (.inr ⟨0, by rw [eX, eY, pairType_interleaved o1 (by lia) o5]; rfl⟩))

/-- **Proposition 5.1.** Let $n\ge8$, let $\Lambda$ be extremal, and let
$(a,b),(i,j),(k,l)\in\mathsf{Arc}(\Lambda)$. Then none of the following holds:
(i) $a<i<j=k<l<b$;
(ii) $a<i<j<k<l<b$;
(iii) $a<i<k<j<l<b$;
(iv) $i<k<a<b<j<l$. -/
theorem prop_5_1 {a b i j k l : ℕ} (hab : (a, b) ∈ Arc Λ) (hij : (i, j) ∈ Arc Λ)
    (hkl : (k, l) ∈ Arc Λ) :
    ¬ (a < i ∧ i < j ∧ j = k ∧ k < l ∧ l < b) ∧
      ¬ (a < i ∧ i < j ∧ j < k ∧ k < l ∧ l < b) ∧
      ¬ (a < i ∧ i < k ∧ k < j ∧ j < l ∧ l < b) ∧
      ¬ (i < k ∧ k < a ∧ a < b ∧ b < j ∧ j < l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨o1, o2, rfl, o3, o4⟩; exact prop_5_1_i hn h hab hij hkl o1 o2 o3 o4
  · rintro ⟨o1, o2, o3, o4, o5⟩; exact prop_5_1_ii hn h hab hij hkl o1 o2 o3 o4 o5
  · rintro ⟨o1, o2, o3, o4, o5⟩; exact prop_5_1_iii hn h hab hij hkl o1 o2 o3 o4 o5
  · rintro ⟨o1, o2, o3, o4, o5⟩; exact prop_5_1_iv hn h hab hij hkl o1 o2 o3 o4 o5

/-- **Corollary 5.2.** Let $n\ge8$, let $\Lambda$ be extremal, and fix
$(a,b)\in\mathsf{Arc}(\Lambda)$. Let $(i,j),(k,l)\in\mathsf{Arc}(\Lambda)$ be such that
$a<i,j,k,l<b$. If $i<k$, then $a<i<k<l<j<b$. -/
theorem cor_5_2 {a b i j k l : ℕ} (hab : (a, b) ∈ Arc Λ) (hij : (i, j) ∈ Arc Λ)
    (hkl : (k, l) ∈ Arc Λ) (hi : a < i ∧ i < b) (hj : a < j ∧ j < b) (hk : a < k ∧ k < b)
    (hl : a < l ∧ l < b) (hik : i < k) : a < i ∧ i < k ∧ k < l ∧ l < j ∧ j < b := by
  have hA := isArcSystem_Arc Λ
  have hij' : i < j := hA.lt _ hij
  have hkl' : k < l := hA.lt _ hkl
  rcases lt_trichotomy j k with h1 | rfl | h1
  · exact (prop_5_1_ii hn h hab hij hkl hi.1 hij' h1 hkl' hl.2).elim
  · exact (prop_5_1_i hn h hab hij hkl hi.1 hij' hkl' hl.2).elim
  · rcases lt_trichotomy j l with h2 | rfl | h2
    · exact (prop_5_1_iii hn h hab hij hkl hi.1 hik h1 h2 hl.2).elim
    · lia [(Prod.mk.inj (hA.right_inj _ hij _ hkl rfl)).1]
    · exact ⟨hi.1, hik, hkl', h2, hj.2⟩

end NCMax

end
