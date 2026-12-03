module

public import NCMax.Basic.Chains
public import NCMax.Basic.Runs

/-!
# Two parts and their color word

For disjoint finite sets $X,Y\subseteq\mathbb N$, let $L=(L_0<L_1<\dots)$ be the elements of
$X\cup Y$ in increasing order (`pairList X Y`), and color $L_t$ by whether it lies in $X$. This
is the two-colored word `pairWord X Y`, whose run lengths are $\mathsf{type}(X,Y)$
(`pairType X Y`): the runs are the consecutive blocks of $\{X,Y\}$.

The arcs of the two-part partition $\{X,Y\}$ are those of $X$ and of $Y$ (`pairArcs X Y`). The
vertices $\mathsf{Cr}$ and the edges $E$ of the graph $G$ in the proof of Lemma 2.2 are matched
with the valid positions of `pairWord X Y` and with the pairs of consecutive valid positions:
a vertex $(i,k)$, where $((i,j),(k,l))$ is a crossing, corresponds to the position $t$ with
$L_t=k$ and $L_{t+1}=j$.

## Main definitions

* `pairList`, `pairWord`: the elements of $X\cup Y$ in increasing order, and its color word.
* `pairType`: $\mathsf{type}(X,Y)$.
* `pairArcs`: the arcs of the two-part partition $\{X,Y\}$.

## Main statements

* `card_Cr_pair`: for disjoint $X,Y$, $\lvert\mathsf{Cr}\rvert$ is the number of valid
  positions of `pairWord X Y`.
* `card_crEdges_pair`: for disjoint $X,Y$, $\lvert E\rvert$ is the number of $t$ such that
  $t$ and $t+1$ are valid.

Together with `card_valid` and `card_valid_pair` (`NCMax.Basic.Runs`) these give
$\lvert V\rvert=k-3$ and $\lvert E\rvert=\#\{3\le i\le k-2\mid\rho_i=1\}$ in the proof of
Lemma 2.2, where $\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$.

## Implementation notes

The paper defines $\mathsf{type}(X,Y)$ through the order-preserving bijection
$\iota\colon X\cup Y\to[c]$. Here it is defined directly as the run lengths of the color word.
This gives the same composition. Positions $t$ in $L$ and in the color word are $0$-indexed.
-/

@[expose] public section

namespace NCMax

open Finset

/-- The elements $L_0<L_1<\dots$ of $X\cup Y$ in increasing order. -/
abbrev pairList (X Y : Finset ℕ) : List ℕ := (X ∪ Y).sort

/-- The color word of $\{X,Y\}$: the elements of $X\cup Y$ in increasing order, colored `true` if
they lie in $X$ and `false` otherwise. -/
def pairWord (X Y : Finset ℕ) : List Bool := (pairList X Y).map fun x ↦ decide (x ∈ X)

/-- $\mathsf{type}(X,Y)$ (Definition 2.1): the run lengths of `pairWord X Y`, i.e. the sizes of
the consecutive blocks of $\{X,Y\}$, as a list ($0$-indexed in Lean, $(\rho_1,\dots,\rho_k)$ in
the paper). -/
def pairType (X Y : Finset ℕ) : List ℕ := runs (pairWord X Y)

section PairList

variable {X Y : Finset ℕ}

/-- $L_0<L_1<\dots$ is strictly increasing. -/
lemma pairList_pairwise : (pairList X Y).Pairwise (· < ·) := (sortedLT_sort _).pairwise

/-- The entries of $L$ are the elements of $X\cup Y$. -/
lemma mem_pairList {z : ℕ} : z ∈ pairList X Y ↔ z ∈ X ∨ z ∈ Y := by simp

/-- Each $L_t$ lies in $X$ or in $Y$. -/
lemma pairList_getElem_mem {t : ℕ} (ht : t < (pairList X Y).length) :
    (pairList X Y)[t] ∈ X ∨ (pairList X Y)[t] ∈ Y :=
  mem_pairList.1 (List.getElem_mem ht)

/-- $L_s<L_t$ iff $s<t$. -/
lemma pairList_lt_iff {s t : ℕ} (hs : s < (pairList X Y).length)
    (ht : t < (pairList X Y).length) : (pairList X Y)[s] < (pairList X Y)[t] ↔ s < t :=
  (sortedLT_sort _).getElem_lt_getElem_iff

/-- Every $z\in X\cup Y$ is $L_t$ for some position $t$. -/
lemma exists_pairList_idx {z : ℕ} (hz : z ∈ X ∨ z ∈ Y) :
    ∃ t, ∃ ht : t < (pairList X Y).length, (pairList X Y)[t] = z :=
  List.getElem_of_mem (mem_pairList.2 hz)

/-- The color word has the same length as $L$. -/
@[simp] lemma length_pairWord : (pairWord X Y).length = (pairList X Y).length := by
  simp [pairWord]

/-- The letter at position $t$ of the color word is `true` iff $L_t\in X$. -/
lemma pairWord_getElem {t : ℕ} (ht : t < (pairWord X Y).length) :
    (pairWord X Y)[t] = decide ((pairList X Y)[t]'(by simpa using ht) ∈ X) := by
  simp [pairWord]

/-- Two elements $u<v$ of $X\cup Y$ with no element of $X\cup Y$ strictly between them are
adjacent in $L$: $u=L_t$ and $v=L_{t+1}$ for some $t$. -/
lemma pairList_adjacent {u v : ℕ} (hu : u ∈ X ∨ u ∈ Y) (hv : v ∈ X ∨ v ∈ Y) (huv : u < v)
    (hbetween : ∀ z, (z ∈ X ∨ z ∈ Y) → ¬ (u < z ∧ z < v)) :
    ∃ t, ∃ ht : t + 1 < (pairList X Y).length,
      (pairList X Y)[t] = u ∧ (pairList X Y)[t + 1] = v := by
  obtain ⟨t, ht, rfl⟩ := exists_pairList_idx hu
  obtain ⟨t', ht', rfl⟩ := exists_pairList_idx hv
  have htt' := (pairList_lt_iff ht ht').1 huv
  obtain rfl : t' = t + 1 := by
    by_contra h
    exact hbetween _ (pairList_getElem_mem (t := t + 1) (by lia))
      ⟨(pairList_lt_iff ht (by lia)).2 (by lia), (pairList_lt_iff (by lia) ht').2 (by lia)⟩
  exact ⟨t, ht', rfl, rfl⟩

end PairList

section TwoParts

variable {X Y : Finset ℕ}

/-- The part ($X$ or $Y$) containing $z$: $X$ if $z\in X$, and $Y$ otherwise. -/
def partOf (X Y : Finset ℕ) (z : ℕ) : Finset ℕ := if z ∈ X then X else Y

/-- An element of $X\cup Y$ lies in its part. -/
lemma mem_partOf {z : ℕ} (hz : z ∈ X ∨ z ∈ Y) : z ∈ partOf X Y z := by
  unfold partOf; split_ifs with h
  exacts [h, hz.resolve_left h]

/-- Elements of $X\cup Y$ of the same color lie in the same part. -/
lemma mem_partOf_of_decide_eq {z i : ℕ} (hz : z ∈ X ∨ z ∈ Y)
    (h : decide (z ∈ X) = decide (i ∈ X)) : z ∈ partOf X Y i := by
  unfold partOf; split_ifs with hi
  · simpa [hi] using h
  · exact hz.resolve_left (by simpa [hi] using h)

/-- If $X,Y$ are disjoint, elements of the same part have the same color. -/
lemma decide_eq_of_mem_partOf (hXY : Disjoint X Y) {z i : ℕ} (hz : z ∈ partOf X Y i) :
    decide (z ∈ X) = decide (i ∈ X) := by
  unfold partOf at hz; split_ifs at hz with hi
  · simp [hi, hz]
  · simp [hi, Finset.disjoint_right.1 hXY hz]

/-- The arcs of the two-part partition $\{X,Y\}$: the arcs of $X$ together with the arcs of $Y$. -/
abbrev pairArcs (X Y : Finset ℕ) : Finset (ℕ × ℕ) := arcsIn X ∪ arcsIn Y

/-- `pairArcs X Y` is the set of arcs of the family $\{X,Y\}$. -/
lemma pairArcs_eq_arcsOf : pairArcs X Y = arcsOf {X, Y} := by
  rw [arcsOf_eq_biUnion]; simp

/-- For disjoint $X,Y$, the arcs of $\{X,Y\}$ form an arc system. -/
lemma isArcSystem_pairArcs (hXY : Disjoint X Y) : IsArcSystem (pairArcs X Y) := by
  rw [pairArcs_eq_arcsOf]
  apply isArcSystem_arcsOf
  intro A hA B hB hAB
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  exacts [absurd rfl hAB, hXY, hXY.symm, absurd rfl hAB]

/-- The left endpoint of an arc of $\{X,Y\}$ lies in $X\cup Y$. -/
lemma mem_pairArcs_fst_mem {a : ℕ × ℕ} (ha : a ∈ pairArcs X Y) : a.1 ∈ X ∨ a.1 ∈ Y :=
  (mem_union.1 ha).imp (fun h ↦ (mem_arcsIn.1 h).1) fun h ↦ (mem_arcsIn.1 h).1

/-- The right endpoint of an arc of $\{X,Y\}$ lies in $X\cup Y$. -/
lemma mem_pairArcs_snd_mem {a : ℕ × ℕ} (ha : a ∈ pairArcs X Y) : a.2 ∈ X ∨ a.2 ∈ Y :=
  (mem_union.1 ha).imp (fun h ↦ (mem_arcsIn.1 h).2.1) fun h ↦ (mem_arcsIn.1 h).2.1

/-- An arc of $\{X,Y\}$ is an arc of the part containing its left endpoint. -/
lemma mem_arcsIn_partOf_fst (hXY : Disjoint X Y) {a : ℕ × ℕ} (ha : a ∈ pairArcs X Y) :
    a ∈ arcsIn (partOf X Y a.1) := by
  unfold partOf
  rcases mem_union.1 ha with h | h
  · rwa [ite_eq_left (mem_arcsIn.1 h).1]
  · rwa [ite_eq_right (disjoint_right.1 hXY (mem_arcsIn.1 h).1)]

/-- An arc of $\{X,Y\}$ is an arc of the part containing its right endpoint. -/
lemma mem_arcsIn_partOf_snd (hXY : Disjoint X Y) {a : ℕ × ℕ} (ha : a ∈ pairArcs X Y) :
    a ∈ arcsIn (partOf X Y a.2) := by
  unfold partOf
  rcases mem_union.1 ha with h | h
  · rwa [ite_eq_left (mem_arcsIn.1 h).2.1]
  · rwa [ite_eq_right (disjoint_right.1 hXY (mem_arcsIn.1 h).2.1)]

/-- Both endpoints of an arc of $\{X,Y\}$ have the same color. -/
lemma decide_fst_eq_snd (hXY : Disjoint X Y) {a : ℕ × ℕ} (ha : a ∈ pairArcs X Y) :
    decide (a.1 ∈ X) = decide (a.2 ∈ X) :=
  (decide_eq_of_mem_partOf hXY (mem_arcsIn.1 (mem_arcsIn_partOf_fst hXY ha)).2.1).symm

/-- An arc of the part `partOf X Y z` is an arc of $\{X,Y\}$. -/
lemma mem_pairArcs_of_arcsIn_partOf {a : ℕ × ℕ} {z : ℕ} (ha : a ∈ arcsIn (partOf X Y z)) :
    a ∈ pairArcs X Y := by
  unfold partOf at ha; split_ifs at ha
  exacts [mem_union_left _ ha, mem_union_right _ ha]

/-- If arcs $(i,j),(k,l)$ of $\{X,Y\}$ satisfy $i<k<j$, then $i$ and $k$ have different colors,
i.e. the two arcs lie in different parts. -/
lemma decide_ne_of_cross (hXY : Disjoint X Y) {a b : ℕ × ℕ} (ha : a ∈ pairArcs X Y)
    (hb : b ∈ pairArcs X Y) (h1 : a.1 < b.1) (h2 : b.1 < a.2) :
    decide (a.1 ∈ X) ≠ decide (b.1 ∈ X) := fun h ↦
  (mem_arcsIn.1 (mem_arcsIn_partOf_fst hXY ha)).2.2.2 _
    (mem_partOf_of_decide_eq (mem_pairArcs_fst_mem hb) h.symm) ⟨h1, h2⟩

/-- The arc of the part $P$ ending at $j\in P$, if $P$ has an element below $j$: its left endpoint
is $\max\{x\in P\mid x<j\}$. -/
lemma arcsIn_of_lt {P : Finset ℕ} {j : ℕ} (hj : j ∈ P) (h : (P.filter (· < j)).Nonempty) :
    ((P.filter (· < j)).max' h, j) ∈ arcsIn P := by
  obtain ⟨hm, hmj⟩ := mem_filter.1 ((P.filter (· < j)).max'_mem h)
  exact mem_arcsIn.2 ⟨hm, hj, hmj, fun x hx hlt ↦
    hlt.1.not_ge ((P.filter (· < j)).le_max' x (mem_filter.2 ⟨hx, hlt.2⟩))⟩

/-- The arc of the part $P$ starting at $k\in P$, if $P$ has an element above $k$: its right
endpoint is $\min\{x\in P\mid x>k\}$. -/
lemma arcsIn_of_gt {P : Finset ℕ} {k : ℕ} (hk : k ∈ P) (h : (P.filter (k < ·)).Nonempty) :
    (k, (P.filter (k < ·)).min' h) ∈ arcsIn P := by
  obtain ⟨hm, hkm⟩ := mem_filter.1 ((P.filter (k < ·)).min'_mem h)
  exact mem_arcsIn.2 ⟨hk, hm, hkm, fun x hx hlt ↦
    hlt.2.not_ge ((P.filter (k < ·)).min'_le x (mem_filter.2 ⟨hx, hlt.1⟩))⟩

variable (hXY : Disjoint X Y)
include hXY

/-- For disjoint $X,Y$, a crossing $((i,j),(k,l))$ of $\{X,Y\}$ gives a valid position $t$ of the
color word with $k=L_t$ and $j=L_{t+1}$. -/
lemma crossing_pos {i j k l : ℕ} (h1 : (i, j) ∈ pairArcs X Y) (h2 : (k, l) ∈ pairArcs X Y)
    (hik : i < k) (hkj : k < j) (hjl : j < l) :
    ∃ t, ∃ ht : t + 1 < (pairList X Y).length,
      (pairList X Y)[t] = k ∧ (pairList X Y)[t + 1] = j ∧ IsValidPos (pairWord X Y) t := by
  have hcol : decide (i ∈ X) ≠ decide (k ∈ X) := decide_ne_of_cross hXY h1 h2 hik hkj
  have hij : decide (i ∈ X) = decide (j ∈ X) := decide_fst_eq_snd hXY h1
  have hkl : decide (k ∈ X) = decide (l ∈ X) := decide_fst_eq_snd hXY h2
  obtain ⟨t, ht, hkt, hjt⟩ := pairList_adjacent (mem_pairArcs_fst_mem h2)
      (mem_pairArcs_snd_mem h1) hkj fun z hz hzb ↦ by
    by_cases hzc : decide (z ∈ X) = decide (i ∈ X)
    · exact (mem_arcsIn.1 (mem_arcsIn_partOf_fst hXY h1)).2.2.2 _
        (mem_partOf_of_decide_eq hz hzc) ⟨hik.trans hzb.1, hzb.2⟩
    · exact (mem_arcsIn.1 (mem_arcsIn_partOf_fst hXY h2)).2.2.2 _
        (mem_partOf_of_decide_eq hz
          ((Bool.eq_not_of_ne hzc).trans (Bool.eq_not_of_ne hcol.symm).symm))
        ⟨hzb.1, hzb.2.trans hjl⟩
  refine ⟨t, ht, hkt, hjt, by simpa using ht, ?_, ?_, ?_⟩
  · rw [pairWord_getElem, pairWord_getElem, hkt, hjt, ← hij]
    exact hcol.symm
  · obtain ⟨s, hs, hsi⟩ : ∃ s, ∃ hs : s < (pairList X Y).length, (pairList X Y)[s] = i :=
      exists_pairList_idx (mem_pairArcs_fst_mem h1)
    refine ⟨s, (pairList_lt_iff hs (by lia)).1 (by rwa [hsi, hkt]), ?_⟩
    rw [pairWord_getElem, pairWord_getElem, hjt, hsi, hij]
  · obtain ⟨s, hs, hsl⟩ : ∃ s, ∃ hs : s < (pairList X Y).length, (pairList X Y)[s] = l :=
      exists_pairList_idx (mem_pairArcs_snd_mem h2)
    refine ⟨s, (pairList_lt_iff (by lia) hs).1 (by rwa [hsl, hjt]), by simpa using hs, ?_⟩
    rw [pairWord_getElem, pairWord_getElem, hkt, hsl, hkl]

omit hXY in
/-- An element $z\in X\cup Y$ with $z<L_{t+1}$ and $z\ne L_t$ satisfies $z<L_t$. -/
lemma pairList_lt_of_lt_succ {t : ℕ} (ht : t + 1 < (pairList X Y).length) {z : ℕ}
    (hz : z ∈ X ∨ z ∈ Y) (h1 : z < (pairList X Y)[t + 1]) (h2 : z ≠ (pairList X Y)[t]) :
    z < (pairList X Y)[t] := by
  obtain ⟨r, hr, rfl⟩ := exists_pairList_idx hz
  exact (pairList_lt_iff hr (by lia)).2 <|
    (Nat.lt_succ_iff.1 ((pairList_lt_iff hr ht).1 h1)).lt_of_ne (by rintro rfl; exact h2 rfl)

omit hXY in
/-- An element $z\in X\cup Y$ with $z>L_t$ and $z\ne L_{t+1}$ satisfies $z>L_{t+1}$. -/
lemma pairList_gt_of_gt {t : ℕ} (ht : t + 1 < (pairList X Y).length) {z : ℕ}
    (hz : z ∈ X ∨ z ∈ Y) (h1 : (pairList X Y)[t] < z) (h2 : z ≠ (pairList X Y)[t + 1]) :
    (pairList X Y)[t + 1] < z := by
  obtain ⟨r, hr, rfl⟩ := exists_pairList_idx hz
  exact (pairList_lt_iff ht hr).2 <|
    Nat.lt_of_le_of_ne ((pairList_lt_iff (by lia) hr).1 h1) (by rintro rfl; exact h2 rfl)

/-- For disjoint $X,Y$, a valid position $t$ of the color word gives a crossing
$((i,L_{t+1}),(L_t,l))$ of $\{X,Y\}$, i.e. arcs with $i<L_t<L_{t+1}<l$. -/
lemma pos_crossing {t : ℕ} (hv : IsValidPos (pairWord X Y) t) :
    ∃ ht : t + 1 < (pairList X Y).length, ∃ i l,
      (i, (pairList X Y)[t + 1]) ∈ pairArcs X Y ∧ ((pairList X Y)[t], l) ∈ pairArcs X Y ∧
      i < (pairList X Y)[t] ∧ (pairList X Y)[t + 1] < l := by
  obtain ⟨ht, hne, ⟨s, hs, hseq⟩, ⟨s', hs', hs'l, hs'eq⟩⟩ := hv
  have ht' : t + 1 < (pairList X Y).length := by simpa using ht
  have hsL : s < (pairList X Y).length := by lia
  have hs'L : s' < (pairList X Y).length := by simpa using hs'l
  rw [pairWord_getElem, pairWord_getElem] at hne hseq hs'eq
  have hA := arcsIn_of_lt (mem_partOf (pairList_getElem_mem ht'))
    ⟨_, mem_filter.2 ⟨mem_partOf_of_decide_eq (pairList_getElem_mem hsL) hseq,
      (pairList_lt_iff hsL ht').2 (by lia)⟩⟩
  have hB := arcsIn_of_gt (mem_partOf (pairList_getElem_mem (t := t) (by lia)))
    ⟨_, mem_filter.2 ⟨mem_partOf_of_decide_eq (pairList_getElem_mem hs'L) hs'eq,
      (pairList_lt_iff (by lia) hs'L).2 (by lia)⟩⟩
  obtain ⟨hAi, -, hAlt, -⟩ := mem_arcsIn.1 hA
  obtain ⟨-, hBl, hBlt, -⟩ := mem_arcsIn.1 hB
  refine ⟨ht', _, _, mem_pairArcs_of_arcsIn_partOf hA, mem_pairArcs_of_arcsIn_partOf hB,
    pairList_lt_of_lt_succ ht' (mem_pairArcs_fst_mem (mem_pairArcs_of_arcsIn_partOf hA)) hAlt
      fun h ↦ hne ?_,
    pairList_gt_of_gt ht' (mem_pairArcs_snd_mem (mem_pairArcs_of_arcsIn_partOf hB)) hBlt
      fun h ↦ hne ?_⟩
  · rw [← decide_eq_of_mem_partOf hXY hAi, h]
  · rw [← decide_eq_of_mem_partOf hXY hBl, h]

omit hXY in
lemma pairList_nodup : (pairList X Y).Nodup := pairList_pairwise.imp ne_of_lt

omit hXY in
/-- $L_t=L_{t'}$ implies $t=t'$. -/
lemma pairList_getElem_inj {t t' : ℕ} (ht : t < (pairList X Y).length)
    (ht' : t' < (pairList X Y).length) (h : (pairList X Y)[t] = (pairList X Y)[t']) :
    t = t' :=
  pairList_nodup.getElem_inj_iff.1 h

omit hXY in
lemma pairList_idxOf_getElem {t : ℕ} (ht : t < (pairList X Y).length) :
    (pairList X Y).idxOf (pairList X Y)[t] = t :=
  pairList_nodup.idxOf_getElem t ht

/-- For disjoint $X,Y$, a vertex $(i,k)\in\mathsf{Cr}$ of $\{X,Y\}$ has a valid position $t$ with
$k=L_t$, and the arc of $\{X,Y\}$ starting at $i$ is $(i,L_{t+1})$. -/
lemma Cr_pair_pos {v : ℕ × ℕ} (hv : v ∈ Cr (pairArcs X Y)) :
    ∃ t, ∃ ht : t + 1 < (pairList X Y).length, (pairList X Y)[t] = v.2 ∧
      (v.1, (pairList X Y)[t + 1]) ∈ pairArcs X Y ∧ IsValidPos (pairWord X Y) t := by
  obtain ⟨j, l, h1, h2, h3, h4, h5⟩ := mem_Cr.1 hv
  obtain ⟨t, ht, hk, hj, hvalid⟩ := crossing_pos hXY h1 h2 h3 h4 h5
  exact ⟨t, ht, hk, hj ▸ h1, hvalid⟩

/-- For disjoint $X,Y$, a vertex $(i,k)\in\mathsf{Cr}$ of $\{X,Y\}$ is determined by $k$. -/
lemma Cr_pair_inj {v v' : ℕ × ℕ} (hv : v ∈ Cr (pairArcs X Y))
    (hv' : v' ∈ Cr (pairArcs X Y)) (h : v.2 = v'.2) : v = v' := by
  obtain ⟨t, ht, hk, ha, -⟩ := Cr_pair_pos hXY hv
  obtain ⟨t', ht', hk', ha', -⟩ := Cr_pair_pos hXY hv'
  obtain rfl : t = t' := pairList_getElem_inj (by lia) (by lia) (hk.trans (h.trans hk'.symm))
  exact Prod.ext (Prod.mk.inj ((isArcSystem_pairArcs hXY).right_inj _ ha _ ha' rfl)).1 h

/-- For disjoint $X,Y$, $\lvert\mathsf{Cr}\rvert$ of $\{X,Y\}$ (i.e. $\lvert V\rvert$ in
the proof of Lemma 2.2) is the number of valid positions of the color word. -/
lemma card_Cr_pair :
    (Cr (pairArcs X Y)).card =
      ((range (pairWord X Y).length).filter (IsValidPos (pairWord X Y))).card := by
  refine card_bij (fun v _ ↦ (pairList X Y).idxOf v.2) (fun v hv ↦ ?_)
    (fun v hv v' hv' h ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨t, ht, hk, -, hvalid⟩ := Cr_pair_pos hXY hv
    rw [← hk, pairList_idxOf_getElem (by lia)]
    exact mem_filter.2 ⟨mem_range.2 (by rw [length_pairWord]; lia), hvalid⟩
  · obtain ⟨t, ht, hk, -⟩ := Cr_pair_pos hXY hv
    obtain ⟨t', ht', hk', -⟩ := Cr_pair_pos hXY hv'
    rw [← hk, ← hk', pairList_idxOf_getElem (by lia),
      pairList_idxOf_getElem (by lia)] at h
    subst h
    exact Cr_pair_inj hXY hv hv' (hk.symm.trans hk')
  · obtain ⟨ht', i, l, h1, h2, h3, h4⟩ := pos_crossing hXY (mem_filter.1 ht).2
    exact ⟨(i, (pairList X Y)[t]), mem_Cr.2 ⟨_, l, h1, h2, h3,
      (pairList_lt_iff (by lia) ht').2 (by lia), h4⟩, pairList_idxOf_getElem (by lia)⟩

/-- For disjoint $X,Y$, the number $\lvert E\rvert$ of edges of the graph $G$ of
$\{X,Y\}$ (proof of Lemma 2.2) is the number of $t$ such that $t$ and $t+1$ are valid positions of
the color word. -/
lemma card_crEdges_pair :
    (crEdges (pairArcs X Y)).card =
      ((range (pairWord X Y).length).filter
        (fun t ↦ IsValidPos (pairWord X Y) t ∧ IsValidPos (pairWord X Y) (t + 1))).card := by
  have hA := isArcSystem_pairArcs hXY
  -- the data of an edge
  have edge_pos : ∀ {u v : ℕ × ℕ}, (u, v) ∈ crEdges (pairArcs X Y) →
      ∃ t, ∃ ht : t + 2 < (pairList X Y).length, (pairList X Y)[t] = u.2 ∧
        (pairList X Y)[t + 1] = v.2 ∧ IsValidPos (pairWord X Y) t ∧
        IsValidPos (pairWord X Y) (t + 1) := by
    intro u v he
    obtain ⟨hu, hv, huv, i₃, i₄, hc⟩ := mem_crEdges.1 he
    obtain ⟨t, ht, hk, ha, hvalid⟩ := Cr_pair_pos hXY hu
    obtain ⟨t', ht', hk', -, hvalid'⟩ := Cr_pair_pos hXY hv
    have hc0 := hc.getElem_mem 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc0
    have hj : (pairList X Y)[t + 1] = v.2 := (Prod.mk.inj (hA.left_inj _ ha _ hc0 rfl)).2
    obtain rfl : t' = t + 1 := pairList_getElem_inj (by lia) (by lia) (hk'.trans hj.symm)
    exact ⟨t, ht', hk, hj, hvalid, hvalid'⟩
  refine card_bij (fun e _ ↦ (pairList X Y).idxOf e.1.2) (fun e he ↦ ?_)
    (fun e he e' he' h ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨t, ht, hk, -, hv1, hv2⟩ := edge_pos (u := e.1) (v := e.2) he
    rw [← hk, pairList_idxOf_getElem (by lia)]
    exact mem_filter.2 ⟨mem_range.2 (by rw [length_pairWord]; lia), hv1, hv2⟩
  · obtain ⟨t, ht, hk, hj, -⟩ := edge_pos (u := e.1) (v := e.2) he
    obtain ⟨t', ht', hk', hj', -⟩ := edge_pos (u := e'.1) (v := e'.2) he'
    rw [← hk, ← hk', pairList_idxOf_getElem (by lia),
      pairList_idxOf_getElem (by lia)] at h
    subst h
    obtain ⟨hu, hv, huv, -⟩ := mem_crEdges.1 he
    obtain ⟨hu', hv', huv', -⟩ := mem_crEdges.1 he'
    have h1 : e.1 = e'.1 := Cr_pair_inj hXY hu hu' (hk.symm.trans hk')
    exact Prod.ext h1 (Prod.ext (by rw [← huv, ← huv', h1]) (hj.symm.trans hj'))
  · obtain ⟨-, hv1, hv2⟩ := mem_filter.1 ht
    obtain ⟨ht1, i₀, l, h1, h2, h3, h4⟩ := pos_crossing hXY hv1
    obtain ⟨ht2, i₁, l', h1', h2', h3', h4'⟩ := pos_crossing hXY hv2
    -- `i₁ = (pairList X Y)[t]`
    obtain ⟨hh1, hne1, -⟩ := hv1
    obtain ⟨hh2, hne2, -⟩ := hv2
    rw [pairWord_getElem, pairWord_getElem] at hne1 hne2
    have hcol : decide (i₁ ∈ X) = decide ((pairList X Y)[t] ∈ X) :=
      (decide_fst_eq_snd hXY h1').trans
        ((Bool.eq_not_of_ne hne2.symm).trans (Bool.eq_not_of_ne hne1).symm)
    have hi₁ : i₁ = (pairList X Y)[t] := by
      by_contra hne'
      exact (mem_arcsIn.1 (mem_arcsIn_partOf_fst hXY h1')).2.2.2 _
        (mem_partOf_of_decide_eq (pairList_getElem_mem (by lia)) hcol.symm)
        ⟨pairList_lt_of_lt_succ ht1 (mem_pairArcs_fst_mem h1') h3' hne',
          (pairList_lt_iff (by lia) ht2).2 (by lia)⟩
    rw [hi₁] at h1'
    refine ⟨((i₀, (pairList X Y)[t]), ((pairList X Y)[t], (pairList X Y)[t + 1])),
      mem_crEdges.2 ⟨mem_Cr.2 ⟨_, l, h1, h2, h3, (pairList_lt_iff (by lia) ht1).2 (by lia), h4⟩,
        mem_Cr.2 ⟨_, l', h1', h2', (pairList_lt_iff (by lia) ht1).2 (by lia),
          (pairList_lt_iff ht1 ht2).2 (by lia), h4'⟩, rfl, (pairList X Y)[t + 1 + 1], l', ?_⟩,
      pairList_idxOf_getElem (by lia)⟩
    · have hlt1 := (pairList_lt_iff (show t < (pairList X Y).length by lia) ht1).2 (by lia)
      refine ⟨by simp, ?_, fun j hj ↦ ?_⟩
      · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
          false_imp_iff, imp_true_iff, List.Pairwise.nil, and_true]
        lia [(pairList_lt_iff ht1 ht2).2 (show t + 1 < t + 1 + 1 by lia)]
      · simp only [List.length_cons, List.length_nil] at hj
        match j, hj with
        | 0, _ => simpa using h1
        | 1, _ => simpa using h1'
        | 2, _ => simpa using h2'

end TwoParts

end NCMax

end
