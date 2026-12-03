module

public import Mathlib.Data.Finset.Max
public import NCMax.Defs

/-!
# Basic facts about arcs

The arcs of a set partition $\Lambda$ are the arcs of its parts, where the arcs of a single part
$X$ are the pairs $(i,j)$ of consecutive elements $i<j$ of $X$. A part $X$ has $\lvert X\rvert-1$
arcs, so $\lvert\mathsf{Arc}(\Lambda)\rvert=\sum_{X\in\Lambda}(\lvert X\rvert-1)$. Distinct arcs
of the same part have distinct left endpoints and distinct right endpoints, and do not cross.

An *arc system* is a set $A$ of pairs $(i,j)$ with $i<j$ in which distinct arcs have distinct
left endpoints and distinct right endpoints. The arcs of any family of pairwise disjoint parts form
an arc system.

## Main definitions

* `arcsIn`: the arcs of a single part.
* `IsArcSystem`: arc systems.

## Main statements

* `card_arcsIn`: a part $X$ has $\lvert X\rvert-1$ arcs (with truncated subtraction, so this also
  holds for $X=\emptyset$).
* `card_arcsOf`: $\lvert\mathsf{Arc}(\Lambda)\rvert=\sum_{X\in\Lambda}(\lvert X\rvert-1)$, for any
  family of pairwise disjoint parts.
* `isArcSystem_arcsOf`, `isArcSystem_Arc`: the arcs of pairwise disjoint parts, and
  $\mathsf{Arc}(\Lambda)$, form an arc system.

## Implementation notes

Arc systems are the setting of the graph $G$ in the proof of Lemma 2.2 (`NCMax.Basic.Chains`).
Conversely, every arc system on $[n]$ is $\mathsf{Arc}(\Lambda)$ for a unique $\Lambda\vdash[n]$
(`NCMax.Basic.FromArcs`), which is used to enumerate set partitions by their arcs.
-/

@[expose] public section

namespace NCMax

open Finset

/-- The arcs of a single part $X$: the pairs $(i,j)$ with $i,j\in X$, $i<j$, and no element of
$X$ strictly between $i$ and $j$. -/
def arcsIn (X : Finset ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ X).filter fun p ↦ p.1 < p.2 ∧ ∀ x ∈ X, ¬ (p.1 < x ∧ x < p.2)

/-- The arcs of a family of parts are the union of the arcs of the parts. -/
lemma arcsOf_eq_biUnion (parts : Finset (Finset ℕ)) : arcsOf parts = parts.biUnion arcsIn := rfl

/-- $(i,j)$ is an arc of $X$ iff $i,j\in X$, $i<j$, and no element of $X$ lies strictly between
$i$ and $j$. -/
lemma mem_arcsIn {X : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ arcsIn X ↔ p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 < p.2 ∧ ∀ x ∈ X, ¬ (p.1 < x ∧ x < p.2) := by
  simp [arcsIn, and_assoc]

/-- An arc of a family of parts is an arc of one of the parts. -/
lemma mem_arcsOf {parts : Finset (Finset ℕ)} {p : ℕ × ℕ} :
    p ∈ arcsOf parts ↔ ∃ X ∈ parts, p ∈ arcsIn X := by
  simp [arcsOf_eq_biUnion]

lemma arcsIn_subset (X : Finset ℕ) : arcsIn X ⊆ X ×ˢ X := filter_subset _ _

/-- Adding a new maximum $a$ to a nonempty set $s$ adds exactly the arc $(\max s,a)$. -/
lemma arcsIn_insert_max {s : Finset ℕ} {a : ℕ} (h : ∀ x ∈ s, x < a) (hs : s.Nonempty) :
    arcsIn (insert a s) = insert (s.max' hs, a) (arcsIn s) := by
  ext ⟨i, j⟩
  simp only [mem_arcsIn, mem_insert, Prod.mk.injEq, forall_eq_or_imp]
  have hmax := s.max'_mem hs
  constructor
  · rintro ⟨rfl | hi, rfl | hj, hij, -, hX⟩
    · lia
    · exact absurd (h _ hj) (by lia)
    · exact Or.inl ⟨(s.le_max' i hi).eq_of_not_lt fun hlt ↦ hX _ hmax ⟨hlt, h _ hmax⟩, rfl⟩
    · exact Or.inr ⟨hi, hj, hij, hX⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hi, hj, hij, hX⟩)
    · exact ⟨Or.inr hmax, Or.inl rfl, h _ hmax, by lia,
        fun x hx ⟨hlt, _⟩ ↦ (s.le_max' x hx).not_gt hlt⟩
    · exact ⟨Or.inr hi, Or.inr hj, hij, fun ⟨_, hlt⟩ ↦ (h _ hj).not_gt hlt, hX⟩

/-- A singleton part has no arcs. -/
lemma arcsIn_singleton (a : ℕ) : arcsIn {a} = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_arcsIn, mem_singleton, notMem_empty, iff_false]
  rintro ⟨rfl, rfl, h, -⟩
  exact lt_irrefl _ h

lemma arcsIn_empty : arcsIn ∅ = ∅ := by
  ext; simp [mem_arcsIn]

/-- A part $X$ has $\lvert X\rvert-1$ arcs (with truncated subtraction, so this also holds for
$X=\emptyset$). -/
lemma card_arcsIn (X : Finset ℕ) : (arcsIn X).card = X.card - 1 := by
  induction X using Finset.induction_on_max with
  | empty => simp [arcsIn_empty]
  | insert a s h ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [arcsIn_singleton]
    · have ha : a ∉ s := fun ha ↦ lt_irrefl _ (h a ha)
      rw [arcsIn_insert_max h hs, card_insert_of_notMem fun hmem ↦ ha (mem_arcsIn.1 hmem).2.1, ih,
        card_insert_of_notMem ha]
      lia [hs.card_pos]

/-- A set $A$ of pairs is an *arc system* if every $(i,j)\in A$ has $i<j$, and distinct elements
of $A$ have distinct left endpoints and distinct right endpoints. -/
structure IsArcSystem (A : Finset (ℕ × ℕ)) : Prop where
  lt : ∀ a ∈ A, a.1 < a.2
  left_inj : ∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b
  right_inj : ∀ a ∈ A, ∀ b ∈ A, a.2 = b.2 → a = b

/-- Two arcs of the same part with the same left endpoint coincide. -/
lemma arcsIn_left_inj {X : Finset ℕ} {a b : ℕ × ℕ} (ha : a ∈ arcsIn X) (hb : b ∈ arcsIn X)
    (h : a.1 = b.1) : a = b := by
  obtain ⟨-, ha2, ha12, ha'⟩ := mem_arcsIn.1 ha
  obtain ⟨-, hb2, hb12, hb'⟩ := mem_arcsIn.1 hb
  exact Prod.ext h (le_antisymm (not_lt.1 fun hlt ↦ ha' _ hb2 ⟨by lia, hlt⟩)
    (not_lt.1 fun hlt ↦ hb' _ ha2 ⟨by lia, hlt⟩))

/-- Two arcs of the same part with the same right endpoint coincide. -/
lemma arcsIn_right_inj {X : Finset ℕ} {a b : ℕ × ℕ} (ha : a ∈ arcsIn X) (hb : b ∈ arcsIn X)
    (h : a.2 = b.2) : a = b := by
  obtain ⟨ha1, -, ha12, ha'⟩ := mem_arcsIn.1 ha
  obtain ⟨hb1, -, hb12, hb'⟩ := mem_arcsIn.1 hb
  exact Prod.ext (le_antisymm (not_lt.1 fun hlt ↦ hb' _ ha1 ⟨hlt, by lia⟩)
    (not_lt.1 fun hlt ↦ ha' _ hb1 ⟨hlt, by lia⟩)) h

/-- Two arcs $(i,j),(i',j')$ of the same part that both straddle a point $p$, i.e. $i<p<j$ and
$i'<p<j'$, coincide. -/
lemma arcsIn_straddle_unique {X : Finset ℕ} {a b : ℕ × ℕ} (ha : a ∈ arcsIn X)
    (hb : b ∈ arcsIn X) {p : ℕ} (hpa : a.1 < p ∧ p < a.2) (hpb : b.1 < p ∧ p < b.2) :
    a = b := by
  obtain ⟨ha1, -, -, ha'⟩ := mem_arcsIn.1 ha
  obtain ⟨hb1, -, -, hb'⟩ := mem_arcsIn.1 hb
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hlt
  · exact (ha' _ hb1 ⟨hlt, by lia⟩).elim
  · exact arcsIn_left_inj ha hb heq
  · exact (hb' _ ha1 ⟨hlt, by lia⟩).elim

/-- Two arcs $(i,j),(k,l)$ of the same part do not cross: $i<k<j<l$ is impossible. -/
lemma arcsIn_not_cross {X : Finset ℕ} {a b : ℕ × ℕ} (ha : a ∈ arcsIn X) (hb : b ∈ arcsIn X) :
    ¬ (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) := by
  rintro ⟨h1, h2, -⟩
  exact (mem_arcsIn.1 ha).2.2.2 _ (mem_arcsIn.1 hb).1 ⟨h1, h2⟩

/-- In a family of pairwise disjoint parts, every arc lies in a unique part. -/
lemma part_unique_of_mem {parts : Finset (Finset ℕ)}
    (hd : (parts : Set (Finset ℕ)).PairwiseDisjoint id) {X Y : Finset ℕ} (hX : X ∈ parts)
    (hY : Y ∈ parts) {a : ℕ × ℕ} (haX : a ∈ arcsIn X) (haY : a ∈ arcsIn Y) : X = Y :=
  hd.elim_finset hX hY a.1 (mem_arcsIn.1 haX).1 (mem_arcsIn.1 haY).1

/-- The arcs of a family of pairwise disjoint parts form an arc system. -/
lemma isArcSystem_arcsOf {parts : Finset (Finset ℕ)}
    (hd : (parts : Set (Finset ℕ)).PairwiseDisjoint id) : IsArcSystem (arcsOf parts) where
  lt a ha := by
    obtain ⟨X, -, hX⟩ := mem_arcsOf.1 ha
    exact (mem_arcsIn.1 hX).2.2.1
  left_inj a ha b hb h := by
    obtain ⟨X, hX, haX⟩ := mem_arcsOf.1 ha
    obtain ⟨Y, hY, hbY⟩ := mem_arcsOf.1 hb
    obtain rfl := hd.elim_finset hX hY a.1 (mem_arcsIn.1 haX).1 (h ▸ (mem_arcsIn.1 hbY).1)
    exact arcsIn_left_inj haX hbY h
  right_inj a ha b hb h := by
    obtain ⟨X, hX, haX⟩ := mem_arcsOf.1 ha
    obtain ⟨Y, hY, hbY⟩ := mem_arcsOf.1 hb
    obtain rfl := hd.elim_finset hX hY a.2 (mem_arcsIn.1 haX).2.1 (h ▸ (mem_arcsIn.1 hbY).2.1)
    exact arcsIn_right_inj haX hbY h

/-- $\mathsf{Arc}(\Lambda)$ is an arc system. -/
lemma isArcSystem_Arc {S : Finset ℕ} (Λ : Finpartition S) : IsArcSystem (Arc Λ) :=
  isArcSystem_arcsOf Λ.disjoint

/-- The number of arcs of a family of pairwise disjoint parts is
$\sum_X(\lvert X\rvert-1)$. For a set partition this is
$\lvert\mathsf{Arc}(\Lambda)\rvert=\sum_{X\in\Lambda}(\lvert X\rvert-1)$. -/
lemma card_arcsOf {parts : Finset (Finset ℕ)}
    (hd : (parts : Set (Finset ℕ)).PairwiseDisjoint id) :
    (arcsOf parts).card = ∑ X ∈ parts, (X.card - 1) := by
  rw [arcsOf_eq_biUnion, card_biUnion]
  · exact sum_congr rfl fun X _ ↦ card_arcsIn X
  · exact fun X hX Y hY hne ↦
      disjoint_left.2 fun _ haX haY ↦ hne (part_unique_of_mem hd hX hY haX haY)

end NCMax

end
