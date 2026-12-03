module

public import NCMax.Basic.Arcs

import NCMax.Section5

/-!
# Set partitions and their arcs

A set partition is determined by its arcs: the parts are the connected components of the graph
whose edges are the arcs. Conversely, every arc system $A$ with endpoints in $[n]$ is
$\mathsf{Arc}(\Lambda)$ for some $\Lambda\vdash[n]$, built by adding $1,\dots,n$ one at a time.

## Main definitions

* `ArcConn`: connectivity through arcs.
* `insertIntoPart`: adding a new element to a part.

## Main statements

* `eq_of_Arc_eq`: a set partition is determined by its arcs.
* `exists_of_arcSystem`: every arc system with endpoints in $[n]$ is $\mathsf{Arc}(\Lambda)$ for
  some $\Lambda\vdash[n]$.

## Implementation notes

Together, these give "the unique set partition $\Lambda_\lambda$" whose arcs are given by the arc
formula (4) of Proposition 8.1, in Lemma 8.3. They are also used to count set partitions through
their arcs: $K_n=\#$`validComps n` for $n\ge8$ (`K_eq_ncard_validComps`), and the enumeration
for $n\le7$ in `NCMax.SmallCases`.
-/

@[expose] public section

namespace NCMax

open Finset

/-! ### A set partition is determined by its arcs -/

section Unique

variable {S : Finset ℕ}

/-- Connectivity through arcs: $a$ and $b$ are joined by a (possibly empty) path whose steps are
arcs of $A$, traversed in either direction. -/
def ArcConn (A : Finset (ℕ × ℕ)) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen fun a b ↦ (a, b) ∈ A ∨ (b, a) ∈ A

/-- `ArcConn` is symmetric. -/
lemma arcConn_symm {A : Finset (ℕ × ℕ)} {a b : ℕ} (h : ArcConn A a b) : ArcConn A b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- Any two elements $u,v$ of a part of $\Lambda$ are joined through arcs of $\Lambda$. -/
lemma arcConn_of_mem_part (Λ : Finpartition S) {X : Finset ℕ} (hX : X ∈ Λ.parts) {u v : ℕ}
    (hu : u ∈ X) (hv : v ∈ X) : ArcConn (Arc Λ) u v := by
  -- reduce to `u ≤ v`
  wlog huv : u ≤ v generalizing u v
  · exact arcConn_symm (this hv hu (by lia))
  induction hk : v - u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact Relation.ReflTransGen.refl
    obtain ⟨u', hu', hu'v⟩ := exists_arc_right hu hv hlt
    obtain ⟨-, hu'X, huu', -⟩ : u ∈ X ∧ u' ∈ X ∧ u < u' ∧ _ := mem_arcsIn.1 hu'
    exact Relation.ReflTransGen.head (Or.inl (arcsIn_mem_Arc hX hu'))
      (ih (v - u') (by lia) hu'X hu'v rfl)

/-- Elements joined through arcs of $\Lambda$ lie in the same part. -/
lemma mem_part_of_arcConn (Λ : Finpartition S) {X : Finset ℕ} (hX : X ∈ Λ.parts) {u v : ℕ}
    (hu : u ∈ X) (h : ArcConn (Arc Λ) u v) : v ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih =>
    rcases hbc with hbc | hbc <;> obtain ⟨Y, hY, hY'⟩ := Arc_part Λ hbc <;>
      obtain ⟨h1, h2, -⟩ := mem_arcsIn.1 hY'
    exacts [part_eq_of_mem_of_mem hX hY ih h1 ▸ h2, part_eq_of_mem_of_mem hX hY ih h2 ▸ h1]

/-- The part containing $x$ consists of the elements joined to $x$ through arcs of $\Lambda$. -/
lemma mem_part_iff_arcConn (Λ : Finpartition S) {X : Finset ℕ} (hX : X ∈ Λ.parts) {x : ℕ}
    (hx : x ∈ X) (y : ℕ) : y ∈ X ↔ ArcConn (Arc Λ) x y :=
  ⟨arcConn_of_mem_part Λ hX hx, mem_part_of_arcConn Λ hX hx⟩

/-- **A set partition is determined by its arcs.** If $\mathsf{Arc}(\Lambda)=\mathsf{Arc}(\Lambda')$
for set partitions $\Lambda,\Lambda'$ of $S$, then $\Lambda=\Lambda'$. -/
theorem eq_of_Arc_eq {Λ Λ' : Finpartition S} (h : Arc Λ = Arc Λ') : Λ = Λ' := by
  have key : ∀ {P Q : Finpartition S}, Arc P = Arc Q → P.parts ⊆ Q.parts := by
    intro P Q hPQ X hX
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hX
    obtain ⟨Y, hY, hxY⟩ := Q.exists_mem (P.le hX hx)
    obtain rfl : X = Y := ext fun y ↦ by
      rw [mem_part_iff_arcConn P hX hx, mem_part_iff_arcConn Q hY hxY, hPQ]
    exact hY
  exact Finpartition.ext (Subset.antisymm (key h) (key h.symm))

end Unique

/-! ### Every arc system on $[n]$ comes from a set partition -/

section Exists

/-- Add a new element $z\notin S$ to the part $X$ of $\Lambda$, giving a set partition of
$S\cup\{z\}$. (It is used with $z$ larger than every element of $S$.) -/
def insertIntoPart {S : Finset ℕ} (Λ : Finpartition S) {X : Finset ℕ} (hX : X ∈ Λ.parts)
    {z : ℕ} (hz : z ∉ S) : Finpartition (insert z S) where
  parts := insert (insert z X) (Λ.parts.erase X)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro P hP Q hQ hPQ
    simp only [coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_sdiff, mem_coe,
      Set.mem_singleton_iff] at hP hQ
    have zP : ∀ {Y}, Y ∈ Λ.parts → z ∉ Y := fun hY h ↦ hz (Λ.le hY h)
    rcases hP with rfl | ⟨hP, hPX⟩ <;> rcases hQ with rfl | ⟨hQ, hQX⟩
    · exact absurd rfl hPQ
    · simp only [Function.onFun, id]
      rw [Finset.disjoint_insert_left]
      exact ⟨zP hQ, (Λ.disjoint hX hQ (Ne.symm hQX) : _)⟩
    · simp only [Function.onFun, id]
      rw [Finset.disjoint_insert_right]
      exact ⟨zP hP, (Λ.disjoint hP hX hPX : _)⟩
    · exact Λ.disjoint hP hQ hPQ
  sup_parts := by
    ext y
    simp only [mem_sup, mem_insert, mem_erase, id]
    constructor
    · rintro ⟨P, (rfl | ⟨-, hP⟩), hy⟩
      · rcases mem_insert.1 hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (Λ.le hX hy)
      · exact Or.inr (Λ.le hP hy)
    · rintro (rfl | hy)
      · exact ⟨_, Or.inl rfl, mem_insert_self _ _⟩
      · obtain ⟨P, hP, hyP⟩ := Λ.exists_mem hy
        by_cases hPX : P = X
        · subst hPX; exact ⟨_, Or.inl rfl, mem_insert_of_mem hyP⟩
        · exact ⟨P, Or.inr ⟨hPX, hP⟩, hyP⟩
  bot_notMem := by simp

/-- Every arc system $A$ with endpoints in $[n]$ is the set of arcs of a set partition of $[n]$:
$A=\mathsf{Arc}(\Lambda)$ for some $\Lambda\vdash[n]$. -/
theorem exists_of_arcSystem {n : ℕ} {A : Finset (ℕ × ℕ)} (hA : IsArcSystem A)
    (hbd : ∀ a ∈ A, 1 ≤ a.1 ∧ a.2 ≤ n) : ∃ Λ : Finpartition (Icc 1 n), Arc Λ = A := by
  induction n generalizing A with
  | zero =>
    refine ⟨(Finpartition.empty (Finset ℕ)).copy (by simp), ?_⟩
    obtain rfl : A = ∅ := eq_empty_iff_forall_notMem.2 fun a ha ↦ by
      lia [hbd a ha, hA.lt a ha]
    ext a; simp [Arc, arcsOf, Finpartition.empty]
  | succ n ih =>
    set A' := A.filter (·.2 ≤ n)
    have hA' : IsArcSystem A' :=
      ⟨fun a ha ↦ hA.lt a (mem_filter.1 ha).1,
       fun a ha b hb ↦ hA.left_inj a (mem_filter.1 ha).1 b (mem_filter.1 hb).1,
       fun a ha b hb ↦ hA.right_inj a (mem_filter.1 ha).1 b (mem_filter.1 hb).1⟩
    obtain ⟨Λ', hΛ'⟩ := ih hA' fun a ha ↦ ⟨(hbd a (mem_filter.1 ha).1).1, (mem_filter.1 ha).2⟩
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) :=
      (insert_Icc_right_eq_Icc_add_one (by lia)).symm
    by_cases hex : ∃ x, (x, n + 1) ∈ A
    · obtain ⟨x, hx⟩ := hex
      obtain ⟨X, hX, hxX⟩ :=
        Λ'.exists_mem (mem_Icc.2 ⟨(hbd _ hx).1, Nat.le_of_lt_succ (hA.lt _ hx)⟩)
      -- `x` is the largest element of its part
      have hxmax : ∀ y ∈ X, y ≤ x := fun y hy ↦ by
        by_contra! hc
        obtain ⟨y', hy', -⟩ := exists_arc_right hxX hy hc
        obtain ⟨h1, h2⟩ : (x, y') ∈ A ∧ y' ≤ n := mem_filter.1 (hΛ' ▸ arcsIn_mem_Arc hX hy')
        lia [(Prod.mk.inj (hA.left_inj _ h1 _ hx rfl)).2]
      refine ⟨(insertIntoPart Λ' hX (by simp)).copy hIcc.symm, ?_⟩
      have hXne : X.Nonempty := ⟨x, hxX⟩
      have hmax : X.max' hXne = x := le_antisymm (X.max'_le _ _ hxmax) (X.le_max' x hxX)
      have hins :=
        arcsIn_insert_max (fun y hy ↦ Nat.lt_succ_of_le (mem_Icc.1 (Λ'.le hX hy)).2) hXne
      ext a
      simp only [Arc, Finpartition.copy_parts, insertIntoPart, mem_arcsOf, mem_insert,
        mem_erase]
      constructor
      · rintro ⟨P, (rfl | ⟨hPX, hP⟩), ha⟩
        · rw [hins, hmax, mem_insert] at ha
          rcases ha with rfl | ha
          exacts [hx, (mem_filter.1 (hΛ' ▸ (arcsIn_mem_Arc hX ha) : a ∈ A')).1]
        · exact (mem_filter.1 (hΛ' ▸ (arcsIn_mem_Arc hP ha) : a ∈ A')).1
      · intro ha
        by_cases han : a.2 ≤ n
        · obtain ⟨P, hP, haP⟩ := Arc_part Λ' (show a ∈ Arc Λ' from hΛ' ▸ mem_filter.2 ⟨ha, han⟩)
          by_cases hPX : P = X
          · subst hPX
            exact ⟨_, Or.inl rfl, hins ▸ mem_insert_of_mem haP⟩
          · exact ⟨P, Or.inr ⟨hPX, hP⟩, haP⟩
        · obtain rfl := hA.right_inj _ ha _ hx (by lia [hbd a ha])
          exact ⟨_, Or.inl rfl, hins ▸ hmax ▸ mem_insert_self _ _⟩
    · push Not at hex
      refine ⟨(Λ'.extend (b := {n + 1}) (by simp) (by simp)
        (by rw [hIcc]; ext; simp)).copy rfl, ?_⟩
      ext a
      simp only [Arc, Finpartition.copy_parts, Finpartition.extend, mem_arcsOf, mem_insert]
      constructor
      · rintro ⟨P, (rfl | hP), ha⟩
        · simp [arcsIn_singleton] at ha
        · exact (mem_filter.1 (hΛ' ▸ (arcsIn_mem_Arc hP ha) : a ∈ A')).1
      · intro ha
        have han : a.2 ≤ n := by
          by_contra hc
          exact hex a.1 (by rwa [show (a.1, n + 1) = a from Prod.ext rfl (by lia [hbd a ha])])
        obtain ⟨P, hP, haP⟩ := Arc_part Λ' (show a ∈ Arc Λ' from hΛ' ▸ mem_filter.2 ⟨ha, han⟩)
        exact ⟨P, Or.inr hP, haP⟩

end Exists

end NCMax

end
