module

public import NCMax.Section4

import NCMax.Section5

/-!
# Adding an arc $(c,d)$ with nothing in between

Let $c<d$ be such that no endpoint of an arc of $A$ lies strictly between $c$ and $d$. Then the
arc $(c,d)$ lies in no chain of $A\cup\{(c,d)\}$, so the chains, $m$ and $m_{\mathrm{odd}}$ do not
change when $(c,d)$ is added, and $(c,d)$ lies in no $3$-crossing.

If $Z,Y$ are distinct parts of $\Lambda$ with $\max Z=c<d=\min Y$, then merging $Z$ and $Y$ adds
exactly the arc $(c,d)$. If moreover no element of the ground set lies strictly between $c$ and
$d$, the merged set partition is still $3$-noncrossing and has
$\lvert\mathsf{Arc}\rvert+m=\lvert\mathsf{Arc}(\Lambda)\rvert+1+m(\Lambda)$. For extremal
$\Lambda$ this exceeds $\nu(\lvert S\rvert)$, contradicting Theorem 1.2.

## Main definitions

* `NoEndpointBetween`: no endpoint of an arc of $A$ lies strictly between $c$ and $d$.
* `mergeParts`: the set partition obtained from $\Lambda$ by merging two parts.

## Main statements

* `m_insert`, `mOdd_insert`: adding $(c,d)$ does not change $m$ or $m_{\mathrm{odd}}$.
* `isThreeCrossing_insert`: if no endpoint of $A$ lies strictly between $c$ and $d$, and
  $A\cup\{(c,d)\}$ is $3$-crossing, then so is $A$; so adding $(c,d)$ preserves
  $3$-noncrossingness.
* `Arc_mergeParts`: merging $Z$ and $Y$ with $\max Z=c<d=\min Y$ adds exactly the arc $(c,d)$.
* `merge_contra`: in an extremal set partition there are no such parts with nothing between
  $c$ and $d$.

## Implementation notes

This is the step "add the arc $(k-1,k)$" in the proof of Proposition 6.1, which the paper leaves
implicit. `merge_contra` is used in Proposition 6.1 and Lemma 7.4, and `mergeParts` also in the
middle case of Lemma 7.10 (`add_arc_contra` in `NCMax.Section7`).
-/

@[expose] public section

namespace NCMax

open Finset

variable {S : Finset ℕ}

/-! ### Adding an arc with nothing in between -/

section AddArc

variable {A : Finset (ℕ × ℕ)} {c d : ℕ}

/-- No endpoint of an arc of $A$ lies strictly between $c$ and $d$. -/
def NoEndpointBetween (A : Finset (ℕ × ℕ)) (c d : ℕ) : Prop :=
  ∀ a ∈ A, ¬ (c < a.1 ∧ a.1 < d) ∧ ¬ (c < a.2 ∧ a.2 < d)

/-- If no endpoint of $A$ lies strictly between $c$ and $d$, the chains of $A\cup\{(c,d)\}$ are
those of $A$. -/
lemma isChainSeq_insert_iff (hgap : NoEndpointBetween A c d) {l : List ℕ} :
    IsChainSeq (insert (c, d) A) l ↔ IsChainSeq A l := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun j hj ↦ ?_⟩, fun h ↦ h.mono (subset_insert _ _)⟩
  refine (mem_insert.1 (h.getElem_mem j hj)).resolve_left fun he ↦ ?_
  obtain ⟨hc, hd⟩ := Prod.mk.inj he
  have h1 := h.lt (i := j) (j := j + 1) (by lia) (by lia)
  have h2 := h.lt (i := j + 1) (j := j + 2) (by lia) hj
  have hv := mem_verts_of_isChainSeq h (List.getElem_mem (show j + 1 < l.length by lia))
  simp only [verts, mem_union, mem_image] at hv
  rcases hv with ⟨a, ha, he'⟩ | ⟨a, ha, he'⟩ <;> rcases mem_insert.1 ha with rfl | ha
  · dsimp only at he'; lia
  · exact (hgap a ha).1 ⟨by lia, by lia⟩
  · dsimp only at he'; lia
  · exact (hgap a ha).2 ⟨by lia, by lia⟩

/-- If no endpoint of $A$ lies strictly between $c$ and $d$, the maximal chains of
$A\cup\{(c,d)\}$ are those of $A$. -/
lemma isMaxChain_insert_iff (hgap : NoEndpointBetween A c d) {l : List ℕ} :
    IsMaxChain (insert (c, d) A) l ↔ IsMaxChain A l := by
  unfold IsMaxChain
  simp only [isChainSeq_insert_iff hgap]

/-- If no endpoint of $A$ lies strictly between $c$ and $d$, then $m(A\cup\{(c,d)\})=m(A)$. -/
lemma m_insert (hgap : NoEndpointBetween A c d) : m (insert (c, d) A) = m A := by
  unfold m; simp only [isMaxChain_insert_iff hgap]

/-- If no endpoint of $A$ lies strictly between $c$ and $d$, then
$m_{\mathrm{odd}}(A\cup\{(c,d)\})=m_{\mathrm{odd}}(A)$. -/
lemma mOdd_insert (hgap : NoEndpointBetween A c d) : mOdd (insert (c, d) A) = mOdd A := by
  unfold mOdd; simp only [isMaxChain_insert_iff hgap]

/-- If no endpoint of $A$ lies strictly between $c$ and $d$, and $A\cup\{(c,d)\}$ is $3$-crossing,
then $A$ is $3$-crossing. -/
lemma isThreeCrossing_insert (hgap : NoEndpointBetween A c d)
    (h : IsThreeCrossing (insert (c, d) A)) : IsThreeCrossing A := by
  obtain ⟨a, ha, b, hb, e, he, h1, h2, h3, h4, h5⟩ := h
  -- an arc equal to `(c, d)` would contain an endpoint of another arc strictly inside
  have key : NoEndpointBetween (insert (c, d) A) c d := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp
    · exact hgap x hx
  refine ⟨a, (mem_insert.1 ha).resolve_left ?_, b, (mem_insert.1 hb).resolve_left ?_,
    e, (mem_insert.1 he).resolve_left ?_, h1, h2, h3, h4, h5⟩ <;> rintro rfl
  · exact (key b hb).1 ⟨h1, h3.trans' h2⟩
  · exact (key e he).1 ⟨h2, by lia⟩
  · exact (key b hb).2 ⟨by lia, h5⟩

end AddArc

/-! ### Merging two parts -/

/-- Merge the distinct parts $Z$ and $Y$ of $\Lambda$: the set partition with parts $Z\cup Y$ and
the other parts of $\Lambda$. -/
def mergeParts (Λ : Finpartition S) {Y Z : Finset ℕ} (hY : Y ∈ Λ.parts) (hZ : Z ∈ Λ.parts)
    (hYZ : Y ≠ Z) : Finpartition S where
  parts := insert (Z ∪ Y) ((Λ.parts.erase Z).erase Y)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro P hP Q hQ hPQ
    simp only [coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_sdiff, mem_coe,
      Set.mem_singleton_iff] at hP hQ
    have dis := fun {U V} (hU : U ∈ Λ.parts) (hV : V ∈ Λ.parts) (h : U ≠ V) ↦
      (Λ.disjoint hU hV h : Disjoint U V)
    rcases hP with rfl | ⟨⟨hP, hPZ⟩, hPY⟩ <;> rcases hQ with rfl | ⟨⟨hQ, hQZ⟩, hQY⟩
    · exact absurd rfl hPQ
    · exact disjoint_union_left.2 ⟨(dis hQ hZ hQZ).symm, (dis hQ hY hQY).symm⟩
    · exact disjoint_union_right.2 ⟨dis hP hZ hPZ, dis hP hY hPY⟩
    · exact dis hP hQ hPQ
  sup_parts := by
    refine Eq.trans ?_ Λ.sup_parts
    ext x
    simp only [mem_sup, mem_insert, mem_erase, id]
    constructor
    · rintro ⟨P, (rfl | ⟨-, -, hP⟩), hx⟩
      · rcases mem_union.1 hx with hx | hx
        · exact ⟨Z, hZ, hx⟩
        · exact ⟨Y, hY, hx⟩
      · exact ⟨P, hP, hx⟩
    · rintro ⟨P, hP, hx⟩
      by_cases hPZ : P = Z
      · subst hPZ; exact ⟨_, Or.inl rfl, mem_union.2 (Or.inl hx)⟩
      by_cases hPY : P = Y
      · subst hPY; exact ⟨_, Or.inl rfl, mem_union.2 (Or.inr hx)⟩
      exact ⟨P, Or.inr ⟨hPY, hPZ, hP⟩, hx⟩
  bot_notMem := by
    simp only [mem_insert, mem_erase, not_or, not_and]
    exact ⟨fun h ↦ (Λ.nonempty_of_mem_parts hZ).ne_empty (le_bot_iff.1 (h ▸ subset_union_left)),
      fun _ _ h ↦ Λ.bot_notMem h⟩

/-- Merging $Z$ (with $\max Z=c$) and $Y$ (with $\min Y=d>c$) adds exactly the arc $(c,d)$:
$\mathsf{Arc}$ of the merged set partition is $\mathsf{Arc}(\Lambda)\cup\{(c,d)\}$. -/
lemma Arc_mergeParts (Λ : Finpartition S) {Y Z : Finset ℕ} (hY : Y ∈ Λ.parts)
    (hZ : Z ∈ Λ.parts) (hYZ : Y ≠ Z) {c d : ℕ} (hc : c ∈ Z) (hd : d ∈ Y)
    (hcmax : ∀ z ∈ Z, z ≤ c) (hdmin : ∀ y ∈ Y, d ≤ y) (hcd : c < d) :
    Arc (mergeParts Λ hY hZ hYZ) = insert (c, d) (Arc Λ) := by
  -- the arcs of `Z ∪ Y`
  have hU : arcsIn (Z ∪ Y) = insert (c, d) (arcsIn Z ∪ arcsIn Y) := by
    ext ⟨u, v⟩
    simp only [mem_arcsIn, mem_insert, mem_union, Prod.mk.injEq]
    constructor
    · rintro ⟨hu | hu, hv | hv, huv, hb⟩
      · exact Or.inr (Or.inl ⟨hu, hv, huv, fun x hx ↦ hb x (Or.inl hx)⟩)
      · have := hcmax u hu
        have := hdmin v hv
        refine Or.inl ⟨?_, ?_⟩ <;> by_contra hne
        · exact hb c (Or.inl hc) ⟨by lia, by lia⟩
        · exact hb d (Or.inr hd) ⟨by lia, by lia⟩
      · linarith [hcmax v hv, hdmin u hu]
      · exact Or.inr (Or.inr ⟨hu, hv, huv, fun x hx ↦ hb x (Or.inr hx)⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨hu, hv, huv, hb⟩ | ⟨hu, hv, huv, hb⟩)
      · refine ⟨Or.inl hc, Or.inr hd, hcd, ?_⟩
        rintro x (hx | hx) ⟨h1, h2⟩
        · linarith [hcmax x hx]
        · linarith [hdmin x hx]
      · refine ⟨Or.inl hu, Or.inl hv, huv, ?_⟩
        rintro x (hx | hx) hb'
        · exact hb x hx hb'
        · linarith [hdmin x hx, hcmax v hv, hb'.2]
      · refine ⟨Or.inr hu, Or.inr hv, huv, ?_⟩
        rintro x (hx | hx) hb'
        · linarith [hcmax x hx, hdmin u hu, hb'.1]
        · exact hb x hx hb'
  ext a
  simp only [Arc, mergeParts, mem_arcsOf, mem_insert, mem_erase]
  constructor
  · rintro ⟨P, (rfl | ⟨-, -, hP⟩), ha⟩
    · obtain rfl | ha | ha : a = (c, d) ∨ a ∈ arcsIn Z ∨ a ∈ arcsIn Y := by simpa [hU] using ha
      exacts [Or.inl rfl, Or.inr ⟨Z, hZ, ha⟩, Or.inr ⟨Y, hY, ha⟩]
    · exact Or.inr ⟨P, hP, ha⟩
  · rintro (rfl | ⟨P, hP, ha⟩)
    · exact ⟨_, Or.inl rfl, hU ▸ mem_insert_self _ _⟩
    by_cases hPZ : P = Z
    · exact ⟨_, Or.inl rfl, hU ▸ mem_insert_of_mem (mem_union_left _ (hPZ ▸ ha))⟩
    by_cases hPY : P = Y
    · exact ⟨_, Or.inl rfl, hU ▸ mem_insert_of_mem (mem_union_right _ (hPY ▸ ha))⟩
    exact ⟨P, Or.inr ⟨hPY, hPZ, hP⟩, ha⟩

/-- **Adding the arc $(c,d)$.** In an extremal set partition $\Lambda$ of $S$ (`IsExtremalS`) there
are no distinct parts $Z,Y$ with $\max Z=c<d=\min Y$ such that no element of $S$ lies strictly
between $c$ and $d$. -/
theorem merge_contra {Λ : Finpartition S} (h : IsExtremalS Λ) {Y Z : Finset ℕ}
    (hY : Y ∈ Λ.parts) (hZ : Z ∈ Λ.parts) (hYZ : Y ≠ Z) {c d : ℕ} (hc : c ∈ Z) (hd : d ∈ Y)
    (hcmax : ∀ z ∈ Z, z ≤ c) (hdmin : ∀ y ∈ Y, d ≤ y) (hcd : c < d)
    (hgap : ∀ x ∈ S, ¬ (c < x ∧ x < d)) : False := by
  have hA := Arc_mergeParts Λ hY hZ hYZ hc hd hcmax hdmin hcd
  have hg : NoEndpointBetween (Arc Λ) c d := by
    intro a ha
    obtain ⟨P, hP, haP⟩ := Arc_part Λ ha
    obtain ⟨h1, h2, -⟩ := mem_arcsIn.1 haP
    exact ⟨hgap _ (Λ.le hP h1), hgap _ (Λ.le hP h2)⟩
  have hnot : (c, d) ∉ Arc Λ := fun hm ↦ by
    obtain ⟨P, hP, hcP⟩ := Arc_part Λ hm
    obtain ⟨h1, h2, -⟩ := mem_arcsIn.1 hcP
    exact hYZ ((part_eq_of_mem_of_mem hP hY h2 hd).symm.trans (part_eq_of_mem_of_mem hP hZ h1 hc))
  have hub := upper_bound (mergeParts Λ hY hZ hYZ) fun h3 ↦
    h.1 (isThreeCrossing_insert hg (hA ▸ h3))
  rw [hA, card_insert_of_notMem hnot, m_insert hg] at hub
  lia [h.arc_add_m]

end NCMax

end
