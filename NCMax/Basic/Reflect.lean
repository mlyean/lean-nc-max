module

public import NCMax.Section4

/-!
# Reflection

The paper often argues "by symmetry", meaning the reflection $i\mapsto n+1-i$ of $[n]$. Here
this is the reflection $x\mapsto N-x$ of a ground set $S\subseteq\{0,\dots,N\}$. For a set $X$
let $X^R=\{N-x\mid x\in X\}$, and for a set partition $\Lambda$ of $S$ let
$\Lambda^R=\{X^R\mid X\in\Lambda\}$, a set partition of $S^R$. The arcs of $\Lambda^R$ are the
reflected arcs $(N-j,N-i)$, $(i,j)\in\mathsf{Arc}(\Lambda)$. Reflection reverses chains, so it
preserves $3$-noncrossingness, $m$, $m_{\mathrm{odd}}$ and hence extremality, and it reverses
types: $\mathsf{type}(X^R,Y^R)$ is $\mathsf{type}(X,Y)$ reversed.

## Main definitions

* `reflSet`, `reflArc`, `reflList`: reflection of sets, arcs and lists.
* `Finpartition.reflect`: the reflected set partition $\Lambda^R$.

## Main statements

* `Arc_reflect`: $\mathsf{Arc}(\Lambda^R)$ is the set of reflected arcs of $\Lambda$.
* `isThreeCrossing_image`, `m_image_reflArc`, `mOdd_image_reflArc`: reflection preserves
  $3$-crossings, $m$ and $m_{\mathrm{odd}}$.
* `isExtremalS_reflect_iff`: $\Lambda^R$ is extremal iff $\Lambda$ is.
* `pairType_reflSet`: for $X,Y\subseteq\{0,\dots,N\}$, $\mathsf{type}(X^R,Y^R)$ is the reverse of
  $\mathsf{type}(X,Y)$.
* `mPair_reflect`, `slack_reflect`, `ellEven_reflect`: reflection preserves $m(X,Y)$,
  $s(X,Y)$ and $\ell_{\mathrm{even}}$.

## Implementation notes

The steps of the paper argued "by symmetry" are proved by applying a result to $\Lambda^R$:
Lemma 5.5 (last arcs), Proposition 5.1 (ii) (the case $j=\max X$) and (iii) (the case
$\lvert Y\rvert=2$), and in Proposition 6.1 the case $l<j-1$ (the reflection of the case
$i<k-1$). For set partitions of $[n]$ one takes $N=n+1$ (`reflectIcc` in `NCMax.Section6`).
-/

@[expose] public section

namespace NCMax

open Finset

variable (N : ℕ)

/-- The reflection $X^R=\{N-x\mid x\in X\}$ of a finite set $X$. -/
def reflSet (X : Finset ℕ) : Finset ℕ := X.image (N - ·)

/-- The reflection $(N-j,N-i)$ of an arc $(i,j)$. -/
def reflArc (a : ℕ × ℕ) : ℕ × ℕ := (N - a.2, N - a.1)

/-- The reflection of a list: apply $x\mapsto N-x$ and reverse, so that
$[i_0,\dots,i_r]\mapsto[N-i_r,\dots,N-i_0]$. -/
def reflList (l : List ℕ) : List ℕ := (l.map (N - ·)).reverse

variable {N}

/-! ### Sets -/

/-- If $X\subseteq\{0,\dots,N\}$, then $y\in X^R$ iff $y\le N$ and $N-y\in X$. -/
lemma mem_reflSet {X : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N) {y : ℕ} :
    y ∈ reflSet N X ↔ y ≤ N ∧ N - y ∈ X := by
  rw [reflSet, mem_image]
  refine ⟨?_, fun ⟨hy, hy'⟩ ↦ ⟨_, hy', Nat.sub_sub_self hy⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨Nat.sub_le _ _, by rwa [Nat.sub_sub_self (hX x hx)]⟩

/-- $x\in X$ implies $N-x\in X^R$. -/
lemma sub_mem_reflSet {X : Finset ℕ} {x : ℕ} (hx : x ∈ X) : N - x ∈ reflSet N X :=
  mem_image_of_mem _ hx

/-- The elements of $X^R$ are at most $N$. -/
lemma reflSet_le {X : Finset ℕ} : ∀ y ∈ reflSet N X, y ≤ N :=
  forall_mem_image.2 fun _ _ ↦ Nat.sub_le _ _

/-- If $X\subseteq\{0,\dots,N\}$, then $\lvert X^R\rvert=\lvert X\rvert$. -/
lemma card_reflSet {X : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N) : (reflSet N X).card = X.card :=
  card_image_of_injOn fun x hx y hy h ↦ by
    lia [hX x hx, hX y hy]

/-- If $X\subseteq\{0,\dots,N\}$, then $(X^R)^R=X$. -/
lemma reflSet_reflSet {X : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N) : reflSet N (reflSet N X) = X := by
  rw [reflSet, reflSet, image_image]
  exact (image_congr fun x hx ↦ Nat.sub_sub_self (hX x hx)).trans image_id

/-- Reflection is injective on subsets of $\{0,\dots,N\}$. -/
lemma reflSet_injOn {X Y : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N) (hY : ∀ y ∈ Y, y ≤ N)
    (h : reflSet N X = reflSet N Y) : X = Y := by
  rw [← reflSet_reflSet hX, h, reflSet_reflSet hY]

/-- Reflection preserves disjointness of subsets of $\{0,\dots,N\}$. -/
lemma disjoint_reflSet {X Y : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N) (hY : ∀ y ∈ Y, y ≤ N)
    (h : Disjoint X Y) : Disjoint (reflSet N X) (reflSet N Y) :=
  disjoint_left.2 fun _ hzX hzY ↦
    disjoint_left.1 h ((mem_reflSet hX).1 hzX).2 ((mem_reflSet hY).1 hzY).2

/-! ### Arcs -/

/-- Reflecting an arc with endpoints at most $N$ twice gives the arc back. -/
lemma reflArc_reflArc {a : ℕ × ℕ} (h : a.2 ≤ N) (h' : a.1 ≤ N) : reflArc N (reflArc N a) = a :=
  Prod.ext (Nat.sub_sub_self h') (Nat.sub_sub_self h)

/-- If $X\subseteq\{0,\dots,N\}$, the arcs of $X^R$ are the reflections of the arcs of $X$. -/
lemma arcsIn_reflSet {X : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N) :
    arcsIn (reflSet N X) = (arcsIn X).image (reflArc N) := by
  ext ⟨i, j⟩
  simp only [mem_arcsIn, mem_image, reflArc, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hj, hij, hb⟩
    rw [mem_reflSet hX] at hi hj
    refine ⟨(N - j, N - i), ⟨hj.2, hi.2, by lia, fun x hx hlt ↦ hb (N - x) (sub_mem_reflSet hx)
      ?_⟩, by lia, by lia⟩
    obtain ⟨h1, h2⟩ : N - j < x ∧ x < N - i := hlt
    lia [hX x hx]
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab, hbtw⟩, rfl, rfl⟩
    have := hX a ha; have := hX b hb
    refine ⟨sub_mem_reflSet hb, sub_mem_reflSet ha, by lia, fun y hy hlt ↦
      hbtw (N - y) ((mem_reflSet hX).1 hy).2 ?_⟩
    obtain ⟨h1, h2⟩ : N - b < y ∧ y < N - a := hlt
    exact ⟨by lia, by lia⟩

/-! ### Reflected set partitions -/

/-- The reflection $\Lambda^R=\{X^R\mid X\in\Lambda\}$ of a set partition $\Lambda$ of
$S\subseteq\{0,\dots,N\}$; it is a set partition of $S^R$. -/
def _root_.Finpartition.reflect {S : Finset ℕ} (Λ : Finpartition S) (hS : ∀ x ∈ S, x ≤ N) :
    Finpartition (reflSet N S) where
  parts := Λ.parts.image (reflSet N)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [coe_image, Set.mem_image, mem_coe] at hA hB
    obtain ⟨X, hX, rfl⟩ := hA
    obtain ⟨Y, hY, rfl⟩ := hB
    exact disjoint_reflSet (fun x hx ↦ hS x (Λ.le hX hx)) (fun x hx ↦ hS x (Λ.le hY hx))
      (Λ.disjoint hX hY fun h ↦ hAB (h ▸ rfl))
  sup_parts := by
    ext y
    simp only [mem_sup, mem_image, id]
    constructor
    · rintro ⟨_, ⟨X, hX, rfl⟩, hy⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact mem_image_of_mem _ (Λ.le hX hx)
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨X, hX, hxX⟩ := Λ.exists_mem hx
      exact ⟨_, ⟨X, hX, rfl⟩, mem_image_of_mem _ hxX⟩
  bot_notMem := by
    simp only [mem_image, not_exists, not_and]
    intro X hX h
    exact ((Λ.nonempty_of_mem_parts hX).image (N - ·)).ne_empty h

variable {S : Finset ℕ} (Λ : Finpartition S) (hS : ∀ x ∈ S, x ≤ N)
include hS

/-- The elements of every part of $\Lambda$ are at most $N$. -/
lemma parts_le {X : Finset ℕ} (hX : X ∈ Λ.parts) : ∀ x ∈ X, x ≤ N :=
  fun x hx ↦ hS x (Λ.le hX hx)

/-- The parts of $\Lambda^R$ are the reflections $X^R$ of the parts $X$ of $\Lambda$. -/
lemma reflect_parts : (Λ.reflect hS).parts = Λ.parts.image (reflSet N) := rfl

/-- $X\in\Lambda$ implies $X^R\in\Lambda^R$. -/
lemma reflSet_mem_reflect {X : Finset ℕ} (hX : X ∈ Λ.parts) :
    reflSet N X ∈ (Λ.reflect hS).parts := mem_image_of_mem _ hX

/-- The arcs of $\Lambda^R$ are the reflections $(N-j,N-i)$ of the arcs $(i,j)$ of $\Lambda$. -/
lemma Arc_reflect : Arc (Λ.reflect hS) = (Arc Λ).image (reflArc N) := by
  rw [Arc, Arc, arcsOf_eq_biUnion, arcsOf_eq_biUnion, reflect_parts, image_biUnion, biUnion_image]
  exact biUnion_congr rfl fun X hX ↦ arcsIn_reflSet (parts_le Λ hS hX)

/-- The ground set of $\Lambda^R$ has $\lvert S\rvert$ elements. -/
lemma card_reflect_ground : (reflSet N S).card = S.card := card_reflSet hS

/-- The endpoints of the arcs of $\Lambda$ are at most $N$. -/
lemma Arc_le {a : ℕ × ℕ} (ha : a ∈ Arc Λ) : a.1 ≤ N ∧ a.2 ≤ N := by
  obtain ⟨X, hX, haX⟩ := mem_arcsOf.1 ha
  exact ⟨parts_le Λ hS hX _ (mem_arcsIn.1 haX).1, parts_le Λ hS hX _ (mem_arcsIn.1 haX).2.1⟩

/-! ### Invariance of the statistics -/

omit hS in
/-- For a set $A$ of arcs with endpoints at most $N$, the reflected arcs are $3$-crossing iff $A$
is. -/
lemma isThreeCrossing_image {A : Finset (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 ≤ N ∧ a.2 ≤ N) :
    IsThreeCrossing (A.image (reflArc N)) ↔ IsThreeCrossing A := by
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', h1, h2, h3, h4, h5⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
    simp only [reflArc] at h1 h2 h3 h4 h5
    exact ⟨c, hc, b, hb, a, ha, by lia [hA a ha, hA b hb, hA c hc]⟩
  · rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4, h5⟩
    refine ⟨_, mem_image_of_mem _ hc, _, mem_image_of_mem _ hb, _, mem_image_of_mem _ ha,
      ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [reflArc] <;> lia [hA a ha, hA b hb, hA c hc]

omit hS in
/-- Reflection preserves the length of a list. -/
lemma length_reflList (l : List ℕ) : (reflList N l).length = l.length := by simp [reflList]

omit hS in
/-- Entry $i$ of the reflection of $l=[l_0,\dots,l_{r}]$ is $N-l_{r-i}$. -/
lemma reflList_getElem (l : List ℕ) (i : ℕ) (hi : i < (reflList N l).length) :
    (reflList N l)[i] = N - l[l.length - 1 - i]'(by simp [reflList] at hi; lia) := by
  simp [reflList, List.getElem_reverse]

omit hS in
/-- Reflecting a list with entries at most $N$ twice gives the list back. -/
lemma reflList_reflList {l : List ℕ} (hl : ∀ x ∈ l, x ≤ N) : reflList N (reflList N l) = l := by
  rw [reflList, reflList, List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left fun x hx ↦ Nat.sub_sub_self (hl x hx)).trans (List.map_id l)

omit hS in
/-- Reflection turns an extension on the left into an extension on the right. -/
lemma reflList_cons (x : ℕ) (l : List ℕ) : reflList N (x :: l) = reflList N l ++ [N - x] := by
  simp [reflList]

omit hS in
/-- Reflection turns an extension on the right into an extension on the left. -/
lemma reflList_append_singleton (x : ℕ) (l : List ℕ) :
    reflList N (l ++ [x]) = (N - x) :: reflList N l := by
  simp [reflList]

omit hS in
/-- If the arcs of $A$ have endpoints at most $N$, so do the entries of every chain of $A$. -/
lemma IsChainSeq.le {A : Finset (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 ≤ N ∧ a.2 ≤ N) {l : List ℕ}
    (h : IsChainSeq A l) : ∀ x ∈ l, x ≤ N := fun x hx ↦ by
  have := mem_verts_of_isChainSeq h hx
  simp only [verts, mem_union, mem_image] at this
  obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := this
  exacts [(hA a ha).1, (hA a ha).2]

omit hS in
/-- The reflection $[N-i_{k+2},\dots,N-i_0]$ of a chain $[i_0,\dots,i_{k+2}]$ of $A$ is a chain of
the reflected arcs (if the arcs of $A$ have endpoints at most $N$). -/
lemma IsChainSeq.reflect {A : Finset (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 ≤ N ∧ a.2 ≤ N) {l : List ℕ}
    (h : IsChainSeq A l) : IsChainSeq (A.image (reflArc N)) (reflList N l) := by
  refine ⟨h.1.trans_eq (length_reflList l).symm,
    List.pairwise_iff_getElem.2 fun i j hi hj hij ↦ ?_, fun j hj ↦ ?_⟩
  · rw [reflList_getElem, reflList_getElem]
    rw [length_reflList] at hi hj
    lia [h.lt (i := l.length - 1 - j) (j := l.length - 1 - i) (by lia) (by lia),
      h.le hA _ (List.getElem_mem (show l.length - 1 - i < l.length by lia))]
  · rw [length_reflList] at hj
    rw [reflList_getElem, reflList_getElem]
    refine mem_image.2 ⟨_, h.getElem_mem (l.length - 1 - (j + 2)) (by lia), ?_⟩
    simp only [reflArc, show l.length - 1 - (j + 2) + 2 = l.length - 1 - j by lia]

omit hS in
/-- Reflecting a set of arcs with endpoints at most $N$ twice gives it back. -/
lemma image_reflArc_image {A : Finset (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 ≤ N ∧ a.2 ≤ N) :
    (A.image (reflArc N)).image (reflArc N) = A := by
  rw [image_image]
  exact (image_congr fun a ha ↦ reflArc_reflArc (hA a ha).2 (hA a ha).1).trans image_id

omit hS in
/-- Reflected arcs have endpoints at most $N$. -/
lemma image_reflArc_le {A : Finset (ℕ × ℕ)} :
    ∀ a ∈ A.image (reflArc N), a.1 ≤ N ∧ a.2 ≤ N :=
  forall_mem_image.2 fun _ _ ↦ ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩

omit hS in
/-- A list with entries at most $N$ is a chain of $A$ iff its reflection is a chain of the
reflected arcs. -/
lemma isChainSeq_reflect_iff {A : Finset (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 ≤ N ∧ a.2 ≤ N)
    {l : List ℕ} (hl : ∀ x ∈ l, x ≤ N) :
    IsChainSeq (A.image (reflArc N)) (reflList N l) ↔ IsChainSeq A l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reflect hA⟩
  have := h.reflect image_reflArc_le
  rwa [image_reflArc_image hA, reflList_reflList hl] at this

omit hS in
/-- The reflection of a maximal chain of $A$ is a maximal chain of the reflected arcs. -/
lemma isMaxChain_reflect {A : Finset (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 ≤ N ∧ a.2 ≤ N) {l : List ℕ}
    (h : IsMaxChain A l) : IsMaxChain (A.image (reflArc N)) (reflList N l) := by
  have hle := h.1.le hA
  refine ⟨h.1.reflect hA, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hc := hx.reflect image_reflArc_le
    rw [image_reflArc_image hA, reflList_cons, reflList_reflList hle] at hc
    exact h.2.2 _ hc
  · have hc := hx.reflect image_reflArc_le
    rw [image_reflArc_image hA, reflList_append_singleton, reflList_reflList hle] at hc
    exact h.2.1 _ hc

omit hS in
/-- Reflection is a length-preserving bijection between the maximal chains of $A$ and those of the
reflected arcs. Hence, for any property $Q$ of the length, the numbers of maximal chains whose
length satisfies $Q$ agree; in particular reflection preserves $m$ and $m_{\mathrm{odd}}$. -/
lemma ncard_maxChain_reflect {A : Finset (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 ≤ N ∧ a.2 ≤ N)
    (Q : ℕ → Prop) :
    {l : List ℕ | IsMaxChain (A.image (reflArc N)) l ∧ Q (chainLength l)}.ncard =
      {l : List ℕ | IsMaxChain A l ∧ Q (chainLength l)}.ncard := by
  symm
  apply Set.ncard_congr fun l _ ↦ reflList N l
  · rintro l ⟨hl, hq⟩
    exact ⟨isMaxChain_reflect hA hl, by rwa [chainLength, length_reflList]⟩
  · rintro l l' ⟨hl, -⟩ ⟨hl', -⟩ h
    rw [← reflList_reflList (hl.1.le hA), h, reflList_reflList (hl'.1.le hA)]
  · rintro l ⟨hl, hq⟩
    have hle := hl.1.le image_reflArc_le
    refine ⟨reflList N l, ⟨?_, by rwa [chainLength, length_reflList]⟩, reflList_reflList hle⟩
    exact image_reflArc_image hA ▸ isMaxChain_reflect image_reflArc_le hl

omit hS in
/-- Reflection preserves $m$: for arcs with endpoints at most $N$, $m$ of the reflected arcs is
$m(A)$. -/
lemma m_image_reflArc {A : Finset (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 ≤ N ∧ a.2 ≤ N) :
    m (A.image (reflArc N)) = m A := by
  simpa [m] using ncard_maxChain_reflect hA fun _ ↦ True

omit hS in
/-- Reflection preserves $m_{\mathrm{odd}}$: for arcs with endpoints at most $N$,
$m_{\mathrm{odd}}$ of the reflected arcs is $m_{\mathrm{odd}}(A)$. -/
lemma mOdd_image_reflArc {A : Finset (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 ≤ N ∧ a.2 ≤ N) :
    mOdd (A.image (reflArc N)) = mOdd A :=
  ncard_maxChain_reflect hA Odd

/-- $\Lambda^R$ is extremal iff $\Lambda$ is (`IsExtremalS`: $3$-noncrossing with
$\lvert\mathsf{Arc}\rvert+m_{\mathrm{odd}}=\nu(\lvert S\rvert)$). -/
lemma isExtremalS_reflect_iff : IsExtremalS (Λ.reflect hS) ↔ IsExtremalS Λ := by
  have hA : ∀ a ∈ Arc Λ, a.1 ≤ N ∧ a.2 ≤ N := fun _ ↦ Arc_le Λ hS
  unfold IsExtremalS IsThreeNoncrossing
  rw [Arc_reflect, isThreeCrossing_image hA, mOdd_image_reflArc hA, card_reflect_ground hS,
    card_image_of_injOn fun a ha b hb h ↦ ?_]
  rw [← reflArc_reflArc (hA a ha).2 (hA a ha).1, h, reflArc_reflArc (hA b hb).2 (hA b hb).1]

/-! ### Two parts under reflection -/

omit hS in
/-- Run $b$ of a word starting with the color of run $a$ has the color of run $a+b$. -/
lemma runColor_add (c : Bool) (a b : ℕ) : runColor (runColor c a) b = runColor c (a + b) := by
  unfold runColor
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb, Nat.add_mod]

omit hS in
/-- Reversing `expand c ρ` gives `expand c' ρ.reverse`, where $c'$ is the color of the last
run. -/
lemma reverse_expand (c : Bool) (ρ : List ℕ) :
    (expand c ρ).reverse = expand (runColor c (ρ.length - 1)) ρ.reverse := by
  induction ρ generalizing c with
  | nil => simp [expand]
  | cons r ρ ih =>
    simp only [expand, List.reverse_append, List.reverse_replicate, List.reverse_cons,
      List.length_cons, Nat.add_sub_cancel]
    rcases eq_or_ne ρ [] with rfl | hρ
    · simp [expand, runColor]
    · rw [ih, runColor_succ, Nat.sub_add_cancel (List.length_pos_of_ne_nil hρ), expand_append,
        List.length_reverse, runColor_add, ← two_mul]
      simp [expand, runColor]

omit hS in
/-- The run lengths of the reversed word are the reversed run lengths. -/
lemma runs_reverse (w : List Bool) : runs w.reverse = (runs w).reverse := by
  conv_lhs => rw [eq_expand_runs w, reverse_expand]
  exact runs_expand _ fun r hr ↦ runs_pos w r (List.mem_reverse.1 hr)

omit hS in
/-- The reflection of a strictly increasing list with entries at most $N$ is strictly
increasing. -/
lemma reflList_pairwise {l : List ℕ} (hl : l.Pairwise (· < ·)) (hle : ∀ x ∈ l, x ≤ N) :
    (reflList N l).Pairwise (· < ·) := by
  rw [reflList, List.pairwise_reverse, List.pairwise_map]
  exact hl.imp_of_mem fun {a b} ha hb hab ↦ by lia [hle a ha, hle b hb]

omit hS in
/-- The increasing enumeration of $W^R$ is the reflection of the increasing enumeration of $W$. -/
lemma sort_reflSet {W : Finset ℕ} (hW : ∀ x ∈ W, x ≤ N) :
    (reflSet N W).sort = reflList N W.sort := by
  apply List.SortedLT.eq_of_mem_iff (sortedLT_sort _)
  · exact (reflList_pairwise (sortedLT_sort W).pairwise
      fun x hx ↦ hW x ((mem_sort _).1 hx)).sortedLT
  · simp [reflSet, reflList]

omit hS in
/-- $(X\cup Y)^R=X^R\cup Y^R$. -/
lemma reflSet_union (X Y : Finset ℕ) : reflSet N (X ∪ Y) = reflSet N X ∪ reflSet N Y :=
  image_union _ _

omit hS in
/-- The color word of $\{X^R,Y^R\}$ is the reverse of the color word of $\{X,Y\}$. -/
lemma pairWord_reflSet {X Y : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N) (hY : ∀ y ∈ Y, y ≤ N) :
    pairWord (reflSet N X) (reflSet N Y) = (pairWord X Y).reverse := by
  have hW : ∀ x ∈ X ∪ Y, x ≤ N := fun x hx ↦ (mem_union.1 hx).elim (hX x) (hY x)
  unfold pairWord pairList
  rw [← reflSet_union, sort_reflSet hW, reflList, List.map_reverse, List.map_map]
  refine congrArg _ (List.map_congr_left fun x hx ↦ ?_)
  simp only [Function.comp_apply, mem_reflSet hX, Nat.sub_sub_self (hW x ((mem_sort _).1 hx)),
    Nat.sub_le, true_and]

omit hS in
/-- $\mathsf{type}(X^R,Y^R)$ is the reverse of $\mathsf{type}(X,Y)$: if
$\mathsf{type}(X,Y)=(\rho_1,\dots,\rho_k)$ then $\mathsf{type}(X^R,Y^R)=(\rho_k,\dots,\rho_1)$. -/
lemma pairType_reflSet {X Y : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N) (hY : ∀ y ∈ Y, y ≤ N) :
    pairType (reflSet N X) (reflSet N Y) = (pairType X Y).reverse := by
  rw [pairType, pairWord_reflSet hX hY, runs_reverse, pairType]

omit hS in
/-- The arcs of $\{X^R,Y^R\}$ are the reflected arcs of $\{X,Y\}$. -/
lemma pairArcs_reflSet {X Y : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N) (hY : ∀ y ∈ Y, y ≤ N) :
    pairArcs (reflSet N X) (reflSet N Y) = (pairArcs X Y).image (reflArc N) := by
  rw [pairArcs, pairArcs, arcsIn_reflSet hX, arcsIn_reflSet hY, image_union]

/-- For distinct parts $X,Y\in\Lambda$, $m(X^R,Y^R)$ computed in $\Lambda^R$ equals $m(X,Y)$. -/
lemma mPair_reflect {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) :
    mPair (Λ.reflect hS) (reflSet N X) (reflSet N Y) = mPair Λ X Y := by
  have hXN := parts_le Λ hS hX
  have hYN := parts_le Λ hS hY
  rw [mPair_eq_m_pairArcs _ (reflSet_mem_reflect Λ hS hX) (reflSet_mem_reflect Λ hS hY)
    fun h ↦ hXY (reflSet_injOn hXN hYN h), mPair_eq_m_pairArcs Λ hX hY hXY,
    pairArcs_reflSet hXN hYN, m_image_reflArc]
  exact fun a ha ↦ ⟨(mem_pairArcs_fst_mem ha).elim (hXN _) (hYN _),
    (mem_pairArcs_snd_mem ha).elim (hXN _) (hYN _)⟩

/-- For distinct parts $X,Y\in\Lambda$, $s(X^R,Y^R)$ computed in $\Lambda^R$ equals $s(X,Y)$. -/
lemma slack_reflect {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) :
    slack (Λ.reflect hS) (reflSet N X) (reflSet N Y) = slack Λ X Y := by
  unfold slack
  rw [mPair_reflect Λ hS hX hY hXY, card_reflSet (parts_le Λ hS hX),
    card_reflSet (parts_le Λ hS hY)]

/-- Every part of $\Lambda^R$ is $X^R$ for some part $X$ of $\Lambda$. -/
lemma mem_reflect_parts {Z : Finset ℕ} (hZ : Z ∈ (Λ.reflect hS).parts) :
    ∃ X ∈ Λ.parts, Z = reflSet N X := by
  obtain ⟨X, hX, rfl⟩ := mem_image.1 hZ
  exact ⟨X, hX, rfl⟩

/-- $\ell_{\mathrm{even}}(\Lambda^R)=\ell_{\mathrm{even}}(\Lambda)$. -/
lemma ellEven_reflect : ellEven (Λ.reflect hS) = ellEven Λ := by
  unfold ellEven evenParts
  rw [reflect_parts, filter_image, card_image_of_injOn fun X hX Y hY ↦
    reflSet_injOn (parts_le Λ hS (mem_filter.1 hX).1) (parts_le Λ hS (mem_filter.1 hY).1)]
  exact congrArg card (filter_congr fun X hX ↦ by simp only [card_reflSet (parts_le Λ hS hX)])

end NCMax

end
