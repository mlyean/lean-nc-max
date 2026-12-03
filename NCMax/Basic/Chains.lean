module

public import NCMax.Basic.Arcs
public import NCMax.Computable

/-!
# Maximal chains and the crossing graph

For an arc system $A$, let $G=(V,E)$ be the graph of the proof of Lemma 2.2:
* $V=\mathsf{Cr}(A)$, the set of starting points $(i,k)$ of the crossings $((i,j),(k,l))$ of $A$,
  i.e. $(i,j),(k,l)\in A$ with $i<k<j<l$;
* $E$, the set of pairs $\{(i_0,i_1),(i_1,i_2)\}$ such that $i_0<i_1<i_2<i_3<i_4$ is a
  $2$-chain for some $i_3,i_4$.

The paper asserts that $m(A)$ is the number of connected components of $G$ and that $G$ is a
forest, so that $m(A)=\lvert V\rvert-\lvert E\rvert$. Here this is proved, for every arc system
$A$, in the form $m(A)+\lvert E\rvert=\lvert V\rvert$.

## Main definitions

* `crossings`, `Cr`: the crossings of $A$ and their starting points $\mathsf{Cr}(A)$.
* `crEdges`: the edges $E$ of $G$, directed from $(i_0,i_1)$ to $(i_1,i_2)$.
* `HasInEdge`, `startVertex`: vertices with an incoming edge, and the starting vertex
  $(i_0,i_1)$ of a chain.

## Main statements

* `m_add_card_crEdges`: $m(A)+\lvert E\rvert=\lvert V\rvert$ for an arc system $A$.
* `mOdd_le_m`: $m_{\mathrm{odd}}(A)\le m(A)$.

## Implementation notes

This fills in the claim "$G$ is a forest" of the proof of Lemma 2.2. Orient each edge
$\{(i_0,i_1),(i_1,i_2)\}$ from $(i_0,i_1)$ to $(i_1,i_2)$. In an arc system each vertex has at
most one incoming edge (`crEdges_inj`), so $\lvert E\rvert$ is the number of vertices with an
incoming edge. The map $l\mapsto(l_0,l_1)$, sending a chain $l=[l_0,l_1,\dots]$ to its starting
vertex, is a bijection from maximal chains to the vertices without incoming edge. Hence
$m(A)=\lvert V\rvert-\lvert E\rvert$.
-/

@[expose] public section

namespace NCMax

open Finset

variable (A : Finset (ℕ × ℕ))

/-- The crossings of $A$: the pairs of arcs $((i,j),(k,l))$ of $A$ with $i<k<j<l$. -/
def crossings : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (A ×ˢ A).filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2

/-- $\mathsf{Cr}(A)$: the starting points $(i,k)$ of the crossings $((i,j),(k,l))$ of $A$. -/
def Cr : Finset (ℕ × ℕ) := (crossings A).image fun p ↦ (p.1.1, p.2.1)

open Classical in
/-- The edges $E$ of the graph $G$ in the proof of Lemma 2.2, directed: the pairs
$((i_0,i_1),(i_1,i_2))$ of elements of $\mathsf{Cr}(A)$ such that $i_0<i_1<i_2<i_3<i_4$ is a
$2$-chain for some $i_3,i_4$. -/
noncomputable def crEdges : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Cr A ×ˢ Cr A).filter fun p ↦
    p.1.2 = p.2.1 ∧ ∃ i₃ i₄, IsChainSeq A [p.1.1, p.1.2, p.2.2, i₃, i₄]

variable {A}

lemma mem_crossings {p : (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ crossings A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2 := by
  simp [crossings, and_assoc]

/-- $(i,k)\in\mathsf{Cr}(A)$ iff there are $j,l$ with $(i,j),(k,l)\in A$ and $i<k<j<l$. -/
lemma mem_Cr {v : ℕ × ℕ} :
    v ∈ Cr A ↔ ∃ j l, (v.1, j) ∈ A ∧ (v.2, l) ∈ A ∧ v.1 < v.2 ∧ v.2 < j ∧ j < l := by
  refine ⟨fun h ↦ ?_, fun ⟨j, l, h⟩ ↦ mem_image.2 ⟨((v.1, j), (v.2, l)), mem_crossings.2 h, rfl⟩⟩
  obtain ⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, hp, rfl⟩ := mem_image.1 h
  exact ⟨j, l, mem_crossings.1 hp⟩

/-! ### Chains: elementary facts -/

/-- In a chain $l=[i_0,i_1,\dots]$ of $A$, $(i_j,i_{j+2})\in A$. -/
lemma IsChainSeq.getElem_mem {l : List ℕ} (h : IsChainSeq A l) (j : ℕ) (hj : j + 2 < l.length) :
    (l[j], l[j + 2]) ∈ A := h.2.2 j hj

/-- The entries of a chain are strictly increasing: $i<j$ implies $l_i<l_j$. -/
lemma IsChainSeq.lt {l : List ℕ} (h : IsChainSeq A l) {i j : ℕ} (hij : i < j)
    (hj : j < l.length) : l[i] < l[j] :=
  List.pairwise_iff_getElem.1 h.2.1 i j (by lia) hj hij

lemma IsChainSeq.length_ge {l : List ℕ} (h : IsChainSeq A l) : 4 ≤ l.length := h.1

/-- In an arc system, a chain is determined by its first two entries: if two chains $l,l'$ have
$l_0=l'_0$ and $l_1=l'_1$, then $l_j=l'_j$ for every $j$ less than both lengths. -/
lemma IsChainSeq.getElem_eq_of_two (hA : IsArcSystem A) {l l' : List ℕ} (h : IsChainSeq A l)
    (h' : IsChainSeq A l') (h0 : l[0]'(by lia [h.1]) = l'[0]'(by lia [h'.1]))
    (h1 : l[1]'(by lia [h.1]) = l'[1]'(by lia [h'.1])) :
    ∀ (j : ℕ) (hj : j < l.length) (hj' : j < l'.length), l[j] = l'[j] := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => exact fun _ _ ↦ h0
  | one => exact fun _ _ ↦ h1
  | more j ih _ =>
    exact fun hj hj' ↦ (Prod.mk.inj (hA.left_inj _ (h.getElem_mem j hj) _ (h'.getElem_mem j hj')
      (ih (by lia) (by lia)))).2

/-- A prefix of length at least $4$ of a chain is a chain. -/
lemma IsChainSeq.take {l : List ℕ} (h : IsChainSeq A l) {k : ℕ} (hk : 4 ≤ k)
    (hkl : k ≤ l.length) : IsChainSeq A (l.take k) := by
  refine ⟨by simp only [List.length_take]; lia, h.2.1.take, fun j hj ↦ ?_⟩
  simp only [List.length_take] at hj
  simpa using h.getElem_mem j (by lia)

/-- Extending a chain on the left: if $l$ is a chain, $x<l_0$ and $(x,l_1)\in A$, then
`x :: l` $=[x,l_0,l_1,\dots]$ is a chain. -/
lemma IsChainSeq.cons {l : List ℕ} (h : IsChainSeq A l) {x : ℕ}
    (hx : x < l[0]'(by lia [h.1])) (hxA : (x, l[1]'(by lia [h.1])) ∈ A) :
    IsChainSeq A (x :: l) := by
  refine ⟨h.1.trans (Nat.le_succ _), List.pairwise_cons.2 ⟨fun y hy ↦ ?_, h.2.1⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    obtain rfl | hi0 := Nat.eq_zero_or_pos i
    exacts [hx, hx.trans (h.lt hi0 hi)]
  · rintro (_ | j) hj
    · simpa using hxA
    · simpa using h.getElem_mem j (by simp only [List.length_cons] at hj; lia)

/-- A crossing $((i,j),(k,l))$ of $A$ gives the $1$-chain $i<k<j<l$. -/
lemma isChainSeq_of_crossing {i j k l : ℕ} (h1 : (i, j) ∈ A) (h2 : (k, l) ∈ A) (hik : i < k)
    (hkj : k < j) (hjl : j < l) : IsChainSeq A [i, k, j, l] := by
  refine ⟨by simp, ?_, fun t ht ↦ ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      false_imp_iff, imp_true_iff, List.Pairwise.nil, and_true]
    lia
  · simp only [List.length_cons, List.length_nil] at ht
    match t, ht with
    | 0, _ => simpa using h1
    | 1, _ => simpa using h2

/-- The length of a chain is bounded: a chain of $A$ has at most as many entries as there are
endpoints of arcs of $A$ (`verts A`). -/
lemma IsChainSeq.length_le {l : List ℕ} (h : IsChainSeq A l) : l.length ≤ (verts A).card := by
  rw [← List.toFinset_card_of_nodup (h.2.1.imp ne_of_lt)]
  exact card_le_card fun x hx ↦ mem_verts_of_isChainSeq h (List.mem_toFinset.1 hx)

/-! ### Maximal chains and vertices of $G$ without incoming edges -/

/-- A vertex $v$ of $G$ has an incoming edge: $(u,v)\in E$ for some $u\in\mathsf{Cr}(A)$. -/
def HasInEdge (A : Finset (ℕ × ℕ)) (v : ℕ × ℕ) : Prop := ∃ u ∈ Cr A, (u, v) ∈ crEdges A

/-- Having an incoming edge is decidable (classically). -/
noncomputable instance (A : Finset (ℕ × ℕ)) : DecidablePred (HasInEdge A) :=
  Classical.decPred _

/-- $((i_0,i_1),(i_1',i_2))$ is an edge of $G$ iff both are in $\mathsf{Cr}(A)$, $i_1=i_1'$, and
$[i_0,i_1,i_2,i_3,i_4]$ is a $2$-chain for some $i_3,i_4$. -/
lemma mem_crEdges {u v : ℕ × ℕ} : (u, v) ∈ crEdges A ↔
    u ∈ Cr A ∧ v ∈ Cr A ∧ u.2 = v.1 ∧ ∃ i₃ i₄, IsChainSeq A [u.1, u.2, v.2, i₃, i₄] := by
  classical
  simp [crEdges, and_assoc]

/-- In an arc system, an edge $(u,v)$ of $G$ is determined by $v$: every vertex has at most one
incoming edge. -/
lemma crEdges_inj (hA : IsArcSystem A) {u u' v : ℕ × ℕ} (h : (u, v) ∈ crEdges A)
    (h' : (u', v) ∈ crEdges A) : u = u' := by
  obtain ⟨-, -, e, _, _, hc⟩ := mem_crEdges.1 h
  obtain ⟨-, -, e', _, _, hc'⟩ := mem_crEdges.1 h'
  exact Prod.ext (Prod.mk.inj (hA.right_inj _ (hc.getElem_mem 0 (by simp)) _
    (hc'.getElem_mem 0 (by simp)) rfl)).1 (e.trans e'.symm)

/-- The starting vertex $(l_0,l_1)$ of a chain $l=[l_0,l_1,\dots]$. It is defined for every list,
using the default value $0$ for missing entries. -/
def startVertex (l : List ℕ) : ℕ × ℕ := (l.getD 0 0, l.getD 1 0)

lemma startVertex_eq {l : List ℕ} (hl : 2 ≤ l.length) : startVertex l = (l[0], l[1]) := by
  simp [startVertex, List.getElem?_eq_getElem (show 0 < l.length by lia),
    List.getElem?_eq_getElem (show 1 < l.length by lia)]

lemma IsChainSeq.startVertex_mem_Cr {l : List ℕ} (h : IsChainSeq A l) :
    startVertex l ∈ Cr A := by
  have hl := h.1
  rw [startVertex_eq (by lia), mem_Cr]
  exact ⟨l[2], l[3], h.getElem_mem 0 (by lia), h.getElem_mem 1 (by lia),
    h.lt (i := 0) (j := 1) (by lia) (by lia), h.lt (i := 1) (j := 2) (by lia) (by lia),
    h.lt (i := 2) (j := 3) (by lia) (by lia)⟩

/-- If $(u,v)$ is an edge of $G$ and $v=(l_0,l_1)$ is the starting vertex of a chain $l$, then
$l$ extends to the left: `u.1 :: l` is a chain. -/
lemma IsChainSeq.cons_of_crEdge {l : List ℕ} (h : IsChainSeq A l) {u : ℕ × ℕ}
    (he : (u, startVertex l) ∈ crEdges A) : IsChainSeq A (u.1 :: l) := by
  obtain ⟨-, -, e, _, _, hc⟩ := mem_crEdges.1 he
  rw [startVertex_eq (by lia [h.1])] at e hc
  exact h.cons (by simpa [e] using hc.lt (i := 0) (j := 1) (by lia) (by simp))
    (by simpa using hc.getElem_mem 0 (by simp))

/-- A maximal chain starts at a vertex of $G$ without incoming edges. -/
lemma IsMaxChain.not_hasInEdge {l : List ℕ} (h : IsMaxChain A l) :
    ¬ HasInEdge A (startVertex l) := by
  rintro ⟨u, -, hu⟩
  exact h.2.1 u.1 (h.1.cons_of_crEdge hu)

/-- In an arc system, two maximal chains with the same starting vertex are equal. -/
lemma IsMaxChain.eq_of_startVertex (hA : IsArcSystem A) {l l' : List ℕ} (h : IsMaxChain A l)
    (h' : IsMaxChain A l') (hs : startVertex l = startVertex l') : l = l' := by
  have hl := h.1.1
  have hl' := h'.1.1
  rw [startVertex_eq (by lia), startVertex_eq (by lia), Prod.mk.injEq] at hs
  have key := h.1.getElem_eq_of_two hA h'.1 hs.1 hs.2
  -- If one is shorter, it extends to the right, contradicting maximality.
  have aux : ∀ {p q : List ℕ}, IsMaxChain A p → IsChainSeq A q →
      (∀ (j : ℕ) (hj : j < p.length) (hj' : j < q.length), p[j] = q[j]) →
      ¬ p.length < q.length := by
    intro p q hp hq hpq hlt
    apply hp.2.2 (q[p.length])
    convert hq.take (k := p.length + 1) (by lia [hp.1.1]) (by lia) using 1
    refine List.ext_getElem (by simp; lia) fun j h1 h2 ↦ ?_
    simp only [List.getElem_take]
    rcases lt_or_eq_of_le (show j ≤ p.length by simp at h1; lia) with hj | rfl
    · rw [List.getElem_append_left hj]
      exact hpq j hj (by lia)
    · simp
  exact List.ext_getElem (le_antisymm (not_lt.1 (aux h' h.1 fun j hj hj' ↦ (key j hj' hj).symm))
    (not_lt.1 (aux h h'.1 key))) key

/-- Every vertex of $G$ without incoming edges is the starting vertex of a maximal chain. -/
lemma exists_isMaxChain_of_not_hasInEdge {v : ℕ × ℕ} (hv : v ∈ Cr A)
    (hin : ¬ HasInEdge A v) : ∃ l, IsMaxChain A l ∧ startVertex l = v := by
  classical
  obtain ⟨j, l, h1, h2, hik, hkj, hjl⟩ := mem_Cr.1 hv
  set P : ℕ → Prop := fun t ↦ ∃ q, IsChainSeq A q ∧ startVertex q = v ∧ q.length = t
  have hP4 : P 4 := ⟨_, isChainSeq_of_crossing h1 h2 hik hkj hjl, by simp [startVertex], rfl⟩
  have hbound : ∀ t, P t → t ≤ (verts A).card := fun _ ⟨_, hq, _, ht⟩ ↦ ht ▸ hq.length_le
  obtain ⟨q, hq, hsq, hlen⟩ := Nat.findGreatest_spec (hbound 4 hP4) hP4
  have hl := hq.1
  have hv' : v = (q[0], q[1]) := hsq.symm.trans (startVertex_eq (by lia))
  refine ⟨q, ⟨hq, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, hsq⟩
  · -- a left extension gives an incoming edge at `v`
    apply hin
    have h4 := (hx.take (k := 4) le_rfl (hl.trans (Nat.le_succ _))).startVertex_mem_Cr
    have h5 := hx.take (k := 5) (by lia) (Nat.succ_le_succ hl)
    rw [startVertex_eq (by simp only [List.length_take, List.length_cons]; lia)] at h4
    simp only [List.getElem_take, List.getElem_cons_zero, List.getElem_cons_succ] at h4
    refine ⟨(x, q[0]), h4, (congrArg (fun w ↦ ((x, q[0]), w) ∈ crEdges A) hv').mpr ?_⟩
    rw [mem_crEdges]
    refine ⟨h4, (congrArg (· ∈ Cr A) hv').mp hv, rfl, q[2], q[3], ?_⟩
    have e : (x :: q).take 5 = [x, q[0], q[1], q[2], q[3]] := by
      refine List.ext_getElem
        (by simp only [List.length_take, List.length_cons, List.length_nil]; lia) fun t _ h2 ↦ ?_
      simp only [List.length_cons, List.length_nil] at h2
      match t, h2 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp
    rwa [e] at h5
  · -- a right extension is a longer chain with the same start
    have hP : P (q.length + 1) := ⟨q ++ [x], hx, by
      rw [startVertex_eq (by rw [List.length_append]; lia), List.getElem_append_left (by lia),
        List.getElem_append_left (by lia)]
      exact hv'.symm, by simp⟩
    lia [Nat.le_findGreatest (hbound _ hP) hP]

/-- In an arc system, $\lvert E\rvert$ is the number of vertices of $G$ with an incoming edge. -/
lemma card_crEdges (hA : IsArcSystem A) :
    (crEdges A).card = ((Cr A).filter (HasInEdge A)).card := by
  classical
  refine card_bij (fun e _ ↦ e.2) (fun e he ↦ ?_) (fun e he e' he' h ↦ ?_) fun v hv ↦ ?_
  · obtain ⟨-, hv, -⟩ := mem_crEdges.1 (show (e.1, e.2) ∈ crEdges A from he)
    exact mem_filter.2 ⟨hv, e.1, (mem_crEdges.1 he).1, he⟩
  · exact Prod.ext (crEdges_inj hA (show (e.1, e.2) ∈ crEdges A from he)
      (show (e'.1, e.2) ∈ crEdges A from h ▸ he')) h
  · obtain ⟨-, u, -, hu⟩ := mem_filter.1 hv
    exact ⟨(u, v), hu, rfl⟩

/-- **$m=\lvert V\rvert-\lvert E\rvert$** (proof of Lemma 2.2). For an arc system $A$, with
$V=\mathsf{Cr}(A)$ and $E$ the edges of $G$,
$$m(A)+\lvert E\rvert=\lvert V\rvert.$$ -/
theorem m_add_card_crEdges (hA : IsArcSystem A) : m A + (crEdges A).card = (Cr A).card := by
  classical
  have hm : m A = ((Cr A).filter fun v ↦ ¬ HasInEdge A v).card := by
    unfold m
    have himg : (startVertex '' {l | IsMaxChain A l}) =
        ↑((Cr A).filter fun v ↦ ¬ HasInEdge A v) := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, coe_filter]
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨hl.1.startVertex_mem_Cr, hl.not_hasInEdge⟩
      · exact fun ⟨hv, hin⟩ ↦ exists_isMaxChain_of_not_hasInEdge hv hin
    rw [← Set.ncard_coe_finset, ← himg,
      Set.InjOn.ncard_image fun l hl l' hl' ↦ IsMaxChain.eq_of_startVertex hA hl hl']
  rw [hm, card_crEdges hA, add_comm, card_filter_add_card_filter_not]

/-- $m_{\mathrm{odd}}(A)\le m(A)$, for any set $A$ of arcs. -/
lemma mOdd_le_m (A : Finset (ℕ × ℕ)) : mOdd A ≤ m A := by
  rw [m_eq_mC, mOdd_eq_mOddC]
  exact card_le_card fun T hT ↦ mem_filter.2 ⟨(mem_filter.1 hT).1, (mem_filter.1 hT).2.1⟩

end NCMax

end
