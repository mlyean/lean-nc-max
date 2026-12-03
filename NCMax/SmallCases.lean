module

public import NCMax.Basic.Arcs
public import NCMax.Computable

import Mathlib.Tactic.IntervalCases
import NCMax.Basic.FromArcs
import NCMax.Section6

/-!
# Theorem 1.3 for $n\le7$ (Table 2 of the paper)

This file computes $K_n$ for $1\le n\le7$, i.e. the column "total" of Table 2:
$K_1,\dots,K_7=1,1,1,2,5,1,8$. With §8 (`NCMax.Section8`) this proves Theorem 1.3.

A set partition of $[n]$ is determined by its arcs (`eq_of_Arc_eq`), and every arc system on
$[n]$ comes from a set partition (`exists_of_arcSystem`). So $K_n$ is the number of arc systems
$A$ on $[n]$ that are not $3$-crossing and satisfy $\lvert A\rvert+m_{\mathrm{odd}}(A)=\nu(n)$.
Arc systems are enumerated by choosing, for each $i\in[n]$, either no arc starting at $i$ or the
right endpoint of the arc starting at $i$ (`arcCands`). The resulting count is evaluated by the
kernel (`decide +kernel`).

## Main definitions

* `arcCands`: the candidate arc sets on $[n]$, in which each $i$ is the left endpoint of at most
  one arc.
* `smallCount`: the number of $3$-noncrossing arc systems $A$ on $[n]$ with
  $\lvert A\rvert+m_{\mathrm{odd}}(A)=\nu(n)$.
* `smallCountK`, `chunkK`: versions of `smallCount` that the kernel can evaluate.

## Main statements

* `K_eq_smallCount`: $K_n$ equals `smallCount n`.
* `smallCount_eq_smallCountK`: `smallCount n` equals `smallCountK n`.
* `K_small`: **Theorem 1.3** for $1\le n\le7$, i.e. Table 2 (the column "total"):
  $K_1=K_2=K_3=1$, $K_4=2$, $K_5=5$, $K_6=1$ and $K_7=8$.

## Implementation notes

* Two changes make the computation reducible by the kernel.
  - `Finset.sort` (merge sort, defined by well-founded recursion) is replaced by insertion sort
    (`isort`, with `isort_eq`). Core's `List.insertionSort` cannot be unfolded from a module, so
    this uses its own copies `insertS` and `isortL` of `List.orderedInsert` and
    `List.insertionSort`, proved equal to them.
  - The count is taken over the choice functions instead of the image (`smallCountK`), which is
    justified by injectivity of `choiceArcs` (`smallCount_eq_smallCountK`).
* The case $n=7$ is split by the choice for the element $1$ (`chunkK`), to keep each kernel check
  small.
* Only the numbers $K_n$ are proved, not the lists of extremal set partitions in Table 2. These
  lists are printed by `NCMax/Check.lean`.
* Building this file takes about 80 s and up to about 6 GB of memory.
-/

@[expose] public section

namespace NCMax

open Finset

/-- Candidate arc sets on $[n]$: the sets $\{(i,f(i))\mid i\in[n],\ f(i)\ne0\}$, where $f$ assigns
to each $i\in[n]$ either $0$ or some $j$ with $i<j\le n$. So each $i\in[n]$ is the left endpoint of
at most one arc. Here $f$ is a function on `Fin n`, with $i\in[n]$ corresponding to $i-1$. -/
def arcCands (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Fintype.piFinset fun i : Fin n ↦ insert 0 (Ioc (i.val + 1) n)).image fun f ↦
    (univ.filter fun i : Fin n ↦ f i ≠ 0).image fun i ↦ (i.val + 1, f i)

/-- The number of $3$-noncrossing arc systems $A$ on $[n]$ with
$\lvert A\rvert+m_{\mathrm{odd}}(A)=\nu(n)$: the candidates in `arcCands n` with distinct right
endpoints, not $3$-crossing, and with $\lvert A\rvert+m_{\mathrm{odd}}(A)=\nu(n)$. -/
def smallCount (n : ℕ) : ℕ :=
  ((arcCands n).filter fun A ↦ (A.image Prod.snd).card = A.card ∧ ¬ IsThreeCrossing A ∧
    A.card + mOddC A = nu n).card

lemma filter_fst_eq {A : Finset (ℕ × ℕ)} (hA : IsArcSystem A) {c : ℕ × ℕ} (hc : c ∈ A) :
    A.filter (·.1 = c.1) = {c} := by
  ext d
  simp only [mem_filter, mem_singleton]
  exact ⟨fun ⟨hd, he⟩ ↦ hA.left_inj _ hd _ hc he, by rintro rfl; exact ⟨hc, rfl⟩⟩

/-- Every arc system on $[n]$ is in `arcCands n`. -/
lemma mem_arcCands {n : ℕ} {A : Finset (ℕ × ℕ)} (hA : IsArcSystem A)
    (hbd : ∀ a ∈ A, 1 ≤ a.1 ∧ a.2 ≤ n) : A ∈ arcCands n := by
  let f : Fin n → ℕ := fun i ↦ (A.filter (·.1 = i.val + 1)).sup Prod.snd
  have hf : ∀ i : Fin n, (∃ c ∈ A, c.1 = i.val + 1 ∧ f i = c.2) ∨
      ((∀ c ∈ A, c.1 ≠ i.val + 1) ∧ f i = 0) := by
    intro i
    by_cases hex : ∃ c ∈ A, c.1 = i.val + 1
    · obtain ⟨c, hc, hci⟩ := hex
      exact .inl ⟨c, hc, hci, by simp only [f, ← hci, filter_fst_eq hA hc, sup_singleton]⟩
    · push Not at hex
      exact .inr ⟨hex, by simp [f, filter_false_of_mem hex]⟩
  refine mem_image.2 ⟨f, Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩
  · rcases hf i with ⟨c, hc, hci, hfi⟩ | ⟨-, hfi⟩
    · exact mem_insert_of_mem (mem_Ioc.2 (by lia [hA.lt c hc, hbd c hc]))
    · exact hfi ▸ mem_insert_self _ _
  · ext c
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro ⟨i, hi, rfl⟩
      rcases hf i with ⟨d, hd, hdi, hfi⟩ | ⟨-, hfi⟩
      · rwa [hfi, ← hdi]
      · exact absurd hfi hi
    · have hlt := hA.lt c hc
      have hb := hbd c hc
      refine ⟨⟨c.1 - 1, by lia⟩, ?_⟩
      rcases hf ⟨c.1 - 1, by lia⟩ with ⟨d, hd, hdi, hfi⟩ | ⟨hno, -⟩
      · obtain rfl := hA.left_inj _ hd _ hc (by dsimp only at hdi; lia)
        exact ⟨by lia, Prod.ext (by dsimp only; lia) hfi⟩
      · exact (hno c hc (by dsimp only; lia)).elim

/-- $K_n$ equals `smallCount n`: the map $\Lambda\mapsto\mathsf{Arc}(\Lambda)$ is a bijection from
the extremal set partitions of $[n]$ onto the arc sets counted by `smallCount n`. -/
lemma K_eq_smallCount (n : ℕ) : K n = smallCount n := by
  rw [K, smallCount, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun Λ _ ↦ Arc Λ)
  · intro Λ hΛ
    have hA := isArcSystem_Arc Λ
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨mem_arcCands hA fun a ha ↦ (Arc_le_Icc Λ ha).imp_right And.right,
      card_image_of_injOn fun a ha b hb hab ↦ hA.right_inj _ ha _ hb hab, hΛ.1,
      mOdd_eq_mOddC (Arc Λ) ▸ hΛ.2⟩
  · exact fun Λ Λ' _ _ h ↦ eq_of_Arc_eq h
  · intro A hA
    simp only [coe_filter, Set.mem_ofPred_eq] at hA
    obtain ⟨hc, hinj, h3, hval⟩ := hA
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hc
    have hlt : ∀ a ∈ (univ.filter fun i : Fin n ↦ f i ≠ 0).image fun i ↦ (i.val + 1, f i),
        a.1 < a.2 ∧ 1 ≤ a.1 ∧ a.2 ≤ n := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      have := Fintype.mem_piFinset.1 hf i
      rw [mem_insert, mem_Ioc] at this
      dsimp only
      lia [(mem_filter.1 hi).2]
    have hAS : IsArcSystem ((univ.filter fun i : Fin n ↦ f i ≠ 0).image
        fun i ↦ (i.val + 1, f i)) :=
      { lt := fun a ha ↦ (hlt a ha).1
        left_inj := by
          rintro _ ha _ hb hab
          obtain ⟨i, -, rfl⟩ := mem_image.1 ha
          obtain ⟨j, -, rfl⟩ := mem_image.1 hb
          rw [Fin.ext (Nat.succ_injective hab)]
        right_inj := fun _ ha _ hb ↦ card_image_iff.1 hinj ha hb }
    obtain ⟨Λ, hΛ⟩ := exists_of_arcSystem (n := n) hAS fun a ha ↦ (hlt a ha).2
    refine ⟨Λ, ?_, hΛ⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨by rwa [IsThreeNoncrossing, hΛ], by rwa [hΛ, mOdd_eq_mOddC]⟩

/-! ### A kernel-reducible version of `smallCount` -/

/-- Insertion into a sorted list of natural numbers: a copy of `List.orderedInsert` whose
definition is visible to the kernel in this module. -/
def insertS (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertS a l

/-- Insertion sort of a list of natural numbers: a copy of `List.insertionSort`. -/
def isortL : List ℕ → List ℕ
  | [] => []
  | a :: l => insertS a (isortL l)

lemma insertS_eq (a : ℕ) (l : List ℕ) : insertS a l = l.orderedInsert (· ≤ ·) a := by
  induction l with
  | nil => simp [insertS]
  | cons b l ih => simp [insertS, List.orderedInsert_cons, ih]

/-- `isortL` agrees with `List.insertionSort`. -/
lemma isortL_eq (l : List ℕ) : isortL l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => simp [isortL]
  | cons a l ih => simp [isortL, List.insertionSort_cons, ih, insertS_eq]

/-- The sorted list of the elements of a finset $T\subseteq\mathbb N$, computed by insertion sort.
Unlike `Finset.sort`, which uses merge sort, it reduces in the kernel. -/
def isort (T : Finset ℕ) : List ℕ :=
  Quot.liftOn T.val isortL fun a b h ↦ by
    simp only [isortL_eq]
    exact List.Perm.eq_of_sortedLE
      (List.sortedLE_iff_pairwise.2 (List.pairwise_insertionSort _ a))
      (List.sortedLE_iff_pairwise.2 (List.pairwise_insertionSort _ b))
      (((List.perm_insertionSort _ a).trans h).trans (List.perm_insertionSort _ b).symm)

/-- `isort` agrees with `Finset.sort`. -/
lemma isort_eq (T : Finset ℕ) : isort T = T.sort := by
  rcases T with ⟨⟨l⟩, hl⟩
  change isortL l = _
  rw [isortL_eq]
  apply List.Perm.eq_of_sortedLE (List.sortedLE_iff_pairwise.2 (List.pairwise_insertionSort _ l))
    (List.sortedLE_iff_pairwise.2 (Finset.pairwise_sort _ _))
  exact (List.perm_insertionSort _ l).trans
    (Multiset.coe_eq_coe.1 (Finset.sort_eq (s := ⟨⟦l⟧, hl⟩) (· ≤ ·))).symm

/-- $m_{\mathrm{odd}}(A)$, computed as `mOddC A` but with `isort` in place of `Finset.sort`. -/
def mOddK (A : Finset (ℕ × ℕ)) : ℕ :=
  ((verts A).powerset.filter fun T ↦ IsMaxChain A (isort T) ∧ Odd (chainLength (isort T))).card

lemma mOddK_eq (A : Finset (ℕ × ℕ)) : mOddK A = mOddC A := by
  simp only [mOddK, mOddC, isort_eq]

/-- The arc set $\{(i,f(i))\mid i\in[n],\ f(i)\ne0\}$ given by a choice $f$ of right endpoints
(with $i\in[n]$ corresponding to $i-1$ in `Fin n`). -/
def choiceArcs (n : ℕ) (f : Fin n → ℕ) : Finset (ℕ × ℕ) :=
  (univ.filter fun i : Fin n ↦ f i ≠ 0).image fun i ↦ (i.val + 1, f i)

/-- Different choices of right endpoints give different arc sets. -/
lemma choiceArcs_injective (n : ℕ) : Function.Injective (choiceArcs n) := by
  have key : ∀ f g : Fin n → ℕ, choiceArcs n f = choiceArcs n g → ∀ i, f i ≠ 0 → g i = f i := by
    intro f g h i hi
    obtain ⟨j, -, hj⟩ := mem_image.1 (h ▸ mem_image_of_mem _ (by simpa using hi) :
      (i.val + 1, f i) ∈ choiceArcs n g)
    obtain ⟨hij, hg⟩ := Prod.mk.inj hj
    rwa [Fin.ext (Nat.succ_injective hij)] at hg
  refine fun f g h ↦ funext fun i ↦ ?_
  by_cases hf : f i = 0
  · by_contra hne
    exact hne (key g f h.symm i fun hg ↦ hne (hf.trans hg.symm))
  · exact (key f g h i hf).symm

/-- `smallCount n`, in a form that the kernel can evaluate: the count is taken over the choice
functions $f$ instead of the arc sets `choiceArcs n f`, and $m_{\mathrm{odd}}$ is `mOddK`. -/
def smallCountK (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun i : Fin n ↦ insert 0 (Ioc (i.val + 1) n)).filter fun f ↦
    ((choiceArcs n f).image Prod.snd).card = (choiceArcs n f).card ∧
      ¬ IsThreeCrossing (choiceArcs n f) ∧
        (choiceArcs n f).card + mOddK (choiceArcs n f) = nu n).card

/-- `smallCount n` equals `smallCountK n`. -/
lemma smallCount_eq_smallCountK (n : ℕ) : smallCount n = smallCountK n := by
  have hc : arcCands n =
      (Fintype.piFinset fun i : Fin n ↦ insert 0 (Ioc (i.val + 1) n)).image (choiceArcs n) := rfl
  rw [smallCount, smallCountK, hc, filter_image,
    card_image_of_injective _ (choiceArcs_injective n)]
  simp only [mOddK_eq]

lemma smallCountK_1 : smallCountK 1 = 1 := by decide +kernel
lemma smallCountK_2 : smallCountK 2 = 1 := by decide +kernel
lemma smallCountK_3 : smallCountK 3 = 1 := by decide +kernel
lemma smallCountK_4 : smallCountK 4 = 2 := by decide +kernel
lemma smallCountK_5 : smallCountK 5 = 5 := by decide +kernel
lemma smallCountK_6 : smallCountK 6 = 1 := by decide +kernel

/-- The part of `smallCountK n` with a prescribed value $f(i)=v$: the right endpoint $v$ of the arc
starting at the element $i+1$ of $[n]$, or $v=0$ if there is no such arc. The case $n=7$ is split
along these, so that each kernel evaluation stays small. -/
def chunkK (n : ℕ) (i : Fin n) (v : ℕ) : ℕ :=
  ((Fintype.piFinset fun i : Fin n ↦ insert 0 (Ioc (i.val + 1) n)).filter fun f ↦
    f i = v ∧ ((choiceArcs n f).image Prod.snd).card = (choiceArcs n f).card ∧
      ¬ IsThreeCrossing (choiceArcs n f) ∧
        (choiceArcs n f).card + mOddK (choiceArcs n f) = nu n).card

/-- `smallCountK n` is the sum of `chunkK n i v` over the possible values $v$ of $f(i)$. -/
lemma smallCountK_eq_sum (n : ℕ) (i : Fin n) :
    smallCountK n = ∑ v ∈ insert 0 (Ioc (i.val + 1) n), chunkK n i v := by
  rw [smallCountK, card_eq_sum_card_fiberwise (f := fun f ↦ f i)]
  · apply sum_congr rfl
    intro v _
    rw [chunkK, filter_filter]
    congr 1
    apply filter_congr
    intro f _
    exact and_comm
  · intro f hf
    exact Fintype.mem_piFinset.1 (mem_filter.1 hf).1 i

lemma chunkK_7_0 : chunkK 7 0 0 = 0 := by decide +kernel
lemma chunkK_7_2 : chunkK 7 0 2 = 1 := by decide +kernel
lemma chunkK_7_3 : chunkK 7 0 3 = 4 := by decide +kernel
lemma chunkK_7_4 : chunkK 7 0 4 = 2 := by decide +kernel
lemma chunkK_7_5 : chunkK 7 0 5 = 1 := by decide +kernel
lemma chunkK_7_6 : chunkK 7 0 6 = 0 := by decide +kernel
lemma chunkK_7_7 : chunkK 7 0 7 = 0 := by decide +kernel

/-- `smallCountK 7 = 8`, as the sum of the counts for each choice for the element $1$. -/
lemma smallCountK_7 : smallCountK 7 = 8 := by
  rw [smallCountK_eq_sum 7 0, show Ioc ((0 : Fin 7).val + 1) 7 = {2, 3, 4, 5, 6, 7} by decide]
  simp [chunkK_7_0, chunkK_7_2, chunkK_7_3, chunkK_7_4, chunkK_7_5, chunkK_7_6, chunkK_7_7]

/-- **Theorem 1.3** for $1\le n\le7$:
$$K_n=\begin{cases}n/\gcd(n,6)&\text{if }n\ne7,\\8&\text{if }n=7.\end{cases}$$
This is Table 2 (the column "total"): $K_1=K_2=K_3=1$, $K_4=2$, $K_5=5$, $K_6=1$ and $K_7=8$. -/
theorem K_small (n : ℕ) (hn : 1 ≤ n) (h7 : n ≤ 7) :
    K n = if n = 7 then 8 else n / Nat.gcd n 6 := by
  rw [K_eq_smallCount, smallCount_eq_smallCountK]
  interval_cases n <;>
    simp [smallCountK_1, smallCountK_2, smallCountK_3, smallCountK_4, smallCountK_5,
      smallCountK_6, smallCountK_7]

end NCMax

end
