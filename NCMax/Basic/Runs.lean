module

public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.List.GetD
import Mathlib.Data.List.SplitBy

/-!
# Runs of two-colored words

A two-colored word is a word $w=w_0w_1\cdots$ in the letters `true` and `false`
(`w : List Bool`). It is determined by its first letter $c$ and its run lengths
$\rho=(\rho_0,\dots,\rho_{k-1})$ (`runs w`): $w$ is `expand c ρ`, i.e. $\rho_0$ copies of $c$,
then $\rho_1$ copies of $\lnot c$, and so on. Run $j$ occupies the positions $t$ with
$\rho_0+\dots+\rho_{j-1}\le t<\rho_0+\dots+\rho_j$.

A position $t$ of $w$ is *valid* if $w_t\ne w_{t+1}$, the letter $w_{t+1}$ occurs at some
position $s<t$, and the letter $w_t$ occurs at some position $s>t+1$. Equivalently, $t$ is the
last position of a run $j$ with $1\le j\le k-3$ ($0$-indexed). For the color word of two parts
$X,Y$ (`NCMax.Basic.PairWord`), valid positions correspond to the vertices of the graph $G$ of
the proof of Lemma 2.2, and pairs of consecutive valid positions to its edges.

## Main definitions

* `runs`, `expand`: run lengths of a word, and the word with given first letter and run
  lengths.
* `runColor`, `psum`: the letter of run $j$, and the prefix sums
  $\rho_0+\dots+\rho_{j-1}$.
* `IsValidPos`: valid positions.

## Main statements

With $k$ the number of runs:
* `card_valid`: there are $k-3$ valid positions (with truncated subtraction).
* `card_valid_pair`: the number of $t$ such that $t$ and $t+1$ are both valid is
  $\#\{3\le i\le k-2\mid\rho_i=1\}$, with $\rho=(\rho_1,\dots,\rho_k)$ $1$-indexed as in the
  paper.

## Implementation notes

Lean lists are $0$-indexed. Unless stated otherwise, run lengths in this file are written
$0$-indexed, $\rho=(\rho_0,\dots,\rho_{k-1})$, and positions of words are $0$-indexed. Statements
that mirror the paper use its $1$-indexing $\rho=(\rho_1,\dots,\rho_k)$; there the paper's
$\rho_i$ is `ρ.getD (i - 1) 0`.

These counts are used to prove $\lvert V\rvert=k-3$ and
$\lvert E\rvert=\#\{3\le i\le k-2\mid\rho_i=1\}$ in Lemma 2.2, which the paper asserts.
-/

@[expose] public section

namespace NCMax

open Finset

/-- The run lengths $(\rho_0,\dots,\rho_{k-1})$ of a word: the lengths of its maximal blocks of
equal consecutive letters, from left to right. -/
def runs (w : List Bool) : List ℕ := (w.splitBy (· == ·)).map List.length

/-- The word with first letter $c$ and run lengths $\rho=(\rho_0,\dots,\rho_{k-1})$: $\rho_0$
copies of $c$, then $\rho_1$ copies of $\lnot c$, and so on, alternating. If some $\rho_j=0$, the
run lengths of the result differ from $\rho$. -/
def expand : Bool → List ℕ → List Bool
  | _, [] => []
  | c, r :: ρ => List.replicate r c ++ expand (!c) ρ

/-- The color of run $j$ ($0$-indexed) of `expand c ρ`: $c$ if $j$ is even and $\lnot c$ if $j$ is
odd. -/
def runColor (c : Bool) (j : ℕ) : Bool := if j % 2 = 0 then c else !c

/-- Prefix sums: `psum ρ j` $=\rho_0+\dots+\rho_{j-1}$ (all of $\rho$ if $j\ge k$). Run $j$ of
`expand c ρ` starts at position `psum ρ j`. -/
def psum (ρ : List ℕ) (j : ℕ) : ℕ := (ρ.take j).sum

/-- Shifting the first color by one shifts the run index by one. -/
lemma runColor_succ (c : Bool) (j : ℕ) : runColor (!c) j = runColor c (j + 1) := by
  unfold runColor
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    simp [h, Nat.add_mod]

/-- Runs $i$ and $j$ have the same color iff $i\equiv j\pmod 2$. -/
lemma runColor_eq_iff (c : Bool) (i j : ℕ) : runColor c i = runColor c j ↔ i % 2 = j % 2 := by
  unfold runColor
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one j with h' | h' <;> cases c <;> simp [h, h']

/-- `expand c ρ` has length $\rho_0+\dots+\rho_{k-1}$. -/
@[simp] lemma length_expand (c : Bool) (ρ : List ℕ) : (expand c ρ).length = ρ.sum := by
  induction ρ generalizing c with
  | nil => rfl
  | cons r ρ ih => simp [expand, ih]

/-- The empty prefix sum is $0$. -/
@[simp] lemma psum_zero (ρ : List ℕ) : psum ρ 0 = 0 := by simp [psum]

/-- Prefix sums of $(r,\rho_0,\rho_1,\dots)$: `psum (r :: ρ) (j + 1) = r + psum ρ j`. -/
@[simp] lemma psum_cons_succ (r : ℕ) (ρ : List ℕ) (j : ℕ) :
    psum (r :: ρ) (j + 1) = r + psum ρ j := by simp [psum]

/-- For $j<k$, `psum ρ (j + 1) = psum ρ j` $+\rho_j$. -/
lemma psum_succ {ρ : List ℕ} {j : ℕ} (hj : j < ρ.length) :
    psum ρ (j + 1) = psum ρ j + ρ[j] := by
  unfold psum
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.sum_append]
  simp

/-- The prefix sum of all $k$ entries is the total sum. -/
lemma psum_length (ρ : List ℕ) : psum ρ ρ.length = ρ.sum := by simp [psum]

/-- Prefix sums are monotone in $j$. -/
lemma psum_mono (ρ : List ℕ) {i j : ℕ} (h : i ≤ j) : psum ρ i ≤ psum ρ j := by
  induction ρ generalizing i j with
  | nil => simp [psum]
  | cons r ρ ih =>
    match i, j with
    | 0, _ => simp
    | i + 1, 0 => lia
    | i + 1, j + 1 => simpa using ih (by lia : i ≤ j)

/-- With positive run lengths, prefix sums are strictly increasing: if $i<j\le k$ then
`psum ρ i < psum ρ j`. -/
lemma psum_lt_psum {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) {i j : ℕ} (h : i < j)
    (hj : j ≤ ρ.length) : psum ρ i < psum ρ j := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by lia⟩
  rw [psum_succ (by lia)]
  exact (psum_mono ρ (by lia)).trans_lt (Nat.lt_add_of_pos_right (hpos _ (List.getElem_mem _)))

private lemma psum_lt_psum_iff {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) {i j : ℕ}
    (hj : j ≤ ρ.length) : psum ρ i < psum ρ j ↔ i < j :=
  ⟨fun h ↦ by by_contra! h'; exact (psum_mono ρ h').not_gt h, fun h ↦ psum_lt_psum hpos h hj⟩

private lemma psum_pos {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) {j : ℕ} (h0 : 0 < j)
    (hj : j ≤ ρ.length) : 0 < psum ρ j :=
  psum_zero ρ ▸ psum_lt_psum hpos h0 hj

/-- Prefix sums of a composition are injective in the index. -/
lemma psum_inj {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) {i j : ℕ} (hi : i ≤ ρ.length)
    (hj : j ≤ ρ.length) (h : psum ρ i = psum ρ j) : i = j :=
  le_antisymm (not_lt.1 fun h' ↦ (psum_lt_psum hpos h' hi).ne' h)
    (not_lt.1 fun h' ↦ (psum_lt_psum hpos h' hj).ne h)

/-- If `psum ρ j = psum ρ i + 1`, then $j=i+1$ and $\rho_i=1$. -/
private lemma psum_eq_psum_add_one {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) {i j : ℕ}
    (hi : i < ρ.length) (hj : j ≤ ρ.length) (h : psum ρ j = psum ρ i + 1) :
    j = i + 1 ∧ ρ[i] = 1 := by
  have hs := psum_succ hi
  have := (psum_lt_psum_iff hpos hj).1 (by lia : psum ρ i < psum ρ j)
  obtain rfl : j = i + 1 := by
    by_contra hne
    lia [psum_lt_psum hpos (show i + 1 < j by lia) hj, hpos _ (List.getElem_mem hi)]
  exact ⟨rfl, by lia⟩

/-- Every prefix sum is at most the total sum. -/
lemma psum_le_sum (ρ : List ℕ) (j : ℕ) : psum ρ j ≤ ρ.sum := by
  unfold psum
  calc (ρ.take j).sum ≤ (ρ.take j).sum + (ρ.drop j).sum := Nat.le_add_right _ _
    _ = ρ.sum := by rw [← List.sum_append, List.take_append_drop]

/-- For $j\ge k$, `psum ρ j` is the total sum. -/
lemma psum_of_le_length {ρ : List ℕ} {j : ℕ} (hj : ρ.length ≤ j) : psum ρ j = ρ.sum := by
  simp [psum, List.take_of_length_le hj]

/-- Each position $t<\rho_0+\dots+\rho_{k-1}$ lies in some run $j<k$:
`psum ρ j` $\le t<$ `psum ρ (j + 1)`. -/
lemma exists_run (ρ : List ℕ) {t : ℕ} (ht : t < ρ.sum) :
    ∃ j < ρ.length, psum ρ j ≤ t ∧ t < psum ρ (j + 1) := by
  induction ρ generalizing t with
  | nil => simp at ht
  | cons r ρ ih =>
    by_cases htr : t < r
    · exact ⟨0, by simp, by simp, by simpa using htr⟩
    · obtain ⟨j, hj, h1, h2⟩ := ih (t := t - r) (by rw [List.sum_cons] at ht; lia)
      exact ⟨j + 1, by simpa using hj, by rw [psum_cons_succ]; lia,
        by rw [psum_cons_succ]; lia⟩

/-- The run containing a position is unique. -/
lemma run_unique {ρ : List ℕ} {t i j : ℕ} (hi : psum ρ i ≤ t ∧ t < psum ρ (i + 1))
    (hj : psum ρ j ≤ t ∧ t < psum ρ (j + 1)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · lia [psum_mono ρ (show i + 1 ≤ j by lia)]
  · lia [psum_mono ρ (show j + 1 ≤ i by lia)]

/-- The letter at position $t$ of `expand c ρ` is the color of the run $j$ containing $t$. -/
lemma getElem_expand {c : Bool} {ρ : List ℕ} {j t : ℕ} (h1 : psum ρ j ≤ t)
    (h2 : t < psum ρ (j + 1)) (ht : t < (expand c ρ).length) :
    (expand c ρ)[t] = runColor c j := by
  induction ρ generalizing c j t with
  | nil => simp at ht
  | cons r ρ ih =>
    simp only [expand] at ht ⊢
    match j with
    | 0 =>
      simp only [psum_cons_succ, psum_zero, add_zero] at h2
      rw [List.getElem_append_left (by simpa using h2)]
      simp [runColor]
    | j + 1 =>
      simp only [psum_cons_succ] at h1 h2
      rw [List.getElem_append_right (by simp; lia)]
      simp only [List.length_replicate]
      rw [ih (j := j) (by lia) (by lia), runColor_succ]

/-! ### Run lengths of `expand` -/

/-- A nonempty constant word is a single run. -/
lemma splitBy_replicate {r : ℕ} (hr : 0 < r) (c : Bool) :
    (List.replicate r c).splitBy (· == ·) = [List.replicate r c] := by
  apply List.splitBy_of_isChain
  · simp; lia
  · rw [List.isChain_iff_pairwise]
    exact List.pairwise_replicate.2 (Or.inr (by simp))

/-- If all $\rho_j>0$, the run lengths of `expand c ρ` are $\rho$. -/
lemma runs_expand (c : Bool) {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) : runs (expand c ρ) = ρ := by
  induction ρ generalizing c with
  | nil => simp [runs, expand]
  | cons r ρ ih =>
    have hr := hpos r (by simp)
    have hρ : ∀ r ∈ ρ, 0 < r := fun r h ↦ hpos r (by simp [h])
    unfold runs expand
    rw [List.splitBy_append, splitBy_replicate hr]
    · simp only [List.map_cons, List.length_replicate, List.singleton_append]
      exact congrArg (r :: ·) (ih (!c) hρ)
    · intro x hx y hy
      obtain rfl : c = x := by simpa [List.getLast?_replicate, hr.ne'] using hx
      cases ρ with
      | nil => simp [expand] at hy
      | cons r' ρ' =>
        obtain rfl : (!c) = y := by
          simpa [expand, List.head?_replicate, (hρ r' (by simp)).ne'] using hy
        cases c <;> rfl

/-- Every word is `expand` of its first letter and its run lengths. (The first letter of the empty
word is taken to be `false`.) -/
lemma eq_expand_runs (w : List Bool) : w = expand (w.headD false) (runs w) := by
  -- General statement on lists of groups.
  have key : ∀ (gs : List (List Bool)) (c : Bool), [] ∉ gs →
      (∀ g ∈ gs, g.IsChain fun x y ↦ (x == y) = true) →
      gs.IsChain (fun a b ↦ ∃ ha hb, (a.getLast ha == b.head hb) = false) →
      (∀ g ∈ gs.head?, g.head? = some c) →
      gs.flatten = expand c (gs.map List.length) := by
    intro gs
    induction gs with
    | nil => intros; rfl
    | cons g gs ih =>
      intro c hne hc hc' hhead
      have hg : g ≠ [] := fun h ↦ hne (h ▸ List.mem_cons_self)
      have hall : ∀ b ∈ g, b = c := by
        obtain ⟨a, g', rfl⟩ := List.exists_cons_of_ne_nil hg
        obtain rfl : a = c := Option.some.inj (hhead (a :: g') rfl)
        have hch := List.isChain_iff_pairwise.1 (hc _ List.mem_cons_self)
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · rfl
        · exact (beq_iff_eq.1 ((List.pairwise_cons.1 hch).1 b hb)).symm
      rw [List.flatten_cons, List.map_cons, expand, ← List.eq_replicate_iff.2 ⟨rfl, hall⟩]
      refine congrArg _ (ih (!c) (fun h ↦ hne (List.mem_cons_of_mem _ h))
        (fun g' h ↦ hc g' (List.mem_cons_of_mem _ h)) hc'.tail fun g' hg' ↦ ?_)
      cases gs with
      | nil => simp at hg'
      | cons g'' gs' =>
        obtain rfl : g'' = g' := Option.some.inj hg'
        obtain ⟨ha, hb, hlast⟩ := (List.isChain_cons_cons.1 hc').1
        rw [hall _ (List.getLast_mem ha)] at hlast
        rw [List.head?_eq_some_head hb]
        revert hlast
        cases c <;> cases g''.head hb <;> simp
  cases w with
  | nil => rfl
  | cons a w =>
    have hne : (a :: w).splitBy (· == ·) ≠ [] := List.splitBy_ne_nil.2 (by simp)
    simpa [runs, List.flatten_splitBy] using key _ a (List.nil_notMem_splitBy _ _)
      (fun _ ↦ List.isChain_of_mem_splitBy) (List.isChain_getLast_head_splitBy _ _) fun g hg ↦ by
        obtain rfl := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hg)
        rw [List.head?_eq_some_head (List.ne_nil_of_mem_splitBy (List.head_mem hne))]
        simp [List.head_head_splitBy]

/-- Run lengths are positive. -/
lemma runs_pos (w : List Bool) : ∀ r ∈ runs w, 0 < r := by
  intro r hr
  simp only [runs, List.mem_map] at hr
  obtain ⟨g, hg, rfl⟩ := hr
  exact List.length_pos_of_ne_nil (List.ne_nil_of_mem_splitBy hg)

/-- The run lengths of $w$ sum to the length of $w$. -/
lemma sum_runs (w : List Bool) : (runs w).sum = w.length := by
  conv_rhs => rw [eq_expand_runs w]
  simp

/-! ### Valid positions -/

/-- A position $t$ of $w$ is *valid* if $t+1$ is a position of $w$, $w_t\ne w_{t+1}$, the letter
$w_{t+1}$ occurs at some position $s<t$, and the letter $w_t$ occurs at some position $s>t+1$. -/
def IsValidPos (w : List Bool) (t : ℕ) : Prop :=
  ∃ h : t + 1 < w.length, w[t] ≠ w[t + 1] ∧ (∃ s, ∃ _ : s < t, w[s]'(by lia) = w[t + 1]) ∧
    (∃ s, t + 1 < s ∧ ∃ hs : s < w.length, w[s] = w[t])

/-- Validity of a position is decidable (classically). -/
noncomputable instance (w : List Bool) : DecidablePred (IsValidPos w) := Classical.decPred _

/-- Characterization of the valid positions of `expand c ρ` (all $\rho_j>0$): they are the last
positions `psum ρ (j + 1) - 1` of the runs $j$ with $1\le j\le k-3$ ($0$-indexed). -/
lemma isValidPos_expand_iff {c : Bool} {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) (t : ℕ) :
    IsValidPos (expand c ρ) t ↔ ∃ j, 1 ≤ j ∧ j + 3 ≤ ρ.length ∧ t + 1 = psum ρ (j + 1) := by
  set w := expand c ρ
  have hlen : w.length = ρ.sum := length_expand c ρ
  -- letters in terms of runs
  have col : ∀ {s i : ℕ} (hs : s < w.length), psum ρ i ≤ s → s < psum ρ (i + 1) →
      w[s] = runColor c i := fun hs h1 h2 ↦ getElem_expand h1 h2 hs
  constructor
  · rintro ⟨ht, hne, ⟨s, hs, hseq⟩, ⟨s', hs', hs'l, hs'eq⟩⟩
    obtain ⟨j, hj, hj1, hj2⟩ := exists_run ρ (show t < ρ.sum by lia)
    obtain ⟨j', hj', hj'1, hj'2⟩ := exists_run ρ (show t + 1 < ρ.sum by lia)
    have ej : w[t] = runColor c j := col _ hj1 hj2
    have ej' : w[t + 1] = runColor c j' := col _ hj'1 hj'2
    -- `j' = j + 1`
    have : j < j' + 1 := (psum_lt_psum_iff hpos (j := j' + 1) hj').1 (by lia)
    have : ¬j + 1 < j' := mt (psum_lt_psum_iff hpos (i := j + 1) hj'.le).2 (by lia)
    have : j' ≠ j := by rintro rfl; exact hne (ej.trans ej'.symm)
    obtain rfl : j' = j + 1 := by lia
    refine ⟨j, ?_, ?_, by lia⟩
    · -- an earlier letter of the color of run `j + 1`
      by_contra! h0
      obtain ⟨i, hi, hi1, hi2⟩ := exists_run ρ (show s < ρ.sum by lia)
      rw [col _ hi1 hi2, ej', runColor_eq_iff] at hseq
      lia [show i < j + 1 from (psum_lt_psum_iff hpos (j := j + 1) hj'.le).1 (by lia)]
    · -- a later letter of the color of run `j`
      by_contra! h3
      obtain ⟨i, hi, hi1, hi2⟩ := exists_run ρ (show s' < ρ.sum by lia)
      rw [col _ hi1 hi2, ej, runColor_eq_iff] at hs'eq
      lia [(psum_lt_psum_iff hpos (i := j + 1) (j := i + 1) hi).1 (by lia)]
  · rintro ⟨j, hj1, hj3, ht1⟩
    have := psum_pos hpos (show 0 < j by lia) (by lia)
    have hlt1 := psum_lt_psum hpos (show j < j + 1 by lia) (by lia)
    have hlt2 := psum_lt_psum hpos (show j + 1 < j + 2 by lia) (by lia)
    have hlt3 := psum_lt_psum hpos (show j + 2 < j + 3 by lia) (by lia)
    have hle := psum_le_sum ρ (j + 3)
    refine ⟨by lia, ?_, ⟨psum ρ j - 1, by lia, ?_⟩, ⟨psum ρ (j + 2), by lia, by lia, ?_⟩⟩
    · rw [col (i := j) (by lia) (by lia) (by lia),
        col (i := j + 1) (by lia) (by lia) (by lia), Ne, runColor_eq_iff]
      lia
    · have := psum_lt_psum hpos (show j - 1 < j by lia) (by lia)
      rw [col (i := j - 1) (by lia) (by lia) (by rw [Nat.sub_add_cancel hj1]; lia),
        col (i := j + 1) (by lia) (by lia) (by lia), runColor_eq_iff]
      lia
    · rw [col (i := j + 2) (by lia) le_rfl (by lia),
        col (i := j) (by lia) (by lia) (by lia), runColor_eq_iff]
      lia [show psum ρ (j + 1 + 1) = psum ρ (j + 2) from rfl]

/-- If all $\rho_j>0$, the number of valid positions of `expand c ρ` is $k-3$ (with truncated
subtraction). -/
lemma card_valid_expand {c : Bool} {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) :
    ((range (expand c ρ).length).filter (IsValidPos (expand c ρ))).card = ρ.length - 3 := by
  have : (range (expand c ρ).length).filter (IsValidPos (expand c ρ)) =
      (Icc 1 (ρ.length - 3)).image fun j ↦ psum ρ (j + 1) - 1 := by
    ext t
    simp only [mem_filter, mem_range, mem_image, mem_Icc, isValidPos_expand_iff hpos]
    constructor
    · rintro ⟨-, j, h1, h2, h3⟩
      exact ⟨j, ⟨h1, by lia⟩, by lia⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      have := psum_pos hpos (show 0 < j + 1 by lia) (by lia)
      exact ⟨(Nat.sub_one_lt this.ne').trans_le (by simpa using psum_le_sum ρ (j + 1)), j, h1,
        by lia, by lia⟩
  rw [this, card_image_of_injOn fun i hi j hj h ↦ ?_]
  · simp
  simp only [coe_Icc, Set.mem_Icc] at hi hj
  exact Nat.succ_injective <| psum_inj hpos (by lia) (by lia) <| Nat.sub_one_cancel
    (psum_pos hpos (by lia) (by lia)) (psum_pos hpos (by lia) (by lia)) h

/-- If all run lengths are positive, the number of positions $t$ of `expand c ρ` such that $t$ and
$t+1$ are both valid is $\#\{3\le i\le k-2\mid\rho_i=1\}$, with $\rho=(\rho_1,\dots,\rho_k)$
$1$-indexed as in the paper. -/
lemma card_valid_pair_expand {c : Bool} {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) :
    ((range (expand c ρ).length).filter
        (fun t ↦ IsValidPos (expand c ρ) t ∧ IsValidPos (expand c ρ) (t + 1))).card =
      ((Icc 3 (ρ.length - 2)).filter fun i ↦ ρ.getD (i - 1) 0 = 1).card := by
  have : (range (expand c ρ).length).filter
        (fun t ↦ IsValidPos (expand c ρ) t ∧ IsValidPos (expand c ρ) (t + 1)) =
      ((Icc 3 (ρ.length - 2)).filter fun i ↦ ρ.getD (i - 1) 0 = 1).image
        fun i ↦ psum ρ (i - 1) - 1 := by
    ext t
    simp only [mem_filter, mem_range, mem_image, mem_Icc, isValidPos_expand_iff hpos]
    constructor
    · rintro ⟨-, ⟨j, h1, h2, h3⟩, ⟨j', -, h2', h3'⟩⟩
      -- `j' = j + 1` and run `j + 1` has length `1`
      obtain ⟨hj', hρ⟩ := psum_eq_psum_add_one hpos (i := j + 1) (j := j' + 1) (by lia)
        (by lia) (by lia)
      refine ⟨j + 2, ⟨⟨by lia, by lia⟩, ?_⟩, show psum ρ (j + 1) - 1 = t by lia⟩
      rwa [show j + 2 - 1 = j + 1 from rfl, List.getD_eq_getElem _ _ (by lia)]
    · rintro ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      have hi : i - 1 < ρ.length := by lia
      rw [List.getD_eq_getElem _ _ hi] at h3
      have hρ := psum_succ hi
      have := psum_pos hpos (show 0 < i - 1 by lia) hi.le
      have := psum_le_sum ρ (i - 1 + 1)
      refine ⟨by rw [length_expand]; lia,
        ⟨i - 2, by lia, by lia, by rw [show i - 2 + 1 = i - 1 by lia]; lia⟩,
        ⟨i - 1, by lia, by lia, by lia⟩⟩
  rw [this, card_image_of_injOn fun i hi j hj h ↦ ?_]
  simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hi hj
  lia [psum_inj hpos (i := i - 1) (j := j - 1) (by lia) (by lia) <|
    Nat.sub_one_cancel (psum_pos hpos (by lia) (by lia)) (psum_pos hpos (by lia) (by lia)) h]

/-- The number of valid positions of a word $w$ is $k-3$ (with truncated subtraction), where $k$
is the number of runs of $w$. -/
lemma card_valid (w : List Bool) :
    ((range w.length).filter (IsValidPos w)).card = (runs w).length - 3 := by
  have h := card_valid_expand (c := w.headD false) (runs_pos w)
  rwa [← eq_expand_runs w] at h

/-- For a word $w$ with run lengths $\rho=(\rho_1,\dots,\rho_k)$ ($1$-indexed as in the paper),
the number of positions $t$ such that $t$ and $t+1$ are both valid is
$\#\{3\le i\le k-2\mid\rho_i=1\}$. -/
lemma card_valid_pair (w : List Bool) :
    ((range w.length).filter (fun t ↦ IsValidPos w t ∧ IsValidPos w (t + 1))).card =
      ((Icc 3 ((runs w).length - 2)).filter fun i ↦ (runs w).getD (i - 1) 0 = 1).card := by
  have h := card_valid_pair_expand (c := w.headD false) (runs_pos w)
  rwa [← eq_expand_runs w] at h

/-- If $t$ and $t+1$ are valid positions of `expand c ρ` (all $\rho_j>0$), then $t$ is the last
position of a run $j$ with $1\le j$ and $j+4\le k$, and the next run is a singleton: $\rho_{j+1}=1$
($0$-indexed). -/
lemma valid_pair_expand {c : Bool} {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) {t : ℕ}
    (h1 : IsValidPos (expand c ρ) t) (h2 : IsValidPos (expand c ρ) (t + 1)) :
    ∃ j, 1 ≤ j ∧ j + 4 ≤ ρ.length ∧ t + 1 = psum ρ (j + 1) ∧
      ∃ hj : j + 1 < ρ.length, ρ[j + 1] = 1 := by
  obtain ⟨j, hj1, hj3, ht⟩ := (isValidPos_expand_iff hpos t).1 h1
  obtain ⟨j', -, hj3', ht'⟩ := (isValidPos_expand_iff hpos (t + 1)).1 h2
  obtain ⟨hjj, hρ⟩ := psum_eq_psum_add_one hpos (show j + 1 < ρ.length by lia)
    (show j' + 1 ≤ ρ.length by lia) (by lia)
  exact ⟨j, hj1, by lia, ht, by lia, hρ⟩

/-- Three consecutive valid positions $t,t+1,t+2$ of `expand c ρ` (all $\rho_j>0$) give two
consecutive interior runs of length $1$: $\rho_p=\rho_{p+1}=1$ for some $p$ with $2\le p$ and
$p+4\le k$ ($0$-indexed). -/
lemma valid_triple_expand {c : Bool} {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 0 < r) {t : ℕ}
    (h1 : IsValidPos (expand c ρ) t) (h2 : IsValidPos (expand c ρ) (t + 1))
    (h3 : IsValidPos (expand c ρ) (t + 2)) :
    ∃ p, 2 ≤ p ∧ p + 4 ≤ ρ.length ∧ ∃ hp : p + 1 < ρ.length, ρ[p] = 1 ∧ ρ[p + 1] = 1 := by
  obtain ⟨j, hj1, hj4, ht, hj, hρj⟩ := valid_pair_expand hpos h1 h2
  obtain ⟨j', -, hj4', ht', hj', hρj'⟩ := valid_pair_expand hpos h2 h3
  obtain rfl : j' = j + 1 := by
    lia [(psum_eq_psum_add_one hpos (i := j + 1) (j := j' + 1) hj (by lia) (by lia)).1]
  exact ⟨j + 1, by lia, by lia, hj', hρj, hρj'⟩

end NCMax

end
