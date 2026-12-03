module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import NCMax.Section3

import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Qify

/-!
# §4. A characterization of extremal set partitions

Let $\Lambda$ be a set partition of a finite set $S\subseteq\mathbb N$ with $n=\lvert S\rvert$.
Then $\Lambda$ is *extremal* (`IsExtremalS`) if it is $3$-noncrossing and
$\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)=\nu(n)$. Combining the identity of
Lemma 3.3 with the bound $0\le d(n)\le7$ for $d(n)=n(n+6)-12\nu(n)$, Proposition 4.1 lists
properties (i)–(vi) of extremal set partitions, and Proposition 4.2 shows that (ii)–(vi)
characterize them among $3$-noncrossing set partitions.

## Main definitions

* `dfun`: $d(n)=n(n+6)-12\nu(n)$.
* `IsExtremalS`: extremal set partitions of an arbitrary finite ground set $S\subseteq\mathbb N$.

## Main statements

* `lemma_4_3`: **Lemma 4.3.** $d(n)$ has period $6$.
* `lemma_4_4`: **Lemma 4.4.** $0\le d(n)\le7$.
* `prop_4_1_i`–`prop_4_1_vi`: **Proposition 4.1.** Let $n\ge2$ and let $\Lambda$ be extremal.
  Then
  (i) $\Lambda$ has no singletons;
  (ii) $s(X,Y)\le1$ for distinct parts $X,Y\in\Lambda$;
  (iii) $\ell_{\mathrm{odd}}(\Lambda)=1$ if $n$ is odd, and $\ell_{\mathrm{odd}}(\Lambda)=0$
  otherwise;
  (iv) $\lvert n-3\ell(\Lambda)\rvert\le2$, so
  $\ell(\Lambda)\in\{\lfloor n/3\rfloor,\lceil n/3\rceil\}$ (`prop_4_1_iv'`);
  (v) $G(\Lambda)$ is complete bipartite with parts of sizes
  $\lfloor\ell_{\mathrm{even}}(\Lambda)/2\rfloor$ and $\lceil\ell_{\mathrm{even}}(\Lambda)/2\rceil$;
  (vi) all maximal chains of $\Lambda$ have length $1$.
* `prop_4_2`: **Proposition 4.2.** Let $n\ge2$. A $3$-noncrossing set partition satisfying
  (ii)–(vi) of Proposition 4.1 is extremal.

## Implementation notes

* As a deliberate deviation from the paper, the results are stated for set partitions of an
  arbitrary finite set $S\subseteq\mathbb N$, with $n=\lvert S\rvert$. For $S=[n]$, `IsExtremalS`
  agrees with `IsExtremal n` (`isExtremal_iff_isExtremalS`).
* Lemma 4.4 is stated for $n\in\mathbb N$ rather than $n\in\mathbb Z$. Since
  $12\nu(n)\le n(n+6)$, the truncated subtraction in `dfun` is harmless.
* In (v), "complete bipartite with parts of sizes $\lfloor\ell_{\mathrm{even}}/2\rfloor$ and
  $\lceil\ell_{\mathrm{even}}/2\rceil$" is stated as a function `side` on the vertices of
  $G(\Lambda)$ (the even parts) such that $X\sim Y$ if and only if `side X ≠ side Y`, together
  with the sizes of the two sides. It is proved from the equality case of Turán's theorem in
  Mathlib (`SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph`) instead of Remark 1.1.2 of
  Zhao's book, which the paper cites.
* In (vi), a maximal chain of length at least $3$, with $i_0\in X$ and $i_1\in Y$, gives three
  consecutive valid positions of the color word of $X\cup Y$, hence two consecutive interior entries
  of $\mathsf{type}(X,Y)$ equal to $1$. Then (ii) forces
  $\mathsf{type}(X,Y)=(1,1,2,\dots,2,1,1,2,\dots,2,1,1)$ (`eq_special2`), so $\lvert X\rvert$ and
  $\lvert Y\rvert$ are both odd, contradicting (iii).
* The file also contains `lemma_3_1'`, the form of Lemma 3.1 stated in the paper.
-/

@[expose] public section

namespace NCMax

open Finset

variable {S : Finset ℕ}

/-- **Lemma 3.1**, in the form of the paper: if $\{X,Y\}\in E(\Lambda)$ (listed as the ordered
pair `p`), then $\lvert X\rvert$ and $\lvert Y\rvert$ are even. -/
theorem lemma_3_1' (Λ : Finpartition S) {p : Finset ℕ × Finset ℕ} (hp : p ∈ edgesE Λ) :
    Even p.1.card ∧ Even p.2.card := by
  unfold edgesE at hp
  obtain ⟨hpP, h1, -, hs⟩ := mem_filter.1 hp
  obtain ⟨hX, hY, hXY⟩ := mem_offDiag.1 (mem_filter.1 hpP).1
  exact lemma_3_1 Λ hX hY hXY h1 hs

/-! ### Lemmas 4.3 and 4.4 -/

/-- $d(n)=n(n+6)-12\nu(n)$. The subtraction in $\mathbb N$ is exact, since
$12\nu(n)\le n(n+6)$. -/
def dfun (n : ℕ) : ℕ := n * (n + 6) - 12 * nu n

/-- $d(n)=n(n+6)\bmod 12$. -/
lemma dfun_eq_mod (n : ℕ) : dfun n = n * (n + 6) % 12 := by
  unfold dfun nu
  lia [Nat.div_add_mod (n * (n + 6)) 12]

/-- **Lemma 4.3.** The function $d(n)=n(n+6)-12\nu(n)$ has period $6$: $d(n+6)=d(n)$. -/
theorem lemma_4_3 (n : ℕ) : dfun (n + 6) = dfun n := by
  rw [dfun_eq_mod, dfun_eq_mod,
    show (n + 6) * (n + 6 + 6) = n * (n + 6) + 12 * (n + 6) by ring, Nat.add_mul_mod_self_left]

/-- **Lemma 4.4.** $0\le d(n)\le7$, for $n\in\mathbb N$. The lower bound is automatic in
$\mathbb N$. -/
theorem lemma_4_4 (n : ℕ) : dfun n ≤ 7 := by
  rw [dfun_eq_mod, Nat.mul_mod, Nat.add_mod]
  have := Nat.mod_lt n (show 12 > 0 by norm_num)
  interval_cases n % 12 <;> simp

/-- $12\nu(n)+d(n)=n(n+6)$. -/
lemma twelve_mul_nu_add_dfun (n : ℕ) : 12 * nu n + dfun n = n * (n + 6) := by
  unfold dfun nu
  lia [Nat.div_mul_le_self (n * (n + 6)) 12]

/-- $\nu$ is strictly increasing on $n\ge1$: $\nu(n)<\nu(n+1)$. -/
lemma nu_lt_nu_succ {n : ℕ} (hn : 1 ≤ n) : nu n < nu (n + 1) := by
  have : (n + 1) * (n + 1 + 6) = n * (n + 6) + 2 * n + 7 := by ring
  lia [twelve_mul_nu_add_dfun n, twelve_mul_nu_add_dfun (n + 1), lemma_4_4 n, lemma_4_4 (n + 1)]

/-- If $1\le a<b$, then $\nu(a)<\nu(b)$. -/
lemma nu_lt_nu {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : nu a < nu b := by
  induction b with
  | zero => lia
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact (ih h).trans (nu_lt_nu_succ (by lia))
    · exact nu_lt_nu_succ ha

/-! ### Extremal set partitions of a general ground set -/

/-- A set partition $\Lambda$ of a finite set $S\subseteq\mathbb N$ is extremal if it is
$3$-noncrossing and
$\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)=\nu(\lvert S\rvert)$. For $S=[n]$
this is `IsExtremal n` (`isExtremal_iff_isExtremalS`). -/
def IsExtremalS (Λ : Finpartition S) : Prop :=
  IsThreeNoncrossing Λ ∧ (Arc Λ).card + mOdd (Arc Λ) = nu S.card

/-- For $\Lambda\vdash[n]$, `IsExtremal n Λ` is equivalent to `IsExtremalS Λ`, since
$\lvert[n]\rvert=n$. -/
lemma isExtremal_iff_isExtremalS {n : ℕ} (Λ : Finpartition (Icc 1 n)) :
    IsExtremal n Λ ↔ IsExtremalS Λ := by
  unfold IsExtremal IsExtremalS
  rw [Nat.card_Icc, Nat.add_sub_cancel]

variable {Λ : Finpartition S}

/-- In an extremal set partition, $m_{\mathrm{odd}}(\Lambda)=m(\Lambda)$ (by Theorem 1.2,
`upper_bound`). -/
lemma IsExtremalS.mOdd_eq (h : IsExtremalS Λ) : mOdd (Arc Λ) = m (Arc Λ) := by
  lia [upper_bound Λ h.1, mOdd_le_m (Arc Λ), h.2]

/-- In an extremal set partition, $\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda)=\nu(n)$. -/
lemma IsExtremalS.arc_add_m (h : IsExtremalS Λ) : (Arc Λ).card + m (Arc Λ) = nu S.card :=
  h.mOdd_eq ▸ h.2

/-- **Proposition 4.1 (i).** If $n\ge2$, an extremal set partition $\Lambda$ has no
singletons. -/
theorem prop_4_1_i (hn : 2 ≤ S.card) (h : IsExtremalS Λ) : ∀ X ∈ Λ.parts, X.card ≠ 1 := by
  intro X hX h1
  -- remove the singletons; the ground set loses at least one element
  set Λ' := removeSingletons Λ
  have hA := Arc_removeSingletons Λ
  have hub := upper_bound Λ' (by rw [IsThreeNoncrossing, hA]; exact h.1)
  rw [hA, h.arc_add_m] at hub
  set S' := (Λ.parts.filter fun X ↦ X.card ≠ 1).sup id
  obtain ⟨x, rfl⟩ := card_eq_one.1 h1
  have hxS' : x ∉ S' := fun hx ↦ by
    obtain ⟨Y, hY, hxY⟩ := mem_sup.1 hx
    obtain ⟨hY, hY1⟩ := mem_filter.1 hY
    exact hY1 (Λ.eq_of_mem_parts hY hX hxY (mem_singleton_self x) ▸ card_singleton x)
  have hcard : S'.card < S.card := card_lt_card
    ⟨(sup_mono (filter_subset _ _)).trans Λ.sup_parts.le,
      fun hss ↦ hxS' (hss (Λ.le hX (mem_singleton_self x)))⟩
  rcases Nat.eq_zero_or_pos S'.card with h0 | hpos
  · rw [h0, show nu 0 = nu 1 from rfl] at hub
    lia [nu_lt_nu le_rfl (show 1 < S.card by lia)]
  · lia [nu_lt_nu hpos hcard]

/-! ### Consequences of Lemma 3.3 -/

/-- For an extremal $\Lambda$ with $n\ge2$, the identity of Lemma 3.3 becomes
$$(n-3\ell(\Lambda))^2+3\ell_{\mathrm{odd}}(\Lambda)^2
  +3\left(\ell_{\mathrm{even}}(\Lambda)^2-4\lvert E(\Lambda)\rvert\right)
  +12\sum_{\{X,Y\}\in\binom{\Lambda}{2}}\sigma(X,Y)=d(n).$$
The four terms on the left are nonnegative (see `IsExtremalS.terms_le`). -/
lemma IsExtremalS.identity (hn : 2 ≤ S.card) (h : IsExtremalS Λ) :
    ((S.card : ℤ) - 3 * ell Λ) ^ 2 + 3 * (ellOdd Λ : ℤ) ^ 2 +
        3 * ((ellEven Λ : ℤ) ^ 2 - 4 * (edgesE Λ).card) +
        12 * ∑ p ∈ pairsOf Λ, sigma Λ p.1 p.2 = dfun S.card := by
  have hid := lemma_3_3 Λ (prop_4_1_i hn h)
  have h1' : ((Arc Λ).card : ℤ) + m (Arc Λ) = nu S.card := by exact_mod_cast h.arc_add_m
  have h2' : 12 * (nu S.card : ℤ) + dfun S.card = S.card * (S.card + 6) := by
    exact_mod_cast twelve_mul_nu_add_dfun S.card
  linarith

/-- For an extremal $\Lambda$ with $n\ge2$, the terms of `IsExtremalS.identity` satisfy
$\ell_{\mathrm{even}}(\Lambda)^2-4\lvert E(\Lambda)\rvert\ge0$ (Mantel's theorem) and
$\sum_{\{X,Y\}}\sigma(X,Y)\ge0$, and their weighted sum is at most $7$ (Lemma 4.4). -/
lemma IsExtremalS.terms_le (hn : 2 ≤ S.card) (h : IsExtremalS Λ) :
    0 ≤ (ellEven Λ : ℤ) ^ 2 - 4 * (edgesE Λ).card ∧
      0 ≤ ∑ p ∈ pairsOf Λ, sigma Λ p.1 p.2 ∧
      ((S.card : ℤ) - 3 * ell Λ) ^ 2 + 3 * (ellOdd Λ : ℤ) ^ 2 +
        3 * ((ellEven Λ : ℤ) ^ 2 - 4 * (edgesE Λ).card) +
        12 * ∑ p ∈ pairsOf Λ, sigma Λ p.1 p.2 ≤ 7 := by
  have hE : (4 : ℤ) * (edgesE Λ).card ≤ (ellEven Λ : ℤ) ^ 2 := by
    exact_mod_cast four_mul_card_edgesE_le Λ h.1
  refine ⟨by linarith, sum_nonneg fun p _ ↦ le_max_left _ _, ?_⟩
  rw [h.identity hn]
  exact_mod_cast lemma_4_4 S.card

/-- **Proposition 4.1 (ii).** Let $n\ge2$ and let $\Lambda$ be extremal. For distinct parts
$X,Y\in\Lambda$, $s(X,Y)\le1$. -/
theorem prop_4_1_ii (hn : 2 ≤ S.card) (h : IsExtremalS Λ) {X Y : Finset ℕ} (hX : X ∈ Λ.parts)
    (hY : Y ∈ Λ.parts) (hXY : X ≠ Y) : slack Λ X Y ≤ 1 := by
  obtain ⟨hE, hσ, hsum⟩ := h.terms_le hn
  have hσ1 : ∑ p ∈ pairsOf Λ, sigma Λ p.1 p.2 = 0 := le_antisymm (Int.lt_add_one_iff.1
    (by linarith [sq_nonneg ((S.card : ℤ) - 3 * ell Λ), sq_nonneg (ellOdd Λ : ℤ)])) hσ
  -- the pair `{X, Y}` appears in `pairsOf Λ` in some order
  have key : ∀ {A B : Finset ℕ}, (A, B) ∈ pairsOf Λ → slack Λ A B ≤ 1 := fun hAB ↦ by
    have h0 := (sum_eq_zero_iff_of_nonneg fun p _ ↦ le_max_left 0 _).1 hσ1 _ hAB
    dsimp only [sigma] at h0
    exact_mod_cast Int.ceil_le.1 (show ⌈slack Λ _ _⌉ ≤ 1 by lia [max_eq_left_iff.1 h0])
  rcases lt_or_gt_of_ne (min_ne_of_disjoint (Λ.nonempty_of_mem_parts hX)
    (Λ.disjoint hX hY hXY)) with hlt | hlt
  · exact key (mem_filter.2 ⟨mem_offDiag.2 ⟨hX, hY, hXY⟩, hlt⟩)
  · rw [slack_comm]; exact key (mem_filter.2 ⟨mem_offDiag.2 ⟨hY, hX, hXY.symm⟩, hlt⟩)

/-- $n\equiv\ell_{\mathrm{odd}}(\Lambda)\pmod 2$. -/
lemma card_mod_two_eq (Λ : Finpartition S) : S.card % 2 = ellOdd Λ % 2 := by
  rw [← Λ.sum_card_parts, ellOdd, Finset.sum_nat_mod, card_eq_sum_ones, Finset.sum_nat_mod,
    sum_filter]
  congr 1
  refine sum_congr rfl fun X _ ↦ ?_
  rcases Nat.even_or_odd X.card with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.2 he)]; simp [Nat.even_iff.1 he]
  · rw [ite_eq_left ho, Nat.odd_iff.1 ho]

/-- **Proposition 4.1 (iii).** Let $n\ge2$ and let $\Lambda$ be extremal. If $n$ is odd, then
$\ell_{\mathrm{odd}}(\Lambda)=1$; otherwise $\ell_{\mathrm{odd}}(\Lambda)=0$. -/
theorem prop_4_1_iii (hn : 2 ≤ S.card) (h : IsExtremalS Λ) :
    ellOdd Λ = if Odd S.card then 1 else 0 := by
  obtain ⟨hE, hσ, hsum⟩ := h.terms_le hn
  have hle : ellOdd Λ ≤ 1 := by
    zify
    nlinarith [sq_nonneg ((S.card : ℤ) - 3 * ell Λ)]
  have := card_mod_two_eq Λ
  split_ifs with ho
  · lia [Nat.odd_iff.1 ho]
  · lia [Nat.even_iff.1 (Nat.not_odd_iff_even.1 ho)]

/-- **Proposition 4.1 (iv).** Let $n\ge2$ and let $\Lambda$ be extremal. Then
$\lvert n-3\ell(\Lambda)\rvert\le2$. -/
theorem prop_4_1_iv (hn : 2 ≤ S.card) (h : IsExtremalS Λ) :
    |(S.card : ℤ) - 3 * ell Λ| ≤ 2 := by
  obtain ⟨hE, hσ, hsum⟩ := h.terms_le hn
  have hle : ((S.card : ℤ) - 3 * ell Λ) ^ 2 ≤ 7 := by linarith [sq_nonneg (ellOdd Λ : ℤ)]
  rw [abs_le]
  constructor <;> nlinarith

/-- **Proposition 4.1 (iv)**, second form:
$\ell(\Lambda)\in\{\lfloor n/3\rfloor,\lceil n/3\rceil\}$, where $\lceil n/3\rceil$ is written as
$\lfloor(n+2)/3\rfloor$. -/
theorem prop_4_1_iv' (hn : 2 ≤ S.card) (h : IsExtremalS Λ) :
    ell Λ = S.card / 3 ∨ ell Λ = (S.card + 2) / 3 := by
  lia [abs_le.1 (prop_4_1_iv hn h)]

/-! ### Proposition 4.1 (v) -/

open SimpleGraph

/-- Two vertices $v,w$ of the Turán graph $T(n,2)$ are adjacent if and only if
$v\not\equiv w\pmod 2$. -/
lemma turanGraph_two_adj_iff {n : ℕ} (v w : Fin n) :
    (turanGraph n 2).Adj v w ↔ (v : ℕ) % 2 ≠ (w : ℕ) % 2 := by
  rw [turanGraph_adj]

/-- Among $0,\dots,n-1$ there are $\lceil n/2\rceil$ even and $\lfloor n/2\rfloor$ odd
numbers. -/
lemma card_filter_mod_two (n : ℕ) :
    ((range n).filter fun i ↦ i % 2 = 0).card = (n + 1) / 2 ∧
      ((range n).filter fun i ↦ i % 2 = 1).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert, filter_insert]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [ite_eq_left h, ite_eq_right (by lia), card_insert_of_notMem (by simp)]
      lia
    · rw [ite_eq_right (by lia), ite_eq_left h, card_insert_of_notMem (by simp)]
      lia

/-- The counts of `card_filter_mod_two`, over `Fin n`. -/
lemma card_fin_filter_mod_two (n b : ℕ) :
    (univ.filter fun i : Fin n ↦ (i : ℕ) % 2 = b).card =
      ((range n).filter fun i ↦ i % 2 = b).card := by
  refine card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun i _ j _ h ↦ Fin.ext h)
    (fun i hi ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_range] at hi ⊢
    exact ⟨i.isLt, hi⟩
  · simp only [mem_filter, mem_range] at hi
    exact ⟨⟨i, hi.1⟩, by simpa using hi.2, rfl⟩

/-- **Proposition 4.1 (v).** Let $n\ge2$ and let $\Lambda$ be extremal. Then $G(\Lambda)$ is
a complete bipartite graph with parts of sizes $\lceil\ell_{\mathrm{even}}(\Lambda)/2\rceil$ and
$\lfloor\ell_{\mathrm{even}}(\Lambda)/2\rfloor$. That is, there is a function `side` on the
vertices of $G(\Lambda)$ (the even parts) such that $X\sim Y$ if and only if `side X ≠ side Y`,
with $\lceil\ell_{\mathrm{even}}(\Lambda)/2\rceil$ vertices on the side `false` and
$\lfloor\ell_{\mathrm{even}}(\Lambda)/2\rfloor$ on the side `true`. -/
theorem prop_4_1_v (hn : 2 ≤ S.card) (h : IsExtremalS Λ) :
    ∃ side : {X // X ∈ evenParts Λ} → Bool,
      (∀ X Y, (graphG Λ).Adj X Y ↔ side X ≠ side Y) ∧
      (univ.filter fun X ↦ side X = false).card = (ellEven Λ + 1) / 2 ∧
      (univ.filter fun X ↦ side X = true).card = ellEven Λ / 2 := by
  classical
  obtain ⟨hE, hσ, hsum⟩ := h.terms_le hn
  have hle : (ellEven Λ : ℤ) ^ 2 - 4 * (edgesE Λ).card ≤ 2 := by
    linarith [sq_nonneg ((S.card : ℤ) - 3 * ell Λ), sq_nonneg (ellOdd Λ : ℤ)]
  -- `|E(Λ)| = ⌊ℓ_even² / 4⌋`, the equality case of Mantel's theorem
  have hcard : (graphG Λ).edgeFinset.card =
      turanNumber (Fintype.card {X // X ∈ evenParts Λ}) 2 := by
    rw [SimpleGraph.turanNumber_two, Fintype.card_coe, ← card_edgesE_eq Λ]
    rw [← Nat.cast_pow] at hle hE
    change _ = (ellEven Λ) ^ 2 / 4
    lia
  obtain ⟨f⟩ := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph (by norm_num)).1
    ⟨lemma_3_2 Λ h.1, fun H _ hH ↦ hcard ▸ hH.card_edgeFinset_le⟩
  refine ⟨fun X ↦ decide (((f X : Fin _) : ℕ) % 2 = 1), fun X Y ↦ ?_, ?_, ?_⟩
  · rw [← f.map_adj_iff, turanGraph_two_adj_iff]
    rcases Nat.mod_two_eq_zero_or_one (f X : ℕ) with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one (f Y : ℕ) with hy | hy <;> simp [hx, hy]
  all_goals
    rw [show ellEven Λ = Fintype.card {X // X ∈ evenParts Λ} from (Fintype.card_coe _).symm]
    first
    | rw [← (card_filter_mod_two _).1]
    | rw [← (card_filter_mod_two _).2]
    rw [← card_fin_filter_mod_two]
    refine card_bij (fun X _ ↦ f X) (fun X hX ↦ ?_) (fun X _ Y _ hXY ↦ f.injective hXY)
      (fun i hi ↦ ⟨f.symm i, ?_, by simp⟩)
    · simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not,
        decide_eq_true_eq] at hX ⊢
      lia
    · simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not,
        decide_eq_true_eq, RelIso.apply_symm_apply] at hi ⊢
      lia

/-! ### Proposition 4.1 (vi) -/

/-- The entries of $(1,1,2^a,1,1,2^b,1,1)$, where $2^a$ denotes $a$ copies of $2$: the entry
of ($0$-based) index $i$ is $2$ if $2\le i<a+2$ or $a+4\le i<a+b+4$, and $1$ otherwise. -/
lemma special2_getD (a b i : ℕ) (hi : i < a + b + 6) :
    ([1, 1] ++ List.replicate a 2 ++ [1, 1] ++ List.replicate b 2 ++ [1, 1]).getD i 0 =
      if 2 ≤ i ∧ i < a + 2 then 2 else if a + 4 ≤ i ∧ i < a + b + 4 then 2 else 1 := by
  rw [show [1, 1] ++ List.replicate a 2 ++ [1, 1] ++ List.replicate b 2 ++ [1, 1] =
    [1, 1] ++ List.replicate a 2 ++ ([1, 1] ++ List.replicate b 2 ++ [1, 1]) by simp,
    getD_11_rep, special_getD b (i - a - 2) (by lia)]
  split_ifs <;> lia

/-- The equality case in the proof of Proposition 4.1 (vi). Let $\rho=(\rho_1,\dots,\rho_k)$
have positive entries, two of which are consecutive $1$s among $\rho_3,\dots,\rho_{k-2}$: here
$\rho_{p+1}=\rho_{p+2}=1$, i.e. `ρ[p] = ρ[p + 1] = 1` with $0$-based indices. If
$\sum_i\rho_i\le4+2m$, where $m$ is the formula of Lemma 2.2 (`lemma_2_2`) for $m(X,Y)$
(`mFormula ρ`), then $\rho=(1,1,2^{p-2},1,1,2^{k-p-4},1,1)$, where $2^m$ denotes $m$ copies of
$2$. -/
lemma eq_special2 (ρ : List ℕ) (hpos : ∀ r ∈ ρ, 0 < r) {p : ℕ} (hp2 : 2 ≤ p)
    (hp4 : p + 4 ≤ ρ.length) (hp : p + 1 < ρ.length) (hρp : ρ[p] = 1) (hρp' : ρ[p + 1] = 1)
    (hsum : ρ.sum ≤ 4 + 2 * mFormula ρ) :
    ρ = [1, 1] ++ List.replicate (p - 2) 2 ++ [1, 1] ++ List.replicate (ρ.length - p - 4) 2 ++
      [1, 1] := by
  obtain ⟨m, hm⟩ : ∃ m, ρ.length = m + 4 := ⟨ρ.length - 4, by lia⟩
  have g := one_le_getD hpos
  have gp : ρ.getD p 0 = 1 := by rwa [List.getD_eq_getElem _ _ (by lia)]
  have gp' : ρ.getD (p + 1) 0 = 1 := by rwa [List.getD_eq_getElem _ _ hp]
  rw [mFormula_of_length hm, sum_split ρ m hm] at hsum
  set I := Ico 2 (m + 2)
  set c := (I.filter fun j ↦ 2 ≤ ρ.getD j 0).card
  set u := (I.filter fun j ↦ ¬ 2 ≤ ρ.getD j 0).card
  have hcu : c + u = m := by
    lia [card_filter_add_card_filter_not (s := I) (fun j ↦ 2 ≤ ρ.getD j 0),
      (by simp [I] : I.card = m)]
  -- the minorant `min(ρ_j, 2)` in the interior
  set h : ℕ → ℕ := fun j ↦ if 2 ≤ ρ.getD j 0 then 2 else 1
  have hle : ∀ j ∈ I, h j ≤ ρ.getD j 0 := fun j hj ↦ by
    simp only [h]; split_ifs <;> lia [g j (by simp only [I, mem_Ico] at hj; lia)]
  have hsumh : ∑ j ∈ I, h j = 2 * c + u := by
    simp only [h]; rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]; ring
  have hs := sum_le_sum hle
  have hpu : {p, p + 1} ⊆ I.filter fun j ↦ ¬ 2 ≤ ρ.getD j 0 := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter, I, mem_Ico]
    lia
  have hu2 : 2 ≤ u := card_pair (by lia : p ≠ p + 1) ▸ card_le_card hpu
  have h0 := g 0 (by lia); have h1 := g 1 (by lia)
  have h2 := g (m + 2) (by lia); have h3 := g (m + 3) (by lia)
  have hterm := (sum_eq_sum_iff_of_le hle).1 (by lia)
  have hfil : (I.filter fun j ↦ ¬ 2 ≤ ρ.getD j 0) = {p, p + 1} :=
    (eq_of_subset_of_card_le hpu (by rw [card_pair (by lia)]; lia)).symm
  refine List.ext_getElem (by simp; lia) fun i hi hi' ↦ ?_
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hi', hm,
    special2_getD (p - 2) (m + 4 - p - 4) i (by lia)]
  by_cases hI : i ∈ I
  · by_cases hpi : i = p ∨ i = p + 1
    · rw [ite_eq_right (by lia), ite_eq_right (by lia)]
      rcases hpi with rfl | rfl <;> assumption
    · have h2i : 2 ≤ ρ.getD i 0 := by
        by_contra hc
        have : i ∈ ({p, p + 1} : Finset ℕ) := hfil ▸ mem_filter.2 ⟨hI, hc⟩
        simp only [mem_insert, mem_singleton] at this; lia
      have := hterm i hI
      simp only [h, ite_eq_left h2i] at this
      simp only [I, mem_Ico] at hI
      rw [← this]
      split_ifs <;> lia
  · simp only [I, mem_Ico] at hI
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
    rcases (show i = 0 ∨ i = 1 ∨ i = m + 2 ∨ i = m + 3 by lia) with rfl | rfl | rfl | rfl <;>
      lia

/-- Each color occurs an odd number of times in the two-colored word with run lengths
$(1,1,2^a,1,1,2^b,1,1)$ whose first run has color $c$, where $2^m$ denotes $m$ copies of
$2$. -/
lemma odd_count_expand_special2 (x c : Bool) (a b : ℕ) :
    Odd ((expand c ([1, 1] ++ List.replicate a 2 ++ [1, 1] ++ List.replicate b 2 ++ [1, 1])).count
      x) := by
  have h2 : ∀ c', (expand c' [1, 1]).count x = 1 := fun c' ↦ by cases x <;> cases c' <;> rfl
  rw [expand_append, expand_append, expand_append, expand_append]
  simp only [List.count_append, h2]
  obtain ⟨k1, hk1⟩ := even_count_expand_replicate_two x (runColor c [1, 1].length) a
  obtain ⟨k2, hk2⟩ := even_count_expand_replicate_two x
    (runColor c ([1, 1] ++ List.replicate a 2 ++ [1, 1]).length) b
  rw [hk1, hk2]
  exact ⟨k1 + k2 + 1, by ring⟩

/-- If $m_{\mathrm{odd}}(A)=m(A)$, every maximal chain of $A$ has odd length. -/
lemma odd_of_mOdd_eq_m {A : Finset (ℕ × ℕ)} (h : mOdd A = m A) {l : List ℕ}
    (hl : IsMaxChain A l) : Odd (chainLength l) := by
  rw [m_eq_card_maxChains, mOdd, ncard_maxChain_eq_card_filter A (fun l ↦ Odd (chainLength l))]
    at h
  exact filter_card_eq h l ((mem_maxChains A).2 hl)

/-- Two distinct parts of odd size give $\ell_{\mathrm{odd}}(\Lambda)\ge2$. -/
private lemma two_le_ellOdd {X Y : Finset ℕ} (hX : X ∈ Λ.parts) (hY : Y ∈ Λ.parts)
    (hXY : X ≠ Y) (oX : Odd X.card) (oY : Odd Y.card) : 2 ≤ ellOdd Λ := by
  rw [ellOdd, ← card_pair hXY]
  exact card_le_card (by simp [insert_subset_iff, hX, hY, oX, oY])

/-- **Proposition 4.1 (vi).** Let $n\ge2$ and let $\Lambda$ be extremal. Then all maximal
chains of $\Lambda$ have length $1$. -/
theorem prop_4_1_vi (hn : 2 ≤ S.card) (h : IsExtremalS Λ) {l : List ℕ}
    (hl : IsMaxChain (Arc Λ) l) : chainLength l = 1 := by
  obtain ⟨k, hk⟩ := odd_of_mOdd_eq_m h.mOdd_eq hl
  have hlen := hl.1.1
  by_contra hne
  have h6 : 6 ≤ l.length := by unfold chainLength at hk hne; lia
  -- the parts `X ∋ i₀` and `Y ∋ i₁`
  obtain ⟨X, hX, Y, hY, hXY, h0, h1⟩ := hl.1.part_ne Λ
  have hd : Disjoint X Y := Λ.disjoint hX hY hXY
  have hc := hl.1.restrict_pair Λ hX hY (Or.inl ⟨h0, h1⟩)
  -- three consecutive crossings give three consecutive valid positions
  have cross : ∀ i (_ : i + 3 < l.length), ∃ t, ∃ ht : t + 1 < (pairList X Y).length,
      (pairList X Y)[t] = l[i + 1] ∧ (pairList X Y)[t + 1] = l[i + 2] ∧
        IsValidPos (pairWord X Y) t := fun i hi ↦
    crossing_pos hd (hc.getElem_mem i (by lia)) (hc.getElem_mem (i + 1) (by lia))
      (hc.lt (by lia) (by lia)) (hc.lt (by lia) (by lia)) (hc.lt (by lia) (by lia))
  obtain ⟨t, ht, e1, e2, v1⟩ := cross 0 (by lia)
  obtain ⟨t', ht', e1', e2', v2⟩ := cross 1 (by lia)
  obtain ⟨t'', ht'', e1'', e2'', v3⟩ := cross 2 (by lia)
  obtain rfl : t' = t + 1 := pairList_getElem_inj (by lia) (by lia) (e1'.trans e2.symm)
  obtain rfl : t'' = t + 1 + 1 :=
    pairList_getElem_inj (by lia) (by lia) (e1''.trans e2'.symm)
  have hw := eq_expand_runs (pairWord X Y)
  rw [hw] at v1 v2 v3
  obtain ⟨p, hp2, hp4, hp, hρp, hρp'⟩ := valid_triple_expand (runs_pos _) v1 v2 v3
  -- `Σ ρ = |X| + |Y| ≤ 4 + 2 m(X, Y)` by (ii)
  have hm : mPair Λ X Y = mFormula (pairType X Y) := lemma_2_2 Λ hX hY hXY
  have hsum : (pairType X Y).sum ≤ 4 + 2 * mFormula (pairType X Y) := by
    rw [sum_pairType hd, ← hm]
    qify
    linarith [card_add_card_eq_slack Λ X Y, prop_4_1_ii hn h hX hY hXY]
  have hspec := eq_special2 (pairType X Y) (runs_pos _) hp2 hp4 hp hρp hρp' hsum
  rw [← pairType, hspec] at hw
  -- `|X|` and `|Y|` are both odd, contradicting (iii)
  have oX : Odd X.card := by
    rw [← count_true_pairWord (Y := Y), hw]; exact odd_count_expand_special2 _ _ _ _
  have oY : Odd Y.card := by
    rw [← count_false_pairWord hd, hw]; exact odd_count_expand_special2 _ _ _ _
  have h3 := prop_4_1_iii hn h
  split_ifs at h3 <;> lia [two_le_ellOdd hX hY hXY oX oY]

/-! ### Proposition 4.2 -/

/-- If $\lvert X\rvert=1$, then $\mathsf{type}(X,Y)$ has at most $3$ parts, so $m(X,Y)=0$ by
Lemma 2.2 (`lemma_2_2`). -/
lemma pairType_length_le_three {X Y : Finset ℕ} (hX : X.card = 1) :
    (pairType X Y).length ≤ 3 := by
  by_contra hk
  have hw := eq_expand_runs (pairWord X Y)
  have hpos := runs_pos (pairWord X Y)
  rw [← pairType] at hw hpos
  have hc := count_true_pairWord (X := X) (Y := Y)
  rw [hw, hX] at hc
  obtain ⟨r0, r1, r2, r3, rest, he⟩ : ∃ r0 r1 r2 r3 rest,
      pairType X Y = r0 :: r1 :: r2 :: r3 :: rest := by
    match h : pairType X Y, hk with
    | r0 :: r1 :: r2 :: r3 :: rest, _ => exact ⟨_, _, _, _, _, rfl⟩
    | [], hk => simp at hk
    | [_], hk => simp at hk
    | [_, _], hk => simp at hk
    | [_, _, _], hk => simp at hk
  rw [he] at hc hpos
  generalize (pairWord X Y).headD false = c at hc
  simp only [count_expand_cons] at hc
  cases c <;> simp at hc <;>
    lia [hpos r0 (by simp), hpos r1 (by simp), hpos r2 (by simp), hpos r3 (by simp)]

/-- **Proposition 4.2.** Let $n\ge2$ and let $\Lambda$ be a $3$-noncrossing set partition
satisfying properties (ii)–(vi) of Proposition 4.1, in the form of `prop_4_1_ii`–`prop_4_1_vi`.
Then $\Lambda$ is extremal. -/
theorem prop_4_2 (hn : 2 ≤ S.card) (hΛ : IsThreeNoncrossing Λ)
    (hii : ∀ X ∈ Λ.parts, ∀ Y ∈ Λ.parts, X ≠ Y → slack Λ X Y ≤ 1)
    (hiii : ellOdd Λ = if Odd S.card then 1 else 0)
    (hiv : |(S.card : ℤ) - 3 * ell Λ| ≤ 2)
    (hv : ∃ side : {X // X ∈ evenParts Λ} → Bool,
      (∀ X Y, (graphG Λ).Adj X Y ↔ side X ≠ side Y) ∧
      (univ.filter fun X ↦ side X = false).card = (ellEven Λ + 1) / 2 ∧
      (univ.filter fun X ↦ side X = true).card = ellEven Λ / 2)
    (hvi : ∀ l, IsMaxChain (Arc Λ) l → chainLength l = 1) : IsExtremalS Λ := by
  classical
  have hodd1 : ellOdd Λ ≤ 1 := by split_ifs at hiii <;> lia
  -- no singletons
  have hns : ∀ X ∈ Λ.parts, X.card ≠ 1 := by
    intro X hX hX1
    -- every other part has exactly two elements
    have hother : ∀ Y ∈ Λ.parts, Y ≠ X → Y.card = 2 := by
      intro Y hY hYX
      have hYeven : Even Y.card := Nat.not_odd_iff_even.1 fun hYo ↦ by
        lia [two_le_ellOdd hX hY hYX.symm (hX1 ▸ odd_one) hYo]
      have hm : mPair Λ X Y = 0 := by
        rw [lemma_2_2 Λ hX hY hYX.symm, ite_eq_right]
        lia [pairType_length_le_three (Y := Y) hX1]
      have hs := hii X hX Y hY hYX.symm
      unfold slack at hs
      rw [hm, hX1] at hs
      have : Y.card ≤ 3 := by qify; push_cast at hs; linarith
      obtain ⟨k, hk⟩ := hYeven
      lia [(Λ.nonempty_of_mem_parts hY).card_pos]
    -- then `n = 2ℓ - 1`, and (iv) forces `ℓ = 1`
    have hsum : S.card + 1 = 2 * ell Λ := by
      rw [← Λ.sum_card_parts, ell, ← sum_erase_add _ _ hX, hX1,
        sum_congr rfl fun Y hY ↦ hother Y (mem_of_mem_erase hY) (ne_of_mem_erase hY),
        sum_const, smul_eq_mul, card_erase_of_mem hX]
      lia [card_pos.2 ⟨X, hX⟩]
    lia [abs_le.1 hiv]
  -- the identity of Lemma 3.3, with every term bounded
  have hid := lemma_3_3 Λ hns
  have hσ : ∑ p ∈ pairsOf Λ, sigma Λ p.1 p.2 = 0 := sum_eq_zero fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 (mem_filter.1 hp).1
    unfold sigma
    lia [Int.ceil_le.2 (by exact_mod_cast hii _ h1 _ h2 h3)]
  have hE : (ellEven Λ : ℤ) ^ 2 - 4 * (edgesE Λ).card ≤ 1 := by
    obtain ⟨side, hadj, ha, hb⟩ := hv
    have hdeg : ∀ v, (graphG Λ).degree v =
        if side v then (univ.filter fun X ↦ side X = false).card
        else (univ.filter fun X ↦ side X = true).card := fun v ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      split_ifs with hv <;> congr 1 <;> ext w <;>
        simp only [mem_filter, mem_univ, true_and, hadj, hv] <;> cases side w <;> simp
    have h2 := (graphG Λ).sum_degrees_eq_twice_card_edges
    simp only [hdeg] at h2
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h2
    have e2 : (univ.filter fun v ↦ ¬ side v = true) = univ.filter fun X ↦ side X = false := by
      ext; simp
    rw [e2, ha, hb] at h2
    rw [card_edgesE_eq Λ]
    have : ((ellEven Λ / 2) * ((ellEven Λ + 1) / 2) : ℕ) = (graphG Λ).edgeFinset.card := by
      ring_nf at h2 ⊢; lia
    rw [← this]
    obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' (ellEven Λ)
    · rw [hq, show 2 * q / 2 = q by lia, show (2 * q + 1) / 2 = q by lia]
      push_cast; nlinarith
    · rw [hq, show (2 * q + 1) / 2 = q by lia, show (2 * q + 1 + 1) / 2 = q + 1 by lia]
      push_cast; nlinarith
  have hodd2 : (ellOdd Λ : ℤ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by exact_mod_cast hodd1)
  have hsq : ((S.card : ℤ) - 3 * ell Λ) ^ 2 ≤ 4 := by nlinarith [abs_le.1 hiv]
  rw [hσ] at hid
  -- so `12(|Arc| + m) ≥ n(n+6) - 10 > 12 ν(n) - 12`
  have hge : nu S.card ≤ (Arc Λ).card + m (Arc Λ) := by
    have : (12 : ℤ) * nu S.card + dfun S.card = S.card * (S.card + 6) := by
      exact_mod_cast twelve_mul_nu_add_dfun S.card
    have : (dfun S.card : ℤ) ≤ 7 := by exact_mod_cast lemma_4_4 S.card
    zify
    linarith
  -- `m_odd = m` by (vi)
  have hmodd : mOdd (Arc Λ) = m (Arc Λ) := by
    rw [m_eq_card_maxChains, mOdd, ncard_maxChain_eq_card_filter, filter_true_of_mem]
    exact fun l hl ↦ hvi l ((mem_maxChains _).1 hl) ▸ odd_one
  exact ⟨hΛ, by lia [upper_bound Λ hΛ]⟩

end NCMax

end
