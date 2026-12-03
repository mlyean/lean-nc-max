module

public import NCMax.Section7

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import NCMax.Basic.FromArcs

/-!
# §8. Parameterizing extremal set partitions

This file parameterizes the extremal set partitions $\Lambda\vdash[n]$, $n\ge8$, by weak
compositions of $n$ of length $5$, and counts them (Table 1). Together with `NCMax.SmallCases`
this proves Theorem 1.3.

For a (weak) composition $\lambda=(\lambda_1,\dots,\lambda_{r+1})$ let
$\mu_k=\min(\lambda_k,\lambda_{k+1})$ for $1\le k\le r$ (equation (5) of the paper) and
$\nu_k=\mu_{k-1}+\mu_k-\lambda_k$ for $2\le k\le r$ (equation (6)). The arc formula (4) of
Proposition 8.1 is
$$\mathsf{Arc}(\Lambda)=\bigcup_{k=1}^{r}R_k,\qquad
  R_k=\{(\lambda_1+\dots+\lambda_{k-1}+1+i,\ \lambda_1+\dots+\lambda_{k+1}-i)\mid
  0\le i<\mu_k\},$$
where $R_k$ is the $k$-th rainbow.

The proof goes as follows. By Proposition 8.1 an extremal $\Lambda$ satisfies (4) for a unique
composition $\lambda_\Lambda$ with $r\ge3$. Lemmas 8.3 and 8.4 compute
$\lvert\mathsf{Arc}(\Lambda)\rvert$ and $m_{\mathrm{odd}}(\Lambda)$ from (4), and with the
algebraic identity of Lemma 8.5 this gives the identity (7) in the proof of Lemma 8.6:
$$n(n+6)-12\bigl(\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)\bigr)
  =4q(D_1,D_2)+3\overline N^2
  +12\sum_{2\le j<k\le r,\ j\equiv k\pmod{2}}(\mu_{j-1}\mu_k-\nu_j\nu_k).$$
For extremal $\Lambda$ the left-hand side is $d(n)\le7$, so the last sum vanishes (Lemma 8.6) and
$r\le4$ (Lemma 8.7). Padding $\lambda_\Lambda$ with a zero if $r=3$ gives a unique weak composition
of length $5$ (Lemma 8.9), which is determined by $(D_1,D_2,\overline N,\lambda_1)$, and
$(D_1,D_2,\overline N)$ satisfies conditions (i)–(v) (Lemmas 8.10 and 8.11). Conversely, each
such weak composition gives an extremal set partition (Lemma 8.12). Counting these weak
compositions gives $K_n=n/\gcd(n,6)$ for $n\ge8$.

## Main definitions

* `lam`, `mu`, `nuK`: $\lambda_k$, $\mu_k$ and $\nu_k$ of a list $\lambda$.
* `rainbowArcs`, `compArcs`: the rainbow $R_k$, and the right-hand side of (4).
* `binom2`, `qform`: $\binom{a}{2}$ for $a\in\mathbb Z$, and $q(x,y)=x^2-xy+y^2$.
* `compOf`: the composition $\lambda_\Lambda$ of Proposition 8.1.
* `M1`, `M2`, `Nsum`, `Nbar`, `D1`, `D2`, `crossSum`: the quantities $M_1$, $M_2$, $N$,
  $\overline N$, $D_1$, $D_2$ of Lemma 8.5 for a weak composition, and the last sum in (7).
* `P1`, `P2`, `CondD`: conditions (P1) and (P2) of Lemma 8.9, and (i)–(v) of Lemma 8.10.
* `Delta`: $\Delta(u,D_1,D_2,\overline N)$ of Lemma 8.11.
* `validComps`: the weak compositions of length $5$ with (P1), (P2) and (i)–(v).
* `quads`, `rowC`, `rowG`, `rows`: the entries of Table 1.

## Main statements

* `prop_8_1`: **Proposition 8.1.** An extremal $\Lambda\vdash[n]$, $n\ge8$, satisfies (4) for a
  unique composition $\lambda\vDash n$ with $r\ge3$; moreover $\lambda_1\le\lambda_2$ and
  $\lambda_r\ge\lambda_{r+1}$.
* `lemma_8_3`: **Lemma 8.3.** For $\lambda\vDash n$ there is a unique $\Lambda_\lambda\vdash[n]$
  with arcs (4); it is $3$-noncrossing and has no $2$-chains.
* `lemma_8_4`: **Lemma 8.4.** $\lvert\mathsf{Arc}(\Lambda_\lambda)\rvert=\sum_{k=1}^{r}\mu_k$ and
  $m_{\mathrm{odd}}(\Lambda_\lambda)=m(\Lambda_\lambda)
  =\sum_{k=2}^{r}\bigl(\mu_{k-1}\mu_k-\binom{\nu_k+1}{2}\bigr)$.
* `lemma_8_5`: **Lemma 8.5.** The identity for sequences $(\mu_k)$ and $(\nu_k)$.
* `identity_comp_2`: the identity (7).
* `lemma_8_6`: **Lemma 8.6.** For extremal $\Lambda$ and $\lambda=\lambda_\Lambda$,
  $\nu_j=\mu_{j-1}$ for $2\le j\le r-2$ and $\nu_k=\mu_k$ for $4\le k\le r$.
* `lemma_8_7`: **Lemma 8.7.** An extremal set partition has at most $4$ rainbows.
* `lemma_8_9`: **Lemma 8.9.** An extremal $\Lambda$ has a unique weak composition of length $5$
  with (P1)–(P3).
* `lemma_8_10`, `lemma_8_11`: **Lemmas 8.10 and 8.11.** Formulas for this weak composition in
  terms of $n$, $\lambda_1$, $D_1$, $D_2$, $\overline N$, and conditions (i)–(v).
* `lemma_8_12`: **Lemma 8.12.** Conversely, a weak composition of length $5$ with (P1) and
  (i)–(v) gives an extremal set partition.
* `K_eq_ncard_validComps`: $K_n$ is the number of elements of `validComps n`, for $n\ge8$.
* `ncard_validComps`: **Table 1.** `validComps n` has $n/\gcd(n,6)$ elements, for $n\ge8$.
* `K_large`: **Theorem 1.3** for $n\ge8$: $K_n=n/\gcd(n,6)$.

## Implementation notes

* As in the paper, §8 is stated for set partitions of $[n]$, i.e. `Finpartition (Icc 1 n)`. The
  standing assumption "$n\ge8$ and $\Lambda$ extremal" is a pair of hypotheses `hn`, `h`.
* Compositions $\lambda=(\lambda_1,\dots,\lambda_{r+1})$ are lists `la : List ℕ`, so
  $r$ is `la.length - 1`. Entries are $1$-indexed through `lam`, and $\lambda_1+\dots+\lambda_k$
  is `psum la k`. Zero entries are allowed, which covers weak compositions; a composition is a
  list with positive entries. Lemmas 8.3 and 8.4 are proved for every list.
* Equation numbers refer to the paper: (4) is the arc formula of Proposition 8.1, (5) and (6)
  define $\mu_k$ and $\nu_k$, and (7) is the identity in the proof of Lemma 8.6.
* *Proposition 8.1.* Uniqueness reads the partial sums of $\lambda$ off the outer arcs
  (`oa_ob_compArcs`). The bounds $\lambda_1\le\lambda_2$ and $\lambda_r\ge\lambda_{r+1}$ come from
  the last arc of the first and of the last rainbow (`lemma_7_10_key`).
* *Lemma 8.5* is proved by induction on $r$, not by the direct computation of the paper.
* *Lemma 8.6.* Here $\nu_k\ge0$ (`nuK_nonneg`) uses the singleton argument of the paper together
  with Proposition 4.1 (i). The vanishing of the summands is `cross_terms_zero`.
* *Lemma 8.7* is stated as "at most $4$ rainbows", i.e. `{R | IsRainbow Λ R}.ncard ≤ 4`.
* *Lemma 8.9.* For uniqueness: the zeros of $\lambda$ can only be at the ends, removing them does
  not change (4), and $\Lambda$ has at most $\ell-1$ outer arcs if $\lambda$ has length $\ell$
  (`numOuter_le`).
* *Lemmas 8.10 and 8.11.* The fractions are stated in $\mathbb Q$, and $\Delta$ is a list of
  rationals. Conditions (i)–(v) are derived from $4q(D_1,D_2)+3\overline N^2=d(n)$ by checking
  the finitely many values $D_1,D_2,\overline N\in\{-1,0,1\}$ for each residue of $n$ modulo $6$
  (`condD_of`).
* *Lemma 8.12* assumes (P2) as in the paper, but its proof does not use it.
* *Table 1.* Instead of listing the $21$ rows, the count is computed uniformly. A weak
  composition with (P1) is determined by $(D_1,D_2,\overline N,\lambda_1)$ (Lemma 8.10), so the
  count is a sum, over the triples $(D_1,D_2,\overline N)\in\{-1,0,1\}^3$, of the length of an
  interval of values of $a=\lambda_1$ (`card_row`, the column "range of $a$"). The admissible
  triples (the rows) and the constants in the column "total" depend only on $n$ modulo $6$, and
  are evaluated by `decide` (`rows_data`).
* Remarks 8.2 and 8.8 are not formalized, since they are not used.

The file has one `section` for each of: Lemmas 8.3 and 8.4; Lemma 8.5; Proposition 8.1;
Lemmas 8.6 and 8.7; Lemmas 8.9–8.12; Table 1.
-/

@[expose] public section

namespace NCMax

open Finset

section Lemmas83_84

/-!
## Lemmas 8.3 and 8.4

The set partition $\Lambda_\lambda$ with arcs (4), and its statistics. Everything here holds for
an arbitrary list $\lambda$ of natural numbers, so zero entries are allowed.

* `rainbowArcs`, `compArcs`: the rainbows $R_k$ and their union, the right-hand side of (4).
* `isArcSystem_compArcs`: the arcs in (4) have distinct left endpoints and distinct right
  endpoints, so they are the arcs of a set partition.
* `crosses_adjacent`: two crossing arcs in (4) lie in adjacent rainbows $R_k$ and $R_{k+1}$.
* `lemma_8_3`: for $n=\lambda_1+\dots+\lambda_{r+1}$ there is a unique $\Lambda_\lambda\vdash[n]$
  with arcs (4); it is $3$-noncrossing and has no $2$-chains.
* `lemma_8_4`: $\lvert\mathsf{Arc}(\Lambda_\lambda)\rvert=\sum_{k=1}^{r}\mu_k$ and
  $m_{\mathrm{odd}}(\Lambda_\lambda)=m(\Lambda_\lambda)
  =\sum_{k=2}^{r}\bigl(\mu_{k-1}\mu_k-\binom{\nu_k+1}{2}\bigr)$. Since there are no $2$-chains,
  $m$ is the number of crossings, and the crossings between $R_{k-1}$ and $R_k$ are counted by
  `card_lattice`.
-/

/-- $\lambda_k$, the $k$-th entry of the list $\lambda$ ($1$-indexed), with $\lambda_k=0$ if $k$
exceeds the length of $\lambda$. Only used for $k\ge1$ (for $k=0$ it returns $\lambda_1$). -/
def lam (la : List ℕ) (k : ℕ) : ℕ := la.getD (k - 1) 0

/-- $\mu_k=\min(\lambda_k,\lambda_{k+1})$, equation (5) of the paper. -/
def mu (la : List ℕ) (k : ℕ) : ℕ := min (lam la k) (lam la (k + 1))

/-- The rainbow $R_k$ of $\lambda$: the $\mu_k$ arcs
$(\lambda_1+\dots+\lambda_{k-1}+1+i,\ \lambda_1+\dots+\lambda_{k+1}-i)$ for $0\le i<\mu_k$. -/
def rainbowArcs (la : List ℕ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (mu la k)).image fun i ↦ (psum la (k - 1) + 1 + i, psum la (k + 1) - i)

/-- The right-hand side of the arc formula (4) of Proposition 8.1: the union of the rainbows
$R_1,\dots,R_r$ of $\lambda=(\lambda_1,\dots,\lambda_{r+1})$. -/
def compArcs (la : List ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (la.length - 1)).biUnion (rainbowArcs la)

lemma psum_succ' (la : List ℕ) (k : ℕ) : psum la (k + 1) = psum la k + la.getD k 0 := by
  by_cases hk : k < la.length
  · rw [psum_succ hk, List.getD_eq_getElem _ _ hk]
  · rw [psum_of_le_length (by lia), psum_of_le_length (by lia),
      List.getD_eq_default _ _ (by lia)]
    simp

lemma psum_eq_add_lam (la : List ℕ) {k : ℕ} (hk : 1 ≤ k) :
    psum la k = psum la (k - 1) + lam la k := by
  have := psum_succ' la (k - 1)
  rwa [Nat.sub_add_cancel hk] at this

lemma mem_rainbowArcs {la : List ℕ} {k : ℕ} {c : ℕ × ℕ} :
    c ∈ rainbowArcs la k ↔ ∃ i < mu la k, c = (psum la (k - 1) + 1 + i, psum la (k + 1) - i) := by
  simp only [rainbowArcs, mem_image, mem_range]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- For $k\ge1$, the arcs of the rainbow $R_k$ have left endpoint in $(P_{k-1},P_k]$ and right
endpoint in $(P_k,P_{k+1}]$, where $P_j=\lambda_1+\dots+\lambda_j$. -/
lemma rainbowArcs_bounds {la : List ℕ} {k : ℕ} (hk : 1 ≤ k) {c : ℕ × ℕ}
    (hc : c ∈ rainbowArcs la k) :
    psum la (k - 1) < c.1 ∧ c.1 ≤ psum la k ∧ psum la k < c.2 ∧ c.2 ≤ psum la (k + 1) := by
  obtain ⟨i, hi, rfl⟩ := mem_rainbowArcs.1 hc
  simp only [mu] at hi ⊢
  lia [psum_eq_add_lam la hk, Nat.add_sub_cancel k 1 ▸ psum_eq_add_lam la (Nat.le_add_left 1 k)]

lemma mem_compArcs {la : List ℕ} {c : ℕ × ℕ} :
    c ∈ compArcs la ↔ ∃ k, 1 ≤ k ∧ k ≤ la.length - 1 ∧ c ∈ rainbowArcs la k := by
  simp only [compArcs, mem_biUnion, mem_Icc, and_assoc]

/-- Left endpoints increase with the rainbow: if $1\le k<k'$, $c\in R_k$ and $c'\in R_{k'}$, then
the left endpoint of $c$ is smaller than that of $c'$. In particular, the rainbow of an arc is
determined by its left endpoint. -/
lemma rainbow_eq_of_fst {la : List ℕ} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') {c c' : ℕ × ℕ}
    (hc : c ∈ rainbowArcs la k) (hc' : c' ∈ rainbowArcs la k') (hlt : k < k') : c.1 < c'.1 := by
  lia [rainbowArcs_bounds hk hc, rainbowArcs_bounds hk' hc', psum_mono la (show k ≤ k' - 1 by lia)]

/-- Right endpoints increase with the rainbow: if $1\le k<k'$, $c\in R_k$ and $c'\in R_{k'}$,
then the right endpoint of $c$ is smaller than that of $c'$. -/
lemma rainbow_snd_lt {la : List ℕ} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') {c c' : ℕ × ℕ}
    (hc : c ∈ rainbowArcs la k) (hc' : c' ∈ rainbowArcs la k') (hlt : k < k') : c.2 < c'.2 := by
  lia [rainbowArcs_bounds hk hc, rainbowArcs_bounds hk' hc', psum_mono la (show k + 1 ≤ k' by lia)]

/-- Arcs of the rainbows $R_k$ and $R_{k'}$ with $k'\ge k+2$ do not overlap: the arc of $R_k$ ends
before the arc of $R_{k'}$ starts. -/
lemma rainbow_far {la : List ℕ} {k k' : ℕ} (hk : 1 ≤ k) {c c' : ℕ × ℕ}
    (hc : c ∈ rainbowArcs la k) (hc' : c' ∈ rainbowArcs la k') (hlt : k + 2 ≤ k') :
    c.2 < c'.1 := by
  lia [rainbowArcs_bounds hk hc, rainbowArcs_bounds (show 1 ≤ k' by lia) hc',
    psum_mono la (show k + 1 ≤ k' - 1 by lia)]

/-- The arcs of one rainbow are nested: if $c,c'\in R_k$ and $c$ starts before $c'$, then $c'$ ends
before $c$. -/
lemma rainbow_nested {la : List ℕ} {k : ℕ} {c c' : ℕ × ℕ} (hc : c ∈ rainbowArcs la k)
    (hc' : c' ∈ rainbowArcs la k) (hlt : c.1 < c'.1) : c'.2 < c.2 := by
  obtain ⟨i, hi, rfl⟩ := mem_rainbowArcs.1 hc
  obtain ⟨i', hi', rfl⟩ := mem_rainbowArcs.1 hc'
  simp only [mu, lam, Nat.add_sub_cancel] at hi hi' hlt ⊢
  lia [psum_succ' la k]

/-- Within one rainbow, an arc is determined by its left endpoint. -/
lemma rainbow_inj_fst {la : List ℕ} {k : ℕ} {c c' : ℕ × ℕ} (hc : c ∈ rainbowArcs la k)
    (hc' : c' ∈ rainbowArcs la k) (h : c.1 = c'.1) : c = c' := by
  obtain ⟨i, -, rfl⟩ := mem_rainbowArcs.1 hc
  obtain ⟨i', -, rfl⟩ := mem_rainbowArcs.1 hc'
  simp only at h
  rw [show i = i' by lia]

/-- The arc set (4) is an arc system (`IsArcSystem`: each arc $(i,j)$ has $i<j$, and the left
endpoints and the right endpoints are distinct), with all endpoints in
$[1,\lambda_1+\dots+\lambda_{r+1}]$. -/
lemma isArcSystem_compArcs (la : List ℕ) : IsArcSystem (compArcs la) ∧
    ∀ c ∈ compArcs la, 1 ≤ c.1 ∧ c.2 ≤ la.sum := by
  refine ⟨⟨fun c hc ↦ ?_, fun c hc c' hc' h ↦ ?_, fun c hc c' hc' h ↦ ?_⟩, fun c hc ↦ ?_⟩
  · obtain ⟨k, hk, -, hck⟩ := mem_compArcs.1 hc
    lia [rainbowArcs_bounds hk hck]
  · obtain ⟨k, hk, -, hck⟩ := mem_compArcs.1 hc
    obtain ⟨k', hk', -, hck'⟩ := mem_compArcs.1 hc'
    rcases lt_trichotomy k k' with hlt | rfl | hlt
    · exact absurd h (rainbow_eq_of_fst hk hk' hck hck' hlt).ne
    · exact rainbow_inj_fst hck hck' h
    · exact absurd h.symm (rainbow_eq_of_fst hk' hk hck' hck hlt).ne
  · obtain ⟨k, hk, -, hck⟩ := mem_compArcs.1 hc
    obtain ⟨k', hk', -, hck'⟩ := mem_compArcs.1 hc'
    rcases lt_trichotomy k k' with hlt | rfl | hlt
    · exact absurd h (rainbow_snd_lt hk hk' hck hck' hlt).ne
    · rcases lt_trichotomy c.1 c'.1 with h' | h' | h'
      exacts [absurd h (rainbow_nested hck hck' h').ne', rainbow_inj_fst hck hck' h',
        absurd h (rainbow_nested hck' hck h').ne]
    · exact absurd h.symm (rainbow_snd_lt hk' hk hck' hck hlt).ne
  · obtain ⟨k, hk, -, hck⟩ := mem_compArcs.1 hc
    lia [rainbowArcs_bounds hk hck, psum_le_sum la (k + 1)]

/-- Crossing arcs of (4) lie in adjacent rainbows: if $(i,j)\in R_k$, $(i',j')\in R_{k'}$ with
$k,k'\ge1$ and $i<i'<j<j'$, then $k'=k+1$. -/
lemma crosses_adjacent {la : List ℕ} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') {c c' : ℕ × ℕ}
    (hc : c ∈ rainbowArcs la k) (hc' : c' ∈ rainbowArcs la k')
    (hcr : c.1 < c'.1 ∧ c'.1 < c.2 ∧ c.2 < c'.2) : k' = k + 1 := by
  rcases lt_trichotomy k' k with h1 | rfl | h1
  · lia [rainbow_eq_of_fst hk' hk hc' hc h1]
  · lia [rainbow_nested hc hc' hcr.1]
  · by_contra hne
    lia [rainbow_far hk hc hc' (show k + 2 ≤ k' by lia)]

/-- **Lemma 8.3.** Let $\lambda=(\lambda_1,\dots,\lambda_{r+1})$ with
$\lambda_1+\dots+\lambda_{r+1}=n$. Then there is a unique set partition $\Lambda_\lambda\vdash[n]$
whose set of arcs is given by (4). Moreover, the arc set (4) is not $3$-crossing, and every chain
in it has length $1$ (there are no $2$-chains), so all maximal chains have length $1$.

Here $\lambda$ is any list of natural numbers, while the paper assumes a composition. A chain of
length $1$ is a list of length $4$. -/
theorem lemma_8_3 (la : List ℕ) {n : ℕ} (hn : la.sum = n) :
    (∃! Λ : Finpartition (Icc 1 n), Arc Λ = compArcs la) ∧
      ¬ IsThreeCrossing (compArcs la) ∧ ∀ l, IsChainSeq (compArcs la) l → l.length = 4 := by
  obtain ⟨hA, hbd⟩ := isArcSystem_compArcs la
  have rb : ∀ c ∈ compArcs la, ∃ k, 1 ≤ k ∧ c ∈ rainbowArcs la k := fun c hc ↦ by
    obtain ⟨k, hk, -, h⟩ := mem_compArcs.1 hc; exact ⟨k, hk, h⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Λ, hΛ⟩ := exists_of_arcSystem hA fun c hc ↦ hn ▸ hbd c hc
    exact ⟨Λ, hΛ, fun Λ' h' ↦ eq_of_Arc_eq (h'.trans hΛ.symm)⟩
  · rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4, h5⟩
    obtain ⟨k, hk, hak⟩ := rb a ha
    obtain ⟨k', hk', hbk⟩ := rb b hb
    obtain ⟨k'', hk'', hck⟩ := rb c hc
    lia [crosses_adjacent hk hk' hak hbk ⟨h1, by lia, h4⟩,
      crosses_adjacent hk' hk'' hbk hck ⟨h2, by lia, h5⟩,
      crosses_adjacent hk hk'' hak hck ⟨by lia, h3, by lia⟩]
  · intro l hl
    by_contra hlen
    have hl5 : 5 ≤ l.length := by lia [hl.1]
    have q i (hi : i + 1 < l.length) : l[i] < l[i + 1] := hl.lt (Nat.lt_succ_self i) hi
    obtain ⟨k, hk, h0⟩ := rb _ (hl.getElem_mem 0 (by lia))
    obtain ⟨k', hk', h1⟩ := rb _ (hl.getElem_mem 1 (by lia))
    obtain ⟨k'', hk'', h2⟩ := rb _ (hl.getElem_mem 2 (by lia))
    have e1 := crosses_adjacent hk hk' h0 h1 ⟨q 0 (by lia), q 1 (by lia), q 2 (by lia)⟩
    have e2 := crosses_adjacent hk' hk'' h1 h2 ⟨q 1 (by lia), q 2 (by lia), q 3 (by lia)⟩
    -- `l[2]` is a right end in rainbow `k` and a left end in rainbow `k + 2`
    have b0 := rainbowArcs_bounds hk h0
    have b2 := rainbowArcs_bounds hk'' h2
    simp only [Nat.reduceAdd] at b0 b2
    rw [show k'' - 1 = k + 1 by lia] at b2
    lia

/-! ### Lemma 8.4: $\lvert\mathsf{Arc}(\Lambda_\lambda)\rvert$ and $m(\Lambda_\lambda)$ -/

/-- The binomial coefficient $\binom{a}{2}$ for $a\in\mathbb Z$, with the convention
$\binom{a}{2}=0$ if $a<0$, as in Lemma 8.4. -/
def binom2 (a : ℤ) : ℤ := if a < 0 then 0 else ((a.toNat).choose 2 : ℕ)

/-- $\nu_k=\mu_{k-1}+\mu_k-\lambda_k$ (equation (6) of the paper), as an integer. -/
def nuK (la : List ℕ) (k : ℕ) : ℤ := (mu la (k - 1) : ℤ) + mu la k - lam la k

/-- A lattice point count, used for Lemma 8.4: for $a,b\le L$,
$$\lvert\{(i,j)\mid 0\le i<a,\ 0\le j<b,\ i+j+2\le L\}\rvert+\binom{\max(a+b-L,0)+1}{2}=ab.$$ -/
lemma card_lattice (a b L : ℕ) (ha : a ≤ L) (hb : b ≤ L) :
    ((range a ×ˢ range b).filter fun p ↦ p.1 + p.2 + 2 ≤ L).card +
      Nat.choose ((a + b - L) + 1) 2 = a * b := by
  have hsum : ∀ a', ((range a' ×ˢ range b).filter fun p ↦ p.1 + p.2 + 2 ≤ L).card =
      ∑ i ∈ range a', min b (L - i - 1) := by
    intro a'
    rw [card_filter, sum_product]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← card_filter, ← card_range (min b (L - i - 1))]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    lia
  rw [hsum]
  induction a with
  | zero => simp only [sum_range_zero, zero_add, zero_mul]; rw [show b - L = 0 by lia]; rfl
  | succ a ih =>
    have hc : Nat.choose ((a + 1 + b - L) + 1) 2 =
        Nat.choose ((a + b - L) + 1) 2 + (a + 1 + b - L) := by
      rcases Nat.lt_or_ge (a + b) L with h | h
      · rw [show a + 1 + b - L = 0 by lia, show a + b - L = 0 by lia]; rfl
      · rw [show a + 1 + b - L = (a + b - L) + 1 by lia, Nat.choose_succ_succ',
          Nat.choose_one_right]
        ring
    rw [sum_range_succ, hc]
    linarith [ih (by lia), show min b (L - a - 1) + (a + 1 + b - L) = b by lia]

/-- The rainbow $R_k$ has $\mu_k$ arcs. -/
lemma card_rainbowArcs (la : List ℕ) (k : ℕ) : (rainbowArcs la k).card = mu la k := by
  rw [rainbowArcs, card_image_of_injective _ fun i j h ↦ by simp only [Prod.mk.injEq] at h; lia,
    card_range]

/-- **Lemma 8.4.** Let $\lambda=(\lambda_1,\dots,\lambda_{r+1})$ and let $A$ be the arc set (4),
i.e. $A=\mathsf{Arc}(\Lambda_\lambda)$. Then
$$\lvert A\rvert=\sum_{k=1}^{r}\mu_k,\qquad
  m_{\mathrm{odd}}(A)=m(A)=\sum_{k=2}^{r}\Bigl(\mu_{k-1}\mu_k-\binom{\nu_k+1}{2}\Bigr).$$
Here $\lambda$ is any list of natural numbers, and the last identity is stated in $\mathbb Z$. -/
theorem lemma_8_4 (la : List ℕ) :
    (compArcs la).card = ∑ k ∈ Icc 1 (la.length - 1), mu la k ∧
      mOdd (compArcs la) = m (compArcs la) ∧
      (m (compArcs la) : ℤ) = ∑ k ∈ Icc 2 (la.length - 1),
        ((mu la (k - 1) : ℤ) * mu la k - binom2 (nuK la k + 1)) := by
  obtain ⟨hA, -⟩ := isArcSystem_compArcs la
  obtain ⟨-, -, hno⟩ := lemma_8_3 la rfl
  set r := la.length - 1
  have hm : m (compArcs la) = (Cr (compArcs la)).card := by
    have hE : crEdges (compArcs la) = ∅ := eq_empty_iff_forall_notMem.2 fun ⟨u, v⟩ he ↦ by
      obtain ⟨-, -, -, i₃, i₄, hc⟩ := mem_crEdges.1 he
      simpa using hno _ hc
    simpa [hE] using m_add_card_crEdges hA
  refine ⟨?_, (mOdd_eq_card_Cr hA hno).trans hm.symm, ?_⟩
  · rw [compArcs, card_biUnion]
    · exact sum_congr rfl fun k _ ↦ card_rainbowArcs la k
    -- the rainbows are disjoint
    · intro k hk k' hk' hne
      simp only [coe_Icc, Set.mem_Icc] at hk hk'
      refine disjoint_left.2 fun c hc hc' ↦ ?_
      rcases hne.lt_or_gt with h | h
      · exact lt_irrefl _ (rainbow_eq_of_fst hk.1 hk'.1 hc hc' h)
      · exact lt_irrefl _ (rainbow_eq_of_fst hk'.1 hk.1 hc' hc h)
  · -- `m = |Cr|`, and `Cr` is counted rainbow by rainbow
    rw [hm]
    -- the crossings between rainbows `k - 1` and `k`
    set X : ℕ → Finset (ℕ × ℕ) := fun k ↦
      ((range (mu la (k - 1)) ×ˢ range (mu la k)).filter
        fun p ↦ p.1 + p.2 + 2 ≤ lam la k).image fun p ↦
          (psum la (k - 2) + 1 + p.1, psum la (k - 1) + 1 + p.2)
    have hCr : Cr (compArcs la) = (Icc 2 r).biUnion X := by
      ext v
      rw [mem_Cr, mem_biUnion]
      constructor
      · rintro ⟨j, l, h1, h2, h3, h4, h5⟩
        obtain ⟨k, hk, hkr, hk1⟩ := mem_compArcs.1 h1
        obtain ⟨k', hk', hkr', hk2⟩ := mem_compArcs.1 h2
        obtain rfl := crosses_adjacent hk hk' hk1 hk2 ⟨h3, h4, h5⟩
        obtain ⟨i, hi, he1⟩ := mem_rainbowArcs.1 hk1
        obtain ⟨i', hi', he2⟩ := mem_rainbowArcs.1 hk2
        simp only [Prod.mk.injEq, Nat.add_sub_cancel] at he1 he2
        have e1 := psum_eq_add_lam la (show 1 ≤ k + 1 by lia)
        rw [Nat.add_sub_cancel] at e1
        refine ⟨k + 1, mem_Icc.2 ⟨by lia, hkr'⟩, mem_image.2 ⟨(i, i'), ?_, ?_⟩⟩
        · simp only [mem_filter, mem_product, mem_range, Nat.add_sub_cancel]
          exact ⟨⟨hi, hi'⟩, by lia⟩
        · rw [Prod.ext_iff]
          simp only [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by lia]
          lia
      · rintro ⟨k, hk, hv⟩
        rw [mem_Icc] at hk
        obtain ⟨⟨i, i'⟩, hp, rfl⟩ := mem_image.1 hv
        simp only [mem_filter, mem_product, mem_range] at hp
        obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by lia⟩
        simp only [Nat.add_sub_cancel, show k₀ + 1 - 2 = k₀ - 1 by lia] at hp ⊢
        have e1 := psum_eq_add_lam la (show 1 ≤ k₀ + 1 by lia)
        have e2 := psum_eq_add_lam la (show 1 ≤ k₀ + 1 + 1 by lia)
        rw [Nat.add_sub_cancel] at e1 e2
        refine ⟨psum la (k₀ + 1) - i, psum la (k₀ + 1 + 1) - i',
          mem_compArcs.2 ⟨k₀, by lia, by lia, mem_rainbowArcs.2 ⟨i, hp.1.1, rfl⟩⟩,
          mem_compArcs.2 ⟨k₀ + 1, by lia, hk.2, mem_rainbowArcs.2 ⟨i', hp.1.2, by simp⟩⟩,
          ?_, ?_, ?_⟩ <;> lia [psum_eq_add_lam la (show 1 ≤ k₀ by lia),
            show mu la k₀ ≤ lam la k₀ from min_le_left _ _,
            show mu la (k₀ + 1) ≤ lam la (k₀ + 1 + 1) from min_le_right _ _]
    rw [hCr, card_biUnion]
    · push_cast
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_Icc] at hk
      rw [card_image_of_injective _ (fun p q h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (by lia) (by lia))]
      have hl := card_lattice (mu la (k - 1)) (mu la k) (lam la k)
        (by unfold mu; rw [show k - 1 + 1 = k by lia]; exact min_le_right _ _) (min_le_left _ _)
      have hb : binom2 (nuK la k + 1) =
          (Nat.choose ((mu la (k - 1) + mu la k - lam la k) + 1) 2 : ℤ) := by
        unfold binom2 nuK
        rcases Nat.lt_or_ge (mu la (k - 1) + mu la k) (lam la k) with h | h
        · rw [show mu la (k - 1) + mu la k - lam la k = 0 by lia]
          split_ifs with h'
          · rfl
          · rw [show ((mu la (k - 1) : ℤ) + mu la k - lam la k + 1).toNat = 0 by lia]; rfl
        · rw [ite_eq_right (by lia), show ((mu la (k - 1) : ℤ) + mu la k - lam la k + 1).toNat =
            mu la (k - 1) + mu la k - lam la k + 1 by lia]
      rw [hb, eq_sub_iff_add_eq]
      exact_mod_cast hl
    · intro k hk k' hk' hne
      refine disjoint_left.2 fun v hv hv' ↦ ?_
      simp only [coe_Icc, Set.mem_Icc] at hk hk'
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      obtain ⟨q, hq, he⟩ := mem_image.1 hv'
      simp only [mem_filter, mem_product, mem_range] at hp hq
      simp only [Prod.mk.injEq] at he
      -- the first coordinate lies in rainbow `k - 1` resp. `k' - 1`
      have b : ∀ j x, 2 ≤ j → x < mu la (j - 1) → psum la (j - 2) < psum la (j - 2) + 1 + x ∧
          psum la (j - 2) + 1 + x ≤ psum la (j - 1) := fun j x hj hx ↦ by
        have := psum_eq_add_lam la (show 1 ≤ j - 1 by lia)
        rw [show j - 1 - 1 = j - 2 by lia] at this
        unfold mu at hx; lia
      have b1 := b k p.1 (by lia) (by lia)
      have b2 := b k' q.1 (by lia) (by lia)
      rcases lt_or_gt_of_ne hne with h | h
      · lia [psum_mono la (show k - 1 ≤ k' - 2 by lia)]
      · lia [psum_mono la (show k' - 1 ≤ k - 2 by lia)]

end Lemmas83_84

section Lemma85

/-!
## Lemma 8.5 (an identity for sequences)

Let $(\mu_k)_{1\le k\le r}$ and $(\nu_k)_{2\le k\le r}$ be sequences of nonnegative integers. Set
$$M_1=\sum_{1\le k\le r,\ k\text{ odd}}\mu_k,\quad
  M_2=\sum_{1\le k\le r,\ k\text{ even}}\mu_k,\quad
  N=\sum_{k=2}^{r}\nu_k,\quad \overline N=\sum_{k=2}^{r}(-1)^k\nu_k,$$
$D_1=M_1-N$, $D_2=M_2-N$, $n=2(M_1+M_2)-N$ and $q(x,y)=x^2-xy+y^2$. Then
$$n(n+6)-12\Bigl(\sum_{k=1}^{r}\mu_k
  +\sum_{k=2}^{r}\Bigl(\mu_{k-1}\mu_k-\binom{\nu_k+1}{2}\Bigr)\Bigr)
  =4q(D_1,D_2)+3\overline N^2
  +12\sum_{2\le j<k\le r,\ j\equiv k\pmod{2}}(\mu_{j-1}\mu_k-\nu_j\nu_k).$$

* `qform`: the quadratic form $q$.
* `parSum`, `innerSum`: sums over the indices of one parity, and the inner sums on the right.
* `lemma_8_5`: the identity. It is proved by induction on $r$, tracking the sums of $\mu$ and
  of $\nu$ over odd and over even indices, instead of the direct computation of the paper.
-/

/-- The positive definite quadratic form $q(x,y)=x^2-xy+y^2$ of Lemma 8.5. -/
def qform (x y : ℤ) : ℤ := x ^ 2 - x * y + y ^ 2

/-- $2\binom{x+1}{2}=x(x+1)$ for $x\ge0$. -/
lemma two_mul_binom2 {x : ℤ} (hx : 0 ≤ x) : 2 * binom2 (x + 1) = x * (x + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = m := ⟨x.toNat, by lia⟩
  have h := Nat.add_one_mul_choose_eq m 1
  simp only [Nat.choose_one_right, Nat.reduceAdd] at h
  rw [binom2, ite_eq_right (by lia), show ((m : ℤ) + 1).toNat = m + 1 by lia]
  zify at h
  linarith

section Identity

variable (μ ν : ℕ → ℤ)

/-- The sum of $f(k)$ over the $k\in[\mathit{lo},r]$ with $k\bmod2=b$. -/
def parSum (f : ℕ → ℤ) (lo r : ℕ) (b : ℕ) : ℤ := ∑ k ∈ Icc lo r, if k % 2 = b then f k else 0

lemma parSum_succ (f : ℕ → ℤ) {lo r : ℕ} (h : lo ≤ r + 1) (b : ℕ) :
    parSum f lo (r + 1) b = parSum f lo r b + if (r + 1) % 2 = b then f (r + 1) else 0 := by
  unfold parSum; rw [sum_Icc_succ_top h]

private lemma sum_eq_parSum (f : ℕ → ℤ) (lo r : ℕ) :
    ∑ k ∈ Icc lo r, f k = parSum f lo r 0 + parSum f lo r 1 := by
  simp only [parSum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- The inner sum $\sum_{2\le j<k,\ j\equiv k\pmod{2}}g(j)$. -/
def innerSum (g : ℕ → ℤ) (k : ℕ) : ℤ := ∑ j ∈ Ico 2 k, if j % 2 = k % 2 then g j else 0

lemma innerSum_mu (k : ℕ) (hk : 2 ≤ k) :
    innerSum (fun j ↦ μ (j - 1)) k = parSum μ 1 (k - 2) ((k + 1) % 2) := by
  unfold innerSum parSum
  rw [show Ico 2 k = (Icc 1 (k - 2)).map (addRightEmbedding 1) by
    rw [map_add_right_Icc]; ext j; simp; lia, sum_map]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [addRightEmbedding_apply, Nat.add_sub_cancel]
  congr 1
  exact propext (by lia)

lemma innerSum_nu (k : ℕ) (hk : 2 ≤ k) :
    innerSum ν k = parSum ν 2 (k - 1) (k % 2) := by
  unfold innerSum parSum
  rw [show Ico 2 k = Icc 2 (k - 1) by ext j; simp; lia]

/-- **Lemma 8.5.** Let $r\ge1$, and let $(\mu_k)_{1\le k\le r}$ and $(\nu_k)_{2\le k\le r}$ be
sequences of integers with $\mu_k,\nu_k\ge0$. Set $M_1=\sum_{k\text{ odd}}\mu_k$,
$M_2=\sum_{k\text{ even}}\mu_k$, $N=\sum_{k=2}^{r}\nu_k$,
$\overline N=\sum_{k=2}^{r}(-1)^k\nu_k$ and $n=2(M_1+M_2)-N$. Then
$$n(n+6)-12\Bigl(\sum_{k=1}^{r}\mu_k
  +\sum_{k=2}^{r}\Bigl(\mu_{k-1}\mu_k-\binom{\nu_k+1}{2}\Bigr)\Bigr)
  =4q(M_1-N,M_2-N)+3\overline N^2
  +12\sum_{2\le j<k\le r,\ j\equiv k\pmod{2}}(\mu_{j-1}\mu_k-\nu_j\nu_k).$$
Here $\mu,\nu\colon\mathbb N\to\mathbb Z$ are functions, of which only the values in the given
ranges matter. The hypothesis $\mu_k\ge0$ is not used. -/
theorem lemma_8_5 (r : ℕ) (hr : 1 ≤ r) (_hμ : ∀ k ∈ Icc 1 r, 0 ≤ μ k)
    (hν : ∀ k ∈ Icc 2 r, 0 ≤ ν k) :
    let M₁ := parSum μ 1 r 1
    let M₂ := parSum μ 1 r 0
    let N := ∑ k ∈ Icc 2 r, ν k
    let Nbar := ∑ k ∈ Icc 2 r, (-1) ^ k * ν k
    let n := 2 * (M₁ + M₂) - N
    n * (n + 6) - 12 * (∑ k ∈ Icc 1 r, μ k +
        ∑ k ∈ Icc 2 r, (μ (k - 1) * μ k - binom2 (ν k + 1))) =
      4 * qform (M₁ - N) (M₂ - N) + 3 * Nbar ^ 2 +
        12 * ∑ k ∈ Icc 2 r, ∑ j ∈ (Ico 2 k).filter (fun j ↦ j % 2 = k % 2),
          (μ (j - 1) * μ k - ν j * ν k) := by
  intro M₁ M₂ N Nbar n
  -- rewrite everything in terms of the parity sums
  have hN : N = parSum ν 2 r 0 + parSum ν 2 r 1 := sum_eq_parSum ν 2 r
  have hNbar : Nbar = parSum ν 2 r 0 - parSum ν 2 r 1 := by
    simp only [Nbar, parSum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · simp [h, Nat.even_iff.2 h]
    · simp [h, Nat.odd_iff.2 h]
  have hS1 : ∑ k ∈ Icc 1 r, μ k = M₁ + M₂ := (sum_eq_parSum μ 1 r).trans (add_comm _ _)
  have hbin : ∑ k ∈ Icc 2 r, (μ (k - 1) * μ k - binom2 (ν k + 1)) =
      ∑ k ∈ Icc 2 r, μ (k - 1) * μ k - ∑ k ∈ Icc 2 r, ν k * (ν k + 1) / 2 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    lia [two_mul_binom2 (hν k hk)]
  have hT : ∑ k ∈ Icc 2 r, ∑ j ∈ (Ico 2 k).filter (fun j ↦ j % 2 = k % 2),
      (μ (j - 1) * μ k - ν j * ν k) =
      ∑ k ∈ Icc 2 r, (μ k * innerSum (fun j ↦ μ (j - 1)) k - ν k * innerSum ν k) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_filter, innerSum, innerSum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  -- the polynomial form, proved by induction on `r`
  suffices key : ∀ r, 1 ≤ r →
      let a := parSum μ 1 r 1
      let b := parSum μ 1 r 0
      let e := parSum ν 2 r 0
      let o := parSum ν 2 r 1
      let m := 2 * (a + b) - (e + o)
      m * (m + 6) - 12 * (a + b) - 12 * ∑ k ∈ Icc 2 r, μ (k - 1) * μ k +
          6 * ∑ k ∈ Icc 2 r, ν k * (ν k + 1) =
        4 * qform (a - (e + o)) (b - (e + o)) + 3 * (e - o) ^ 2 +
          12 * ∑ k ∈ Icc 2 r, (μ k * innerSum (fun j ↦ μ (j - 1)) k - ν k * innerSum ν k) by
    rw [hT, hbin, hS1, hNbar]
    simp only [n, hN]
    -- `Σ ν(ν+1)/2` times `12` is `6 Σ ν(ν+1)`
    have hdiv : 12 * ∑ k ∈ Icc 2 r, ν k * (ν k + 1) / 2 =
        6 * ∑ k ∈ Icc 2 r, ν k * (ν k + 1) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      lia [two_mul_binom2 (hν k hk)]
    rw [hN] at *
    linear_combination key r hr + hdiv
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp [parSum, qform]; ring
  | succ r hr ih =>
    simp only at ih ⊢
    rw [parSum_succ μ (by lia), parSum_succ μ (by lia), parSum_succ ν (by lia),
      parSum_succ ν (by lia), sum_Icc_succ_top (by lia), sum_Icc_succ_top (by lia),
      sum_Icc_succ_top (by lia), innerSum_mu μ (r + 1) (by lia),
      innerSum_nu ν (r + 1) (by lia), Nat.add_sub_cancel, show r + 1 - 2 = r - 1 by lia]
    -- `parSum μ 1 (r - 1) _` in terms of `parSum μ 1 r _`
    have hprev : ∀ b, parSum μ 1 (r - 1) b = parSum μ 1 r b - if r % 2 = b then μ r else 0 :=
        fun b ↦ by
      have := parSum_succ μ (lo := 1) (r := r - 1) (by lia) b
      rw [show r - 1 + 1 = r by lia] at this
      linarith
    rw [hprev]
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;>
    · simp only [h, show (r + 1) % 2 = 1 - r % 2 by lia, show (r + 1 + 1) % 2 = r % 2 by lia,
        Nat.reduceSub, ite_true, zero_ne_one, one_ne_zero, ite_false, add_zero] at ih ⊢
      unfold qform at *
      linear_combination ih

end Identity

end Lemma85

section Prop81

/-!
## Proposition 8.1

Let $(a_1,b_1),\dots,(a_r,b_r)$ be the outer arcs of $\Lambda\vdash[n]$, with $a_1<\dots<a_r$
(`oa`, `ob` and `numOuter` of `NCMax.Section7`; by convention $a_{r+1}=n$ and $b_0=1$).

* `outerArcs_compArcs`, `numOuter_compArcs`, `oa_ob_compArcs`: if $\mathsf{Arc}(\Lambda)$ is given
  by (4) for a composition $s=(s_1,\dots,s_{r+1})$ (all $s_k>0$), then the outer arcs of $\Lambda$
  are the tops $(s_1+\dots+s_{k-1}+1,\ s_1+\dots+s_{k+1})$ of the rainbows $R_1,\dots,R_r$. So
  $\Lambda$ has $r$ outer arcs, $a_k=s_1+\dots+s_{k-1}+1$ and $b_k=s_1+\dots+s_{k+1}$. This
  holds for every $\Lambda\vdash[n]$, and gives the uniqueness in Proposition 8.1.
* `lamOf`, `compOf`: the composition $\lambda_\Lambda$, defined from the outer arcs as in the
  proof of Proposition 8.1.
* `compOf_psum_left`, `compOf_psum_right`, `compOf_mu`: for $n\ge8$ and extremal $\Lambda$,
  $\lambda_1+\dots+\lambda_{k-1}+1=a_k$, $\lambda_1+\dots+\lambda_{k+1}=b_k$, and $\mu_k$ is the
  number of arcs of the $k$-th rainbow given by Lemma 7.10. Then (4) follows from Lemma 7.10.
* `prop_8_1`: for $n\ge8$, an extremal $\Lambda\vdash[n]$ satisfies (4) for a unique composition
  $\lambda\vDash n$ with $r\ge3$; moreover $\lambda_1\le\lambda_2$ and $\lambda_r\ge\lambda_{r+1}$.
-/

variable {n : ℕ} {Λ : Finpartition (Icc 1 n)}

/-! ### Outer arcs of `compArcs s` for a composition $s$ -/

/-- The top arc $(s_1+\dots+s_{k-1}+1,\ s_1+\dots+s_{k+1})$ of the rainbow $R_k$ of $s$ (the arc
with $i=0$). -/
def topArc (s : List ℕ) (k : ℕ) : ℕ × ℕ := (psum s (k - 1) + 1, psum s (k + 1))

section Tops

variable {s : List ℕ} (hpos : ∀ x ∈ s, 0 < x)
include hpos

lemma psum_strict {i j : ℕ} (hij : i < j) (hj : j ≤ s.length) : psum s i < psum s j :=
  psum_lt_psum hpos hij hj

/-- For a composition $s=(s_1,\dots,s_{r+1})$ (all $s_k>0$), $\mu_k>0$ for $1\le k\le r$. -/
lemma mu_pos {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ s.length - 1) : 0 < mu s k := by
  unfold mu lam
  rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
  lia [hpos _ (List.getElem_mem (show k - 1 < s.length by lia)),
    hpos _ (List.getElem_mem (show k + 1 - 1 < s.length by lia))]

/-- For a composition $s$, the top arc of each rainbow $R_k$, $1\le k\le r$, lies in (4). -/
lemma topArc_mem {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ s.length - 1) : topArc s k ∈ compArcs s :=
  mem_compArcs.2 ⟨k, hk, hkr, mem_rainbowArcs.2 ⟨0, mu_pos hpos hk hkr, by simp [topArc]⟩⟩

/-- If $\mathsf{Arc}(\Lambda)$ is given by (4) for a composition $s=(s_1,\dots,s_{r+1})$ (all
$s_k>0$), then the outer arcs of $\Lambda$ are exactly the top arcs of the rainbows
$R_1,\dots,R_r$. -/
lemma outerArcs_compArcs (hΛ : Arc Λ = compArcs s) :
    outerArcs Λ = (Icc 1 (s.length - 1)).image (topArc s) := by
  ext c
  rw [mem_outerArcs, hΛ, mem_image]
  constructor
  · rintro ⟨hc, hout⟩
    obtain ⟨k, hk, hkr, hck⟩ := mem_compArcs.1 hc
    obtain ⟨i, hi, rfl⟩ := mem_rainbowArcs.1 hck
    refine ⟨k, mem_Icc.2 ⟨hk, hkr⟩, ?_⟩
    by_contra hne
    have hi0 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun h0 ↦ hne (by simp [topArc, h0])
    exact hout _ (topArc_mem hpos hk hkr) ⟨by simp [topArc]; lia,
      by simp [topArc]; lia [rainbowArcs_bounds hk hck]⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hk, hkr⟩ := mem_Icc.1 hk
    refine ⟨topArc_mem hpos hk hkr, fun c hc hnest ↦ ?_⟩
    obtain ⟨m, hm, hmr, hcm⟩ := mem_compArcs.1 hc
    have b := rainbowArcs_bounds hm hcm
    unfold Nested topArc at hnest
    simp only at hnest
    -- `c` would lie in a rainbow `m` with `m < k` and `m > k`
    rcases lt_trichotomy m k with h1 | rfl | h1
    · lia [psum_mono s (show m + 1 ≤ k by lia),
        psum_strict hpos (show k < k + 1 by lia) (by lia)]
    · obtain ⟨i, hi, rfl⟩ := mem_rainbowArcs.1 hcm
      simp only at hnest; lia
    · lia [psum_mono s (show k ≤ m - 1 by lia), psum_mono s (show k - 1 ≤ k by lia)]

/-- If $\mathsf{Arc}(\Lambda)$ is given by (4) for a composition $s=(s_1,\dots,s_{r+1})$, then
$\Lambda$ has exactly $r$ outer arcs. -/
lemma numOuter_compArcs (hΛ : Arc Λ = compArcs s) : numOuter Λ = s.length - 1 := by
  rw [numOuter, outerArcs_compArcs hpos hΛ, card_image_of_injOn, Nat.card_Icc]
  · lia
  · intro k hk k' hk' h
    simp only [coe_Icc, Set.mem_Icc] at hk hk'
    simp only [topArc, Prod.mk.injEq] at h
    lia [psum_inj hpos (i := k - 1) (j := k' - 1) (by lia) (by lia) (by lia)]

/-- If $\mathsf{Arc}(\Lambda)$ is given by (4) for a composition $s=(s_1,\dots,s_{r+1})$, then the
$k$-th outer arc of $\Lambda$ is $(a_k,b_k)=(s_1+\dots+s_{k-1}+1,\ s_1+\dots+s_{k+1})$ for
$1\le k\le r$. So the partial sums of $s$ can be read off from the outer arcs. -/
lemma oa_ob_compArcs (hΛ : Arc Λ = compArcs s) {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ s.length - 1) :
    oa Λ k = psum s (k - 1) + 1 ∧ ob Λ k = psum s (k + 1) := by
  have hL : outerLefts Λ = (List.range (s.length - 1)).map fun j ↦ psum s j + 1 := by
    apply List.SortedLT.eq_of_mem_iff (sortedLT_sort _)
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_range]
      lia [psum_strict hpos hij (by simp at hj; lia)]
    · intro x
      change x ∈ outerLefts Λ ↔ _
      rw [mem_outerLefts]
      simp only [outerArcs_compArcs hpos hΛ, mem_image, mem_Icc, List.mem_map, List.mem_range,
        topArc, Prod.mk.injEq]
      constructor
      · rintro ⟨y, k', ⟨h1, h2⟩, h3, -⟩; exact ⟨k' - 1, by lia, h3⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, j + 1, ⟨by lia, by lia⟩, by simp, rfl⟩
  have hoa : oa Λ k = psum s (k - 1) + 1 := by
    rw [oa, hL, List.getD_eq_getElem _ _ (by simp; lia)]
    simp
  refine ⟨hoa, ?_⟩
  rw [ob, ite_eq_right (by lia), hoa]
  exact rightOf_eq (by rw [hΛ]; exact topArc_mem hpos hk hkr)

end Tops

/-! ### The composition $\lambda_\Lambda$ of an extremal set partition -/

/-- $\lambda_j$ as defined in the proof of Proposition 8.1 from the outer arcs $(a_k,b_k)$ of
$\Lambda$: $\lambda_1=a_2-a_1$, $\lambda_j=b_{j-1}-a_j+1$ for $2\le j\le r$, and
$\lambda_{r+1}=b_r-b_{r-1}$ (with truncated subtraction in $\mathbb N$). -/
def lamOf (Λ : Finpartition (Icc 1 n)) (j : ℕ) : ℕ :=
  if j = 1 then oa Λ 2 - oa Λ 1
  else if j ≤ numOuter Λ then ob Λ (j - 1) - oa Λ j + 1
  else ob Λ (numOuter Λ) - ob Λ (numOuter Λ - 1)

/-- The composition $\lambda_\Lambda=(\lambda_1,\dots,\lambda_{r+1})$ of Proposition 8.1, where
$r$ is the number of outer arcs of $\Lambda$ and $\lambda_j$ is `lamOf Λ j`. -/
def compOf (Λ : Finpartition (Icc 1 n)) : List ℕ :=
  (List.range (numOuter Λ + 1)).map fun j ↦ lamOf Λ (j + 1)

lemma length_compOf : (compOf Λ).length = numOuter Λ + 1 := by simp [compOf]

lemma lam_compOf {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ numOuter Λ + 1) :
    lam (compOf Λ) j = lamOf Λ j := by
  unfold lam compOf
  rw [List.getD_eq_getElem _ _ (by simp; lia)]
  simp [show j - 1 + 1 = j by lia]

variable (hn : 8 ≤ n) (h : IsExtremal n Λ)
include hn h

/-- For $n\ge8$ and extremal $\Lambda\vdash[n]$, with $\lambda=\lambda_\Lambda$:
$\lambda_1+\dots+\lambda_{k-1}+1=a_k$ for $1\le k\le r$. -/
lemma compOf_psum_left {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) :
    psum (compOf Λ) (k - 1) + 1 = oa Λ k := by
  have hr := numOuter_ge_three hn h
  obtain ⟨ha1, -⟩ := remark_7_9 hn h
  induction k with
  | zero => lia
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [ha1]
    · have ih := ih hk0 (by lia)
      rw [Nat.add_sub_cancel, psum_eq_add_lam (compOf Λ) hk0, lam_compOf (by lia) (by lia)]
      unfold lamOf
      have o := oa_lt_oa (Λ := Λ) hk0 k.lt_add_one hkr
      obtain rfl | hk1 := (show 1 ≤ k from hk0).eq_or_lt
      · rw [ite_eq_left rfl]
        simp only [Nat.reduceSub, Nat.reduceAdd, psum_zero] at o ⊢
        lia
      · rw [ite_eq_right (by lia), ite_eq_left (by lia)]
        lia [ob_succ_eq hn h (k := k) (by lia) (by lia)]

/-- For $n\ge8$ and extremal $\Lambda\vdash[n]$, with $\lambda=\lambda_\Lambda$:
$\lambda_1+\dots+\lambda_{k+1}=b_k$ for $1\le k\le r$. -/
lemma compOf_psum_right {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) :
    psum (compOf Λ) (k + 1) = ob Λ k := by
  have hr := numOuter_ge_three hn h
  obtain ⟨ha1, -⟩ := remark_7_9 hn h
  induction k with
  | zero => lia
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · -- `λ₁ + λ₂ = b₁`
      have e1 := psum_eq_add_lam (compOf Λ) (show 1 ≤ 2 by lia)
      have e0 := psum_eq_add_lam (compOf Λ) (show 1 ≤ 1 by lia)
      simp only [Nat.reduceSub, psum_zero, zero_add] at e0 e1
      rw [lam_compOf (by lia) (by lia)] at e0 e1
      unfold lamOf at e0 e1
      rw [ite_eq_left rfl] at e0
      rw [ite_eq_right (by lia), ite_eq_left (by lia)] at e1
      obtain ⟨c1, -⟩ := oa_cross hn h (k := 1) le_rfl (by lia)
      simp only [Nat.reduceSub, Nat.reduceAdd] at e1 c1
      simp only [zero_add, Nat.reduceAdd]
      lia [oa_lt_oa (Λ := Λ) le_rfl one_lt_two (by lia)]
    · have ih := ih hk0 (by lia)
      have e := psum_eq_add_lam (compOf Λ) (show 1 ≤ k + 1 + 1 by lia)
      rw [Nat.add_sub_cancel, ih, lam_compOf (by lia) (by lia)] at e
      rw [e]
      unfold lamOf
      rw [ite_eq_right (by lia)]
      simp only [show k + 1 + 1 - 1 = k + 1 by lia]
      split_ifs with h3
      · have := ob_succ_eq hn h (k := k + 1) (by lia) (by lia)
        rw [Nat.add_sub_cancel] at this
        lia [(oa_cross hn h (k := k + 1) (by lia) (by lia)).1]
      · rw [show numOuter Λ = k + 1 by lia]
        simp only [Nat.add_sub_cancel]
        lia [ob_lt_ob (Λ := Λ) hk0 (show k < k + 1 by lia) hkr]

/-- For $n\ge8$ and extremal $\Lambda\vdash[n]$, the entries of $\lambda_\Lambda$ are positive. -/
lemma compOf_pos : ∀ x ∈ compOf Λ, 0 < x := by
  have hr := numOuter_ge_three hn h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range] at hj
  unfold lamOf
  split_ifs with h1 h2
  · exact Nat.sub_pos_of_lt (oa_lt_oa le_rfl one_lt_two (by lia))
  · have := (oa_cross hn h (k := j) (by lia) (by lia)).1
    rw [Nat.add_sub_cancel] at *
    lia
  · exact Nat.sub_pos_of_lt (ob_lt_ob (show 1 ≤ numOuter Λ - 1 by lia) (by lia) le_rfl)

/-- For $n\ge8$ and extremal $\Lambda\vdash[n]$, the entries of $\lambda_\Lambda$ sum to $n$. -/
lemma compOf_sum : (compOf Λ).sum = n := by
  rw [← psum_length, length_compOf, compOf_psum_right hn h (by lia [numOuter_ge_three hn h]) le_rfl]
  exact (remark_7_9 hn h).2

/-- For $n\ge8$, extremal $\Lambda\vdash[n]$ and $1\le k\le r$, the number $\mu_k$ of
$\lambda_\Lambda$ is $\min(a_{k+1}-a_k,\ b_k-b_{k-1})$, the number of arcs of the $k$-th rainbow
by Lemma 7.10 (with $a_{r+1}=n$ and $b_0=1$). -/
lemma compOf_mu {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ numOuter Λ) :
    mu (compOf Λ) k = min (oa Λ (k + 1) - oa Λ k) (ob Λ k - ob Λ (k - 1)) := by
  have hr := numOuter_ge_three hn h
  have hlam : ∀ j, 1 ≤ j → j ≤ numOuter Λ + 1 →
      lam (compOf Λ) j = psum (compOf Λ) j - psum (compOf Λ) (j - 1) := fun j hj1 _ ↦ by
    rw [psum_eq_add_lam (compOf Λ) hj1, Nat.add_sub_cancel_left]
  -- the key arcs of Lemma 7.10 force `λ₁ ≤ λ₂` and `λ_r ≥ λ_{r+1}`
  have kb := Arc_le_Icc Λ (lemma_7_10_key hn h hk hkr)
  simp only at kb
  unfold mu
  rw [hlam k hk (by lia), hlam (k + 1) (by lia) (by lia), Nat.add_sub_cancel]
  obtain rfl | hk1 := hk.eq_or_lt
  · -- `k = 1`
    have l2 := compOf_psum_right hn h (k := 1) le_rfl (by lia)
    have l1 := compOf_psum_left hn h (k := 2) (by lia) (by lia)
    have o1 := compOf_psum_left hn h (k := 1) le_rfl (by lia)
    simp only [Nat.reduceSub, Nat.reduceAdd, psum_zero] at l1 l2 o1 kb ⊢
    rw [ob_zero] at kb ⊢
    obtain ⟨c1, -⟩ := oa_cross hn h (k := 1) le_rfl (by lia)
    simp only [Nat.reduceAdd] at c1
    lia
  obtain hkeq | hkr' := hkr.eq_or_lt
  · -- `k = r`
    have r1 := compOf_psum_right hn h (k := k) hk hkr
    have r0 := compOf_psum_right hn h (k := k - 1) (by lia) (by lia)
    have l0 := compOf_psum_left hn h (k := k) hk hkr
    rw [show k - 1 + 1 = k by lia] at r0
    have hak : oa Λ (k + 1) = n := by rw [hkeq]; exact oa_succ_numOuter
    obtain ⟨c1, -⟩ := oa_cross hn h (k := k - 1) (by lia) (by lia)
    rw [show k - 1 + 1 = k by lia] at c1
    rw [hak] at kb ⊢
    lia [show ob Λ k = n by rw [hkeq]; exact (remark_7_9 hn h).2]
  · -- `2 ≤ k ≤ r - 1`
    have r1 := compOf_psum_right hn h (k := k) hk hkr
    have r0 := compOf_psum_right hn h (k := k - 1) (by lia) (by lia)
    have l0 := compOf_psum_left hn h (k := k) hk hkr
    have l1 := compOf_psum_left hn h (k := k + 1) (by lia) hkr'
    rw [show k - 1 + 1 = k by lia] at r0
    rw [Nat.add_sub_cancel] at l1
    lia [ob_succ_eq hn h hk1 hkr']

/-- **Proposition 8.1.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. Then there is a unique
composition $\lambda=(\lambda_1,\dots,\lambda_{r+1})\vDash n$ with $r\ge3$ such that
$$\mathsf{Arc}(\Lambda)=\bigcup_{k=1}^{r}\{(\lambda_1+\dots+\lambda_{k-1}+1+i,
  \ \lambda_1+\dots+\lambda_{k+1}-i)\mid0\le i<\mu_k\},$$
where $\mu_k=\min(\lambda_k,\lambda_{k+1})$. Moreover, $\lambda_1\le\lambda_2$ and
$\lambda_r\ge\lambda_{r+1}$.

A composition of $n$ is a list of positive natural numbers with sum $n$, and $r\ge3$ is
`4 ≤ la.length`. The statement is split into existence (together with the inequalities) and
uniqueness. -/
theorem prop_8_1 :
    (∃ la : List ℕ, ((∀ x ∈ la, 0 < x) ∧ la.sum = n ∧ 4 ≤ la.length ∧ Arc Λ = compArcs la) ∧
      lam la 1 ≤ lam la 2 ∧ lam la (la.length) ≤ lam la (la.length - 1)) ∧
    ∀ la la' : List ℕ, ((∀ x ∈ la, 0 < x) ∧ la.sum = n ∧ 4 ≤ la.length ∧ Arc Λ = compArcs la) →
      ((∀ x ∈ la', 0 < x) ∧ la'.sum = n ∧ 4 ≤ la'.length ∧ Arc Λ = compArcs la') → la = la' := by
  have hr := numOuter_ge_three hn h
  constructor
  · refine ⟨compOf Λ, ⟨compOf_pos hn h, compOf_sum hn h, by rw [length_compOf]; lia, ?_⟩, ?_⟩
    · rw [lemma_7_10_Arc hn h, compArcs, length_compOf, Nat.add_sub_cancel]
      refine biUnion_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hkr⟩ := mem_Icc.1 hk
      rw [rainbowArcs, compOf_mu hn h hk1 hkr, compOf_psum_left hn h hk1 hkr,
        compOf_psum_right hn h hk1 hkr]
    · -- `λ₁ ≤ λ₂` and `λ_r ≥ λ_{r+1}`: `μ₁ = λ₁` and `μ_r = λ_{r+1}`
      have m1 := compOf_mu hn h (k := 1) le_rfl (by lia)
      have mr := compOf_mu hn h (k := numOuter Λ) (by lia) le_rfl
      rw [length_compOf, Nat.add_sub_cancel]
      have e0 := psum_eq_add_lam (compOf Λ) (show 1 ≤ 1 by lia)
      have l2 := compOf_psum_left hn h (k := 2) (by lia) (by lia)
      have r1 := compOf_psum_right hn h (k := numOuter Λ) (by lia) le_rfl
      have r0 := compOf_psum_right hn h (k := numOuter Λ - 1) (by lia) (by lia)
      rw [show numOuter Λ - 1 + 1 = numOuter Λ by lia] at r0
      have er := psum_eq_add_lam (compOf Λ) (show 1 ≤ numOuter Λ + 1 by lia)
      rw [Nat.add_sub_cancel] at er
      simp only [Nat.reduceSub, psum_zero, zero_add] at e0 l2
      have hak : oa Λ (numOuter Λ + 1) = n := oa_succ_numOuter
      obtain ⟨ha1, hbr⟩ := remark_7_9 hn h
      obtain ⟨c1, -⟩ := oa_cross hn h (k := 1) le_rfl (by lia)
      obtain ⟨c2, c2'⟩ := oa_cross hn h (k := numOuter Λ - 1) (by lia) (by lia)
      rw [show numOuter Λ - 1 + 1 = numOuter Λ by lia] at c2 c2'
      simp only [Nat.reduceAdd] at c1
      unfold mu at m1 mr
      rw [hak] at mr
      simp only [Nat.reduceAdd, Nat.reduceSub, ob_zero] at m1
      constructor
      · have l1 := compOf_psum_left hn h (k := 1) le_rfl (by lia)
        simp only [Nat.reduceSub, psum_zero] at l1
        have e1 := psum_eq_add_lam (compOf Λ) (show 1 ≤ 2 by lia)
        simp only [Nat.reduceSub] at e1
        have r1' := compOf_psum_right hn h (k := 1) le_rfl (by lia)
        simp only [Nat.reduceAdd] at r1'
        by_contra! hc
        rw [min_eq_right hc.le] at m1
        lia
      · by_contra! hc
        rw [min_eq_left hc.le] at mr
        lia [psum_eq_add_lam (compOf Λ) (show 1 ≤ numOuter Λ by lia),
          compOf_psum_left hn h (k := numOuter Λ) (by lia) le_rfl]
  · -- uniqueness: the psums of `λ` are read off the outer arcs
    rintro la la' ⟨hp, hs, hl, ha⟩ ⟨hp', hs', hl', ha'⟩
    have hr1 := numOuter_compArcs hp ha
    have hr2 := numOuter_compArcs hp' ha'
    have hlen : la.length = la'.length := by lia
    have hps : ∀ j, j ≤ la.length → psum la j = psum la' j := fun j hj ↦ by
      rcases Nat.lt_or_ge j (la.length - 2) with h1 | h1
      · have := (oa_ob_compArcs hp ha (k := j + 1) (by lia) (by lia)).1
        have := (oa_ob_compArcs hp' ha' (k := j + 1) (by lia) (by lia)).1
        simp only [Nat.add_sub_cancel] at *; lia
      · have := (oa_ob_compArcs hp ha (k := j - 1) (by lia) (by lia)).2
        have := (oa_ob_compArcs hp' ha' (k := j - 1) (by lia) (by lia)).2
        rw [show j - 1 + 1 = j by lia] at *; lia
    refine List.ext_getElem hlen fun j h1 h2 ↦ ?_
    lia [hps (j + 1) (by lia), hps j (by lia), psum_succ (ρ := la) (j := j) h1,
      psum_succ (ρ := la') (j := j) h2]

end Prop81

section Lemmas86_87

/-!
## Lemmas 8.6 and 8.7

For a weak composition $\lambda=(\lambda_1,\dots,\lambda_{r+1})$, let $M_1$, $M_2$, $N$,
$\overline N$, $D_1$, $D_2$ be the quantities of Lemma 8.5 for the sequences $(\mu_k)$ and
$(\nu_k)$ of $\lambda$ (`M1`, `M2`, `Nsum`, `Nbar`, `D1`, `D2`), and let
$$\Sigma(\lambda)=\sum_{2\le j<k\le r,\ j\equiv k\pmod{2}}
  (\mu_{j-1}\mu_k-\nu_j\nu_k)$$
(`crossSum`).

* `identity_comp_2`: Lemmas 8.4 and 8.5 combined. If $\lambda_1\le\lambda_2$,
  $\lambda_r\ge\lambda_{r+1}$ and all $\nu_k\ge0$, then
  $n(n+6)-12(\lvert A\rvert+m_{\mathrm{odd}}(A))=4q(D_1,D_2)+3\overline N^2+12\Sigma(\lambda)$
  for the arc set $A$ of (4) and $n=\lambda_1+\dots+\lambda_{r+1}$. This is the identity (7) in
  the proof of Lemma 8.6.
* `nuK_nonneg`: $\nu_k\ge0$ if $\Lambda$ is extremal and $\mathsf{Arc}(\Lambda)$ is given by (4).
* `identity_extremal`, `cross_terms_zero`: for extremal $\Lambda$ the left-hand side of (7) is
  $d(n)\le7$, so every summand of $\Sigma(\lambda)$ vanishes.
* `lemma_8_6`: $\nu_j=\mu_{j-1}$ for $2\le j\le r-2$ and $\nu_k=\mu_k$ for $4\le k\le r$.
* `lemma_8_7`: an extremal set partition has at most $4$ rainbows.
-/

/-! ### The quantities of Lemma 8.5 for a weak composition -/

/-- $\mu_k$ as an integer. -/
def muZ (la : List ℕ) (k : ℕ) : ℤ := mu la k

/-- $M_1=\sum_{1\le k\le r,\ k\text{ odd}}\mu_k$ for $\lambda=(\lambda_1,\dots,\lambda_{r+1})$. -/
def M1 (la : List ℕ) : ℤ := parSum (muZ la) 1 (la.length - 1) 1
/-- $M_2=\sum_{1\le k\le r,\ k\text{ even}}\mu_k$ for $\lambda=(\lambda_1,\dots,\lambda_{r+1})$. -/
def M2 (la : List ℕ) : ℤ := parSum (muZ la) 1 (la.length - 1) 0
/-- $N=\sum_{k=2}^{r}\nu_k$ for $\lambda=(\lambda_1,\dots,\lambda_{r+1})$. -/
def Nsum (la : List ℕ) : ℤ := ∑ k ∈ Icc 2 (la.length - 1), nuK la k
/-- $\overline N=\sum_{k=2}^{r}(-1)^k\nu_k$ for $\lambda=(\lambda_1,\dots,\lambda_{r+1})$. -/
def Nbar (la : List ℕ) : ℤ := ∑ k ∈ Icc 2 (la.length - 1), (-1) ^ k * nuK la k
/-- $D_1=M_1-N$. -/
def D1 (la : List ℕ) : ℤ := M1 la - Nsum la
/-- $D_2=M_2-N$. -/
def D2 (la : List ℕ) : ℤ := M2 la - Nsum la
/-- $\Sigma(\lambda)=\sum_{2\le j<k\le r,\ j\equiv k\pmod{2}}(\mu_{j-1}\mu_k-\nu_j\nu_k)$, the last
sum in Lemma 8.5 and in (7). -/
def crossSum (la : List ℕ) : ℤ :=
  ∑ k ∈ Icc 2 (la.length - 1), ∑ j ∈ (Ico 2 k).filter (fun j ↦ j % 2 = k % 2),
    (muZ la (j - 1) * muZ la k - nuK la j * nuK la k)

lemma sum_lam_eq_psum (la : List ℕ) (j : ℕ) : ∑ k ∈ Icc 1 j, (lam la k : ℤ) = psum la j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_Icc_succ_top (by lia), ih, psum_eq_add_lam la (show 1 ≤ j + 1 by lia),
      Nat.add_sub_cancel]
    push_cast; ring

lemma telescope (f g : ℕ → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Icc 2 r, (f (k - 1) + f k - g k) =
      2 * ∑ k ∈ Icc 1 r, f k - f 1 - f r - ∑ k ∈ Icc 2 r, g k := by
  induction r, hr using Nat.le_induction with
  | base => simp; ring
  | succ r hr ih =>
    rw [sum_Icc_succ_top (by lia), sum_Icc_succ_top (by lia), sum_Icc_succ_top (by lia), ih,
      Nat.add_sub_cancel]
    ring

lemma sum_Icc_one (f : ℕ → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Icc 1 r, f k = f 1 + ∑ k ∈ Icc 2 r, f k := by
  rw [← insert_Icc_add_one_left_eq_Icc hr, sum_insert (by simp)]; rfl

/-- $q(x,y)\ge0$. -/
lemma qform_nonneg (x y : ℤ) : 0 ≤ qform x y := by
  unfold qform; nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

/-- $\nu_j\le\mu_{j-1}$, since $\mu_j\le\lambda_j$. -/
lemma nuK_le_mu_pred (la : List ℕ) (j : ℕ) : nuK la j ≤ muZ la (j - 1) := by
  unfold nuK muZ mu
  lia [min_le_left (lam la j) (lam la (j + 1))]

/-- $\nu_k\le\mu_k$ for $k\ge1$, since $\mu_{k-1}\le\lambda_k$. -/
lemma nuK_le_mu (la : List ℕ) {k : ℕ} (hk : 1 ≤ k) : nuK la k ≤ muZ la k := by
  unfold nuK muZ mu
  simp only [show k - 1 + 1 = k by lia]
  lia [min_le_right (lam la (k - 1)) (lam la k)]

/-- Lemmas 8.4 and 8.5 combined: the identity (7) in the proof of Lemma 8.6. Let
$\lambda=(\lambda_1,\dots,\lambda_{r+1})$ be a list of natural numbers with $r\ge1$,
$\lambda_1\le\lambda_2$, $\lambda_r\ge\lambda_{r+1}$ and $\nu_k\ge0$ for $2\le k\le r$, let
$n=\lambda_1+\dots+\lambda_{r+1}$, and let $A$ be the arc set (4). Then
$$n(n+6)-12\bigl(\lvert A\rvert+m_{\mathrm{odd}}(A)\bigr)
  =4q(D_1,D_2)+3\overline N^2
  +12\sum_{2\le j<k\le r,\ j\equiv k\pmod{2}}(\mu_{j-1}\mu_k-\nu_j\nu_k).$$
The inequalities give $\mu_1=\lambda_1$ and $\mu_r=\lambda_{r+1}$, hence $n=2(M_1+M_2)-N$. -/
theorem identity_comp_2 (la : List ℕ) (hlen : 2 ≤ la.length) (h1 : lam la 1 ≤ lam la 2)
    (hr : lam la la.length ≤ lam la (la.length - 1))
    (hν : ∀ k ∈ Icc 2 (la.length - 1), 0 ≤ nuK la k) :
    (la.sum : ℤ) * (la.sum + 6) - 12 * (((compArcs la).card : ℤ) + mOdd (compArcs la)) =
      4 * qform (D1 la) (D2 la) + 3 * Nbar la ^ 2 + 12 * crossSum la := by
  obtain ⟨hcard, hmo, hm⟩ := lemma_8_4 la
  have key := lemma_8_5 (muZ la) (nuK la) (la.length - 1) (by lia)
    (fun k _ ↦ by simp [muZ]) hν
  simp only at key
  -- `n = 2M - N`
  have hmu1 : muZ la 1 = lam la 1 := by simp [muZ, mu, min_eq_left h1]
  have hmur : muZ la (la.length - 1) = lam la la.length := by
    simp only [muZ, mu, show la.length - 1 + 1 = la.length by lia, min_eq_right hr]
  have hn : (la.sum : ℤ) = 2 * (M1 la + M2 la) - Nsum la := by
    have t := telescope (muZ la) (fun k ↦ (lam la k : ℤ)) (r := la.length - 1) (by lia)
    have s := sum_lam_eq_psum la la.length
    rw [psum_length, ← Nat.sub_add_cancel (show 1 ≤ la.length by lia),
      sum_Icc_succ_top (by lia), sum_Icc_one _ (show 1 ≤ la.length - 1 by lia),
      Nat.sub_add_cancel (show 1 ≤ la.length by lia)] at s
    rw [M1, M2, add_comm, ← sum_eq_parSum, Nsum]
    simp only [nuK, muZ] at t hmu1 hmur ⊢
    rw [t]
    linarith
  have e1 : ((compArcs la).card : ℤ) + mOdd (compArcs la) =
      ∑ k ∈ Icc 1 (la.length - 1), muZ la k +
        ∑ k ∈ Icc 2 (la.length - 1), (muZ la (k - 1) * muZ la k - binom2 (nuK la k + 1)) := by
    rw [hmo, hm, hcard]; push_cast; rfl
  rwa [e1, hn]

section Extremal

variable {n : ℕ} {Λ : Finpartition (Icc 1 n)} (hn : 8 ≤ n) (h : IsExtremal n Λ)
include hn h

/-- Let $n\ge8$, let $\Lambda\vdash[n]$ be extremal, and let
$\lambda=(\lambda_1,\dots,\lambda_{r+1})$ have sum $n$, with $\mathsf{Arc}(\Lambda)$ given by
(4). Then $\nu_k\ge0$ for $2\le k\le r$: otherwise $\lambda_1+\dots+\lambda_{k-1}+1+\mu_k$
would be a singleton part of $\Lambda$, which Proposition 4.1 (i) excludes. -/
lemma nuK_nonneg {la : List ℕ} (hsum : la.sum = n) (hA : Arc Λ = compArcs la) {k : ℕ}
    (hk2 : 2 ≤ k) (hkr : k ≤ la.length - 1) : 0 ≤ nuK la k := by
  by_contra! hneg
  unfold nuK at hneg
  have e := psum_eq_add_lam la (show 1 ≤ k by lia)
  have hpk : psum la k ≤ n := by
    rw [← hsum, ← psum_length]; exact psum_mono la (by lia)
  set x := psum la (k - 1) + 1 + mu la k with hx
  -- `x` is an endpoint of an arc of `Λ`
  obtain ⟨c, hc, hcx⟩ : ∃ c ∈ compArcs la, c.1 = x ∨ c.2 = x := by
    rcases exists_arc_at hn h (x := x) (by rw [mem_Icc]; lia) with ⟨x', hx'⟩ | ⟨x', hx'⟩
    exacts [⟨_, hA ▸ hx', Or.inr rfl⟩, ⟨_, hA ▸ hx', Or.inl rfl⟩]
  obtain ⟨m, hm1, hmr, hcm⟩ := mem_compArcs.1 hc
  have b := rainbowArcs_bounds hm1 hcm
  obtain ⟨i, hi, rfl⟩ := mem_rainbowArcs.1 hcm
  simp only at hcx b
  rcases hcx with hcx | hcx
  · -- `x` is a left end: the arc lies in rainbow `k`
    rcases lt_trichotomy m k with hmk | rfl | hmk
    · lia [psum_mono la (show m ≤ k - 1 by lia)]
    · lia
    · lia [psum_mono la (show k ≤ m - 1 by lia)]
  · -- `x` is a right end: the arc lies in rainbow `k - 1`
    rcases lt_trichotomy (m + 1) k with hmk | hmk | hmk
    · lia [psum_mono la (show m + 1 ≤ k - 1 by lia)]
    · obtain rfl : k = m + 1 := hmk.symm
      simp only [Nat.add_sub_cancel] at *
      lia
    · lia [psum_mono la (show k ≤ m by lia)]

/-- The identity (7) for an extremal $\Lambda$. Let $n\ge8$, let $\Lambda\vdash[n]$ be extremal, and
let $\lambda=(\lambda_1,\dots,\lambda_{r+1})$ have sum $n$, with $r\ge1$,
$\lambda_1\le\lambda_2$, $\lambda_r\ge\lambda_{r+1}$ and $\mathsf{Arc}(\Lambda)$ given by (4).
Then $4q(D_1,D_2)+3\overline N^2+12\Sigma(\lambda)=d(n)$, where $\Sigma(\lambda)$ is `crossSum la`
and $d(n)=n(n+6)-12\nu(n)$ (`dfun`). -/
lemma identity_extremal {la : List ℕ} (hsum : la.sum = n) (hA : Arc Λ = compArcs la)
    (hlen : 2 ≤ la.length) (h1 : lam la 1 ≤ lam la 2)
    (hr : lam la la.length ≤ lam la (la.length - 1)) :
    4 * qform (D1 la) (D2 la) + 3 * Nbar la ^ 2 + 12 * crossSum la = dfun n := by
  have hid := identity_comp_2 la hlen h1 hr fun k hk ↦
    nuK_nonneg hn h hsum hA (mem_Icc.1 hk).1 (mem_Icc.1 hk).2
  have hval : ((compArcs la).card : ℤ) + mOdd (compArcs la) = nu n := by
    rw [← hA]; exact_mod_cast h.2
  have hd : (12 * nu n + dfun n : ℤ) = n * (n + 6) := by exact_mod_cast twelve_mul_nu_add_dfun n
  rw [← hid, hsum, hval]
  linarith

/-- The summands $\mu_{j-1}\mu_k-\nu_j\nu_k$ of `crossSum` are nonnegative. -/
private lemma cross_term_nonneg {la : List ℕ} (hsum : la.sum = n) (hA : Arc Λ = compArcs la) :
    ∀ k ∈ Icc 2 (la.length - 1), ∀ j ∈ (Ico 2 k).filter (fun j ↦ j % 2 = k % 2),
      0 ≤ muZ la (j - 1) * muZ la k - nuK la j * nuK la k := by
  intro k hk j hj
  simp only [mem_Icc, mem_filter, mem_Ico] at hk hj
  nlinarith [nuK_le_mu_pred la j, nuK_le_mu la (show 1 ≤ k by lia),
    nuK_nonneg hn h hsum hA hj.1.1 (show j ≤ la.length - 1 by lia),
    nuK_nonneg hn h hsum hA hk.1 hk.2]

private lemma crossSum_nonneg {la : List ℕ} (hsum : la.sum = n) (hA : Arc Λ = compArcs la) :
    0 ≤ crossSum la :=
  sum_nonneg fun k hk ↦ sum_nonneg (cross_term_nonneg hn h hsum hA k hk)

/-- The summands of $\Sigma(\lambda)$ (`crossSum`) vanish for an extremal $\Lambda$. Let $n\ge8$,
let $\Lambda\vdash[n]$ be extremal, and let $\lambda=(\lambda_1,\dots,\lambda_{r+1})$ have sum $n$,
with $r\ge1$, $\lambda_1\le\lambda_2$, $\lambda_r\ge\lambda_{r+1}$ and $\mathsf{Arc}(\Lambda)$
given by (4). Then $\mu_{j-1}\mu_k=\nu_j\nu_k$ for $2\le j<k\le r$ with $j\equiv k\pmod{2}$.
Indeed, the summands are nonnegative, and $\Sigma(\lambda)=0$ by (7) since $d(n)\le7$. -/
lemma cross_terms_zero {la : List ℕ} (hsum : la.sum = n) (hA : Arc Λ = compArcs la)
    (hlen : 2 ≤ la.length) (h1 : lam la 1 ≤ lam la 2)
    (hr : lam la la.length ≤ lam la (la.length - 1)) {j k : ℕ} (hj : 2 ≤ j) (hjk : j < k)
    (hkr : k ≤ la.length - 1) (hjk2 : j % 2 = k % 2) :
    muZ la (j - 1) * muZ la k = nuK la j * nuK la k := by
  have hterm := cross_term_nonneg hn h hsum hA
  have hd : (dfun n : ℤ) ≤ 7 := by exact_mod_cast lemma_4_4 n
  have hcs0 : crossSum la = 0 := by
    nlinarith [sq_nonneg (Nbar la), identity_extremal hn h hsum hA hlen h1 hr,
      crossSum_nonneg hn h hsum hA, qform_nonneg (D1 la) (D2 la)]
  have hk : k ∈ Icc 2 (la.length - 1) := mem_Icc.2 ⟨by lia, hkr⟩
  linarith [(sum_eq_zero_iff_of_nonneg (hterm k hk)).1 ((sum_eq_zero_iff_of_nonneg fun k hk ↦
    sum_nonneg (hterm k hk)).1 hcs0 k hk) j (mem_filter.2 ⟨mem_Ico.2 ⟨hj, hjk⟩, hjk2⟩)]

end Extremal

/-- If $a,b>0$, $0\le c\le a$, $d\le b$ and $ab=cd$, then $c=a$ and $d=b$. -/
lemma eq_of_mul_eq {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hca : c ≤ a) (hdb : d ≤ b) (h : a * b = c * d) : c = a ∧ d = b := by
  refine ⟨?_, ?_⟩ <;> by_contra hne
  · nlinarith [lt_of_le_of_ne hca hne]
  · nlinarith [lt_of_le_of_ne hdb hne]

section Lemma86

variable {n : ℕ} {Λ : Finpartition (Icc 1 n)} (hn : 8 ≤ n) (h : IsExtremal n Λ)
include hn h

/-- **Lemma 8.6.** Let $n\ge8$, let $\Lambda\vdash[n]$ be extremal, and let
$\lambda=\lambda_\Lambda=(\lambda_1,\dots,\lambda_{r+1})$. Then
$$\nu_j=\mu_{j-1}\quad\text{for }2\le j\le r-2,\qquad \nu_k=\mu_k\quad\text{for }4\le k\le r.$$
Here $\lambda$ is any composition of $n$ with $r\ge3$ such that $\mathsf{Arc}(\Lambda)$ is given by
(4); it equals $\lambda_\Lambda$ by the uniqueness in Proposition 8.1. -/
theorem lemma_8_6 {la : List ℕ} (hpos : ∀ x ∈ la, 0 < x) (hsum : la.sum = n)
    (hlen : 4 ≤ la.length) (hA : Arc Λ = compArcs la) :
    (∀ j, 2 ≤ j → j ≤ la.length - 1 - 2 → nuK la j = muZ la (j - 1)) ∧
      (∀ k, 4 ≤ k → k ≤ la.length - 1 → nuK la k = muZ la k) := by
  obtain ⟨⟨la0, ⟨hp0, hs0, hl0, hA0⟩, h12, hr0⟩, huniq⟩ := prop_8_1 hn h
  obtain rfl := huniq la la0 ⟨hpos, hsum, hlen, hA⟩ ⟨hp0, hs0, hl0, hA0⟩
  have key : ∀ j k, 2 ≤ j → j + 2 = k → k ≤ la.length - 1 →
      nuK la j = muZ la (j - 1) ∧ nuK la k = muZ la k := by
    intro j k hj hjk hkr
    exact eq_of_mul_eq (Nat.cast_pos.2 (mu_pos hpos (by lia) (by lia)))
      (Nat.cast_pos.2 (mu_pos hpos (by lia) (by lia)))
      (nuK_nonneg hn h hsum hA hj (by lia))
      (nuK_le_mu_pred la j) (nuK_le_mu la (by lia))
      (cross_terms_zero hn h hsum hA (by lia) h12 hr0 hj (by lia) hkr (by lia))
  exact ⟨fun j hj _ ↦ (key j (j + 2) hj rfl (by lia)).1,
    fun k hk hkr ↦ (key (k - 2) k (by lia) (by lia) hkr).2⟩

/-- **Lemma 8.7.** Let $n\ge8$. An extremal set partition $\Lambda\vdash[n]$ has at most $4$
rainbows. -/
theorem lemma_8_7 : {R | IsRainbow Λ R}.ncard ≤ 4 := by
  obtain ⟨⟨la, ⟨hp, hs, hl, hA⟩, h12, hr⟩, -⟩ := prop_8_1 hn h
  rw [ncard_rainbows hn h, ← numOuter, numOuter_compArcs hp hA]
  by_contra! hcon
  obtain ⟨h86a, h86b⟩ := lemma_8_6 hn h hp hs hl hA
  -- `|D₂| ≤ 1`
  have hD2 : -1 ≤ D2 la := by
    have hid := identity_extremal hn h hs hA (by lia) h12 hr
    have hd : (dfun n : ℤ) ≤ 7 := by exact_mod_cast lemma_4_4 n
    unfold qform at hid
    nlinarith [sq_nonneg (2 * D1 la - D2 la), sq_nonneg (Nbar la), crossSum_nonneg hn h hs hA]
  -- `N - M₂ ≥ μ₁ + μ₅ ≥ 2`
  set r := la.length - 1 with hrdef
  have hM2 : M2 la = ∑ k ∈ Icc 2 r, if k % 2 = 0 then muZ la k else 0 := by
    rw [M2, parSum, sum_Icc_one _ (show 1 ≤ r by lia)]
    simp
  have hdiff : Nsum la - M2 la = ∑ k ∈ Icc 2 r, (nuK la k - if k % 2 = 0 then muZ la k else 0) := by
    rw [hM2, Nsum, sum_sub_distrib]
  have hge := sum_le_sum_of_subset_of_nonneg (f := fun k ↦
    nuK la k - if k % 2 = 0 then muZ la k else 0) (show ({2, 3, 5} : Finset ℕ) ⊆ Icc 2 r by
      simp only [insert_subset_iff, singleton_subset_iff, mem_Icc]; lia) fun k hk hk' ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hk'
    obtain ⟨hk2, hkr⟩ := mem_Icc.1 hk
    split_ifs with he
    · rw [h86b k (by lia) hkr]; simp
    · simpa using nuK_nonneg hn h hs hA hk2 hkr
  rw [← hdiff, sum_insert (by decide), sum_insert (by decide), sum_singleton] at hge
  have e2 := h86a 2 le_rfl (by lia)
  have e3 := h86a 3 (by lia) (by lia)
  simp only [Nat.reduceSub] at e2 e3
  unfold D2 at hD2
  norm_num at hge
  have p1 : 0 < muZ la 1 := Nat.cast_pos.2 (mu_pos hp le_rfl (by lia))
  have p5 : 0 < muZ la 5 := Nat.cast_pos.2 (mu_pos hp (by lia) (by lia))
  linarith [h86b 5 (by lia) (by lia)]

end Lemma86

end Lemmas86_87

section Lemmas89_812

/-!
## Lemmas 8.9–8.12: the weak composition of length 5

A weak composition $\lambda=(\lambda_1,\dots,\lambda_5)\vDash n$ of length $5$ is a list of $5$
natural numbers with sum $n$. The conditions of Lemma 8.9 are:

* (P1) $0\le\lambda_1\le\lambda_2\le\lambda_3\ge\lambda_4\ge\lambda_5\ge0$ (`P1`);
* (P2) $\lambda_1=0$ implies $\lambda_3>\lambda_4$ (`P2`);
* (P3) $\mathsf{Arc}(\Lambda)$ is given by (4), i.e. `Arc Λ = compArcs la`.

The results:

* `compArcs_cons_zero`, `compArcs_append_zero`: a zero at either end of $\lambda$ does not change
  (4). `numOuter_le`: if $\mathsf{Arc}(\Lambda)$ is given by (4) for a list of length $r+1$, then
  $\Lambda$ has at most $r$ outer arcs.
* `lemma_8_9`: for $n\ge8$, an extremal $\Lambda\vdash[n]$ has a unique weak composition of length
  $5$ with (P1)–(P3).
* `lemma_8_10`, `lemma_8_11`: formulas for this weak composition in terms of $n$, $\lambda_1$,
  $D_1$, $D_2$ and $\overline N$, and conditions (i)–(v) on $(D_1,D_2,\overline N)$ (`CondD`).
* `lemma_8_12`: conversely, a weak composition of length $5$ with (P1) gives a unique
  $\Lambda_\lambda\vdash[n]$ with arcs (4), which is extremal if (i)–(v) hold.
* `K_eq_ncard_validComps`: for $n\ge8$, $K_n$ is the number of weak compositions of length $5$
  with (P1), (P2) and (i)–(v) (`validComps`).
-/

/-! ### Zeros at the ends of a weak composition -/

lemma lam_cons_succ (a : ℕ) (l : List ℕ) {k : ℕ} (hk : 1 ≤ k) : lam (a :: l) (k + 1) = lam l k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by lia⟩
  simp [lam]

lemma rainbowArcs_cons_zero (l : List ℕ) {k : ℕ} (hk : 1 ≤ k) :
    rainbowArcs (0 :: l) (k + 1) = rainbowArcs l k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by lia⟩
  unfold rainbowArcs mu
  rw [lam_cons_succ 0 l hk, lam_cons_succ 0 l (show 1 ≤ k + 1 + 1 by lia)]
  simp

/-- A zero at the start of $\lambda$ does not change the arc set (4). -/
lemma compArcs_cons_zero (l : List ℕ) : compArcs (0 :: l) = compArcs l := by
  ext c
  simp only [mem_compArcs, List.length_cons, Nat.add_sub_cancel]
  constructor
  · rintro ⟨k, hk1, hk2, hc⟩
    obtain rfl | hk := hk1.eq_or_lt
    · simp [rainbowArcs, mu, lam] at hc
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by lia⟩
      rw [rainbowArcs_cons_zero l (by lia)] at hc
      exact ⟨k, by lia, by lia, hc⟩
  · rintro ⟨k, hk1, hk2, hc⟩
    exact ⟨k + 1, by lia, by lia, by rwa [rainbowArcs_cons_zero l hk1]⟩

lemma psum_append_zero (l : List ℕ) (j : ℕ) : psum (l ++ [0]) j = psum l j := by
  unfold psum
  rw [List.take_append, List.sum_append]
  rcases Nat.eq_zero_or_pos (j - l.length) with h | h
  · simp [h]
  · obtain ⟨m, hm⟩ : ∃ m, j - l.length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    simp [hm]

lemma lam_append_zero (l : List ℕ) (k : ℕ) : lam (l ++ [0]) k = lam l k := by
  unfold lam
  rcases lt_or_ge (k - 1) l.length with h | h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_default _ _ h]
    rcases Nat.eq_zero_or_pos (k - 1 - l.length) with h' | h'
    · simp
    · rw [List.getD_eq_default]; simp; lia

/-- A zero at the end of $\lambda$ does not change the arc set (4). -/
lemma compArcs_append_zero (l : List ℕ) : compArcs (l ++ [0]) = compArcs l := by
  have hr : ∀ k, rainbowArcs (l ++ [0]) k = rainbowArcs l k := fun k ↦ by
    simp only [rainbowArcs, mu, lam_append_zero, psum_append_zero]
  ext c
  simp only [mem_compArcs, hr, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  constructor
  · rintro ⟨k, hk1, hk2, hc⟩
    refine ⟨k, hk1, ?_, hc⟩
    by_contra hk
    obtain ⟨i, hi, -⟩ := mem_rainbowArcs.1 hc
    rw [mu, show k = l.length by lia, show lam l (l.length + 1) = 0 by
      rw [lam, Nat.add_sub_cancel]; exact List.getD_eq_default _ _ le_rfl] at hi
    lia
  · rintro ⟨k, hk1, hk2, hc⟩; exact ⟨k, hk1, by lia, hc⟩

/-- If $\mathsf{Arc}(\Lambda)$ is given by (4) for a weak composition $\lambda$ of length $r+1$,
then $\Lambda$ has at most $r$ outer arcs: each outer arc lies in some rainbow $R_k$, and two
outer arcs cannot lie in the same rainbow, since the arcs of a rainbow are nested. -/
lemma numOuter_le {n : ℕ} {Λ : Finpartition (Icc 1 n)} {l : List ℕ} (hA : Arc Λ = compArcs l) :
    numOuter Λ ≤ l.length - 1 := by
  unfold numOuter
  calc (outerArcs Λ).card ≤ (Icc 1 (l.length - 1)).card := by
        apply card_le_card_of_forall_subsingleton (fun c k ↦ c ∈ rainbowArcs l k)
        · intro c hc
          obtain ⟨k, hk1, hk2, hck⟩ := mem_compArcs.1 (hA ▸ (mem_outerArcs.1 hc).1)
          exact ⟨k, mem_Icc.2 ⟨hk1, hk2⟩, hck⟩
        · rintro k - c ⟨hco, hcr⟩ c' ⟨hco', hcr'⟩
          rcases lt_trichotomy c.1 c'.1 with hlt | heq | hgt
          · exact absurd ⟨hlt, rainbow_nested hcr hcr' hlt⟩
              ((mem_outerArcs.1 hco').2 c (mem_outerArcs.1 hco).1)
          · exact rainbow_inj_fst hcr hcr' heq
          · exact absurd ⟨hgt, rainbow_nested hcr' hcr hgt⟩
              ((mem_outerArcs.1 hco).2 c' (mem_outerArcs.1 hco').1)
    _ = l.length - 1 := by simp

/-! ### Conditions (P1), (P2) and (i)–(v) -/

/-- Condition (P1) of Lemma 8.9: $\lambda_1\le\lambda_2\le\lambda_3\ge\lambda_4\ge\lambda_5$. The
conditions $\lambda_1,\lambda_5\ge0$ of the paper are automatic in $\mathbb N$. -/
def P1 (la : List ℕ) : Prop :=
  lam la 1 ≤ lam la 2 ∧ lam la 2 ≤ lam la 3 ∧ lam la 4 ≤ lam la 3 ∧ lam la 5 ≤ lam la 4

/-- Condition (P2) of Lemma 8.9: $\lambda_1=0$ implies $\lambda_3>\lambda_4$. -/
def P2 (la : List ℕ) : Prop := lam la 1 = 0 → lam la 4 < lam la 3

/-- Conditions (i)–(v) of Lemma 8.10 on $(D_1,D_2,\overline N)$:
(i) if $n\equiv0\pmod{3}$, then $D_1=D_2=0$;
(ii) if $n\equiv1\pmod{3}$, then $(D_1,D_2)\in\{(-1,0),(0,-1),(1,1)\}$;
(iii) if $n\equiv2\pmod{3}$, then $(D_1,D_2)\in\{(1,0),(0,1),(-1,-1)\}$;
(iv) if $n\equiv0\pmod{2}$, then $\overline N=0$;
(v) if $n\equiv1\pmod{2}$, then $\overline N\in\{-1,1\}$. -/
def CondD (n : ℕ) (D1 D2 Nb : ℤ) : Prop :=
  (n % 3 = 0 → D1 = 0 ∧ D2 = 0) ∧
  (n % 3 = 1 → (D1 = -1 ∧ D2 = 0) ∨ (D1 = 0 ∧ D2 = -1) ∨ (D1 = 1 ∧ D2 = 1)) ∧
  (n % 3 = 2 → (D1 = 1 ∧ D2 = 0) ∨ (D1 = 0 ∧ D2 = 1) ∨ (D1 = -1 ∧ D2 = -1)) ∧
  (n % 2 = 0 → Nb = 0) ∧ (n % 2 = 1 → Nb = -1 ∨ Nb = 1)

lemma list4 {la : List ℕ} (hl : la.length = 4) : ∃ a b c d, la = [a, b, c, d] := by
  match la, hl with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

lemma list5 {la : List ℕ} (hl : la.length = 5) : ∃ a b c d e, la = [a, b, c, d, e] := by
  match la, hl with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

/-- The quantities of Lemma 8.5 for $\lambda=(a,b,c,d,e)$ with (P1), as in the proof of
Lemma 8.10: $\nu_2=a$, $\nu_3=b-c+d$, $\nu_4=e$, $D_1=-b+c-e$, $D_2=-a+c-d$,
$\overline N=a-b+c-d+e$, and $\Sigma(\lambda)=0$ (`crossSum`). -/
lemma spec5 {a b c d e : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : d ≤ c) (h4 : e ≤ d) :
    nuK [a, b, c, d, e] 2 = a ∧ nuK [a, b, c, d, e] 3 = (b : ℤ) - c + d ∧
      nuK [a, b, c, d, e] 4 = e ∧
      D1 [a, b, c, d, e] = -(b : ℤ) + c - e ∧ D2 [a, b, c, d, e] = -(a : ℤ) + c - d ∧
      Nbar [a, b, c, d, e] = (a : ℤ) - b + c - d + e ∧ crossSum [a, b, c, d, e] = 0 := by
  have m1 : muZ [a, b, c, d, e] 1 = a := by simp [muZ, mu, lam]; lia
  have m2 : muZ [a, b, c, d, e] 2 = b := by simp [muZ, mu, lam]; lia
  have m3 : muZ [a, b, c, d, e] 3 = d := by simp [muZ, mu, lam]; lia
  have m4 : muZ [a, b, c, d, e] 4 = e := by simp [muZ, mu, lam]; lia
  have n2 : nuK [a, b, c, d, e] 2 = a := by simp [nuK, mu, lam]; lia
  have n3 : nuK [a, b, c, d, e] 3 = (b : ℤ) - c + d := by simp [nuK, mu, lam]; lia
  have n4 : nuK [a, b, c, d, e] 4 = e := by simp [nuK, mu, lam]; lia
  have hlen : [a, b, c, d, e].length - 1 = 4 := rfl
  have hI14 : Icc 1 4 = {1, 2, 3, 4} := by decide
  have hI24 : Icc 2 4 = {2, 3, 4} := by decide
  have hM1 : M1 [a, b, c, d, e] = a + d := by
    rw [M1, parSum, hlen, hI14]; simp [m1, m3]
  have hM2 : M2 [a, b, c, d, e] = b + e := by
    rw [M2, parSum, hlen, hI14]; simp [m2, m4]
  have hN : Nsum [a, b, c, d, e] = (a : ℤ) + (b - c + d) + e := by
    rw [Nsum, hlen, hI24]; simp [n2, n3, n4]; ring
  refine ⟨n2, n3, n4, ?_, ?_, ?_, ?_⟩
  · rw [D1, hM1, hN]; ring
  · rw [D2, hM2, hN]; ring
  · rw [Nbar, hlen, hI24]; simp [n2, n3, n4]; ring
  · have f2 : (Ico 2 2).filter (fun j ↦ j % 2 = 2 % 2) = ∅ := by decide
    have f3 : (Ico 2 3).filter (fun j ↦ j % 2 = 3 % 2) = ∅ := by decide
    have f4 : (Ico 2 4).filter (fun j ↦ j % 2 = 4 % 2) = {2} := by decide
    rw [crossSum, hlen, hI24, sum_insert (by decide), sum_insert (by decide), sum_singleton, f2,
      f3, f4]
    simp [m1, m4, n2, n4]

/-- $d(n)=d(n\bmod6)$, by Lemma 4.3. -/
lemma dfun_mod6 (n : ℕ) : dfun n = dfun (n % 6) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 6 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by lia⟩
      rw [lemma_4_3, ih m (by lia), Nat.add_mod_right]

/-- Conditions (i)–(v) for $(D_1,D_2,\overline N)=(x,y,z)$ follow from $4q(x,y)+3z^2=d(n)$ and the
congruences $n+x+y\equiv0\pmod{3}$ and $n+z\equiv0\pmod{2}$. The proof bounds
$x,y,z\in\{-1,0,1\}$ and checks all cases for each residue of $n$ modulo $6$. -/
lemma condD_of {n : ℕ} {x y z : ℤ} (h : 4 * qform x y + 3 * z ^ 2 = dfun n)
    (h3 : (3 : ℤ) ∣ n + x + y) (h2 : (2 : ℤ) ∣ n + z) : CondD n x y z := by
  have hd : (dfun n : ℤ) ≤ 7 := by exact_mod_cast lemma_4_4 n
  have hq := qform_nonneg x y
  unfold qform at hq h
  obtain ⟨hz1, hz2⟩ : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hy1, hy2⟩ : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2 * x - y), sq_nonneg z]
  obtain ⟨hx1, hx2⟩ : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2 * y - x), sq_nonneg z]
  rw [dfun_mod6] at h
  have hu : n % 6 < 6 := Nat.mod_lt _ (by lia)
  generalize hu' : n % 6 = u at h hu
  unfold CondD
  interval_cases u <;> interval_cases x <;> interval_cases y <;> interval_cases z <;>
    norm_num [dfun, nu] at h <;> lia

/-- Conversely, (i)–(v) imply $4q(x,y)+3z^2\le7$ and $x,y,z\in\{-1,0,1\}$. -/
lemma condD_bound {n : ℕ} {x y z : ℤ} (h : CondD n x y z) :
    4 * qform x y + 3 * z ^ 2 ≤ 7 ∧ -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ z ∧ z ≤ 1 := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := h
  obtain ⟨hq, hxy⟩ : qform x y ≤ 1 ∧ -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by lia) with h | h | h
    · obtain ⟨rfl, rfl⟩ := c0 h; norm_num [qform]
    · rcases c1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [qform]
    · rcases c2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [qform]
  obtain ⟨hz, hz'⟩ : z ^ 2 ≤ 1 ∧ -1 ≤ z ∧ z ≤ 1 := by
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by lia) with h | h
    · rw [c3 h]; norm_num
    · rcases c4 h with rfl | rfl <;> norm_num
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hxy
  exact ⟨by linarith, hx1, hx2, hy1, hy2, hz'⟩

section Weak

variable {n : ℕ} {Λ : Finpartition (Icc 1 n)} (hn : 8 ≤ n) (h : IsExtremal n Λ)
include hn h

/-- For $n\ge8$, an extremal $\Lambda\vdash[n]$ has at most $4$ outer arcs (Lemma 8.7). -/
lemma numOuter_le_four : numOuter Λ ≤ 4 := by
  simpa only [numOuter, ncard_rainbows hn h] using lemma_8_7 hn h

/-- **Lemma 8.9.** Let $n\ge8$ and let $\Lambda\vdash[n]$ be extremal. Then there is a unique weak
composition $\lambda=(\lambda_1,\dots,\lambda_5)\vDash n$ of length $5$ such that
(P1) $0\le\lambda_1\le\lambda_2\le\lambda_3\ge\lambda_4\ge\lambda_5\ge0$,
(P2) $\lambda_1=0$ implies $\lambda_3>\lambda_4$, and
(P3) $\mathsf{Arc}(\Lambda)$ is given by (4). -/
theorem lemma_8_9 : ∃! la : List ℕ,
    la.length = 5 ∧ la.sum = n ∧ P1 la ∧ P2 la ∧ Arc Λ = compArcs la := by
  have hr3 := numOuter_ge_three hn h
  obtain ⟨⟨la0, ⟨hp, hs, hl, hA⟩, h12, hr⟩, huniq⟩ := prop_8_1 hn h
  have short : ∀ l : List ℕ, l.length ≤ 3 → Arc Λ ≠ compArcs l := fun l hl he ↦ by
    lia [numOuter_le he]
  -- existence
  have hex : ∃ la : List ℕ, la.length = 5 ∧ la.sum = n ∧ P1 la ∧ P2 la ∧ Arc Λ = compArcs la := by
    rcases (show la0.length = 4 ∨ la0.length = 5 by
      lia [numOuter_le_four hn h, numOuter_compArcs hp hA]) with h4 | h5
    · obtain ⟨a, b, c, d, rfl⟩ := list4 h4
      simp [lam] at h12 hr hp hs
      by_cases hbc : b ≤ c
      · refine ⟨[a, b, c, d, 0], rfl, by simp; lia, ?_, ?_, by
          rw [hA, show [a, b, c, d, 0] = [a, b, c, d] ++ [0] from rfl, compArcs_append_zero]⟩ <;>
          simp [P1, P2, lam] <;> lia
      · refine ⟨[0, a, b, c, d], rfl, by simp; lia, ?_, ?_, by rw [hA, compArcs_cons_zero]⟩ <;>
          simp [P1, P2, lam] <;> lia
    · obtain ⟨a, b, c, d, e, rfl⟩ := list5 h5
      obtain ⟨h86a, h86b⟩ := lemma_8_6 hn h hp hs (by simp) hA
      have e2 := h86a 2 le_rfl (by simp)
      have e4 := h86b 4 le_rfl (by simp)
      simp [nuK, muZ, mu, lam] at e2 e4 h12 hr hp
      refine ⟨_, rfl, hs, ?_, ?_, hA⟩ <;> simp [P1, P2, lam] <;> lia
  -- uniqueness: every such `λ` is `λ_Λ` with a zero added at one end, if `r = 3`
  have hcore : ∀ la : List ℕ, la.length = 5 → la.sum = n → P1 la → P2 la →
      Arc Λ = compArcs la →
      (la = la0) ∨ (la = 0 :: la0 ∧ lam la0 3 < lam la0 2) ∨
        (la = la0 ++ [0] ∧ lam la0 2 ≤ lam la0 3) := by
    intro la hl5 hs' hP1 hP2 hA'
    obtain ⟨a, b, c, d, e, rfl⟩ := list5 hl5
    simp [P1, P2, lam] at hP1 hP2 hs'
    have huniq' := fun l hl' ↦ huniq l la0 hl' ⟨hp, hs, hl, hA⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos e with rfl | he
    · exact (short [b, c, d] (by simp) (by rw [hA', compArcs_cons_zero,
        show [b, c, d, 0] = [b, c, d] ++ [0] from rfl, compArcs_append_zero])).elim
    · obtain rfl | hb := Nat.eq_zero_or_pos b
      · exact (short [c, d, e] (by simp)
          (by rw [hA', compArcs_cons_zero, compArcs_cons_zero])).elim
      obtain rfl := huniq' [b, c, d, e] ⟨by simp; lia, by simp; lia, by simp,
        by rw [hA', compArcs_cons_zero]⟩
      exact Or.inr (Or.inl ⟨rfl, by simp [lam]; lia⟩)
    · obtain rfl | hd := Nat.eq_zero_or_pos d
      · exact (short [a, b, c] (by simp) (by
          rw [hA', show [a, b, c, 0, 0] = ([a, b, c] ++ [0]) ++ [0] from rfl,
            compArcs_append_zero, compArcs_append_zero])).elim
      obtain rfl := huniq' [a, b, c, d] ⟨by simp; lia, by simp; lia, by simp, by
        rw [hA', show [a, b, c, d, 0] = [a, b, c, d] ++ [0] from rfl, compArcs_append_zero]⟩
      exact Or.inr (Or.inr ⟨rfl, by simp [lam]; lia⟩)
    · exact Or.inl (huniq' _ ⟨by simp; lia, by simp; lia, by simp, hA'⟩)
  obtain ⟨la, hl1, hs1, hP1, hP2, hA1⟩ := hex
  refine ⟨la, ⟨hl1, hs1, hP1, hP2, hA1⟩, fun la' ⟨hl2, hs2, hQ1, hQ2, hA2⟩ ↦ ?_⟩
  rcases hcore la hl1 hs1 hP1 hP2 hA1 with e1 | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;>
    rcases hcore la' hl2 hs2 hQ1 hQ2 hA2 with e2 | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;>
    first
    | (rw [e1, e2]; done)
    | (exfalso; rw [e1] at hl1; rw [e2] at hl2; simp at hl1 hl2; lia)

/-- **Lemma 8.10.** Let $n\ge8$, let $\Lambda\vdash[n]$ be extremal, and let
$\lambda=(\lambda_1,\dots,\lambda_5)\vDash n$ be the weak composition of Lemma 8.9. With
$D_1,D_2,\overline N$ as in Lemma 8.5,
$$\lambda_3=\tfrac13(n+D_1+D_2),\quad
  \lambda_5=\tfrac12(n+\overline N)-\lambda_1-\lambda_3,\quad
  \lambda_2=\lambda_3-\lambda_5-D_1,\quad
  \lambda_4=\lambda_3-\lambda_1-D_2,$$
and conditions (i)–(v) hold (`CondD`).

Here $\lambda$ is any weak composition of length $5$ with (P1) and (P3); with (P2) as well, it
is the one of Lemma 8.9 by uniqueness. The equations are stated in $\mathbb Q$. -/
theorem lemma_8_10 {la : List ℕ} (hl : la.length = 5) (hs : la.sum = n) (hP1 : P1 la)
    (hA : Arc Λ = compArcs la) :
    (lam la 3 : ℚ) = (n + D1 la + D2 la) / 3 ∧
      (lam la 5 : ℚ) = (n + Nbar la) / 2 - lam la 1 - lam la 3 ∧
      (lam la 2 : ℚ) = lam la 3 - lam la 5 - D1 la ∧
      (lam la 4 : ℚ) = lam la 3 - lam la 1 - D2 la ∧
      CondD n (D1 la) (D2 la) (Nbar la) := by
  obtain ⟨a, b, c, d, e, rfl⟩ := list5 hl
  obtain ⟨p1, p2, p3, p4⟩ : a ≤ b ∧ b ≤ c ∧ d ≤ c ∧ e ≤ d := by simpa [P1, lam] using hP1
  obtain ⟨-, -, -, hD1, hD2, hNb, hcs⟩ := spec5 p1 p2 p3 p4
  have hid := identity_extremal hn h hs hA (by simp) hP1.1 hP1.2.2.2
  rw [hcs, hD1, hD2, hNb] at hid
  rw [hD1, hD2, hNb]
  replace hs : a + b + c + d + e = n := by simpa [add_assoc] using hs
  have hsZ : (n : ℤ) = a + b + c + d + e := by exact_mod_cast hs.symm
  have hsQ : (n : ℚ) = a + b + c + d + e := by exact_mod_cast hs.symm
  simp only [lam, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceSub]
  push_cast
  exact ⟨by rw [hsQ]; ring, by rw [hsQ]; ring, by ring, by ring, condD_of (by linarith)
    ⟨c, by rw [hsZ]; ring⟩ ⟨a + c + e, by rw [hsZ]; ring⟩⟩

/-- $\Delta(u,D_1,D_2,\overline N)$ of Lemma 8.11, as a list of rationals:
$$\Bigl(0,\ \frac{u-2D_1+4D_2-3\overline N}{6},\ \frac{u+D_1+D_2}{3},\ \frac{u+D_1-2D_2}{3},
  \ \frac{u-2D_1-2D_2+3\overline N}{6}\Bigr).$$ -/
def Delta (u : ℕ) (D1 D2 Nb : ℤ) : List ℚ :=
  [0, (u - 2 * D1 + 4 * D2 - 3 * Nb) / 6, (u + D1 + D2) / 3, (u + D1 - 2 * D2) / 3,
    (u - 2 * D1 - 2 * D2 + 3 * Nb) / 6]

/-- **Lemma 8.11.** Let $n\ge8$, let $\Lambda\vdash[n]$ be extremal, let
$\lambda=(\lambda_1,\dots,\lambda_5)\vDash n$ be the weak composition of Lemma 8.9, and write
$n=6t+u$ with $0\le u\le5$. Then
$$\lambda=(\lambda_1,\ t+\lambda_1,\ 2t,\ 2t-\lambda_1,\ t-\lambda_1)
  +\Delta(u,D_1,D_2,\overline N).$$

Here $\lambda$ is any weak composition of length $5$ with (P1) and (P3), $n=6t+u$ need not have
$u\le5$, and the identity is between lists of rationals (the sum is entrywise). -/
theorem lemma_8_11 {la : List ℕ} (hl : la.length = 5) (hs : la.sum = n) (hP1 : P1 la)
    (hA : Arc Λ = compArcs la) {t u : ℕ} (htu : n = 6 * t + u) :
    la.map (fun x : ℕ ↦ (x : ℚ)) =
      List.zipWith (· + ·)
        [(lam la 1 : ℚ), t + lam la 1, 2 * t, 2 * t - lam la 1, t - lam la 1]
        (Delta u (D1 la) (D2 la) (Nbar la)) := by
  obtain ⟨h3, h5, h2, h4, -⟩ := lemma_8_10 hn h hl hs hP1 hA
  obtain ⟨a, b, c, d, e, rfl⟩ := list5 hl
  simp only [lam, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceSub] at h3 h5 h2 h4 ⊢
  rw [show (n : ℚ) = 6 * t + u by rw [htu]; push_cast; ring] at h3 h5
  simp only [Delta, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.cons.injEq, add_zero, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Weak

/-- **Lemma 8.12.** Let $n\ge8$ and let $\lambda=(\lambda_1,\dots,\lambda_5)\vDash n$ be a weak
composition with (P1). Then there is a unique set partition $\Lambda_\lambda\vdash[n]$
whose set of arcs is given by (4). Moreover, if (i)–(v) of Lemma 8.10 hold, then $\Lambda_\lambda$
is extremal. -/
theorem lemma_8_12 {n : ℕ} (hn : 8 ≤ n) {la : List ℕ} (hl : la.length = 5) (hs : la.sum = n)
    (hP1 : P1 la) :
    (∃! Λ : Finpartition (Icc 1 n), Arc Λ = compArcs la) ∧
      (CondD n (D1 la) (D2 la) (Nbar la) →
        ∀ Λ : Finpartition (Icc 1 n), Arc Λ = compArcs la → IsExtremal n Λ) := by
  obtain ⟨hex, h3, -⟩ := lemma_8_3 la hs
  refine ⟨hex, fun hC Λ hA ↦ ⟨by rwa [IsThreeNoncrossing, hA], ?_⟩⟩
  obtain ⟨a, b, c, d, e, rfl⟩ := list5 hl
  obtain ⟨p1, p2, p3, p4⟩ : a ≤ b ∧ b ≤ c ∧ d ≤ c ∧ e ≤ d := by simpa [P1, lam] using hP1
  obtain ⟨n2, n3, n4, hD1, hD2, hNb, hcs⟩ := spec5 p1 p2 p3 p4
  obtain ⟨hb, x1, x2, y1, y2, z1, z2⟩ := condD_bound hC
  simp only [hD1, hD2, hNb] at hb x1 x2 y1 y2 z1 z2
  have hν : ∀ k ∈ Icc 2 ([a, b, c, d, e].length - 1), 0 ≤ nuK [a, b, c, d, e] k := fun k hk ↦ by
    obtain ⟨hk1, hk2⟩ : 2 ≤ k ∧ k ≤ 4 := mem_Icc.1 hk
    interval_cases k
    · rw [n2]; positivity
    · have : a + b + c + d + e = n := by simpa [add_assoc] using hs
      rw [n3]; lia
    · rw [n4]; positivity
  have hid := identity_comp_2 [a, b, c, d, e] (by simp) hP1.1 hP1.2.2.2 hν
  have hcast : ((n * (n + 6) : ℕ) : ℤ) = (n : ℤ) * (n + 6) := by push_cast; ring
  rw [hcs, hD1, hD2, hNb, hs, ← Nat.cast_add, ← hcast] at hid
  have hq : 0 ≤ 4 * qform (-(b : ℤ) + c - e) (-(a : ℤ) + c - d) +
      3 * ((a : ℤ) - b + c - d + e) ^ 2 := by
    have := qform_nonneg (-(b : ℤ) + c - e) (-(a : ℤ) + c - d); positivity
  rw [hA, nu]
  generalize n * (n + 6) = P at hid
  lia

/-- The weak compositions $\lambda\vDash n$ of length $5$ with (P1), (P2) and (i)–(v). For $n\ge8$
they correspond to the extremal set partitions of $[n]$ (`K_eq_ncard_validComps`). -/
def validComps (n : ℕ) : Set (List ℕ) :=
  {la | la.length = 5 ∧ la.sum = n ∧ P1 la ∧ P2 la ∧ CondD n (D1 la) (D2 la) (Nbar la)}

/-- For $n\ge8$, $K_n$ is the number of weak compositions $\lambda\vDash n$ of length $5$ with
(P1), (P2) and (i)–(v). The map $\lambda\mapsto\Lambda_\lambda$ is a bijection from these weak
compositions onto the extremal set partitions of $[n]$: it is well defined by Lemma 8.12, injective
by the uniqueness in Lemma 8.9, and surjective by Lemmas 8.9 and 8.10. -/
theorem K_eq_ncard_validComps {n : ℕ} (hn : 8 ≤ n) : K n = (validComps n).ncard := by
  have hex : ∀ la ∈ validComps n, ∃ Λ : Finpartition (Icc 1 n), Arc Λ = compArcs la :=
    fun la hla ↦ (lemma_8_12 hn hla.1 hla.2.1 hla.2.2.1).1.exists
  have hext : ∀ la (hla : la ∈ validComps n), IsExtremal n (hex la hla).choose := fun la hla ↦
    (lemma_8_12 hn hla.1 hla.2.1 hla.2.2.1).2 hla.2.2.2.2 _ (hex la hla).choose_spec
  rw [K]
  refine (Set.ncard_congr (fun la hla ↦ (hex la hla).choose) hext
    (fun la la' hla hla' heq ↦ ?_) fun Λ hΛ ↦ ?_).symm
  · exact (lemma_8_9 hn (hext la hla)).unique
      ⟨hla.1, hla.2.1, hla.2.2.1, hla.2.2.2.1, (hex la hla).choose_spec⟩
      ⟨hla'.1, hla'.2.1, hla'.2.2.1, hla'.2.2.2.1, heq ▸ (hex la' hla').choose_spec⟩
  · obtain ⟨la, ⟨hl, hs, hP1, hP2, hA⟩, -⟩ := lemma_8_9 hn hΛ
    have hmem : la ∈ validComps n :=
      ⟨hl, hs, hP1, hP2, (lemma_8_10 hn hΛ hl hs hP1 hA).2.2.2.2⟩
    exact ⟨la, hmem, eq_of_Arc_eq ((hex la hmem).choose_spec.trans hA.symm)⟩

end Lemmas89_812

section Table1

/-!
## Counting the weak compositions (Table 1)

Let $n=6t+u\ge8$ with $0\le u\le5$. By Lemma 8.10, a weak composition $\lambda=(a,b,c,d,e)$ with
(P1) is determined by $(D_1,D_2,\overline N,a)$, and (i)–(v) force
$D_1,D_2,\overline N\in\{-1,0,1\}$. With $c=(n+D_1+D_2)/3$ and $h=(n+\overline N)/2$ we have
$e=h-a-c$, $b=c-e-D_1$ and $d=c-a-D_2$, and then (P1) and (P2) say that $a$ lies in an interval
(the column "range of $a$" of Table 1). Summing the lengths of these intervals over the admissible
triples $(D_1,D_2,\overline N)$ (the rows of Table 1) gives $n/\gcd(n,6)$.

* `ncard_validComps_eq`: $\lambda\mapsto(D_1,D_2,\overline N,\lambda_1)$ is a bijection from
  `validComps n` onto `quads n`.
* `card_row`: for a row $(D_1,D_2,\overline N)$ (`rowC`), the number of values of $a$ is $t+g$,
  where the constant $g$ (`rowG`) depends only on $u$ and the row.
* `rows_data`: for each $u$, the number of rows and the sum of the constants $g$, by `decide`.
  The column "total" of Table 1 is $t$, $6t+1$, $3t+1$, $2t+1$, $3t+2$, $6t+5$ for
  $u=0,\dots,5$.
* `ncard_validComps`: the total is $n/\gcd(n,6)$.
* `K_large`: hence $K_n=n/\gcd(n,6)$ for $n\ge8$ (Theorem 1.3).

Instead of listing the $21$ rows of Table 1, the count is computed uniformly in $u$.
-/

/-- The set $\{-1,0,1\}$ of possible values of $D_1$, $D_2$ and $\overline N$. -/
def box : Finset ℤ := {-1, 0, 1}

/-- $\lambda_3=(n+D_1+D_2)/3$ (Lemma 8.10), for $(D_1,D_2)=(x,y)$, with integer division. -/
def cZ (n : ℕ) (x y : ℤ) : ℤ := ((n : ℤ) + x + y) / 3
/-- $\lambda_1+\lambda_3+\lambda_5=(n+\overline N)/2$ (Lemma 8.10), for $\overline N=z$, with
integer division. -/
def hZ (n : ℕ) (z : ℤ) : ℤ := ((n : ℤ) + z) / 2

/-- The quadruple $(D_1,D_2,\overline N,a)=(x,y,z,a)$ comes from a weak composition in
`validComps n`. That is, $(x,y,z)$ satisfies (i)–(v), $3\mid n+x+y$, $2\mid n+z$, and with
$c=$ `cZ n x y`, $e=$ `hZ n z` $-a-c$, $b=c-e-x$ and $d=c-a-y$, the weak composition
$(a,b,c,d,e)$ satisfies (P1) and (P2): $e\ge0$, $a\le b\le c$, $d\le c$, $e\le d$, and $a=0$
implies $d<c$. -/
def Valid (n a : ℕ) (x y z : ℤ) : Prop :=
  CondD n x y z ∧ (3 : ℤ) ∣ n + x + y ∧ (2 : ℤ) ∣ n + z ∧
    0 ≤ hZ n z - a - cZ n x y ∧
    (a : ℤ) ≤ cZ n x y - (hZ n z - a - cZ n x y) - x ∧
    cZ n x y - (hZ n z - a - cZ n x y) - x ≤ cZ n x y ∧
    cZ n x y - a - y ≤ cZ n x y ∧
    hZ n z - a - cZ n x y ≤ cZ n x y - a - y ∧
    (a = 0 → cZ n x y - a - y < cZ n x y)

/-- `Valid` is decidable. -/
instance (n a : ℕ) (x y z : ℤ) : Decidable (Valid n a x y z) := by
  unfold Valid CondD; infer_instance

/-- The finite set of quadruples $(D_1,D_2,\overline N,a)$ with $D_1,D_2,\overline N\in\{-1,0,1\}$
and $0\le a\le n$ that satisfy `Valid`. -/
def quads (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℕ) :=
  (box ×ˢ box ×ˢ box ×ˢ range (n + 1)).filter fun p ↦ Valid n p.2.2.2 p.1 p.2.1 p.2.2.1

lemma mem_box {x : ℤ} : x ∈ box ↔ -1 ≤ x ∧ x ≤ 1 := by
  simp only [box, mem_insert, mem_singleton]; lia

lemma mem_quads {n : ℕ} {p : ℤ × ℤ × ℤ × ℕ} :
    p ∈ quads n ↔ (p.1 ∈ box ∧ p.2.1 ∈ box ∧ p.2.2.1 ∈ box ∧ p.2.2.2 < n + 1) ∧
      Valid n p.2.2.2 p.1 p.2.1 p.2.2.1 := by
  rw [quads, mem_filter, mem_product, mem_product, mem_product, mem_range]

/-- The map $\lambda\mapsto(D_1,D_2,\overline N,\lambda_1)$ is a bijection from `validComps n` onto
`quads n`, so the two sets have the same number of elements. -/
theorem ncard_validComps_eq (n : ℕ) : (validComps n).ncard = (quads n).card := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun la _ ↦ (D1 la, D2 la, Nbar la, lam la 1))
  · rintro la ⟨hl, hs, hP1, hP2, hC⟩
    obtain ⟨a, b, c, d, e, rfl⟩ := list5 hl
    obtain ⟨p1, p2, p3, p4⟩ : a ≤ b ∧ b ≤ c ∧ d ≤ c ∧ e ≤ d := by simpa [P1, lam] using hP1
    replace hP2 : a = 0 → d < c := by simpa [P2, lam] using hP2
    replace hs : a + b + c + d + e = n := by simpa [add_assoc] using hs
    obtain ⟨-, -, -, hD1, hD2, hNb, -⟩ := spec5 p1 p2 p3 p4
    obtain ⟨-, x1, x2, y1, y2, z1, z2⟩ := condD_bound hC
    simp only [hD1, hD2, hNb] at hC x1 x2 y1 y2 z1 z2
    rw [mem_coe, mem_quads]
    simp only [hD1, hD2, hNb, mem_box, lam, Valid, cZ, hZ, List.getD_cons_zero, Nat.sub_self]
    exact ⟨⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩, by lia⟩, hC, ⟨c, by lia⟩, ⟨a + c + e, by lia⟩, by lia⟩
  · rintro la la' ⟨hl, hs, hP1, -, -⟩ ⟨hl', hs', hP1', -, -⟩ heq
    obtain ⟨a, b, c, d, e, rfl⟩ := list5 hl
    obtain ⟨a', b', c', d', e', rfl⟩ := list5 hl'
    obtain ⟨p1, p2, p3, p4⟩ : a ≤ b ∧ b ≤ c ∧ d ≤ c ∧ e ≤ d := by simpa [P1, lam] using hP1
    obtain ⟨p1', p2', p3', p4'⟩ : a' ≤ b' ∧ b' ≤ c' ∧ d' ≤ c' ∧ e' ≤ d' := by
      simpa [P1, lam] using hP1'
    replace hs : a + b + c + d + e = n := by simpa [add_assoc] using hs
    replace hs' : a' + b' + c' + d' + e' = n := by simpa [add_assoc] using hs'
    obtain ⟨-, -, -, hD1, hD2, hNb, -⟩ := spec5 p1 p2 p3 p4
    obtain ⟨-, -, -, hD1', hD2', hNb', -⟩ := spec5 p1' p2' p3' p4'
    simp only [hD1, hD2, hNb, hD1', hD2', hNb', lam, Prod.mk.injEq, List.getD_cons_zero,
      Nat.sub_self] at heq
    simp only [List.cons.injEq, and_true]
    lia
  · rintro ⟨x, y, z, a⟩ hp
    rw [mem_coe, mem_quads] at hp
    obtain ⟨-, hC, h3, h2, v1, v2, v3, v4, v5, v6⟩ := hp
    simp only at hC h3 h2 v1 v2 v3 v4 v5 v6
    have hc3 : 3 * cZ n x y = n + x + y := by rw [cZ]; lia
    have hh2 : 2 * hZ n z = n + z := by rw [hZ]; lia
    let la : List ℕ := [a, (cZ n x y - (hZ n z - a - cZ n x y) - x).toNat, (cZ n x y).toNat,
      (cZ n x y - a - y).toNat, (hZ n z - a - cZ n x y).toNat]
    have q1 : a ≤ (cZ n x y - (hZ n z - a - cZ n x y) - x).toNat := by lia
    have q2 : (cZ n x y - (hZ n z - a - cZ n x y) - x).toNat ≤ (cZ n x y).toNat := by lia
    have q3 : (cZ n x y - a - y).toNat ≤ (cZ n x y).toNat := by lia
    have q4 : (hZ n z - a - cZ n x y).toNat ≤ (cZ n x y - a - y).toNat := by lia
    have hP1 : P1 la := by
      simp only [P1, lam, la, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceSub]
      exact ⟨q1, q2, q3, q4⟩
    have hP2 : P2 la := by
      simp only [P2, lam, la, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceSub]
      lia
    have hs : la.sum = n := by simp [la]; lia
    obtain ⟨-, -, -, hD1, hD2, hNb, -⟩ := spec5 q1 q2 q3 q4
    have eD1 : D1 la = x := by simp only [la]; rw [hD1]; lia
    have eD2 : D2 la = y := by simp only [la]; rw [hD2]; lia
    have eNb : Nbar la = z := by simp only [la]; rw [hNb]; lia
    refine ⟨la, ⟨rfl, hs, hP1, hP2, by rw [eD1, eD2, eNb]; exact hC⟩, ?_⟩
    simp only [eD1, eD2, eNb, Prod.mk.injEq, true_and]
    rfl

/-- The number of elements of `quads n`, as a sum over $D_1,D_2,\overline N\in\{-1,0,1\}$. -/
lemma card_quads (n : ℕ) : (quads n).card =
    ∑ x ∈ box, ∑ y ∈ box, ∑ z ∈ box, ((range (n + 1)).filter fun a ↦ Valid n a x y z).card := by
  simp only [quads, card_filter, sum_product]

/-! ### The rows of Table 1 -/

/-- The triple $(D_1,D_2,\overline N)=(x,y,z)$ is a row of Table 1 for $n\equiv u\pmod{6}$: it
satisfies (i)–(v) for $u$ in place of $n$, $3\mid u+x+y$ and $2\mid u+z$. -/
def rowC (u : ℕ) (x y z : ℤ) : Prop := CondD u x y z ∧ (3 : ℤ) ∣ u + x + y ∧ (2 : ℤ) ∣ u + z

/-- `rowC` is decidable. -/
instance (u : ℕ) (x y z : ℤ) : Decidable (rowC u x y z) := by unfold rowC CondD; infer_instance

/-- The constant $g$ of the row $(x,y,z)$ of Table 1: for $n=6t+u$, the row contains $t+g$
values of $a$, where
$$g=\frac{u+z}{2}-\frac{u+x+y}{3}+\min(x,0)+[y=1],$$
with integer divisions (exact on the rows). -/
def rowG (u : ℕ) (x y z : ℤ) : ℤ :=
  (u + z) / 2 - (u + x + y) / 3 + (if x < 0 then x else 0) + (if y = 1 then 1 else 0)

lemma card_filter_range (N L : ℕ) (U : ℤ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ a, P a ↔ L ≤ a ∧ (a : ℤ) ≤ U) (hU : U ≤ N) (hU0 : 0 ≤ U) :
    ((range (N + 1)).filter P).card = (U + 1 - L).toNat := by
  rw [show (range (N + 1)).filter P = Icc L U.toNat by
    ext a; simp only [mem_filter, mem_range, mem_Icc, hP]; lia, Nat.card_Icc]
  lia

lemma condD_mod (n : ℕ) (x y z : ℤ) : CondD n x y z ↔ CondD (n % 6) x y z := by
  unfold CondD
  rw [Nat.mod_mod_of_dvd n (by norm_num : 3 ∣ 6), Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 6)]

/-- A row of Table 1 (the column "range of $a$"). For $n=6t+u\ge8$ with $0\le u\le5$ and
$x,y,z\in\{-1,0,1\}$, the number of $a\in[0,n]$ with `Valid n a x y z` is $t+g$ (`rowG`) if
$(x,y,z)$ is a row for $u$ (`rowC`), and $0$ otherwise. -/
lemma card_row (n : ℕ) (hn : 8 ≤ n) {x y z : ℤ} (hx : x ∈ box) (hy : y ∈ box) (hz : z ∈ box) :
    ((range (n + 1)).filter fun a ↦ Valid n a x y z).card =
      if rowC (n % 6) x y z then ((n / 6 : ℕ) + rowG (n % 6) x y z).toNat else 0 := by
  rw [mem_box] at hx hy hz
  have hiff : (CondD n x y z ∧ (3 : ℤ) ∣ n + x + y ∧ (2 : ℤ) ∣ n + z) ↔ rowC (n % 6) x y z := by
    rw [rowC, ← condD_mod]
    exact and_congr_right' (and_congr (by lia) (by lia))
  split_ifs with hC
  · obtain ⟨hC, h3, h2⟩ := hiff.2 hC
    rw [card_filter_range n (if y = 1 then 0 else 1) (hZ n z - cZ n x y + if x < 0 then x else 0)
      _ (fun a ↦ ?_) ?_ ?_]
    all_goals (simp only [Valid, hC, h3, h2, true_and, cZ, hZ, rowG]; split_ifs <;> lia)
  · exact card_eq_zero.2 (filter_false_of_mem fun a _ hv ↦ hC (hiff.1 ⟨hv.1, hv.2.1, hv.2.2.1⟩))

/-- The rows of Table 1 for $n\equiv u\pmod{6}$: the triples
$(D_1,D_2,\overline N)\in\{-1,0,1\}^3$ satisfying `rowC u`. -/
def rows (u : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (box ×ˢ box ×ˢ box).filter fun p ↦ rowC u p.1 p.2.1 p.2.2

/-- The data of Table 1, checked by `decide`. For $u=0,\dots,5$: every row has $g\ge-1$; the
number of rows is $1,6,3,2,3,6$; and the sum of the constants $g$ (`rowG`) over the rows is
$0,1,1,1,2,5$. So the column "total" is $t$, $6t+1$, $3t+1$, $2t+1$, $3t+2$, $6t+5$. -/
lemma rows_data : ∀ u < 6, (∀ p ∈ rows u, -1 ≤ rowG u p.1 p.2.1 p.2.2) ∧
    (rows u).card = [1, 6, 3, 2, 3, 6].getD u 0 ∧
    ∑ p ∈ rows u, rowG u p.1 p.2.1 p.2.2 = [0, 1, 1, 1, 2, 5].getD u 0 := by
  decide

/-- Summing $t+g$ over the rows: if $t\ge1$ and $g\ge-1$ on every row, then the sum of
$\max(t+g,0)$ over the rows is $Rt+\sum g$, where $R$ is the number of rows. -/
lemma sum_rows (u t : ℕ) (ht : 1 ≤ t) (hg : ∀ p ∈ rows u, -1 ≤ rowG u p.1 p.2.1 p.2.2) :
    ((∑ x ∈ box, ∑ y ∈ box, ∑ z ∈ box,
        (if rowC u x y z then ((t : ℤ) + rowG u x y z).toNat else 0) : ℕ) : ℤ) =
      (rows u).card * t + ∑ p ∈ rows u, rowG u p.1 p.2.1 p.2.2 := by
  have e : (∑ x ∈ box, ∑ y ∈ box, ∑ z ∈ box,
      (if rowC u x y z then ((t : ℤ) + rowG u x y z).toNat else 0) : ℕ) =
      ∑ p ∈ rows u, ((t : ℤ) + rowG u p.1 p.2.1 p.2.2).toNat := by
    simp only [rows, sum_filter, sum_product]
  rw [e, Nat.cast_sum, sum_congr rfl fun p hp ↦ Int.toNat_of_nonneg (by lia [hg p hp]),
    sum_add_distrib, sum_const, nsmul_eq_mul]

/-- **Table 1** (the total). For $n\ge8$ there are $n/\gcd(n,6)$ weak compositions
$\lambda\vDash n$ of length $5$ with (P1), (P2) and (i)–(v). Together with
`K_eq_ncard_validComps`, this proves Theorem 1.3 for $n\ge8$ (`K_large`). -/
theorem ncard_validComps (n : ℕ) (hn : 8 ≤ n) : (validComps n).ncard = n / Nat.gcd n 6 := by
  rw [ncard_validComps_eq, card_quads, sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦
    sum_congr rfl fun z hz ↦ card_row n hn hx hy hz]
  have hu : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hg, hA, hB⟩ := rows_data (n % 6) hu
  have key := sum_rows (n % 6) (n / 6) (by lia) hg
  rw [hA, hB] at key
  rw [Nat.gcd_comm, Nat.gcd_rec]
  apply Int.ofNat.inj
  rw [Int.ofNat_eq_natCast, key]
  generalize hu' : n % 6 = u at hu key ⊢
  interval_cases u <;> simp <;> lia

/-- **Theorem 1.3** for $n\ge8$: $K_n=n/\gcd(n,6)$. By `K_eq_ncard_validComps`, $K_n$ is the
number of elements of `validComps n`, which is $n/\gcd(n,6)$ by `ncard_validComps`. -/
theorem K_large (n : ℕ) (hn : 8 ≤ n) : K n = n / Nat.gcd n 6 := by
  rw [K_eq_ncard_validComps hn, ncard_validComps n hn]

end Table1

end NCMax

end
