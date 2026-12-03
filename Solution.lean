module

public import NCMax.Defs

import NCMax.Section8
import NCMax.SmallCases

/-!
# The main theorems (proofs)

This file proves Theorems 1.2 and 1.3 of the paper, with the statements of `Challenge.lean`.

## Main statements

* `NCMax.theorem_1_2`: **Theorem 1.2.** For $n\ge0$ and every $3$-noncrossing
  $\Lambda\vdash[n]$,
  $\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)\le\lvert\mathsf{Arc}(\Lambda)\rvert
  +m(\Lambda)\le\nu(n)$.
* `NCMax.theorem_1_3`: **Theorem 1.3.** For $n\ge1$, $K_n=n/\gcd(n,6)$ if $n\ne7$, and $K_7=8$.

## Proof outline

* Theorem 1.2 combines $m_{\mathrm{odd}}\le m$ (`NCMax.mOdd_le_m`) with the upper bound of §3
  (`NCMax.upper_bound`), applied to the ground set $[n]$, which has $n$ elements.
* Theorem 1.3 for $n\ge8$ is `NCMax.K_large`: by Proposition 8.1 and Lemmas 8.9–8.12, $K_n$ is
  the number of admissible weak compositions (`NCMax.K_eq_ncard_validComps`), and these are
  counted as in Table 1 (`NCMax.ncard_validComps`).
* Theorem 1.3 for $n\le7$ is `NCMax.K_small`: Table 2, checked by kernel evaluation.

The statements are identical to those in `Challenge.lean`, which Comparator checks
(`comparator.json`). The definitions come from `NCMax/Defs.lean`.
-/

@[expose] public section

namespace NCMax

open Finset

/-- **Theorem 1.2.** For every $n\ge0$ and every $3$-noncrossing $\Lambda\vdash[n]$,
$$\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)
  \le\lvert\mathsf{Arc}(\Lambda)\rvert+m(\Lambda)\le\nu(n).$$ -/
theorem theorem_1_2 (n : ℕ) (Λ : Finpartition (Icc 1 n))
    (hΛ : IsThreeNoncrossing Λ) :
    (Arc Λ).card + mOdd (Arc Λ) ≤ (Arc Λ).card + m (Arc Λ) ∧
      (Arc Λ).card + m (Arc Λ) ≤ nu n := by
  refine ⟨Nat.add_le_add_left (mOdd_le_m _) _, ?_⟩
  have := upper_bound Λ hΛ
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at this

/-- **Theorem 1.3.** For $n\ge1$, the number of extremal set partitions of $[n]$ is
$$K_n=\begin{cases}n/\gcd(n,6)&\text{if }n\ne7,\\8&\text{if }n=7.\end{cases}$$ -/
theorem theorem_1_3 (n : ℕ) (hn : 1 ≤ n) :
    K n = if n = 7 then 8 else n / Nat.gcd n 6 := by
  rcases le_or_gt 8 n with h8 | h8
  · rw [ite_eq_right (by lia), K_large n h8]
  · exact K_small n hn (by lia)

end NCMax

end
