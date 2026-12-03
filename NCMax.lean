module

public import NCMax.Defs
public import NCMax.Computable
public import NCMax.Basic.Arcs
public import NCMax.Basic.Chains
public import NCMax.Basic.Runs
public import NCMax.Basic.PairWord
public import NCMax.Section2
public import NCMax.Section3
public import NCMax.Section4
public import NCMax.Basic.Reflect
public import NCMax.Section5
public import NCMax.Basic.Merge
public import NCMax.Section6
public import NCMax.Section7
public import NCMax.Basic.FromArcs
public import NCMax.Section8
public import NCMax.SmallCases

/-!
# Arcs and chains in 3-noncrossing set partitions

A Lean formalization of Theorems 1.2 and 1.3 of M. Y. Lim, *Maximizing the sum of arcs and chains
in 3-noncrossing set partitions*. For a set partition $\Lambda\vdash[n]$ let
$\mathsf{Arc}(\Lambda)$ be its set of arcs, and let $m(\Lambda)$ and $m_{\mathrm{odd}}(\Lambda)$
be the numbers of maximal chains and of maximal chains of odd length (see `NCMax/Defs.lean`).

* **Theorem 1.2.** For $n\ge0$ and every $3$-noncrossing $\Lambda\vdash[n]$,
  $\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)\le\lvert\mathsf{Arc}(\Lambda)\rvert
  +m(\Lambda)\le\nu(n)=\lfloor n(n+6)/12\rfloor$.
* **Theorem 1.3.** For $n\ge1$, the number $K_n$ of $3$-noncrossing $\Lambda\vdash[n]$ with
  $\lvert\mathsf{Arc}(\Lambda)\rvert+m_{\mathrm{odd}}(\Lambda)=\nu(n)$ is $n/\gcd(n,6)$ if
  $n\ne7$, and $K_7=8$.

The two theorems are `NCMax.theorem_1_2` and `NCMax.theorem_1_3` in `Solution.lean`. This module
imports the whole library.

## Contents

The files follow the sections of the paper. The files in `NCMax/Basic/` contain auxiliary
material that the paper uses implicitly.

* `NCMax.Defs`: the definitions of §1.
* `NCMax.Computable`: computable versions of $m$ and $m_{\mathrm{odd}}$.
* `NCMax.Basic.Arcs`: arcs of a single part, and arc systems.
* `NCMax.Basic.Chains`: the forest $G$ on the crossings from the proof of Lemma 2.2.
* `NCMax.Basic.Runs`: run lengths of two-colored words.
* `NCMax.Basic.PairWord`: $\mathsf{type}(X,Y)$, and crossings and edges of two parts.
* `NCMax.Section2`: §2, two parts (Lemmas 2.2–2.4).
* `NCMax.Section3`: §3, the upper bound (Lemmas 3.1–3.3, Theorem 1.2).
* `NCMax.Section4`: §4, a first characterization of extremal set partitions
  (Propositions 4.1 and 4.2).
* `NCMax.Basic.Reflect`: reflection $x\mapsto N-x$, used for the paper's "by symmetry".
* `NCMax.Section5`: §5, forbidden configurations (Proposition 5.1, Corollary 5.2).
* `NCMax.Basic.Merge`: adding an arc between adjacent parts.
* `NCMax.Section6`: §6, covering arcs and rainbows (Proposition 6.1).
* `NCMax.Section7`: §7, how the rainbows fit together (Lemmas 7.2–7.10).
* `NCMax.Basic.FromArcs`: a set partition is determined by its arcs.
* `NCMax.Section8`: §8, the parametrization by compositions and the count for $n\ge8$.
* `NCMax.SmallCases`: $K_n$ for $n\le7$ (Table 2).
-/
