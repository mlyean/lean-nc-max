# Arcs and chains in 3-noncrossing set partitions

A Lean 4 and Mathlib formalization of the main theorems of M. Y. Lim, [*Maximizing the sum of arcs and chains in 3-noncrossing set partitions*](https://arxiv.org/abs/2612.04923).

- **Theorem 1.2.** For $n\ge0$ and every 3-noncrossing set partition $\Lambda$ of $[n]$,
  $\lvert\mathrm{Arc}(\Lambda)\rvert+m_\mathrm{odd}(\Lambda)\le\lvert\mathrm{Arc}(\Lambda)\rvert+m(\Lambda)\le\nu(n)=\lfloor n(n+6)/12\rfloor$.
- **Theorem 1.3.** For $n\ge1$, the number $K_n$ of 3-noncrossing set partitions $\Lambda$ of $[n]$ with $\lvert\mathrm{Arc}(\Lambda)\rvert+m_\mathrm{odd}(\Lambda)=\nu(n)$ is $n/\gcd(n,6)$ if $n\ne7$, and $K_7=8$.

Both theorems are fully proved, with no `sorry`, using only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Layout

- `Challenge.lean`: the statements, together with every definition they use. It imports only Mathlib.
- `Solution.lean`: the proofs of the statements in `Challenge.lean`.
- `NCMax/`: the library. `Defs.lean` holds the definitions, and `Section2.lean` to `Section8.lean` follow the corresponding sections of the paper. `SmallCases.lean` handles $n\le7$ by kernel evaluation.
- `comparator.json`: configuration for comparator.

## Compiling

To compile the proofs, run:

```
lake exe cache get
lake build
```

Note: `NCMax/SmallCases.lean` takes about a minute and up to 6 GB of memory.

## Documentation

The documentation is built using [doc-gen4](https://github.com/leanprover/doc-gen4) in `docbuild/`:

```
cd docbuild
lake build NCMax:docs Challenge:docs Solution:docs
python3 -m http.server -d .lake/build/doc
```
