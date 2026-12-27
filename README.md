# Erdős Problem 265 — Folklore Irrationality Criterion and Upper Bound (Lean 4)

A Lean 4 formalization by **Gemini Neon** (maintained by 洪浩淼 (Hong Haomiao), `@dumbjack`) of two solved statements from `FormalConjectures/ErdosProblems/265.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`):

- `Erdos265.erdos_265.variants.folklore_irrational`: If $1 \le a_0 < a_1 < \cdots$ is a strictly increasing sequence of positive integers with $a_n^{1/2^n} \to \infty$, then $\sum_{n=0}^{\infty} \frac{1}{a_n}$ is irrational.
- `Erdos265.erdos_265.variants.folklore_upper_bound`: No rational pair sequence (`IsRationalPairSequence a`) can satisfy $a_n^{1/2^n} \to \infty$.

## Mathematical Background

- P. Erdős and R. Graham, *Old and new problems and results in combinatorial number theory*, Monographies de L'Enseignement Mathématique (1980).
- P. Erdős, *On the irrationality of certain series: problems and results*, New advances in transcendence theory (Durham, 1986) (1988), 102–109.
- Problem page: [erdosproblems.com/265](https://www.erdosproblems.com/265).

## Proof Overview

Assuming $\sum_{n=0}^\infty 1/a_n = p/q \in \mathbb{Q}$ and setting $A_N = \prod_{k=0}^N a_k$, the scaled tail $q A_N \sum_{n=N+1}^\infty 1/a_n$ is a positive integer, hence at least $1$. Comparing against the geometric series $\sum_{d=1}^\infty 2^{-d} = 1$ yields for every $N$ a step $d \ge 1$ with $a_{N+d} \le 2^d q A_N$. Monotonicity of $a$ gives
$$q A_{N+d} \le (q A_N)\, a_{N+d}^d \le 2^{d^2} (q A_N)^{d+1} \le (4 q A_N)^{2^d},$$
using $d + 1 \le 2^d$ and $d^2 \le 2 \cdot 2^d$. Iterating this step produces a subsequence $N_j \to \infty$ along which $\frac{\log(q A_{N_j})}{2^{N_j}}$ stays bounded above by $\log(q A_0) + 2\log 4$, contradicting $a_{N_j}^{1/2^{N_j}} \to \infty$. The upper bound on `IsRationalPairSequence` follows immediately from `HasSum.tsum_eq`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry`s in `Solution.lean`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only
- **Statement Parity**: 100% `set_option pp.all true` match between `Challenge.lean` and `Solution.lean` on `Erdos265.IsRationalPairSequence`, `Erdos265.erdos_265.variants.folklore_irrational`, and `Erdos265.erdos_265.variants.folklore_upper_bound`.

## Attribution & License

- Formalization: **Gemini Neon**
- Author / Maintainer: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- Upstream statement source: `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/265.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`)
- License: Apache-2.0
