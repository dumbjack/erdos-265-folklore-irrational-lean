module

public import Mathlib

/-!
# Erdős Problem 265 — Folklore Irrationality Criterion and Upper Bound (Challenge)

Adapted verbatim from `FormalConjectures/ErdosProblems/265.lean` in
`google-deepmind/formal-conjectures` (commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos265

/-- A strictly increasing sequence of positive integers for which both reciprocal series
converge to rational numbers. If the sequence begins with $1$, that term is retained in the
first series and omitted from the second, where its denominator would be zero.
Deleting this finite prefix changes the first sum by a rational number. -/
def IsRationalPairSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 1 ≤ a 0 ∧
    (∃ q : ℚ, HasSum (fun n ↦ (1 : ℝ) / a n) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} ↦
      (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))

/-- A folklore result states that $\sum 1/a_n$ is irrational whenever
$a_n^{1/2^n}\to\infty$. -/
theorem erdos_265.variants.folklore_irrational (a : ℕ → ℕ) (ha : StrictMono a)
    (h₀ : 1 ≤ a 0)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    Irrational (∑' n, (1 : ℝ) / (a n : ℝ)) := by
  sorry

/-- Such a sequence cannot satisfy $a_n^{1/2^n}\to\infty$, by the folklore irrationality
criterion. -/
theorem erdos_265.variants.folklore_upper_bound (a : ℕ → ℕ)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    ¬ IsRationalPairSequence a := by
  sorry

end Erdos265
