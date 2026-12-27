module

public import Mathlib

/-!
# Erdős Problem 265 — Folklore Irrationality Criterion and Upper Bound (Solution)

Formalization by **Gemini Neon** (maintained by 洪浩淼 (Hong Haomiao), `@dumbjack`) of
`Erdos265.erdos_265.variants.folklore_irrational` and
`Erdos265.erdos_265.variants.folklore_upper_bound` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/265.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

References:
- P. Erdős and R. Graham, *Old and new problems and results in combinatorial number theory*,
  Monographies de L'Enseignement Mathématique (1980).
- P. Erdős, *On the irrationality of certain series: problems and results*,
  New advances in transcendence theory (Durham, 1986) (1988), 102–109.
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

private lemma one_le_seq {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : 1 ≤ a 0) (n : ℕ) : 1 ≤ a n :=
  le_trans h₀ (ha.monotone (Nat.zero_le n))

private lemma pos_seq_real {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : 1 ≤ a 0) (n : ℕ) :
    (0 : ℝ) < (a n : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_seq ha h₀ n))

private lemma nat_add_one_le_two_pow (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => decide
  | succ k ih =>
    calc k + 1 + 1 ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

private lemma nat_sq_le_two_mul_two_pow (d : ℕ) : d * d ≤ 2 * 2 ^ d := by
  induction d with
  | zero => decide
  | succ k ih =>
    by_cases hk : k ≤ 2
    · interval_cases k <;> decide
    · have hk3 : 3 ≤ k := by omega
      have h1 : 2 * k + 1 ≤ k * k := by nlinarith
      calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
        _ ≤ k * k + k * k := by omega
        _ ≤ 2 * 2 ^ k + 2 * 2 ^ k := by omega
        _ = 2 * 2 ^ (k + 1) := by ring

private lemma summable_inv_seq {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : 1 ≤ a 0)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (a n : ℝ)) := by
  have hev : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (a n : ℝ) ^ (1 / (2 ^ n : ℝ)) :=
    hg.eventually (Filter.eventually_ge_atTop (2 : ℝ))
  have hle : ∀ᶠ n : ℕ in atTop, ‖(1 : ℝ) / (a n : ℝ)‖ ≤ (1 / 2 : ℝ) ^ n := by
    filter_upwards [hev] with n hn
    have hpos : (0 : ℝ) < (a n : ℝ) := pos_seq_real ha h₀ n
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpow : (2 : ℝ) ^ ((2 : ℝ) ^ n) ≤ (a n : ℝ) := by
      have h1 : (2 : ℝ) ^ ((2 : ℝ) ^ n) ≤
          ((a n : ℝ) ^ (1 / ((2 : ℝ) ^ n))) ^ ((2 : ℝ) ^ n) :=
        Real.rpow_le_rpow (by positivity) hn (le_of_lt h2n_pos)
      rw [← Real.rpow_mul (le_of_lt hpos), one_div_mul_cancel (ne_of_gt h2n_pos),
        Real.rpow_one] at h1
      exact h1
    have h2n_eq : (2 : ℝ) ^ ((2 : ℝ) ^ n) = (2 : ℝ) ^ (2 ^ n) := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 ^ n)]
      push_cast
      rfl
    rw [h2n_eq] at hpow
    have h2n_le : (2 : ℝ) ^ n ≤ (a n : ℝ) := by
      have hn2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      have hmono : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) :=
        pow_le_pow_right₀ (by norm_num) hn2
      exact le_trans hmono hpow
    rw [Real.norm_of_nonneg (by positivity)]
    rw [one_div_pow, one_div_le_one_div hpos h2n_pos]
    exact h2n_le
  exact Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) hle

private def prefixProd (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (N + 1), a k

private lemma one_le_prefixProd {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : 1 ≤ a 0) (N : ℕ) :
    1 ≤ prefixProd a N := by
  unfold prefixProd
  exact Finset.one_le_prod (fun k _ => one_le_seq ha h₀ k)

private lemma prefixProd_add (a : ℕ → ℕ) (N d : ℕ) :
    prefixProd a (N + d) = prefixProd a N * ∏ i ∈ Finset.range d, a (N + 1 + i) := by
  induction d with
  | zero => simp [prefixProd]
  | succ k ih =>
    have h1 : prefixProd a (N + (k + 1)) = prefixProd a (N + k) * a (N + k + 1) := by
      unfold prefixProd
      rw [show N + (k + 1) + 1 = (N + k + 1) + 1 by omega, Finset.prod_range_succ]
    rw [h1, ih, Finset.prod_range_succ, mul_assoc, show N + 1 + k = N + k + 1 by omega]

private lemma tail_lower_bound {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : 1 ≤ a 0)
    (hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / (a n : ℝ)))
    {r : ℚ} (hr : (r : ℝ) = ∑' n : ℕ, (1 : ℝ) / (a n : ℝ)) (N : ℕ) :
    (1 : ℝ) ≤ (r.den * prefixProd a N : ℝ) *
      ∑' n : ℕ, (1 : ℝ) / (a (n + (N + 1)) : ℝ) := by
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have htail_eq : ∑' n : ℕ, (1 : ℝ) / (a (n + (N + 1)) : ℝ) =
      (r : ℝ) - ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (a k : ℝ) := by
    linarith [hsplit, hr]
  have hsum_shift : Summable (fun n : ℕ ↦ (1 : ℝ) / (a (n + (N + 1)) : ℝ)) :=
    (summable_nat_add_iff (N + 1)).mpr hsum
  have htail_pos : (0 : ℝ) < ∑' n : ℕ, (1 : ℝ) / (a (n + (N + 1)) : ℝ) := by
    have h0 : (0 : ℝ) < (1 : ℝ) / (a (0 + (N + 1)) : ℝ) := by
      have := pos_seq_real ha h₀ (0 + (N + 1))
      positivity
    exact lt_of_lt_of_le h0
      (hsum_shift.le_tsum 0 (fun n _ => by have := pos_seq_real ha h₀ (n + (N + 1)); positivity))
  have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hA_pos : (0 : ℝ) < (prefixProd a N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_prefixProd ha h₀ N))
  have hprod_pos : (0 : ℝ) < (r.den * prefixProd a N : ℝ) *
      ∑' n : ℕ, (1 : ℝ) / (a (n + (N + 1)) : ℝ) := by
    positivity
  -- Show that the product is an integer.
  let m : ℤ := r.num * (prefixProd a N : ℤ) -
    (r.den : ℤ) * ∑ k ∈ Finset.range (N + 1), ((prefixProd a N / a k : ℕ) : ℤ)
  have hm_eq : (m : ℝ) = (r.den * prefixProd a N : ℝ) *
      ∑' n : ℕ, (1 : ℝ) / (a (n + (N + 1)) : ℝ) := by
    rw [htail_eq, mul_sub]
    have hterm1 : (r.den * prefixProd a N : ℝ) * (r : ℝ) =
        (r.num : ℝ) * (prefixProd a N : ℝ) := by
      rw [Rat.cast_def]
      field_simp [ne_of_gt hq_pos]
    have hterm2 : (r.den * prefixProd a N : ℝ) *
        ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (a k : ℝ) =
        (r.den : ℝ) * ∑ k ∈ Finset.range (N + 1), ((prefixProd a N / a k : ℕ) : ℝ) := by
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hdvd : a k ∣ prefixProd a N := Finset.dvd_prod_of_mem a hk
      have hak_pos : (0 : ℝ) < (a k : ℝ) := pos_seq_real ha h₀ k
      have hdiv : ((prefixProd a N / a k : ℕ) : ℝ) = (prefixProd a N : ℝ) / (a k : ℝ) := by
        rw [Nat.cast_div hdvd (ne_of_gt hak_pos)]
      rw [hdiv]
      ring
    rw [hterm1, hterm2]
    push_cast [m]
    rfl
  have hm_pos : (0 : ℤ) < m := by
    have : (0 : ℝ) < (m : ℝ) := hm_eq ▸ hprod_pos
    exact_mod_cast this
  have hm_ge : (1 : ℤ) ≤ m := by omega
  rw [← hm_eq]
  exact_mod_cast hm_ge

private lemma exists_small_jump {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : 1 ≤ a 0)
    (hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / (a n : ℝ)))
    {r : ℚ} (hr : (r : ℝ) = ∑' n : ℕ, (1 : ℝ) / (a n : ℝ)) (N : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ a (N + d) ≤ 2 ^ d * r.den * prefixProd a N := by
  by_contra h
  push Not at h
  have hlb := tail_lower_bound ha h₀ hsum hr N
  have hqA_pos : (0 : ℝ) < (r.den * prefixProd a N : ℝ) := by
    have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
    have hA_pos : (0 : ℝ) < (prefixProd a N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_prefixProd ha h₀ N))
    positivity
  have hsum_shift : Summable (fun n : ℕ ↦ (1 : ℝ) / (a (n + (N + 1)) : ℝ)) :=
    (summable_nat_add_iff (N + 1)).mpr hsum
  have hsum_geom : Summable (fun n : ℕ ↦
      (1 / (r.den * prefixProd a N : ℝ)) * (1 / 2 : ℝ) ^ (n + 1)) := by
    have hg0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hg1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
      simpa [pow_succ'] using hg0.mul_left (1 / 2 : ℝ)
    exact hg1.mul_left _
  have hlt_all : ∀ n : ℕ, (1 : ℝ) / (a (n + (N + 1)) : ℝ) <
      (1 / (r.den * prefixProd a N : ℝ)) * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hnat : 2 ^ (n + 1) * r.den * prefixProd a N < a (N + (n + 1)) :=
      h (n + 1) (by omega)
    have hreal : (2 : ℝ) ^ (n + 1) * (r.den * prefixProd a N : ℝ) <
        (a (n + (N + 1)) : ℝ) := by
      rw [show n + (N + 1) = N + (n + 1) by omega]
      have : ((2 ^ (n + 1) * r.den * prefixProd a N : ℕ) : ℝ) < (a (N + (n + 1)) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this
      linarith
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) * (r.den * prefixProd a N : ℝ) := by
      positivity
    have hinv : (1 : ℝ) / (a (n + (N + 1)) : ℝ) <
        (1 : ℝ) / ((2 : ℝ) ^ (n + 1) * (r.den * prefixProd a N : ℝ)) :=
      one_div_lt_one_div_of_lt hden_pos hreal
    have hrhs : (1 : ℝ) / ((2 : ℝ) ^ (n + 1) * (r.den * prefixProd a N : ℝ)) =
        (1 / (r.den * prefixProd a N : ℝ)) * (1 / 2 : ℝ) ^ (n + 1) := by
      rw [one_div_pow]
      ring
    linarith
  have htsum_lt : ∑' n : ℕ, (1 : ℝ) / (a (n + (N + 1)) : ℝ) <
      ∑' n : ℕ, (1 / (r.den * prefixProd a N : ℝ)) * (1 / 2 : ℝ) ^ (n + 1) :=
    hsum_shift.tsum_lt_tsum (i := 0) (fun n => le_of_lt (hlt_all n)) (hlt_all 0) hsum_geom
  have hgeom_val : ∑' n : ℕ, (1 / (r.den * prefixProd a N : ℝ)) * (1 / 2 : ℝ) ^ (n + 1) =
      1 / (r.den * prefixProd a N : ℝ) := by
    rw [tsum_mul_left]
    have hhalf : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
      have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) =
          (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) := by
        ext n; rw [pow_succ']
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    rw [hhalf, mul_one]
  rw [hgeom_val] at htsum_lt
  have hmul_lt : (r.den * prefixProd a N : ℝ) *
      ∑' n : ℕ, (1 : ℝ) / (a (n + (N + 1)) : ℝ) < 1 := by
    calc (r.den * prefixProd a N : ℝ) * ∑' n : ℕ, (1 : ℝ) / (a (n + (N + 1)) : ℝ)
        < (r.den * prefixProd a N : ℝ) * (1 / (r.den * prefixProd a N : ℝ)) :=
          mul_lt_mul_of_pos_left htsum_lt hqA_pos
      _ = 1 := mul_one_div_cancel (ne_of_gt hqA_pos)
  linarith

private lemma log_bound_step {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : 1 ≤ a 0)
    (q N d : ℕ) (hq : 1 ≤ q) (hstep : a (N + d) ≤ 2 ^ d * q * prefixProd a N) :
    Real.log ((q * prefixProd a (N + d) : ℕ) : ℝ) / (2 : ℝ) ^ (N + d) ≤
      Real.log ((q * prefixProd a N : ℕ) : ℝ) / (2 : ℝ) ^ N +
        Real.log 4 / (2 : ℝ) ^ N := by
  have hprod_le : ∏ i ∈ Finset.range d, a (N + 1 + i) ≤ a (N + d) ^ d := by
    calc ∏ i ∈ Finset.range d, a (N + 1 + i)
        ≤ ∏ _i ∈ Finset.range d, a (N + d) := by
          apply Finset.prod_le_prod
          intro i hi
          rw [Finset.mem_range] at hi
          exact ha.monotone (by omega)
      _ = a (N + d) ^ d := by simp
  have hqA_ge : 1 ≤ q * prefixProd a N :=
    Nat.mul_le_mul hq (one_le_prefixProd ha h₀ N)
  have hnat_bound : q * prefixProd a (N + d) ≤ (4 * (q * prefixProd a N)) ^ (2 ^ d) := by
    calc q * prefixProd a (N + d)
        = (q * prefixProd a N) * ∏ i ∈ Finset.range d, a (N + 1 + i) := by
          rw [prefixProd_add]; ring
      _ ≤ (q * prefixProd a N) * a (N + d) ^ d :=
          Nat.mul_le_mul_left _ hprod_le
      _ ≤ (q * prefixProd a N) * (2 ^ d * (q * prefixProd a N)) ^ d := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by simpa [mul_assoc] using hstep) d
      _ = 2 ^ (d * d) * (q * prefixProd a N) ^ (d + 1) := by
          rw [mul_pow, ← pow_mul]
          ring
      _ ≤ 2 ^ (2 * 2 ^ d) * (q * prefixProd a N) ^ (2 ^ d) := by
          apply Nat.mul_le_mul
          · exact Nat.pow_le_pow_right (by decide) (nat_sq_le_two_mul_two_pow d)
          · exact Nat.pow_le_pow_right hqA_ge (nat_add_one_le_two_pow d)
      _ = (4 * (q * prefixProd a N)) ^ (2 ^ d) := by
          rw [pow_mul, ← mul_pow]
          norm_num
  have hpos_lhs : (0 : ℝ) < ((q * prefixProd a (N + d) : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
      (Nat.mul_le_mul hq (one_le_prefixProd ha h₀ (N + d))))
  have hpos_qA : (0 : ℝ) < ((q * prefixProd a N : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hqA_ge)
  have hreal_bound : ((q * prefixProd a (N + d) : ℕ) : ℝ) ≤
      (4 * ((q * prefixProd a N : ℕ) : ℝ)) ^ (2 ^ d) := by
    have : ((q * prefixProd a (N + d) : ℕ) : ℝ) ≤
        (((4 * (q * prefixProd a N)) ^ (2 ^ d) : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    push_cast at this ⊢
    exact this
  have hlog : Real.log ((q * prefixProd a (N + d) : ℕ) : ℝ) ≤
      ((2 ^ d : ℕ) : ℝ) * (Real.log 4 + Real.log ((q * prefixProd a N : ℕ) : ℝ)) := by
    calc Real.log ((q * prefixProd a (N + d) : ℕ) : ℝ)
        ≤ Real.log ((4 * ((q * prefixProd a N : ℕ) : ℝ)) ^ (2 ^ d)) :=
          Real.log_le_log hpos_lhs hreal_bound
      _ = ((2 ^ d : ℕ) : ℝ) * Real.log (4 * ((q * prefixProd a N : ℕ) : ℝ)) :=
          Real.log_pow _ _
      _ = ((2 ^ d : ℕ) : ℝ) * (Real.log 4 + Real.log ((q * prefixProd a N : ℕ) : ℝ)) := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hpos_qA)]
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hdiv : Real.log ((q * prefixProd a (N + d) : ℕ) : ℝ) / ((2 : ℝ) ^ N * (2 : ℝ) ^ d) ≤
      (((2 ^ d : ℕ) : ℝ) * (Real.log 4 + Real.log ((q * prefixProd a N : ℕ) : ℝ))) /
        ((2 : ℝ) ^ N * (2 : ℝ) ^ d) :=
    div_le_div_of_nonneg_right hlog (by positivity)
  rw [pow_add]
  have hrhs_eq : (((2 ^ d : ℕ) : ℝ) * (Real.log 4 + Real.log ((q * prefixProd a N : ℕ) : ℝ))) /
      ((2 : ℝ) ^ N * (2 : ℝ) ^ d) =
      Real.log ((q * prefixProd a N : ℕ) : ℝ) / (2 : ℝ) ^ N +
        Real.log 4 / (2 : ℝ) ^ N := by
    push_cast
    field_simp [ne_of_gt h2N, ne_of_gt h2d]
    ring
  linarith

/-- A folklore result states that $\sum 1/a_n$ is irrational whenever
$a_n^{1/2^n}\to\infty$. -/
theorem erdos_265.variants.folklore_irrational (a : ℕ → ℕ) (ha : StrictMono a)
    (h₀ : 1 ≤ a 0)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    Irrational (∑' n, (1 : ℝ) / (a n : ℝ)) := by
  intro ⟨r, hr⟩
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / (a n : ℝ)) := summable_inv_seq ha h₀ hg
  have hjump : ∀ N : ℕ, ∃ d : ℕ, 1 ≤ d ∧ a (N + d) ≤ 2 ^ d * r.den * prefixProd a N :=
    exists_small_jump ha h₀ hsum hr
  choose step hstep_pos hstep_le using hjump
  let seq : ℕ → ℕ := Nat.rec 0 (fun _ N => N + step N)
  have hseq_zero : seq 0 = 0 := rfl
  have hseq_succ : ∀ j : ℕ, seq (j + 1) = seq j + step (seq j) := fun _ => rfl
  have hseq_ge : ∀ j : ℕ, j ≤ seq j := by
    intro j
    induction j with
    | zero => omega
    | succ k ih =>
      rw [hseq_succ]
      have := hstep_pos (seq k)
      omega
  have hseq_tendsto : Tendsto seq atTop atTop :=
    tendsto_atTop_mono hseq_ge tendsto_id
  have hlog_bound : ∀ j : ℕ,
      Real.log ((r.den * prefixProd a (seq j) : ℕ) : ℝ) / (2 : ℝ) ^ (seq j) ≤
        Real.log ((r.den * prefixProd a 0 : ℕ) : ℝ) +
          Real.log 4 * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i := by
    intro j
    induction j with
    | zero => simp [hseq_zero]
    | succ k ih =>
      rw [hseq_succ, Finset.sum_range_succ, mul_add]
      have h1 := log_bound_step ha h₀ r.den (seq k) (step (seq k)) r.den_pos (hstep_le (seq k))
      have h2 : Real.log 4 / (2 : ℝ) ^ (seq k) ≤ Real.log 4 * (1 / 2 : ℝ) ^ k := by
        rw [one_div_pow, mul_one_div]
        apply div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (hseq_ge k)
      linarith
  let M : ℝ := Real.exp (Real.log ((r.den * prefixProd a 0 : ℕ) : ℝ) + 2 * Real.log 4)
  have hbdd : ∀ j : ℕ, (a (seq j) : ℝ) ^ (1 / ((2 : ℝ) ^ (seq j))) ≤ M := by
    intro j
    have ha_pos : (0 : ℝ) < (a (seq j) : ℝ) := pos_seq_real ha h₀ (seq j)
    have ha_le : (a (seq j) : ℝ) ≤ ((r.den * prefixProd a (seq j) : ℕ) : ℝ) := by
      have hdvd : a (seq j) ∣ prefixProd a (seq j) :=
        Finset.dvd_prod_of_mem a (Finset.mem_range.mpr (by omega))
      have hA_pos : 0 < prefixProd a (seq j) :=
        lt_of_lt_of_le Nat.zero_lt_one (one_le_prefixProd ha h₀ (seq j))
      have hle1 : a (seq j) ≤ prefixProd a (seq j) := Nat.le_of_dvd hA_pos hdvd
      have hle2 : prefixProd a (seq j) ≤ r.den * prefixProd a (seq j) :=
        Nat.le_mul_of_pos_left _ r.den_pos
      exact_mod_cast le_trans hle1 hle2
    have hlog_le : Real.log (a (seq j) : ℝ) / (2 : ℝ) ^ (seq j) ≤
        Real.log ((r.den * prefixProd a 0 : ℕ) : ℝ) + 2 * Real.log 4 := by
      have h1 : Real.log (a (seq j) : ℝ) / (2 : ℝ) ^ (seq j) ≤
          Real.log ((r.den * prefixProd a (seq j) : ℕ) : ℝ) / (2 : ℝ) ^ (seq j) :=
        div_le_div_of_nonneg_right (Real.log_le_log ha_pos ha_le) (by positivity)
      have hsum_le : ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
        have hsub : ((1 / 2 : ℝ) ^ j - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ j := by ring
        linarith
      have h2 := hlog_bound j
      have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    rw [Real.rpow_def_of_pos ha_pos, mul_one_div]
    exact Real.exp_le_exp.mpr hlog_le
  have htend : Tendsto (fun j : ℕ ↦ (a (seq j) : ℝ) ^ (1 / ((2 : ℝ) ^ (seq j)))) atTop atTop :=
    hg.comp hseq_tendsto
  have hev : ∀ᶠ j : ℕ in atTop, M + 1 ≤ (a (seq j) : ℝ) ^ (1 / ((2 : ℝ) ^ (seq j))) :=
    htend.eventually (Filter.eventually_ge_atTop (M + 1))
  rcases hev.exists with ⟨j, hj⟩
  linarith [hbdd j]

/-- Such a sequence cannot satisfy $a_n^{1/2^n}\to\infty$, by the folklore irrationality
criterion. -/
theorem erdos_265.variants.folklore_upper_bound (a : ℕ → ℕ)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    ¬ IsRationalPairSequence a := by
  rintro ⟨ha, h₀, ⟨q, hq⟩, _⟩
  have hirr := erdos_265.variants.folklore_irrational a ha h₀ hg
  rw [hq.tsum_eq] at hirr
  exact hirr ⟨q, rfl⟩

end Erdos265
