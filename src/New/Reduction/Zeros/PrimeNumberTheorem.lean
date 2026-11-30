module

import Mathlib.MeasureTheory.Function.Floor
public import New.Reduction.Zeros.PrimeError
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import Lib.Analytic.PrimeNumberTheorem.Tauberian
import Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion

/-!
# The prime number theorem for the remainders `R_q`

Let `d` be a prime and `q ≥ 1`. The remainder `R_q(y)` varies slowly (`abs_primeRemainder_sub_le`),
which follows from Tau Ceti's elementary bound `TauCeti.OneSidedBound.abs_primeRemainder_sub_le`.
For odd `d` prime to `q` its absolute value is at most `(log y) ^ (-B)` for all large `y`, for
every natural number `B`, so it tends to `0`, which characterises the constant `c_q` in its
definition.

Notions from other files:
* `lambdaKResidueClass d q n` is `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q`, and `0` for other
  `n`.
* `entireL ψ` is `L(s, ψ)`, multiplied by `s - 1` if `ψ` is principal; `quadTwist ψ d` is the
  product of `ψ` and the Legendre symbol `(·/d)`.
* `logDerivMean d q` is the function `G_q` that continues `∑ λ(n) n ^ (-s) - s / (φ(q) (s - 1))`
  when `d` is odd and prime to `q`.
* `primeRemainder d q y` is `R_q(y) = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q` with
  `c_q = re G_q(1)`.

## Relation to the literature

Known result: Prime number theorem in arithmetic progressions with an error term that saves every
power of the logarithm. It is a case of the Siegel–Walfisz theorem. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, Cor. 11.19. Form here: the modulus is fixed, and the count is
the smoothed sum `∑_{n ≤ y} λ(n) (1/n - 1/y)` over the prime powers `n ≡ 1` mod `q`; for `d ≡ 3` mod
`4` the primes that split in `ℚ(√-d)` have weight zero.
-/

@[expose] public section

open ArithmeticFunction.vonMangoldt Complex Filter Finset MeasureTheory Nat Real

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

/-- The difference of `primeRemainder` at two points agrees with the difference of Tau Ceti's
`TauCeti.OneSidedBound.primeRemainder`, since the additive constants cancel. -/
private lemma primeRemainder_sub_eq_tauCeti (y z : ℝ) :
    primeRemainder d q z - primeRemainder d q y =
      TauCeti.OneSidedBound.primeRemainder d q z -
        TauCeti.OneSidedBound.primeRemainder d q y := by
  have h_sum (x : ℝ) : lambdaKSum d q 0 x - lambdaKSum d q 1 x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, TauCeti.OneSidedBound.primeWeight d q n * (1 / n - 1 / x) := by
    rw [lambdaKSum, lambdaKSum, pow_zero, div_one, pow_one, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (mem_Icc.1 hn).1)
    have h_wt : lambdaKResidueClass d q n = TauCeti.OneSidedBound.primeWeight d q n := by
      simp [lambdaKResidueClass, TauCeti.OneSidedBound.primeWeight_def, residueClass,
        chiK_eq_legendreSym, Set.indicator]
    rw [h_wt]
    field_simp [hn_ne]
  simp only [primeRemainder, TauCeti.OneSidedBound.primeRemainder_def, h_sum]
  ring

/-- For `1 ≤ y ≤ z`, the change in the weighted prime remainder is at most `13 (z - y) / y`. -/
lemma abs_primeRemainder_sub_le {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |primeRemainder d q z - primeRemainder d q y| ≤ 13 * ((z - y) / y) := by
  rw [primeRemainder_sub_eq_tauCeti, ← mul_div_assoc]
  exact TauCeti.OneSidedBound.abs_primeRemainder_sub_le d q (zero_lt_one.trans_le hy) hyz

/-- In logarithmic coordinates the weighted prime remainder is 26-Lipschitz on unit steps in
`[0, ∞)`. -/
private lemma abs_primeRemainder_exp_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hvu : v ≤ u + 1) :
    |primeRemainder d q (rexp v) - primeRemainder d q (rexp u)| ≤ 26 * (v - u) := by
  have h_step := abs_primeRemainder_sub_le (d := d) (q := q) (one_le_exp hu) (exp_le_exp.2 huv)
  have h_ratio : (rexp v - rexp u) / rexp u = rexp (v - u) - 1 := by
    rw [sub_div, div_self (exp_pos u).ne', ← Real.exp_sub]
  have h_exp : rexp (v - u) - 1 ≤ 2 * (v - u) := by
    have h_abs : |v - u| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 huv)]
      linarith
    have h_bd := Real.exp_bound h_abs one_pos
    simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.succ_eq_add_one, Nat.factorial_one, mul_one, abs_of_nonneg (sub_nonneg.2 huv),
      Nat.cast_add] at h_bd
    linarith [(abs_le.1 h_bd).2]
  rw [h_ratio] at h_step
  linarith

/-- For a character `ψ` mod `q` let `L_ψ = entireL ψ` be `L(s, ψ)`, times `s - 1` if `ψ` is
principal, and let `ψ' = quadTwist ψ d` be `ψ (·/d)`. If all `logDeriv L_ψ` and `logDeriv L_ψ'` have
norm at most `C` at `s`, then `logDerivMean d q = (∑_ψ (logDeriv L_ψ' - logDeriv L_ψ) - 1) / φ(q)`
has norm at most `2 C + 1` at `s`, since there are `φ(q)` characters mod `q`. -/
lemma norm_logDerivMean_le {s : ℂ} {C : ℝ}
    (h_char : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL ψ) s‖ ≤ C)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ C) :
    ‖logDerivMean d q s‖ ≤ 2 * C + 1 := by
  simpa only [logDerivMean, two_mul] using
    norm_sum_dirichletCharacter_sub_one_div_totient_le
      (fun ψ ↦ norm_sub_le_of_le (h_twist ψ) (h_char ψ))

/-- Let `d` be a prime and `q ≠ 0`. Let `G_q = logDerivMean d q` be the mean over the characters `ψ`
mod `q` of the logarithmic derivatives of `L(s, ψ (·/d)) / L(s, ψ)`, less `1 / φ(q)`; here the
`L`-function of a principal character is multiplied by `s - 1`. For all large `l` the function
`G_q(s) / s` is holomorphic and of norm at most `l²⁶` on `re s ≥ 1 - l⁻²⁶`, `|s| ≤ e^l`. -/
lemma eventually_norm_logDerivMean_div_le : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ,
    1 - 1 / l ^ 26 ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ (fun z : ℂ ↦ logDerivMean d q z / z) s ∧
        ‖logDerivMean d q s / s‖ ≤ l ^ 26 := by
  -- The region lies in the zero-free regions `re s ≥ 1 - l⁻²⁵` of the finitely many `L`-functions;
  -- the exponent `26` in place of `25` absorbs the constants.
  have h_char : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL ψ s ≠ 0 ∧ ‖logDeriv (entireL ψ) s‖ ≤ 2 * l ^ 25 :=
    eventually_all.2 eventually_norm_logDeriv_entireL_le
  have h_twist : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL (quadTwist ψ d) s ≠ 0 ∧ ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ 2 * l ^ 25 :=
    eventually_all.2 fun ψ ↦ eventually_norm_logDeriv_entireL_le (quadTwist ψ d)
  filter_upwards [h_char, h_twist, eventually_ge_atTop (10 : ℝ)]
    with l hl_char hl_twist hl s h_re h_norm
  have hl_two : 2 ≤ l := by linarith
  have hl_one : 1 ≤ l := one_le_two.trans hl_two
  have h_re' : 1 - 1 / l ^ 25 ≤ s.re := by
    linarith [one_div_pow_le_one_div_pow_of_le hl_one (show 25 ≤ 26 by norm_num)]
  have h_half : 1 / 2 ≤ s.re := by
    have h_pow : 2 ≤ l ^ 25 := hl_two.trans (le_self_pow₀ hl_one (by simp))
    linarith [one_div_le_one_div_of_le two_pos h_pow]
  obtain ⟨h_char_ne, h_char_le⟩ := forall_and.1 fun ψ ↦ hl_char ψ s h_re' h_norm
  obtain ⟨h_twist_ne, h_twist_le⟩ := forall_and.1 fun ψ ↦ hl_twist ψ s h_re' h_norm
  constructor
  · exact (analyticAt_logDerivMean_div (ne_zero_of_re_pos (by linarith))
      h_char_ne h_twist_ne).differentiableAt
  · calc ‖logDerivMean d q s / s‖ ≤ (2 * (2 * l ^ 25) + 1) / (1 / 2) := by
          grw [norm_div, norm_logDerivMean_le h_char_le h_twist_le, ← re_le_norm s, ← h_half]
      _ ≤ 10 * l ^ 25 := by linarith [one_le_pow₀ hl_one (n := 25)]
      _ ≤ l ^ 26 := by grw [hl, pow_succ' l 25]

/-- **Prime number theorem** in the class `1` mod `q`, with weights `λ(n) = Λ(n) (1 - (n/d))`. Let
`d` be an odd prime and `q` prime to `d`. For every natural number `B`, the remainder `R_q(exp v)`
satisfies `|R_q(exp v)| ≤ 1 / v ^ B` for all sufficiently large `v`. The proof applies a Tauberian
theorem to the Laplace transform of `v ↦ R_q(exp v)`. The estimate also follows from the
Siegel–Walfisz theorem. -/
theorem eventually_abs_primeRemainder_exp_le_inv_pow (hd : d ≠ 2) (h_cop : q.Coprime d) (B : ℕ) :
    ∀ᶠ v : ℝ in atTop, |primeRemainder d q (rexp v)| ≤ 1 / v ^ B := by
  -- Apply the Tauberian theorem to `v ↦ R_q(e^v)` and `F(s) = logDerivMean d q s / s`.
  let F : ℂ → ℂ := fun s ↦ logDerivMean d q s / s
  have h_transform (s : ℂ) (hs : 2 < s.re) : (F s - F 1) / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, (primeRemainder d q (rexp v) : ℂ) * cexp ((1 - s) * v) := by
    simp [F, integral_primeRemainder hd h_cop hs, ofReal_re_logDerivMean_one hd h_cop]
  exact eventually_abs_le_inv_pow_of_transform (by fun_prop [primeRemainder, lambdaKSum])
    (fun _ _ hu huv hvu ↦ abs_primeRemainder_exp_sub_le hu huv hvu)
    h_transform eventually_norm_logDerivMean_div_le B

end New
