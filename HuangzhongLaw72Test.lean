/-
  Unit Tests for HuangzhongLaw72
  Targets modules with least test coverage:
    1. doubleFactOdd computed values
    2. applyStep / sunYiRatio computation
    3. ToneCategory / Phi_obj mappings
    4. isIn_Z23 membership (denominator properties)
    5. partialSum (computable version)
    6. minimality_72 counterexamples
    7. doubleFactOdd monotonicity & bound instances
    8. huangzhong base value properties
-/

import HuangzhongLaw72

open Nat

/-! ## 1. doubleFactOdd: computed value verification

  The function `doubleFactOdd` has property proofs (odd, positive, monotone)
  but zero concrete value tests.  We verify the first 8 values against the
  known sequence (2n+1)!!: 1, 3, 15, 105, 945, 10395, 135135, 2027025.
-/

section DoubleFactOddValues

example : doubleFactOdd 0 = 1       := by native_decide
example : doubleFactOdd 1 = 3       := by native_decide
example : doubleFactOdd 2 = 15      := by native_decide
example : doubleFactOdd 3 = 105     := by native_decide
example : doubleFactOdd 4 = 945     := by native_decide
example : doubleFactOdd 5 = 10395   := by native_decide
example : doubleFactOdd 6 = 135135  := by native_decide
example : doubleFactOdd 7 = 2027025 := by native_decide

/-- Recursion relation at concrete indices: df(n+1) = (2n+3) * df(n) -/
example : doubleFactOdd 3 = 7 * doubleFactOdd 2 := by native_decide
example : doubleFactOdd 4 = 9 * doubleFactOdd 3 := by native_decide
example : doubleFactOdd 5 = 11 * doubleFactOdd 4 := by native_decide
example : doubleFactOdd 6 = 13 * doubleFactOdd 5 := by native_decide

end DoubleFactOddValues

/-! ## 2. doubleFactOdd: oddness, positivity, and bound instances

  Property proofs exist abstractly; we verify them at concrete indices.
-/

section DoubleFactOddProperties

/-- Not divisible by 2 (odd) for first 7 values -/
example : ¬ 2 ∣ doubleFactOdd 0 := by native_decide
example : ¬ 2 ∣ doubleFactOdd 1 := by native_decide
example : ¬ 2 ∣ doubleFactOdd 2 := by native_decide
example : ¬ 2 ∣ doubleFactOdd 3 := by native_decide
example : ¬ 2 ∣ doubleFactOdd 4 := by native_decide
example : ¬ 2 ∣ doubleFactOdd 5 := by native_decide
example : ¬ 2 ∣ doubleFactOdd 6 := by native_decide

/-- Positivity at several indices -/
example : 0 < doubleFactOdd 0  := by native_decide
example : 0 < doubleFactOdd 5  := by native_decide
example : 0 < doubleFactOdd 7  := by native_decide

/-- Lower bound 3^n <= df(n) at concrete indices -/
example : 3 ^ 0 ≤ doubleFactOdd 0 := by native_decide
example : 3 ^ 3 ≤ doubleFactOdd 3 := by native_decide
example : 3 ^ 5 ≤ doubleFactOdd 5 := by native_decide
example : 3 ^ 6 ≤ doubleFactOdd 6 := by native_decide
example : 3 ^ 7 ≤ doubleFactOdd 7 := by native_decide

/-- Strict monotonicity at concrete pairs -/
example : doubleFactOdd 0 < doubleFactOdd 1 := by native_decide
example : doubleFactOdd 2 < doubleFactOdd 3 := by native_decide
example : doubleFactOdd 3 < doubleFactOdd 4 := by native_decide
example : doubleFactOdd 0 < doubleFactOdd 6 := by native_decide
example : doubleFactOdd 4 < doubleFactOdd 7 := by native_decide

end DoubleFactOddProperties

/-! ## 3. sunYiRatio / applyStep: computation verification

  `applyStep` was defined but had ZERO tests. We verify single and
  multi-step applications against known pitch-pipe values.
-/

section SunYiApplyStep

/-- sunYiRatio values -/
example : sunYiRatio SunYi.sun = 2 / 3 := by native_decide
example : sunYiRatio SunYi.yi  = 4 / 3 := by native_decide

/-- Numerator / denominator of ratios -/
example : (sunYiRatio SunYi.sun).num = 2 := by native_decide
example : (sunYiRatio SunYi.sun).den = 3 := by native_decide
example : (sunYiRatio SunYi.yi).num  = 4 := by native_decide
example : (sunYiRatio SunYi.yi).den  = 3 := by native_decide

/-- Single step from huangzhong (81) -/
example : applyStep 81 SunYi.sun = 54  := by native_decide
example : applyStep 81 SunYi.yi  = 108 := by native_decide

/-- Step chains -/
example : applyStep (applyStep 81 SunYi.sun) SunYi.yi  = 72  := by native_decide
example : applyStep (applyStep 81 SunYi.yi) SunYi.sun  = 72  := by native_decide
example : applyStep (applyStep 81 SunYi.sun) SunYi.sun = 36  := by native_decide
example : applyStep (applyStep 81 SunYi.yi) SunYi.yi   = 144 := by native_decide

/-- 三步链: sun-yi-sun from 81 -/
example : applyStep (applyStep (applyStep 81 SunYi.sun) SunYi.yi) SunYi.sun = 48 := by
  native_decide

/-- 三步链: yi-sun-yi from 81 -/
example : applyStep (applyStep (applyStep 81 SunYi.yi) SunYi.sun) SunYi.yi = 96 := by
  native_decide

/-- sun-yi roundtrip multiplies by 8/9 -/
example : applyStep (applyStep 81 SunYi.sun) SunYi.yi = 81 * (8 / 9) := by native_decide

/-- applyStep from 0 yields 0 -/
example : applyStep 0 SunYi.sun = 0 := by native_decide
example : applyStep 0 SunYi.yi  = 0 := by native_decide

end SunYiApplyStep

/-! ## 4. huangzhong base value properties -/

section HuangzhongBase

example : huangzhong = 81           := by native_decide
example : 0 < huangzhong            := by native_decide
example : huangzhong = 3 ^ 4        := by native_decide
example : ¬ 2 ∣ huangzhong          := by native_decide
example : huangzhong * 2 ^ 5 = 2592 := by native_decide
example : 2592 / 81 = 32            := by native_decide
example : 2592 / huangzhong = 2 ^ 5 := by native_decide

end HuangzhongBase

/-! ## 5. ToneCategory / Phi_obj: extended divisor coverage

  The original code only tests Phi at n=72 and n=12.
  72 has 12 divisors: 1,2,3,4,6,8,9,12,18,24,36,72.
  We test Phi_obj for all of them.
-/

section PhiObjCoverage

example : (Phi_obj ⟨1,  ⟨72, by ring⟩⟩).N = 0 := by native_decide
example : (Phi_obj ⟨2,  ⟨36, by ring⟩⟩).N = 0 := by native_decide
example : (Phi_obj ⟨3,  ⟨24, by ring⟩⟩).N = 0 := by native_decide
example : (Phi_obj ⟨4,  ⟨18, by ring⟩⟩).N = 0 := by native_decide
example : (Phi_obj ⟨6,  ⟨12, by ring⟩⟩).N = 0 := by native_decide
example : (Phi_obj ⟨8,  ⟨9,  by ring⟩⟩).N = 0 := by native_decide
example : (Phi_obj ⟨9,  ⟨8,  by ring⟩⟩).N = 0 := by native_decide
example : (Phi_obj ⟨12, ⟨6,  by ring⟩⟩).N = 1 := by native_decide
example : (Phi_obj ⟨18, ⟨4,  by ring⟩⟩).N = 1 := by native_decide
example : (Phi_obj ⟨24, ⟨3,  by ring⟩⟩).N = 2 := by native_decide
example : (Phi_obj ⟨36, ⟨2,  by ring⟩⟩).N = 3 := by native_decide
example : (Phi_obj ⟨72, dvd_refl 72⟩).N  = 6 := by native_decide

/-- Only divisors >= 12 yield Phi.N >= 1 -/
example : (Phi_obj ⟨9,  ⟨8, by ring⟩⟩).N < 1 := by native_decide
example : (Phi_obj ⟨12, ⟨6, by ring⟩⟩).N ≥ 1 := by native_decide

end PhiObjCoverage

/-! ## 6. isIn_Z23 / denominator property tests

  `isIn_Z23` was only tested for sunYiRatio values. We verify denominator
  properties for additional rationals to show Z_{(2,3)} membership.
-/

section Z23Denominators

/-- Denominators of rationals formed by {2,3} operations -/
example : (2 / 3 : ℚ).den   = 3  := by native_decide
example : (4 / 3 : ℚ).den   = 3  := by native_decide
example : (8 / 9 : ℚ).den   = 9  := by native_decide
example : (16 / 27 : ℚ).den = 27 := by native_decide
example : (4 / 9 : ℚ).den   = 9  := by native_decide
example : (32 / 9 : ℚ).den  = 9  := by native_decide

/-- Integer rationals have denominator 1 (trivially in Z_{(2,3)}) -/
example : (1 : ℚ).den   = 1 := by native_decide
example : (81 : ℚ).den  = 1 := by native_decide
example : (72 : ℚ).den  = 1 := by native_decide

/-- Rationals NOT in Z_{(2,3)} have denominator with primes outside {2,3} -/
example : (1 / 5 : ℚ).den  = 5  := by native_decide
example : (1 / 7 : ℚ).den  = 7  := by native_decide
example : (1 / 35 : ℚ).den = 35 := by native_decide

/-- applyStep preserves Z_{(2,3)} denominators -/
example : (applyStep 81 SunYi.sun).den = 1 := by native_decide
example : (applyStep 81 SunYi.yi).den  = 1 := by native_decide
example : (applyStep 1  SunYi.sun).den = 3 := by native_decide
example : (applyStep 1  SunYi.yi).den  = 3 := by native_decide

end Z23Denominators

/-! ## 7. minimality_72: explicit counterexample verification

  `minimality_72` proves no N < 72 of form 2^a * 3^b satisfies 12 | N
  and N/12 >= 6.  We verify each candidate explicitly.
-/

section Minimality72Counterexamples

/-- All N = 2^a * 3^b with 12 | N and N < 72 -/
example : 12 = 2 ^ 2 * 3 ^ 1 ∧ 12 / 12 = 1 ∧ 1 < 6 := by native_decide
example : 24 = 2 ^ 3 * 3 ^ 1 ∧ 24 / 12 = 2 ∧ 2 < 6 := by native_decide
example : 36 = 2 ^ 2 * 3 ^ 2 ∧ 36 / 12 = 3 ∧ 3 < 6 := by native_decide
example : 48 = 2 ^ 4 * 3 ^ 1 ∧ 48 / 12 = 4 ∧ 4 < 6 := by native_decide

/-- 72 is the first to reach threshold -/
example : 72 / 12 = 6 ∧ 6 ≥ 6 := by native_decide

/-- Non-{2,3} multiples of 12 below 72 -/
example : 60 / 12 = 5 ∧ 5 < 6 := by native_decide

end Minimality72Counterexamples

/-! ## 8. partialSum (computable version)

  `partialSum_piE` is noncomputable (uses Finset.sum over ℚ). We define a
  computable helper and verify the first 6 partial sums of
  S_N = sum_{n=0}^{N} (-1)^n / (2n+1)!!
-/

section PartialSumTests

/-- Computable partial sum for testing -/
private def partialSumTest : ℕ → ℚ
  | 0     => 1
  | n + 1 => partialSumTest n + (-1 : ℚ) ^ (n + 1) / (doubleFactOdd (n + 1) : ℚ)

/-- S_0 = 1 -/
example : partialSumTest 0 = 1 := by native_decide

/-- S_1 = 1 - 1/3 = 2/3 -/
example : partialSumTest 1 = 2 / 3 := by native_decide

/-- S_2 = 2/3 + 1/15 = 11/15 -/
example : partialSumTest 2 = 11 / 15 := by native_decide

/-- S_3 = 11/15 - 1/105 = 76/105 -/
example : partialSumTest 3 = 76 / 105 := by native_decide

/-- S_4 = 76/105 + 1/945 = 137/189 -/
example : partialSumTest 4 = 137 / 189 := by native_decide

/-- S_5 = 137/189 - 1/10395 = 7534/10395 -/
example : partialSumTest 5 = 7534 / 10395 := by native_decide

/-- Partial sums are positive (series converges to sqrt(pi/(2e)) > 0) -/
example : 0 < partialSumTest 0 := by native_decide
example : 0 < partialSumTest 1 := by native_decide
example : 0 < partialSumTest 5 := by native_decide

/-- Partial sums are bounded above by 1 -/
example : partialSumTest 0 ≤ 1 := by native_decide
example : partialSumTest 1 ≤ 1 := by native_decide
example : partialSumTest 5 ≤ 1 := by native_decide

/-- Alternating behavior: S_0 > S_1, S_1 < S_2, S_2 > S_3 -/
example : partialSumTest 1 < partialSumTest 0 := by native_decide
example : partialSumTest 1 < partialSumTest 2 := by native_decide
example : partialSumTest 3 < partialSumTest 2 := by native_decide
example : partialSumTest 3 < partialSumTest 4 := by native_decide

end PartialSumTests

/-! ## 9. 72 factorization and divisor cross-checks -/

section Factorization72

example : 72 = 8 * 9       := by native_decide
example : 72 = 6 * 12      := by native_decide
example : 72 = 2 ^ 3 * 3 ^ 2 := by native_decide

/-- Euler totient phi(72) = 24 -/
example : Nat.totient 72 = 24 := by native_decide

/-- 72 has exactly 12 divisors -/
example : (Finset.filter (· ∣ 72) (Finset.range 73)).card = 12 := by native_decide

/-- Sum of divisors of 72 = 195 -/
example : (Finset.filter (· ∣ 72) (Finset.range 73)).sum id = 195 := by native_decide

end Factorization72
