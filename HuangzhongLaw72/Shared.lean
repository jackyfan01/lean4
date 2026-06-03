/-
  黄钟还原术72律 — 共享定义与引理
  包含: 双阶乘、π-e级数通项、收敛性证明
  由 HuangzhongLaw72.lean 和 HuangzhongLaw72/Core.lean 共同引用
-/

import Mathlib

open Nat

/-! ## 双阶乘定义与性质 -/

/-- 双阶乘 (2n+1)!! -/
def doubleFactOdd : ℕ → ℕ
  | 0     => 1
  | n + 1 => (2 * (n + 1) + 1) * doubleFactOdd n

/-- 双阶乘递推关系: (2(n+1)+1)!! = (2n+3) × (2n+1)!! -/
theorem doubleFactOdd_succ (n : ℕ) :
    doubleFactOdd (n + 1) = (2 * n + 3) * doubleFactOdd n := by
  rfl

/-- 双阶乘始终正 -/
theorem doubleFactOdd_pos (n : ℕ) : 0 < doubleFactOdd n := by
  induction n with
  | zero => unfold doubleFactOdd; omega
  | succ n ih => unfold doubleFactOdd; exact Nat.mul_pos (by omega) ih

/-- 双阶乘始终为奇数 (不含因子2) -/
theorem doubleFactOdd_odd (n : ℕ) : Odd (doubleFactOdd n) := by
  induction n with
  | zero => exact ⟨0, by unfold doubleFactOdd; ring⟩
  | succ n ih =>
    unfold doubleFactOdd
    obtain ⟨k, hk⟩ := ih
    refine ⟨(2 * n + 3) * k + n + 1, ?_⟩
    rw [hk]; ring

/-- 双阶乘下界: (2n+1)!! ≥ 3^n -/
theorem doubleFactOdd_ge_pow3 (n : ℕ) : 3 ^ n ≤ doubleFactOdd n := by
  induction n with
  | zero => simp [doubleFactOdd]
  | succ n ih =>
    unfold doubleFactOdd
    calc 3 ^ (n + 1) = 3 * 3 ^ n := by ring
      _ ≤ 3 * doubleFactOdd n := Nat.mul_le_mul_left 3 ih
      _ ≤ (2 * (n + 1) + 1) * doubleFactOdd n :=
          Nat.mul_le_mul_right (doubleFactOdd n) (by omega)

/-- 双阶乘递增一步: df(n) < df(n+1) -/
private theorem doubleFactOdd_lt_succ (n : ℕ) : doubleFactOdd n < doubleFactOdd (n + 1) := by
  show doubleFactOdd n < (2 * (n + 1) + 1) * doubleFactOdd n
  calc doubleFactOdd n = 1 * doubleFactOdd n := (one_mul _).symm
    _ < (2 * (n + 1) + 1) * doubleFactOdd n :=
        Nat.mul_lt_mul_of_pos_right (by omega) (doubleFactOdd_pos n)

/-- 双阶乘严格递增 -/
theorem doubleFactOdd_strictMono : StrictMono doubleFactOdd := by
  intro m n hmn
  induction n with
  | zero => exact absurd hmn (Nat.not_lt_zero m)
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with heq | hlt
    · rw [heq]
      exact doubleFactOdd_lt_succ n
    · exact lt_trans (ih hlt) (doubleFactOdd_lt_succ n)

/-! ## π-e 级数通项与收敛性 -/

/-- 3^n 的实数转换保正 -/
theorem pow3_cast_pos (n : ℕ) : (0 : ℝ) < (3 : ℝ) ^ n :=
  pow_pos (by norm_num : (0 : ℝ) < 3) n

/-- π-e交替级数的通项 (实数值) -/
noncomputable def piE_term (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n / (doubleFactOdd n : ℝ)

/-- 双阶乘的实数转换保正 -/
theorem doubleFactOdd_cast_pos (n : ℕ) : (0 : ℝ) < (doubleFactOdd n : ℝ) :=
  Nat.cast_pos.mpr (doubleFactOdd_pos n)

/-- 通项绝对值上界: |(-1)^n / (2n+1)!!| ≤ (1/3)^n -/
theorem piE_term_norm_le (n : ℕ) : ‖piE_term n‖ ≤ (1 / 3 : ℝ) ^ n := by
  unfold piE_term
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast, div_pow, one_pow]
  exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (pow3_cast_pos n)
    (by exact_mod_cast doubleFactOdd_ge_pow3 n)

/-- π-e交替级数绝对收敛 (核心定理) -/
theorem piE_series_summable : Summable piE_term :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 < 1)).of_norm_bounded
    piE_term_norm_le

/-- π-e级数的范数可求和 -/
theorem piE_norm_summable : Summable (fun n => ‖piE_term n‖) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 < 1)).of_norm_bounded
    (fun n => by rw [norm_norm]; exact piE_term_norm_le n)

/-- 几何级数尾部可求和 -/
theorem geom_tail_summable (k : ℕ) : Summable (fun n => (1 / 3 : ℝ) ^ (n + k)) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
    (fun _ _ h => Nat.add_right_cancel h)

/-- 尾部级数可求和 -/
theorem piE_tail_summable (k : ℕ) : Summable (fun n => piE_term (n + k)) :=
  piE_series_summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)

/-- 尾部范数可求和 -/
theorem piE_tail_norm_summable (k : ℕ) : Summable (fun n => ‖piE_term (n + k)‖) :=
  (geom_tail_summable k).of_norm_bounded (fun n => by
    rw [norm_norm]; exact piE_term_norm_le (n + k))

/-! ## 部分和与极限 -/

/-- 部分和 S_N = Σ_{n=0}^{N} piE_term n -/
noncomputable def partialSum_piE_real (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), piE_term n

/-- 级数极限 -/
noncomputable def piE_limit : ℝ := ∑' n, piE_term n

/-- 极限与部分和的逼近关系 -/
theorem piE_limit_eq_tsum : piE_limit = ∑' n, piE_term n := rfl
