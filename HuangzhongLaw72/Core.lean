/-
  黄钟还原术72律 — 核心定理: 6项截断误差证明
  从 Shared 导入公共定义，仅保留此文件独有的 truncation_6_approx 定理
-/

import HuangzhongLaw72.Shared

open Nat

/-! ## 核心定理: 6项截断误差 -/

/-- 6项截断误差: ‖S_5 - L‖ ≤ (1/3)^5 / 2 -/
theorem truncation_6_approx :
    ‖partialSum_piE_real 5 - piE_limit‖ ≤ (1 / 3 : ℝ) ^ 5 / 2 := by
  unfold partialSum_piE_real piE_limit
  have hdecomp := (piE_series_summable.sum_add_tsum_nat_add 6).symm
  have hdiff : ∑ n ∈ Finset.range 6, piE_term n - ∑' n, piE_term n =
      -(∑' n, piE_term (n + 6)) := by linarith [hdecomp]
  rw [hdiff, norm_neg]
  calc ‖∑' n, piE_term (n + 6)‖
      ≤ ∑' n, ‖piE_term (n + 6)‖ :=
          norm_tsum_le_tsum_norm (piE_tail_norm_summable 6)
    _ ≤ ∑' n, (1 / 3 : ℝ) ^ (n + 6) :=
          (piE_tail_norm_summable 6).tsum_le_tsum
            (fun n => piE_term_norm_le (n + 6)) (geom_tail_summable 6)
    _ = (1 / 3) ^ 6 * ∑' n, (1 / 3 : ℝ) ^ n := by
          have : (fun n => (1 / 3 : ℝ) ^ (n + 6)) = (fun n => (1 / 3) ^ 6 * (1 / 3) ^ n) := by
            ext n; ring
          rw [this, tsum_mul_left]
    _ = (1 / 3) ^ 6 * (3 / 2) := by
          have h := tsum_geometric_of_lt_one (r := 1 / 3) (by norm_num) (by norm_num)
          linarith [h]
    _ = (1 / 3) ^ 5 / 2 := by ring

#check @piE_series_summable
#check @truncation_6_approx
