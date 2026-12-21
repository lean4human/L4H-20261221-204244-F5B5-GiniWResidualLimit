import Mathlib
import Target

open Filter Topology

theorem wResidual_bounds (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ giniWIndicator x ∧ giniWIndicator x ≤ 2 / x ∧
      (giniWIndicator x = 0 ↔ x = 2) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hx2 : 4 ≤ x^2 := by nlinarith [sq_nonneg (x-2)]
  have hden : 2 ≤ x*(x-1) := by nlinarith [sq_nonneg (x-2)]
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hx1ne : x-1 ≠ 0 := ne_of_gt hx1
  have hr : 0 ≤ 1-4/x^2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hx2)
  let s := Real.sqrt (1-4/x^2)
  let a := 1-2/(x*(x-1))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := sub_nonneg.mpr ((div_le_one (mul_pos hx0 hx1)).mpr hden)
  have hs2 : s^2 = 1-4/x^2 := Real.sq_sqrt hr
  have hs1 : s ≤ 1 := (sq_le_sq₀ hs0 zero_le_one).mp (by
    rw [hs2, one_pow]
    have : 0 ≤ 4/x^2 := by positivity
    linarith only [this])
  have hgap : s^2-a^2 = 4*(x-2)/(x^2*(x-1)^2) := by
    rw [hs2]
    dsimp [a]
    field_simp
    ring
  have hgap0 : 0 ≤ 4*(x-2)/(x^2*(x-1)^2) := by positivity
  have has : a ≤ s := (sq_le_sq₀ ha0 hs0).mp (by linarith only [hgap, hgap0])
  have hrepr : giniWIndicator x = (x-1)*(s-a) := by
    unfold giniWIndicator
    change 2/x-(x-1)*(1-s)=(x-1)*(s-a)
    dsimp [a]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hrepr]
    exact mul_nonneg hx1.le (sub_nonneg.mpr has)
  · unfold giniWIndicator
    exact sub_le_self _ (mul_nonneg hx1.le (sub_nonneg.mpr hs1))
  · constructor
    · intro h
      rw [hrepr, mul_eq_zero] at h
      have heq : s=a := sub_eq_zero.mp (h.resolve_left hx1ne)
      rw [heq, sub_self] at hgap
      have hnum : 4*(x-2) = 0 := (div_eq_zero_iff.mp hgap.symm).resolve_right (by positivity)
      linarith only [hnum]
    · intro h
      subst x
      norm_num [giniWIndicator]

theorem wResidual_limit : Tendsto giniWIndicator atTop (𝓝 0) := by
  have hup : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact (wResidual_bounds x hx).1
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact (wResidual_bounds x hx).2.1


theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro x hx
    exact (wResidual_bounds x hx).1
  · exact wResidual_limit
