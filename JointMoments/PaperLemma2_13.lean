import JointMoments.ExteriorSecondMoment
import JointMoments.HuaPickrellFredholmBound

/-! Lemma 2.13 of arXiv:2005.13961v2, pp. 19–21. The reciprocal
Bessel tail and the near-zero square-weight estimates are combined on
the literal exterior and interior sets. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace JointMoments
noncomputable section

/-- The two diagonal integrals in Lemma 2.13 are finite for every positive
cutoff and every real (h<s+1/2), including negative exponents. -/
theorem lemma2_13 (s h R : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (hh : h < s + 1 / 2) (hR : 0 < R) :
    (∫⁻ x in {x : ℝ | R ≤ |x|},
      ENNReal.ofReal (|x| ^ (2 * h) * huaPickrellKernel s x x)) < ∞ ∧
    (∫⁻ x in {x : ℝ | |x| < R},
      ENNReal.ofReal (x ^ 2 * huaPickrellKernel s x x)) < ∞ := by
  refine ⟨?_, lintegral_huaPickrell_square_diagonal_bounded_lt_top s R hs hR⟩
  let ε := R / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsub : {x : ℝ | R ≤ |x|} ⊆ {x : ℝ | ε < |x|} :=
    fun x hx => (show ε < R by dsimp [ε]; linarith).trans_le hx
  refine (lintegral_mono_set hsub).trans_lt ?_
  by_cases hh₀ : 0 ≤ h
  · simpa only [huaPickrellKernel_eq_isde] using
      lintegral_absRpow_huaPickrellBesselKernel_cutoff_lt_top s (2 * h) ε hs
        (by linarith) (by linarith) hε
  · let D := fun x : ℝ => huaPickrellKernel s x x
    let E := {x : ℝ | ε < |x|}
    have hE : MeasurableSet E := (isOpen_lt continuous_const continuous_abs).measurableSet
    have hD : Measurable D :=
      (measurable_huaPickrellKernel s).comp (measurable_id.prodMk measurable_id)
    have hi : (∫⁻ x in E, ENNReal.ofReal (D x)) < ∞ := by
      simpa only [D, E, Real.rpow_zero, one_mul, huaPickrellKernel_eq_isde] using
        lintegral_absRpow_huaPickrellBesselKernel_cutoff_lt_top s 0 ε hs le_rfl
          (by linarith) hε
    calc
      _ ≤ ∫⁻ x in E, ENNReal.ofReal (ε ^ (2 * h)) * ENNReal.ofReal (D x) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hE] with x hx
        have hx' : ε < |x| := hx
        have hn : x ≠ 0 := by
          intro he
          rw [he, abs_zero] at hx'
          exact hε.not_gt hx'
        have hD₀ : 0 ≤ D x := huaPickrellKernel_diagonal_nonneg s hs hn
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hε hx'.le (by linarith)) hD₀)
      _ = ENNReal.ofReal (ε ^ (2 * h)) * ∫⁻ x in E, ENNReal.ofReal (D x) :=
        lintegral_const_mul _ hD.ennreal_ofReal
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi

end
end JointMoments
