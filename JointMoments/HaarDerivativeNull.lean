import JointMoments.TraceNull

/-! The actual Haar zero set of the derivative in equation (1).
For positive rank, Cayley–Weyl transport sends the relevant zero set to
the Lebesgue-null trace hyperplane. The final statement concerns the
literal angular derivative, without assuming measurable eigenvalue choices. -/

open Filter MeasureTheory Set CauchyMoments
open scoped BigOperators ENNReal
namespace JointMoments
noncomputable section

/-- The actual derivative on the regular chart is its characteristic
value times one half of the real Cayley trace. -/
theorem deriv_unitaryModifiedCharacteristic_eq_trace {N : ℕ} (U : UnitaryMatrix N)
    (hU : IsUnit (1 - (U : Matrix (Fin N) (Fin N) ℂ))) :
    deriv (unitaryModifiedCharacteristic U) 0 =
      unitaryModifiedCharacteristic U 0 * (unitaryTraceResolvent U).trace.re / 2 := by
  have hsurj : Function.Surjective (negativeTranslate (N := N)) := by
    intro W
    refine ⟨(negativeIdentity N)⁻¹ * W, ?_⟩
    simp [negativeTranslate, ← mul_assoc]
  obtain ⟨V, rfl⟩ := hsurj U
  have hθ (i : Fin N) :
      Real.sin (principalAngle (unitaryEigenvalues (negativeTranslate V) i) / 2) ≠ 0 :=
    sin_principalAngle_half_ne_zero (unitaryEigenvalue_ne_one_of_regular _ hU i)
  change deriv (modifiedCharacteristic (fun i => principalAngle (unitaryEigenvalues (negativeTranslate V) i))) 0 = _
  rw [deriv_modifiedCharacteristic_zero_eq_cotangent _ hθ]
  have ht : (unitaryTraceResolvent (negativeTranslate V)).trace.re =
      -(∑ i : Fin N, Real.cos (principalAngle (unitaryEigenvalues (negativeTranslate V) i) / 2) /
        Real.sin (principalAngle (unitaryEigenvalues (negativeTranslate V) i) / 2)) :=
    trace_negativeTranslateResolvent_re_eq_neg_cotangent_sum V hU
  rw [ht]
  unfold unitaryModifiedCharacteristic
  ring

/-- A measurable matrix representative of the actual derivative modulus
on the regular Cayley chart. -/
theorem abs_deriv_unitaryModifiedCharacteristic_eq_regular {N : ℕ} (U : UnitaryMatrix N)
    (hU : IsUnit (1 - (U : Matrix (Fin N) (Fin N) ℂ))) :
    |deriv (unitaryModifiedCharacteristic U) 0| =
      ‖Matrix.det (1 - (U : Matrix (Fin N) (Fin N) ℂ))‖ *
        |(unitaryTraceResolvent U).trace.re| / 2 := by
  rw [deriv_unitaryModifiedCharacteristic_eq_trace U hU, abs_div, abs_mul,
    unitaryModifiedCharacteristic_abs_eq_det_sub]
  norm_num

private theorem negativeTranslate_conjugation {N : ℕ} (V U : UnitaryMatrix N) :
    negativeTranslate (V * U * star V) = V * negativeTranslate U * star V := by
  apply Subtype.ext
  change (negativeTranslate (V * U * star V) : Matrix (Fin N) (Fin N) ℂ) =
    (V : Matrix (Fin N) (Fin N) ℂ) * (negativeTranslate U : Matrix (Fin N) (Fin N) ℂ) *
      (star V : Matrix (Fin N) (Fin N) ℂ)
  rw [negativeTranslate_eq_matrix_neg, negativeTranslate_eq_matrix_neg]
  simp only [Matrix.mul_neg, Matrix.neg_mul]
  rfl

/-- The matrix observable with `(s,h)=(0,1)` has no Haar zero in positive
rank. This is a zero-set statement, so no integrability at those exponents
is needed. -/
theorem ae_unitaryHaar_matrixJointObservable_zero_one_ne_zero {N : ℕ} (hN : 0 < N) :
    ∀ᵐ U ∂unitaryHaar N, matrixJointObservable 0 1 U ≠ 0 := by
  let g (U : UnitaryMatrix N) : ℝ≥0∞ :=
    if matrixJointObservable 0 1 (negativeTranslate U) = 0 then 1 else 0
  have hrot : Measurable (negativeTranslate (N := N)) := measurable_const.mul measurable_id
  have hm : Measurable (fun U : UnitaryMatrix N => matrixJointObservable 0 1 (negativeTranslate U)) :=
    (measurable_matrixJointObservable N 0 1).comp hrot
  have hg : Measurable g := Measurable.ite (measurableSet_eq_fun hm measurable_const)
    measurable_const measurable_const
  have hclass (V U : UnitaryMatrix N) : g (V * U * star V) = g U := by
    simp only [g, negativeTranslate_conjugation, matrixJointObservable_conjugate]
  have hzero : (∫⁻ U, g U ∂unitaryHaar N) = 0 := by
    rw [lintegral_unitaryHaar_eq_cayleyWeyl g hg hclass]
    have hx : ∀ᵐ x : Row N, traceSum x ≠ 0 := by
      simpa only [ae_iff, not_not] using volume_traceSum_zero_eq_zero hN
    have hInt : (∫⁻ x : Row N,
        ENNReal.ofReal ((eigenvalueVandermonde x) ^ 2) *
          (ENNReal.ofReal (hermitianCauchyBaseDensity N (hermitianDiagonal x)) *
            g (hermitianCayley (hermitianDiagonal x)))) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hx] with x hx
      have hr : unitaryTraceResolvent (negativeTranslate (hermitianCayley (hermitianDiagonal x))) =
          (hermitianDiagonal x : Matrix (Fin N) (Fin N) ℂ) :=
        negativeTranslateResolvent_cayley (hermitianDiagonal x)
      have ht : (hermitianDiagonal x : Matrix (Fin N) (Fin N) ℂ).trace.re = traceSum x := by
        simp [hermitianDiagonal, Matrix.trace, traceSum, Complex.re_sum]
      have hobs : matrixJointObservable 0 1 (negativeTranslate (hermitianCayley (hermitianDiagonal x))) ≠ 0 := by
        unfold matrixJointObservable
        rw [hr, ht]
        have hp : 0 < |traceSum x| := abs_pos.mpr hx
        simp only [mul_zero, Real.rpow_zero, one_mul]
        exact mul_ne_zero (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
          (Real.rpow_pos_of_pos hp _).ne'
      simp [g, hobs]
    rw [hInt, mul_zero]
  have hga : g =ᵐ[unitaryHaar N] 0 := (lintegral_eq_zero_iff hg).mp hzero
  have ha : ∀ᵐ U ∂unitaryHaar N, matrixJointObservable 0 1 (negativeTranslate U) ≠ 0 := by
    filter_upwards [hga] with U hU
    simpa only [g, Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false] using hU
  have hpost := (ae_map_iff hrot.aemeasurable
    (measurableSet_eq_fun (measurable_matrixJointObservable N 0 1) measurable_const).compl).mpr ha
  rwa [map_unitaryHaar_negativeTranslate] at hpost

/-- In positive rank, the literal derivative in equation (1) is nonzero
for almost every matrix under actual normalized Haar probability. -/
theorem ae_unitaryHaar_deriv_modifiedCharacteristic_ne_zero {N : ℕ} (hN : 0 < N) :
    ∀ᵐ U ∂unitaryHaar N, deriv (unitaryModifiedCharacteristic U) 0 ≠ 0 := by
  filter_upwards [ae_isUnit_one_sub N, ae_unitaryHaar_matrixJointObservable_zero_one_ne_zero hN]
    with U hU hobs
  have ht : (unitaryTraceResolvent U).trace.re ≠ 0 := by
    intro ht
    apply hobs
    simp [matrixJointObservable, ht]
  have hc : unitaryModifiedCharacteristic U 0 ≠ 0 := by
    intro hc
    have hn := unitaryModifiedCharacteristic_abs_eq_det_sub U
    rw [hc, abs_zero] at hn
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero (norm_eq_zero.mp hn.symm)
  rw [deriv_unitaryModifiedCharacteristic_eq_trace U hU]
  exact div_ne_zero (mul_ne_zero hc ht) (by norm_num)

/-- The actual Haar derivative-zero set is null; no chosen diagonalization
measurability is required for this outer-measure conclusion. -/
theorem unitaryHaar_derivative_zero_eq_zero {N : ℕ} (hN : 0 < N) :
    unitaryHaar N {U | deriv (unitaryModifiedCharacteristic U) 0 = 0} = 0 := by
  simpa only [ae_iff, not_not] using ae_unitaryHaar_deriv_modifiedCharacteristic_ne_zero hN

end
end JointMoments
