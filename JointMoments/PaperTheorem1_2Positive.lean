import JointMoments.HuaPickrellConditionalCorrelations
import JointMoments.HuaPickrellKernelGram
import JointMoments.HuaPickrellConditionalVariance
import JointMoments.PaperTheorem1_2

/-! Lemma 2.14 and the strict positivity assertion of Theorem 1.2.
The proof follows (20)–(23) through the positive void restriction, the
cut projection, and its strictly positive conditional variance. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace JointMoments
noncomputable section

local notation "L²" => Lp ℝ 2 (volume : Measure ℝ)

/-- Lemma 2.14 for the actual law of Definition 1.1. -/
theorem lemma2_14 (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ) :
    ¬ Configuration.principalValue =ᵐ[μ.toMeasure] 0 := by
  obtain ⟨R, hR, htrace, hpos⟩ := exists_pos_exteriorVoid_and_trace_lt_one hs μ hμ
  obtain ⟨P, hP, hact⟩ := exists_huaPickrellKernelOperator s hs
  let r : ℝ → L² := huaPickrellKernelRowL2 s hs
  have hrow (x : ℝ) : r x =ᵐ[volume] fun y => huaPickrellKernel s x y :=
    huaPickrellKernelRowL2_apply_ae s hs x
  have hG (x y : ℝ) : ⟪r x, r y⟫_ℝ = huaPickrellKernel s x y := by
    by_cases hx : x = 0
    · subst x
      simp [r, huaPickrellKernelRowL2, huaPickrellKernel_zero_left]
    by_cases hy : y = 0
    · subst y
      rw [huaPickrellKernel_symm s x 0]
      simp [r, huaPickrellKernelRowL2, huaPickrellKernel_zero_left]
    exact huaPickrellKernelRowL2_inner_eq s hs hx hy
  have hr : StronglyMeasurable r := stronglyMeasurable_huaPickrellKernelRowL2 s hs
  have hp := huaPickrellKernelOperator_ae_inner P r hrow hact
  have hPr (x : ℝ) : P (r x) = r x := by
    apply Lp.ext
    filter_upwards [hp (r x), hrow x] with y hy hxy
    change P (r x) y = ⟪r y, r x⟫_ℝ at hy
    change r x y = huaPickrellKernel s x y at hxy
    rw [hy, real_inner_comm, hG, hxy]
  let A := {x : ℝ | |x| < R}
  let hA : MeasurableSet A := (isOpen_lt continuous_abs continuous_const).measurableSet
  let K := huaPickrellCutKernel R P r
  have hK : Measurable K := cutGramKernel_measurable A hA P r hr
  have hn := norm_huaPickrell_exteriorOperator_lt_one hs hR htrace P hact
  have hcond := hμ.exteriorConditionalLaw_isAnnularDeterminantalLaw_cutKernel hs hR
    hpos htrace P hP r hr hPr hact hrow hG
  exact principalValue_not_ae_zero_of_exterior_projection hs hR μ hμ hpos htrace P
    hP.isIdempotentElem hact K hK (cutGramKernel_swap A hA P r)
    (Eventually.of_forall (cutGramKernel_integral_sq A hA P hP r hPr hp hn))
    (huaPickrellCutKernel_eq_zero R P r)
    (cutProjection_ae_integral A hA P hP r hPr hp hn) hcond

/-- Theorem 1.2 with existence of the source law, finiteness, strict
positivity and the normalized Haar joint-moment limit on the full strip. -/
theorem theorem1_2 : Theorem1_2 := by
  refine ⟨theorem2_2.1, ?_⟩
  intro s h μ hs hh hhs hμ
  obtain ⟨hi, hlim⟩ := theorem1_2_moment_limit s h μ hs hh hhs hμ
  refine ⟨hi, ?_, hlim⟩
  rcases eq_or_lt_of_le hh with h0 | hpos
  · subst h
    exact limitingMoment_zero_pos s μ
  · exact limitingMoment_pos_of_principalValue_ne_ae_zero hpos hi (lemma2_14 s hs μ hμ)

end
end JointMoments
