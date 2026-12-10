import JointMoments.ExteriorFredholmSmallMarks

/-! Concrete annular tests for the actual normalized exterior restriction.
Clipping uses its almost-sure open support, and diagonal integrability uses
the proved Hua–Pickrell intensity integral at every positive cutoff. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal
namespace JointMoments
noncomputable section

/-- If all points lie strictly inside a radius, the literal signed marked
product is unchanged by clipping its mark at that radius. -/
theorem Configuration.realMarkedProduct_eq_clip
    (C : Configuration) (ε : ℝ) (hε : 0 < ε) (R : ℝ)
    (hC : ∀ x ∈ C.points, |x| < R) (q : ℝ → ℝ) :
    C.realMarkedProduct ε hε q =
      C.realMarkedProduct ε hε ({x : ℝ | |x| < R}.indicator q) := by
  unfold Configuration.realMarkedProduct
  apply Finset.prod_congr rfl
  intro x hx
  have hpoint := ((C.finite_tail ε hε).mem_toFinset.mp hx).1
  rw [indicator_of_mem (show x ∈ {x : ℝ | |x| < R} from hC x hpoint)]

/-- Clipping equality under the actual exterior-conditioned probability,
using the absence of boundary particles rather than a closed-support claim. -/
theorem ae_exteriorConditionalLaw_realMarkedProduct_eq_clip {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (ε : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) :
    (fun C => C.realMarkedProduct ε hε q) =ᵐ[(exteriorConditionalLaw μ R hpos).toMeasure]
      (fun C => C.realMarkedProduct ε hε ({x : ℝ | |x| < R}.indicator q)) := by
  filter_upwards [ae_exteriorConditionalLaw_inside hs hR μ hμ hpos] with C hC
  exact C.realMarkedProduct_eq_clip ε hε R hC q

/-- The corresponding equality of actual conditional signed expectations. -/
theorem integral_exteriorConditionalLaw_realMarkedProduct_eq_clip {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R)
    (μ : ProbabilityMeasure Configuration) (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (ε : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) :
    (∫ C, C.realMarkedProduct ε hε q ∂(exteriorConditionalLaw μ R hpos).toMeasure) =
      ∫ C, C.realMarkedProduct ε hε ({x : ℝ | |x| < R}.indicator q)
        ∂(exteriorConditionalLaw μ R hpos).toMeasure :=
  integral_congr_ae (ae_exteriorConditionalLaw_realMarkedProduct_eq_clip hs hR μ hμ hpos ε hε q)

/-- A bounded measurable mark vanishing below a positive cutoff has
integrable absolute Hua–Pickrell diagonal weight, without an upper cutoff. -/
theorem integrable_abs_mark_huaPickrell_diagonal_of_bounded_cutoff
    {s ε : ℝ} (hs : -(1 / 2 : ℝ) < s) (hε : 0 < ε)
    (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ) (hM : ∀ x, |q x| ≤ M)
    (hqs : ∀ x, ¬ ε < |x| → q x = 0) :
    Integrable (fun x => |q x| * huaPickrellKernel s x x) := by
  let D (x : ℝ) := huaPickrellKernel s x x
  let S : Set ℝ := {x | ε < |x|}
  have hSm : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hDm : Measurable D := (measurable_huaPickrellKernel s).comp (measurable_id.prodMk measurable_id)
  have hD (x : ℝ) : 0 ≤ D x := by
    by_cases hx : x = 0
    · subst x; simp [D, huaPickrellKernel_zero_left]
    · exact huaPickrellKernel_diagonal_nonneg s hs hx
  have hSE : (∫⁻ x in S, ENNReal.ofReal (D x)) < ∞ := by
    simpa only [S, D, Real.rpow_zero, one_mul, huaPickrellKernel_eq_isde] using
      lintegral_absRpow_huaPickrellBesselKernel_cutoff_lt_top s 0 ε hs le_rfl (by linarith) hε
  have hSI : IntegrableOn D S := (lintegral_ofReal_ne_top_iff_integrable
    hDm.aestronglyMeasurable (Eventually.of_forall hD)).mp hSE.ne
  refine (((integrable_indicator_iff hSm).mpr hSI).const_mul M).mono'
    (((continuous_abs.measurable.comp hq).mul hDm).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hD x))]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hM x) (hD x)
    · simp [hqs x hx, hx]

/-- In particular, every bounded measurable annular mark has the actual
weighted diagonal integrability required by the marked-product series. -/
theorem integrable_abs_mark_huaPickrell_diagonal_of_bounded_annular
    {s ε R : ℝ} (hs : -(1 / 2 : ℝ) < s) (hε : 0 < ε)
    (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ) (hM : ∀ x, |q x| ≤ M)
    (hqs : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0) :
    Integrable (fun x => |q x| * huaPickrellKernel s x x) :=
  integrable_abs_mark_huaPickrell_diagonal_of_bounded_cutoff hs hε q hq M hM
    (fun x hx => hqs x (fun h => hx h.1))

/-- A scalar mark with diagonal integral less than one has finite absolute
marked-product expectation under the original, unconditional point law. -/
theorem IsHuaPickrellPointLaw.lintegral_markedProduct_abs_scaled_lt_top
    {s ε R : ℝ} (hs : -(1 / 2 : ℝ) < s)
    {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ) (hM : ∀ x, |q x| ≤ M)
    (hqs : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (t : ℝ) (hsmall : |t| * (∫ x, |q x| * huaPickrellKernel s x x) < 1) :
    (∫⁻ C, C.markedProduct ε hε (fun x => |t * q x|) ∂μ.toMeasure) < ∞ := by
  have hI := integrable_abs_mark_huaPickrell_diagonal_of_bounded_annular hs hε q hq M hM hqs
  have he : (fun x => |t * q x| * huaPickrellKernel s x x) =
      fun x => |t| * (|q x| * huaPickrellKernel s x x) := by
    funext x
    rw [abs_mul, mul_assoc]
  have hIt : Integrable (fun x => |t * q x| * huaPickrellKernel s x x) := by
    rw [he]
    exact hI.const_mul _
  have hsmall' : (∫ x, |t * q x| * huaPickrellKernel s x x) < 1 := by
    rw [he, integral_const_mul]
    exact hsmall
  refine (hμ.lintegral_markedProduct_abs_le hs ε R hε (fun x => t * q x) (hq.const_mul t)
    (|t| * M) (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t))
    (fun x hx => by rw [hqs x hx, mul_zero]) hIt).trans_lt ?_
  rw [ENNReal.inv_lt_top]
  exact tsub_pos_of_lt (by simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsmall')

/-- The required unconditional absolute expectation is finite for every
sufficiently small signed scalar multiple of a bounded annular test. -/
theorem IsHuaPickrellPointLaw.exists_pos_lintegral_markedProduct_abs_scaled_lt_top
    {s ε R : ℝ} (hs : -(1 / 2 : ℝ) < s)
    {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ) (hM : ∀ x, |q x| ≤ M)
    (hqs : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      (∫⁻ C, C.markedProduct ε hε (fun x => |t * q x|) ∂μ.toMeasure) < ∞ := by
  let b := ∫ x, |q x| * huaPickrellKernel s x x
  refine ⟨1 / (|b| + 1), by positivity, fun t ht => ?_⟩
  apply hμ.lintegral_markedProduct_abs_scaled_lt_top hs hε q hq M hM hqs t
  have ht' := (lt_div_iff₀ (by positivity : 0 < |b| + 1)).mp ht
  have htb : |t| * b ≤ |t| * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) (abs_nonneg t)
  change |t| * b < 1
  nlinarith [abs_nonneg t]

end
end JointMoments
