import JointMoments.AnnularFactorialMeasure
import JointMoments.DeterminantalLawFromMarkedProducts
import JointMoments.HuaPickrellConditionedKernel
import JointMoments.HuaPickrellExteriorMarkedTests

/-! The actual conditioned Hua–Pickrell correlations, recovered from
the small signed generating functional. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace Topology

namespace JointMoments
noncomputable section

local notation "L²" => Lp ℝ 2 (volume : Measure ℝ)

theorem IsHuaPickrellPointLaw.conditional_realMarkedProduct_eq_cutSeries_nhds
    {s R ε : ℝ} (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R)
    {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (P : L² →L[ℝ] L²) (hP : IsStarProjection P) (r : ℝ → L²) (hr : StronglyMeasurable r)
    (hPr : ∀ x, P (r x) = r x)
    (hact : ∀ f : L², P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y)
    (hrow : ∀ x, r x =ᵐ[volume] fun y => huaPickrellKernel s x y)
    (hGram : ∀ x y, ⟪r x, r y⟫_ℝ = huaPickrellKernel s x y)
    (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ)
    (hM : ∀ x, |q x| ≤ M) (hqs : ∀ x, ¬ ε < |x| → q x = 0) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (∫ C, C.realMarkedProduct ε hε (fun x => t * q x)
        ∂(exteriorConditionalLaw μ R hpos).toMeasure) =
          signedFredholmSeries (huaPickrellCutKernel R P r) (fun x => t * q x) := by
  let A := {x : ℝ | |x| < R}
  let g := A.indicator q
  have hg : Measurable g := hq.indicator (isOpen_lt continuous_abs continuous_const).measurableSet
  have hMg (x : ℝ) : |g x| ≤ M := by
    by_cases hx : x ∈ A
    · simpa only [g, indicator_of_mem hx] using hM x
    · change |A.indicator q x| ≤ M
      rw [indicator_of_notMem hx, abs_zero]
      exact (abs_nonneg (q x)).trans (hM x)
  have hgs (x : ℝ) (hx : ¬ (ε < |x| ∧ |x| < R)) : g x = 0 := by
    by_cases hy : x ∈ A
    · exact (indicator_of_mem hy _).trans (hqs x (fun h => hx ⟨h, hy⟩))
    · exact indicator_of_notMem hy _
  have hclip (t : ℝ) :
      A.indicator (fun x => t * q x) = fun x => t * g x := by
    funext x
    by_cases hx : x ∈ A <;> simp [g, hx]
  have hseries (t : ℝ) := signedFredholmSeries_huaPickrellCutKernel_congr_mark
    R P r (fun x => t * q x) (fun x => t * g x) (fun x hx => by
      change t * q x = t * A.indicator q x
      rw [indicator_of_mem (show x ∈ A from hx)])
  have hleft (t : ℝ) :
      (∫ C, C.realMarkedProduct ε hε (fun x => t * q x)
        ∂(exteriorConditionalLaw μ R hpos).toMeasure) =
      ∫ C, C.realMarkedProduct ε hε (fun x => t * g x)
        ∂(exteriorConditionalLaw μ R hpos).toMeasure := by
    rw [integral_exteriorConditionalLaw_realMarkedProduct_eq_clip hs hR μ hμ hpos ε hε, hclip]
  by_cases hεR : ε ≤ R
  · obtain ⟨δ, hδ, hsmall⟩ := exists_pos_exteriorVoidMark_diagonal_lt_one hs hε hεR htrace
      g hg M hMg (fun x hx => hgs x (fun h => hx ⟨h.1, h.2.le⟩))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    obtain ⟨hi, hb⟩ := hsmall t ht'
    rw [hleft t, hseries t]
    exact hμ.conditional_realMarkedProduct_eq_cutSeries hs hpos htrace P hP r hr hPr hact hrow hGram
      hε hεR _ (hg.const_mul t) (|t| * M)
      (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMg x) (abs_nonneg t))
      (fun x hx => by rw [hgs x hx, mul_zero]) hi hb
  · have hg0 (x : ℝ) : g x = 0 := hgs x (fun hx => hεR (hx.1.trans hx.2).le)
    exact Eventually.of_forall fun t => by
      rw [hleft t, hseries t]
      simp [hg0, Configuration.realMarkedProduct, signedFredholmSeries_zero_mark]

/-- The actual normalized restriction has each repeated annular product
correlation of its cut projection. The scale used to recover coefficients
is chosen using the original intensity and a pointwise cut Gram bound. -/
theorem IsHuaPickrellPointLaw.exteriorConditionalLaw_cutKernel_factorial_product
    {s R : ℝ} (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R)
    {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (P : L² →L[ℝ] L²) (hP : IsStarProjection P) (r : ℝ → L²) (hr : StronglyMeasurable r)
    (hPr : ∀ x, P (r x) = r x)
    (hact : ∀ f : L², P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y)
    (hrow : ∀ x, r x =ᵐ[volume] fun y => huaPickrellKernel s x y)
    (hGram : ∀ x y, ⟪r x, r y⟫_ℝ = huaPickrellKernel s x y)
    (ε S : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ)
    (hM : ∀ x, |q x| ≤ M) (hqs : ∀ x, ¬ (ε < |x| ∧ |x| < S) → q x = 0)
    (k : ℕ) (hk : 0 < k) :
    let ν := (exteriorConditionalLaw μ R hpos).toMeasure
    let K := huaPickrellCutKernel R P r
    Integrable (fun C => C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) ν ∧
      Integrable (fun z : Row k => (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det) ∧
      (∫ C, C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)) ∂ν) =
        ∫ z : Row k, (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det := by
  obtain ⟨c, hc, hbound⟩ := exists_huaPickrellCutKernel_diagonal_envelope R P r
  let d (x : ℝ) := c * ‖r x‖ ^ 2
  have hd (x : ℝ) : 0 ≤ d x := mul_nonneg hc (sq_nonneg _)
  let K := huaPickrellCutKernel R P r
  have hK : Measurable K := cutGramKernel_measurable _ _ P r hr
  have hD (x : ℝ) : ‖r x‖ ^ 2 = huaPickrellKernel s x x :=
    (real_inner_self_eq_norm_sq _).symm.trans (hGram x x)
  have hdi := integrable_abs_mark_huaPickrell_diagonal_of_bounded_annular hs hε q hq M hM hqs
  have hI : Integrable (fun x => |q x| * d x) := by
    refine (hdi.const_mul c).congr (Eventually.of_forall fun x => ?_)
    change c * (|q x| * huaPickrellKernel s x x) = |q x| * (c * ‖r x‖ ^ 2)
    rw [hD]
    ring
  let a := ∫ x, |q x| * d x
  let b := ∫ x, |q x| * huaPickrellKernel s x x
  let τ := (|a| + |b| + 1)⁻¹
  have ht0 : 0 < |a| + |b| + 1 := by positivity
  have ht : 0 < τ := inv_pos.mpr ht0
  have hta : τ * a < 1 := by
    change (|a| + |b| + 1)⁻¹ * a < 1
    rw [← div_eq_inv_mul]
    exact (div_lt_one ht0).mpr (by linarith [le_abs_self a, abs_nonneg b])
  have htb : |τ| * b < 1 := by
    rw [abs_of_pos ht]
    change (|a| + |b| + 1)⁻¹ * b < 1
    rw [← div_eq_inv_mul]
    exact (div_lt_one ht0).mpr (by linarith [le_abs_self b, abs_nonneg a])
  have hfinite := hμ.lintegral_markedProduct_abs_scaled_lt_top hs hε q hq M hM hqs τ htb
  have heq := hμ.conditional_realMarkedProduct_eq_cutSeries_nhds hs hR hpos htrace P hP r hr
    hPr hact hrow hGram hε q hq M hM (fun x hx => hqs x (fun h => hx h.1))
  exact exteriorConditionalLaw_factorial_product_of_small_marked_identity μ R hpos K d hK hd hbound
    ε S hε q hq hqs hI τ ht hta hfinite heq k hk

/-- The actual normalized exterior restriction is the annular
determinantal law of the cut projection, as used in AKW (22). -/
theorem IsHuaPickrellPointLaw.exteriorConditionalLaw_isAnnularDeterminantalLaw_cutKernel
    {s R : ℝ} (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R)
    {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (P : L² →L[ℝ] L²) (hP : IsStarProjection P) (r : ℝ → L²) (hr : StronglyMeasurable r)
    (hPr : ∀ x, P (r x) = r x)
    (hact : ∀ f : L², P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y)
    (hrow : ∀ x, r x =ᵐ[volume] fun y => huaPickrellKernel s x y)
    (hGram : ∀ x y, ⟪r x, r y⟫_ℝ = huaPickrellKernel s x y) :
    IsAnnularDeterminantalLaw (huaPickrellCutKernel R P r)
      (exteriorConditionalLaw μ R hpos).toMeasure := by
  apply isAnnularDeterminantalLaw_of_diagonal_products (huaPickrellCutKernel R P r)
    (exteriorConditionalLaw μ R hpos).toMeasure (cutGramKernel_measurable _ _ P r hr)
    (huaPickrellCutKernel_det_nonneg R P r)
  intro k ε S hε hk q hq hq₀ hqB hqs
  obtain ⟨M, hM⟩ := hqB
  exact hμ.exteriorConditionalLaw_cutKernel_factorial_product hs hR hpos htrace P hP r hr
    hPr hact hrow hGram ε S hε q hq M
    (fun x => (abs_of_nonneg (hq₀ x)).le.trans (hM x)) hqs k hk

end
end JointMoments
