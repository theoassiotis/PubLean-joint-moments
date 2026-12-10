import JointMoments.FredholmFeatureCompression
import JointMoments.FredholmFiniteApproximations

/-! The signed Fredholm compression identity for strongly measurable
Hilbert-space features. The finite determinant factorization passes to the
limit using the same diagonal envelopes for every finite approximation. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace Ring Topology

namespace JointMoments
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem indicator_mul_featureSq (E : Set ℝ) (r : ℝ → H) :
    (fun x => |E.indicator (fun _ => (1 : ℝ)) x| * ‖r x‖ ^ 2) =
      E.indicator (fun x => ‖r x‖ ^ 2) := by
  funext x
  by_cases hx : x ∈ E <;> simp [hx]

private theorem featureExteriorCovariance_eq_restrict (E : Set ℝ) (hE : MeasurableSet E)
    (r : ℝ → H) : featureExteriorCovariance E r =
      featureCovariance (volume.restrict E) r (fun _ => 1) := by
  unfold featureExteriorCovariance featureCovariance
  rw [← integral_indicator hE]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change E.indicator (fun _ => (1 : ℝ)) x • rankOne ℝ (r x) (r x) =
      E.indicator (fun y => (1 : ℝ) • rankOne ℝ (r y) (r y)) x
    by_cases hx : x ∈ E <;> simp [hx]

private theorem featureExteriorCovariance_norm_le (E : Set ℝ) (hE : MeasurableSet E)
    (r : ℝ → H) : ‖featureExteriorCovariance E r‖ ≤ ∫ x in E, ‖r x‖ ^ 2 := by
  have h := featureCovariance_norm_le (μ := (volume : Measure ℝ)) r
    (E.indicator (fun _ => (1 : ℝ)))
  rwa [indicator_mul_featureSq E r, integral_indicator hE] at h

private theorem featureGramKernel_bound {r u : ℝ → H} (h : ∀ x, ‖u x‖ ≤ ‖r x‖)
    (x y : ℝ) : |featureGramKernel u (x, y)| ≤
      Real.sqrt (‖r x‖ ^ 2) * Real.sqrt (‖r y‖ ^ 2) := by
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h x) (h y) (norm_nonneg _) (norm_nonneg _))

private theorem featureResolventKernel_bound {E : Set ℝ} {r u : ℝ → H} {b : ℝ}
    (hb : 0 ≤ b) (hB : ‖(1 - featureExteriorCovariance E u)⁻¹ʳ‖ ≤ b)
    (h : ∀ x, ‖u x‖ ≤ ‖r x‖) (x y : ℝ) :
    |featureResolventKernel E u (x, y)| ≤
      Real.sqrt (b * ‖r x‖ ^ 2) * Real.sqrt (b * ‖r y‖ ^ 2) := by
  rw [Real.sqrt_mul hb, Real.sqrt_mul hb, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  have hs : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
  calc
    _ ≤ ‖u x‖ * ‖(1 - featureExteriorCovariance E u)⁻¹ʳ (u y)‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖u x‖ * (b * ‖u y‖) := by
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    _ ≤ ‖r x‖ * (b * ‖r y‖) :=
      mul_le_mul (h x) (mul_le_mul_of_nonneg_left (h y) hb) (by positivity) (norm_nonneg _)
    _ = _ := by
      calc
        ‖r x‖ * (b * ‖r y‖) = (Real.sqrt b * Real.sqrt b) * (‖r x‖ * ‖r y‖) := by rw [hs]; ring
        _ = _ := by ring

private theorem projected_fredholm_compression (E : Set ℝ) (hE : MeasurableSet E)
    (r : ℝ → H) (hr : StronglyMeasurable r) (q : ℝ → ℝ) (hq : Measurable q)
    (hqE : ∀ x ∈ E, q x = 0) (n : ℕ)
    (hEI : IntegrableOn (fun x => ‖strongApproxProjection hr n (r x)‖ ^ 2) E)
    (hqI : Integrable (fun x => |q x| * ‖strongApproxProjection hr n (r x)‖ ^ 2))
    (hsmall : (∫ x in E, ‖strongApproxProjection hr n (r x)‖ ^ 2) < 1) :
    let u := fun x => strongApproxProjection hr n (r x)
    signedFredholmSeries (featureGramKernel u) (finiteExteriorMark E q) =
      signedFredholmSeries (featureGramKernel u) (finiteExteriorMark E (fun _ => 0)) *
        signedFredholmSeries (featureResolventKernel E u) q := by
  let V := strongApproxSpan hr n
  letI : FiniteDimensional ℝ V := finiteDimensional_strongApproxSpan hr n
  let v : ℝ → V := fun x => V.orthogonalProjectionOnto (r x)
  have hv : StronglyMeasurable v :=
    V.orthogonalProjectionOnto.continuous.comp_stronglyMeasurable hr
  have heq (x : ℝ) : (v x : H) = strongApproxProjection hr n (r x) := rfl
  have hvSq : (fun x => ‖v x‖ ^ 2) = fun x => ‖strongApproxProjection hr n (r x)‖ ^ 2 := rfl
  have hEI' : IntegrableOn (fun x => ‖v x‖ ^ 2) E := hvSq.symm ▸ hEI
  have hqI' : Integrable (fun x => |q x| * ‖v x‖ ^ 2) := by exact hqI
  have hsmall' : (∫ x in E, ‖v x‖ ^ 2) < 1 := by exact hsmall
  have hFinite := signedFredholmSeries_finite_feature_compression (stdOrthonormalBasis ℝ V)
    E hE v hv q hq hqE hEI' hqI' hsmall'
  have hGram : featureGramKernel v = featureGramKernel
      (fun x => strongApproxProjection hr n (r x)) := rfl
  have hRes : featureResolventKernel E v = featureResolventKernel E
      (fun x => strongApproxProjection hr n (r x)) := by
    funext p
    have hi : Integrable (fun x => |E.indicator (fun _ => (1 : ℝ)) x| * ‖v x‖ ^ 2) := by
      rw [indicator_mul_featureSq E v]
      exact (integrable_indicator_iff hE).mpr hEI'
    have hb : (∫ x, |E.indicator (fun _ => (1 : ℝ)) x| * ‖v x‖ ^ 2) < 1 := by
      rwa [indicator_mul_featureSq E v, integral_indicator hE]
    have hB := featureCovariance_submodule_inverse volume V v _ hv
      (measurable_const.indicator hE) hi hb (v p.2)
    change ⟪(v p.1 : H), ((1 - featureExteriorCovariance E v)⁻¹ʳ (v p.2) : V)⟫_ℝ =
      ⟪(v p.1 : H), (1 - featureExteriorCovariance E (fun x => (v x : H)))⁻¹ʳ (v p.2 : H)⟫_ℝ
    exact congrArg (fun w : H => ⟪(v p.1 : H), w⟫_ℝ) hB.symm
  rw [hGram, hRes] at hFinite
  exact hFinite

/-- Bufetov's Fredholm factorization for a signed test supported off the
void region, under an exterior trace plus an absolute marked trace less
than one. This is the small-test regime needed to recover correlation laws. -/
theorem signedFredholmSeries_feature_compression (E : Set ℝ) (hE : MeasurableSet E)
    (r : ℝ → H) (hr : StronglyMeasurable r) (q : ℝ → ℝ) (hq : Measurable q)
    (hqE : ∀ x ∈ E, q x = 0) (hEI : IntegrableOn (fun x => ‖r x‖ ^ 2) E)
    (hqI : Integrable (fun x => |q x| * ‖r x‖ ^ 2))
    (hsmall : (∫ x in E, ‖r x‖ ^ 2) + (∫ x, |q x| * ‖r x‖ ^ 2) < 1) :
    signedFredholmSeries (featureGramKernel r) (finiteExteriorMark E q) =
      signedFredholmSeries (featureGramKernel r) (finiteExteriorMark E (fun _ => 0)) *
        signedFredholmSeries (featureResolventKernel E r) q := by
  let u (n : ℕ) (x : ℝ) := strongApproxProjection hr n (r x)
  let a := ∫ x in E, ‖r x‖ ^ 2
  let b := ∫ x, |q x| * ‖r x‖ ^ 2
  let B := (1 - a)⁻¹
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun _ => by positivity
  have ha1 : a < 1 := by linarith
  have hB : 0 ≤ B := inv_nonneg.mpr (sub_nonneg.mpr ha1.le)
  have hu (n : ℕ) : StronglyMeasurable (u n) :=
    (strongApproxProjection hr n).continuous.comp_stronglyMeasurable hr
  have hunorm (n : ℕ) (x : ℝ) : ‖u n x‖ ≤ ‖r x‖ := by
    calc
      _ ≤ ‖strongApproxProjection hr n‖ * ‖r x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖r x‖ := mul_le_mul_of_nonneg_right (norm_strongApproxProjection_le hr n) (norm_nonneg _)
      _ = _ := one_mul _
  have huSq (n : ℕ) (x : ℝ) : ‖u n x‖ ^ 2 ≤ ‖r x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hunorm n x) 2
  have hEu (n : ℕ) : IntegrableOn (fun x => ‖u n x‖ ^ 2) E := by
    apply hEI.mono' ((hu n).norm.pow 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖‖u n x‖ ^ 2‖ ≤ ‖r x‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact huSq n x
  have hqu (n : ℕ) : Integrable (fun x => |q x| * ‖u n x‖ ^ 2) := by
    apply hqI.mono' ((continuous_abs.measurable.comp hq).aestronglyMeasurable.mul
      ((hu n).norm.pow 2).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      change ‖|q x| * ‖u n x‖ ^ 2‖ ≤ |q x| * ‖r x‖ ^ 2
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (huSq n x) (abs_nonneg _)
  have hEu_le (n : ℕ) : (∫ x in E, ‖u n x‖ ^ 2) ≤ a :=
    integral_mono (hEu n) hEI (huSq n)
  have hFu (n : ℕ) := projected_fredholm_compression E hE r hr q hq hqE n
    (hEu n) (hqu n) ((hEu_le n).trans_lt ha1)
  have hCn : Tendsto (fun n => featureExteriorCovariance E (u n)) atTop
      (𝓝 (featureExteriorCovariance E r)) := by
    simp only [featureExteriorCovariance_eq_restrict E hE]
    let μ := (volume : Measure ℝ).restrict E
    have hInt (n : ℕ) : Integrable (fun x => (1 : ℝ) • rankOne ℝ (u n x) (u n x)) μ :=
      integrable_featureRankOne (u n) (fun _ => 1) (hu n) measurable_const (by
        simpa using (show Integrable (fun x => ‖u n x‖ ^ 2) μ from hEu n))
    have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖(1 : ℝ) • rankOne ℝ (u n x) (u n x)‖ ≤ ‖r x‖ ^ 2 :=
      Eventually.of_forall fun x => by
        rw [one_smul, norm_rankOne, ← pow_two]
        exact huSq n x
    have hlim (x : ℝ) : Tendsto (fun n => (1 : ℝ) • rankOne ℝ (u n x) (u n x)) atTop
        (𝓝 ((1 : ℝ) • rankOne ℝ (r x) (r x))) := by
      have hx := tendsto_strongApproxProjection_apply hr x
      simpa only [one_smul, Function.comp_def, u] using
        (continuous_rankOne_pair.tendsto _).comp (hx.prodMk_nhds hx)
    exact tendsto_integral_of_dominated_convergence (fun x => ‖r x‖ ^ 2)
      (fun n => (hInt n).aestronglyMeasurable) hEI hdom (Eventually.of_forall hlim)
  have hC0 := featureExteriorCovariance_norm_le E hE r
  have hunit : IsUnit (1 - featureExteriorCovariance E r) :=
    isUnit_one_sub_of_norm_lt_one (hC0.trans_lt ha1)
  have hBn : Tendsto (fun n => (1 - featureExteriorCovariance E (u n))⁻¹ʳ) atTop
      (𝓝 ((1 - featureExteriorCovariance E r)⁻¹ʳ)) := by
    obtain ⟨c, hc⟩ := hunit
    have hc' : ContinuousAt Ring.inverse (1 - featureExteriorCovariance E r) :=
      hc ▸ NormedRing.inverse_continuousAt c
    exact hc'.tendsto.comp (tendsto_const_nhds.sub hCn)
  have hBbound (n : ℕ) : ‖(1 - featureExteriorCovariance E (u n))⁻¹ʳ‖ ≤ B := by
    by_cases h : Nontrivial H
    · letI := h
      exact norm_ringInverse_one_sub_le _ ha ha1
        ((featureExteriorCovariance_norm_le E hE (u n)).trans (hEu_le n))
    · letI : Subsingleton H := not_nontrivial_iff_subsingleton.mp h
      rw [Subsingleton.elim (α := H →L[ℝ] H) (1 - featureExteriorCovariance E (u n))⁻¹ʳ 0, norm_zero]
      exact hB
  have hGlim (p : ℝ × ℝ) : Tendsto (fun n => featureGramKernel (u n) p) atTop
      (𝓝 (featureGramKernel r p)) :=
    (tendsto_strongApproxProjection_apply hr p.1).inner (tendsto_strongApproxProjection_apply hr p.2)
  have hLlim (p : ℝ × ℝ) : Tendsto (fun n => featureResolventKernel E (u n) p) atTop
      (𝓝 (featureResolventKernel E r p)) := by
    have hEval : Tendsto
        (fun n => (1 - featureExteriorCovariance E (u n))⁻¹ʳ (u n p.2)) atTop
        (𝓝 ((1 - featureExteriorCovariance E r)⁻¹ʳ (r p.2))) :=
      ((continuous_fst.clm_apply continuous_snd).tendsto _).comp
        (hBn.prodMk_nhds (tendsto_strongApproxProjection_apply hr p.2))
    exact (tendsto_strongApproxProjection_apply hr p.1).inner hEval
  have hVoid := (integrable_indicator_iff hE).mpr hEI
  have hMarked (f : ℝ → ℝ) (hf : ∀ x ∈ E, f x = 0) :
      (fun x => |finiteExteriorMark E f x| * ‖r x‖ ^ 2) =
        fun x => E.indicator (fun y => ‖r y‖ ^ 2) x + |f x| * ‖r x‖ ^ 2 := by
    funext x
    rw [abs_finiteExteriorMark_eq E f hf, add_mul]
    by_cases hx : x ∈ E <;> simp [hx, add_comm]
  have hM (f : ℝ → ℝ) (hf : Measurable f) : Measurable (finiteExteriorMark E f) :=
    measurable_const.piecewise hE hf
  have hVoidEq : (fun x => |finiteExteriorMark E (fun _ => 0) x| * ‖r x‖ ^ 2) =
      E.indicator (fun x => ‖r x‖ ^ 2) := by
    rw [hMarked (fun _ => 0) (fun _ _ => rfl)]
    simp
  have hBothI : Integrable (fun x => |finiteExteriorMark E q x| * ‖r x‖ ^ 2) := by
    rw [hMarked q hqE]
    exact hVoid.add hqI
  have hBothSmall : (∫ x, |finiteExteriorMark E q x| * ‖r x‖ ^ 2) < 1 := by
    rw [hMarked q hqE, integral_add hVoid hqI, integral_indicator hE]
    exact hsmall
  have hVoidSmall : (∫ x, |finiteExteriorMark E (fun _ => 0) x| * ‖r x‖ ^ 2) < 1 := by
    rw [hVoidEq, integral_indicator hE]
    exact ha1
  have hCutI : Integrable (fun x => |q x| * (B * ‖r x‖ ^ 2)) := by
    convert hqI.const_mul B using 1
    ext x
    ring
  have hCutSmall : (∫ x, |q x| * (B * ‖r x‖ ^ 2)) < 1 := by
    have he : (fun x => |q x| * (B * ‖r x‖ ^ 2)) =
        fun x => B * (|q x| * ‖r x‖ ^ 2) := by funext x; ring
    rw [he, integral_const_mul]
    change (1 - a)⁻¹ * b < 1
    rw [← div_eq_inv_mul]
    exact (div_lt_one (sub_pos.mpr ha1)).mpr (by linarith)
  have hlimBoth := tendsto_tsum_annularFredholmTerm_of_dominated
    (fun n => featureGramKernel_measurable _ (hu n)) (hM q hq) (fun x => sq_nonneg ‖r x‖)
    (fun n => featureGramKernel_bound (hunorm n)) hBothI hBothSmall hGlim
  have hlimVoid := tendsto_tsum_annularFredholmTerm_of_dominated
    (fun n => featureGramKernel_measurable _ (hu n)) (hM (fun _ => 0) measurable_const)
    (fun x => sq_nonneg ‖r x‖) (fun n => featureGramKernel_bound (hunorm n))
    (hVoidEq.symm ▸ hVoid) hVoidSmall hGlim
  have hlimCut := tendsto_tsum_annularFredholmTerm_of_dominated
    (fun n => featureResolventKernel_measurable E _ (hu n)) hq
    (fun x => mul_nonneg hB (sq_nonneg ‖r x‖))
    (fun n => featureResolventKernel_bound hB (hBbound n) (hunorm n)) hCutI hCutSmall hLlim
  apply tendsto_nhds_unique hlimBoth
  exact (hlimVoid.mul hlimCut).congr' (Eventually.of_forall fun n => (hFu n).symm)

end
end JointMoments
