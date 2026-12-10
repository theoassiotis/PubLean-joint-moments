import Mathlib.Analysis.InnerProductSpace.GramMatrix
import JointMoments.FredholmInfiniteCompression
import JointMoments.HuaPickrellExteriorCompressionInputs

/-! The cut projection supplies the kernel in the generating functional
of the actual exterior-void restriction. The original Hua–Pickrell
kernel and its row realization are kept explicit in the transfer. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace Ring Topology

namespace JointMoments
noncomputable section

local notation "L²" => Lp ℝ 2 (volume : Measure ℝ)

/-- The Gram representative of the Hua–Pickrell cut projection at the
open interior of the void radius. -/
def huaPickrellCutKernel (R : ℝ) (P : L² →L[ℝ] L²) (r : ℝ → L²) : ℝ × ℝ → ℝ :=
  cutGramKernel {x : ℝ | |x| < R} (isOpen_lt continuous_abs continuous_const).measurableSet P r

theorem huaPickrellCutKernel_eq_zero (R : ℝ) (P : L² →L[ℝ] L²) (r : ℝ → L²)
    (z : ℝ × ℝ) (hz : ¬ (|z.1| < R ∧ |z.2| < R)) :
    huaPickrellCutKernel R P r z = 0 :=
  cutGramKernel_eq_zero _ _ P r z hz

theorem signedFredholmSeries_huaPickrellCutKernel_congr_mark (R : ℝ) (P : L² →L[ℝ] L²)
    (r : ℝ → L²) (q q' : ℝ → ℝ) (h : ∀ x, |x| < R → q x = q' x) :
    signedFredholmSeries (huaPickrellCutKernel R P r) q =
      signedFredholmSeries (huaPickrellCutKernel R P r) q' := by
  apply tsum_congr
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [annularFredholmTerm]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only
      by_cases hz : ∀ i, |z i| < R
      · rw [show (∏ i, q (z i)) = ∏ i, q' (z i) from
          Finset.prod_congr rfl (fun i _ => h (z i) (hz i))]
      · obtain ⟨i, hi⟩ := not_forall.mp hz
        have hd : (Matrix.of fun i j => huaPickrellCutKernel R P r (z i, z j)).det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero i (fun j =>
            huaPickrellCutKernel_eq_zero R P r _ (fun hj => hi hj.1))
        simp [hd]

theorem signedFredholmSeries_zero_mark (K : ℝ × ℝ → ℝ) :
    signedFredholmSeries K (fun _ => 0) = 1 := by
  unfold signedFredholmSeries
  rw [tsum_eq_single 0]
  · rfl
  rintro (_ | k) hk
  · exact (hk rfl).elim
  · simp [annularFredholmTerm]

theorem huaPickrellCutKernel_det_nonneg (R : ℝ) (P : L² →L[ℝ] L²) (r : ℝ → L²)
    (k : ℕ) (z : Row k) :
    0 ≤ (Matrix.of fun i j => huaPickrellCutKernel R P r (z i, z j)).det := by
  exact (Matrix.posSemidef_gram ℝ (fun i => cutRows {x : ℝ | |x| < R}
    (isOpen_lt continuous_abs continuous_const).measurableSet P r (z i))).det_nonneg

/-- A common diagonal envelope for the cut Gram kernels. Its multiplier
is the squared norm of the operator applied to every composed row. -/
theorem exists_huaPickrellCutKernel_diagonal_envelope (R : ℝ) (P : L² →L[ℝ] L²)
    (r : ℝ → L²) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x y : ℝ,
      |huaPickrellCutKernel R P r (x, y)| ≤
        Real.sqrt (c * ‖r x‖ ^ 2) * Real.sqrt (c * ‖r y‖ ^ 2) := by
  let A := {x : ℝ | |x| < R}
  let hA : MeasurableSet A := (isOpen_lt continuous_abs continuous_const).measurableSet
  let Q : L² →L[ℝ] L² := indicatorOnL2 A hA
  let T : L² →L[ℝ] L² := Q * (cutCompressionFactor P Q)⁻¹ʳ
  have hrow (x : ℝ) : ‖cutRows A hA P r x‖ ≤ ‖T‖ * ‖r x‖ := by
    by_cases hx : x ∈ A
    · simp only [cutRows, indicator_of_mem hx]
      change ‖T (r x)‖ ≤ _
      exact T.le_opNorm (r x)
    · simp only [cutRows, indicator_of_notMem hx, norm_zero]
      positivity
  refine ⟨‖T‖ ^ 2, sq_nonneg _, fun x y => ?_⟩
  rw [← mul_pow, ← mul_pow, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hrow x) (hrow y) (norm_nonneg _) (by positivity))

/-- The original integral kernel action is the same as the action by
pairing against its canonical L2 rows. -/
theorem huaPickrellKernelOperator_ae_inner {s : ℝ} (P : L² →L[ℝ] L²) (r : ℝ → L²)
    (hrow : ∀ x, r x =ᵐ[volume] fun y => huaPickrellKernel s x y)
    (hact : ∀ f : L², P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y) :
    ∀ f : L², P f =ᵐ[volume] fun x => ⟪r x, f⟫_ℝ := by
  intro f
  filter_upwards [hact f] with x hx
  rw [hx, L2.inner_def]
  exact integral_congr_ae ((hrow x).mono fun y hy => by
    change huaPickrellKernel s x y * f y = ⟪r x y, f y⟫_ℝ
    change r x y = huaPickrellKernel s x y at hy
    rw [RCLike.inner_apply, RCLike.conj_to_real, hy, mul_comm])

/-- Bufetov's void-conditioning factorization in the specific literal
series used by the Hua–Pickrell process. The denominator is the positive
void probability supplied by the original point law. -/
theorem IsHuaPickrellPointLaw.conditional_realMarkedProduct_eq_cutSeries
    {s R ε : ℝ} (hs : -(1 / 2 : ℝ) < s)
    {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (P : L² →L[ℝ] L²) (hP : IsStarProjection P) (r : ℝ → L²) (hr : StronglyMeasurable r)
    (hPr : ∀ x, P (r x) = r x)
    (hact : ∀ f : L², P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y)
    (hrow : ∀ x, r x =ᵐ[volume] fun y => huaPickrellKernel s x y)
    (hGram : ∀ x y, ⟪r x, r y⟫_ℝ = huaPickrellKernel s x y)
    (hε : 0 < ε) (hεR : ε ≤ R) (q : ℝ → ℝ) (hq : Measurable q) (M : ℝ)
    (hM : ∀ x, |q x| ≤ M)
    (hqs : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hI : Integrable (fun x => |exteriorVoidMark R q x| * huaPickrellKernel s x x))
    (hsmall : (∫ x, |exteriorVoidMark R q x| * huaPickrellKernel s x x) < 1) :
    (∫ C, C.realMarkedProduct ε hε q ∂(exteriorConditionalLaw μ R hpos).toMeasure) =
      signedFredholmSeries (huaPickrellCutKernel R P r) q := by
  let E := {x : ℝ | R < |x|}
  let A := {x : ℝ | |x| < R}
  have hE : MeasurableSet E := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hA : MeasurableSet A := (isOpen_lt continuous_abs continuous_const).measurableSet
  have hqE (x : ℝ) (hx : x ∈ E) : q x = 0 := hqs x (fun h => (not_lt_of_ge hx.le) h.2)
  have hD (x : ℝ) : ‖r x‖ ^ 2 = huaPickrellKernel s x x :=
    (real_inner_self_eq_norm_sq _).symm.trans (hGram x x)
  obtain ⟨hEI, hqI, hsum⟩ := huaPickrell_exteriorVoidMark_diagonal_split hs q hq hqE hI hsmall
  simp_rw [← hD] at hEI hqI hsum
  have hfactor := signedFredholmSeries_feature_compression E hE r hr q hq hqE hEI hqI hsum
  have hK : featureGramKernel r = fun z => huaPickrellKernel s z.1 z.2 :=
    funext fun z => hGram z.1 z.2
  have hC := featureExteriorCovariance_eq_compression R P hP r hr hEI
    (huaPickrellKernelOperator_ae_inner P r hrow hact)
  have hn := norm_huaPickrell_exteriorOperator_lt_one hs (hε.trans_le hεR) htrace P hact
  have hcut : signedFredholmSeries (featureResolventKernel E r) q =
      signedFredholmSeries (huaPickrellCutKernel R P r) q := by
    apply signedFredholmSeries_congr_kernel q
    intro x y hx hy
    have hxA : x ∈ A := by
      by_contra hxA
      exact hx (hqs x (fun h => hxA h.2))
    have hyA : y ∈ A := by
      by_contra hyA
      exact hy (hqs y (fun h => hyA h.2))
    have he := cutGramKernel_eq_inner_compression A hA P hP r hPr hn hxA hyA
    unfold featureResolventKernel
    change ⟪r x, (1 - featureExteriorCovariance {x : ℝ | R < |x|} r)⁻¹ʳ (r y)⟫_ℝ = _
    rw [hC]
    exact he.symm
  rw [hK, hcut, finiteExteriorMark_strictExterior_eq_exteriorVoidMark,
    finiteExteriorMark_strictExterior_eq_exteriorVoidMark] at hfactor
  have hratio := hμ.conditional_realMarkedProduct_eq_fredholmRatio hs hpos htrace ε hε hεR
    q hq M hM (fun x hx => hqs x (fun he => hx he.1)) hI hsmall
  have hden : signedFredholmSeries (fun z => huaPickrellKernel s z.1 z.2)
      (exteriorVoidMark R 0) ≠ 0 := by
    unfold signedFredholmSeries
    rw [← hμ.exteriorVoid_probability_eq_fredholmSeries hs (hε.trans_le hεR) htrace]
    exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).ne'
  rw [hratio]
  change signedFredholmSeries _ _ / signedFredholmSeries _ _ = _
  exact (div_eq_iff hden).mpr (hfactor.trans (mul_comm _ _))

end
end JointMoments
