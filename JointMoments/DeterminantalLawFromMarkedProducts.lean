import JointMoments.FredholmDominatedLimit
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Recovering factorial coefficients from small signed marked-product
identities. The coefficient-recovery lemmas here are conditional bridges;
they do not assert the conditioned-kernel identity of Bufetov, Proposition 2.7. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace JointMoments
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Generic uniqueness of scalar power series, with absolute convergence
at a common positive radius and equality near zero explicitly supplied. -/
theorem real_powerSeries_coeff_unique (a b : ℕ → ℝ) (r : ℝ≥0) (hr : 0 < r)
    (ha : Summable (fun k => ‖a k‖ * (r : ℝ) ^ k))
    (hb : Summable (fun k => ‖b k‖ * (r : ℝ) ^ k))
    (heq : ∀ᶠ t : ℝ in 𝓝 0, (∑' k, a k * t ^ k) = ∑' k, b k * t ^ k) :
    a = b := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  let q := FormalMultilinearSeries.ofScalars ℝ b
  have hp : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable (by
    simpa only [p, FormalMultilinearSeries.ofScalars_norm] using ha)
  have hq : (r : ℝ≥0∞) ≤ q.radius := q.le_radius_of_summable (by
    simpa only [q, FormalMultilinearSeries.ofScalars_norm] using hb)
  have hp' := p.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hr).trans_le hp)
  have hq' := q.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hr).trans_le hq)
  have he : p.sum =ᶠ[𝓝 0] q.sum := by
    change FormalMultilinearSeries.ofScalarsSum a =ᶠ[𝓝 0]
      (FormalMultilinearSeries.ofScalarsSum b : ℝ → ℝ)
    filter_upwards [heq] with t ht
    simpa only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using ht
  exact (FormalMultilinearSeries.ofScalars_series_eq_iff ℝ a b).mp
    (hp'.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hq'.hasFPowerSeriesAt he)

theorem Configuration.factorialMarkTerm_mul (C : Configuration) (ε : ℝ) (hε : 0 < ε)
    (q : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    C.factorialMarkTerm ε hε (fun x => t * q x) k =
      t ^ k * C.factorialMarkTerm ε hε q k := by
  classical
  unfold Configuration.factorialMarkTerm Configuration.factorialStatistic
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum]
  ring

theorem annularFredholmTerm_mul (K : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    annularFredholmTerm K (fun x => t * q x) k = t ^ k * annularFredholmTerm K q k := by
  cases k with
  | zero => simp [annularFredholmTerm]
  | succ k =>
    simp only [annularFredholmTerm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_assoc]
    rw [integral_const_mul]
    ring

private theorem enorm_factorialMarkTerm_le' (C : Configuration) (ε : ℝ) (hε : 0 < ε)
    (q : ℝ → ℝ) (k : ℕ) :
    ‖C.factorialMarkTerm ε hε q k‖ₑ ≤ (k.factorial : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, |q (z i)|)) := by
  have hcast : 0 < (k.factorial : ℝ) := by positivity
  rw [← ofReal_norm, Real.norm_eq_abs, Configuration.factorialMarkTerm, abs_mul,
    abs_of_pos (inv_pos.mpr hcast), ENNReal.ofReal_mul (inv_nonneg.mpr hcast.le),
    ENNReal.ofReal_inv_of_pos hcast, ENNReal.ofReal_natCast]
  apply mul_le_mul' le_rfl (ENNReal.ofReal_mono ?_)
  classical
  let S := (Fintype.piFinset (fun _ : Fin k => C.tail ε hε)).filter Function.Injective
  change |∑ z ∈ S, ∏ i, q (z i)| ≤ ∑ z ∈ S, ∏ i, |q (z i)|
  simpa only [Finset.abs_prod] using
    Finset.abs_sum_le_sum_abs (fun z : Row k => ∏ i, q (z i)) S

/-- Absolute marked-product integrability controls the entire integrated
factorial coefficient series, without assuming any determinantal law. -/
theorem factorialMarkTerm_enorm_summable (ν : Measure Configuration)
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q)
    (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |q x|) ∂ν) < ∞) :
    (∑' k, ∫⁻ C, ‖C.factorialMarkTerm ε hε q k‖ₑ ∂ν) < ∞ := by
  let G (k : ℕ) (C : Configuration) := (k.factorial : ℝ≥0∞)⁻¹ *
    ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, |q (z i)|))
  have hqa : Measurable (fun x => |q x|) := continuous_abs.measurable.comp hq
  have hsa : ∀ x, ¬ (ε < |x| ∧ |x| < R) → |q x| = 0 := fun x hx => by simp [hsupp x hx]
  have hGm (k : ℕ) : Measurable (G k) := measurable_const.mul
    (Configuration.measurable_factorialStatistic k ε R hε _ (measurable_productTest hqa k)
      (support_productTest hsa k)).ennreal_ofReal
  refine (ENNReal.tsum_le_tsum (fun k => lintegral_mono fun C =>
    enorm_factorialMarkTerm_le' C ε hε q k)).trans_lt ?_
  change (∑' k, ∫⁻ C, G k C ∂ν) < ∞
  rw [← lintegral_tsum (fun k => (hGm k).aemeasurable)]
  simpa only [Configuration.markedProduct_eq_tsum_factorial _ ε hε _ (fun x => abs_nonneg (q x))]
    using hfinite

/-- The genuine marked expectation has its integrated factorial expansion
under the absolute-product bound; no correlation identity is used. -/
theorem integral_realMarkedProduct_eq_integrated_factorial (ν : Measure Configuration)
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q)
    (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |q x|) ∂ν) < ∞) :
    (∫ C, C.realMarkedProduct ε hε q ∂ν) =
      ∑' k, ∫ C, C.factorialMarkTerm ε hε q k ∂ν := by
  simp_rw [Configuration.realMarkedProduct_eq_tsum_factorial]
  exact integral_tsum (fun k => (measurable_const.mul
    (Configuration.measurable_factorialStatistic k ε R hε _ (measurable_productTest hq k)
      (support_productTest hsupp k))).aestronglyMeasurable)
    (factorialMarkTerm_enorm_summable ν ε R hε q hq hsupp hfinite).ne

theorem integrable_factorialMarkTerm_of_absoluteProduct (ν : Measure Configuration)
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q)
    (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |q x|) ∂ν) < ∞) (k : ℕ) :
    Integrable (fun C => C.factorialMarkTerm ε hε q k) ν := by
  refine ⟨(measurable_const.mul
    (Configuration.measurable_factorialStatistic k ε R hε _ (measurable_productTest hq k)
      (support_productTest hsupp k))).aestronglyMeasurable, ?_⟩
  apply hasFiniteIntegral_iff_enorm.mpr
  exact (ENNReal.le_tsum k).trans_lt
    (factorialMarkTerm_enorm_summable ν ε R hε q hq hsupp hfinite)

theorem summable_norm_integrated_factorialMarkTerm (ν : Measure Configuration)
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q)
    (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |q x|) ∂ν) < ∞) :
    Summable (fun k => ‖∫ C, C.factorialMarkTerm ε hε q k ∂ν‖) := by
  have hnorm := ENNReal.summable_toReal
    (factorialMarkTerm_enorm_summable ν ε R hε q hq hsupp hfinite).ne
  have hi (k : ℕ) := integrable_factorialMarkTerm_of_absoluteProduct ν ε R hε q hq hsupp hfinite k
  have hn : Summable (fun k => ∫ C, ‖C.factorialMarkTerm ε hε q k‖ ∂ν) := by
    simpa only [← integral_norm_eq_lintegral_enorm (hi _).aestronglyMeasurable] using hnorm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_integral_le_integral_norm _) hn

private theorem absoluteProduct_scaled_le (C : Configuration) (ε : ℝ) (hε : 0 < ε)
    (q : ℝ → ℝ) (t : ℝ) (ht : |t| ≤ 1) :
    C.markedProduct ε hε (fun x => |t * q x|) ≤ C.markedProduct ε hε (fun x => |q x|) := by
  unfold Configuration.markedProduct
  apply Finset.prod_le_prod
  intro x _
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  change |t * q x| ≤ |q x|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ht

/-- Coefficient recovery for one mark: equality of the genuine small signed
marked expectations and an absolutely convergent determinant series gives
every repeated-product factorial identity. Rectangle polarization and the
extension to arbitrary tuple tests are separate steps. -/
theorem factorialMarkTerm_integral_eq_of_small_marked_identity
    (ν : Measure Configuration) (K : ℝ × ℝ → ℝ)
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q)
    (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |q x|) ∂ν) < ∞)
    (hkernel : Summable (fun k => ‖annularFredholmTerm K q k‖))
    (heq : ∀ᶠ t : ℝ in 𝓝 0,
      (∫ C, C.realMarkedProduct ε hε (fun x => t * q x) ∂ν) =
        ∑' k, annularFredholmTerm K (fun x => t * q x) k) (k : ℕ) :
    (∫ C, C.factorialMarkTerm ε hε q k ∂ν) = annularFredholmTerm K q k := by
  have ha := summable_norm_integrated_factorialMarkTerm ν ε R hε q hq hsupp hfinite
  have heq' : ∀ᶠ t : ℝ in 𝓝 0,
      (∑' j, (∫ C, C.factorialMarkTerm ε hε q j ∂ν) * t ^ j) =
        ∑' j, annularFredholmTerm K q j * t ^ j := by
    filter_upwards [heq, Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht hball
    have ht' : |t| ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hball)
    have hqs : ∀ x, ¬ (ε < |x| ∧ |x| < R) → t * q x = 0 := fun x hx => by rw [hsupp x hx, mul_zero]
    have hfi : (∫⁻ C, C.markedProduct ε hε (fun x => |t * q x|) ∂ν) < ∞ :=
      (lintegral_mono fun C => absoluteProduct_scaled_le C ε hε q t ht').trans_lt hfinite
    rw [integral_realMarkedProduct_eq_integrated_factorial ν ε R hε (fun x => t * q x)
      (measurable_const.mul hq) hqs hfi] at ht
    simp_rw [Configuration.factorialMarkTerm_mul, integral_const_mul,
      annularFredholmTerm_mul] at ht
    simpa only [mul_comm] using ht
  exact congrFun (real_powerSeries_coeff_unique _ _ 1 zero_lt_one
    (by simpa using ha)
    (by simpa using hkernel) heq') k

/-- The factorial moment of an actual repeated one-variable product is
recovered from the small marked identity. The order and the `k!` convention
agree exactly with `IsAnnularDeterminantalLaw`. -/
theorem factorial_product_integral_eq_of_small_marked_identity
    (ν : Measure Configuration) (K : ℝ × ℝ → ℝ)
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q)
    (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |q x|) ∂ν) < ∞)
    (hkernel : Summable (fun k => ‖annularFredholmTerm K q k‖))
    (heq : ∀ᶠ t : ℝ in 𝓝 0,
      (∫ C, C.realMarkedProduct ε hε (fun x => t * q x) ∂ν) =
        ∑' k, annularFredholmTerm K (fun x => t * q x) k)
    (k : ℕ) (hk : 0 < k) :
    Integrable (fun C => C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) ν ∧
      (∫ C, C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)) ∂ν) =
        ∫ z : Row k, (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det := by
  have hi := integrable_factorialMarkTerm_of_absoluteProduct ν ε R hε q hq hsupp hfinite k
  have he := factorialMarkTerm_integral_eq_of_small_marked_identity ν K ε R hε q hq hsupp hfinite hkernel heq k
  have hfac : (k.factorial : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hfac) _).mp hi, ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    simp only [Configuration.factorialMarkTerm, annularFredholmTerm, integral_const_mul] at he
    exact mul_left_cancel₀ hfac he

/-- A concrete measurable Gram envelope supplies determinant-rank
integrability and the summability needed in coefficient recovery. All
remaining assumptions concern the actual marked expectation, rather than
the sought correlation identity. -/
theorem factorial_product_integral_eq_of_gram_bound
    (ν : Measure Configuration) (K : ℝ × ℝ → ℝ) (d : ℝ → ℝ)
    (hK : Measurable K) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ x y, |K (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q)
    (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hI : Integrable (fun x => |q x| * d x)) (hsmall : (∫ x, |q x| * d x) < 1)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |q x|) ∂ν) < ∞)
    (heq : ∀ᶠ t : ℝ in 𝓝 0,
      (∫ C, C.realMarkedProduct ε hε (fun x => t * q x) ∂ν) =
        ∑' k, annularFredholmTerm K (fun x => t * q x) k)
    (k : ℕ) (hk : 0 < k) :
    Integrable (fun C => C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) ν ∧
      Integrable (fun z : Row k => (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det) ∧
      (∫ C, C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)) ∂ν) =
        ∫ z : Row k, (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det := by
  obtain ⟨hi, he⟩ := factorial_product_integral_eq_of_small_marked_identity ν K ε R hε q hq hsupp hfinite
    (summable_norm_annularFredholmTerm_of_diagonal_integral_lt_one hK hq hd hbound hI hsmall) heq k hk
  exact ⟨hi, integrable_fredholmRankIntegrand hK hq hd hbound hI k, he⟩

/-- An arbitrary mark may be reduced to a sufficiently small positive
multiple. Thus the desired factorial identity itself has no smallness
restriction on its test function. -/
theorem factorial_product_integral_eq_of_scaled_gram_bound
    (ν : Measure Configuration) (K : ℝ × ℝ → ℝ) (d : ℝ → ℝ)
    (hK : Measurable K) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ x y, |K (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q)
    (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hI : Integrable (fun x => |q x| * d x))
    (r : ℝ) (hr : 0 < r) (hsmall : r * (∫ x, |q x| * d x) < 1)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |r * q x|) ∂ν) < ∞)
    (heq : ∀ᶠ t : ℝ in 𝓝 0,
      (∫ C, C.realMarkedProduct ε hε (fun x => t * q x) ∂ν) =
        ∑' k, annularFredholmTerm K (fun x => t * q x) k)
    (k : ℕ) (hk : 0 < k) :
    Integrable (fun C => C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) ν ∧
      Integrable (fun z : Row k => (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det) ∧
      (∫ C, C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)) ∂ν) =
        ∫ z : Row k, (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det := by
  let p := fun x => r * q x
  have hp : Measurable p := measurable_const.mul hq
  have hps : ∀ x, ¬ (ε < |x| ∧ |x| < R) → p x = 0 := fun x hx => by simp [p, hsupp x hx]
  have hD : (fun x => |p x| * d x) = fun x => r * (|q x| * d x) := by
    funext x
    simp only [p, abs_mul, abs_of_pos hr, mul_assoc]
  have hpI : Integrable (fun x => |p x| * d x) := by rw [hD]; exact hI.const_mul r
  have hpSmall : (∫ x, |p x| * d x) < 1 := by rw [hD, integral_const_mul]; exact hsmall
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_mul] using (continuous_id.mul_const r).tendsto (0 : ℝ)
  have hpEq : ∀ᶠ t : ℝ in 𝓝 0,
      (∫ C, C.realMarkedProduct ε hε (fun x => t * p x) ∂ν) =
        ∑' j, annularFredholmTerm K (fun x => t * p x) j := by
    filter_upwards [htr.eventually heq] with t ht
    simpa only [p, mul_assoc] using ht
  obtain ⟨hi, _, he⟩ := factorial_product_integral_eq_of_gram_bound ν K d hK hd hbound ε R hε
    p hp hps hpI hpSmall hfinite hpEq k hk
  have hstat (C : Configuration) : C.factorialStatistic k ε hε (fun z => ∏ i, p (z i)) =
      r ^ k * C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)) := by
    classical
    unfold Configuration.factorialStatistic
    simp only [p, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
  have hden (z : Row k) : (∏ i, p (z i)) * (Matrix.of fun i j => K (z i, z j)).det =
      r ^ k * ((∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det) := by
    simp only [p, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  have hrk : r ^ k ≠ 0 := pow_ne_zero _ hr.ne'
  simp_rw [hstat] at hi he
  simp_rw [hden, integral_const_mul] at he
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hrk) _).mp hi,
    integrable_fredholmRankIntegrand hK hq hd hbound hI k, mul_left_cancel₀ hrk he⟩

/-- Bounded renormalization of the actual exterior restriction transfers
the absolute marked-product bound from the original law. -/
theorem exteriorConditionalLaw_absoluteMarkedProduct_lt_top
    (μ : ProbabilityMeasure Configuration) (R : ℝ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (ε : ℝ) (hε : 0 < ε) (q : ℝ → ℝ)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |q x|) ∂μ.toMeasure) < ∞) :
    (∫⁻ C, C.markedProduct ε hε (fun x => |q x|) ∂(exteriorConditionalLaw μ R hpos).toMeasure) < ∞ := by
  exact (lintegral_exteriorConditionalLaw_le μ R hpos _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) hfinite)

/-- The actual exterior conditional point law satisfies every repeated
annular product correlation once its proposed small signed generating
identity and the concrete Gram bound are supplied. Absolute integrability
is imported from the original probability by bounded restriction. -/
theorem exteriorConditionalLaw_factorial_product_of_small_marked_identity
    (μ : ProbabilityMeasure Configuration) (R₀ : ℝ)
    (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R₀))
    (K : ℝ × ℝ → ℝ) (d : ℝ → ℝ) (hK : Measurable K) (hd : ∀ x, 0 ≤ d x)
    (hbound : ∀ x y, |K (x, y)| ≤ Real.sqrt (d x) * Real.sqrt (d y))
    (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : Measurable q)
    (hsupp : ∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0)
    (hI : Integrable (fun x => |q x| * d x))
    (r : ℝ) (hr : 0 < r) (hsmall : r * (∫ x, |q x| * d x) < 1)
    (hfinite : (∫⁻ C, C.markedProduct ε hε (fun x => |r * q x|) ∂μ.toMeasure) < ∞)
    (heq : ∀ᶠ t : ℝ in 𝓝 0,
      (∫ C, C.realMarkedProduct ε hε (fun x => t * q x)
        ∂(exteriorConditionalLaw μ R₀ hpos).toMeasure) =
          ∑' k, annularFredholmTerm K (fun x => t * q x) k)
    (k : ℕ) (hk : 0 < k) :
    let ν := (exteriorConditionalLaw μ R₀ hpos).toMeasure
    Integrable (fun C => C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) ν ∧
      Integrable (fun z : Row k => (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det) ∧
      (∫ C, C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)) ∂ν) =
        ∫ z : Row k, (∏ i, q (z i)) * (Matrix.of fun i j => K (z i, z j)).det :=
  factorial_product_integral_eq_of_scaled_gram_bound _ K d hK hd hbound ε R hε q hq hsupp hI
    r hr hsmall (exteriorConditionalLaw_absoluteMarkedProduct_lt_top μ R₀ hpos ε hε _ hfinite) heq k hk

private theorem sum_superset_sign {α : Type*} [DecidableEq α] (U A : Finset α) (hAU : A ⊆ U) :
    (∑ S ∈ U.powerset, if A ⊆ S then (-1 : ℝ) ^ S.card else 0) =
      if A = U then (-1 : ℝ) ^ U.card else 0 := by
  induction U using Finset.induction_on generalizing A with
  | empty =>
    have hA : A = ∅ := Finset.subset_empty.mp hAU
    subst A
    simp
  | @insert a U ha ih =>
    rw [Finset.sum_powerset_insert ha]
    by_cases haA : a ∈ A
    · have hzero : (∑ S ∈ U.powerset, if A ⊆ S then (-1 : ℝ) ^ S.card else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hnot : ¬ A ⊆ S := fun h => ha ((Finset.mem_powerset.mp hS) (h haA))
        simp [hnot]
      have hsecond : (∑ S ∈ U.powerset, if A ⊆ insert a S then (-1 : ℝ) ^ (insert a S).card else 0) =
          -(∑ S ∈ U.powerset, if A.erase a ⊆ S then (-1 : ℝ) ^ S.card else 0) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro S hS
        have haS : a ∉ S := fun h => ha ((Finset.mem_powerset.mp hS) h)
        simp [Finset.subset_insert_iff, Finset.card_insert_of_notMem haS, pow_succ]
        split_ifs <;> ring
      rw [hzero, hsecond, zero_add, ih (A.erase a) (Finset.subset_insert_iff.mp hAU)]
      have hiff : A.erase a = U ↔ A = insert a U := by
        constructor
        · intro h
          rw [← h, Finset.insert_erase haA]
        · intro h
          rw [h, Finset.erase_insert ha]
      simp only [hiff, Finset.card_insert_of_notMem ha, pow_succ]
      split_ifs <;> ring
    · have hsub : A ⊆ U := by
        intro x hx
        rcases Finset.mem_insert.mp (hAU hx) with he | he
        · exact False.elim (haA (he ▸ hx))
        · exact he
      have hsecond : (∑ S ∈ U.powerset, if A ⊆ insert a S then (-1 : ℝ) ^ (insert a S).card else 0) =
          -(∑ S ∈ U.powerset, if A ⊆ S then (-1 : ℝ) ^ S.card else 0) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro S hS
        have haS : a ∉ S := fun h => ha ((Finset.mem_powerset.mp hS) h)
        simp [Finset.subset_insert_iff_of_notMem haA, Finset.card_insert_of_notMem haS, pow_succ]
        split_ifs <;> ring
      rw [hsecond, add_neg_cancel]
      have hne : A ≠ insert a U := fun h => haA (h ▸ Finset.mem_insert_self a U)
      simp [hne]

/-- Ryser's finite polarization identity. It expresses the symmetrized
rectangular product using only repeated products of nonnegative sums when
the supplied entries are nonnegative. -/
theorem product_polarization {k : ℕ} (a : Fin k → Fin k → ℝ) :
    (∑ S : Finset (Fin k), (-1 : ℝ) ^ (k + S.card) * ∏ i, ∑ j ∈ S, a i j) =
      ∑ σ : Equiv.Perm (Fin k), ∏ i, a i (σ i) := by
  classical
  have hexp (S : Finset (Fin k)) : (∏ i, ∑ j ∈ S, a i j) =
      ∑ g : Fin k → Fin k, if ∀ i, g i ∈ S then ∏ i, a i (g i) else 0 := by
    calc
      _ = ∏ i, ∑ j : Fin k, if j ∈ S then a i j else 0 := by simp
      _ = ∑ g : Fin k → Fin k, ∏ i, if g i ∈ S then a i (g i) else 0 := Fintype.prod_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases hg : ∀ i, g i ∈ S
        · simp [hg]
        · rw [ite_eq_right hg]
          obtain ⟨i, hi⟩ := not_forall.mp hg
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (g : Fin k → Fin k) :
      (∑ S : Finset (Fin k), (-1 : ℝ) ^ (k + S.card) *
        (if ∀ i, g i ∈ S then ∏ i, a i (g i) else 0)) =
        if Function.Bijective g then ∏ i, a i (g i) else 0 := by
    let A := Finset.univ.image g
    have hmem (S : Finset (Fin k)) : (∀ i, g i ∈ S) ↔ A ⊆ S := by simp [A, Finset.image_subset_iff]
    simp_rw [hmem, pow_add, mul_ite, mul_zero]
    have he : (∑ S : Finset (Fin k),
        (if A ⊆ S then (-1 : ℝ) ^ k * (-1 : ℝ) ^ S.card * ∏ i, a i (g i) else 0)) =
        (-1 : ℝ) ^ k * (∑ S : Finset (Fin k), if A ⊆ S then (-1 : ℝ) ^ S.card else 0) * ∏ i, a i (g i) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
    rw [he]
    have hs := sum_superset_sign (Finset.univ : Finset (Fin k)) A (Finset.subset_univ _)
    simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hs
    rw [hs]
    have hbij : A = Finset.univ ↔ Function.Bijective g := by
      rw [Fintype.bijective_iff_surjective_and_card]
      simp [A, Finset.ext_iff, Function.Surjective]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    simp only [hbij]
    split_ifs <;> simp [hsign]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun g h => Equiv.ofBijective g (Finset.mem_filter.mp h).2)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
    (fun σ _ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, Equiv.coe_fn_injective rfl⟩)
    (fun _ _ => rfl)

/-- Measure-level polarization before using symmetry. Only nonnegative
one-variable diagonal products are needed to recover the symmetrized
mixed product. This is the rectangular-test step of coefficient recovery. -/
theorem integral_symmetrized_product_eq_of_diagonal_products
    {k : ℕ} (α β : Measure (Row k)) (ε R : ℝ)
    (hdiag : ∀ q : ℝ → ℝ, Measurable q → (∀ x, 0 ≤ q x) →
      (∃ M : ℝ, ∀ x, q x ≤ M) →
      (∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0) →
      Integrable (fun z : Row k => ∏ i, q (z i)) α ∧
        Integrable (fun z : Row k => ∏ i, q (z i)) β ∧
        (∫ z : Row k, ∏ i, q (z i) ∂α) = ∫ z : Row k, ∏ i, q (z i) ∂β)
    (f : Fin k → ℝ → ℝ) (hf : ∀ j, Measurable (f j))
    (hf0 : ∀ j x, 0 ≤ f j x) (M : Fin k → ℝ) (hM : ∀ j x, f j x ≤ M j)
    (hfs : ∀ j x, ¬ (ε < |x| ∧ |x| < R) → f j x = 0) :
    Integrable (fun z : Row k => ∑ σ : Equiv.Perm (Fin k), ∏ i, f (σ i) (z i)) α ∧
      Integrable (fun z : Row k => ∑ σ : Equiv.Perm (Fin k), ∏ i, f (σ i) (z i)) β ∧
      (∫ z : Row k, ∑ σ : Equiv.Perm (Fin k), ∏ i, f (σ i) (z i) ∂α) =
        ∫ z : Row k, ∑ σ : Equiv.Perm (Fin k), ∏ i, f (σ i) (z i) ∂β := by
  classical
  let q (S : Finset (Fin k)) (x : ℝ) := ∑ j ∈ S, f j x
  have hq (S : Finset (Fin k)) := hdiag (q S)
    (Finset.measurable_fun_sum _ (fun j _ => hf j))
    (fun x => Finset.sum_nonneg fun j _ => hf0 j x)
    ⟨∑ j ∈ S, M j, fun x => Finset.sum_le_sum fun j _ => hM j x⟩
    (fun x hx => Finset.sum_eq_zero fun j _ => hfs j x hx)
  let F (S : Finset (Fin k)) (z : Row k) := (-1 : ℝ) ^ (k + S.card) * ∏ i, q S (z i)
  have hFa (S : Finset (Fin k)) : Integrable (F S) α := (hq S).1.const_mul _
  have hFb (S : Finset (Fin k)) : Integrable (F S) β := (hq S).2.1.const_mul _
  have hrepr : (fun z : Row k => ∑ σ : Equiv.Perm (Fin k), ∏ i, f (σ i) (z i)) =
      fun z => ∑ S : Finset (Fin k), F S z := by
    funext z
    exact (product_polarization (fun i j => f j (z i))).symm
  rw [hrepr]
  refine ⟨integrable_finsetSum _ (fun S _ => hFa S),
    integrable_finsetSum _ (fun S _ => hFb S), ?_⟩
  rw [integral_finsetSum _ (fun S _ => hFa S), integral_finsetSum _ (fun S _ => hFb S)]
  apply Finset.sum_congr rfl
  intro S _
  change (∫ z : Row k, (-1 : ℝ) ^ (k + S.card) * (∏ i, q S (z i)) ∂α) = _
  rw [integral_const_mul, integral_const_mul, (hq S).2.2]

/-- Coordinate symmetry removes the permutation sum in the polarization
identity. This gives integrable mixed rectangular products from the
nonnegative diagonal-product specification. -/
theorem integral_product_eq_of_symmetric_diagonal_products
    {k : ℕ} (α β : Measure (Row k)) (ε R : ℝ)
    (hα : ∀ σ : Equiv.Perm (Fin k), MeasurePreserving (fun z : Row k => fun i => z (σ i)) α α)
    (hβ : ∀ σ : Equiv.Perm (Fin k), MeasurePreserving (fun z : Row k => fun i => z (σ i)) β β)
    (hdiag : ∀ q : ℝ → ℝ, Measurable q → (∀ x, 0 ≤ q x) →
      (∃ M : ℝ, ∀ x, q x ≤ M) →
      (∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0) →
      Integrable (fun z : Row k => ∏ i, q (z i)) α ∧
        Integrable (fun z : Row k => ∏ i, q (z i)) β ∧
        (∫ z : Row k, ∏ i, q (z i) ∂α) = ∫ z : Row k, ∏ i, q (z i) ∂β)
    (f : Fin k → ℝ → ℝ) (hf : ∀ j, Measurable (f j))
    (hf0 : ∀ j x, 0 ≤ f j x) (M : Fin k → ℝ) (hM : ∀ j x, f j x ≤ M j)
    (hfs : ∀ j x, ¬ (ε < |x| ∧ |x| < R) → f j x = 0) :
    Integrable (fun z : Row k => ∏ i, f i (z i)) α ∧
      Integrable (fun z : Row k => ∏ i, f i (z i)) β ∧
      (∫ z : Row k, ∏ i, f i (z i) ∂α) = ∫ z : Row k, ∏ i, f i (z i) ∂β := by
  classical
  obtain ⟨hsa, hsb, hse⟩ := integral_symmetrized_product_eq_of_diagonal_products
    α β ε R hdiag f hf hf0 M hM hfs
  let F (z : Row k) := ∏ i, f i (z i)
  have hm : Measurable F := Finset.measurable_fun_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
  have hb (z : Row k) : ‖F z‖ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, f (σ i) (z i) := by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hf0 i (z i))]
    exact Finset.single_le_sum (fun σ _ => Finset.prod_nonneg fun i _ => hf0 (σ i) (z i))
      (Finset.mem_univ (Equiv.refl (Fin k)))
  have hia : Integrable F α := hsa.mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  have hib : Integrable F β := hsb.mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  have hperm (σ : Equiv.Perm (Fin k)) (z : Row k) :
      (∏ i, f (σ i) (z i)) = F (fun i => z (σ.symm i)) := by
    unfold F
    rw [← Equiv.prod_comp (σ : Fin k ≃ Fin k) (fun i => f i (z (σ.symm i)))]
    simp
  have hcollapse (ν : Measure (Row k))
      (hν : ∀ σ : Equiv.Perm (Fin k), MeasurePreserving (fun z : Row k => fun i => z (σ i)) ν ν)
      (hi : Integrable F ν) :
      (∫ z : Row k, ∑ σ : Equiv.Perm (Fin k), ∏ i, f (σ i) (z i) ∂ν) =
        (k.factorial : ℝ) * ∫ z, F z ∂ν := by
    let e (σ : Equiv.Perm (Fin k)) : Row k ≃ᵐ Row k :=
      { toFun := fun z i => z (σ i)
        invFun := fun z i => z (σ.symm i)
        left_inv := fun z => funext fun i => by simp
        right_inv := fun z => funext fun i => by simp
        measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
        measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (σ.symm i) }
    have hνe (σ : Equiv.Perm (Fin k)) :
        MeasurePreserving (e σ) ν ν := hν σ
    have hpint (σ : Equiv.Perm (Fin k)) :
        Integrable (fun z : Row k => F (fun i => z (σ.symm i))) ν :=
      ((hνe σ.symm).integrable_comp_emb
        (e σ.symm).measurableEmbedding).mpr hi
    have hpeq (σ : Equiv.Perm (Fin k)) :
        (∫ z : Row k, F (fun i => z (σ.symm i)) ∂ν) = ∫ z, F z ∂ν :=
      (hνe σ.symm).integral_comp' F
    simp_rw [hperm]
    rw [integral_finsetSum _ (fun σ _ => hpint σ)]
    simp_rw [hpeq]
    simp [Fintype.card_perm, nsmul_eq_mul]
  rw [hcollapse α hα hia, hcollapse β hβ hib] at hse
  exact ⟨hia, hib, mul_left_cancel₀ (by positivity : (k.factorial : ℝ) ≠ 0) hse⟩

end
end JointMoments
