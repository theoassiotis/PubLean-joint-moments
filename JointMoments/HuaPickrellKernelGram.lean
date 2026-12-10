import JointMoments.HuaPickrellRankOneProjection
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Hilbert-space row features for the original Hua–Pickrell kernel on the
full parameter range. The negative range uses Qiu's rank-one shift and the
shift-vector orthogonality extracted from the operator construction. -/

open Filter MeasureTheory InnerProductSpace
open scoped InnerProductSpace Topology

namespace JointMoments
noncomputable section

local notation "RealL2" => Lp ℝ 2 (volume : Measure ℝ)
local instance : MeasurableSpace RealL2 := borel RealL2
local instance : BorelSpace RealL2 := ⟨rfl⟩
local instance : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

private theorem measurable_huaPickrellShiftVector_row (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    Measurable (huaPickrellShiftVector s) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  let c := (2 : ℝ) ^ (2 * s + 1 / 2) * Real.Gamma (s + 3 / 2)
  have hc : c ≠ 0 := (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by linarith : 0 < s + 3 / 2))).ne'
  have he : (fun z => ISDE.huaPickrellBesselY2 s z / c) = huaPickrellShiftVector s := by
    funext z
    unfold ISDE.huaPickrellBesselY2 huaPickrellShiftVector
    rw [div_eq_iff hc]
    unfold c
    ring
  rw [← he]
  exact ((ISDE.contDiffAt_huaPickrellBesselY2 s hx).continuousAt.div_const c).continuousWithinAt

private theorem continuousAt_huaPickrellShiftVector_row (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (huaPickrellShiftVector s) x := by
  let c := (2 : ℝ) ^ (2 * s + 1 / 2) * Real.Gamma (s + 3 / 2)
  have hc : c ≠ 0 := (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by linarith : 0 < s + 3 / 2))).ne'
  have he : (fun z => ISDE.huaPickrellBesselY2 s z / c) = huaPickrellShiftVector s := by
    funext z
    unfold ISDE.huaPickrellBesselY2 huaPickrellShiftVector
    rw [div_eq_iff hc]
    unfold c
    ring
  rw [← he]
  exact (ISDE.contDiffAt_huaPickrellBesselY2 s hx).continuousAt.div_const c

private theorem memLp_normalizedShiftVector (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    MemLp (fun x => Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    ((measurable_huaPickrellShiftVector_row s hs).const_mul _).aestronglyMeasurable).mpr
  simpa only [mul_pow] using (integrable_huaPickrellShiftVector_sq s hs).const_mul _

def huaPickrellKernelRowL2 (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (x : ℝ) : RealL2 :=
  if hx : x = 0 then 0 else
    (memLp_huaPickrellKernel_row s hs hx).toLp (huaPickrellKernel s x)

theorem huaPickrellKernelRowL2_apply_ae (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (x : ℝ) :
    (huaPickrellKernelRowL2 s hs x : ℝ → ℝ) =ᵐ[volume] huaPickrellKernel s x := by
  by_cases hx : x = 0
  · subst x
    simp only [huaPickrellKernelRowL2]
    filter_upwards [] with y
    simp [huaPickrellKernel_zero_left]
  · simp [huaPickrellKernelRowL2, hx, MemLp.coeFn_toLp]

def huaPickrellNormalizedShiftL2 (s : ℝ) (hs : -(1 / 2 : ℝ) < s) : RealL2 :=
  (memLp_normalizedShiftVector s hs).toLp _

theorem huaPickrellNormalizedShiftL2_apply_ae (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    (huaPickrellNormalizedShiftL2 s hs : ℝ → ℝ) =ᵐ[volume]
      fun x => Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x :=
  MemLp.coeFn_toLp (memLp_normalizedShiftVector s hs)

theorem huaPickrellNormalizedShiftL2_norm (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ‖huaPickrellNormalizedShiftL2 s hs‖ = 1 := by
  let u := huaPickrellNormalizedShiftL2 s hs
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      ← integral_normalized_huaPickrellShiftVector_sq s hs]
    apply integral_congr_ae
    filter_upwards [huaPickrellNormalizedShiftL2_apply_ae s hs] with x hx
    change u x = _ at hx
    rw [RCLike.inner_apply, hx, RCLike.conj_to_real, pow_two]
  nlinarith [norm_nonneg u]

/-- The reproducing identity is the row Gram identity in the nonnegative
parameter range. -/
theorem huaPickrellKernelRowL2_inner_eq_of_nonneg (s : ℝ) (hs : 0 ≤ s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ⟪huaPickrellKernelRowL2 s (by linarith) x,
      huaPickrellKernelRowL2 s (by linarith) y⟫_ℝ = huaPickrellKernel s x y := by
  rw [L2.inner_def]
  have hprod : (∫ z, (huaPickrellKernelRowL2 s (by linarith) x z) *
      huaPickrellKernelRowL2 s (by linarith) y z) =
      ∫ z, huaPickrellKernel s x z * huaPickrellKernel s y z := by
    apply integral_congr_ae
    filter_upwards [huaPickrellKernelRowL2_apply_ae s (by linarith) x,
      huaPickrellKernelRowL2_apply_ae s (by linarith) y] with z hxz hyz
    rw [hxz, hyz]
  calc
    _ = ∫ z, (huaPickrellKernelRowL2 s (by linarith) x z) *
        huaPickrellKernelRowL2 s (by linarith) y z := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      ring
    _ = ∫ z, huaPickrellKernel s x z * huaPickrellKernel s y z := hprod
    _ = huaPickrellKernel s x y := huaPickrellKernel_reproducing_of_nonneg s hs hx hy

private theorem rowL2_norm_sq_of_nonneg (s : ℝ) (hs : 0 ≤ s) {x : ℝ} (hx : x ≠ 0) :
    ‖huaPickrellKernelRowL2 s (by linarith) x‖ ^ 2 = huaPickrellKernel s x x := by
  rw [← real_inner_self_eq_norm_sq]
  exact huaPickrellKernelRowL2_inner_eq_of_nonneg s hs hx hx

private theorem tendsto_rowL2_of_nonneg (s : ℝ) (hs : 0 ≤ s) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun z => huaPickrellKernelRowL2 s (by linarith) z) (𝓝 x)
      (𝓝 (huaPickrellKernelRowL2 s (by linarith) x)) := by
  let r := huaPickrellKernelRowL2 s (by linarith)
  have hdiag : ContinuousAt (fun z => huaPickrellKernel s z z) x := by
    simp_rw [huaPickrellKernel_eq_isde]
    have hpair : ContinuousAt (fun z : ℝ => (z, z)) x := by fun_prop
    have hK := ISDE.continuousAt_huaPickrellBesselKernel s hx hx
    change ContinuousAt (fun p : ℝ × ℝ => ISDE.huaPickrellBesselKernel s p.1 p.2) (x, x) at hK
    have hcomp := @ContinuousAt.comp ℝ (ℝ × ℝ) ℝ _ _ _
      (fun z : ℝ => (z, z)) x (fun p : ℝ × ℝ => ISDE.huaPickrellBesselKernel s p.1 p.2) hK hpair
    change ContinuousAt (fun z : ℝ => ISDE.huaPickrellBesselKernel s z z) x
    exact hcomp
  have hoff : ContinuousAt (fun z => huaPickrellKernel s z x) x := by
    simp_rw [huaPickrellKernel_eq_isde]
    have hpair : ContinuousAt (fun z : ℝ => (z, x)) x := by fun_prop
    have hK := ISDE.continuousAt_huaPickrellBesselKernel s hx hx
    change ContinuousAt (fun p : ℝ × ℝ => ISDE.huaPickrellBesselKernel s p.1 p.2) (x, x) at hK
    have hcomp := @ContinuousAt.comp ℝ (ℝ × ℝ) ℝ _ _ _
      (fun z : ℝ => (z, x)) x (fun p : ℝ × ℝ => ISDE.huaPickrellBesselKernel s p.1 p.2) hK hpair
    change ContinuousAt (fun z : ℝ => ISDE.huaPickrellBesselKernel s z x) x
    exact hcomp
  have hsq : Tendsto (fun z => ‖r z - r x‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have hcont : ContinuousAt (fun z => huaPickrellKernel s z z -
        2 * huaPickrellKernel s z x + huaPickrellKernel s x x) x :=
      (hdiag.sub (continuousAt_const.mul hoff)).add continuousAt_const
    have hlim := hcont.tendsto
    have heq : ∀ᶠ z in 𝓝 x, ‖r z - r x‖ ^ 2 =
        huaPickrellKernel s z z - 2 * huaPickrellKernel s z x + huaPickrellKernel s x x := by
      filter_upwards [eventually_ne_nhds hx] with z hz
      rw [norm_sub_sq_real,
        rowL2_norm_sq_of_nonneg s hs hz, rowL2_norm_sq_of_nonneg s hs hx,
        huaPickrellKernelRowL2_inner_eq_of_nonneg s hs hz hx]
    have heq' : (fun z => ‖r z - r x‖ ^ 2) =ᶠ[𝓝 x]
        (fun z => huaPickrellKernel s z z - 2 * huaPickrellKernel s z x + huaPickrellKernel s x x) := heq
    have hzero : huaPickrellKernel s x x - 2 * huaPickrellKernel s x x +
        huaPickrellKernel s x x = 0 := by ring
    rw [hzero] at hlim
    exact hlim.congr' heq'.symm
  have hnorm : Tendsto (fun z => ‖r z - r x‖) (𝓝 x) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
    have heq : (fun z => ‖r z - r x‖) = fun z => Real.sqrt (‖r z - r x‖ ^ 2) := by
      funext z
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    simpa [Function.comp_def] using hsqrt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hev := hnorm.eventually (Iio_mem_nhds hε)
  filter_upwards [hev] with z hz
  simpa [dist_eq_norm] using hz

private def signedPositiveKernelRowL2 (s : ℝ) (hs : 0 ≤ s) (x : ℝ) : RealL2 :=
  Real.sign x • (huaPickrellSignOnL2 (huaPickrellKernelRowL2 s (by linarith) x))

private theorem continuousAt_realSign_nonzero {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt Real.sign x := by
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · exact continuousAt_const.congr ((eventually_lt_nhds hx').mono fun y hy =>
      (Real.sign_of_neg hy).symm)
  · exact continuousAt_const.congr ((eventually_gt_nhds hx').mono fun y hy =>
      (Real.sign_of_pos hy).symm)

private theorem tendsto_signedPositiveKernelRowL2 (s : ℝ) (hs : 0 ≤ s)
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun z => signedPositiveKernelRowL2 s hs z) (𝓝 x)
      (𝓝 (signedPositiveKernelRowL2 s hs x)) := by
  let r := huaPickrellKernelRowL2 s (by linarith)
  let U := huaPickrellSignOnL2
  have hsign : Tendsto (fun z => Real.sign z) (𝓝 x) (𝓝 (Real.sign x)) :=
    (continuousAt_realSign_nonzero hx).tendsto
  have hrow := tendsto_rowL2_of_nonneg s hs hx
  have hU : Tendsto (fun z => U (r z)) (𝓝 x) (𝓝 (U (r x))) :=
    (U.continuous.continuousAt.tendsto).comp hrow
  have hp : Tendsto (fun z => (Real.sign z, U (r z))) (𝓝 x)
      (𝓝 (Real.sign x, U (r x))) := hsign.prodMk_nhds hU
  have hc := continuous_smul.continuousAt.comp hp
  have hct := hc.tendsto
  change Tendsto (fun z => Real.sign z • U (r z)) (𝓝 x)
    (𝓝 (Real.sign x • U (r x))) at hct
  change Tendsto (fun z => Real.sign z • U (r z)) (𝓝 x)
    (𝓝 (Real.sign x • U (r x)))
  exact hct

private theorem ae_signedPositiveRow_orthogonalShift (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ x : ℝ, ⟪signedPositiveKernelRowL2 (s + 1) (by linarith) x,
      huaPickrellNormalizedShiftL2 s hs⟫_ℝ = 0 := by
  obtain ⟨P, hP, hAction, hcross⟩ :=
    exists_huaPickrellKernelOperator_with_shiftOrthogonality s hs
  let q := s + 1
  let U := huaPickrellSignOnL2
  let u := huaPickrellNormalizedShiftL2 s hs
  have hrow : ∀ᵐ x : ℝ, ⟪signedPositiveKernelRowL2 q (by linarith) x, u⟫_ℝ = 0 := by
    filter_upwards [hcross, show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx hx0
    have hUrow := huaPickrellSignOnL2_apply_ae (huaPickrellKernelRowL2 q (by linarith) x)
    have hUx := huaPickrellKernelRowL2_apply_ae q (by linarith) x
    have hu := huaPickrellNormalizedShiftL2_apply_ae s hs
    have hcross' : (∫ y, (Real.sign x * Real.sign y * huaPickrellKernel q x y) *
        (Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s y)) =
        Real.sign x * ⟪U (huaPickrellKernelRowL2 q (by linarith) x), u⟫_ℝ := by
      rw [L2.inner_def]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hUrow, hUx, hu] with y hUy hKy huy
      change U (huaPickrellKernelRowL2 q (by linarith) x) y = _ at hUy
      change huaPickrellKernelRowL2 q (by linarith) x y = _ at hKy
      change u y = _ at huy
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      rw [hUy, hKy, huy]
      ring
    have hsx : Real.sign x ≠ 0 := by
      rcases lt_or_gt_of_ne hx0 with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
    have hprodzero : Real.sign x *
        ⟪U (huaPickrellKernelRowL2 q (by linarith) x), u⟫_ℝ = 0 := by
      rw [← hcross']
      exact hx
    have hinner : ⟪U (huaPickrellKernelRowL2 q (by linarith) x), u⟫_ℝ = 0 :=
      (mul_eq_zero.mp hprodzero).resolve_left hsx
    calc
      ⟪signedPositiveKernelRowL2 q (by linarith) x, u⟫_ℝ =
          Real.sign x * ⟪U (huaPickrellKernelRowL2 q (by linarith) x), u⟫_ℝ := by
        change ⟪Real.sign x • U (huaPickrellKernelRowL2 q (by linarith) x), u⟫_ℝ = _
        rw [real_inner_smul_left]
      _ = 0 := hprodzero
  exact hrow

private theorem signedPositiveRow_orthogonalShift (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) :
    ⟪signedPositiveKernelRowL2 (s + 1) (by linarith) x,
      huaPickrellNormalizedShiftL2 s hs⟫_ℝ = 0 := by
  let q := s + 1
  let u := huaPickrellNormalizedShiftL2 s hs
  let F : ℝ → ℝ := fun z =>
    ⟪signedPositiveKernelRowL2 q (by linarith) z, u⟫_ℝ
  have hFcont (z : ℝ) (hz : z ≠ 0) : ContinuousAt F z := by
    have ht := tendsto_signedPositiveKernelRowL2 q (by linarith) hz
    have hp : Tendsto (fun y => (signedPositiveKernelRowL2 q (by linarith) y, u))
        (𝓝 z) (𝓝 (signedPositiveKernelRowL2 q (by linarith) z, u)) :=
      ht.prodMk_nhds tendsto_const_nhds
    have hci : Continuous (fun p : RealL2 × RealL2 => ⟪p.1, p.2⟫_ℝ) := continuous_inner
    have hc := hci.continuousAt.comp hp
    change ContinuousAt F z
    exact hc
  have hcontOn : ContinuousOn F ({0}ᶜ) := by
    intro z hz
    exact (hFcont z (by simpa using hz)).continuousWithinAt
  have hzero : F =ᵐ[volume] fun _ => 0 := by
    filter_upwards [ae_signedPositiveRow_orthogonalShift s hs] with z hz
    exact hz
  have hEqOn := MeasureTheory.Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae hzero) isClosed_singleton.isOpen_compl hcontOn continuousOn_const
  exact hEqOn (by simpa using hx)

private theorem shiftRow_decomposition (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) :
    huaPickrellKernelRowL2 s hs x =
      signedPositiveKernelRowL2 (s + 1) (by linarith) x +
        (Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x) •
          huaPickrellNormalizedShiftL2 s hs := by
  apply Lp.ext
  filter_upwards [huaPickrellKernelRowL2_apply_ae s hs x,
    huaPickrellKernelRowL2_apply_ae (s + 1) (by linarith) x,
    huaPickrellSignOnL2_apply_ae (huaPickrellKernelRowL2 (s + 1) (by linarith) x),
    Lp.coeFn_smul (Real.sign x)
      (huaPickrellSignOnL2 (huaPickrellKernelRowL2 (s + 1) (by linarith) x)),
    huaPickrellNormalizedShiftL2_apply_ae s hs,
    Lp.coeFn_add (signedPositiveKernelRowL2 (s + 1) (by linarith) x)
      ((Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x) • huaPickrellNormalizedShiftL2 s hs),
    Lp.coeFn_smul (Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x)
      (huaPickrellNormalizedShiftL2 s hs),
    show ∀ᵐ z : ℝ, z ≠ 0 by simp [ae_iff]] with z hxz hqz hUz hsmulSign huz hadd hsmul hz0
  change huaPickrellKernelRowL2 (s + 1) (by linarith) x z = _ at hqz
  change huaPickrellSignOnL2 (huaPickrellKernelRowL2 (s + 1) (by linarith) x) z = _ at hUz
  change huaPickrellNormalizedShiftL2 s hs z = _ at huz
  change (signedPositiveKernelRowL2 (s + 1) (by linarith) x +
    (Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x) •
      huaPickrellNormalizedShiftL2 s hs) z = _ at hadd
  change ((Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s x) •
    huaPickrellNormalizedShiftL2 s hs) z = _ at hsmul
  rw [hadd, Pi.add_apply, hsmul]
  rw [signedPositiveKernelRowL2, hsmulSign, Pi.smul_apply, hUz, hqz]
  simp only [Pi.smul_apply, smul_eq_mul, huz, hxz]
  rw [
    huaPickrellKernel_parameter_shift s hs hx hz0]
  have hsqrt : Real.sqrt (s + 1 / 2) ^ 2 = s + 1 / 2 :=
    Real.sq_sqrt (by linarith)
  conv_lhs => rw [← hsqrt]
  ring

theorem tendsto_huaPickrellKernelRowL2 (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun z => huaPickrellKernelRowL2 s hs z) (𝓝 x)
      (𝓝 (huaPickrellKernelRowL2 s hs x)) := by
  by_cases hnonneg : 0 ≤ s
  · exact tendsto_rowL2_of_nonneg s hnonneg hx
  · let q := s + 1
    let c := fun z => Real.sqrt (s + 1 / 2) * huaPickrellShiftVector s z
    have hcoeff : Tendsto c (𝓝 x) (𝓝 (c x)) := by
      exact (continuousAt_huaPickrellShiftVector_row s hs hx).const_mul _ |>.tendsto
    have hpair : Tendsto (fun z => (c z, huaPickrellNormalizedShiftL2 s hs))
        (𝓝 x) (𝓝 (c x, huaPickrellNormalizedShiftL2 s hs)) :=
      hcoeff.prodMk_nhds tendsto_const_nhds
    have hsmul := (continuous_smul.continuousAt.comp hpair)
    have hsmul' : Tendsto (fun z => c z • huaPickrellNormalizedShiftL2 s hs)
        (𝓝 x) (𝓝 (c x • huaPickrellNormalizedShiftL2 s hs)) := by
      change Tendsto (fun z => c z • huaPickrellNormalizedShiftL2 s hs) _ _ at hsmul
      exact hsmul
    have hsum := (tendsto_signedPositiveKernelRowL2 q (by linarith) hx).add hsmul'
    have hdecomp : ∀ᶠ z in 𝓝 x,
        huaPickrellKernelRowL2 s hs z =
          signedPositiveKernelRowL2 q (by linarith) z +
            c z • huaPickrellNormalizedShiftL2 s hs := by
      filter_upwards [eventually_ne_nhds hx] with z hz
      exact shiftRow_decomposition s hs hz
    have hdecomp' : ∀ᶠ z in 𝓝 x,
        signedPositiveKernelRowL2 q (by linarith) z +
            c z • huaPickrellNormalizedShiftL2 s hs = huaPickrellKernelRowL2 s hs z := by
      filter_upwards [hdecomp] with z hz
      exact hz.symm
    have hdecompx : huaPickrellKernelRowL2 s hs x =
        signedPositiveKernelRowL2 q (by linarith) x +
          c x • huaPickrellNormalizedShiftL2 s hs :=
      shiftRow_decomposition s hs hx
    have hlim := Filter.Tendsto.congr' hdecomp' hsum
    simpa [hdecompx] using hlim

theorem measurable_huaPickrellKernelRowL2 (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    Measurable (huaPickrellKernelRowL2 s hs) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  have hcont : ContinuousAt (huaPickrellKernelRowL2 s hs) x :=
    tendsto_huaPickrellKernelRowL2 s hs (by simpa using hx)
  exact hcont.continuousWithinAt

theorem stronglyMeasurable_huaPickrellKernelRowL2 (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) :
    StronglyMeasurable (huaPickrellKernelRowL2 s hs) := by
  exact (measurable_huaPickrellKernelRowL2 s hs).stronglyMeasurable

private theorem signedPositiveRow_inner (s : ℝ) (hs : 0 ≤ s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ⟪signedPositiveKernelRowL2 s hs x, signedPositiveKernelRowL2 s hs y⟫_ℝ =
      Real.sign x * Real.sign y * huaPickrellKernel s x y := by
  rw [signedPositiveKernelRowL2, signedPositiveKernelRowL2,
    real_inner_smul_left, real_inner_smul_right]
  have hU : ⟪huaPickrellSignOnL2 (huaPickrellKernelRowL2 s (by linarith) x),
      huaPickrellSignOnL2 (huaPickrellKernelRowL2 s (by linarith) y)⟫_ℝ =
      ⟪huaPickrellKernelRowL2 s (by linarith) x,
        huaPickrellKernelRowL2 s (by linarith) y⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [huaPickrellSignOnL2_apply_ae (huaPickrellKernelRowL2 s (by linarith) x),
      huaPickrellSignOnL2_apply_ae (huaPickrellKernelRowL2 s (by linarith) y),
      show ∀ᵐ z : ℝ, z ≠ 0 by simp [ae_iff]] with z hxz hyz hz
    change (huaPickrellSignOnL2 (huaPickrellKernelRowL2 s (by linarith) x)) z = _ at hxz
    change (huaPickrellSignOnL2 (huaPickrellKernelRowL2 s (by linarith) y)) z = _ at hyz
    have hsign : Real.sign z * Real.sign z = 1 := by
      rcases lt_or_gt_of_ne hz with hz' | hz' <;>
        simp [Real.sign_of_neg, Real.sign_of_pos, hz']
    rw [RCLike.inner_apply, hxz, hyz, RCLike.conj_to_real]
    calc
      Real.sign z * huaPickrellKernelRowL2 s (by linarith) y z *
          (Real.sign z * huaPickrellKernelRowL2 s (by linarith) x z) =
          (Real.sign z * Real.sign z) *
            (huaPickrellKernelRowL2 s (by linarith) x z *
              huaPickrellKernelRowL2 s (by linarith) y z) := by ring
      _ = _ := by
        rw [hsign, RCLike.inner_apply, RCLike.conj_to_real]
        ring
  rw [hU, huaPickrellKernelRowL2_inner_eq_of_nonneg s hs hx hy]
  ring_nf

/-- The original Hua–Pickrell kernel is the Gram kernel of its row features,
including throughout the negative parameter range. -/
theorem huaPickrellKernelRowL2_inner_eq (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ⟪huaPickrellKernelRowL2 s hs x, huaPickrellKernelRowL2 s hs y⟫_ℝ =
      huaPickrellKernel s x y := by
  by_cases hs0 : 0 ≤ s
  · exact huaPickrellKernelRowL2_inner_eq_of_nonneg s hs0 hx hy
  · have hsneg : s < 0 := lt_of_not_ge hs0
    let q := s + 1
    let u := huaPickrellNormalizedShiftL2 s hs
    rw [shiftRow_decomposition s hs hx, shiftRow_decomposition s hs hy]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [signedPositiveRow_inner q (by linarith) hx hy]
    have hcrossx := signedPositiveRow_orthogonalShift s hs hx
    have hcrossy : ⟪u, signedPositiveKernelRowL2 (s + 1) (by linarith) y⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact signedPositiveRow_orthogonalShift s hs hy
    rw [hcrossx, hcrossy]
    rw [real_inner_self_eq_norm_sq, huaPickrellNormalizedShiftL2_norm s hs]
    rw [huaPickrellKernel_parameter_shift s hs hx hy]
    have hsqrt : Real.sqrt (s + 1 / 2) ^ 2 = s + 1 / 2 :=
      Real.sq_sqrt (by linarith)
    have hsqrt' : Real.sqrt (1 / 2 + s) ^ 2 = s + 1 / 2 := by
      rw [show (1 / 2 : ℝ) + s = s + 1 / 2 by ring, hsqrt]
    ring_nf
    rw [hsqrt']
    dsimp [q]
    ring_nf

end
end JointMoments
