import JointMoments.FiniteCharacteristicHankel
import JointMoments.ScaledLogDerivativeLimit

/-! The normalization and change of scale in AKW footnote 15 and (28),
and Basor et al. arXiv:1811.00064v2 (3-88), (4-24), (4-31)–(4-32). -/

open Filter MeasureTheory Set
open scoped Topology

namespace JointMoments
noncomputable section

/-- The centered log derivative of the unscaled Cauchy Fourier determinant. -/
def finiteCauchyHankelXi (N : ℕ) (s : ℝ) (u : ℝ) : ℝ :=
  u * deriv (fun v => Real.log (finiteCauchyHankel N s v).re) u

private theorem real_traceCharacteristic_eq_hankel_div (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (n : ℕ) (u : ℝ) :
    (normalizedTraceCharacteristic (n + 1) s u).re =
      (finiteCauchyHankel (n + 1) s (u / ((n : ℝ) + 1))).re / huaPickrellNormalizer (n + 1) s := by
  rw [normalizedTraceCharacteristic_eq_hankel_ratio s hs n u,
    finiteCauchyHankel_zero (n + 1) (Nat.succ_pos n) s hs, Complex.div_ofReal_re]
  simp only [Nat.cast_add, Nat.cast_one]

private theorem contDiff_real_finiteCauchyHankel (s n : ℕ) (hs : 2 ≤ s) :
    ContDiff ℝ 3 (fun u => (finiteCauchyHankel (n + 1) (s : ℝ) u).re) := by
  have hs₂ : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : -(1 / 2 : ℝ) < (s : ℝ) := by linarith
  let N := (n : ℝ) + 1
  have hN : N ≠ 0 := by dsimp [N]; positivity
  let c := huaPickrellNormalizer (n + 1) (s : ℝ)
  have hc : c ≠ 0 := (huaPickrellNormalizer_pos (n + 1) s hs').ne'
  let f (u : ℝ) := (normalizedTraceCharacteristic (n + 1) (s : ℝ) u).re
  let D (u : ℝ) := (finiteCauchyHankel (n + 1) (s : ℝ) u).re
  have hdc : D = fun u => c * f (N * u) := by
    funext u
    have he : f (N * u) = D ((N * u) / N) / c :=
      real_traceCharacteristic_eq_hankel_div s hs' n (N * u)
    rw [mul_div_cancel_left₀ u hN] at he
    exact ((eq_div_iff hc).mp he).symm.trans (mul_comm _ _)
  have hfc : ContDiff ℝ 3 f := Complex.reCLM.contDiff.comp
    (normalizedTraceCharacteristic_contDiff_of_integer_parameter (n + 1) s hs
      (Nat.succ_pos n) huaPickrellFiniteLaw)
  change ContDiff ℝ 3 D
  rw [hdc]
  exact contDiff_const.mul (hfc.comp (contDiff_const.mul contDiff_id))

/-- Normalizing the Hankel determinant at zero leaves its logarithmic
derivative unchanged. The only change of variable in the finite sigma
function is (u=t/N). -/
theorem finiteXi_eq_finiteCauchyHankelXi (s n : ℕ) (hs : 2 ≤ s) (t : ℝ)
    (ht : (normalizedTraceCharacteristic (n + 1) (s : ℝ) t).re ≠ 0) :
    finiteXi (n + 1) s t = finiteCauchyHankelXi (n + 1) s (t / ((n : ℝ) + 1)) := by
  have hs₂ : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : -(1 / 2 : ℝ) < (s : ℝ) := by linarith
  let N := (n : ℝ) + 1
  let c := huaPickrellNormalizer (n + 1) (s : ℝ)
  have hc : c ≠ 0 := (huaPickrellNormalizer_pos (n + 1) s hs').ne'
  let f (u : ℝ) := (normalizedTraceCharacteristic (n + 1) (s : ℝ) u).re
  let D (u : ℝ) := (finiteCauchyHankel (n + 1) (s : ℝ) u).re
  have hratio (u : ℝ) : f u = D (u / N) / c :=
    real_traceCharacteristic_eq_hankel_div s hs' n u
  have hDc : ContDiff ℝ 3 D := contDiff_real_finiteCauchyHankel s n hs
  have hDt : D (t / N) ≠ 0 := by
    intro h
    apply ht
    change f t = 0
    rw [hratio t, h, zero_div]
  let L (u : ℝ) := Real.log (D u)
  have hL : DifferentiableAt ℝ L (t / N) :=
    ((hDc.differentiable (by decide)) (t / N)).log hDt
  have hchanges : (fun u => Real.log (f u)) =ᶠ[𝓝 t] (fun u => L (u / N) - Real.log c) :=
    ((hDc.continuous.comp (continuous_id.div_const N)).continuousAt.eventually_ne hDt).mono
      fun u hu => by
        change D (u / N) ≠ 0 at hu
        change Real.log (f u) = Real.log (D (u / N)) - Real.log c
        rw [hratio u, Real.log_div hu hc]
  have hlin : HasDerivAt (fun u => u / N) N⁻¹ t := by
    simpa only [div_eq_mul_inv, id_eq, one_mul] using (hasDerivAt_id t).mul_const N⁻¹
  have hder : HasDerivAt (fun u => L (u / N) - Real.log c) (deriv L (t / N) * N⁻¹) t := by
    have h := (hL.hasDerivAt.comp t hlin).sub_const (Real.log c)
    simpa only [Function.comp_apply] using h
  change t * deriv (fun u => Real.log (f u)) t = (t / N) * deriv L (t / N)
  rw [hchanges.deriv_eq, hder.deriv, div_eq_mul_inv]
  ring

/-- Basor et al. equation (3-88), in the unscaled centered variable. -/
def basorCenteredSigmaV (s N : ℝ) (G : ℝ → ℝ) (u : ℝ) : Prop :=
  (u * deriv (deriv G) u) ^ 2 =
    -4 * u * (deriv G u) ^ 3 + (4 * s ^ 2 + u ^ 2 + 4 * G u) * (deriv G u) ^ 2 +
      u * (N ^ 2 + 2 * N * s - 2 * G u) * deriv G u + (G u - N * (N + 2 * s)) * G u

/-- The literal change of independent variable (u=t/N) turns Basor's
centered equation (3-88) into (4-32), hence AKW (28). -/
theorem scaledSigmaPainleveV_of_basorCenteredSigmaV (s N t : ℝ) (hN : N ≠ 0)
    (G : ℝ → ℝ) (hG : ContDiffAt ℝ 2 G (t / N))
    (hV : basorCenteredSigmaV s N G (t / N)) :
    scaledSigmaPainleveV s N⁻¹ (fun t => G (t / N)) t := by
  have hl (u : ℝ) : HasDerivAt (fun u => u / N) N⁻¹ u := by
    simpa only [div_eq_mul_inv, id_eq, one_mul] using (hasDerivAt_id u).mul_const N⁻¹
  have hg₁ (u : ℝ) (hu : DifferentiableAt ℝ G (u / N)) :
      deriv (fun t => G (t / N)) u = deriv G (u / N) * N⁻¹ :=
    (hu.hasDerivAt.comp u (hl u)).deriv
  have hgDiff : DifferentiableAt ℝ G (t / N) := hG.differentiableAt (by decide)
  have hg₂ : deriv (deriv (fun t => G (t / N))) t = deriv (deriv G) (t / N) * N⁻¹ ^ 2 := by
    have hh : ContDiffAt ℝ 1 (deriv G) (t / N) := by
      simpa only [derivWithin_univ, contDiffWithinAt_univ] using
        hG.contDiffWithinAt.derivWithin (s := univ) uniqueDiffOn_univ (by decide) (mem_univ _)
    have he : deriv (fun u => G (u / N)) =ᶠ[𝓝 t] fun u => deriv G (u / N) * N⁻¹ := by
      have hlocal := (hl t).continuousAt.tendsto.eventually (hG.eventually (by decide))
      exact hlocal.mono fun u hu => hg₁ u (hu.differentiableAt (by decide))
    have hd : HasDerivAt (fun u => deriv G (u / N) * N⁻¹)
        (deriv (deriv G) (t / N) * N⁻¹ * N⁻¹) t := by
      have h := ((hh.differentiableAt (by decide)).hasDerivAt.comp t (hl t)).mul_const N⁻¹
      simpa only [Function.comp_apply] using h
    rw [he.deriv_eq, hd.deriv]
    ring
  unfold scaledSigmaPainleveV
  rw [hg₁ t hgDiff, hg₂]
  dsimp only
  unfold basorCenteredSigmaV at hV
  have he := congrArg (fun y : ℝ => y * N⁻¹ ^ 2) hV
  convert he using 1 <;> field_simp [hN] <;> ring

/-- To obtain the actual finite CUE equation (28), it suffices to prove
Basor's centered equation for the logarithmic derivative of the unscaled
Cauchy Fourier determinant. -/
theorem finiteXi_scaledSigmaPainleveV_of_hankel (s n : ℕ) (hs : 2 ≤ s) (t : ℝ)
    (ht : (normalizedTraceCharacteristic (n + 1) (s : ℝ) t).re ≠ 0)
    (hV : basorCenteredSigmaV (s : ℝ) ((n : ℝ) + 1) (finiteCauchyHankelXi (n + 1) s)
      (t / ((n : ℝ) + 1))) :
    scaledSigmaPainleveV (s : ℝ) (((n : ℝ) + 1)⁻¹) (finiteXi (n + 1) s) t := by
  let N := (n : ℝ) + 1
  let u := t / N
  let D (x : ℝ) := (finiteCauchyHankel (n + 1) (s : ℝ) x).re
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hs₂ : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : -(1 / 2 : ℝ) < (s : ℝ) := by linarith
  have hu : D u ≠ 0 := by
    intro h
    apply ht
    rw [real_traceCharacteristic_eq_hankel_div s hs' n t]
    change D u / _ = 0
    rw [h, zero_div]
  have hLog : ContDiffAt ℝ 3 (fun x => Real.log (D x)) u :=
    (contDiff_real_finiteCauchyHankel s n hs).contDiffAt.log hu
  have hLogD : ContDiffAt ℝ 2 (deriv (fun x => Real.log (D x))) u := by
    simpa only [derivWithin_univ, contDiffWithinAt_univ] using
      hLog.contDiffWithinAt.derivWithin (s := univ) uniqueDiffOn_univ (by decide) (mem_univ u)
  have hG : ContDiffAt ℝ 2 (finiteCauchyHankelXi (n + 1) s) u :=
    contDiff_id.contDiffAt.mul hLogD
  have h := scaledSigmaPainleveV_of_basorCenteredSigmaV (s : ℝ) N t hN _ hG hV
  have hp : Continuous (fun x => (normalizedTraceCharacteristic (n + 1) (s : ℝ) x).re) :=
    Complex.continuous_re.comp (normalizedTraceCharacteristic_contDiff_of_integer_parameter
      (n + 1) s hs (Nat.succ_pos n) huaPickrellFiniteLaw).continuous
  have he : finiteXi (n + 1) s =ᶠ[𝓝 t] fun x => finiteCauchyHankelXi (n + 1) s (x / N) :=
    (hp.continuousAt.eventually_ne ht).mono fun x hx => finiteXi_eq_finiteCauchyHankelXi s n hs x hx
  unfold scaledSigmaPainleveV at h ⊢
  rw [he.eq_of_nhds, he.deriv_eq, he.deriv.deriv_eq]
  exact h

/-- The remaining finite-dimensional sufficient input for Proposition
1.6 is the centered equation for the actual unscaled Cauchy determinant
on the positive part of one interval in the scaled variable. -/
theorem proposition1_6_of_hankel_centeredSigmaV
    (hV : ∀ s : ℕ, 2 ≤ s → ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioc 0 T,
      ∀ᶠ n : ℕ in atTop, basorCenteredSigmaV (s : ℝ) ((n : ℝ) + 1)
        (finiteCauchyHankelXi (n + 1) s) (t / ((n : ℝ) + 1))) : Proposition1_6 := by
  apply proposition1_6_of_finite_scaledSigmaPainleveV
  intro s hs
  have hs₂ : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : -(1 / 2 : ℝ) < (s : ℝ) := by linarith
  obtain ⟨μ, hμ, _⟩ := theorem2_2.1 s hs'
  obtain ⟨T₁, hT₁, hPos⟩ := traceCharacteristic_common_positive_interval s hs μ hμ
  obtain ⟨T₂, hT₂, hEq⟩ := hV s hs
  refine ⟨min T₁ T₂, lt_min hT₁ hT₂, fun t ht => ?_⟩
  have ht₁ : t ∈ Icc 0 T₁ := ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩
  have ht₂ : t ∈ Ioc 0 T₂ := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  exact (hEq t ht₂).mono fun n hn =>
    finiteXi_scaledSigmaPainleveV_of_hankel s n hs t ((hPos t ht₁).2 n).ne' hn

end
end JointMoments
