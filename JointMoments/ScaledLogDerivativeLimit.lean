import JointMoments.CharacteristicDerivativeLimit
import JointMoments.PrincipalLogDerivative
import JointMoments.ScaledPainleveLimit

/-! The logarithmic derivative and its first two derivatives in (27) of
arXiv:2005.13961v2. The finite Painlevé equation enters only after these
three quantities have been identified and passed to the limit. -/

open Filter MeasureTheory Set
open scoped Topology

namespace JointMoments
noncomputable section

/-- The finite `Ξ_N` of (27), at the normalized trace scale `t/2`. -/
def finiteXi (N : ℕ) (s : ℝ) (t : ℝ) : ℝ :=
  t * deriv (fun u => Real.log (normalizedTraceCharacteristic N s u).re) t

private theorem logDerivative_threeJet {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {t : ℝ} (ht : f t ≠ 0) :
    let g := fun t => t * deriv (fun u => Real.log (f u)) t
    let f₁ := deriv f
    let f₂ := deriv f₁
    let f₃ := deriv f₂
    let a := f₁ t / f t
    let b := f₂ t / f t
    let c := f₃ t / f t
    g t = t * a ∧ deriv g t = a + t * (b - a ^ 2) ∧
      deriv (deriv g) t = 2 * (b - a ^ 2) + t * (c - 3 * a * b + 2 * a ^ 3) := by
  let g (u : ℝ) := u * deriv (fun x => Real.log (f x)) u
  let A (u : ℝ) := deriv f u / f u
  let B (u : ℝ) := deriv (deriv f) u / f u
  let C (u : ℝ) := deriv (deriv (deriv f)) u / f u
  have hd : Differentiable ℝ f := hf.differentiable (by decide)
  have hfd : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (n := 2) hf
  have hfdd : ContDiff ℝ 1 (deriv (deriv f)) := ContDiff.deriv' (n := 1) hfd
  have hd₁ : Differentiable ℝ (deriv f) := hfd.differentiable (by decide)
  have hd₂ : Differentiable ℝ (deriv (deriv f)) := hfdd.differentiable (by decide)
  have hA (u : ℝ) (hu : f u ≠ 0) : HasDerivAt A (B u - A u ^ 2) u := by
    have h := (hd₁ u).hasDerivAt.div (hd u).hasDerivAt hu
    convert h using 1
    dsimp [A, B]
    field_simp
  have hB (u : ℝ) (hu : f u ≠ 0) : HasDerivAt B (C u - A u * B u) u := by
    have h := (hd₂ u).hasDerivAt.div (hd u).hasDerivAt hu
    convert h using 1
    dsimp [A, B, C]
    field_simp
  have hlocal (u : ℝ) (hu : f u ≠ 0) :
      (fun x => x * A x) =ᶠ[𝓝 u] g :=
    (hf.continuous.continuousAt.eventually_ne hu).mono fun x hx => by
      simp only [g, A, deriv.log (hd x) hx]
  have hg₁ (u : ℝ) (hu : f u ≠ 0) : HasDerivAt g (A u + u * (B u - A u ^ 2)) u := by
    have h : HasDerivAt (fun x => x * A x) (1 * A u + u * (B u - A u ^ 2)) u :=
      (hasDerivAt_id u).mul (hA u hu)
    simpa only [one_mul] using h.congr_of_eventuallyEq (hlocal u hu).symm
  have hl : (fun u => A u + u * (B u - A u ^ 2)) =ᶠ[𝓝 t] deriv g :=
    (hf.continuous.continuousAt.eventually_ne ht).mono fun u hu => (hg₁ u hu).deriv.symm
  have hsub := (hB t ht).sub ((hA t ht).pow 2)
  have hterm := (hasDerivAt_id t).mul hsub
  have hfull := (hA t ht).add hterm
  have hfull' : HasDerivAt (fun u => A u + u * (B u - A u ^ 2))
      (2 * (B t - A t ^ 2) + t * (C t - 3 * A t * B t + 2 * A t ^ 3)) t := by
    convert hfull using 1
    · rfl
    · change _ = B t - A t ^ 2 + (1 * (B t - A t ^ 2) +
        t * (C t - A t * B t - ((2 : ℕ) : ℝ) * A t ^ (2 - 1) * (B t - A t ^ 2)))
      norm_num
      ring
  exact ⟨(hlocal t ht).eq_of_nhds.symm, (hg₁ t ht).deriv,
    (hfull'.congr_of_eventuallyEq hl.symm).deriv⟩

private theorem real_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) (k : ℕ) (hk : k ≤ 3) :
    iteratedDeriv k (fun t => (f t).re) = fun t => (iteratedDeriv k f t).re := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k ≤ 3 := Nat.le_of_succ_le hk
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih hk']
    funext t
    have hdiff : Differentiable ℝ (iteratedDeriv k f) :=
      hf.differentiable_iteratedDeriv k (by exact_mod_cast (Nat.lt_of_succ_le hk))
    have hd := (hdiff t).hasDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv

/-- Equation (27) on one common interval. The three real formulas are
uniformly continuous on a compact region containing the finite and
limiting derivative data, with a common positive denominator bound. -/
theorem tendstoUniformlyOn_finiteXi_jet (s : ℕ) (hs : 2 ≤ s) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw (s : ℝ) μ) :
    ∃ T : ℝ, 0 < T ∧
      TendstoUniformlyOn (fun n => finiteXi (n + 1) s) (xi μ) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n => deriv (finiteXi (n + 1) s)) (deriv (xi μ)) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (finiteXi (n + 1) s)))
        (deriv (deriv (xi μ))) atTop (Icc 0 T) := by
  obtain ⟨T, hT, hPos⟩ := traceCharacteristic_common_positive_interval s hs μ hμ
  let S := Icc 0 T
  have hS : IsCompact S := isCompact_Icc
  let f (n : ℕ) (u : ℝ) := (normalizedTraceCharacteristic (n + 1) s u).re
  let F (u : ℝ) := (principalCharacteristic μ u).re
  have hfc (n : ℕ) := normalizedTraceCharacteristic_contDiff_of_integer_parameter (n + 1) s
    hs (Nat.succ_pos n) huaPickrellFiniteLaw
  have hFc := principalCharacteristic_contDiff_of_prop14 s μ hs hμ
    Configuration.measurable_principalValue proposition1_4
  have hf (n : ℕ) : ContDiff ℝ 3 (f n) := Complex.reCLM.contDiff.comp (hfc n)
  have hF : ContDiff ℝ 3 F := Complex.reCLM.contDiff.comp hFc
  have hj (k : ℕ) (hk : k ≤ 3) :
      TendstoUniformlyOn (fun n => iteratedDeriv k (f n)) (iteratedDeriv k F) atTop S := by
    have h := Complex.uniformContinuous_re.comp_tendstoUniformlyOn
      (tendstoUniformlyOn_iteratedDeriv_normalizedTraceCharacteristic s hs μ hμ k hk S hS)
    simp only [f, F, real_iteratedDeriv (hfc _) k hk, real_iteratedDeriv hFc k hk]
    exact h
  have hj₀ : TendstoUniformlyOn f F atTop S := by simpa only [iteratedDeriv_zero] using hj 0 (by decide)
  let V := ℝ × ℝ × ℝ × ℝ × ℝ
  let J (g : ℝ → ℝ) (t : ℝ) : V :=
    (t, g t, iteratedDeriv 1 g t, iteratedDeriv 2 g t, iteratedDeriv 3 g t)
  have hJ : TendstoUniformlyOn (fun n => J (f n)) (J F) atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hj₀ ε hε,
      Metric.tendstoUniformlyOn_iff.mp (hj 1 (by decide)) ε hε,
      Metric.tendstoUniformlyOn_iff.mp (hj 2 (by decide)) ε hε,
      Metric.tendstoUniformlyOn_iff.mp (hj 3 (by decide)) ε hε] with n h0 h1 h2 h3 t ht
    change max (dist t t) (max (dist (F t) (f n t))
      (max (dist (iteratedDeriv 1 F t) (iteratedDeriv 1 (f n) t))
        (max (dist (iteratedDeriv 2 F t) (iteratedDeriv 2 (f n) t))
          (dist (iteratedDeriv 3 F t) (iteratedDeriv 3 (f n) t))))) < ε
    simp only [max_lt_iff, dist_self]
    exact ⟨hε, h0 t ht, h1 t ht, h2 t ht, h3 t ht⟩
  have hJF : Continuous (J F) :=
    continuous_id.prodMk (hF.continuous.prodMk ((hF.continuous_iteratedDeriv 1 (by decide)).prodMk
      ((hF.continuous_iteratedDeriv 2 (by decide)).prodMk
        (hF.continuous_iteratedDeriv 3 (by decide)))))
  obtain ⟨L, hL⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp
    (hS.image hJF).isBounded
  have hL' (t : ℝ) (ht : t ∈ S) : dist (J F t) (0 : V) ≤ L :=
    hL (mem_image_of_mem _ ht)
  obtain ⟨t₀, ht₀, hmin⟩ := hS.exists_isMinOn ⟨0, le_rfl, hT.le⟩ hF.continuous.continuousOn
  let d := F t₀ / 2
  have hd : 0 < d := half_pos (hPos t₀ ht₀).1
  have hFd (t : ℝ) (ht : t ∈ S) : 2 * d ≤ F t := by
    have ht' : F t₀ ≤ F t := hmin ht
    dsimp [d]
    linarith
  let K : Set V := Metric.closedBall 0 (L + 1) ∩ {p | d ≤ p.2.1}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_fst.comp continuous_snd))
  have hKF (t : ℝ) (ht : t ∈ S) : J F t ∈ K :=
    ⟨(hL' t ht).trans (le_add_of_nonneg_right zero_le_one),
      (le_mul_of_one_le_left hd.le (by norm_num : (1 : ℝ) ≤ 2)).trans (hFd t ht)⟩
  have hKn : ∀ᶠ n : ℕ in atTop, ∀ t ∈ S, J (f n) t ∈ K := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hJ 1 zero_lt_one,
      Metric.tendstoUniformlyOn_iff.mp hj₀ d hd] with n hn hn' t ht
    have htD := hn' t ht
    rw [Real.dist_eq] at htD
    refine ⟨?_, ?_⟩
    · change dist (J (f n) t) (0 : V) ≤ L + 1
      have hdist := hn t ht
      rw [dist_comm] at hdist
      exact (dist_triangle _ (J F t) _).trans (by linarith [hL' t ht])
    · change d ≤ f n t
      have habs := (abs_lt.mp htD).2
      linarith [hFd t ht]
  let A (p : V) := p.2.2.1 / p.2.1
  let B (p : V) := p.2.2.2.1 / p.2.1
  let C (p : V) := p.2.2.2.2 / p.2.1
  let transform (p : V) : ℝ × ℝ × ℝ :=
    (p.1 * A p, A p + p.1 * (B p - A p ^ 2),
      2 * (B p - A p ^ 2) + p.1 * (C p - 3 * A p * B p + 2 * A p ^ 3))
  have hden : ∀ p ∈ K, p.2.1 ≠ 0 := fun p hp => (hd.trans_le hp.2).ne'
  have hA : ContinuousOn A K := ContinuousOn.div (by fun_prop) (by fun_prop) hden
  have hB : ContinuousOn B K := ContinuousOn.div (by fun_prop) (by fun_prop) hden
  have hC : ContinuousOn C K := ContinuousOn.div (by fun_prop) (by fun_prop) hden
  have htransform : ContinuousOn transform K := by
    unfold transform
    fun_prop
  have hU := (hK.uniformContinuousOn_of_continuous htransform).comp_tendstoUniformlyOn_eventually
    hKn hKF hJ
  let finiteData (n : ℕ) (t : ℝ) :=
    (finiteXi (n + 1) s t, deriv (finiteXi (n + 1) s) t, deriv (deriv (finiteXi (n + 1) s)) t)
  let limitData (t : ℝ) := (xi μ t, deriv (xi μ) t, deriv (deriv (xi μ)) t)
  have hform (g : ℝ → ℝ) (hg : ContDiff ℝ 3 g) (t : ℝ) (ht : g t ≠ 0) :
      transform (J g t) =
        (t * deriv (fun u => Real.log (g u)) t,
          deriv (fun t => t * deriv (fun u => Real.log (g u)) t) t,
          deriv (deriv (fun t => t * deriv (fun u => Real.log (g u)) t)) t) := by
    obtain ⟨h0, h1, h2⟩ := logDerivative_threeJet hg ht
    simp only [transform, J, A, B, C, iteratedDeriv_succ, iteratedDeriv_zero, Prod.mk.injEq]
    exact ⟨h0.symm, h1.symm, h2.symm⟩
  have hU' : TendstoUniformlyOn finiteData limitData atTop S :=
    (hU.congr (Eventually.of_forall fun n t ht => hform (f n) (hf n) t ((hPos t ht).2 n).ne')).congr_right
      (fun t ht => hform F hF t (hPos t ht).1.ne')
  exact ⟨T, hT, uniformContinuous_fst.comp_tendstoUniformlyOn hU',
    (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformlyOn hU',
    (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformlyOn hU'⟩

/-- The pointwise version of (27) used in the polynomial equation limit. -/
theorem tendsto_finiteXi_jet (s : ℕ) (hs : 2 ≤ s) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw (s : ℝ) μ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Icc 0 T,
      Tendsto (fun n => finiteXi (n + 1) s t) atTop (𝓝 (xi μ t)) ∧
      Tendsto (fun n => deriv (finiteXi (n + 1) s) t) atTop (𝓝 (deriv (xi μ) t)) ∧
      Tendsto (fun n => deriv (deriv (finiteXi (n + 1) s)) t) atTop (𝓝 (deriv (deriv (xi μ)) t)) := by
  obtain ⟨T, hT, h0, h1, h2⟩ := tendstoUniformlyOn_finiteXi_jet s hs μ hμ
  exact ⟨T, hT, fun _ ht => ⟨h0.tendsto_at ht, h1.tendsto_at ht, h2.tendsto_at ht⟩⟩

/-- The analytic part of Proposition 1.6, with the finite equation (28)
as its sole additional input. The equation at zero follows from the
initial values, so the finite equation is only needed for positive t. -/
theorem proposition1_6_of_finite_scaledSigmaPainleveV
    (hV : ∀ s : ℕ, 2 ≤ s → ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioc 0 T,
      ∀ᶠ n : ℕ in atTop, scaledSigmaPainleveV (s : ℝ) (((n : ℝ) + 1)⁻¹)
        (finiteXi (n + 1) s) t) : Proposition1_6 := by
  refine ⟨theorem2_2.1, ?_⟩
  intro s μ hs hμ
  obtain ⟨T₁, hT₁, hreg, hreal, hz, hz'⟩ := xi_local_regularity_and_initial s μ hs hμ
  obtain ⟨T₂, hT₂, hjet⟩ := tendsto_finiteXi_jet s hs μ hμ
  obtain ⟨T₃, hT₃, heq⟩ := hV s hs
  let T := min T₁ (min T₂ T₃)
  have hT : 0 < T := lt_min hT₁ (lt_min hT₂ hT₃)
  have h₁ : T ≤ T₁ := min_le_left _ _
  have h₂ : T ≤ T₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : T ≤ T₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T, hT, fun t ht => hreg t ⟨ht.1, ht.2.trans h₁⟩, ?_, hz, hz'⟩
  intro t ht
  obtain ⟨him, hp⟩ := hreal t ⟨ht.1, ht.2.trans h₁⟩
  refine ⟨him, hp, ?_⟩
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst t
    simp [SigmaPainleveIII, hz, hz']
  · obtain ⟨h0, h1, h2⟩ := hjet t ⟨ht.1, ht.2.trans h₂⟩
    exact sigmaPainleveIII_of_scaled_limit _ t (fun n => finiteXi (n + 1) s) (xi μ)
      (heq t ⟨hpos, ht.2.trans h₃⟩) h0 h1 h2

end
end JointMoments
