import JointMoments
import ISDE.Intertwiners.HuaPickrellExplicitEquilibrium

open JointMoments Filter MeasureTheory Set
open scoped Topology BigOperators
noncomputable section

def VerifiedPointLaw : Prop :=
  ∀ s : ℝ, -(1 / 2 : ℝ) < s →
    ∃ μ : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s μ ∧
      (∀ ν : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s ν → ν = μ) ∧
      Measurable Configuration.principalValue ∧
      ∀ᵐ C ∂(μ : Measure Configuration), Tendsto C.cutoffSum atTop (𝓝 C.principalValue)

example : VerifiedPointLaw := huaPickrellPointLawExists

example : VerifiedPointLaw ∧
    ∀ (s h : ℝ) (μ : ProbabilityMeasure Configuration), -(1/2 : ℝ) < s → 0 ≤ h →
      h < s + 1/2 → IsHuaPickrellPointLaw s μ →
      Integrable (fun C => |C.principalValue| ^ (2 * h)) μ.toMeasure ∧
      0 < (barnesG (s+1)^2 / barnesG (2*s+1)) * (2:ℝ)^(-2*h) *
        (∫ C, |C.principalValue| ^ (2*h) ∂μ.toMeasure) ∧
      Tendsto (fun n : ℕ => jointMoment (n+1) s h / ((n:ℝ)+1)^(s^2+2*h)) atTop
        (𝓝 ((barnesG (s+1)^2 / barnesG (2*s+1)) * (2:ℝ)^(-2*h) *
          (∫ C, |C.principalValue| ^ (2*h) ∂μ.toMeasure))) := theorem1_2

example : VerifiedPointLaw ∧
    ∀ (s : ℝ) (μ : ProbabilityMeasure Configuration), -(1/2 : ℝ) < s →
      IsHuaPickrellPointLaw s μ → ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => ∫ x : Row (n+1), f ((∑ i, x i) / (↑(n+1):ℝ)) ∂huaPickrell (n+1) s)
        atTop (𝓝 (∫ C, f C.principalValue ∂μ.toMeasure)) := theorem2_2

example : ∀ s : ℝ, -(1/2 : ℝ) < s →
    (∀ N : ℕ, 0 < N → jointMoment N s 0 =
      (barnesG ((N:ℝ)+2*s+1) * barnesG ((N:ℝ)+1) * barnesG (s+1)^2) /
        (barnesG ((N:ℝ)+s+1)^2 * barnesG (2*s+1))) ∧
    Tendsto (fun n : ℕ => jointMoment (n+1) s 0 / ((n:ℝ)+1)^(s^2))
      atTop (𝓝 (barnesG (s+1)^2 / barnesG (2*s+1))) := theorem2_4

example : ∀ (N : ℕ) (s h : ℝ), 0 < N → -(1/2 : ℝ) < s → -(1/2 : ℝ) < h → h < s+1/2 →
    let a := (2:ℝ)^((N:ℝ)^2+2*s*(N:ℝ)-2*h)/(2*Real.pi)^N
    let g := fun x : Row N => huaPickrellWeight s x * |∑ i, x i|^(2*h)
    Integrable g ∧ jointMoment N s h = a / (N.factorial:ℝ) * (∫ x, g x) ∧
      jointMoment N s h = a * (∫ x in {x : Row N | Antitone x}, g x) :=
  proposition2_5_huaPickrell_range

example : ∀ (N : ℕ) (s h : ℝ), 0 < N → -(1/2 : ℝ) < s → -(1/2 : ℝ) < h → h < s+1/2 →
    Integrable (jointIntegrand s h) (unitaryHaar N) ∧
    Integrable (fun x : Row N => |∑ i, x i| ^ (2*h)) (huaPickrell N s) ∧
    jointMoment N s h = jointMoment N s 0 * (2:ℝ)^(-2*h) *
      (∫ x : Row N, |∑ i, x i|^(2*h) ∂huaPickrell N s) := proposition2_7

example : VerifiedPointLaw ∧
    (∀ (s : ℝ) (h : ℕ) (μ : ProbabilityMeasure Configuration),
      0 < h → (h : ℝ) - 1/2 < s → IsHuaPickrellPointLaw s μ →
      Integrable (fun C => C.principalValue^(2*h)) μ.toMeasure ∧
      (∫ C, C.principalValue^(2*h) ∂μ.toMeasure) =
        (1/((2*h).factorial:ℝ)) * ∑ k ∈ Finset.Icc 1 (2*h),
          (-1:ℝ)^(2*h-k) * ((2*h).choose k:ℝ) *
          (∫ x : Row k, (∑ i, x i)^(2*h) ∂huaPickrell k s)) ∧
    (∀ N h : ℕ, 0 < N → 0 < h → ∃ P Q : Polynomial ℝ,
      ∀ s : ℝ, (h:ℝ)-1/2 < s → Integrable (fun x : Row N => (∑ i, x i)^(2*h)) (huaPickrell N s) ∧
      Q.eval s ≠ 0 ∧ (∫ x : Row N, (∑ i, x i)^(2*h) ∂huaPickrell N s) = P.eval s / Q.eval s) :=
  proposition1_4

def VerifiedPropOneSix : Prop := VerifiedPointLaw ∧
    ∀ (s : ℕ) (μ : ProbabilityMeasure Configuration), 2 ≤ s → IsHuaPickrellPointLaw (s:ℝ) μ →
    let φ := fun t : ℝ => ∫ C, Complex.exp (Complex.I * ((t*C.principalValue/2:ℝ):ℂ)) ∂μ.toMeasure
    let g := fun t : ℝ => t * deriv (fun u => Real.log (φ u).re) t
    ∃ T : ℝ, 0 < T ∧ (∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 g t) ∧
      (∀ t ∈ Icc 0 T, (φ t).im = 0 ∧ 0 < (φ t).re ∧
        (t * deriv (deriv g) t)^2 = -4*t*(deriv g t)^3 +
          (4*(s:ℝ)^2+4*g t)*(deriv g t)^2+t*deriv g t-g t) ∧
      g 0 = 0 ∧ deriv g 0 = 0

example (hV : ∀ s : ℕ, 2 ≤ s → ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioc 0 T,
    ∀ᶠ n : ℕ in atTop, basorCenteredSigmaV (s : ℝ) ((n : ℝ) + 1)
      (finiteCauchyHankelXi (n + 1) s) (t / ((n : ℝ) + 1))) : VerifiedPropOneSix :=
  proposition1_6_of_hankel_centeredSigmaV hV

example (N : ℕ) : IsProbabilityMeasure (unitaryHaar N) := inferInstance
example (N : ℕ) : (unitaryHaar N).IsHaarMeasure := inferInstance
example (N : ℕ) (s : ℝ) (hN : 0 < N) (hs : -(1/2:ℝ) < s) :
    IsProbabilityMeasure (huaPickrell N s) := huaPickrellFiniteLaw N s hN hs

#print axioms theorem1_2
#print axioms theorem2_2
#print axioms theorem2_4
#print axioms proposition1_4
#print axioms proposition2_5_huaPickrell_range
#print axioms proposition2_7
#print axioms proposition1_6_of_hankel_centeredSigmaV
#print axioms huaPickrellPointLawExists
#print axioms huaPickrellKernel_eq_qiu
#print axioms huaPickrellFiniteLaw
#print axioms map_isde_signedRow_eq_huaPickrell
#print axioms unitaryModifiedCharacteristic_eq_phased_det
#print axioms unitaryHaar_derivative_zero_eq_zero
#print axioms huaPickrell_measure_traceSum_zero_eq_zero
#print axioms ISDE.huaPickrellOrderedPointLaw_spec

example {s : ℝ} {μ : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (k : ℕ) (f : Row k → ℝ) (hk : 0 < k) (hf : Measurable f)
    (hbound : ∃ M : ℝ, ∀ z, |f z| ≤ M) (hc : IsCompact (tsupport f))
    (hp : ∀ z ∈ tsupport f, ∀ i, z i ≠ 0) :
    ∃ (ε R : ℝ) (hε : 0 < ε),
      (∀ z, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → f z = 0) ∧
      Integrable (fun C => C.factorialStatistic k ε hε f) μ.toMeasure ∧
      Integrable (fun z => f z * (Matrix.of fun i j => huaPickrellKernel s (z i) (z j)).det) ∧
      (∫ C, C.factorialStatistic k ε hε f ∂μ.toMeasure) =
        ∫ z, f z * (Matrix.of fun i j => huaPickrellKernel s (z i) (z j)).det := by
  let K : Set ℝ := ⋃ i : Fin k, (fun z : Row k => |z i|) '' tsupport f
  have hK : IsCompact K := isCompact_iUnion fun i =>
    hc.image (continuous_abs.comp (continuous_apply i))
  have hpos (x : ℝ) (hx : x ∈ K) : 0 < x := by
    obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    exact abs_pos.mpr (hp z hz i)
  have hex : ∃ (ε R : ℝ), 0 < ε ∧ ∀ x ∈ K, ε < x ∧ x < R := by
    by_cases hn : K.Nonempty
    · obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hn continuous_id.continuousOn
      obtain ⟨b, hb, hbmax⟩ := hK.exists_isMaxOn hn continuous_id.continuousOn
      have hpa := hpos a ha
      refine ⟨a / 2, b + 1, by linarith, ?_⟩
      intro x hx
      have hl : a / 2 < a := by linarith
      have hu : b < b + 1 := by linarith
      exact ⟨lt_of_lt_of_le hl (hamin hx), lt_of_le_of_lt (hbmax hx) hu⟩
    · exact ⟨1, 2, by norm_num, fun x hx => (hn ⟨x, hx⟩).elim⟩
  obtain ⟨ε, R, hε, he⟩ := hex
  have hsupp (z : Row k) (hz : ¬ ∀ i, ε < |z i| ∧ |z i| < R) : f z = 0 := by
    by_contra hn
    apply hz
    intro i
    exact he _ (Set.mem_iUnion.mpr ⟨i, z, subset_tsupport f hn, rfl⟩)
  exact ⟨ε, R, hε, hsupp,
    ((isAnnularDeterminantalLaw_huaPickrellKernel_iff s μ).mpr hμ).signed_test
      k ε R hε f hk hf hbound hsupp⟩

example (s : ℝ) (hs : -(1/2 : ℝ) < s) :
    ∀ᵐ ω ∂(realBoundaryEquilibrium s hs).toMeasure,
    ISDE.IsStrict (ISDE.huaPickrellOrderedRows ω).1 ∧
    ISDE.IsStrict (ISDE.huaPickrellOrderedRows ω).2 ∧
    (configurationFromISDE ω).points = Set.range (ISDE.huaPickrellSignedPoint ω) := by
  have hD : ISDE.IsHuaPickrellDeterminantal s (realBoundaryEquilibrium s hs).toMeasure :=
    ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith)
  filter_upwards [hD.ae_orderedRows_strict (by linarith), ae_configurationFromISDE_eq_raw hD] with ω hω hR
  refine ⟨hω.1, hω.2, ?_⟩
  rw [hR]
  change Set.range (ISDE.huaPickrellSignedPoint ω) \ {0} = _
  ext x
  constructor
  · exact fun hx => hx.1
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    rw [Set.mem_singleton_iff]
    cases i with
    | inl i => exact (hω.1.2 i).ne'
    | inr i => exact neg_ne_zero.mpr (hω.2.2 i).ne'

example (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    Tendsto (fun n : ℕ =>
      ProbabilityMeasure.map
        (⟨huaPickrell (n + 1) s, huaPickrellFiniteLaw (n + 1) s (Nat.succ_pos n) hs⟩ :
          ProbabilityMeasure (Row (n + 1))) normalizedTrace) atTop
      (𝓝 ((huaPickrellConfiguration s hs).map Configuration.principalValue)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hn (n : ℕ) : Measurable (normalizedTrace : Row (n + 1) → ℝ) := by
    unfold normalizedTrace traceSum
    fun_prop
  change Tendsto
    (fun n : ℕ => ∫ x, f x ∂(huaPickrell (n + 1) s).map normalizedTrace) atTop
    (𝓝 (∫ x, f x ∂(huaPickrellConfiguration s hs).toMeasure.map Configuration.principalValue))
  rw [integral_map Configuration.measurable_principalValue.aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  exact (tendsto_normalizedTrace_principalValue_configuration s hs f).congr fun n =>
    (integral_map (hn n).aemeasurable f.continuous.measurable.aestronglyMeasurable).symm

example (s : ℝ) (μ : ProbabilityMeasure Configuration) : limitingMoment μ s 0 = barnesConstant s := by
  simp [limitingMoment, principalRpowMoment]
