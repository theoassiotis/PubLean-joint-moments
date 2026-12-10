import ComparatorObjects
import JointMoments

open JointMoments Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
noncomputable section

namespace JointMomentsComparator

theorem pointLaw :
  ∀ s : ℝ, -(1 / 2 : ℝ) < s →
    ∃ μ : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s μ ∧
      (∀ ν : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s ν → ν = μ) ∧
      Measurable Configuration.principalValue ∧
      ∀ᵐ C ∂(μ : Measure Configuration), Tendsto C.cutoffSum atTop (𝓝 C.principalValue) :=
  huaPickrellPointLawExists

theorem theorem1_2 : (
  ∀ s : ℝ, -(1 / 2 : ℝ) < s →
    ∃ μ : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s μ ∧
      (∀ ν : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s ν → ν = μ) ∧
      Measurable Configuration.principalValue ∧
      ∀ᵐ C ∂(μ : Measure Configuration), Tendsto C.cutoffSum atTop (𝓝 C.principalValue)
  ) ∧
    ∀ (s h : ℝ) (μ : ProbabilityMeasure Configuration), -(1/2 : ℝ) < s → 0 ≤ h →
      h < s + 1/2 → IsHuaPickrellPointLaw s μ →
      Integrable (fun C => |C.principalValue| ^ (2 * h)) μ.toMeasure ∧
      0 < (barnesG (s+1)^2 / barnesG (2*s+1)) * (2:ℝ)^(-2*h) *
        (∫ C, |C.principalValue| ^ (2*h) ∂μ.toMeasure) ∧
      Tendsto (fun n : ℕ => jointMoment (n+1) s h / ((n:ℝ)+1)^(s^2+2*h)) atTop
        (𝓝 ((barnesG (s+1)^2 / barnesG (2*s+1)) * (2:ℝ)^(-2*h) *
          (∫ C, |C.principalValue| ^ (2*h) ∂μ.toMeasure))) :=
  JointMoments.theorem1_2

theorem theorem2_2 : (
  ∀ s : ℝ, -(1 / 2 : ℝ) < s →
    ∃ μ : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s μ ∧
      (∀ ν : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s ν → ν = μ) ∧
      Measurable Configuration.principalValue ∧
      ∀ᵐ C ∂(μ : Measure Configuration), Tendsto C.cutoffSum atTop (𝓝 C.principalValue)
  ) ∧
    ∀ (s : ℝ) (μ : ProbabilityMeasure Configuration), -(1/2 : ℝ) < s →
      IsHuaPickrellPointLaw s μ → ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => ∫ x : Row (n+1), f ((∑ i, x i) / (↑(n+1):ℝ)) ∂huaPickrell (n+1) s)
        atTop (𝓝 (∫ C, f C.principalValue ∂μ.toMeasure)) :=
  JointMoments.theorem2_2

theorem theorem2_4 : ∀ s : ℝ, -(1/2 : ℝ) < s →
    (∀ N : ℕ, 0 < N → jointMoment N s 0 =
      (barnesG ((N:ℝ)+2*s+1) * barnesG ((N:ℝ)+1) * barnesG (s+1)^2) /
        (barnesG ((N:ℝ)+s+1)^2 * barnesG (2*s+1))) ∧
    Tendsto (fun n : ℕ => jointMoment (n+1) s 0 / ((n:ℝ)+1)^(s^2))
      atTop (𝓝 (barnesG (s+1)^2 / barnesG (2*s+1))) :=
  JointMoments.theorem2_4

theorem proposition2_5_probabilityRange : ∀ (N : ℕ) (s h : ℝ), 0 < N → -(1/2 : ℝ) < s → -(1/2 : ℝ) < h → h < s+1/2 →
    let a := (2:ℝ)^((N:ℝ)^2+2*s*(N:ℝ)-2*h)/(2*Real.pi)^N
    let g := fun x : Row N => huaPickrellWeight s x * |∑ i, x i|^(2*h)
    Integrable g ∧ jointMoment N s h = a / (N.factorial:ℝ) * (∫ x, g x) ∧
      jointMoment N s h = a * (∫ x in {x : Row N | Antitone x}, g x) :=
  proposition2_5_huaPickrell_range

theorem proposition2_7 : ∀ (N : ℕ) (s h : ℝ), 0 < N → -(1/2 : ℝ) < s → -(1/2 : ℝ) < h → h < s+1/2 →
    Integrable (jointIntegrand s h) (unitaryHaar N) ∧
    Integrable (fun x : Row N => |∑ i, x i| ^ (2*h)) (huaPickrell N s) ∧
    jointMoment N s h = jointMoment N s 0 * (2:ℝ)^(-2*h) *
      (∫ x : Row N, |∑ i, x i|^(2*h) ∂huaPickrell N s) :=
  JointMoments.proposition2_7

theorem proposition1_4 : (
  ∀ s : ℝ, -(1 / 2 : ℝ) < s →
    ∃ μ : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s μ ∧
      (∀ ν : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s ν → ν = μ) ∧
      Measurable Configuration.principalValue ∧
      ∀ᵐ C ∂(μ : Measure Configuration), Tendsto C.cutoffSum atTop (𝓝 C.principalValue)
  ) ∧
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
  JointMoments.proposition1_4

theorem proposition1_6_of_centeredV : ∀ (hV : ∀ s : ℕ, 2 ≤ s → ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioc 0 T,
    ∀ᶠ n : ℕ in atTop, Objects.centeredV (s : ℝ) ((n : ℝ) + 1)
      (Objects.hankelXi (n + 1) s) (t / ((n : ℝ) + 1))),
  (
  ∀ s : ℝ, -(1 / 2 : ℝ) < s →
    ∃ μ : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s μ ∧
      (∀ ν : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s ν → ν = μ) ∧
      Measurable Configuration.principalValue ∧
      ∀ᵐ C ∂(μ : Measure Configuration), Tendsto C.cutoffSum atTop (𝓝 C.principalValue)
  ) ∧
    ∀ (s : ℕ) (μ : ProbabilityMeasure Configuration), 2 ≤ s → IsHuaPickrellPointLaw (s:ℝ) μ →
    let φ := fun t : ℝ => ∫ C, Complex.exp (Complex.I * ((t*C.principalValue/2:ℝ):ℂ)) ∂μ.toMeasure
    let g := fun t : ℝ => t * deriv (fun u => Real.log (φ u).re) t
    ∃ T : ℝ, 0 < T ∧ (∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 g t) ∧
      (∀ t ∈ Icc 0 T, (φ t).im = 0 ∧ 0 < (φ t).re ∧
        (t * deriv (deriv g) t)^2 = -4*t*(deriv g t)^3 +
          (4*(s:ℝ)^2+4*g t)*(deriv g t)^2+t*deriv g t-g t) ∧
      g 0 = 0 ∧ deriv g 0 = 0 :=
  fun hV => proposition1_6_of_hankel_centeredSigmaV hV

theorem secondMoment : ∀ (s : ℝ), 1 / 2 < s → ∀ (μ : ProbabilityMeasure Configuration),
    IsHuaPickrellPointLaw s μ →
    Integrable (fun C => C.principalValue ^ 2) μ.toMeasure ∧
    (∫ C, C.principalValue ^ 2 ∂μ.toMeasure) = 1 / (4 * s ^ 2 - 1) :=
  principalSecondMoment_eq

theorem lemma2_6 : ∀ (N : ℕ) (s : ℝ), 0 < N → -(1 / 2 : ℝ) < s →
    huaPickrellNormalizer N s =
      (2 * Real.pi) ^ N * (2 : ℝ) ^ (-((N : ℝ) ^ 2) - 2 * s * (N : ℝ)) * jointMoment N s 0 :=
  JointMoments.lemma2_6

theorem proposition2_10 : ∀ (s h : ℝ) (μ : ProbabilityMeasure Configuration)
    (hs : -(1 / 2 : ℝ) < s) (hh : 0 ≤ h) (hhs : h < s + 1 / 2)
    (hμ : IsHuaPickrellPointLaw s μ)
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (∫ x in {x : Row (n + 1) | R < |normalizedTrace x| ^ (2 * h)},
        |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s) ≤ ε),
    Tendsto (fun n : ℕ => jointMoment (n + 1) s h /
      ((n : ℝ) + 1) ^ (s ^ 2 + 2 * h)) atTop (𝓝 ((barnesG (s+1)^2 / barnesG (2*s+1)) * (2:ℝ)^(-2*h) *
        (∫ C, |C.principalValue| ^ (2*h) ∂μ.toMeasure))) :=
  JointMoments.proposition2_10

theorem proposition2_11 : ∀ (s : ℝ), -(1 / 2 : ℝ) < s →
    ∃ ρ : ProbabilityMeasure (ℕ → ℝ),
      (∀ n : ℕ, ∀ σ : Equiv.Perm (Fin (n + 1)),
        ((ρ.toMeasure.map (fun x (i : Fin (n+1)) => x i.val)).map (fun x => x ∘ σ)) =
          ρ.toMeasure.map (fun x (i : Fin (n+1)) => x i.val)) ∧
      (∀ i : ℕ, ρ.toMeasure.map (fun x => x i) = volume.withDensity (fun x : ℝ =>
        ENNReal.ofReal (Real.Gamma (s + 1) / (Real.sqrt Real.pi * Real.Gamma (s + 1 / 2)) *
          (1 + x ^ 2) ^ (-s - 1)))) ∧
      (∀ n : ℕ, ρ.toMeasure.map (fun x => ∑ i : Fin (n + 1), x i.val) =
        (huaPickrell (n + 1) s).map traceSum) :=
  by
  intro s hs
  obtain ⟨P, hP⟩ := exists_huaPickrell_matrix_law s hs
  let ρ := P.map infiniteRealDiagonal
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro n σ
    exact huaPickrellDiagonal_exchangeable_prefix hP n σ
  · intro i
    rw [← pearsonIV_eq_density s hs]
    exact map_huaPickrellDiagonal_coordinate hP i
  · intro n
    have h := map_huaPickrellDiagonal_traceSum hP n
    rw [Measure.map_map (by unfold traceSum; fun_prop)
      (OrbitalBeta.Foundations.measurable_initialCoordinates n)] at h
    exact h

theorem lemma2_13 : ∀ (s h R : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (hh : h < s + 1 / 2) (hR : 0 < R),
    (∫⁻ x in {x : ℝ | R ≤ |x|},
      ENNReal.ofReal (|x| ^ (2 * h) * huaPickrellKernel s x x)) < ∞ ∧
    (∫⁻ x in {x : ℝ | |x| < R},
      ENNReal.ofReal (x ^ 2 * huaPickrellKernel s x x)) < ∞ :=
  JointMoments.lemma2_13

theorem lemma2_14 : ∀ (s : ℝ), -(1 / 2 : ℝ) < s → ∀ (μ : ProbabilityMeasure Configuration),
    IsHuaPickrellPointLaw s μ → ¬ Configuration.principalValue =ᵐ[μ.toMeasure] 0 :=
  JointMoments.lemma2_14

theorem equation27_uniformJet : ∀ (s : ℕ) (hs : 2 ≤ s) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw (s : ℝ) μ),
    ∃ T : ℝ, 0 < T ∧
      TendstoUniformlyOn (fun n => Objects.finiteXi (n + 1) s) (xi μ) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n => deriv (Objects.finiteXi (n + 1) s)) (deriv (xi μ)) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n => deriv (deriv (Objects.finiteXi (n + 1) s)))
        (deriv (deriv (xi μ))) atTop (Icc 0 T) :=
  tendstoUniformlyOn_finiteXi_jet

end JointMomentsComparator
