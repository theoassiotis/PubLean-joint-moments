import ISDE.EquilibriumDensityLimit
import ISDE.Finite.MatrixDufresneReduction
import ISDE.Finite.NativeInverseLaguerreBoundary

/-! The finite and boundary normalizations in Proposition 3.16. The two
external inputs are stated at their own native scales. -/

open Filter MeasureTheory
open scoped NNReal

namespace ISDE

open ISDE.Finite OV.Ensembles

/-- The needed characterization from Assiotis (2019), Theorem 1.6, of
the coherent factor-two inverse-Wishart boundary law. -/
def NativeInverseWishartBesselIdentification (η : ILParameter) : Prop :=
  let μ := nativeInverseLaguerrePositiveBoundary η
  IsInverseBessel η.value (particleLaw μ) ∧ ∀ᵐ a ∂μ.toMeasure, MassIsExact a

theorem finiteMatrixHalfGramEquilibrium_eq_nativePositiveRow_half
    {η : ILParameter} {N : ℕ} {hN : 0 < N}
    (hD : ComplexDufresneInverseLaguerreAt η.value N hN η.admissible) :
    finiteMatrixHalfGramEquilibrium η.value N hN η.admissible =
      (nativeInverseLaguerrePositiveRow η N).map (dilateFiniteRow (1 / 2)) := by
  let d : ℝ≥0 := 1 / 2
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe isClosed_orderedNonnegative.measurableSet).map_injective
  change (finiteMatrixHalfGramEquilibrium η.value N hN η.admissible).toMeasure.map Subtype.val =
    ((nativeInverseLaguerrePositiveRow η N).toMeasure.map (dilateFiniteRow d)).map Subtype.val
  have h : (Subtype.val ∘ dilateFiniteRow (N := N) d) =
      (fun x : Fin N → ℝ => (1 / 2 : ℝ) • x) ∘ Subtype.val := by
    funext x i
    change (↑d : ℝ) * x.val i = (1 / 2 : ℝ) * x.val i
    norm_num [d]
  have hm : Measurable (fun x : Fin N → ℝ => (1 / 2 : ℝ) • x) :=
    measurable_const_smul _
  rw [Measure.map_map measurable_subtype_coe (continuous_dilateFiniteRow d).measurable, h,
    ← Measure.map_map hm measurable_subtype_coe, nativeInverseLaguerrePositiveRow_map_val,
    Measure.map_map hm OV.Tuple.measurable_x]
  exact finiteMatrixHalfGramEquilibrium_eq_nativeInverseLaguerreRow_map_half hD

/-- At the level of enhanced boundary laws, the physical finite densities
identify the half-Gram equilibrium as the half dilation of the native law. -/
theorem halfGramBoundary_eq_native_halfDilation {η : ILParameter}
    (hD : ∀ n : ℕ, ComplexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible) :
    inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible =
      (nativeInverseLaguerrePositiveBoundary η).map (dilateEnhanced (1 / 2)) :=
  inverseLaguerreBoundaryHalfGramEquilibrium_eq_dilation_of_finite η.admissible
    (fun n => nativeInverseLaguerrePositiveRow η (n+1)) (1 / 2)
    (fun n => (finiteMatrixHalfGramEquilibrium_eq_nativePositiveRow_half (hD n)).symm)
    (tendsto_nativeInverseLaguerrePositiveRow_embedUnscaled η)

/-- Given the cited description, the existing factor-eight object is
the native coherent boundary law. -/
theorem nativeInverseLaguerrePositiveBoundary_eq_besselEquilibrium {η : ILParameter}
    (hW : NativeInverseWishartBesselIdentification η) (M : BesselEquilibrium η.value) :
    nativeInverseLaguerrePositiveBoundary η = M.enhanced :=
  M.enhanced_unique _ ⟨hW.2, M.inverseBessel_unique _ hW.1⟩

/-- Construction of the factor-eight equilibrium object from the cited
description and uniqueness of its particle law. -/
noncomputable def nativeBesselEquilibrium_of_description {η : ILParameter}
    (hW : NativeInverseWishartBesselIdentification η)
    (hUnique : ∀ ν, IsInverseBessel η.value ν →
      ν = particleLaw (nativeInverseLaguerrePositiveBoundary η)) :
    BesselEquilibrium η.value where
  inverseBessel := particleLaw (nativeInverseLaguerrePositiveBoundary η)
  enhanced := nativeInverseLaguerrePositiveBoundary η
  inverseBessel_spec := hW.1
  inverseBessel_unique := hUnique
  enhanced_spec := ⟨hW.2, rfl⟩
  enhanced_unique _ h := isEquilibriumLift_unique h ⟨hW.2, rfl⟩

/-- Under the two exact reference inputs, the physical equilibrium and
the printed factor-eight lift are distinct. -/
theorem halfGramBoundary_ne_printedBessel {η : ILParameter}
    (hD : ∀ n : ℕ, ComplexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible)
    (hW : NativeInverseWishartBesselIdentification η) (M : BesselEquilibrium η.value) :
    inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible ≠ M.enhanced := by
  rw [halfGramBoundary_eq_native_halfDilation hD,
    nativeInverseLaguerrePositiveBoundary_eq_besselEquilibrium hW M]
  exact inverseBesselEquilibrium_ne_halfDilation M

/-- The same reference inputs give the scale-four factorial correlations
and exact mass for the physical equilibrium. -/
theorem halfGramBoundary_has_scaleFour_correlations {η : ILParameter}
    (hD : ∀ n : ℕ, ComplexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible)
    (hW : NativeInverseWishartBesselIdentification η) :
    let μ := inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible
    IsInverseBesselAt 4 η.value (particleLaw μ) ∧ ∀ᵐ a ∂μ.toMeasure, MassIsExact a := by
  dsimp only
  rw [halfGramBoundary_eq_native_halfDilation hD]
  have h := isEquilibriumLift_map_dilate
    (ν := particleLaw (nativeInverseLaguerrePositiveBoundary η)) ⟨hW.2, rfl⟩ (1 / 2)
  rw [h.2]
  refine ⟨?_, h.1⟩
  have hScale : (↑(1 / 2 : ℝ≥0) : ℝ) * 8 = 4 := by norm_num
  rw [← hScale]
  exact isInverseBesselAt_map_dilate
    ((isInverseBesselAt_eight_iff _ _).mpr hW.1) (1 / 2) (by norm_num)

end ISDE
