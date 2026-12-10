import OrbitalBetaRandomEntire.EnsembleApplicationAdapter
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open OrbitalBetaRandomEntire OV.Ensembles

example (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ∃! M : ProbabilityMeasure OV.InterlacingArray,
      OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∀ N, OV.Orbital.rowLaw M N = huaPickrellRow β hβ.le s N :=
  existsUnique_nativeHuaPickrellArrayLaw β hβ s
example (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ∃! M : ProbabilityMeasure OV.InterlacingArray,
      OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∀ N, OV.Orbital.rowLaw M N = inverseLaguerreRow β hβ.le η N :=
  existsUnique_nativeInverseLaguerreArrayLaw β hβ η
example (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    (∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ s : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a)) ∧
    (∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ s : Measure OV.InterlacingArray),
      Tendsto (nativeScaledCharacteristicMap a) atTop (𝓝 (nativeEntireLimit a))) :=
  ⟨nativeHuaPickrell_ae_conditions β hβ s, nativeHuaPickrell_ae_tendsto_function β hβ s⟩
example (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    (∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ η : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a)) ∧
    (∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ η : Measure OV.InterlacingArray),
      Tendsto (nativeScaledCharacteristicMap a) atTop (𝓝 (nativeEntireLimit a))) :=
  ⟨nativeInverseLaguerre_ae_conditions β hβ η, nativeInverseLaguerre_ae_tendsto_function β hβ η⟩
example (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    (nativeHuaPickrellEntireLaw β hβ s : Measure C(ℂ,ℂ)) =
      Measure.map OV.EContinuous
        (nativeArrayRecoveredBoundaryLaw (nativeHuaPickrellArrayLaw β hβ s) : Measure OV.Parameters) :=
  nativeHuaPickrellEntireLaw_eq β hβ s
example (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    (nativeInverseLaguerreEntireLaw β hβ η : Measure C(ℂ,ℂ)) =
      Measure.map OV.EContinuous
        (nativeArrayRecoveredBoundaryLaw (nativeInverseLaguerreArrayLaw β hβ η) : Measure OV.Parameters) :=
  nativeInverseLaguerreEntireLaw_eq β hβ η

#print axioms OrbitalBetaRandomEntire.ensembleTheta
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw_coherent
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw_coherent
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw_rowLaw
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw_rowLaw
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw_unique
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw_unique
#print axioms OrbitalBetaRandomEntire.existsUnique_nativeHuaPickrellArrayLaw
#print axioms OrbitalBetaRandomEntire.existsUnique_nativeInverseLaguerreArrayLaw
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw_rowMeasure
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw_rowMeasure
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrell_ae_conditions
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerre_ae_conditions
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrell_ae_tendsto_function
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerre_ae_tendsto_function
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellEntireLaw
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreEntireLaw
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellEntireLaw_eq
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreEntireLaw_eq
