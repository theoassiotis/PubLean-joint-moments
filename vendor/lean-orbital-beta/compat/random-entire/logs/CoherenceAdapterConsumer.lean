import OrbitalBetaRandomEntire.CoherenceAdapter

open MeasureTheory ProbabilityTheory OrbitalBeta OrbitalBeta.Draft
open OrbitalBeta.Foundations OrbitalBetaRandomEntire

example (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (b : OV.Tuple (n+2)) :
    (OV.Orbital.dixonAndersonKernel (n+1) θ hθ b).map ofTuple =
      dixonAnderson (.finite ⟨θ, hθ⟩) n (ofTuple b) :=
  native_dixonAnderson_map_ofTuple ⟨θ, hθ⟩ n b

example (θ : ℝ) (hθ : 0 < θ) (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw θ hθ M) :
    Coherent (dixonAnderson (.finite ⟨θ, hθ⟩)) (forgetLaw M) :=
  coherent_forgetLaw ⟨θ, hθ⟩ M hM

example (K : ℕ) :
    @Measurable OV.InterlacingArray Draft.Array (OV.Orbital.tailSigma K)
      (Draft.tailSigma K) forgetArray := measurable_forgetArray_tail K

#check native_dixonAnderson_map_ofTuple
#check coherent_forgetLaw
#print axioms rowPolynomial_ofTuple
#print axioms deletionPolynomial_ofTuple
#print axioms native_dixonAnderson_map_ofTuple
#print axioms native_measurable_row_tail
#print axioms measurable_forgetArray_tail
#print axioms forgetLaw
#print axioms forgetLaw_coe
#print axioms measurable_forgetLaw
#print axioms coherent_forgetLaw
