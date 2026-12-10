import OV.HuaPickrellConsistency
import OV.InverseLaguerreConsistency
open MeasureTheory ProbabilityTheory
open OV OV.Orbital OV.Ensembles
example (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    CoherentRows (β / 2) (div_pos hβ (by norm_num)) (huaPickrellRow β hβ.le s) :=
  huaPickrell_consistent β hβ s
example (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    CoherentRows (β / 2) (div_pos hβ (by norm_num)) (inverseLaguerreRow β hβ.le η) :=
  inverseLaguerre_consistent β hβ η
example (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ∀ N, FinitePositiveMass (hpUnnormalized β s.value N) :=
  (canonicalHuaPickrellInput β hβ s).mass
example (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ∀ N, FinitePositiveMass (ilUnnormalized β η.value N) :=
  (canonicalInverseLaguerreInput β hβ η).mass
#print axioms OV.Ensembles.huaPickrell_consistent
#print axioms OV.Ensembles.canonicalHuaPickrellInput
#print axioms OV.Ensembles.hpAdjacentConstant_pos_finite
#print axioms OV.Ensembles.inverseLaguerre_consistent
#print axioms OV.Ensembles.canonicalInverseLaguerreInput
#print axioms OV.Ensembles.hpUnnormalized_mass
#print axioms OV.Ensembles.ilUnnormalized_mass
#print axioms OV.Ensembles.huaPickrell_raw_comp
#print axioms OV.Ensembles.inverseLaguerre_raw_comp
