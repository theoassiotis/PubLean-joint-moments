import JointMoments.ExteriorSecondMoment
import JointMoments.DeterminantalLawFromMarkedProducts
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Finite factorial measures in a bounded annulus and extension of rectangular
correlation tests. The tuple measure counts ordered injective tuples. -/
open Filter MeasureTheory Set
open scoped ENNReal BigOperators
namespace JointMoments
noncomputable section

/-- The open annulus used in the exact factorial specification. -/
def factorialAnnulus (ε R : ℝ) : Set ℝ := {x | ε < |x| ∧ |x| < R}
def factorialTupleAnnulus (k : ℕ) (ε R : ℝ) : Set (Row k) :=
  Set.univ.pi (fun _ => factorialAnnulus ε R)

private theorem measurableSet_factorialAnnulus (ε R : ℝ) : MeasurableSet (factorialAnnulus ε R) :=
  (isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet
private theorem measurableSet_factorialTupleAnnulus (k : ℕ) (ε R : ℝ) :
    MeasurableSet (factorialTupleAnnulus k ε R) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_factorialAnnulus ε R)

private def annularTupleFinset (k : ℕ) (ε R : ℝ) (hε : 0 < ε) (C : Configuration) : Finset (Row k) := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin k => C.tail ε hε)).filter Function.Injective).filter
    (fun z => z ∈ factorialTupleAnnulus k ε R)

private theorem factorialStatistic_eq_annular_sum (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) (f : Row k → ℝ)
    (hfs : ∀ z, z ∉ factorialTupleAnnulus k ε R → f z = 0) :
    C.factorialStatistic k ε hε f = ∑ z ∈ annularTupleFinset k ε R hε C, f z := by
  classical
  unfold Configuration.factorialStatistic annularTupleFinset
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : z ∈ factorialTupleAnnulus k ε R
  · simp [h]
  · simp [h, hfs z h]

/-- The actual finite counting measure of ordered injective annular tuples. -/
def annularFactorialCountingMeasure (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) : Measure (Row k) :=
  Measure.count.restrict (annularTupleFinset k ε R hε C : Set (Row k))

instance annularFactorialCountingMeasure_finite (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) : IsFiniteMeasure (annularFactorialCountingMeasure k ε R hε C) := by
  constructor
  simp only [annularFactorialCountingMeasure, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Measure.count_apply_finset]
  exact ENNReal.natCast_lt_top _

private theorem countingMeasure_apply (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) (B : Set (Row k)) (hB : MeasurableSet B) :
    annularFactorialCountingMeasure k ε R hε C B =
      ENNReal.ofReal (C.factorialStatistic k ε hε
        ((factorialTupleAnnulus k ε R ∩ B).indicator (fun _ => 1))) := by
  classical
  rw [factorialStatistic_eq_annular_sum k ε R hε C _ (fun z hz => by simp [hz])]
  rw [annularFactorialCountingMeasure, Measure.restrict_apply hB]
  let S := annularTupleFinset k ε R hε C
  have he : B ∩ (S : Set (Row k)) = ((S.filter (fun z => z ∈ B) : Finset (Row k)) : Set (Row k)) := by
    ext z; simp [and_comm]
  rw [he, Measure.count_apply_finset]
  have hs : (∑ z ∈ S, (factorialTupleAnnulus k ε R ∩ B).indicator (fun _ => (1:ℝ)) z) =
      ((S.filter (fun z => z ∈ B)).card : ℝ) := by
    calc
      _ = ∑ z ∈ S, if z ∈ B then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro z hz
        have hw : z ∈ factorialTupleAnnulus k ε R := (Finset.mem_filter.mp hz).2
        simp [Set.indicator, hw]
      _ = _ := by simp
  change _ = ENNReal.ofReal (∑ z ∈ S, _)
  rw [hs]
  simp

theorem measurable_annularFactorialCountingMeasure (k : ℕ) (ε R : ℝ) (hε : 0 < ε) :
    Measurable (annularFactorialCountingMeasure k ε R hε) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [countingMeasure_apply k ε R hε _ B hB]
  apply Measurable.ennreal_ofReal
  apply Configuration.measurable_factorialStatistic k ε R hε
  · exact measurable_const.indicator ((measurableSet_factorialTupleAnnulus k ε R).inter hB)
  · intro z hz
    have hn : z ∉ factorialTupleAnnulus k ε R := by simpa [factorialTupleAnnulus, factorialAnnulus] using hz
    simp [hn]

/-- Expected finite factorial counting measure on one common annulus. -/
def annularFactorialMeasure (ν : Measure Configuration) (k : ℕ) (ε R : ℝ) (hε : 0 < ε) :
    Measure (Row k) := ν.bind (annularFactorialCountingMeasure k ε R hε)

/-- Its Lebesgue integral is the actual nonnegative factorial statistic. -/
theorem lintegral_annularFactorialMeasure (ν : Measure Configuration)
    (k : ℕ) (ε R : ℝ) (hε : 0 < ε) (f : Row k → ℝ) (hf : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hfs : ∀ z, z ∉ factorialTupleAnnulus k ε R → f z = 0) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂annularFactorialMeasure ν k ε R hε) =
      ∫⁻ C, ENNReal.ofReal (C.factorialStatistic k ε hε f) ∂ν := by
  rw [annularFactorialMeasure, Measure.lintegral_bind
    (measurable_annularFactorialCountingMeasure k ε R hε).aemeasurable hf.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro C
  rw [annularFactorialCountingMeasure, lintegral_finset,
    factorialStatistic_eq_annular_sum k ε R hε C f hfs,
    ENNReal.ofReal_sum_of_nonneg (fun z _ => hf₀ z)]
  simp


/-- An indicator of a rectangular product, with value one inside. -/
def annularRectangleTest {k : ℕ} (S : Fin k → Set ℝ) : Row k → ℝ :=
  (Set.univ.pi S).indicator (fun _ => 1)

private theorem factorialStatistic_nonneg (C : Configuration) (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : Row k → ℝ) (hf : ∀ z, 0 ≤ f z) : 0 ≤ C.factorialStatistic k ε hε f :=
  Finset.sum_nonneg (fun z _ => hf z)

/-- Rectangular indicators determine all bounded nonnegative tests on one
fixed annulus. Both integrability conclusions are part of the result. -/
theorem annular_factorial_extension (ν : Measure Configuration) (k : ℕ) (ε R : ℝ)
    (hε : 0 < ε) (ρ : Row k → ℝ) (hρm : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z)
    (hrect : ∀ (S : Fin k → Set ℝ), (∀ i, MeasurableSet (S i)) →
      (∀ i, S i ⊆ factorialAnnulus ε R) →
      Integrable (fun C => C.factorialStatistic k ε hε (annularRectangleTest S)) ν ∧
      Integrable (fun z => annularRectangleTest S z * ρ z) ∧
      (∫ C, C.factorialStatistic k ε hε (annularRectangleTest S) ∂ν) =
        ∫ z, annularRectangleTest S z * ρ z)
    (f : Row k → ℝ) (hfm : Measurable f) (hf₀ : ∀ z, 0 ≤ f z)
    (hfB : ∃ M : ℝ, ∀ z, f z ≤ M)
    (hfs : ∀ z, z ∉ factorialTupleAnnulus k ε R → f z = 0) :
    Integrable (fun C => C.factorialStatistic k ε hε f) ν ∧
      Integrable (fun z => f z * ρ z) ∧
      (∫ C, C.factorialStatistic k ε hε f ∂ν) = ∫ z, f z * ρ z := by
  classical
  let W := factorialTupleAnnulus k ε R
  have hW : MeasurableSet W := measurableSet_factorialTupleAnnulus k ε R
  let w : Row k → ℝ := W.indicator (fun _ => 1)
  have hw₀ (z : Row k) : 0 ≤ w z := Set.indicator_nonneg (fun _ _ => by norm_num) _
  obtain ⟨hstat, hdens, _⟩ := hrect (fun _ => factorialAnnulus ε R)
    (fun _ => measurableSet_factorialAnnulus ε R) (fun _ => Subset.rfl)
  change Integrable (fun C => C.factorialStatistic k ε hε w) ν at hstat
  change Integrable (fun z => w z * ρ z) at hdens
  let η := annularFactorialMeasure ν k ε R hε
  let ξ : Measure (Row k) := volume.withDensity (fun z => ENNReal.ofReal (w z * ρ z))
  have hξm : Measurable (fun z => ENNReal.ofReal (w z * ρ z)) :=
    ((measurable_const.indicator hW).mul hρm).ennreal_ofReal
  have hηmass : η univ = ENNReal.ofReal (∫ C, C.factorialStatistic k ε hε w ∂ν) := by
    rw [show η = ν.bind (annularFactorialCountingMeasure k ε R hε) from rfl,
      Measure.bind_apply MeasurableSet.univ (measurable_annularFactorialCountingMeasure k ε R hε).aemeasurable]
    simp_rw [countingMeasure_apply k ε R hε _ univ MeasurableSet.univ, inter_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hstat
      (Eventually.of_forall fun C => factorialStatistic_nonneg C k ε hε w hw₀)).symm
  letI : IsFiniteMeasure η := ⟨by rw [hηmass]; exact ENNReal.ofReal_lt_top⟩
  have hbox : ∀ (B : Fin k → Set ℝ), (∀ i, MeasurableSet (B i)) →
      η (Set.univ.pi B) = ξ (Set.univ.pi B) := by
    intro B hB
    let S : Fin k → Set ℝ := fun i => factorialAnnulus ε R ∩ B i
    have hS (i : Fin k) : MeasurableSet (S i) := (measurableSet_factorialAnnulus ε R).inter (hB i)
    obtain ⟨hi, hj, heq⟩ := hrect S hS (fun _ => inter_subset_left)
    have hWB : factorialTupleAnnulus k ε R ∩ Set.univ.pi B = Set.univ.pi S := by
      ext z; simp [factorialTupleAnnulus, S, Set.mem_univ_pi, forall_and]
    have hη : η (Set.univ.pi B) = ENNReal.ofReal
        (∫ C, C.factorialStatistic k ε hε (annularRectangleTest S) ∂ν) := by
      rw [show η = ν.bind (annularFactorialCountingMeasure k ε R hε) from rfl,
        Measure.bind_apply (MeasurableSet.univ_pi hB) (measurable_annularFactorialCountingMeasure k ε R hε).aemeasurable]
      simp_rw [countingMeasure_apply k ε R hε _ _ (MeasurableSet.univ_pi hB), hWB]
      exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun C =>
        factorialStatistic_nonneg C k ε hε _ (fun z => Set.indicator_nonneg (fun _ _ => by norm_num) z))).symm
    have hξ : ξ (Set.univ.pi B) = ENNReal.ofReal (∫ z, annularRectangleTest S z * ρ z) := by
      rw [show ξ = volume.withDensity (fun z => ENNReal.ofReal (w z * ρ z)) from rfl,
        withDensity_apply _ (MeasurableSet.univ_pi hB),
        ← lintegral_indicator (MeasurableSet.univ_pi hB)]
      have hp : (Set.univ.pi B).indicator (fun z => ENNReal.ofReal (w z * ρ z)) =
          fun z => ENNReal.ofReal (annularRectangleTest S z * ρ z) := by
        funext z
        by_cases hb : z ∈ Set.univ.pi B <;> by_cases hw : z ∈ W <;>
          simp [annularRectangleTest, w, Set.indicator, W, ← hWB, hb, hw]
      rw [hp]
      exact (ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun z =>
        mul_nonneg (Set.indicator_nonneg (fun _ _ => by norm_num) z) (hρ₀ z))).symm
    rw [hη, hξ, heq]
  have hmeasure : η = ξ := by
    apply MeasureTheory.ext_of_generate_finite _ (generateFrom_pi (α := fun _ : Fin k => ℝ)).symm isPiSystem_pi
    · rintro _ ⟨B,hB,rfl⟩
      exact hbox B (by simpa only [Set.mem_univ_pi, Set.mem_ofPred_eq] using hB)
    · simpa using hbox (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  obtain ⟨M,hM⟩ := hfB
  have hM₀ : 0 ≤ M := (hf₀ 0).trans (hM 0)
  have hstat₀ (C : Configuration) : 0 ≤ C.factorialStatistic k ε hε f :=
    factorialStatistic_nonneg C k ε hε f hf₀
  have hstatB (C : Configuration) : C.factorialStatistic k ε hε f ≤ M * C.factorialStatistic k ε hε w := by
    unfold Configuration.factorialStatistic
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    by_cases hw : z ∈ W
    · simpa [w, hw] using hM z
    · simp [w, hw, hfs z hw]
  have hstatf : Integrable (fun C => C.factorialStatistic k ε hε f) ν := by
    apply (hstat.const_mul M).mono'
      (Configuration.measurable_factorialStatistic k ε R hε f hfm (by
        intro z hz; exact hfs z (by simpa [factorialTupleAnnulus, factorialAnnulus] using hz))).aestronglyMeasurable
    exact Eventually.of_forall fun C => by rw [Real.norm_of_nonneg (hstat₀ C)]; exact hstatB C
  have hρf₀ (z : Row k) : 0 ≤ f z * ρ z := mul_nonneg (hf₀ z) (hρ₀ z)
  have hρf : Integrable (fun z => f z * ρ z) := by
    apply (hdens.const_mul M).mono' (hfm.mul hρm).aestronglyMeasurable
    filter_upwards [] with z
    change ‖f z * ρ z‖ ≤ M * (w z * ρ z)
    rw [Real.norm_of_nonneg (hρf₀ z)]
    by_cases hw : z ∈ W
    · simpa [w, hw] using mul_le_mul_of_nonneg_right (hM z) (hρ₀ z)
    · simp [w, hw, hfs z hw]
  refine ⟨hstatf,hρf,?_⟩
  have hlin := lintegral_annularFactorialMeasure ν k ε R hε f hfm hf₀ hfs
  change (∫⁻ z, ENNReal.ofReal (f z) ∂η) = _ at hlin
  rw [hmeasure, show ξ = volume.withDensity (fun z => ENNReal.ofReal (w z * ρ z)) from rfl,
    lintegral_withDensity_eq_lintegral_mul _ hξm hfm.ennreal_ofReal] at hlin
  have hp : (fun z => ENNReal.ofReal (w z * ρ z) * ENNReal.ofReal (f z)) =
      fun z => ENNReal.ofReal (f z * ρ z) := by
    funext z
    by_cases hw : z ∈ W
    · simp only [w, indicator_of_mem hw, one_mul]
      rw [← ENNReal.ofReal_mul (hρ₀ z), mul_comm]
    · simp [w, hw, hfs z hw]
  simp only [Pi.mul_apply] at hlin
  rw [hp, ← ofReal_integral_eq_lintegral_ofReal hρf (Eventually.of_forall hρf₀),
    ← ofReal_integral_eq_lintegral_ofReal hstatf (Eventually.of_forall hstat₀)] at hlin
  have heq := congrArg ENNReal.toReal hlin
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hρf₀),
    ENNReal.toReal_ofReal (integral_nonneg hstat₀)] using heq.symm


/-- The exact annular determinantal specification follows from rectangular
indicator correlations, their integrability, and a nonnegative determinant density. -/
theorem isAnnularDeterminantalLaw_of_rectangles (K : ℝ × ℝ → ℝ)
    (ν : Measure Configuration) (hK : Measurable K)
    (hρ₀ : ∀ (k : ℕ) (z : Row k), 0 ≤ (Matrix.of fun i j => K (z i,z j)).det)
    (hrect : ∀ (k : ℕ) (ε R : ℝ) (hε : 0 < ε), 0 < k →
      ∀ (S : Fin k → Set ℝ), (∀ i, MeasurableSet (S i)) →
      (∀ i, S i ⊆ factorialAnnulus ε R) →
      Integrable (fun C => C.factorialStatistic k ε hε (annularRectangleTest S)) ν ∧
      Integrable (fun z => annularRectangleTest S z * (Matrix.of fun i j => K (z i,z j)).det) ∧
      (∫ C, C.factorialStatistic k ε hε (annularRectangleTest S) ∂ν) =
        ∫ z, annularRectangleTest S z * (Matrix.of fun i j => K (z i,z j)).det) :
    IsAnnularDeterminantalLaw K ν := by
  intro k ε R hε f hk hfm hf₀ hfB hfs
  apply annular_factorial_extension ν k ε R hε
    (fun z => (Matrix.of fun i j => K (z i,z j)).det)
  · have hm : Measurable (fun z : Row k => Matrix.of fun i j => K (z i,z j)) := by
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      exact hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact continuous_id.matrix_det.measurable.comp hm
  · exact hρ₀ k
  · exact hrect k ε R hε hk
  · exact hfm
  · exact hf₀
  · exact hfB
  · intro z hz
    exact hfs z (by simpa [factorialTupleAnnulus, factorialAnnulus] using hz)

/-- The rectangle convention agrees literally with products of scalar indicators. -/
theorem annularRectangleTest_eq_prod {k : ℕ} (S : Fin k → Set ℝ) (z : Row k) :
    annularRectangleTest S z = ∏ i, (S i).indicator (fun _ => (1:ℝ)) (z i) := by
  classical
  by_cases h : ∀ i, z i ∈ S i
  · simp [annularRectangleTest, Set.mem_univ_pi, h]
  · have hleft : annularRectangleTest S z = 0 := by
      simp [annularRectangleTest, Set.mem_univ_pi, h]
    rw [hleft]
    symm
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)


/-- Nonnegative annular tests have the same integrability for the actual
factorial statistic and for its expected counting measure. -/
theorem integrable_annularFactorialMeasure_iff (ν : Measure Configuration)
    (k : ℕ) (ε R : ℝ) (hε : 0 < ε) (f : Row k → ℝ) (hf : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hfs : ∀ z, z ∉ factorialTupleAnnulus k ε R → f z = 0) :
    Integrable f (annularFactorialMeasure ν k ε R hε) ↔
      Integrable (fun C => C.factorialStatistic k ε hε f) ν := by
  have hstatm := Configuration.measurable_factorialStatistic k ε R hε f hf (by
    intro z hz; exact hfs z (by simpa [factorialTupleAnnulus, factorialAnnulus] using hz))
  rw [← lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (Eventually.of_forall hf₀),
    ← lintegral_ofReal_ne_top_iff_integrable hstatm.aestronglyMeasurable
      (Eventually.of_forall fun C => factorialStatistic_nonneg C k ε hε f hf₀),
    lintegral_annularFactorialMeasure ν k ε R hε f hf hf₀ hfs]

/-- Exact real integral transport for a genuinely integrable nonnegative test. -/
theorem integral_annularFactorialMeasure (ν : Measure Configuration)
    (k : ℕ) (ε R : ℝ) (hε : 0 < ε) (f : Row k → ℝ) (hf : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hfs : ∀ z, z ∉ factorialTupleAnnulus k ε R → f z = 0)
    (hi : Integrable (fun C => C.factorialStatistic k ε hε f) ν) :
    (∫ z, f z ∂annularFactorialMeasure ν k ε R hε) =
      ∫ C, C.factorialStatistic k ε hε f ∂ν := by
  have hi' := (integrable_annularFactorialMeasure_iff ν k ε R hε f hf hf₀ hfs).mpr hi
  have he := lintegral_annularFactorialMeasure ν k ε R hε f hf hf₀ hfs
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall hf₀),
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun C => factorialStatistic_nonneg C k ε hε f hf₀)] at he
  have ht := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hf₀),
    ENNReal.toReal_ofReal (integral_nonneg fun C => factorialStatistic_nonneg C k ε hε f hf₀)] using ht

/-- Common-annulus factorial integrability makes the expected tuple measure finite. -/
theorem isFiniteMeasure_annularFactorialMeasure (ν : Measure Configuration)
    (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (hi : Integrable (fun C => C.factorialStatistic k ε hε
      ((factorialTupleAnnulus k ε R).indicator (fun _ => 1))) ν) :
    IsFiniteMeasure (annularFactorialMeasure ν k ε R hε) := by
  constructor
  rw [annularFactorialMeasure, Measure.bind_apply MeasurableSet.univ
    (measurable_annularFactorialCountingMeasure k ε R hε).aemeasurable]
  simp_rw [countingMeasure_apply k ε R hε _ univ MeasurableSet.univ, inter_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun C =>
    factorialStatistic_nonneg C k ε hε _ (fun z => Set.indicator_nonneg (fun _ _ => by norm_num) z))]
  exact ENNReal.ofReal_lt_top

private theorem annularTupleFinset_perm (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) (σ : Equiv.Perm (Fin k)) (z : Row k) :
    (fun i => z (σ i)) ∈ annularTupleFinset k ε R hε C ↔ z ∈ annularTupleFinset k ε R hε C := by
  classical
  have hall (P : Fin k → Prop) : (∀ i, P (σ i)) ↔ ∀ i, P i := by
    constructor
    · intro h i; simpa using h (σ.symm i)
    · intro h i; exact h (σ i)
  have hinj : Function.Injective (fun i => z (σ i)) ↔ Function.Injective z := by
    constructor
    · intro h i j hij
      have he := h (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using hij)
      exact σ.symm.injective he
    · exact fun h => h.comp σ.injective
  simp only [annularTupleFinset, Finset.mem_filter, Fintype.mem_piFinset,
    factorialTupleAnnulus, Set.mem_univ_pi]
  rw [hall (fun i => z i ∈ C.tail ε hε), hinj, hall (fun i => z i ∈ factorialAnnulus ε R)]

/-- Ordered injective annular tuple counting is invariant under coordinate permutations. -/
theorem measurePreserving_annularFactorialCountingMeasure_perm (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun z : Row k => fun i => z (σ i))
      (annularFactorialCountingMeasure k ε R hε C) (annularFactorialCountingMeasure k ε R hε C) := by
  classical
  let p : Row k → Row k := fun z i => z (σ i)
  have hpm : Measurable p := by fun_prop
  have hpi : Function.Injective p := by
    intro a b h
    funext i
    have he := congrFun h (σ.symm i)
    simpa [p] using he
  refine ⟨hpm, ?_⟩
  ext B hB
  rw [Measure.map_apply hpm hB, annularFactorialCountingMeasure,
    Measure.restrict_apply (hB.preimage hpm), Measure.restrict_apply hB,
    Measure.count_apply ((hB.preimage hpm).inter (annularTupleFinset k ε R hε C).measurableSet),
    Measure.count_apply (hB.inter (annularTupleFinset k ε R hε C).measurableSet),
    ← hpi.encard_image]
  congr 2
  ext z
  constructor
  · rintro ⟨y,⟨hy,hys⟩,rfl⟩
    exact ⟨hy,(annularTupleFinset_perm k ε R hε C σ y).mpr hys⟩
  · rintro ⟨hz,hzs⟩
    let y : Row k := fun i => z (σ.symm i)
    have hy : p y = z := by funext i; simp [p,y]
    refine ⟨y,⟨?_,?_⟩,hy⟩
    · change p y ∈ B; rw [hy]; exact hz
    · have hs := (annularTupleFinset_perm k ε R hε C σ y).mp
        (show (fun i => y (σ i)) ∈ annularTupleFinset k ε R hε C by simpa [y] using hzs)
      exact hs

/-- The expected ordered factorial measure is symmetric, without a finiteness premise. -/
theorem measurePreserving_annularFactorialMeasure_perm (ν : Measure Configuration)
    (k : ℕ) (ε R : ℝ) (hε : 0 < ε) (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun z : Row k => fun i => z (σ i))
      (annularFactorialMeasure ν k ε R hε) (annularFactorialMeasure ν k ε R hε) := by
  have hpm : Measurable (fun z : Row k => fun i => z (σ i)) := by fun_prop
  refine ⟨hpm, ?_⟩
  ext B hB
  rw [Measure.map_apply hpm hB, annularFactorialMeasure,
    Measure.bind_apply (hB.preimage hpm) (measurable_annularFactorialCountingMeasure k ε R hε).aemeasurable,
    Measure.bind_apply hB (measurable_annularFactorialCountingMeasure k ε R hε).aemeasurable]
  apply lintegral_congr
  intro C
  have he := congrArg (fun μ : Measure (Row k) => μ B)
    (measurePreserving_annularFactorialCountingMeasure_perm k ε R hε C σ).map_eq
  rwa [Measure.map_apply hpm hB] at he


/-- The candidate factorial density restricted to the same tuple annulus. -/
def annularCorrelationMeasure (k : ℕ) (ε R : ℝ) (ρ : Row k → ℝ) : Measure (Row k) :=
  volume.withDensity (fun z => ENNReal.ofReal ((factorialTupleAnnulus k ε R).indicator ρ z))

theorem lintegral_annularCorrelationMeasure (k : ℕ) (ε R : ℝ) (ρ : Row k → ℝ)
    (hρm : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (f : Row k → ℝ) (hfm : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hfs : ∀ z, z ∉ factorialTupleAnnulus k ε R → f z = 0) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂annularCorrelationMeasure k ε R ρ) =
      ∫⁻ z, ENNReal.ofReal (f z * ρ z) := by
  rw [annularCorrelationMeasure, lintegral_withDensity_eq_lintegral_mul _
    (hρm.indicator (measurableSet_factorialTupleAnnulus k ε R)).ennreal_ofReal hfm.ennreal_ofReal]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ factorialTupleAnnulus k ε R
  · simp only [Pi.mul_apply, indicator_of_mem hz]
    rw [← ENNReal.ofReal_mul (hρ₀ z), mul_comm]
  · simp [hz,hfs z hz]

theorem integrable_annularCorrelationMeasure_iff (k : ℕ) (ε R : ℝ) (ρ : Row k → ℝ)
    (hρm : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (f : Row k → ℝ) (hfm : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hfs : ∀ z, z ∉ factorialTupleAnnulus k ε R → f z = 0) :
    Integrable f (annularCorrelationMeasure k ε R ρ) ↔ Integrable (fun z => f z * ρ z) := by
  change Integrable f (annularCorrelationMeasure k ε R ρ) ↔ Integrable (f * ρ) volume
  rw [← lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable (Eventually.of_forall hf₀),
    ← lintegral_ofReal_ne_top_iff_integrable (hfm.mul hρm).aestronglyMeasurable
      (Eventually.of_forall fun z => mul_nonneg (hf₀ z) (hρ₀ z)),
    lintegral_annularCorrelationMeasure k ε R ρ hρm hρ₀ f hfm hf₀ hfs]
  rfl

theorem integral_annularCorrelationMeasure (k : ℕ) (ε R : ℝ) (ρ : Row k → ℝ)
    (hρm : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (f : Row k → ℝ) (hfm : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hfs : ∀ z, z ∉ factorialTupleAnnulus k ε R → f z = 0)
    (hi : Integrable (fun z => f z * ρ z)) :
    (∫ z, f z ∂annularCorrelationMeasure k ε R ρ) = ∫ z, f z * ρ z := by
  have hi' := (integrable_annularCorrelationMeasure_iff k ε R ρ hρm hρ₀ f hfm hf₀ hfs).mpr hi
  have he := lintegral_annularCorrelationMeasure k ε R ρ hρm hρ₀ f hfm hf₀ hfs
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall hf₀),
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z => mul_nonneg (hf₀ z) (hρ₀ z))] at he
  have ht := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hf₀),
    ENNReal.toReal_ofReal (integral_nonneg fun z => mul_nonneg (hf₀ z) (hρ₀ z))] using ht

/-- A permutation-invariant density gives a symmetric correlation measure. -/
theorem measurePreserving_annularCorrelationMeasure_perm (k : ℕ) (ε R : ℝ)
    (ρ : Row k → ℝ) (hρm : Measurable ρ)
    (hρperm : ∀ (σ : Equiv.Perm (Fin k)) (z : Row k), ρ (fun i => z (σ i)) = ρ z)
    (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun z : Row k => fun i => z (σ i))
      (annularCorrelationMeasure k ε R ρ) (annularCorrelationMeasure k ε R ρ) := by
  let p : Row k → Row k := fun z i => z (σ i)
  have hp : MeasurePreserving p (volume : Measure (Row k)) volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) σ.symm using 1
    funext z i
    simp [p, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  let d : Row k → ℝ≥0∞ := fun z => ENNReal.ofReal ((factorialTupleAnnulus k ε R).indicator ρ z)
  have hdm : Measurable d := (hρm.indicator (measurableSet_factorialTupleAnnulus k ε R)).ennreal_ofReal
  have hd (z : Row k) : d (p z) = d z := by
    have hw : p z ∈ factorialTupleAnnulus k ε R ↔ z ∈ factorialTupleAnnulus k ε R := by
      constructor
      · intro h i hi
        have hh := h (σ.symm i) (mem_univ _)
        simpa [p] using hh
      · intro h i hi; exact h (σ i) (mem_univ _)
    by_cases hz : z ∈ factorialTupleAnnulus k ε R
    · simp [d, indicator_of_mem hz, indicator_of_mem (hw.mpr hz), p, hρperm σ]
    · simp [d, indicator_of_notMem hz, indicator_of_notMem (not_iff_not.mpr hw |>.mpr hz)]
  refine ⟨hp.measurable,?_⟩
  ext B hB
  rw [Measure.map_apply hp.measurable hB, annularCorrelationMeasure,
    withDensity_apply _ (hB.preimage hp.measurable), withDensity_apply _ hB,
    ← lintegral_indicator (hB.preimage hp.measurable), ← lintegral_indicator hB]
  change (∫⁻ z, (p ⁻¹' B).indicator d z) = ∫⁻ z, B.indicator d z
  have he : (p ⁻¹' B).indicator d = (B.indicator d) ∘ p := by
    funext z
    by_cases hz : p z ∈ B <;> simp [Set.indicator, hz, hd z]
  rw [he]
  exact hp.lintegral_comp (hdm.indicator hB)


/-- Repeated nonnegative product tests already determine all factorial
correlations on one annulus, by polarization and finite-measure uniqueness. -/
theorem annular_factorial_extension_of_diagonal_products (ν : Measure Configuration)
    (k : ℕ) (ε R : ℝ) (hε : 0 < ε) (ρ : Row k → ℝ)
    (hρm : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z)
    (hρperm : ∀ (σ : Equiv.Perm (Fin k)) (z : Row k), ρ (fun i => z (σ i)) = ρ z)
    (hdiag : ∀ q : ℝ → ℝ, Measurable q → (∀ x, 0 ≤ q x) →
      (∃ M : ℝ, ∀ x, q x ≤ M) →
      (∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0) →
      Integrable (fun C => C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) ν ∧
      Integrable (fun z : Row k => (∏ i, q (z i)) * ρ z) ∧
      (∫ C, C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)) ∂ν) =
        ∫ z : Row k, (∏ i, q (z i)) * ρ z)
    (f : Row k → ℝ) (hfm : Measurable f) (hf₀ : ∀ z, 0 ≤ f z)
    (hfB : ∃ M : ℝ, ∀ z, f z ≤ M)
    (hfs : ∀ z, z ∉ factorialTupleAnnulus k ε R → f z = 0) :
    Integrable (fun C => C.factorialStatistic k ε hε f) ν ∧
      Integrable (fun z => f z * ρ z) ∧
      (∫ C, C.factorialStatistic k ε hε f ∂ν) = ∫ z, f z * ρ z := by
  classical
  let η := annularFactorialMeasure ν k ε R hε
  let ξ := annularCorrelationMeasure k ε R ρ
  have hη := measurePreserving_annularFactorialMeasure_perm ν k ε R hε
  have hξ := measurePreserving_annularCorrelationMeasure_perm k ε R ρ hρm hρperm
  have hdiag' : ∀ q : ℝ → ℝ, Measurable q → (∀ x, 0 ≤ q x) →
      (∃ M : ℝ, ∀ x, q x ≤ M) →
      (∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0) →
      Integrable (fun z : Row k => ∏ i, q (z i)) η ∧
      Integrable (fun z : Row k => ∏ i, q (z i)) ξ ∧
      (∫ z : Row k, ∏ i, q (z i) ∂η) = ∫ z : Row k, ∏ i, q (z i) ∂ξ := by
    intro q hqm hq₀ hqB hqs
    let F : Row k → ℝ := fun z => ∏ i, q (z i)
    have hFm : Measurable F := Finset.measurable_fun_prod _ (fun i _ => hqm.comp (measurable_pi_apply i))
    have hF₀ (z : Row k) : 0 ≤ F z := Finset.prod_nonneg (fun i _ => hq₀ (z i))
    have hFs (z : Row k) (hz : z ∉ factorialTupleAnnulus k ε R) : F z = 0 := by
      have hn : ¬ ∀ i, ε < |z i| ∧ |z i| < R := by
        simpa [factorialTupleAnnulus, factorialAnnulus] using hz
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hqs (z i) hi)
    obtain ⟨hi,hj,he⟩ := hdiag q hqm hq₀ hqB hqs
    refine ⟨(integrable_annularFactorialMeasure_iff ν k ε R hε F hFm hF₀ hFs).mpr hi,
      (integrable_annularCorrelationMeasure_iff k ε R ρ hρm hρ₀ F hFm hF₀ hFs).mpr hj,?_⟩
    exact (integral_annularFactorialMeasure ν k ε R hε F hFm hF₀ hFs hi).trans
      (he.trans (integral_annularCorrelationMeasure k ε R ρ hρm hρ₀ F hFm hF₀ hFs hj).symm)
  apply annular_factorial_extension ν k ε R hε ρ hρm hρ₀
  · intro S hS hSA
    let g : Fin k → ℝ → ℝ := fun i => (S i).indicator (fun _ => 1)
    have hgm (i : Fin k) : Measurable (g i) := measurable_const.indicator (hS i)
    have hg₀ (i : Fin k) (x : ℝ) : 0 ≤ g i x := Set.indicator_nonneg (fun _ _ => by norm_num) x
    have hgB (i : Fin k) (x : ℝ) : g i x ≤ 1 := by by_cases hx : x ∈ S i <;> simp [g,hx]
    have hgs (i : Fin k) (x : ℝ) (hx : ¬ (ε < |x| ∧ |x| < R)) : g i x = 0 := by
      have hn : x ∉ S i := fun h => hx (hSA i h)
      exact indicator_of_notMem hn _
    obtain ⟨hi,hj,he⟩ := integral_product_eq_of_symmetric_diagonal_products η ξ ε R hη hξ hdiag'
      g hgm hg₀ (fun _ => 1) hgB hgs
    have hi' : Integrable (annularRectangleTest S) η := by
      simpa only [g, ← annularRectangleTest_eq_prod] using hi
    have hj' : Integrable (annularRectangleTest S) ξ := by
      simpa only [g, ← annularRectangleTest_eq_prod] using hj
    have he' : (∫ z, annularRectangleTest S z ∂η) = ∫ z, annularRectangleTest S z ∂ξ := by
      simpa only [g, ← annularRectangleTest_eq_prod] using he
    have hSm : Measurable (annularRectangleTest S) := measurable_const.indicator (MeasurableSet.univ_pi hS)
    have hS₀ (z : Row k) : 0 ≤ annularRectangleTest S z := Set.indicator_nonneg (fun _ _ => by norm_num) z
    have hSs (z : Row k) (hz : z ∉ factorialTupleAnnulus k ε R) : annularRectangleTest S z = 0 := by
      apply indicator_of_notMem
      intro h
      exact hz (fun i _ => hSA i (h i (mem_univ i)))
    have hstat := (integrable_annularFactorialMeasure_iff ν k ε R hε _ hSm hS₀ hSs).mp hi'
    have hdens := (integrable_annularCorrelationMeasure_iff k ε R ρ hρm hρ₀ _ hSm hS₀ hSs).mp hj'
    exact ⟨hstat,hdens,(integral_annularFactorialMeasure ν k ε R hε _ hSm hS₀ hSs hstat).symm.trans
      (he'.trans (integral_annularCorrelationMeasure k ε R ρ hρm hρ₀ _ hSm hS₀ hSs hdens))⟩
  · exact hfm
  · exact hf₀
  · exact hfB
  · exact hfs

/-- Exact determinantal factorial law from repeated bounded nonnegative
annular product identities. No rectangular-test premise remains. -/
theorem isAnnularDeterminantalLaw_of_diagonal_products (K : ℝ × ℝ → ℝ)
    (ν : Measure Configuration) (hK : Measurable K)
    (hρ₀ : ∀ (k : ℕ) (z : Row k), 0 ≤ (Matrix.of fun i j => K (z i,z j)).det)
    (hdiag : ∀ (k : ℕ) (ε R : ℝ) (hε : 0 < ε), 0 < k →
      ∀ q : ℝ → ℝ, Measurable q → (∀ x, 0 ≤ q x) →
      (∃ M : ℝ, ∀ x, q x ≤ M) →
      (∀ x, ¬ (ε < |x| ∧ |x| < R) → q x = 0) →
      Integrable (fun C => C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) ν ∧
      Integrable (fun z : Row k => (∏ i, q (z i)) * (Matrix.of fun i j => K (z i,z j)).det) ∧
      (∫ C, C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)) ∂ν) =
        ∫ z : Row k, (∏ i, q (z i)) * (Matrix.of fun i j => K (z i,z j)).det) :
    IsAnnularDeterminantalLaw K ν := by
  intro k ε R hε f hk hfm hf₀ hfB hfs
  apply annular_factorial_extension_of_diagonal_products ν k ε R hε
    (fun z => (Matrix.of fun i j => K (z i,z j)).det)
  · have hm : Measurable (fun z : Row k => Matrix.of fun i j => K (z i,z j)) := by
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      exact hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact continuous_id.matrix_det.measurable.comp hm
  · exact hρ₀ k
  · intro σ z
    exact Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j => K (z i,z j))
  · exact hdiag k ε R hε hk
  · exact hfm
  · exact hf₀
  · exact hfB
  · intro z hz
    exact hfs z (by simpa [factorialTupleAnnulus, factorialAnnulus] using hz)

end
end JointMoments
