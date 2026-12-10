import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.Units

/-! Finite-dimensional orthogonal projection approximants for strongly
measurable maps into a real Hilbert space. -/

open MeasureTheory Set InnerProductSpace
open Filter
open scoped Topology

namespace JointMoments

section HilbertApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
variable {α : Type*} [MeasurableSpace α] {f : α → H}

/-- The finite-dimensional span of the values of the `n`th simple approximation. -/
noncomputable def strongApproxSpan (hf : StronglyMeasurable f) (n : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range (hf.approx n))

theorem finiteDimensional_strongApproxSpan (hf : StronglyMeasurable f) (n : ℕ) :
    FiniteDimensional ℝ (strongApproxSpan hf n) := by
  unfold strongApproxSpan
  exact FiniteDimensional.span_of_finite ℝ (SimpleFunc.finite_range (hf.approx n))

/-- The orthogonal projection onto the span of one finite simple approximation. -/
noncomputable def strongApproxProjection (hf : StronglyMeasurable f) (n : ℕ) :
    H →L[ℝ] H := by
  let V := strongApproxSpan hf n
  letI : FiniteDimensional ℝ V := finiteDimensional_strongApproxSpan hf n
  exact V.starProjection

theorem norm_strongApproxProjection_le (hf : StronglyMeasurable f) (n : ℕ) :
    ‖strongApproxProjection hf n‖ ≤ 1 := by
  let V := strongApproxSpan hf n
  letI : FiniteDimensional ℝ V := finiteDimensional_strongApproxSpan hf n
  exact V.starProjection_norm_le

theorem tendsto_strongApproxProjection_apply (hf : StronglyMeasurable f) (x : α) :
    Tendsto (fun n => strongApproxProjection hf n (f x)) atTop (𝓝 (f x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hupper : ∀ᶠ n in atTop,
      ‖f x - strongApproxProjection hf n (f x)‖ ≤ ‖f x - hf.approx n x‖ :=
    Filter.Eventually.of_forall fun n => by
    let V := strongApproxSpan hf n
    letI : FiniteDimensional ℝ V := finiteDimensional_strongApproxSpan hf n
    have hv : hf.approx n x ∈ V := Submodule.subset_span ⟨x, rfl⟩
    have hmin := V.starProjection_minimal (f x)
    calc
      ‖f x - strongApproxProjection hf n (f x)‖ = ‖f x - V.starProjection (f x)‖ := by
        simp [strongApproxProjection, V]
      _ ≤ ‖f x - hf.approx n x‖ := by
        rw [hmin]
        exact ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩
          ⟨hf.approx n x, hv⟩ (by simp)
  have hu : Tendsto (fun n => ‖f x - hf.approx n x‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using ((hf.tendsto_approx x).sub_const (f x)).norm
  have hdist : Tendsto
      (fun n => ‖f x - strongApproxProjection hf n (f x)‖) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _ ) hupper hu
  simpa [norm_sub_rev] using hdist

end HilbertApproximation

section ResolventBound

variable {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]

/-- Uniform Neumann-series bound for the ring inverse of `1 - A`. -/
theorem norm_ringInverse_one_sub_le (A : A) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hA : ‖A‖ ≤ a) : ‖Ring.inverse (1 - A)‖ ≤ (1 - a)⁻¹ := by
  have hnorm : ‖A‖ < 1 := lt_of_le_of_lt hA ha1
  rw [NormedRing.inverse_one_sub A hnorm]
  calc
    ‖∑' n : ℕ, A ^ n‖ ≤ ∑' n : ℕ, ‖A ^ n‖ :=
      norm_tsum_le_tsum_norm (summable_norm_geometric_of_norm_lt_one hnorm)
    _ ≤ ∑' n : ℕ, a ^ n := by
      apply (summable_norm_geometric_of_norm_lt_one hnorm).tsum_le_tsum
      · intro n
        calc
          ‖A ^ n‖ ≤ ‖A‖ ^ n := norm_pow_le A n
          _ ≤ a ^ n := by exact pow_le_pow_left₀ (norm_nonneg _) hA n
      · exact (summable_geometric_of_lt_one ha0 ha1)
    _ = (1 - a)⁻¹ := tsum_geometric_of_lt_one ha0 ha1

end ResolventBound

end JointMoments
