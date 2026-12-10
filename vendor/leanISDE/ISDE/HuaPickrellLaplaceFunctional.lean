import ISDE.HuaPickrellEquilibriumLift
import ISDE.HuaPickrellBesselAnalysis
import OrbitalBeta.Foundations.OVPointConfiguration
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The local generating functional of a signed Hua–Pickrell determinantal law.
Each compact window away from zero has finitely many labels, counted with
multiplicity. Expanding the marked product gives the factorial series. -/

open Filter Function Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

noncomputable section

private theorem compact_window_away_zero {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) : ∃ ε > 0, ∀ x, |x| < ε → x ∉ K := by
  have hzero : (0 : ℝ) ∉ K := fun h => (hpunct h) rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hzero)
  exact ⟨ε, hε, fun x hx => hball (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx)⟩

theorem finite_huaPickrellActiveLabels {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (ω : Omega) :
    {i : ℕ ⊕ ℕ | huaPickrellSignedPoint ω i ∈ K}.Finite := by
  obtain ⟨ε, hε, hnear⟩ := compact_window_away_zero hK hpunct
  let f := K.indicator (fun _ => (1 : ℕ))
  obtain ⟨m, hm⟩ := boundary_point_test_tail_zero ω f
    ⟨ε, hε, fun x hx => indicator_of_notMem (hnear x hx) _⟩
  apply ((Finset.range m).disjSum (Finset.range m)).finite_toSet.subset
  intro i hi
  cases i with
  | inl j =>
    have hj : ω.alphaPlus j ∈ K := hi
    have hlt : j < m := by
      by_contra! hge
      have h := (hm j hge).1
      simp [f, hj] at h
    simpa using hlt
  | inr j =>
    have hj : -ω.alphaMinus j ∈ K := hi
    have hlt : j < m := by
      by_contra! hge
      have h := (hm j hge).2
      simp [f, hj] at h
    simpa using hlt

/-- The labels lying in a compact window of the punctured line. -/
def huaPickrellActiveLabels {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (ω : Omega) : Finset (ℕ ⊕ ℕ) :=
  (finite_huaPickrellActiveLabels hK hpunct ω).toFinset

@[simp] theorem mem_huaPickrellActiveLabels {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (ω : Omega) (i : ℕ ⊕ ℕ) :
    i ∈ huaPickrellActiveLabels hK hpunct ω ↔ huaPickrellSignedPoint ω i ∈ K :=
  Set.Finite.mem_toFinset _

/-- The local product of the marked factors, counting labels separately. -/
def huaPickrellMarkedProduct {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (q : ℝ → ℝ≥0∞) (ω : Omega) : ℝ≥0∞ :=
  ∏ i ∈ huaPickrellActiveLabels hK hpunct ω, (1 + q (huaPickrellSignedPoint ω i))

/-- The sum of a real test over a compact signed point window. -/
def huaPickrellPointTestSum {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) (f : ℝ → ℝ) (ω : Omega) : ℝ :=
  ∑ i ∈ huaPickrellActiveLabels hK hpunct ω, f (huaPickrellSignedPoint ω i)

private theorem finset_map_univ_eq_iff {α : Type*} {k : ℕ}
    (e : Fin k ↪ α) (t : Finset α) :
    Finset.univ.map e = t ↔ ∀ x, (∃ i, e i = x) ↔ x ∈ t := by
  rw [Finset.ext_iff]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]

private def embeddingsWithImageEquiv {α : Type*} {k : ℕ} (t : Finset α) :
    {e : Fin k ↪ α // Finset.univ.map e = t} ≃ (Fin k ≃ t) where
  toFun e := Equiv.ofBijective
    (fun i => ⟨e.val i, (finset_map_univ_eq_iff e.val t).mp e.property _ |>.mp ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => e.val.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨i, hi⟩ := (finset_map_univ_eq_iff e.val t).mp e.property x.val |>.mpr x.property
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun E := ⟨⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩, by
    apply (finset_map_univ_eq_iff _ t).mpr
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      exact (E i).property
    · intro hx
      exact ⟨E.symm ⟨x, hx⟩, congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)⟩⟩
  left_inv e := Subtype.ext (Embedding.ext fun _ => rfl)
  right_inv E := Equiv.ext fun _ => rfl

private theorem card_embeddingsWithImage {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (t : Finset α) (ht : t.card = k) :
    ((Finset.univ : Finset (Fin k ↪ α)).filter
      (fun e => Finset.univ.map e = t)).card = k.factorial := by
  classical
  let A := (Finset.univ : Finset (Fin k ↪ α)).filter (fun e => Finset.univ.map e = t)
  let E : A ≃ {e : Fin k ↪ α // Finset.univ.map e = t} :=
    Equiv.subtypeEquivRight (fun e => by simp [A])
  let e₀ : t ≃ Fin k := Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans ht)
  calc
    _ = Fintype.card A := (Fintype.card_coe A).symm
    _ = Fintype.card (Equiv.Perm (Fin k)) := Fintype.card_congr
      ((E.trans (embeddingsWithImageEquiv t)).trans (Equiv.equivCongr (Equiv.refl _) e₀))
    _ = _ := by simp [Fintype.card_perm]

private theorem sum_embedding_product {α : Type*} [Fintype α] {k : ℕ} (g : α → ℝ≥0∞) :
    (∑ e : Fin k ↪ α, ∏ i, g (e i)) =
      (k.factorial : ℝ≥0∞) *
        ∑ t ∈ (Finset.univ : Finset α).powersetCard k, ∏ i ∈ t, g i := by
  classical
  let image (e : Fin k ↪ α) := (Finset.univ : Finset (Fin k)).map e
  have hMaps : ∀ e ∈ (Finset.univ : Finset (Fin k ↪ α)),
      image e ∈ (Finset.univ : Finset α).powersetCard k := by
    intro e _
    simp [image, Finset.mem_powersetCard]
  rw [← Finset.sum_fiberwise_of_maps_to hMaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hprod (e : Fin k ↪ α) (he : e ∈ Finset.univ.filter (fun e => image e = t)) :
      (∏ i, g (e i)) = ∏ i ∈ t, g i := by
    rw [← Finset.prod_map]
    change (∏ i ∈ image e, g i) = _
    rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul,
    card_embeddingsWithImage t (Finset.mem_powersetCard.mp ht).2]

private def embeddingsIntoFinsetEquiv {A L : Type*} (S : Finset L) :
    (A ↪ S) ≃ {e : A ↪ L // ∀ j, e j ∈ S} where
  toFun e := ⟨e.trans (Embedding.subtype (· ∈ S)), fun j => (e j).property⟩
  invFun e := ⟨fun j => ⟨e.val j, e.property j⟩,
    fun _ _ h => e.val.injective (congrArg Subtype.val h)⟩
  left_inv _ := Embedding.ext fun _ => Subtype.ext rfl
  right_inv _ := Subtype.ext (Embedding.ext fun _ => rfl)

private theorem tsum_embedding_product_eq_finset {k : ℕ} {L : Type*}
    (S : Finset L) (g : L → ℝ≥0∞) (hS : ∀ i ∉ S, g i = 0) :
    (∑' e : Fin k ↪ L, ∏ i, g (e i)) =
      ∑ e : Fin k ↪ S, ∏ i, g (e i).val := by
  classical
  let T : Set (Fin k ↪ L) := {e | ∀ i, e i ∈ S}
  have hz (e : Fin k ↪ L) :
      T.indicator (fun a : Fin k ↪ L => ∏ i, g (a i)) e = ∏ i, g (e i) := by
    by_cases he : e ∈ T
    · exact indicator_of_mem he _
    · rw [indicator_of_notMem he]
      obtain ⟨i, hi⟩ := not_forall.mp he
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (hS (e i) hi)).symm
  calc
    _ = ∑' e : Fin k ↪ L, T.indicator (fun a : Fin k ↪ L => ∏ i, g (a i)) e :=
      tsum_congr (fun e => (hz e).symm)
    _ = ∑' e : T, ∏ i, g (e.val i) := (tsum_subtype T _).symm
    _ = ∑' e : Fin k ↪ S, ∏ i, g (e i).val :=
      ((embeddingsIntoFinsetEquiv S).tsum_eq (fun e : T => ∏ i, g (e.val i))).symm
    _ = _ := tsum_fintype _

def huaPickrellProductTest (q : ℝ → ℝ≥0∞) (k : ℕ) (y : Fin k → ℝ) : ℝ≥0∞ :=
  ∏ i, q (y i)

private theorem measurable_huaPickrellProductTest {q : ℝ → ℝ≥0∞} (hq : Measurable q) (k : ℕ) :
    Measurable (huaPickrellProductTest q k) :=
  Finset.measurable_fun_prod _ (fun i _ => hq.comp (measurable_pi_apply i))

private theorem huaPickrellFactorialStatistic_product_eq_embedding_sum {K : Set ℝ}
    (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) (q : ℝ → ℝ≥0∞)
    (hqSupport : ∀ x ∉ K, q x = 0) (ω : Omega) (k : ℕ) :
    huaPickrellFactorialStatistic (huaPickrellProductTest q k) ω =
      ∑ e : Fin k ↪ huaPickrellActiveLabels hK hpunct ω,
        ∏ i, q (huaPickrellSignedPoint ω (e i).val) := by
  have hq0 : q 0 = 0 := hqSupport 0 (fun h => (hpunct h) rfl)
  have hpun (y : Fin k → ℝ) :
      {z : Fin k → ℝ | ∀ i, z i ∈ huaPickrellPointSpace}.indicator
        (huaPickrellProductTest q k) y = huaPickrellProductTest q k y := by
    by_cases hy : y ∈ {z : Fin k → ℝ | ∀ i, z i ∈ huaPickrellPointSpace}
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      obtain ⟨i, hi⟩ := not_forall.mp hy
      have hzero : y i = 0 := not_ne_iff.mp hi
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (hzero ▸ hq0)).symm
  unfold huaPickrellFactorialStatistic
  simp_rw [hpun, huaPickrellProductTest]
  exact tsum_embedding_product_eq_finset _ _
    (fun i hi => hqSupport _ (mt (mem_huaPickrellActiveLabels hK hpunct ω i).mpr hi))

private theorem huaPickrellFactorialStatistic_product_zero (q : ℝ → ℝ≥0∞) (ω : Omega) :
    huaPickrellFactorialStatistic (huaPickrellProductTest q 0) ω = 1 := by
  let : Unique (Fin 0 ↪ (ℕ ⊕ ℕ)) :=
    ⟨⟨Embedding.ofIsEmpty⟩, fun e => Embedding.ext fun i => Fin.elim0 i⟩
  simp [huaPickrellFactorialStatistic, huaPickrellProductTest]

/-- The pointwise product expansion counts each unordered marked subset
once, by dividing the ordered factorial sum by its number of orders. -/
theorem huaPickrellMarkedProduct_eq_tsum_factorial {K : Set ℝ}
    (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) (q : ℝ → ℝ≥0∞)
    (hqSupport : ∀ x ∉ K, q x = 0) (ω : Omega) :
    huaPickrellMarkedProduct hK hpunct q ω =
      ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
        huaPickrellFactorialStatistic (huaPickrellProductTest q k) ω := by
  classical
  let A := huaPickrellActiveLabels hK hpunct ω
  let g : A → ℝ≥0∞ := fun i => q (huaPickrellSignedPoint ω i.val)
  let T : Finset A := Finset.univ
  have ht (k : ℕ) :
      (k.factorial : ℝ≥0∞)⁻¹ * huaPickrellFactorialStatistic (huaPickrellProductTest q k) ω =
        ∑ S ∈ T.powersetCard k, ∏ i ∈ S, g i := by
    rw [huaPickrellFactorialStatistic_product_eq_embedding_sum hK hpunct q hqSupport ω k]
    change (k.factorial : ℝ≥0∞)⁻¹ * (∑ e : Fin k ↪ A, ∏ i, g (e i)) = _
    rw [sum_embedding_product, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero k) (by simp), one_mul]
  have hp :
      huaPickrellMarkedProduct hK hpunct q ω = ∏ i ∈ T, (1 + g i) := by
    unfold huaPickrellMarkedProduct
    exact (Finset.prod_attach A (fun i => 1 + q (huaPickrellSignedPoint ω i))).symm
  rw [hp, Finset.prod_one_add, Finset.powerset_card_biUnion,
    Finset.sum_biUnion (T.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp_rw [ht]
  symm
  apply tsum_eq_sum
  intro k hk
  have hk' : T.card < k := by simpa using Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)
  rw [Finset.powersetCard_eq_empty.mpr hk', Finset.sum_empty]

theorem measurable_huaPickrellMarkedProduct {K : Set ℝ}
    (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) {q : ℝ → ℝ≥0∞}
    (hq : Measurable q) (hqSupport : ∀ x ∉ K, q x = 0) :
    Measurable (huaPickrellMarkedProduct hK hpunct q) := by
  simp_rw [funext (huaPickrellMarkedProduct_eq_tsum_factorial hK hpunct q hqSupport)]
  exact Measurable.tsum fun k => measurable_const.mul
    (measurable_huaPickrellFactorialStatistic (measurable_huaPickrellProductTest hq k))

theorem measurable_huaPickrellPointTestSum {K : Set ℝ}
    (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) {f : ℝ → ℝ}
    (hf : Measurable f) (hfSupport : ∀ x ∉ K, f x = 0) :
    Measurable (huaPickrellPointTestSum hK hpunct f) := by
  have heq (ω : Omega) :
      huaPickrellPointTestSum hK hpunct f ω = ∑' i : ℕ ⊕ ℕ, f (huaPickrellSignedPoint ω i) :=
    (tsum_eq_sum fun i hi =>
      hfSupport _ (mt (mem_huaPickrellActiveLabels hK hpunct ω i).mpr hi)).symm
  rw [funext heq]
  exact Measurable.tsum fun i => hf.comp (measurable_huaPickrellSignedPoint i)

/-- The rank-zero term of the generating series is one for a probability
law. The term at positive rank is the determinant integral divided by
the number of orders of a tuple. -/
def huaPickrellDeterminantalMarkedTerm (s : ℝ) (q : ℝ → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 1
  | k + 1 =>
    ((k + 1).factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ y : Fin (k + 1) → ℝ,
        (∏ i, q (y i)) * ENNReal.ofReal (huaPickrellCorrelation s y)
        ∂volume.restrict {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ huaPickrellPointSpace}

/-- The exact factorial series for the marked product. Locality leaves
finitely many factors in each configuration. -/
theorem IsHuaPickrellDeterminantal.lintegral_markedProduct {s : ℝ} {μ : Measure Omega}
    [IsProbabilityMeasure μ] (h : IsHuaPickrellDeterminantal s μ) {K : Set ℝ}
    (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) {q : ℝ → ℝ≥0∞}
    (hq : Measurable q) (hqSupport : ∀ x ∉ K, q x = 0) :
    (∫⁻ ω, huaPickrellMarkedProduct hK hpunct q ω ∂μ) =
      ∑' k, huaPickrellDeterminantalMarkedTerm s q k := by
  have hm (k : ℕ) : Measurable
      (huaPickrellFactorialStatistic (huaPickrellProductTest q k)) :=
    measurable_huaPickrellFactorialStatistic (measurable_huaPickrellProductTest hq k)
  have hm' (k : ℕ) : Measurable (fun ω =>
      (k.factorial : ℝ≥0∞)⁻¹ * huaPickrellFactorialStatistic (huaPickrellProductTest q k) ω) :=
    measurable_const.mul (hm k)
  simp_rw [huaPickrellMarkedProduct_eq_tsum_factorial hK hpunct q hqSupport]
  rw [lintegral_tsum (fun k => (hm' k).aemeasurable)]
  apply tsum_congr
  intro k
  cases k with
  | zero =>
    simp [huaPickrellFactorialStatistic_product_zero, huaPickrellDeterminantalMarkedTerm]
  | succ k =>
    rw [lintegral_const_mul _ (hm (k + 1))]
    exact congrArg (((k + 1).factorial : ℝ≥0∞)⁻¹ * ·)
      ((h k).2 _ (measurable_huaPickrellProductTest hq (k + 1)))

private def huaPickrellExponentialMark (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t * f x) - 1)

private theorem measurable_huaPickrellExponentialMark (t : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (huaPickrellExponentialMark t f) :=
  ((Real.continuous_exp.measurable.comp (hf.const_mul t)).sub measurable_const).ennreal_ofReal

private theorem huaPickrellMarkedProduct_exp {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) {f : ℝ → ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 ≤ t) (ω : Omega) :
    huaPickrellMarkedProduct hK hpunct (huaPickrellExponentialMark t f) ω =
      ENNReal.ofReal (Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)) := by
  have hpoint (x : ℝ) : (1 : ℝ≥0∞) + huaPickrellExponentialMark t f x =
      ENNReal.ofReal (Real.exp (t * f x)) := by
    have hx : 0 ≤ Real.exp (t * f x) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hf₀ x)))
    rw [huaPickrellExponentialMark, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hx,
      add_sub_cancel]
  simp_rw [huaPickrellMarkedProduct, hpoint, huaPickrellPointTestSum, Finset.mul_sum, Real.exp_sum]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

/-- Equal determinantal correlation laws have the same positive
exponential moments for compactly supported nonnegative tests. This
identity initially takes values in the extended nonnegative reals. -/
theorem lintegral_huaPickrellPointTestSum_exp_eq {s : ℝ} {μ ν : Measure Omega}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHuaPickrellDeterminantal s μ) (hν : IsHuaPickrellDeterminantal s ν)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfSupport : ∀ x ∉ K, f x = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)) ∂ν := by
  have hq := measurable_huaPickrellExponentialMark t hf
  have hqSupport (x : ℝ) (hx : x ∉ K) : huaPickrellExponentialMark t f x = 0 := by
    simp [huaPickrellExponentialMark, hfSupport x hx]
  simp_rw [← huaPickrellMarkedProduct_exp hK hpunct hf₀ ht]
  rw [hμ.lintegral_markedProduct hK hpunct hq hqSupport,
    hν.lintegral_markedProduct hK hpunct hq hqSupport]

private theorem abs_huaPickrellCorrelation_le {s : ℝ} {k : ℕ} (y : Fin k → ℝ)
    {C : ℝ} (hB : ∀ i j, |huaPickrellBesselKernel s (y i) (y j)| ≤ C) :
    |huaPickrellCorrelation s y| ≤ (k.factorial : ℝ) * C ^ k := by
  classical
  change |(Matrix.of (fun i j : Fin k => huaPickrellBesselKernel s (y i) (y j))).det| ≤ _
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), C ^ k := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin k, C :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hB (σ i) i)
        _ = C ^ k := by simp
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

private theorem exists_compact_huaPickrellBesselKernel_bound (s : ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, |huaPickrellBesselKernel s x y| ≤ C := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => |huaPickrellBesselKernel s p.1 p.2|) (K ×ˢ K) :=
    ((continuousOn_huaPickrellBesselKernel s).mono (fun _ hp => ⟨hpunct hp.1, hpunct hp.2⟩)).abs
  obtain ⟨C, hC⟩ := ((hK.prod hK).image_of_continuousOn hcont).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun x hx y hy =>
    (hC (Set.mem_image_of_mem _ (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩))).trans (le_max_left _ _)⟩

private theorem huaPickrellDeterminantalMarkedTerm_le_geometric {s : ℝ} {K : Set ℝ}
    (hK : MeasurableSet K) {q : ℝ → ℝ≥0∞} (hqSupport : ∀ x ∉ K, q x = 0)
    {Q : ℝ≥0∞} (hQ : ∀ x ∈ K, q x ≤ Q)
    {C : ℝ} (hC : 0 ≤ C) (hKernel : ∀ x ∈ K, ∀ y ∈ K, |huaPickrellBesselKernel s x y| ≤ C)
    (k : ℕ) :
    huaPickrellDeterminantalMarkedTerm s q k ≤ (Q * ENNReal.ofReal C * volume K) ^ k := by
  cases k with
  | zero => simp [huaPickrellDeterminantalMarkedTerm]
  | succ k =>
    let B : Set (Fin (k + 1) → ℝ) := {y | ∀ i, y i ∈ K}
    let a : ℝ≥0∞ := ((k + 1).factorial : ℝ≥0∞)
    let b : ℝ≥0∞ := Q * ENNReal.ofReal C
    have hB : MeasurableSet B := by
      rw [show B = ⋂ i : Fin (k + 1), (fun y : Fin (k + 1) → ℝ => y i) ⁻¹' K by
        ext y; simp [B]]
      exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hK
    have hVol : (volume : Measure (Fin (k + 1) → ℝ)) B = (volume K) ^ (k + 1) := by
      rw [show B = Set.pi Set.univ (fun _ : Fin (k + 1) => K) by ext x; simp [B],
        volume_pi, Measure.pi_pi]
      simp
    have hpoint (y : Fin (k + 1) → ℝ) :
        (∏ i, q (y i)) * ENNReal.ofReal (huaPickrellCorrelation s y) ≤
          B.indicator (fun _ => a * b ^ (k + 1)) y := by
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy]
        have hQpow : (∏ i, q (y i)) ≤ Q ^ (k + 1) := by
          calc
            _ ≤ ∏ _ : Fin (k + 1), Q :=
              Finset.prod_le_prod (fun i _ => hQ (y i) (hy i))
            _ = _ := by simp
        have hDet : ENNReal.ofReal (huaPickrellCorrelation s y) ≤
            a * (ENNReal.ofReal C) ^ (k + 1) := by
          calc
            _ ≤ ENNReal.ofReal (((k + 1).factorial : ℝ) * C ^ (k + 1)) :=
              ENNReal.ofReal_mono ((le_abs_self _).trans
                (abs_huaPickrellCorrelation_le y (fun i j => hKernel _ (hy i) _ (hy j))))
            _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hC]
        calc
          _ ≤ Q ^ (k + 1) * (a * (ENNReal.ofReal C) ^ (k + 1)) := by gcongr
          _ = _ := by dsimp [b]; rw [mul_pow]; ac_rfl
      · obtain ⟨i, hi⟩ := not_forall.mp hy
        have hzero : (∏ i, q (y i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (hqSupport (y i) hi)
        rw [hzero, zero_mul, indicator_of_notMem hy]
    change a⁻¹ * (∫⁻ y : Fin (k + 1) → ℝ,
      (∏ i, q (y i)) * ENNReal.ofReal (huaPickrellCorrelation s y)
      ∂volume.restrict _) ≤ (b * volume K) ^ (k + 1)
    calc
      _ ≤ a⁻¹ * (∫⁻ y : Fin (k + 1) → ℝ, B.indicator (fun _ => a * b ^ (k + 1)) y) := by
        exact mul_le_mul_of_nonneg_left (lintegral_mono' Measure.restrict_le_self hpoint) bot_le
      _ = a⁻¹ * ((a * b ^ (k + 1)) * (volume K) ^ (k + 1)) := by
        rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, hVol]
      _ = (a⁻¹ * a) * (b ^ (k + 1) * (volume K) ^ (k + 1)) := by ac_rfl
      _ = _ := by
        have ha : a ≠ 0 := by
          change ((k + 1).factorial : ℝ≥0∞) ≠ 0
          exact_mod_cast Nat.factorial_ne_zero (k + 1)
        rw [ENNReal.inv_mul_cancel ha (by simp [a]), one_mul, ← mul_pow]

/-- For a bounded nonnegative test, the factorial series is finite on a
right neighborhood of zero. The radius can be chosen using the volume of
the compact window and a uniform bound on the kernel there. -/
theorem IsHuaPickrellDeterminantal.exists_pos_lintegral_pointTestSum_exp_lt_top
    {s : ℝ} {μ : Measure Omega} [IsProbabilityMeasure μ] (h : IsHuaPickrellDeterminantal s μ)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfSupport : ∀ x ∉ K, f x = 0) (D : ℝ) (hD : ∀ x, f x ≤ D) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)) ∂μ) < ∞ := by
  obtain ⟨C, hC, hKernel⟩ := exists_compact_huaPickrellBesselKernel_bound s hK hpunct
  let V := (volume K).toReal
  let m (t : ℝ) := (Real.exp (t * D) - 1) * C * V
  have hcont : ContinuousAt m 0 := by dsimp [m]; fun_prop
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), m t < 1 :=
    hcont.eventually (gt_mem_nhds (show m 0 < 1 by simp [m]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have hm : m t < 1 := hball (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht] using htδ)
  have hD₀ : 0 ≤ D := (hf₀ 0).trans (hD 0)
  let Q := ENNReal.ofReal (Real.exp (t * D) - 1)
  have hQ₀ : 0 ≤ Real.exp (t * D) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hD₀))
  have hV : ENNReal.ofReal V = volume K := ENNReal.ofReal_toReal hK.measure_lt_top.ne
  have hRatio : Q * ENNReal.ofReal C * volume K < 1 := by
    rw [← hV, show Q = ENNReal.ofReal (Real.exp (t * D) - 1) from rfl,
      ← ENNReal.ofReal_mul hQ₀, ← ENNReal.ofReal_mul (mul_nonneg hQ₀ hC),
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hm
  let q := huaPickrellExponentialMark t f
  have hq : Measurable q := measurable_huaPickrellExponentialMark t hf
  have hqSupport (x : ℝ) (hx : x ∉ K) : q x = 0 := by
    simp [q, huaPickrellExponentialMark, hfSupport x hx]
  have hQ (x : ℝ) : q x ≤ Q :=
    ENNReal.ofReal_mono (sub_le_sub_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hD x) ht)) 1)
  simp_rw [← huaPickrellMarkedProduct_exp hK hpunct hf₀ ht]
  rw [h.lintegral_markedProduct hK hpunct hq hqSupport]
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun k =>
    huaPickrellDeterminantalMarkedTerm_le_geometric hK.measurableSet hqSupport
      (fun x _ => hQ x) hC hKernel k))
  rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
  exact tsub_pos_of_lt hRatio

/-- The finite real-valued exponential moments agree on a right
neighborhood of zero for any two probability laws with these correlations. -/
theorem integral_huaPickrellPointTestSum_exp_eq_nhds_right
    {s : ℝ} {μ ν : Measure Omega} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHuaPickrellDeterminantal s μ) (hν : IsHuaPickrellDeterminantal s ν)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfSupport : ∀ x ∉ K, f x = 0) (D : ℝ) (hD : ∀ x, f x ≤ D) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      let F : Omega → ℝ := fun ω => Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)
      Integrable F μ ∧ Integrable F ν ∧ (∫ ω, F ω ∂μ) = ∫ ω, F ω ∂ν := by
  obtain ⟨δ, hδ, hfin⟩ := hμ.exists_pos_lintegral_pointTestSum_exp_lt_top
    hK hpunct hf hf₀ hfSupport D hD
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  dsimp only
  let F : Omega → ℝ := fun ω => Real.exp (t * huaPickrellPointTestSum hK hpunct f ω)
  have hF : Measurable F := Real.continuous_exp.measurable.comp
    ((measurable_huaPickrellPointTestSum hK hpunct hf hfSupport).const_mul t)
  have hF₀ (ω : Omega) : 0 ≤ F ω := (Real.exp_pos _).le
  have hEq := lintegral_huaPickrellPointTestSum_exp_eq hμ hν hK hpunct hf hf₀ hfSupport ht
  change (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) = _ at hEq
  have hIntμ : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF₀)).mpr (hfin t ht htδ)⟩
  have hIntν : Integrable F ν := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF₀)).mpr
      (hEq ▸ hfin t ht htδ)⟩
  refine ⟨hIntμ, hIntν, ?_⟩
  change (∫ ω, F ω ∂μ) = ∫ ω, F ω ∂ν
  have hμ₀ := Eventually.of_forall (f := ae μ) hF₀
  have hν₀ := Eventually.of_forall (f := ae ν) hF₀
  rw [← ofReal_integral_eq_lintegral_ofReal hIntμ hμ₀,
    ← ofReal_integral_eq_lintegral_ofReal hIntν hν₀] at hEq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg hF₀) (integral_nonneg hF₀)).mp hEq

end

end ISDE
