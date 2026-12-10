/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Local integrability under a homeomorphism and under scaling of the measure

If `f` is locally integrable on a set `t` for the image `μ.map e` of a measure `μ` under a
homeomorphism `e`, then `f ∘ e` is locally integrable for `μ` on every set that `e` maps into `t`
(`MeasureTheory.LocallyIntegrableOn.comp_homeomorph_of_mapsTo`). This is the local form, on a
subset, of Mathlib's `MeasureTheory.locallyIntegrable_map_homeomorph`, whose proof it adapts.

It also shows that multiplying the measure by a nonzero finite constant does not change local
integrability (`MeasureTheory.locallyIntegrableOn_smul_measure_iff`), the local form of Mathlib's
`MeasureTheory.integrable_smul_measure`. On a union of open sets, local integrability is local
integrability on each of them (`MeasureTheory.locallyIntegrableOn_iUnion_of_isOpen`).

Finally, it bounds the pairing of functions locally integrable on `s` with a scalar function `g`
of compact support inside `s`, continuous on its support: the integrals of `g • a` and `g • b`
over `s` differ by at most a bound of `‖g‖` times the integral of `‖a - b‖` over `tsupport g`
(`MeasureTheory.LocallyIntegrableOn.norm_setIntegral_smul_sub_setIntegral_smul_le`). Hence a
family of such functions whose `L¹` distances on `tsupport g` are Lipschitz in a parameter pairs
with `g` to a Lipschitz function of the parameter (`MeasureTheory.lipschitzWith_setIntegral_smul`),
in the manner of Tau Ceti's `MeasureTheory.Integrable.lipschitzWith_integral_smul`.

Last, a function continuous on an open set `U` and zero outside a compact `K ⊆ U` is integrable
for every measure finite on compact sets (`ContinuousOn.integrable_of_forall_notMem_eq_zero`).
It extends Tau Ceti's `Continuous.integrable_of_support_subset_isCompact` to such functions, and
its proof adapts that one: the support is open here, so it is measurable without a separation
axiom.
-/

public section

open Set

namespace MeasureTheory.LocallyIntegrableOn

variable {X Y ε : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace ε]
  [ContinuousENorm ε]

/-- If `f` is locally integrable on `t` for the image of `μ` under a homeomorphism `e`, then
`f ∘ e` is locally integrable for `μ` on any set `s` that `e` maps into `t`. -/
theorem comp_homeomorph_of_mapsTo {μ : Measure X} {f : Y → ε} {s : Set X} {t : Set Y}
    {e : X ≃ₜ Y} (hf : LocallyIntegrableOn f t (μ.map e)) (hst : MapsTo e s t) :
    LocallyIntegrableOn (f ∘ e) s μ := by
  intro x hx
  obtain ⟨u, hu, hfu⟩ := hf (e x) (hst hx)
  exact ⟨e ⁻¹' u, e.continuous.continuousWithinAt.tendsto_nhdsWithin hst hu,
    (integrableOn_map_equiv e.toMeasurableEquiv).1 hfu⟩

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

section PairingWithCompactSupport

variable {X 𝕜 F : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedRing 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  {μ : Measure X} {s : Set X} {g : X → 𝕜}

/-- For `a` and `b` locally integrable on `s` and a scalar function `g` with compact support
inside `s`, continuous on its support and with `‖g‖ ≤ B`, the integrals of `g • a` and `g • b`
over `s` differ by at most `B` times the integral of `‖a - b‖` over the support of `g`. -/
theorem LocallyIntegrableOn.norm_setIntegral_smul_sub_setIntegral_smul_le {a b : X → F}
    (ha : LocallyIntegrableOn a s μ) (hb : LocallyIntegrableOn b s μ)
    (hg : ContinuousOn g (tsupport g)) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ s)
    {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) :
    ‖∫ y in s, g y • a y ∂μ - ∫ y in s, g y • b y ∂μ‖ ≤
      B * ∫ y in tsupport g, ‖a y - b y‖ ∂μ := by
  have hz (c : X → F) (y : X) (hy : y ∉ tsupport g) : g y • c y = 0 := by
    simp [image_eq_zero_of_notMem_tsupport hy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hz a y fun h ↦ hy (hgs h),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hz b y fun h ↦ hy (hgs h),
    ← integral_sub (ha.integrable_smul_left_of_hasCompactSupport hg hgc hgs)
      (hb.integrable_smul_left_of_hasCompactSupport hg hgc hgs),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport g) fun y hy ↦ by
      rw [hz a y hy, hz b y hy, sub_zero], ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((ha.integrableOn_compact_subset hgs hgc).sub
    (hb.integrableOn_compact_subset hgs hgc)).norm.const_mul B) (ae_of_all _ fun y ↦ ?_)
  rw [← smul_sub]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))

/-- Let `R u` be functions locally integrable on `s`, indexed by a seminormed group, whose
integrals of `‖R u - R u'‖` over the support of a scalar function `g` are at most `C ‖u - u'‖`.
If `g` has compact support inside `s`, is continuous on its support and `‖g‖ ≤ B`, then
`u ↦ ∫ y in s, g y • R u y ∂μ` is Lipschitz with constant `B C`. -/
theorem lipschitzWith_setIntegral_smul {V : Type*} [SeminormedAddCommGroup V] {R : V → X → F}
    (hR : ∀ u, LocallyIntegrableOn (R u) s μ) (hg : ContinuousOn g (tsupport g))
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ s) {B C : ℝ} (hB : ∀ y, ‖g y‖ ≤ B)
    (hC : ∀ u u', ∫ y in tsupport g, ‖R u y - R u' y‖ ∂μ ≤ C * ‖u - u'‖) :
    LipschitzWith (B * C).toNNReal fun u ↦ ∫ y in s, g y • R u y ∂μ := by
  refine LipschitzWith.of_dist_le_mul fun u u' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h := (hR u).norm_setIntegral_smul_sub_setIntegral_smul_le (hR u') hg hgc hgs hB
  rcases le_or_gt 0 B with hB0 | hB0
  · calc _ ≤ _ := h
      _ ≤ B * (C * ‖u - u'‖) := mul_le_mul_of_nonneg_left (hC u u') hB0
      _ = B * C * ‖u - u'‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)
  · refine h.trans ((mul_nonpos_of_nonpos_of_nonneg hB0.le
      (integral_nonneg fun _ ↦ norm_nonneg _)).trans ?_)
    positivity

end PairingWithCompactSupport

/-- For `c ≠ 0` and `c ≠ ∞`, `u` is locally integrable on `s` for `c • μ` if and only if it is
for `μ`. -/
theorem locallyIntegrableOn_smul_measure_iff {X ε : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [TopologicalSpace ε] [ESeminormedAddMonoid ε] {μ : Measure X}
    {s : Set X} {u : X → ε} {c : ENNReal} (h0 : c ≠ 0) (htop : c ≠ ⊤) :
    LocallyIntegrableOn u s (c • μ) ↔ LocallyIntegrableOn u s μ :=
  ⟨fun h ↦ by
    simpa [smul_smul, ENNReal.inv_mul_cancel h0 htop] using
      h.smul_measure (ENNReal.inv_ne_top.2 h0),
    fun h ↦ h.smul_measure htop⟩

/-- A function is locally integrable on a union of open sets if and only if it is on each of
them. -/
theorem locallyIntegrableOn_iUnion_of_isOpen {X ε ι : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [TopologicalSpace ε] [ContinuousENorm ε] {μ : Measure X} {f : X → ε}
    {s : ι → Set X} (hs : ∀ i, IsOpen (s i)) :
    LocallyIntegrableOn f (⋃ i, s i) μ ↔ ∀ i, LocallyIntegrableOn f (s i) μ := by
  refine ⟨fun h i ↦ h.mono_set (subset_iUnion s i), fun h ↦
    locallyIntegrableOn_of_forall_exists_mem_nhdsWithin fun y hy ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  exact ⟨s i, mem_nhdsWithin_of_mem_nhds ((hs i).mem_nhds hi), h i⟩

end MeasureTheory

section ContinuousOn

open MeasureTheory

/-- A function continuous on an open set `U` that vanishes off a compact set `K ⊆ U` is
integrable for any measure finite on compact sets. No separation axiom is needed: the support of
such a function is open. -/
theorem ContinuousOn.integrable_of_forall_notMem_eq_zero {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {g : X → E} {U K : Set X} (hU : IsOpen U)
    (hg : ContinuousOn g U) (hK : IsCompact K) (hKU : K ⊆ U) (h0 : ∀ x ∉ K, g x = 0) :
    Integrable g μ := by
  have hs : Function.support g ⊆ K := fun x hx ↦ by_contra fun h ↦ hx (h0 x h)
  have hsU : U ∩ g ⁻¹' {0}ᶜ = Function.support g :=
    inter_eq_right.2 fun x hx ↦ hKU (hs hx)
  have hmeas : MeasurableSet (Function.support g) :=
    hsU ▸ (hg.isOpen_inter_preimage hU isOpen_compl_singleton).measurableSet
  exact ((hg.mono hKU).integrableOn_of_subset_isCompact hK hmeas hs
    ((measure_mono hs).trans_lt hK.measure_lt_top).ne).integrable_of_forall_notMem_eq_zero
    fun _ hx ↦ Function.notMem_support.1 hx

end ContinuousOn

end
