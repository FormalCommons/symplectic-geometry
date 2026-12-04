/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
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
`MeasureTheory.integrable_smul_measure`.

Finally, pairing a function locally integrable on a measurable set `s` with a continuous test
function `g` of compact support inside `s` depends continuously on the function in `L¹` on the
support of `g`: the difference of the two integrals over `s` is at most a bound of `‖g‖` times
the integral of `‖a - b‖` over `tsupport g`
(`MeasureTheory.LocallyIntegrableOn.norm_setIntegral_mul_sub_setIntegral_mul_le`).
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

/-- For `a` and `b` locally integrable on a measurable set `s` and a continuous `g` with compact
support inside `s` and `‖g‖ ≤ B`, the integrals of `a g` and `b g` over `s` differ by at most
`B` times the integral of `‖a - b‖` over the support of `g`. -/
theorem norm_setIntegral_mul_sub_setIntegral_mul_le {𝕜 : Type*}
    [RCLike 𝕜] {μ : Measure X} {s : Set X} (hs : MeasurableSet s) {a b g : X → 𝕜}
    (ha : LocallyIntegrableOn a s μ) (hb : LocallyIntegrableOn b s μ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ s) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) :
    ‖∫ y in s, a y * g y ∂μ - ∫ y in s, b y * g y ∂μ‖ ≤
      B * ∫ y in tsupport g, ‖a y - b y‖ ∂μ := by
  have hab := (ha.integrableOn_compact_subset hgs hgc).sub (hb.integrableOn_compact_subset hgs hgc)
  rw [← integral_sub
    (by exact (ha.integrable_smul_right_of_hasCompactSupport hg.continuousOn hgc hgs).restrict)
    (by exact (hb.integrable_smul_right_of_hasCompactSupport hg.continuousOn hgc hgs).restrict),
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans <|
    ((setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs hgs fun y hy ↦ ?_).trans_le ?_)
  · simp [image_eq_zero_of_notMem_tsupport hy.2]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hab.norm.const_mul B)
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← sub_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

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

end MeasureTheory

end
