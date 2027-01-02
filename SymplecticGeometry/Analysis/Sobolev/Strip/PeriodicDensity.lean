/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.SmoothTestSection
import SymplecticGeometry.Geometry.Manifold.SmoothApprox.LpOpen
import TauCeti.Analysis.Calculus.ContDiff.Periodization
import TauCeti.Analysis.Sobolev.Strip.Jet

/-!
# Smooth periodic sections are dense in `Lᵖ` of the strip

For `1 ≤ p < ∞`, the classes of the smooth test sections
`SymplecticGeometry.CylinderSobolev.smoothTestSection F`, the smooth maps `ℝ × ℝ → F` of period
one in `t` that vanish for `|s|` large, are dense in `Lp F p stripMeasure`
(`SymplecticGeometry.CylinderSobolev.denseRange_toLp_smoothTestSection`). These are the smooth
sections of the cylinder `ℝ × S¹` of compact support, read on the strip `ℝ × [0, 1]`.

The library's `MeasureTheory.Lp.dense_hasCompactSupport_contMDiff_tsupport_subset` gives the density
of smooth maps with compact support in the open band `ℝ × (0, 1)`, which carries the strip measure.
The periodization `Σₖ h(s, t + k)` of such a map `h` (Tau Ceti's `TauCeti.periodizeSnd`) is
smooth and periodic, and agrees with `h` on the strip, where the translates `h(s, t ± 1)` vanish.
This is the step of Tau Ceti's `TauCeti.CylinderSobolev.dense_testSectionLp`, which proves the
density of `C²` test sections in `L²`, from a map supported in a band to a test section.
-/

public section

open MeasureTheory Set TauCeti
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_restrict_univ_prod_Ioo)
open scoped ENNReal Manifold

namespace SymplecticGeometry.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}

/-- **Smooth test sections are dense in `Lᵖ` of the strip.** For `1 ≤ p < ∞`, the classes in
`Lp F p stripMeasure` of the smooth test sections, the smooth maps `ℝ × ℝ → F` of period one in
the second variable that vanish for `|s|` large, are dense. -/
theorem denseRange_toLp_smoothTestSection [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange fun ξ : smoothTestSection F ↦
      (memLp_of_mem_smoothTestSection ξ.property p).toLp (ξ : ℝ × ℝ → F) := by
  have hΩ : IsOpen (univ ×ˢ Ioo (0 : ℝ) 1) := (isOpen_univ (X := ℝ)).prod isOpen_Ioo
  have hμ : volume.restrict (univ ×ˢ Icc (0 : ℝ) 1) = volume.restrict (univ ×ˢ Ioo (0 : ℝ) 1) :=
    stripMeasure_eq_restrict_univ_prod_Ioo
  refine (Lp.dense_hasCompactSupport_contMDiff_tsupport_subset 𝓘(ℝ, ℝ × ℝ) (F := F) hp hΩ
    (by rw [hμ, Measure.restrict_apply' hΩ.measurableSet]; simp)
    (fun K hK _ ↦ (Measure.restrict_le_self K).trans_lt hK.measure_lt_top)).mono ?_
  rintro f ⟨h, hfh, hc, hsub, hsm⟩
  have hsupp (z : ℝ × ℝ) (hz : h z ≠ 0) : z.2 ∈ Ioo (0 : ℝ) 1 :=
    (hsub (subset_tsupport h hz)).2
  -- `h` vanishes for `|s|` large, since its support is bounded.
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hmem : periodizeSnd h ∈ smoothTestSection F := by
    refine mem_smoothTestSection_iff.2 ⟨contDiff_periodizeSnd (contMDiff_iff_contDiff.1 hsm) hsupp,
      periodizeSnd_add_one h, R + 1, fun s t hs ↦ ?_⟩
    rw [periodizeSnd_apply]
    refine (tsum_congr fun k ↦ image_eq_zero_of_notMem_tsupport fun hk ↦ ?_).trans tsum_zero
    have hk' := (norm_fst_le _).trans (mem_closedBall_zero_iff.1 (hR hk))
    rw [Real.norm_eq_abs] at hk'
    simp only at hk'
    linarith
  refine ⟨⟨_, hmem⟩, Lp.ext ((MemLp.coeFn_toLp _).trans ?_)⟩
  filter_upwards [hfh, ae_restrict_mem ((MeasurableSet.univ (α := ℝ)).prod measurableSet_Icc)]
    with z hz hmem
  obtain ⟨-, ht⟩ := hmem
  rw [hz, ← Prod.mk.eta (p := z), periodizeSnd_eq_of_mem_Icc
    (fun z hz ↦ Ioo_subset_Ioo (by norm_num) (by norm_num) (hsupp z hz)) ht]
  have h₁ : h (z.1, z.2 + 1) = 0 := by
    by_contra hne
    have := (hsupp _ hne).2
    simp only at this
    linarith [ht.1]
  have h₂ : h (z.1, z.2 - 1) = 0 := by
    by_contra hne
    have := (hsupp _ hne).1
    simp only at this
    linarith [ht.2]
  rw [h₁, h₂, zero_add, add_zero]

end SymplecticGeometry.CylinderSobolev
