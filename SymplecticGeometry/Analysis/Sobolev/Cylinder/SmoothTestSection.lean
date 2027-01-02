/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
import TauCeti.Analysis.Sobolev.Strip.Jet

/-!
# Smooth test sections of the cylinder

The submodule `SymplecticGeometry.CylinderSobolev.smoothTestSection F` of the maps `ℝ × ℝ → F`
that are smooth, of period one in `t` and zero for `|s|` large: the smooth sections of compact
support of the trivial bundle with fibre `F` over the cylinder `ℝ × S¹`, read on the strip.

## Main results

* `smoothTestSection_le_testSection`: they are test sections in Tau Ceti's sense
  (`TauCeti.CylinderSobolev.testSection`, where `C²` is asked for).
* `iteratedFDeriv_apply_mem_smoothTestSection`: each `z ↦ Dʲ ξ z v` is again a smooth test
  section.
* `memLp_of_mem_smoothTestSection`, `exists_eq_zero_of_mem_smoothTestSection`: a smooth test
  section lies in every `Lᵖ` of the strip and vanishes where `|z.1|` is large.
* In the namespace `TauCeti.CylinderSobolev`, every test section lies in every `Lᵖ` of the strip
  (`memLp_stripMeasure_of_mem_testSection`) and its iterated derivatives vanish for `|s|` large
  (`exists_iteratedFDeriv_eq_zero_of_mem_testSection`), as do those of every map `ℝ × ℝ → V`
  that vanishes for `|s| ≥ R` (`SymplecticGeometry.iteratedFDeriv_eq_zero_of_lt_abs`).

The definition of `smoothTestSection` and the periodicity of the derivatives in
`iteratedFDeriv_apply_mem_smoothTestSection` follow Tau Ceti's
`TauCeti.CylinderSobolev.testSection` and `TauCeti.CylinderSobolev.jet_add_one_of_periodic`.
-/

public section

open MeasureTheory Filter Topology
open TauCeti.StripSobolev (stripMeasure)
open TauCeti.CylinderSobolev (testSection mem_testSection_iff)
open scoped ENNReal

namespace SymplecticGeometry

/-- The iterated derivatives of a map `ℝ × ℝ → V` that vanishes for `|s| ≥ R` vanish for
`|s| > R`. -/
theorem iteratedFDeriv_eq_zero_of_lt_abs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : ℝ × ℝ → V} {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) {z : ℝ × ℝ} (hz : R < |z.1|)
    (j : ℕ) : iteratedFDeriv ℝ j ξ z = 0 := by
  have hU : {w : ℝ × ℝ | R < |w.1|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds hz
  have h : ξ =ᶠ[𝓝 z] fun _ ↦ 0 :=
    Filter.eventually_of_mem hU fun w (hw : R < |w.1|) ↦ hR w.1 w.2 hw.le
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]

end SymplecticGeometry

open SymplecticGeometry (iteratedFDeriv_eq_zero_of_lt_abs)

namespace TauCeti.CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ξ : ℝ × ℝ → V}

/-- The iterated derivatives of a test section vanish for `|s|` large. -/
theorem exists_iteratedFDeriv_eq_zero_of_mem_testSection (hξ : ξ ∈ testSection V) :
    ∃ R, ∀ z : ℝ × ℝ, R < |z.1| → ∀ j, iteratedFDeriv ℝ j ξ z = 0 := by
  obtain ⟨-, -, R, hR⟩ := mem_testSection_iff.1 hξ
  exact ⟨R, fun z hz j ↦ iteratedFDeriv_eq_zero_of_lt_abs hR hz j⟩

/-- A test section lies in every `Lᵖ` of the strip. -/
theorem memLp_stripMeasure_of_mem_testSection (hξ : ξ ∈ testSection V) (q : ℝ≥0∞) :
    MemLp ξ q stripMeasure := by
  obtain ⟨hξc, -, R, hR⟩ := mem_testSection_iff.1 hξ
  exact TauCeti.StripSobolev.memLp_stripMeasure_of_continuous hξc.continuous
    (fun z hz ↦ hR z.1 z.2 hz.le) q

end TauCeti.CylinderSobolev

open TauCeti.CylinderSobolev (exists_iteratedFDeriv_eq_zero_of_mem_testSection
  memLp_stripMeasure_of_mem_testSection)

namespace SymplecticGeometry.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Smooth test sections -/

variable (F) in
/-- The smooth test sections of the trivial bundle with fibre `F` over the cylinder: smooth maps
`ξ : ℝ × ℝ → F` of period one in `t` that vanish for `|s|` large. -/
def smoothTestSection : Submodule ℝ (ℝ × ℝ → F) where
  carrier := {ξ | ContDiff ℝ (⊤ : ℕ∞) ξ ∧ (∀ s t, ξ (s, t + 1) = ξ (s, t)) ∧
    ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0}
  zero_mem' := ⟨contDiff_const, fun _ _ ↦ rfl, 0, fun _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro ξ η ⟨hξ, hξp, R, hR⟩ ⟨hη, hηp, R', hR'⟩
    refine ⟨hξ.add hη, fun s t ↦ by simp [hξp, hηp], max R R', fun s t hs ↦ ?_⟩
    simp [hR s t ((le_max_left _ _).trans hs), hR' s t ((le_max_right _ _).trans hs)]
  smul_mem' := by
    rintro c ξ ⟨hξ, hξp, R, hR⟩
    exact ⟨contDiff_const.smul hξ, fun s t ↦ by simp [hξp], R, fun s t hs ↦ by simp [hR s t hs]⟩

/-- Membership in the smooth test sections. -/
theorem mem_smoothTestSection_iff {ξ : ℝ × ℝ → F} : ξ ∈ smoothTestSection F ↔
    ContDiff ℝ (⊤ : ℕ∞) ξ ∧ (∀ s t, ξ (s, t + 1) = ξ (s, t)) ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0 :=
  Iff.rfl

variable {ξ : ℝ × ℝ → F}

/-- A smooth test section is a test section in Tau Ceti's sense, of class `C²`. -/
theorem smoothTestSection_le_testSection : smoothTestSection F ≤ testSection F :=
  fun _ ⟨hξ, hξp, hR⟩ ↦ mem_testSection_iff.2 ⟨contDiff_infty.1 hξ 2, hξp, hR⟩

/-- A smooth test section is of class `Cⁿ` for every `n : ℕ`. -/
theorem contDiff_of_mem_smoothTestSection (hξ : ξ ∈ smoothTestSection F) (n : ℕ) :
    ContDiff ℝ n ξ :=
  contDiff_infty.1 hξ.1 n

/-- A smooth test section lies in every `Lᵖ` of the strip. -/
theorem memLp_of_mem_smoothTestSection (hξ : ξ ∈ smoothTestSection F) (q : ℝ≥0∞) :
    MemLp ξ q stripMeasure :=
  memLp_stripMeasure_of_mem_testSection (smoothTestSection_le_testSection hξ) q

/-- **The derivatives of a smooth test section, at fixed vectors, are smooth test sections.** -/
theorem iteratedFDeriv_apply_mem_smoothTestSection (hξ : ξ ∈ smoothTestSection F) (j : ℕ)
    (v : Fin j → ℝ × ℝ) : (fun z ↦ iteratedFDeriv ℝ j ξ z v) ∈ smoothTestSection F := by
  obtain ⟨R, hR⟩ :=
    exists_iteratedFDeriv_eq_zero_of_mem_testSection (smoothTestSection_le_testSection hξ)
  refine ⟨?_, fun s t ↦ ?_, R + 1, fun s t hs ↦ ?_⟩
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) F v).contDiff.comp
      (contDiff_infty.2 fun n ↦
        (contDiff_of_mem_smoothTestSection hξ (n + j)).iteratedFDeriv_right (by norm_cast))
  · dsimp only
    have hper : (fun z ↦ ξ (z + ((0 : ℝ), (1 : ℝ)))) = ξ :=
      funext fun ⟨s, t⟩ ↦ by simpa using hξ.2.1 s t
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := ξ) j ((0 : ℝ), (1 : ℝ)) (s, t)
    rw [hper] at h
    simp only [Prod.mk_add_mk, add_zero] at h
    rw [← h]
  · dsimp only
    rw [hR (s, t) (by simp only; linarith) j, zero_apply]

/-- A smooth test section vanishes at the points `z` with `|z.1|` large. -/
theorem exists_eq_zero_of_mem_smoothTestSection (hξ : ξ ∈ smoothTestSection F) :
    ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → ξ z = 0 :=
  (mem_smoothTestSection_iff.1 hξ).2.2.imp fun _ hR z hz ↦ hR z.1 z.2 hz

end SymplecticGeometry.CylinderSobolev

end
