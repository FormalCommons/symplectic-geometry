/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import SymplecticGeometry.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Geometry.Manifold.SmoothApprox.Lp

/-!
# Smooth approximation in `Lᵖ` on an open subset of a manifold

Let `M` be a finite-dimensional real manifold, Hausdorff and second countable, with a measure `μ`
on its Borel sets, and let `Ω ⊆ M` be open. The measure need only be finite on the compact subsets
of `Ω`: a weighted measure `exp (-ψ) • μ` restricted to `Ω`, for a weight `ψ` that blows up at the
boundary of `Ω`, is the case in view. Then:

* `MeasureTheory.MemLp.exists_contMDiff_tsupport_subset_eLpNorm_sub_le_of_isOpen`: a function in
  `Lᵖ`, `1 ≤ p < ∞`, vanishing almost everywhere off `Ω`, is the `Lᵖ` limit of smooth functions
  with compact support inside `Ω`;
* `MeasureTheory.Lp.dense_hasCompactSupport_contMDiff_tsupport_subset`: if moreover `μ` does not
  charge the complement of `Ω`, the classes of such smooth functions are dense in `Lp F p μ`.

Tau Ceti's `MeasureTheory.MemLp.exists_contMDiff_tsupport_subset_eLpNorm_sub_le` asks for a
measure finite on every compact subset of `M`, so it does not apply to `μ` itself. The proof cuts
the function off to a compact subset `K` of `Ω` with a small `Lᵖ` tail
(`MeasureTheory.MemLp.exists_isCompact_subset_eLpNorm_indicator_compl_lt`, `Ω` being σ-compact),
and applies Tau Ceti's lemma to the cut-off function and to `μ` restricted to the closure of an open
neighbourhood `U` of `K` that is relatively compact in `Ω`; there `μ` is finite, and the
approximants have support in `U`. The density statement follows Mathlib's
`MeasureTheory.Lp.dense_hasCompactSupport_contDiff` on normed spaces.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Manifold ContDiff Topology

namespace MeasureTheory

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure M} {p : ℝ≥0∞} {Ω : Set M}

/-- On a finite-dimensional Hausdorff second-countable manifold, let `Ω` be open and `μ` a measure
finite on the compact subsets of `Ω`. A function in `Lᵖ(μ)`, `1 ≤ p < ∞`, vanishing almost
everywhere off `Ω`, is the `Lᵖ` limit of smooth compactly supported functions with topological
support in `Ω`. -/
theorem MemLp.exists_contMDiff_tsupport_subset_eLpNorm_sub_le_of_isOpen (hp : p ≠ ⊤)
    (hp₁ : 1 ≤ p) (hΩ : IsOpen Ω) (hμΩ : ∀ K, IsCompact K → K ⊆ Ω → μ K < (∞ : ℝ≥0∞)) {f : M → F}
    (hf : MemLp f p μ) (hfΩ : ∀ᵐ x ∂μ, x ∉ Ω → f x = 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯, HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      eLpNorm (f - ⇑g) p μ ≤ ε := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  have hΩσ : IsSigmaCompact Ω := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  -- A compact `K ⊆ Ω` off which `f` is small, and an open `U ⊇ K` relatively compact in `Ω`.
  obtain ⟨K, hK, hKΩ, hfK⟩ := hf.exists_isCompact_subset_eLpNorm_indicator_compl_lt hp hΩσ hfΩ hε2
  obtain ⟨U, hU, hKU, hUΩ, hUc⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  have : IsFiniteMeasure (μ.restrict (closure U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμΩ _ hUc hUΩ⟩
  -- Approximate the cut-off `K.indicator f` for `μ` restricted to `closure U`.
  obtain ⟨g, hgc, hgU, hg⟩ := MemLp.exists_contMDiff_tsupport_subset_eLpNorm_sub_le I hp hp₁
    ((hf.restrict (closure U)).indicator hK.measurableSet.nullMeasurableSet) hK.isClosed
    (hU.mem_nhdsSet.2 hKU) (ae_of_all _ fun x hx ↦ indicator_of_notMem hx f) hε2
  refine ⟨g, hgc, hgU.trans (subset_closure.trans hUΩ), ?_⟩
  have hgm : AEStronglyMeasurable (g : M → F) μ := g.contMDiff.continuous.aestronglyMeasurable
  have hfKm : AEStronglyMeasurable (K.indicator f) μ :=
    hf.aestronglyMeasurable.indicator hK.measurableSet
  -- `K.indicator f - g` vanishes off `closure U`, so its norm does not see the restriction.
  have hsupp : (K.indicator f - ⇑g).support ⊆ closure U :=
    (Function.support_sub _ _).trans (union_subset
      (support_indicator_subset.trans (hKU.trans subset_closure))
      ((subset_tsupport g).trans (hgU.trans subset_closure)))
  rw [eLpNorm_restrict_eq_of_support_subset (hfKm.sub hgm) hsupp] at hg
  calc eLpNorm (f - ⇑g) p μ = eLpNorm (Kᶜ.indicator f + (K.indicator f - ⇑g)) p μ := by
        rw [indicator_compl, sub_add_sub_cancel]
    _ ≤ eLpNorm (Kᶜ.indicator f) p μ + eLpNorm (K.indicator f - ⇑g) p μ := eLpNorm_add_le hp₁
    _ ≤ ε / 2 + ε / 2 := add_le_add hfK.le hg
    _ = ε := ENNReal.add_halves ε

/-- On a finite-dimensional Hausdorff second-countable manifold, let `Ω` be open and `μ` a measure
that does not charge the complement of `Ω` and is finite on the compact subsets of `Ω`. For
`1 ≤ p < ∞`, the classes of smooth functions with compact support inside `Ω` are dense in
`Lp F p μ`. -/
theorem Lp.dense_hasCompactSupport_contMDiff_tsupport_subset (hp : p ≠ ⊤) [hp₁ : Fact (1 ≤ p)]
    (hΩ : IsOpen Ω) (hμΩc : μ Ωᶜ = 0) (hμΩ : ∀ K, IsCompact K → K ⊆ Ω → μ K < (∞ : ℝ≥0∞)) :
    Dense {f : Lp F p μ | ∃ g : M → F, f =ᵐ[μ] g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      ContMDiff I 𝓘(ℝ, F) ∞ g} := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε ↦ ?_
  have hfΩ : ∀ᵐ x ∂μ, x ∉ Ω → f x = 0 := measure_mono_null (fun x hx ↦ by grind) hμΩc
  obtain ⟨g, hgc, hgΩ, hfg⟩ :=
    (Lp.memLp f).exists_contMDiff_tsupport_subset_eLpNorm_sub_le_of_isOpen
      I hp hp₁.out hΩ hμΩ hfΩ (ENNReal.ofReal_pos.2 hε).ne'
  have hfg' : MemLp (⇑f - ⇑g) p μ := memLp_iff.2 (hfg.trans_lt ENNReal.ofReal_lt_top)
  have hg : MemLp (g : M → F) p μ := by simpa using (Lp.memLp f).sub hfg'
  refine ⟨hg.toLp, ⟨g, hg.coeFn_toLp, hgc, hgΩ, g.contMDiff⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_comm, Lp.dist_def,
    ← ENNReal.le_ofReal_iff_toReal_le ((Lp.memLp f).sub (Lp.memLp hg.toLp)).eLpNorm_ne_top hε.le]
  convert hfg using 1
  apply eLpNorm_congr_ae
  gcongr
  exact hg.coeFn_toLp

end MeasureTheory
