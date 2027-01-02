/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.RegularValue
public import SymplecticGeometry.Geometry.Manifold.ContMDiff.Near
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Extension
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.SmoothEmbedding

/-!
# Smooth functions on a regular sublevel

Let `e : W → M` be a smooth embedding of a manifold with boundary onto a regular sublevel
`{ρ ≤ 0}` of a boundaryless manifold. This file shows that the smooth functions on `W` are exactly
the functions `f ∘ e` with `f` smooth near the sublevel, in the sense of
`SymplecticGeometry.ContMDiffNear`. So the functions smooth near a regular sublevel are the smooth
functions of the manifold with boundary that it is.

## Main results

* `Manifold.IsSmoothEmbedding.exists_contMDiffNear_comp_eq_iff`: a function on `W` is `C^k`
  exactly when it is `f ∘ e` for some `f` that is `C^k` near `{ρ ≤ 0}`. The proof transports the
  function to the sublevel by Tau Ceti's
  `Manifold.IsSmoothEmbedding.scalarRegularSublevelDiffeomorph` and extends it by Tau Ceti's
  `TauCeti.exists_contMDiff_extension_scalarRegularSublevel`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Proposition 5.47 and Lemma 2.26.
-/

public section

open Function Module Set TauCeti SymplecticGeometry
open scoped ContDiff Manifold

namespace Manifold.IsSmoothEmbedding

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {ρ : M → ℝ}
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W] {e : W → M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ∞}

/-- **Smooth functions on a regular sublevel.** Let `ρ` be a smooth function with regular value
`0` on a `σ`-compact Hausdorff manifold `M` of dimension `n + 1`, and `e : W → M` a smooth
embedding of a manifold with boundary with range `{ρ ≤ 0}`. A function `g` on `W` with values in
a real Banach space is `C^k` exactly when it is `f ∘ e` for some `f` that is `C^k` near
`{ρ ≤ 0}`. -/
theorem exists_contMDiffNear_comp_eq_iff (he : IsSmoothEmbedding (𝓡∂ (n + 1)) I ∞ e)
    (hrange : range e = {x | ρ x ≤ 0}) (hreg : IsRegularValue I 𝓘(ℝ) ρ 0)
    (hn : finrank ℝ E = n + 1) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) {g : W → F} :
    (∃ f : M → F, ContMDiffNear I 𝓘(ℝ, F) k f {x | ρ x ≤ 0} ∧ f ∘ e = g) ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g := by
  refine ⟨fun ⟨f, hf, hfg⟩ ↦ hfg ▸ hf.contMDiffOn.comp_contMDiff
    (he.isImmersion.contMDiff.of_le (by exact_mod_cast le_top))
    fun x ↦ hrange ▸ mem_range_self x, fun hg ↦ ?_⟩
  have hm : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  let φ := he.scalarRegularSublevelDiffeomorph hrange hreg hn hm hρ
  let := scalarRegularSublevelChartedSpace (hρ.of_le hm) hreg hn
  obtain ⟨G, hG, hGg⟩ := exists_contMDiff_extension_scalarRegularSublevel hm hρ hreg hn
    (by exact_mod_cast le_top) (hg.comp (φ.symm.contMDiff.of_le (by exact_mod_cast le_top)))
  refine ⟨G, hG.contMDiffNear, funext fun x ↦ ?_⟩
  have := congrFun hGg (φ x)
  simp only [comp_apply, Diffeomorph.symm_apply_apply] at this
  rw [comp_apply, ← this, he.coe_scalarRegularSublevelDiffeomorph_apply hrange hreg hn hm hρ]

end Manifold.IsSmoothEmbedding

end
