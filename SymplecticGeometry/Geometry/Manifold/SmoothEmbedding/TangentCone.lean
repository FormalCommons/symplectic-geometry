/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import SymplecticGeometry.Geometry.Manifold.TangentCone.LeftInverse

/-!
# The tangent cone of the image of a smooth embedding

Let `ι : N → M` be a `C^n` smooth embedding, `n ≠ 0`, with `N` without boundary; `M` may have
boundary. At every `x`, the tangent cone `TauCeti.mtangentConeAt J (range ι) (ι x)` of the image
is the range of the differential of `ι` at `x`
(`Manifold.IsSmoothEmbedding.mtangentConeAt_range_eq_range_mfderiv`); in particular so is its span
(`Manifold.IsSmoothEmbedding.span_mtangentConeAt_range_eq_range_mfderiv`). Tau Ceti's
`HasMFDerivAt.range_le_span_mtangentConeAt_range` gives one inclusion of the latter for any
differentiable map.

In the charts `φ` at `x` and `ψ` at `ι x` in which `ι` reads `u ↦ A (u, 0)` for a linear
isomorphism `A : E × F ≃ E''`, the map `g = φ⁻¹ ∘ fst ∘ A⁻¹ ∘ ψ` is differentiable at `ι x` and a
left inverse of `ι` on the source of `φ`. So the differential of `ι` maps the tangent cone of the
source of `φ`, everything since `N` has no boundary, onto the tangent cone of its image
(`HasMFDerivWithinAt.image_mtangentConeAt_of_leftInvOn`). Since `ι` is a topological embedding,
that image is the intersection of the range of `ι` with an open neighbourhood of `ι x`, and so has
the tangent cone of the range there.

## Main results

* `Manifold.IsSmoothEmbedding.mtangentConeAt_range_eq_range_mfderiv`: the tangent cone of the
  image of a smooth embedding is the range of its differential.
* `Manifold.IsSmoothEmbedding.span_mtangentConeAt_range_eq_range_mfderiv`: the same for the span
  of the tangent cone.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace Manifold.IsSmoothEmbedding

variable {𝕜 E H N E' H' M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {n : ℕ∞ω} [IsManifold I n N] [IsManifold J n M] {ι : N → M}

/-- **The tangent cone of the image of a smooth embedding.** If `ι : N → M` is a `C^n` smooth
embedding, `n ≠ 0`, and `N` has no boundary, then the tangent cone of the range of `ι` at `ι x` is
the range of the differential of `ι` at `x`. -/
theorem mtangentConeAt_range_eq_range_mfderiv (hι : IsSmoothEmbedding I J n ι) (hn : n ≠ 0)
    (x : N) :
    TauCeti.mtangentConeAt J (range ι) (ι x) = range (mfderiv I J ι x) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := ENat.one_le_iff_ne_zero_withTop.2 hn
  have : IsManifold I 1 N := IsManifold.of_le (n := n) hn1
  have : IsManifold J 1 M := IsManifold.of_le (n := n) hn1
  let h := hι.isImmersion.isImmersionAt x
  set φ := h.domChart
  set ψ := h.codChart
  let r : E' →L[𝕜] E := (ContinuousLinearMap.fst 𝕜 E h.complement).comp
    (h.equiv.symm : E' →L[𝕜] E × h.complement)
  let g : M → N := (φ.extend I).symm ∘ r ∘ ψ.extend J
  have hφ : φ ∈ IsManifold.maximalAtlas I 1 N :=
    IsManifold.maximalAtlas_subset_of_le hn1 h.domChart_mem_maximalAtlas
  have hψ : ψ ∈ IsManifold.maximalAtlas J 1 M :=
    IsManifold.maximalAtlas_subset_of_le hn1 h.codChart_mem_maximalAtlas
  have hxφ : x ∈ φ.source := h.mem_domChart_source
  -- On the source of `φ`, `ι` reads `u ↦ A (u, 0)` in the charts, so `r` recovers `u`.
  have hread : ∀ w ∈ φ.source, r (ψ.extend J (ι w)) = φ.extend I w := by
    intro w hw
    have hu : φ.extend I w ∈ (φ.extend I).target :=
      (φ.extend I).map_source (by rwa [φ.extend_source])
    have hw' : ψ.extend J (ι ((φ.extend I).symm (φ.extend I w))) = h.equiv (φ.extend I w, 0) :=
      h.writtenInCharts hu
    rw [φ.extend_left_inv hw] at hw'
    rw [hw']
    simp [r]
  have hgι : LeftInvOn g ι φ.source := fun w hw ↦ by
    simp only [g, comp_apply, hread w hw, φ.extend_left_inv hw]
  -- `g` is differentiable at `ι x`.
  have hgd : MDifferentiableAt J I g (ι x) := by
    have hψd : MDifferentiableAt J 𝓘(𝕜, E) (r ∘ ψ.extend J) (ι x) :=
      r.mdifferentiableAt.comp _ (ψ.mdifferentiableAt_extend hψ h.mem_codChart_source)
    have hφs : MDifferentiableAt 𝓘(𝕜, E) I (φ.extend I).symm ((r ∘ ψ.extend J) (ι x)) := by
      rw [comp_apply, hread x hxφ, ← mdifferentiableWithinAt_univ, ← I.range_eq_univ]
      exact mdifferentiableWithinAt_extend_symm hφ
        ((φ.extend I).map_source (by rwa [φ.extend_source]))
    exact hφs.comp _ hψd
  have hιd : MDifferentiableAt I J ι x := (hι.contMDiff x).mdifferentiableAt hn
  have himage := hιd.hasMFDerivAt.hasMFDerivWithinAt.image_mtangentConeAt_of_leftInvOn
    (s := φ.source) hgd.hasMFDerivAt.hasMFDerivWithinAt (by rwa [insert_eq_of_mem hxφ])
  -- Near `ι x`, the range of `ι` is the image of the source of `φ`.
  obtain ⟨U, hU, hUφ⟩ := isOpen_induced_iff.1
    (hι.isEmbedding.eq_induced ▸ φ.open_source : IsOpen[TopologicalSpace.induced ι _] φ.source)
  have hrange : range ι ∩ U = ι '' φ.source := by
    rw [← hUφ, image_preimage_eq_range_inter, inter_comm]
  rw [← TauCeti.mtangentConeAt_inter_nhds (hU.mem_nhds (by rw [← mem_preimage, hUφ]; exact hxφ)),
    hrange, ← himage, TauCeti.mtangentConeAt_eq_univ_of_mem_nhds (φ.open_source.mem_nhds hxφ)]
  exact image_univ

/-- **The tangent space of the image of a smooth embedding.** If `ι : N → M` is a `C^n` smooth
embedding, `n ≠ 0`, and `N` has no boundary, then the span of the tangent cone of the range of `ι`
at `ι x` is the range of the differential of `ι` at `x`. -/
theorem span_mtangentConeAt_range_eq_range_mfderiv (hι : IsSmoothEmbedding I J n ι) (hn : n ≠ 0)
    (x : N) :
    Submodule.span 𝕜 (TauCeti.mtangentConeAt J (range ι) (ι x)) =
      LinearMap.range ((mfderiv I J ι x).toLinearMap : E →ₗ[𝕜] E') := by
  rw [hι.mtangentConeAt_range_eq_range_mfderiv hn x]
  exact Submodule.span_eq (LinearMap.range ((mfderiv I J ι x).toLinearMap : E →ₗ[𝕜] E'))

end Manifold.IsSmoothEmbedding

end
