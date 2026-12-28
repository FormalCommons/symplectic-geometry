/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.Immersion.Chart
import SymplecticGeometry.Geometry.Manifold.TangentCone.LeftInverse

/-!
# The tangent cone of the image of a smooth embedding

Let `ι : N → M` be a `C^n` smooth embedding, `n ≠ 0`, with `N` without boundary; `M` may have
boundary. At every `x`, the tangent cone `TauCeti.mtangentConeAt J (range ι) (ι x)` of the image
is the range of the differential of `ι` at `x`
(`Manifold.IsSmoothEmbedding.mtangentConeAt_range_eq_range_mfderiv`); in particular so is its span
(`Manifold.IsSmoothEmbedding.span_mtangentConeAt_range_eq_range_mfderiv`). Tau Ceti's
`HasMFDerivAt.range_le_span_mtangentConeAt_range` gives one inclusion of the latter for any
differentiable map. As the differential of an immersion is injective, it is a linear isomorphism
from the tangent space at `x` onto that span
(`Manifold.IsSmoothEmbedding.mfderivEquivSpanMTangentConeAt`).

In the charts `φ` at `x` and `ψ` at `ι x` in which `ι` reads `u ↦ A (u, 0)` for a linear
isomorphism `A : E × F ≃ E''`, the map `g = φ⁻¹ ∘ fst ∘ A⁻¹ ∘ ψ`, that is `φ⁻¹` after the
tangential coordinate `Manifold.IsImmersionAtOfComplement.tangentialCoord` of the slice chart, is
differentiable at `ι x` and a left inverse of `ι` on the source of `φ`. So the differential of
`ι` maps the tangent cone of the source of `φ`, everything since `N` has no boundary, onto the
tangent cone of its image (`HasMFDerivWithinAt.image_mtangentConeAt_of_leftInvOn`). Since `ι` is
a topological embedding, that image is the intersection of the range of `ι` with an open
neighbourhood of `ι x`, and so has the tangent cone of the range there.

## Main results

* `Manifold.IsSmoothEmbedding.mtangentConeAt_range_eq_range_mfderiv`: the tangent cone of the
  image of a smooth embedding is the range of its differential.
* `Manifold.IsSmoothEmbedding.span_mtangentConeAt_range_eq_range_mfderiv`: the same for the span
  of the tangent cone.

## Main definitions

* `Manifold.IsSmoothEmbedding.mfderivEquivSpanMTangentConeAt`: the differential of a smooth
  embedding, as a linear isomorphism onto the span of the tangent cone of its image.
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
  let h := (hι.isImmersion.isImmersionAt x).isImmersionAtOfComplement_complement
  set φ := h.domChart
  let g : M → N := (φ.extend I).symm ∘ h.tangentialCoord
  have hφ : φ ∈ IsManifold.maximalAtlas I 1 N :=
    IsManifold.maximalAtlas_subset_of_le hn1 h.domChart_mem_maximalAtlas
  have hxφ : x ∈ φ.source := h.mem_domChart_source
  -- On the source of `φ`, the tangential coordinate of `ι` is `φ`, so `g` is a left inverse.
  have hgι : LeftInvOn g ι φ.source := fun w hw ↦ by
    simp only [g, comp_apply, h.tangentialCoord_eq_domChart_extend hw]
    -- `φ` abbreviates `h.domChart`, which the rewrite above brings in.
    exact φ.extend_left_inv hw
  -- `g` is differentiable at `ι x`.
  have hgd : MDifferentiableAt J I g (ι x) := by
    have hψd : MDifferentiableAt J 𝓘(𝕜, E) h.tangentialCoord (ι x) :=
      (h.contMDiffOn_tangentialCoord.contMDiffAt
        (h.codChart.open_source.mem_nhds h.mem_codChart_source)).mdifferentiableAt hn
    have hφs : MDifferentiableAt 𝓘(𝕜, E) I (φ.extend I).symm (h.tangentialCoord (ι x)) := by
      rw [h.tangentialCoord_eq_domChart_extend hxφ, ← mdifferentiableWithinAt_univ,
        ← I.range_eq_univ]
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

/-- **The differential of a smooth embedding onto the tangent space of its image.** If
`ι : N → M` is a `C^n` smooth embedding, `n ≠ 0`, and `N` has no boundary, then the differential
of `ι` at `x` is a linear isomorphism from the tangent space of `N` at `x` onto the span of the
tangent cone of the range of `ι` at `ι x`
(`Manifold.IsSmoothEmbedding.coe_mfderivEquivSpanMTangentConeAt_apply`). -/
noncomputable def mfderivEquivSpanMTangentConeAt (hι : IsSmoothEmbedding I J n ι) (hn : n ≠ 0)
    (x : N) :
    TangentSpace I x ≃ₗ[𝕜] Submodule.span 𝕜 (TauCeti.mtangentConeAt J (range ι) (ι x)) :=
  (LinearEquiv.ofInjective ((mfderiv I J ι x).toLinearMap : E →ₗ[𝕜] E')
    (hι.isImmersion.mfderiv_injective hn x)).trans
    (LinearEquiv.ofEq _ _ (hι.span_mtangentConeAt_range_eq_range_mfderiv hn x).symm)

/-- `Manifold.IsSmoothEmbedding.mfderivEquivSpanMTangentConeAt` is the differential of `ι` on
vectors. -/
@[simp]
theorem coe_mfderivEquivSpanMTangentConeAt_apply (hι : IsSmoothEmbedding I J n ι) (hn : n ≠ 0)
    (x : N) (v : TangentSpace I x) :
    (hι.mfderivEquivSpanMTangentConeAt hn x v : E') = mfderiv I J ι x v :=
  (rfl)

/-- The differential of `ι` at `x` sends the inverse of
`Manifold.IsSmoothEmbedding.mfderivEquivSpanMTangentConeAt` at a vector `u` of the span of the
tangent cone back to `u`. -/
@[simp]
theorem mfderiv_mfderivEquivSpanMTangentConeAt_symm_apply (hι : IsSmoothEmbedding I J n ι)
    (hn : n ≠ 0) (x : N)
    (u : Submodule.span 𝕜 (TauCeti.mtangentConeAt J (range ι) (ι x))) :
    mfderiv I J ι x ((hι.mfderivEquivSpanMTangentConeAt hn x).symm u) = (u : E') := by
  rw [← coe_mfderivEquivSpanMTangentConeAt_apply hι hn, LinearEquiv.apply_symm_apply]

end Manifold.IsSmoothEmbedding

end
