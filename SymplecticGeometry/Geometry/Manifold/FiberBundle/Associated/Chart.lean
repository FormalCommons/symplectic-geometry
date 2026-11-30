/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Principal
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.LocalSection
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic

/-!
# The charts of an associated bundle

Let `P` be a principal `G`-bundle over `B` and let `G` act on `F`. The charted total space of the
associated bundle `P ×_G F` carries the atlas `TauCeti.ManifoldTotalSpace.mapFiberAtlas`, whose
chart at `b` is the trivialization of `P ×_G F` at `b`. This file reads these charts through the
quotient map `TauCeti.AssociatedBundle.chartedMk : P × F → P ×_G F`, `(p, w) ↦ [p, w]`: the fibre
inclusion of the chart at `b` over a point `b'` is `w ↦ [p, g⁻¹ • w]`, for `p` over `b'` with
coordinate `g`, and the inverse of the chart is `(b', u) ↦ [s b', u]`, `s` being the preferred
local section of `P` at `b`. Near a point of its target the inverse is therefore
`chartedMk ∘ Prod.map s id`, which gives its derivative.

## Main results

* `TauCeti.AssociatedBundle.mem_target_trivAt_mapFiberAtlas_iff`: the target of the chart at `b`
  is the set of points over the base set of the trivialization of `P` at `b`.
* `TauCeti.AssociatedBundle.fiberInclusionMap_trivAt_mapFiberAtlas_smul`: in the chart at `b`,
  for `p` over any point of its base set, `w ↦ [p, w]` is the fibre inclusion over that point
  after the action of the coordinate of `p`.
* `TauCeti.AssociatedBundle.fiberInclusionMap_trivAt_mapFiberAtlas_apply`: the same fibre
  inclusion is `w ↦ [p, g⁻¹ • w]`, `g` being the coordinate of `p`, read through the quotient map.
* `TauCeti.AssociatedBundle.trivAt_mapFiberAtlas_symm_apply`: the inverse of the chart at `b`
  sends `(b', u)` to `[s b', u]`, `s` being the preferred local section of `P` at `b`
  (`TauCeti.PrincipalBundle.manifoldLocalSection`).
* `TauCeti.AssociatedBundle.trivAt_mapFiberAtlas_symm_eventuallyEq` and
  `TauCeti.AssociatedBundle.mfderiv_trivAt_mapFiberAtlas_symm_apply`: near `(b', u)` that inverse
  is `chartedMk ∘ Prod.map s id`, so its derivative sends `(a, w)` to the derivative of
  `chartedMk` at `(s b', u)` on `(ds a, w)`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.7 (associated bundles).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace TauCeti.AssociatedBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [MulAction G F] [ContinuousSMul G F]

/-- A point `(b', u)` lies in the target of the chart at `b` of the atlas
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` of the associated bundle exactly when `b'` lies in the
base set of the trivialization of `P` at `b`. -/
theorem mem_target_trivAt_mapFiberAtlas_iff {b : B} {z : B × F} :
    z ∈ ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).target ↔
      z.1 ∈ (trivializationAt G P b).baseSet := by
  rw [ManifoldTotalSpace.mem_target_trivAt_mapFiberAtlas_iff, baseSet_trivializationAt]

/-- The fibre inclusion over a point `b'` of the base set of the chart at `b` of the atlas
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` of the associated bundle sends `g • w` to `[p, w]`,
where `g` is the coordinate of `p` in the trivialization of `P` at `b`. -/
theorem fiberInclusionMap_trivAt_mapFiberAtlas_smul {b b' : B}
    (hb' : b' ∈ ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).baseSet)
    (p : P b') (w : F) :
    ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).fiberInclusionMap hb'
        ((trivializationAt G P b ⟨b', p⟩).2 • w) =
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b', mk G p w⟩ := by
  have hb : b' ∈ (trivializationAt F (AssociatedBundle G P F) b).baseSet := by
    rwa [ManifoldTotalSpace.baseSet_trivAt_mapFiberAtlas] at hb'
  have hx : ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b', mk G p w⟩ ∈
      ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).source := by
    rw [ManifoldTotalSpace.trivAt_mapFiberAtlas, Trivialization.compHomeomorph_source,
      Set.mem_preimage, Homeomorph.symm_apply_apply]
    exact (trivializationAt F (AssociatedBundle G P F) b).mem_source.2 hb
  have hex : (ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b
      (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b', mk G p w⟩) =
      (b', (trivializationAt G P b ⟨b', p⟩).2 • w) := by
    rw [ManifoldTotalSpace.trivAt_mapFiberAtlas, Trivialization.compHomeomorph_apply,
      Homeomorph.symm_apply_apply]
    exact trivializationAt_mk (baseSet_trivializationAt (G := G) (F := F) (P := P) b ▸ hb) p w
  rw [Trivialization.fiberInclusionMap_apply, ← hex]
  exact ((ManifoldTotalSpace.mapFiberAtlas F _).trivAt b).toOpenPartialHomeomorph.left_inv hx

/-- The fibre inclusion over a point `b'` of the base set of the chart at `b` of the atlas
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` of the associated bundle is `w ↦ [p, g⁻¹ • w]`, for
any `p` over `b'`, where `g` is the coordinate of `p` in the trivialization of `P` at `b`. -/
theorem fiberInclusionMap_trivAt_mapFiberAtlas_apply {b b' : B}
    (hb' : b' ∈ ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).baseSet)
    (p : P b') (w : F) :
    ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).fiberInclusionMap hb'
        w =
      chartedMk G F P (ManifoldTotalSpace.homeomorph G P ⟨b', p⟩,
        (trivializationAt G P b ⟨b', p⟩).2⁻¹ • w) := by
  rw [chartedMk_homeomorph, ← fiberInclusionMap_trivAt_mapFiberAtlas_smul hb' p, smul_inv_smul]

/-- The inverse of the chart at `b` of the atlas `TauCeti.ManifoldTotalSpace.mapFiberAtlas` of the
associated bundle sends `(b', u)`, for `b'` in its base set, to `[s b', u]`, the image under the
quotient map `TauCeti.AssociatedBundle.chartedMk` of `(s b', u)`, where
`s = TauCeti.PrincipalBundle.manifoldLocalSection G P b` is the preferred local section of `P` at
`b`. -/
theorem trivAt_mapFiberAtlas_symm_apply [∀ b, Nonempty (P b)] {b b' : B}
    (hb' : b' ∈ (trivializationAt G P b).baseSet) (u : F) :
    ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
        b).toOpenPartialHomeomorph.symm (b', u) =
      chartedMk G F P (PrincipalBundle.manifoldLocalSection G P b b', u) := by
  have : Nonempty F := ⟨u⟩
  rw [ManifoldTotalSpace.trivAt_mapFiberAtlas, Trivialization.compHomeomorph_symm_apply,
    Homeomorph.symm_symm, PrincipalBundle.manifoldLocalSection_def, chartedMk_homeomorph]
  -- Reduce the projections of the point `⟨b', localSection G P b b'⟩`.
  dsimp only
  rw [← trivializationAt_symm_eq_mk hb', Trivialization.mk_symm]
  rwa [baseSet_trivializationAt]

/-- Near a point `y` whose base point lies in the base set of the trivialization of `P` at `b`,
the inverse of the chart at `b` of the atlas `TauCeti.ManifoldTotalSpace.mapFiberAtlas` of the
associated bundle is `(b', u) ↦ [s b', u]`, where `s = TauCeti.PrincipalBundle.manifoldLocalSection
G P b` is the preferred local section of `P` at `b`. -/
theorem trivAt_mapFiberAtlas_symm_eventuallyEq [∀ b, Nonempty (P b)] {b : B} {y : B × F}
    (hy : y.1 ∈ (trivializationAt G P b).baseSet) :
    ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
        b).toOpenPartialHomeomorph.symm =ᶠ[𝓝 y]
      chartedMk G F P ∘ Prod.map (PrincipalBundle.manifoldLocalSection G P b) id := by
  filter_upwards [((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
    b).open_target.mem_nhds (mem_target_trivAt_mapFiberAtlas_iff.2 hy)] with ⟨z₁, z₂⟩ hz
  exact trivAt_mapFiberAtlas_symm_apply (mem_target_trivAt_mapFiberAtlas_iff.1 hz) z₂

variable [ContMDiffSMul IG IF n G F] [ContMDiffFiberBundle n G P IB IG]

/-- The derivative of the inverse of the chart at `b` of the atlas
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` of the associated bundle, at a point `y = (b', u)`
with `b'` in the base set of the trivialization of `P` at `b`, sends `(a, w)` to the derivative
of the quotient map `TauCeti.AssociatedBundle.chartedMk` at `(s b', u)` applied to `(ds a, w)`,
where `s = TauCeti.PrincipalBundle.manifoldLocalSection G P b` is the preferred local section of
`P` at `b`. -/
theorem mfderiv_trivAt_mapFiberAtlas_symm_apply [∀ b, Nonempty (P b)] (hn : n ≠ 0) {b : B}
    {y : B × F} (hy : y.1 ∈ (trivializationAt G P b).baseSet)
    (v : TangentSpace IB y.1 × TangentSpace IF y.2) :
    mfderiv (IB.prod IF) (IB.prod IF)
        ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt
          b).toOpenPartialHomeomorph.symm y
        ((Manifold.tangentSpaceProdEquiv (I := IB) (J := IF) y).symm v) =
      mfderiv ((IB.prod IG).prod IF) (IB.prod IF) (chartedMk G F P)
          (PrincipalBundle.manifoldLocalSection G P b y.1, y.2)
        ((Manifold.tangentSpaceProdEquiv (I := IB.prod IG) (J := IF)
            (PrincipalBundle.manifoldLocalSection G P b y.1, y.2)).symm
          (mfderiv IB (IB.prod IG) (PrincipalBundle.manifoldLocalSection G P b) y.1 v.1, v.2)) := by
  have hs := PrincipalBundle.mdifferentiableAt_manifoldLocalSection (IB := IB) (IG := IG) hn hy
  rw [(trivAt_mapFiberAtlas_symm_eventuallyEq hy).mfderiv_eq, ContinuousLinearMap.comp_apply,
    mfderiv_comp_apply (x := y) ((contMDiff_chartedMk n IB IG IF _).mdifferentiableAt hn)
      (hs.prodMap mdifferentiableAt_id),
    Manifold.mfderiv_prodMap_apply hs mdifferentiableAt_id, mfderiv_id]
  -- `tangentSpaceCast` identifies the tangent spaces at two equal points, as the identity.
  rfl

end TauCeti.AssociatedBundle

end
