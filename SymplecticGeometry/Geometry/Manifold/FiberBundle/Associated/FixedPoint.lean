/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Topology.FiberBundle.Associated.Section
public import TauCeti.Topology.VectorBundle.Associated.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Principal
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.LocalSection
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import SymplecticGeometry.Geometry.Manifold.Orientation.PositiveForm
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Associated.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic

/-!
# The section of an associated bundle through a fixed point

Let `P` be a principal `G`-bundle over `B` and let `G` act on `F`. A point `v` of `F` fixed by
every element of `G` gives the section `b ↦ [p, v]` of the associated bundle `P ×_G F`, for any
point `p` of the fibre of `P` over `b`: the class does not depend on `p`, since
`[p • g, v] = [p, g • v] = [p, v]`. In every trivialization of the associated bundle at a point of
the base it reads as the constant `v`, so it is continuous, and it is smooth for the charts of the
charted total space `TauCeti.ManifoldTotalSpace`, with no smoothness hypothesis on the action.

When `P` and the action are `C^n`, `n ≠ 0`, the fibre through `[p, v]` is the image of
`w ↦ [p, w]`, and the derivative of this map at `v` identifies the tangent space of `F` at `v`
with the vertical space of the associated bundle at the value of the section, the kernel of the
derivative of the projection there. In the chart at `b` of
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` the map reads as the fibre inclusion of that chart
after the action of the coordinate of `p`, so the isomorphism is the library's
`Bundle.Trivialization.mfderivFiberInclusionMapEquiv` after the derivative of a diffeomorphism of
`F`. Since `[op g • p, w] = [p, g • w]`, replacing `p` by `op g • p` precomposes it with the
derivative of `w ↦ g • w` at `v`.

If moreover `G` acts linearly on a normed space `E` and `L : E ≃L[𝕜] T_v F` intertwines that
action with the derivatives at `v` of the action on `F`, then `[p, e] ↦ (mfderivMkEquiv p) (L e)`
does not depend on `p`, by the last rule, and identifies the associated vector bundle `P ×_G E`
fibrewise with the vertical spaces along the section. Over the base set of a trivialization of
`P` at `b₀`, the image of a vector of coordinate `c` is the derivative at `(b, v)` of the inverse
of the trivialization at `b₀` of `P ×_G F`, applied to `(0, L c)`; so these maps form a smooth map
into the pull-back of the vertical bundle along the section, as the derivatives of `v ↦ (x, v)`
do for a product in `SymplecticGeometry.contMDiff_mfderivProdMkKerEquiv`, whose proof the
smoothness proof here follows.

## Main definitions

* `TauCeti.AssociatedBundle.fixedPointSection G P hv`: the section `b ↦ [p, v]` through a fixed
  point `v`, Tau Ceti's `TauCeti.AssociatedBundle.sectionEquiv` applied to the constant
  function `v` on frames.
* `TauCeti.AssociatedBundle.mfderivMkEquiv IB IG hn hv p`: the derivative at `v` of
  `w ↦ [p, w]`, as a continuous linear isomorphism from the tangent space of `F` at `v` onto the
  vertical space at `fixedPointSection G P hv b`.
* `TauCeti.AssociatedBundle.fixedPointVerticalEquiv IB IG hn hv L b`: for a linear model `E` and
  an isomorphism `L` from `E` onto the tangent space of `F` at `v`, the isomorphism from the fibre
  of `P ×_G E` over `b` onto the vertical space at `fixedPointSection G P hv b`.

## Main results

* `TauCeti.AssociatedBundle.fixedPointSection_eq_mk`: its value at `b` is `[p, v]` for every
  point `p` of the fibre of `P` over `b`.
* `TauCeti.AssociatedBundle.trivializationAt_fixedPointSection_snd`: it reads as `v` in the
  trivialization of the associated bundle at any point whose base set contains `b`.
* `TauCeti.AssociatedBundle.trivializationAt_symm_fixedPointSection`: the inverse of that
  trivialization sends `(b, v)` to the value of the section at `b`.
* `TauCeti.AssociatedBundle.continuous_fixedPointSection` and
  `TauCeti.AssociatedBundle.contMDiff_fixedPointSection`: it is continuous, and `C^n` into the
  charted total space.
* `TauCeti.AssociatedBundle.fixedPointSection_comp_projContMDiffMap`: composed with the projection
  of `P`, it is the quotient map `TauCeti.AssociatedBundle.chartedMk` on `P × {v}`.
* `TauCeti.AssociatedBundle.fiberInclusionMap_trivAt_mapFiberAtlas_smul`: in the chart at `b`
  of the atlas of the associated bundle, for `p` over any point of its base set, `w ↦ [p, w]` is
  the fibre inclusion over that point after the action of the coordinate of `p`.
* `TauCeti.AssociatedBundle.fiberInclusionMap_trivAt_mapFiberAtlas_apply`: the same fibre inclusion
  is `w ↦ [p, g⁻¹ • w]`, `g` being the coordinate of `p`, read through the quotient map.
* `TauCeti.AssociatedBundle.trivAt_mapFiberAtlas_symm_apply`: the inverse of the chart at `b`
  sends `(b', u)` to `[s b', u]`, `s` being the preferred local section of `P` at `b`
  (`TauCeti.PrincipalBundle.manifoldLocalSection`).
* `TauCeti.AssociatedBundle.trivAt_mapFiberAtlas_symm_eventuallyEq` and
  `TauCeti.AssociatedBundle.mfderiv_trivAt_mapFiberAtlas_symm_apply`: near `(b', u)` that inverse
  is `chartedMk ∘ Prod.map s id`, so its derivative sends `(a, w)` to the derivative of
  `chartedMk` at `(s b', u)` on `(ds a, w)`.
* `TauCeti.AssociatedBundle.coe_mfderivMkEquiv_apply`: `mfderivMkEquiv` is the derivative at `v`
  of `w ↦ [p, w]`.
* `TauCeti.AssociatedBundle.mfderivMkEquiv_smul_apply`: the isomorphism at `op g • p` is that at
  `p` after the derivative at `v` of `w ↦ g • w`.
* `TauCeti.AssociatedBundle.apply_mfderivMkEquiv`: a form evaluated on images of `mfderivMkEquiv`
  at `p` is its pull-back along `w ↦ [p, w]`, evaluated at `v`.
* `TauCeti.AssociatedBundle.isPositive_mpullback_mk`: if `G` acts by maps that preserve an
  orientation of `F`, a top form whose pull-back along the fibre inclusion of the chart at `b` is
  positive has a positive pull-back along `w ↦ [p, w]` for every `p` over `b`.
* `TauCeti.AssociatedBundle.fixedPointVerticalEquiv_mk`: for an intertwining `L`, it sends
  `[p, e]` to `mfderivMkEquiv` at `p` of `L e`, for every `p`.
* `TauCeti.AssociatedBundle.coe_fixedPointVerticalEquiv_apply_of_mem`: its form in a
  trivialization.
* `TauCeti.AssociatedBundle.contMDiff_fixedPointVerticalEquiv`: these isomorphisms form a `C^m`
  map from `P ×_G E` to the pull-back of the vertical bundle along the section, in the form that
  `SymplecticGeometry.Bundle.symplecticChernNumber_congr` takes.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.12 (sections of associated bundles).
-/

public section

noncomputable section

open Bundle MulOpposite
open scoped Manifold ContDiff Topology

namespace TauCeti.AssociatedBundle

variable {G B F : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] {v : F}

variable (G P) in
/-- **The section through a fixed point.** For a point `v` of `F` fixed by every element of `G`,
the section `b ↦ [p, v]` of the associated bundle `P ×_G F`, for any point `p` of the fibre of `P`
over `b` (`TauCeti.AssociatedBundle.fixedPointSection_eq_mk`). It is the section whose function on
frames is the constant `v`. -/
def fixedPointSection (hv : ∀ g : G, g • v = v) (b : B) : AssociatedBundle G P F b :=
  sectionEquiv.symm ⟨fun _ ↦ v, fun _ _ g ↦ (inv_smul_eq_iff.2 (hv g).symm).symm⟩ b

/-- The section through a fixed point `v` takes at `b` the value `[p, v]`, for every point `p` of
the fibre of `P` over `b`. -/
theorem fixedPointSection_eq_mk (hv : ∀ g : G, g • v = v) {b : B} (p : P b) :
    fixedPointSection G P hv b = mk G p v :=
  sectionEquiv_symm_apply _ p

/-- The function on frames of the section through a fixed point `v` is the constant `v`. -/
@[simp]
theorem sectionFunction_fixedPointSection (hv : ∀ g : G, g • v = v) :
    sectionFunction (fixedPointSection G P hv) = fun _ ↦ v :=
  sectionFunction_sectionEquiv_symm _

/-- In the trivialization of the associated bundle at `b₀`, the section through a fixed point `v`
reads as `v` at every point of the base set. -/
theorem trivializationAt_fixedPointSection_snd (hv : ∀ g : G, g • v = v) {b₀ b : B}
    (hb : b ∈ (trivializationAt G P b₀).baseSet) :
    (trivializationAt F (AssociatedBundle G P F) b₀ ⟨b, fixedPointSection G P hv b⟩).2 = v := by
  -- A point `p` of the fibre of `P` over `b`, through which the section is the class `[p, v]`.
  obtain ⟨⟨_, p⟩, rfl⟩ := FiberBundle.surjective_proj G P b
  rw [fixedPointSection_eq_mk hv p, trivializationAt_mk_snd hb, hv]

/-- In the trivialization at `b₀` of `P ×_G F`, the inverse of the chart sends `(b, v)` to the
value at `b` of the section through `v`, for `b` in the base set. -/
theorem trivializationAt_symm_fixedPointSection (hv : ∀ g : G, g • v = v) {b₀ b : B}
    (hb : b ∈ (trivializationAt G P b₀).baseSet) :
    (trivializationAt F (AssociatedBundle G P F) b₀).toOpenPartialHomeomorph.symm (b, v) =
      ⟨b, fixedPointSection G P hv b⟩ := by
  have hbe : b ∈ (trivializationAt F (AssociatedBundle G P F) b₀).baseSet := by
    rwa [baseSet_trivializationAt]
  have hs := ((trivializationAt F (AssociatedBundle G P F) b₀).mem_source
    (x := ⟨b, fixedPointSection G P hv b⟩)).2 hbe
  have h : trivializationAt F (AssociatedBundle G P F) b₀ ⟨b, fixedPointSection G P hv b⟩ =
      (b, v) :=
    Prod.ext ((trivializationAt F _ b₀).coe_fst (x := ⟨b, fixedPointSection G P hv b⟩) hs)
      (trivializationAt_fixedPointSection_snd hv hb)
  rw [← h, Trivialization.symm_apply_apply _ hs]

variable [ContinuousInv G]

/-- The section through a fixed point is continuous. -/
theorem continuous_fixedPointSection (hv : ∀ g : G, g • v = v) :
    Continuous fun b ↦ (⟨b, fixedPointSection G P hv b⟩ : TotalSpace F (AssociatedBundle G P F)) :=
  (continuous_sectionFunction_iff _).1 (by
    rw [sectionFunction_fixedPointSection]
    exact continuous_const)

end TauCeti.AssociatedBundle

namespace TauCeti.AssociatedBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [MulAction G F] [ContinuousSMul G F] {v : F}

variable (n IB IF) in
/-- **The section through a fixed point is smooth**, into the charted total space of the
associated bundle: in the chart at each point of the base it reads as `b ↦ (b, v)`. -/
theorem contMDiff_fixedPointSection (hv : ∀ g : G, g • v = v) :
    ContMDiff IB (IB.prod IF) n fun b ↦
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, fixedPointSection G P hv b⟩ := by
  intro b₀
  rw [ManifoldTotalSpace.contMDiffAt_iff]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt G P b₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt G P b₀)] with b hb
  exact trivializationAt_fixedPointSection_snd hv hb

end TauCeti.AssociatedBundle

namespace TauCeti.AssociatedBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {F : Type*} [TopologicalSpace F]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [MulAction G F] [ContinuousSMul G F] {v : F}

/-- The section through a fixed point `v`, composed with the projection of `P`, is the quotient
map `(x, w) ↦ [x, w]` on `P × {v}`: its value at the image of `x` is `[x, v]`. -/
theorem fixedPointSection_comp_projContMDiffMap (hv : ∀ g : G, g • v = v) :
    (fun b ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
        ⟨b, fixedPointSection G P hv b⟩) ∘ ManifoldTotalSpace.projContMDiffMap n G P IB IG =
      chartedMk G F P ∘ fun x ↦ (x, v) := by
  funext x
  rw [Function.comp_apply, Function.comp_apply, ManifoldTotalSpace.coe_projContMDiffMap,
    fixedPointSection_eq_mk hv ((ManifoldTotalSpace.homeomorph G P).symm x).snd, chartedMk_apply]

end TauCeti.AssociatedBundle

/-! ### The vertical space along the section -/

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
  [MulAction G F] [ContinuousSMul G F] {v : F}

/-- A point `(b', u)` lies in the target of the chart at `b` of the atlas
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` of the associated bundle exactly when `b'` lies in the
base set of the trivialization of `P` at `b`. -/
theorem mem_target_trivAt_mapFiberAtlas_iff {b : B} {z : B × F} :
    z ∈ ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).target ↔
      z.1 ∈ (trivializationAt G P b).baseSet := by
  rw [Trivialization.mem_target, ManifoldTotalSpace.trivAt_mapFiberAtlas,
    Trivialization.compHomeomorph_baseSet, baseSet_trivializationAt]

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
    rwa [ManifoldTotalSpace.trivAt_mapFiberAtlas, Trivialization.compHomeomorph_baseSet] at hb'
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

include IG in
variable (IB IG) in
/-- **The vertical space along the section through a fixed point.** For a `C^n` principal
`G`-bundle `P` and a `C^n` action of `G` on `F`, `n ≠ 0`, and a point `v` of `F` fixed by every
element of `G`, the derivative at `v` of the map `w ↦ [p, w]`, for a point `p` of the fibre of `P`
over `b`, as a continuous linear isomorphism from the tangent space of `F` at `v` onto the vertical
space of the associated bundle at `fixedPointSection G P hv b`, the kernel there of the derivative
of the projection (`TauCeti.AssociatedBundle.coe_mfderivMkEquiv_apply`). It changes with `p` by
the derivative of the action (`TauCeti.AssociatedBundle.mfderivMkEquiv_smul_apply`). -/
def mfderivMkEquiv (hn : n ≠ 0) (hv : ∀ g : G, g • v = v) {b : B} (p : P b) :
    TangentSpace IF v ≃L[𝕜] (mfderiv (IB.prod IF) IB
      (fun x : ManifoldTotalSpace F (AssociatedBundle G P F) ↦
        ((ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm x).proj)
      (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
        ⟨b, fixedPointSection G P hv b⟩)).ker :=
  have := contMDiffFiberBundle (n := n) (G := G) (P := P) (F := F) (IB := IB) (IF := IF) IG
  ((Diffeomorph.smul IG IF n (trivializationAt G P b ⟨b, p⟩).2).mfderivToContinuousLinearEquiv
    hn v).trans <|
    (Trivialization.mfderivFiberInclusionMapEquiv
      (ManifoldTotalSpace.isContMDiff_mapFiberAtlas.mdifferentiable_trivAt hn b) _ _).trans <|
    .ofEq _ _ <| by
      rw [Diffeomorph.smul_apply, fiberInclusionMap_trivAt_mapFiberAtlas_smul
        ((ManifoldTotalSpace.mapFiberAtlas F _).mem_baseSet_trivAt b) p,
        fixedPointSection_eq_mk hv p]

/-- `TauCeti.AssociatedBundle.mfderivMkEquiv` is the derivative at `v` of `w ↦ [p, w]`. -/
@[simp]
theorem coe_mfderivMkEquiv_apply (hn : n ≠ 0) (hv : ∀ g : G, g • v = v) {b : B} (p : P b)
    (w : TangentSpace IF v) :
    (↑(mfderivMkEquiv IB IG hn hv p w) : TangentSpace (IB.prod IF)
        (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
          ⟨b, fixedPointSection G P hv b⟩)) =
      mfderiv IF (IB.prod IF) (fun w : F ↦
        ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) v w := by
  have := contMDiffFiberBundle (n := n) (G := G) (P := P) (F := F) (IB := IB) (IF := IF) IG
  set h := Diffeomorph.smul (M := F) IG IF n (trivializationAt G P b ⟨b, p⟩).2
  have hc : (fun w : F ↦
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) =
      ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).fiberInclusionMap
        ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).mem_baseSet_trivAt b) ∘
        h :=
    funext fun w ↦ (fiberInclusionMap_trivAt_mapFiberAtlas_smul
      ((ManifoldTotalSpace.mapFiberAtlas F _).mem_baseSet_trivAt b) p w).symm
  have he := (ManifoldTotalSpace.isContMDiff_mapFiberAtlas (n := n) (F := F)
    (E := AssociatedBundle G P F) (IB := IB) (IF := IF)).mdifferentiable_trivAt hn b
  -- The last factor of `mfderivMkEquiv`, `ContinuousLinearEquiv.ofEq`, leaves vectors unchanged
  -- by definition, and Mathlib states this only for `LinearEquiv.ofEq`.
  have hb := (ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).mem_baseSet_trivAt b
  have h₁ : (mfderivMkEquiv IB IG hn hv p w).val =
      (Trivialization.mfderivFiberInclusionMapEquiv he hb (h v)
        (h.mfderivToContinuousLinearEquiv hn v w)).val :=
    rfl
  rw [h₁, hc, h.mfderiv_comp_diffeomorph hn]
  -- `ContinuousLinearMap.comp_apply` does not match the right side, whose tangent spaces of `F`
  -- at `v` and at `h v` agree only by definition.
  exact (Trivialization.coe_mfderivFiberInclusionMapEquiv_apply he hb (h v) _).trans
    (congrArg _ (h.mfderivToContinuousLinearEquiv_apply hn v w))

/-- **The vertical isomorphism along a fixed-point section changes by the action.** The
isomorphism `TauCeti.AssociatedBundle.mfderivMkEquiv` at `op g • p` is that at `p` after the
derivative at `v` of `w ↦ g • w`. -/
theorem mfderivMkEquiv_smul_apply (hn : n ≠ 0) (hv : ∀ g : G, g • v = v) {b : B} (p : P b)
    (g : G) (w : TangentSpace IF v) :
    mfderivMkEquiv IB IG hn hv (op g • p) w =
      mfderivMkEquiv IB IG hn hv p (mfderiv IF IF (g • · : F → F) v w) := by
  set h := Diffeomorph.smul (M := F) IG IF n g
  have hc : (fun w : F ↦
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G (op g • p) w⟩) =
      (fun w : F ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) ∘ h :=
    funext fun w ↦ by rw [Function.comp_apply, Diffeomorph.smul_apply, mk_smul]
  refine Subtype.ext ((coe_mfderivMkEquiv_apply hn hv _ w).trans
    (Eq.trans ?_ (coe_mfderivMkEquiv_apply hn hv p _).symm))
  rw [hc, h.mfderiv_comp_diffeomorph hn]
  -- `h` is `w ↦ g • w` by definition, and `ContinuousLinearMap.comp_apply` does not match, since
  -- the tangent spaces of `F` at `v` and at `h v` agree only by definition.
  -- The derivative of `w ↦ [p, w]` at `g • v`, which is `v`, is that at `v`.
  exact apply_eq_of_tangentSpaceCast (fun x u ↦ mfderiv IF (IB.prod IF) (fun w : F ↦
    ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) x u) (hv g) rfl

end TauCeti.AssociatedBundle

/-! ### Forms on the vertical space along the section -/

namespace TauCeti.AssociatedBundle

variable {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [MulAction G F] [ContinuousSMul G F] {v : F}
  [ContMDiffSMul IG IF n G F] [ContMDiffFiberBundle n G P IB IG]

/-- **A form on the images of `mfderivMkEquiv`.** A form on the charted total space of the
associated bundle, evaluated at the value of the section through the fixed point `v` on vectors
`mfderivMkEquiv IB IG hn hv p (u i)`, is the pull-back of the form along `w ↦ [p, w]`, evaluated
at `v` on the vectors `u i`. -/
theorem apply_mfderivMkEquiv (hn : n ≠ 0) (hv : ∀ g : G, g • v = v) {b : B} (p : P b) {k : ℕ}
    (τ : RoughForm (IB.prod IF) (ManifoldTotalSpace F (AssociatedBundle G P F)) ℝ k)
    (u : Fin k → TangentSpace IF v) :
    τ (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, fixedPointSection G P hv b⟩)
        (fun i ↦ (mfderivMkEquiv IB IG hn hv p (u i) : TangentSpace (IB.prod IF)
          (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
            ⟨b, fixedPointSection G P hv b⟩))) =
      mpullback IF (IB.prod IF) (fun w : F ↦
        ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) τ v u := by
  simp only [coe_mfderivMkEquiv_apply]
  rw [TauCeti.mpullback_apply, fixedPointSection_eq_mk hv p]

include IG in
/-- **Positivity on the fibre does not depend on the frame.** Let `o` be an orientation of `F`
that every `w ↦ g • w` preserves. If a top form on the charted total space of the associated
bundle pulls back along the fibre inclusion over `b` of the chart at `b` of
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` to a form positive for `o`, then it also pulls back to
one along `w ↦ [p, w]`, for every point `p` of the fibre of `P` over `b`. -/
theorem isPositive_mpullback_mk [FiniteDimensional ℝ EF] [IsManifold IF 1 F] (hn : n ≠ 0)
    {k : ℕ} [NeZero k] {o : Manifold.Orientation IF F (Fin k)}
    (ho : ∀ (g : G) (x : F), Manifold.Orientation.IsOrientationPreservingAt o o (g • · : F → F) x)
    {τ : RoughForm (IB.prod IF) (ManifoldTotalSpace F (AssociatedBundle G P F)) ℝ k} {b : B}
    (hτ : o.IsPositive (mpullback IF (IB.prod IF)
      (((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).fiberInclusionMap
        ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).mem_baseSet_trivAt b)) τ))
    (p : P b) :
    o.IsPositive (mpullback IF (IB.prod IF) (fun w : F ↦
        ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) τ) := by
  have := contMDiffFiberBundle (n := n) (G := G) (P := P) (F := F) (IB := IB) (IF := IF) IG
  set g := (trivializationAt G P b ⟨b, p⟩).2
  have hc : (fun w : F ↦
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) =
      ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).fiberInclusionMap
        ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).mem_baseSet_trivAt b) ∘
        Diffeomorph.smul IG IF n g :=
    funext fun w ↦ (fiberInclusionMap_trivAt_mapFiberAtlas_smul
      ((ManifoldTotalSpace.mapFiberAtlas F _).mem_baseSet_trivAt b) p w).symm
  have he := (ManifoldTotalSpace.isContMDiff_mapFiberAtlas (n := n) (F := F)
    (E := AssociatedBundle G P F) (IB := IB) (IF := IF)).mdifferentiable_trivAt hn b
  rw [hc, mpullback_comp ((Diffeomorph.smul IG IF n g).contMDiff.mdifferentiable hn)
    (Trivialization.mdifferentiable_fiberInclusionMap he _)]
  exact hτ.mpullback (ho g)

end TauCeti.AssociatedBundle

/-! ### The vertical bundle along the section from a linear model -/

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
  [MulAction G F] [ContinuousSMul G F] {v : F}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [DistribMulAction G E]
  [SMulCommClass G 𝕜 E] [ContinuousSMul G E]
  [ContMDiffSMul IG IF n G F] [ContMDiffFiberBundle n G P IB IG]

include IG in
variable (IB IG) in
/-- **The vertical space along a fixed-point section from a linear model.** Let `G` act linearly
on a normed space `E`, and let `L` identify `E` with the tangent space of `F` at a fixed point
`v`. At each `b`, the continuous linear isomorphism from the fibre of the associated vector bundle
`P ×_G E` onto the vertical space of `P ×_G F` at `fixedPointSection G P hv b` that sends `[p, e]`
to `mfderivMkEquiv IB IG hn hv p (L e)`, for the point `p` of the fibre of `P` over `b` that the
trivialization at `b` sends to `1`. When `L` intertwines the action on `E` with the derivative at
`v` of the action on `F`, the same formula holds for every `p`
(`TauCeti.AssociatedBundle.fixedPointVerticalEquiv_mk`). -/
def fixedPointVerticalEquiv (hn : n ≠ 0) (hv : ∀ g : G, g • v = v)
    (L : E ≃L[𝕜] TangentSpace IF v) (b : B) :
    AssociatedBundle G P E b ≃L[𝕜] (mfderiv (IB.prod IF) IB
      (fun x : ManifoldTotalSpace F (AssociatedBundle G P F) ↦
        ((ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm x).proj)
      (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
        ⟨b, fixedPointSection G P hv b⟩)).ker :=
  letI p : P b := (FiberBundle.homeomorphAt G P b).symm 1
  (mkContinuousLinearEquiv 𝕜 G p).symm.trans (L.trans (mfderivMkEquiv IB IG hn hv p))

theorem fixedPointVerticalEquiv_def (hn : n ≠ 0) (hv : ∀ g : G, g • v = v)
    (L : E ≃L[𝕜] TangentSpace IF v) (b : B) :
    fixedPointVerticalEquiv IB IG hn hv L b =
      (mkContinuousLinearEquiv 𝕜 G ((FiberBundle.homeomorphAt G P b).symm 1)).symm.trans
        (L.trans (mfderivMkEquiv IB IG hn hv ((FiberBundle.homeomorphAt G P b).symm 1))) :=
  (rfl)

/-- **The vertical isomorphism from a linear model does not depend on the frame.** If `L`
intertwines the action of `G` on `E` with the derivative at `v` of its action on `F`, then
`TauCeti.AssociatedBundle.fixedPointVerticalEquiv` sends `[p, e]` to the image of `L e` under
`mfderivMkEquiv` at `p`, for every frame `p`. -/
theorem fixedPointVerticalEquiv_mk (hn : n ≠ 0) (hv : ∀ g : G, g • v = v)
    (L : E ≃L[𝕜] TangentSpace IF v)
    (hL : ∀ (g : G) (e : E), L (g • e) = mfderiv IF IF (g • · : F → F) v (L e))
    {b : B} (p : P b) (e : E) :
    fixedPointVerticalEquiv IB IG hn hv L b (mk G p e) = mfderivMkEquiv IB IG hn hv p (L e) := by
  rw [fixedPointVerticalEquiv_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, mkContinuousLinearEquiv_symm_apply_mk, hL,
    ← mfderivMkEquiv_smul_apply, PrincipalBundle.smul_division]

/-- **The vertical isomorphism from a linear model in a trivialization.** Over the base set of the
trivialization of `P` at `b₀`, `TauCeti.AssociatedBundle.fixedPointVerticalEquiv` sends a vector
to the image of `(0, L c)` under the derivative at `(b, v)` of the inverse of the trivialization
at `b₀` of `P ×_G F`, where `c` is the coordinate of the vector in the trivialization at `b₀` of
`P ×_G E`. -/
theorem coe_fixedPointVerticalEquiv_apply_of_mem (hn : n ≠ 0) (hv : ∀ g : G, g • v = v)
    (L : E ≃L[𝕜] TangentSpace IF v)
    (hL : ∀ (g : G) (e : E), L (g • e) = mfderiv IF IF (g • · : F → F) v (L e))
    {b₀ b : B} (hb : b ∈ (trivializationAt G P b₀).baseSet) (x : AssociatedBundle G P E b) :
    (↑(fixedPointVerticalEquiv IB IG hn hv L b x) : TangentSpace (IB.prod IF)
        (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
          ⟨b, fixedPointSection G P hv b⟩)) =
      mfderiv (IB.prod IF) (IB.prod IF) (fun q : B × F ↦
          ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
            ((trivializationAt F (AssociatedBundle G P F) b₀).toOpenPartialHomeomorph.symm q))
        (b, v) ((0 : EB), L (trivializationAt E (AssociatedBundle G P E) b₀ ⟨b, x⟩).2) := by
  have := contMDiffFiberBundle (n := n) (G := G) (P := P) (F := F) (IB := IB) (IF := IF) IG
  set e := trivializationAt F (AssociatedBundle G P F) b₀
  set f : B × F → ManifoldTotalSpace F (AssociatedBundle G P F) := fun q ↦
    ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) (e.toOpenPartialHomeomorph.symm q)
  obtain ⟨p, c, rfl⟩ := exists_mk x
  set g := (trivializationAt G P b₀ ⟨b, p⟩).2
  have hbe : b ∈ e.baseSet := by rwa [baseSet_trivializationAt]
  -- Over `b`, the map `w ↦ [p, w]` is the inverse of `e` after `w ↦ (b, g • w)`.
  have hc : (fun w : F ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) =
      f ∘ (fun w : F ↦ (b, w)) ∘ (Diffeomorph.smul IG IF n g) := funext fun w ↦ by
    simp only [Function.comp_apply, Diffeomorph.smul_apply, f, g]
    rw [← trivializationAt_mk hb p w, e.symm_apply_apply (e.mem_source.2 hbe)]
  have hf : MDifferentiableAt (IB.prod IF) (IB.prod IF) f (b, g • v) :=
    ((ManifoldTotalSpace.contMDiffOn_trivialization_symm e).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.2 hbe))).mdifferentiableAt hn
  rw [fixedPointVerticalEquiv_mk hn hv L hL, coe_mfderivMkEquiv_apply, hc,
    trivializationAt_mk_snd hb, hL]
  rw [← Function.comp_assoc, (Diffeomorph.smul IG IF n g).mfderiv_comp_diffeomorph hn,
    mfderiv_comp (Diffeomorph.smul IG IF n g v) hf
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)]
  -- `ContinuousLinearMap.comp_apply` does not match the left side, whose tangent spaces agree
  -- with those of the factors only by definition; the diffeomorphism is `w ↦ g • w` by
  -- definition.
  exact (congrArg (mfderiv (IB.prod IF) (IB.prod IF) f (b, g • v))
    (mfderiv_prodMk_right_apply _)).trans
    -- The derivative of `f` at `(b, g • v)`, which is `(b, v)`, is that at `(b, v)`.
    (apply_eq_of_tangentSpaceCast (fun y u ↦ mfderiv (IB.prod IF) (IB.prod IF) f y u)
      (congrArg (Prod.mk b) (hv g)) rfl)

end TauCeti.AssociatedBundle

namespace TauCeti.AssociatedBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] {n m : ℕ∞ω} {k : ℕ}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [MulAction G F] [ContinuousSMul G F] {v : F}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [DistribMulAction G E] [SMulCommClass G 𝕜 E] [ContinuousSMul G E]
  [ContMDiffSMul IG IF n G F] [ContMDiffSMul IG 𝓘(𝕜, E) n G E] [ContMDiffFiberBundle n G P IB IG]

-- The instance `ContMDiffFiberBundle 1` of `P ×_G F` makes its charted total space a `C^1`
-- manifold, as the statement of `hD` needs; `TauCeti.AssociatedBundle.contMDiffFiberBundle` is
-- not an instance.
/-- **The vertical bundle along a fixed-point section is associated to a linear model.** Let `L`
identify a normed space `E`, on which `G` acts linearly and `C^n`, with the tangent space of `F`
at a fixed point `v`, intertwining the action on `E` with the derivative at `v` of the action on
`F`. Let the vertical spaces of `P ×_G F` form a `C^m` distribution `hD` of rank `k`, with
`m + 1 ≤ n`. Then the isomorphisms `TauCeti.AssociatedBundle.fixedPointVerticalEquiv` form a
`C^m` map from the associated vector bundle `P ×_G E` to the pull-back of the vertical bundle
along `fixedPointSection G P hv`. -/
theorem contMDiff_fixedPointVerticalEquiv [IsManifold IB 1 B] [IsManifold IF 1 F]
    [IsManifold IB (m + 1) B] [IsManifold IF (m + 1) F]
    [ContMDiffFiberBundle 1 F (AssociatedBundle G P F) IB IF]
    (hn : n ≠ 0) (hmn : m + 1 ≤ n) (hv : ∀ g : G, g • v = v) (L : E ≃L[𝕜] TangentSpace IF v)
    (hL : ∀ (g : G) (e : E), L (g • e) = mfderiv IF IF (g • · : F → F) v (L e))
    (hD : IsContMDiffDistribution (IB.prod IF) m k
      fun x : ManifoldTotalSpace F (AssociatedBundle G P F) ↦ (mfderiv (IB.prod IF) IB
        (fun y ↦ ((ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm y).proj) x).ker) :
    letI := hD.fiberBundle
    ContMDiff (IB.prod 𝓘(𝕜, E)) (IB.prod 𝓘(𝕜, Fin k → 𝕜)) m
      (fun x : TotalSpace E (AssociatedBundle G P E) ↦
        TotalSpace.mk' (Fin k → 𝕜)
          (E := ((⟨fun b ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
                ⟨b, fixedPointSection G P hv b⟩,
              (contMDiff_fixedPointSection 0 IB IF hv).continuous⟩ :
              C(B, ManifoldTotalSpace F (AssociatedBundle G P F))) : B → _) *ᵖ
            fun y ↦ (mfderiv (IB.prod IF) IB
              (fun y ↦ ((ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm y).proj)
              y).ker)
          x.proj (fixedPointVerticalEquiv IB IG hn hv L x.proj x.snd)) := by
  let := hD.fiberBundle
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have := contMDiffFiberBundle (n := n) (G := G) (P := P) (F := F) (IB := IB) (IF := IF) IG
  have := ContMDiffFiberBundle.of_le (n := n) (F := F) (E := AssociatedBundle G P F) (IB := IB)
    (IF := IF) hmn
  have := contMDiffVectorBundle (n := n) (𝕜 := 𝕜) (F := E) (G := G) (P := P) (IB := IB) IG
  have hσ := contMDiff_fixedPointSection m IB IF (P := P) hv
  rw [Bundle.Pullback.contMDiff_iff _ hσ]
  refine ⟨contMDiff_proj _, fun x₀ ↦ hD.contMDiffAt_totalSpace_mk
    (b := fun x : TotalSpace E (AssociatedBundle G P E) ↦ ManifoldTotalSpace.homeomorph F
      (AssociatedBundle G P F) ⟨x.proj, fixedPointSection G P hv x.proj⟩)
    (w := fun x ↦ Subtype.val (fixedPointVerticalEquiv IB IG hn hv L x.proj x.snd)) ?_
    fun x ↦ (fixedPointVerticalEquiv IB IG hn hv L x.proj x.snd).property⟩
  set b₀ := x₀.proj
  set e := trivializationAt F (AssociatedBundle G P F) b₀
  set eE := trivializationAt E (AssociatedBundle G P E) b₀
  set f : B × F → ManifoldTotalSpace F (AssociatedBundle G P F) := fun q ↦
    ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) (e.toOpenPartialHomeomorph.symm q)
  have hb₀ : b₀ ∈ (trivializationAt G P b₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt G P b₀
  have hU : {x : TotalSpace E (AssociatedBundle G P E) |
      x.proj ∈ (trivializationAt G P b₀).baseSet} ∈ 𝓝 x₀ :=
    (FiberBundle.continuous_proj E _).continuousAt.preimage_mem_nhds
      ((trivializationAt G P b₀).open_baseSet.mem_nhds hb₀)
  -- The coordinate of `x` in the trivialization at `b₀` of `P ×_G E`.
  have hc : ContMDiffAt (IB.prod 𝓘(𝕜, E)) 𝓘(𝕜, E) m (fun x ↦ (eE x).2) x₀ :=
    (contMDiff_snd.contMDiffAt.comp x₀ ((eE.contMDiffOn (n := n)).contMDiffAt
      (eE.open_source.mem_nhds (eE.mem_source.2 (by rwa [baseSet_trivializationAt]))))).of_le
      (le_self_add.trans hmn)
  -- The tangent vector `L c` of `F` at `v`.
  have hT : ContMDiffAt (IB.prod 𝓘(𝕜, E)) (IF.prod 𝓘(𝕜, EF)) m
      (fun x ↦ (⟨v, L (eE x).2⟩ : TangentBundle IF F)) x₀ :=
    ((Bundle.contMDiff_totalSpaceMk_comp (IB := IF) v L.toContinuousLinearMap).contMDiffAt).comp
      x₀ hc
  set Ψ : TotalSpace E (AssociatedBundle G P E) → TangentBundle (IB.prod IF) (B × F) := fun x ↦
    (equivTangentBundleProd IB B IF F).symm (⟨x.proj, 0⟩, ⟨v, L (eE x).2⟩)
  have hΨ : ContMDiffAt (IB.prod 𝓘(𝕜, E)) ((IB.prod IF).prod 𝓘(𝕜, EB × EF)) m Ψ x₀ :=
    contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp x₀
      ((((contMDiff_zeroSection 𝕜 (TangentSpace IB : B → Type _)).comp
        (contMDiff_proj _)).contMDiffAt).prodMk hT)
  have hf : ContMDiffAt (IB.prod IF) (IB.prod IF) n f (b₀, v) :=
    (ManifoldTotalSpace.contMDiffOn_trivialization_symm e).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.2 (by rwa [baseSet_trivializationAt])))
  refine ((hf.contMDiffAt_tangentMap (X := Ψ x₀) hmn).comp x₀ hΨ).congr_of_eventuallyEq ?_
  filter_upwards [hU] with x hx
  refine TotalSpace.ext ?_ (heq_of_eq ?_)
  · simp only [Function.comp_apply, tangentMap, Ψ, equivTangentBundleProd_symm_apply_proj, f]
    rw [trivializationAt_symm_fixedPointSection hv hx]
  · rw [coe_fixedPointVerticalEquiv_apply_of_mem hn hv L hL hx]
    simp only [Function.comp_apply, tangentMap, Ψ,
      equivTangentBundleProd_symm_apply_snd, f]
    -- The base point of `Ψ x` is `(x.proj, v)` by definition of `equivTangentBundleProd`.
    rfl

end TauCeti.AssociatedBundle

end
