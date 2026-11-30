/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Basic
public import SymplecticGeometry.Topology.FiberBundle.Trivialization
public import TauCeti.Analysis.Normed.Operator.Splitting.Basic
public import TauCeti.Geometry.Manifold.Distribution.Submersion
public import TauCeti.Geometry.Manifold.FiberBundle.MapFiber
public import TauCeti.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Submersion.Split
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Smooth atlases of a map, read pointwise

Let `proj : M → B` be a map between manifolds and `e` a trivialization of `proj` with model
fibre `F`. When `e` and its inverse are smooth, the fibre of `proj` over a point `b` of the base
set of `e`, read through `e` (`Bundle.Trivialization.fiberInclusionMap`), is a smooth map
`F → M` whose derivative is injective with image the vertical space, the kernel of the derivative
of `proj`. The coordinate change between two such trivializations over `b` is a diffeomorphism of
`F`. For Tau Ceti's smooth atlases of a map (`TauCeti.MapFiber.Atlas.IsContMDiff`) this says that
`proj` is a submersion, so its vertical spaces form a vector bundle. Conversely, every smooth
fibre bundle gives a smooth atlas of the projection of its charted total space. Finally, if the
fibre over `b` carries a manifold structure whose inclusion into `M` is a smooth embedding, the
fibre coordinate of `e` is a diffeomorphism from the fibre onto `F`, and its underlying
homeomorphism is `Bundle.Trivialization.mapFiberHomeomorph`. Over the source of a chart `φ` of
`B`, a chart `e` of a smooth atlas gives the map `p ↦ (φ (proj p), (e p).2)` to `EB × F`,
which is smooth with onto derivative.

## Main definitions

* `Bundle.Trivialization.IsContMDiff`: a trivialization is `C^n` when it is `C^n` on its source
  and its inverse is `C^n` on its target.
* `Bundle.Trivialization.mfderivFiberInclusionMapEquiv`: the derivative of a fibre inclusion, as
  a continuous linear isomorphism from the tangent space of the model fibre onto the vertical
  space.
* `Bundle.Trivialization.coordChangeDiffeomorph`: the coordinate change between two smooth
  trivializations over a point of both base sets, as a diffeomorphism of the model fibre.
* `Bundle.Trivialization.mapFiberDiffeomorph`: the fibre coordinate of a smooth trivialization,
  as a diffeomorphism from a fibre whose inclusion is a smooth embedding onto the model fibre.
* `Bundle.Trivialization.patchMap`: the patch map `q ↦ e⁻¹ (φ⁻¹ q.1, q.2)` of a trivialization
  `e` over a chart `φ` of the base.
* `Bundle.Trivialization.patchChart` and `Bundle.Trivialization.patchSet`: the patch chart
  `p ↦ (φ (proj p), (e p).2)` and the patch `φ.target ∩ φ.symm ⁻¹' e.baseSet`. The patch map
  inverts the patch chart on the source of `e` over the source of `φ`
  (`Bundle.Trivialization.patchMap_patchChart`), and the patch chart inverts the patch map over
  the patch (`Bundle.Trivialization.patchChart_patchMap`).
* `Bundle.Trivialization.mapsTo_patchChart` and `Bundle.Trivialization.mapsTo_patchMap`: the
  patch chart sends the source of `e` over the source of `φ` into the patch times `F`, and the
  patch map sends the patch times `F` back into that set, so the two form a partial equivalence
  `Bundle.Trivialization.patchPartialEquiv`. On its source it agrees with the composite of `e`
  and `φ × id` (`Bundle.Trivialization.patchPartialEquiv_eqOnSource`).
* `TauCeti.ManifoldTotalSpace.mapFiberAtlas`: the atlas of the projection of the charted total
  space of a fibre bundle, made of the bundle's trivializations.

## Main results

* `Bundle.Trivialization.contMDiff_fiberInclusionMap`: the fibre inclusion of a trivialization with
  smooth inverse is smooth.
* `Bundle.Trivialization.contMDiff_symm_comp_prodMap`: for a smooth map `φ : U → B` with range in
  the base set, `(u, v) ↦ e⁻¹ (φ u, v)` is a smooth map `U × F → M`.
* `Bundle.Trivialization.contMDiff_symm_val_prod`: on an open set `U` of the base set,
  `(b, v) ↦ e⁻¹ (b, v)` is a smooth map `U × F → M`.
* `Bundle.Trivialization.contMDiffOn_snd` and `Bundle.Trivialization.contMDiff_snd_subtypeVal`:
  the fibre coordinate of a trivialization that is smooth on its source is smooth on the source
  and on every open set inside it.
* `Bundle.Trivialization.contMDiffOn_snd_comp_symm`: for a `C^n` map `Φ` over the base, the map
  `(b, v) ↦ (e₁ (Φ (e⁻¹ (b, v)))).2` is `C^n` on `(e.baseSet ∩ e₁.baseSet) × F`; for `Φ` the
  identity this is `Bundle.Trivialization.contMDiffOn_coordChange_uncurry`, the joint smoothness
  of coordinate changes.
* `Bundle.Trivialization.coordChangeDiffeomorph_trans` and
  `Bundle.Trivialization.coordChangeDiffeomorph_self`: coordinate changes compose, and the one
  from a trivialization to itself is the identity.
* `Bundle.Trivialization.mfderiv_proj_apply` and
  `Bundle.Trivialization.mfderiv_fiberInclusionMap_apply`: the derivative of `proj` is the first
  coordinate of the derivative of `e`, and the derivative of a fibre inclusion is that of the
  inverse of `e` on the second factor.
* `Bundle.Trivialization.mfderiv_proj_mfderiv_symm_apply`: the derivative of `proj` after that of
  the inverse of `e` is the projection onto the base component.
* `Bundle.Trivialization.isRegularPoint_proj`: `proj` is regular at every point of the source of
  a differentiable trivialization.
* `Bundle.Trivialization.injective_mfderiv_fiberInclusionMap` and
  `Bundle.Trivialization.range_mfderiv_fiberInclusionMap`: the derivative of a fibre inclusion is
  injective, and its range is the kernel of the derivative of `proj`.
* `Bundle.Trivialization.mfderiv_snd_apply_of_mfderiv_proj_eq_zero`: on vertical vectors, the
  derivatives of the fibre coordinates of two trivializations differ by the derivative of their
  coordinate change.
* `Bundle.Trivialization.mfderiv_fiberInclusionMap_mfderiv_snd_apply`: on vertical vectors, the
  derivative of a fibre inclusion inverts that of the fibre coordinate.
* `TauCeti.MapFiber.Atlas.IsContMDiff.isSubmersion`: the map of a smooth atlas is a submersion.
* `TauCeti.MapFiber.Atlas.IsContMDiff.contMDiffAt_patchChart` and
  `TauCeti.MapFiber.Atlas.IsContMDiff.surjective_mfderiv_patchChart`: the patch chart of a chart of
  a smooth atlas is smooth with onto derivative.
* `TauCeti.MapFiber.Atlas.IsContMDiff.contMDiffOn_patchMap` and
  `TauCeti.MapFiber.Atlas.IsContMDiff.contMDiffAt_patchMap`: conversely, the patch map, the
  inverse of a chart of a smooth atlas read through the inverse of a chart of the base, is smooth
  where it is defined; `Bundle.Trivialization.isOpen_patchSet` says that this domain is open when
  the base has no boundary.
* `Bundle.Trivialization.contMDiffOn_compHomeomorphOver` and
  `Bundle.Trivialization.contMDiffOn_compHomeomorphOver_symm`: the pull-back of a smooth
  trivialization along a diffeomorphism of total spaces over a diffeomorphism of bases
  (`Bundle.Trivialization.compHomeomorphOver`) is smooth, with smooth inverse; together they give
  `Bundle.Trivialization.IsContMDiff.compHomeomorphOver`.
* `Bundle.Trivialization.contMDiffOn_glueOfEqOn` and
  `Bundle.Trivialization.contMDiffOn_glueOfEqOn_symm`: the gluing
  `Bundle.Trivialization.glueOfEqOn` of two trivializations over open sets on whose overlap they
  agree is `C^n` on its source, with `C^n` inverse on its target, when both pieces are; together
  they give `Bundle.Trivialization.IsContMDiff.glueOfEqOn`.
* `Bundle.Trivialization.contMDiffOn_restrOpen` and
  `Bundle.Trivialization.contMDiffOn_restrOpen_symm`: so is the restriction
  `Bundle.Trivialization.restrOpen` of a trivialization to an open set of the base
  (`Bundle.Trivialization.IsContMDiff.restrOpen`).
* `TauCeti.MapFiber.Atlas.IsContMDiff.isContMDiff_trivAt`,
  `TauCeti.MapFiber.Atlas.isContMDiff_iff_forall_isContMDiff` and
  `TauCeti.MapFiber.Atlas.isContMDiff_ofTrivAt_iff`: an atlas is `C^n` exactly when its charts
  are `C^n` trivializations.
* `TauCeti.MapFiber.Atlas.apply_eq_of_mfderiv_eq_zero_of_proj_eq`: over a preconnected model
  fibre, a real function whose derivative vanishes on vertical vectors at every point of a fibre
  takes the same value at any two points of that fibre.
* `TauCeti.MapFiber.Atlas.IsContMDiff.finrank_eq_add` and
  `TauCeti.MapFiber.Atlas.IsContMDiff.finrank_sub_finrank_eq`: for nonempty finite-dimensional
  `M`, a smooth atlas has `dim M = dim B + dim F`, so its fibre has dimension `dim M - dim B`.
* `TauCeti.MapFiber.Atlas.IsContMDiff.isContMDiffDistribution_ker_mfderiv` and
  `TauCeti.MapFiber.Atlas.IsContMDiff.contMDiffVectorBundle_ker_mfderiv`: the vertical spaces of
  a `C^n` atlas form a `C^m` distribution and vector bundle of rank `dim M - dim B` when
  `m + 1 ≤ n`, by Tau Ceti's lemmas for submersions.
* `TauCeti.ManifoldTotalSpace.isContMDiff_mapFiberAtlas` and
  `TauCeti.ManifoldTotalSpace.coordChange_mapFiberAtlas`: the atlas of a smooth fibre bundle is
  smooth, with the bundle's coordinate changes.
* `TauCeti.MapFiber.Atlas.isContMDiff_productAtlas`: the product atlas of `Prod.fst : B × F → B`
  is `C^n`.

## Implementation notes

The submersion property follows from Tau Ceti's
`TauCeti.MapFiber.Atlas.IsContMDiff.isRegularPoint_proj`, regularity at every point, by Tau Ceti's
`ContMDiff.isSubmersionOfComplement_of_surjective_mfderiv`; this is why it assumes finite
dimensions and a boundaryless total space. The range of the derivative of a fibre
inclusion lies in the kernel by Tau Ceti's `TauCeti.range_mfderiv_le_ker_mfderiv_of_eventually_eq`.
The reverse inclusion uses the chain rule and assumes nothing about dimensions: near a point of the
source, `proj` is the first coordinate of `e`, and the fibre inclusion is the inverse of `e`
restricted to `{b} × F`, so a vector killed by the derivative of `proj` is sent by the invertible
derivative of `e` into `0 × EF`. The proof that a coordinate change is smooth, as the fibre
coordinate of one trivialization after the inverse of the other, follows that of Tau Ceti's
`TauCeti.MapFiber.Atlas.contMDiffFiberBundle`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.1.
-/

public section

open Bundle Function Set Filter
open scoped Manifold Topology ContDiff

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {proj : M → B} (e e' : Trivialization F proj) {b : B}

/-! ### Trivializations that are smooth with a smooth inverse -/

variable (n IB IF IM) in
/-- A trivialization `e` of `proj : M → B` with model fibre `F` is `C^n` when it is `C^n` on its
source and its inverse is `C^n` on its target. -/
structure IsContMDiff : Prop where
  /-- The trivialization is `C^n` on its source. -/
  contMDiffOn : ContMDiffOn IM (IB.prod IF) n e e.source
  /-- The inverse of the trivialization is `C^n` on its target. -/
  contMDiffOn_symm : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target

/-- A trivialization is `C^n` exactly when it is `C^n` on its source and its inverse is `C^n` on
its target. -/
theorem isContMDiff_iff : e.IsContMDiff n IB IF IM ↔
    ContMDiffOn IM (IB.prod IF) n e e.source ∧
      ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target :=
  ⟨fun h ↦ ⟨h.contMDiffOn, h.contMDiffOn_symm⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {e}

/-- A `C^n` trivialization is `C^m` for every `m ≤ n`. -/
theorem IsContMDiff.of_le {m : ℕ∞ω} (he : e.IsContMDiff n IB IF IM) (hmn : m ≤ n) :
    e.IsContMDiff m IB IF IM :=
  ⟨he.contMDiffOn.of_le hmn, he.contMDiffOn_symm.of_le hmn⟩

/-- A `C^n` trivialization, `n ≠ 0`, is differentiable with a differentiable inverse. -/
theorem IsContMDiff.mdifferentiable (he : e.IsContMDiff n IB IF IM) (hn : n ≠ 0) :
    e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF) :=
  ⟨he.contMDiffOn.mdifferentiableOn hn, he.contMDiffOn_symm.mdifferentiableOn hn⟩

variable (e)

/-! ### Fibre inclusions -/

/-- The fibre inclusion `v ↦ e⁻¹ (b, v)` of a trivialization whose inverse is `C^n` on its target
is `C^n`. -/
theorem contMDiff_fiberInclusionMap
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    (hb : b ∈ e.baseSet) : ContMDiff IF IM n (e.fiberInclusionMap hb) := by
  rw [e.coe_fiberInclusionMap hb]
  exact he.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ e.mem_target.2 hb

/-- If `φ : U → B` is `C^n` with range in the base set of a trivialization `e` of `proj` whose
inverse is `C^n` on its target, the map `(u, y) ↦ e⁻¹ (φ u, y)` from `U × F` to `M` is `C^n`. -/
theorem contMDiff_symm_comp_prodMap {EU : Type*} [NormedAddCommGroup EU] [NormedSpace 𝕜 EU]
    {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners 𝕜 EU HU} {U : Type*}
    [TopologicalSpace U] [ChartedSpace HU U] {φ : U → B}
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    (hφ : ContMDiff IU IB n φ) (hφe : range φ ⊆ e.baseSet) :
    ContMDiff (IU.prod IF) IM n fun p : U × F ↦ e.toOpenPartialHomeomorph.symm (φ p.1, p.2) :=
  he.comp_contMDiff ((hφ.comp contMDiff_fst).prodMk contMDiff_snd)
    fun p ↦ e.mem_target.2 (hφe ⟨p.1, rfl⟩)

/-- On an open set `U` of the base set of `e`, the map `(b, v) ↦ e⁻¹ (b, v)` from `U × F` to `M`
is `C^n` when the inverse of `e` is `C^n` on its target. -/
theorem contMDiff_symm_val_prod
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ e.baseSet) :
    ContMDiff (IB.prod IF) IM n fun p : U × F ↦ e.toOpenPartialHomeomorph.symm (p.1, p.2) :=
  e.contMDiff_symm_comp_prodMap he contMDiff_subtypeVal (by rwa [Subtype.range_coe])

/-- The fibre coordinate `x ↦ (e x).2` of a trivialization that is `C^n` on its source is `C^n`
on that source. -/
theorem contMDiffOn_snd (he : ContMDiffOn IM (IB.prod IF) n e e.source) :
    ContMDiffOn IM IF n (fun x ↦ (e x).2) e.source :=
  contMDiff_snd.comp_contMDiffOn he

/-- The fibre coordinate `x ↦ (e x).2` of a trivialization that is `C^n` on its source is `C^n`
on every open set `W` of `M` inside that source. -/
theorem contMDiff_snd_subtypeVal (he : ContMDiffOn IM (IB.prod IF) n e e.source)
    {W : TopologicalSpace.Opens M} (hW : (W : Set M) ⊆ e.source) :
    ContMDiff IM IF n fun x : W ↦ (e x).2 :=
  (e.contMDiffOn_snd he).comp_contMDiff contMDiff_subtypeVal fun x ↦ hW x.property

variable {e}

/-- At a point of the source of a trivialization `e` that is differentiable there, the derivative
of `proj` is the first coordinate of the derivative of `e`. -/
theorem mfderiv_proj_apply {x : M} (hx : x ∈ e.source) (he : MDifferentiableAt IM (IB.prod IF) e x)
    (u : TangentSpace IM x) : mfderiv IM IB proj x u = (mfderiv IM (IB.prod IF) e x u).1 := by
  rw [(e.coe_fst_eventuallyEq_proj hx).symm.mfderiv_apply_eq,
    mfderiv_comp (f := (e : M → B × F)) x mdifferentiableAt_fst he, mfderiv_fst]
  -- `ContinuousLinearMap.fst` acts on the tangent spaces of `B` and `F`, which make up the tangent
  -- space of `B × F` only by definition, so `ContinuousLinearMap.comp_apply` does not match.
  rfl

/-- The derivative at `v` of the fibre inclusion over `b` sends `w` to the derivative of the
inverse of `e` at `(b, v)` applied to `(0, w)`, when that inverse is differentiable there. -/
theorem mfderiv_fiberInclusionMap_apply (hb : b ∈ e.baseSet) (v : F)
    (he : MDifferentiableAt (IB.prod IF) IM e.toOpenPartialHomeomorph.symm (b, v))
    (w : TangentSpace IF v) :
    mfderiv IF IM (e.fiberInclusionMap hb) v w =
      mfderiv (IB.prod IF) IM e.toOpenPartialHomeomorph.symm (b, v) (0, w) := by
  rw [e.coe_fiberInclusionMap hb, ← comp_def (e.toOpenPartialHomeomorph.symm),
    mfderiv_comp v he (mdifferentiableAt_const.prodMk mdifferentiableAt_id),
    ContinuousLinearMap.comp_apply, mfderiv_prod_right]
  -- `inr_apply` is stated on `TangentSpace IB b × TangentSpace IF v`, which is the tangent space
  -- of `B × F` at `(b, v)` by definition.
  exact congrArg _ (ContinuousLinearMap.inr_apply (R := 𝕜) w)

/-- A trivialization that is differentiable with differentiable inverse makes `proj` regular at
every point of its source: near such a point, `proj` is the first coordinate of `e`, whose
derivative is invertible. -/
theorem isRegularPoint_proj (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF))
    {x : M} (hx : x ∈ e.source) : TauCeti.IsRegularPoint IM IB proj x := by
  rw [TauCeti.isRegularPoint_iff]
  intro w
  obtain ⟨u, hu⟩ := he.mfderiv_surjective hx (w, 0)
  exact ⟨u, by rw [mfderiv_proj_apply hx (he.mdifferentiableAt hx), ← coe_coe, hu]⟩

/-- The fibre inclusion of a trivialization that is differentiable with differentiable inverse is
differentiable. -/
theorem mdifferentiable_fiberInclusionMap
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet) :
    MDifferentiable IF IM (e.fiberInclusionMap hb) := fun v ↦ by
  rw [e.coe_fiberInclusionMap hb]
  exact (he.mdifferentiableAt_symm (e.mem_target.2 hb)).comp v
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

/-- The fibre inclusion of a trivialization that is differentiable with differentiable inverse has
injective derivative: the fibre coordinate of `e` is a left inverse of it. -/
theorem injective_mfderiv_fiberInclusionMap
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) : Injective (mfderiv IF IM (e.fiberInclusionMap hb) v) :=
  TauCeti.mfderiv_injective_of_leftInverse (g := fun x ↦ (e x).2)
    (mdifferentiableAt_snd.comp _ (he.mdifferentiableAt (e.fiberInclusionMap_mem_source hb v)))
    (mdifferentiable_fiberInclusionMap he hb v) (e.leftInverse_snd_fiberInclusionMap hb)

/-- For a trivialization `e` of `proj` that is differentiable with differentiable inverse, a
tangent vector `u` of `M` at `e.fiberInclusionMap hb v` that the derivative of `proj` sends to
zero is the image under the derivative of the fibre inclusion over `b` of the fibre component of
the image of `u` under the derivative of `e`. -/
theorem mfderiv_fiberInclusionMap_snd_mfderiv_apply
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) {u : TangentSpace IM (e.fiberInclusionMap hb v)}
    (hu : mfderiv IM IB proj (e.fiberInclusionMap hb v) u = 0) :
    mfderiv IF IM (e.fiberInclusionMap hb) v
      (mfderiv IM (IB.prod IF) e (e.fiberInclusionMap hb v) u).2 = u := by
  have hv := e.fiberInclusionMap_mem_source hb v
  have hev := e.apply_fiberInclusionMap hb v
  -- `L` is the derivative of `e`, an equivalence onto the tangent space of `B × F`.
  let L := he.mfderiv hv
  rw [mfderiv_proj_apply hv (he.mdifferentiableAt hv)] at hu
  refine (mfderiv_fiberInclusionMap_apply hb v
    (he.mdifferentiableAt_symm (e.mem_target.2 hb : (b, v) ∈ e.target)) _).trans ?_
  conv_rhs => rw [← L.symm_apply_apply u]
  rw [he.coe_mfderiv_symm, he.coe_mfderiv, coe_coe, hev]
  exact congrArg _ (Prod.ext hu.symm rfl)

/-- The derivative of `proj` vanishes on the image of the derivative of the fibre inclusion over
`b`: that inclusion takes values in the fibre over `b`. -/
theorem mfderiv_proj_mfderiv_fiberInclusionMap_apply (hb : b ∈ e.baseSet) (v : F)
    (w : TangentSpace IF v) :
    mfderiv IM IB proj (e.fiberInclusionMap hb v) (mfderiv IF IM (e.fiberInclusionMap hb) v w) =
      0 :=
  TauCeti.range_mfderiv_le_ker_mfderiv_of_eventually_eq
    (.of_forall (e.proj_fiberInclusionMap hb)) ⟨w, rfl⟩

/-- **The tangent spaces of a fibre.** For a trivialization `e` of `proj` that is differentiable
with differentiable inverse, the derivative of the fibre inclusion over `b` at `v` has as range
the vertical space at its image, the kernel of the derivative of `proj` there. -/
theorem range_mfderiv_fiberInclusionMap
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) :
    (mfderiv IF IM (e.fiberInclusionMap hb) v).range =
      (mfderiv IM IB proj (e.fiberInclusionMap hb v)).ker :=
  le_antisymm (by
    rintro _ ⟨w, rfl⟩
    exact mfderiv_proj_mfderiv_fiberInclusionMap_apply hb v w) fun _ hu ↦
      ⟨_, mfderiv_fiberInclusionMap_snd_mfderiv_apply he hb v hu⟩

/-- For a trivialization `e` of `proj` that is differentiable with differentiable inverse, the
derivative of `proj` paired with the fibre component of the derivative of `e` is invertible at
`e.fiberInclusionMap hb v`: it is the derivative of `e` there. -/
theorem isInvertible_mfderiv_proj_prod_snd_comp_mfderiv
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) :
    ((mfderiv IM IB proj (e.fiberInclusionMap hb v)).prod
      ((ContinuousLinearMap.snd 𝕜 (TangentSpace IB b) (TangentSpace IF v)).comp
        (mfderiv IM (IB.prod IF) e (e.fiberInclusionMap hb v)))).IsInvertible := by
  have hv := e.fiberInclusionMap_mem_source hb v
  exact ⟨he.mfderiv hv, ContinuousLinearMap.ext fun u ↦
    Prod.ext (mfderiv_proj_apply hv (he.mdifferentiableAt hv) u).symm rfl⟩

/-- For a trivialization `e` of `proj` that is differentiable with differentiable inverse, the
derivative at `v` of the fibre inclusion over `b`, as a continuous linear isomorphism from the
tangent space of the model fibre at `v` onto the vertical space at its image, the kernel of the
derivative of `proj` there. Its inverse is the fibre component of the derivative of `e`
(`mfderivFiberInclusionMapEquiv_symm_apply`). -/
noncomputable def mfderivFiberInclusionMapEquiv
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) :
    TangentSpace IF v ≃L[𝕜] (mfderiv IM IB proj (e.fiberInclusionMap hb v)).ker :=
  ContinuousLinearMap.kerEquivOfProd _ _ (isInvertible_mfderiv_proj_prod_snd_comp_mfderiv he hb v)

theorem mfderivFiberInclusionMapEquiv_def
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) :
    mfderivFiberInclusionMapEquiv he hb v =
      ContinuousLinearMap.kerEquivOfProd _ _
        (isInvertible_mfderiv_proj_prod_snd_comp_mfderiv he hb v) :=
  (rfl)

/-- `mfderivFiberInclusionMapEquiv he hb v` sends `w` to the image of `w` under the derivative
of the fibre inclusion over `b` at `v`. -/
@[simp]
theorem coe_mfderivFiberInclusionMapEquiv_apply
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) (w : TangentSpace IF v) :
    (mfderivFiberInclusionMapEquiv he hb v w : TangentSpace IM (e.fiberInclusionMap hb v)) =
      mfderiv IF IM (e.fiberInclusionMap hb) v w := by
  have hw := mfderiv_proj_mfderiv_fiberInclusionMap_apply (IM := IM) (IB := IB) (IF := IF) hb v w
  rw [mfderivFiberInclusionMapEquiv_def, ContinuousLinearMap.coe_kerEquivOfProd_apply]
  -- The fibre component of the derivative of `e` sends the image of `w` back to `w`.
  conv_lhs => rw [← injective_mfderiv_fiberInclusionMap he hb v
    (mfderiv_fiberInclusionMap_snd_mfderiv_apply he hb v hw)]
  exact ContinuousLinearMap.kerSection_apply_of_mem_ker
    (isInvertible_mfderiv_proj_prod_snd_comp_mfderiv he hb v) hw

/-- The inverse of `mfderivFiberInclusionMapEquiv he hb v` sends a vertical vector `u` to the
fibre component of its image under the derivative of `e`. -/
@[simp]
theorem mfderivFiberInclusionMapEquiv_symm_apply
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) (u : (mfderiv IM IB proj (e.fiberInclusionMap hb v)).ker) :
    (mfderivFiberInclusionMapEquiv he hb v).symm u =
      (mfderiv IM (IB.prod IF) e (e.fiberInclusionMap hb v) u).2 := by
  rw [mfderivFiberInclusionMapEquiv_def, ContinuousLinearMap.kerEquivOfProd_symm_apply]
  -- The inverse is `ContinuousLinearMap.snd` after the derivative of `e`, typed with the tangent
  -- spaces of `B` at `b` and `F` at `v`, which make up that of `B × F` at `e (e.fiberInclusionMap
  -- hb v)` only by definition, so `ContinuousLinearMap.comp_apply` does not match.
  rfl

/-- For a trivialization `e` of `proj` that is differentiable with differentiable inverse, the
derivative of `proj` sends the image of a tangent vector `u` of `B × F` at `(b, v)` under the
derivative of the inverse of `e` to the base component of `u`. -/
theorem mfderiv_proj_mfderiv_symm_apply
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) (u : TangentSpace (IB.prod IF) (b, v)) :
    mfderiv IM IB proj (e.toOpenPartialHomeomorph.symm (b, v))
      (mfderiv (IB.prod IF) IM e.toOpenPartialHomeomorph.symm (b, v) u) = u.1 := by
  have hv := e.fiberInclusionMap_mem_source hb v
  have hev := e.apply_fiberInclusionMap hb v
  let L := he.mfderiv hv
  have h := L.apply_symm_apply u
  rw [he.coe_mfderiv_symm, he.coe_mfderiv, coe_coe, hev] at h
  rw [← e.fiberInclusionMap_apply hb, mfderiv_proj_apply hv (he.mdifferentiableAt hv)]
  exact congrArg Prod.fst h

variable {e'} in
/-- **Vertical vectors under a change of trivialization.** Let `e` and `e'` be trivializations
of `proj` that are differentiable with differentiable inverses, and `b` a point of both base
sets. On a vertical vector `u` at `e⁻¹ (b, v)`, the derivative of the fibre coordinate of `e'` is
the derivative at `v` of the coordinate change from `e` to `e'` over `b`, applied to the image of
`u` under the derivative of the fibre coordinate of `e`. -/
theorem mfderiv_snd_apply_of_mfderiv_proj_eq_zero
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF))
    (he' : e'.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (hb' : b ∈ e'.baseSet) (v : F) {u : TangentSpace IM (e.fiberInclusionMap hb v)}
    (hu : mfderiv IM IB proj (e.fiberInclusionMap hb v) u = 0) :
    mfderiv IM IF (fun x ↦ (e' x).2) (e.fiberInclusionMap hb v) u =
      mfderiv IF IF (e.coordChange e' b) v
        (mfderiv IM IF (fun x ↦ (e x).2) (e.fiberInclusionMap hb v) u) := by
  have hu' : u ∈ (mfderiv IF IM (e.fiberInclusionMap hb) v).range := by
    rw [range_mfderiv_fiberInclusionMap he hb v]
    exact hu
  obtain ⟨w, rfl⟩ := hu'
  have hι := mdifferentiable_fiberInclusionMap he hb v
  have hsnd {e₀ : Trivialization F proj}
      (he₀ : e₀.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb₀ : b ∈ e₀.baseSet) :
      MDifferentiableAt IM IF (fun x ↦ (e₀ x).2) (e.fiberInclusionMap hb v) :=
    mdifferentiableAt_snd.comp _ (he₀.mdifferentiableAt
      (e₀.mem_source.2 ((e.proj_fiberInclusionMap hb v).symm ▸ hb₀)))
  have hc : (fun x ↦ (e' x).2) ∘ e.fiberInclusionMap hb = e.coordChange e' b := by
    rw [e.coe_fiberInclusionMap_eq_comp_coordChange e' hb hb', ← comp_assoc,
      (e'.leftInverse_snd_fiberInclusionMap hb').comp_eq_id, id_comp]
  rw [ContinuousLinearMap.coe_coe]
  have h₁ := mfderiv_comp_apply v (hsnd he' hb') hι w
  have h₂ := mfderiv_comp_apply v (hsnd he hb) hι w
  rw [hc] at h₁
  rw [(e.leftInverse_snd_fiberInclusionMap hb).comp_eq_id, mfderiv_id,
    ContinuousLinearMap.id_apply] at h₂
  -- `h₂` identifies `w` with its image under the two derivatives; the tangent spaces of `F` at
  -- `v` and at `(e (e.fiberInclusionMap hb v)).2` agree only by definition.
  exact h₁.symm.trans (congrArg _ h₂)

/-- For a trivialization `e` of `proj` that is differentiable with differentiable inverse, the
derivative at `v` of the fibre inclusion over `b` sends the image of a vertical vector `u` at
`e.fiberInclusionMap hb v` under the derivative of the fibre coordinate of `e` back to `u`. -/
theorem mfderiv_fiberInclusionMap_mfderiv_snd_apply
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) (hb : b ∈ e.baseSet)
    (v : F) {u : TangentSpace IM (e.fiberInclusionMap hb v)}
    (hu : mfderiv IM IB proj (e.fiberInclusionMap hb v) u = 0) :
    mfderiv IF IM (e.fiberInclusionMap hb) v
      (mfderiv IM IF (fun x ↦ (e x).2) (e.fiberInclusionMap hb v) u) = u := by
  have h := (he.mdifferentiableAt (e.fiberInclusionMap_mem_source hb v)).mfderiv_snd_apply u
  -- The tangent spaces of `F` at `v` and at `(e (e.fiberInclusionMap hb v)).2` agree only by
  -- definition, so `h` cannot be rewritten in the goal.
  exact (congrArg _ h).trans (mfderiv_fiberInclusionMap_snd_mfderiv_apply he hb v hu)

/-! ### Coordinate changes -/

variable (e)

/-- The coordinate change from `e` to `e'` over `b` is `C^n` when the inverse of `e` is `C^n` on
its target and `e'` is `C^n` on its source. -/
theorem contMDiff_coordChange
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn IM (IB.prod IF) n e' e'.source) (hb : b ∈ e.baseSet)
    (hb' : b ∈ e'.baseSet) : ContMDiff IF IF n (e.coordChange e' b) := by
  have h := contMDiff_snd.comp_contMDiffOn he' |>.comp_contMDiff
    (e.contMDiff_fiberInclusionMap he hb) fun v ↦
      e'.mem_source.2 ((e.proj_fiberInclusionMap hb v).symm ▸ hb')
  exact h.congr fun v ↦ by
    rw [comp_apply, fiberInclusionMap_apply, comp_apply, ← e.mk_coordChange e' hb hb' v]

section sndCompSymm

variable {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] {proj' : M' → B} (e₁ : Trivialization F proj')

/-- **Joint smoothness of the fibre maps.** For a `C^n` map `Φ : M → M'` with
`proj' ∘ Φ = proj`, the fibre maps of `Φ` read through `e` and `e₁`, taken together as the map
`(b, v) ↦ (e₁ (Φ (e⁻¹ (b, v)))).2`, are `C^n` on `(e.baseSet ∩ e₁.baseSet) × F` when the inverse
of `e` is `C^n` on its target and `e₁` is `C^n` on its source. -/
theorem contMDiffOn_snd_comp_symm
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    (he₁ : ContMDiffOn IM' (IB.prod IF) n e₁ e₁.source) {Φ : M → M'}
    (hΦ : ContMDiff IM IM' n Φ) (h : ∀ p, proj' (Φ p) = proj p) :
    ContMDiffOn (IB.prod IF) IF n (fun q : B × F ↦ (e₁ (Φ (e.toOpenPartialHomeomorph.symm q))).2)
      ((e.baseSet ∩ e₁.baseSet) ×ˢ univ) := by
  have hs : (e.baseSet ∩ e₁.baseSet) ×ˢ univ ⊆ e.target := fun q hq ↦ e.mem_target.2 hq.1.1
  refine (e₁.contMDiffOn_snd he₁).comp (hΦ.comp_contMDiffOn (he.mono hs)) fun q hq ↦ ?_
  rw [mem_preimage, e₁.mem_source, h, e.proj_symm_apply (hs hq)]
  exact hq.1.2

end sndCompSymm

/-- The coordinate change `(b, v) ↦ e.coordChange e' b v` from `e` to `e'` is `C^n` jointly in
the base point and the fibre point over `(e.baseSet ∩ e'.baseSet) × F`, when the inverse of `e` is
`C^n` on its target and `e'` is `C^n` on its source. This is
`Bundle.Trivialization.contMDiffOn_snd_comp_symm` for the identity of `M`. -/
theorem contMDiffOn_coordChange_uncurry
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn IM (IB.prod IF) n e' e'.source) :
    ContMDiffOn (IB.prod IF) IF n (fun q : B × F ↦ e.coordChange e' q.1 q.2)
      ((e.baseSet ∩ e'.baseSet) ×ˢ univ) :=
  (e.contMDiffOn_snd_comp_symm e' he he' contMDiff_id fun _ ↦ rfl).congr fun _ hq ↦
    by rw [id_eq, ← e.mk_coordChange e' hq.1.1 hq.1.2]

/-- The coordinate change from `e` to `e'` over a point `b` of both base sets, as a `C^n`
diffeomorphism of the model fibre, when both trivializations are `C^n` with `C^n` inverses.
Its underlying homeomorphism is `Bundle.Trivialization.coordChangeHomeomorph`. -/
def coordChangeDiffeomorph (he : e.IsContMDiff n IB IF IM) (he' : e'.IsContMDiff n IB IF IM)
    (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) : F ≃ₘ^n⟮IF, IF⟯ F where
  toEquiv := (e.coordChangeHomeomorph e' hb hb').toEquiv
  contMDiff_toFun := e.contMDiff_coordChange e' he.contMDiffOn_symm he'.contMDiffOn hb hb'
  contMDiff_invFun := e'.contMDiff_coordChange e he'.contMDiffOn_symm he.contMDiffOn hb' hb

variable (he : e.IsContMDiff n IB IF IM) (he' : e'.IsContMDiff n IB IF IM)
  (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)

@[simp]
theorem coe_coordChangeDiffeomorph :
    ⇑(e.coordChangeDiffeomorph e' he he' hb hb') = e.coordChange e' b :=
  (rfl)

@[simp]
theorem coordChangeDiffeomorph_symm :
    (e.coordChangeDiffeomorph e' he he' hb hb').symm = e'.coordChangeDiffeomorph e he' he hb' hb :=
  Diffeomorph.ext fun _ ↦ (rfl)

/-- The coordinate change from a trivialization to itself is the identity: the diffeomorphism
form of Mathlib's `Bundle.Trivialization.coordChange_same`. -/
@[simp]
theorem coordChangeDiffeomorph_self :
    e.coordChangeDiffeomorph e he he hb hb = Diffeomorph.refl IF F n :=
  Diffeomorph.ext fun v ↦ by
    rw [coe_coordChangeDiffeomorph, e.coordChange_same_apply hb, Diffeomorph.coe_refl, id_eq]

/-- The coordinate change from `e` to `e'` followed by the one from `e'` to `e''` is the
coordinate change from `e` to `e''`: the diffeomorphism form of Mathlib's
`Bundle.Trivialization.coordChange_coordChange`. -/
@[simp]
theorem coordChangeDiffeomorph_trans {e'' : Trivialization F proj}
    (he'' : e''.IsContMDiff n IB IF IM) (hb'' : b ∈ e''.baseSet) :
    (e.coordChangeDiffeomorph e' he he' hb hb').trans
        (e'.coordChangeDiffeomorph e'' he' he'' hb' hb'') =
      e.coordChangeDiffeomorph e'' he he'' hb hb'' :=
  Diffeomorph.ext fun v ↦ by simp [e.coordChange_coordChange e' e'' hb hb']

/-! ### Fibres as manifolds -/

section mapFiberDiffeomorph

variable {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ] {HZ : Type*}
  [TopologicalSpace HZ] {IZ : ModelWithCorners 𝕜 EZ HZ}
  [ChartedSpace HZ (TauCeti.MapFiber proj b)]

/-- Let `e` be a trivialization of `proj : M → B` with model fibre `F`, `C^n` on its source with
a `C^n` inverse on its target, and let `b` be a point of its base set. If the fibre
`TauCeti.MapFiber proj b` carries a manifold structure for which its inclusion into `M` is a
`C^n` embedding, then the fibre coordinate `x ↦ (e x).2` of `e` is a `C^n` diffeomorphism from
the fibre onto `F`, with inverse `v ↦ e.symm (b, v)`. -/
def mapFiberDiffeomorph (he : e.IsContMDiff n IB IF IM) (hb : b ∈ e.baseSet)
    (hι : Manifold.IsSmoothEmbedding IZ IM n (Subtype.val : TauCeti.MapFiber proj b → M)) :
    TauCeti.MapFiber proj b ≃ₘ^n⟮IZ, IF⟯ F where
  toFun x := (e x).2
  invFun v := ⟨e.toOpenPartialHomeomorph.symm (b, v), e.proj_symm_apply' hb⟩
  left_inv x := by simpa using (e.mapFiberHomeomorph hb).symm_apply_apply x
  right_inv v := by simpa using (e.mapFiberHomeomorph hb).apply_symm_apply v
  contMDiff_toFun := (he.contMDiffOn.comp_contMDiff hι.contMDiff fun x ↦
    e.mem_source.2 (x.property.symm ▸ hb)).snd
  contMDiff_invFun := hι.contMDiff_iff_comp.2 <|
    (e.contMDiff_fiberInclusionMap he.contMDiffOn_symm hb).congr fun v ↦
      (e.fiberInclusionMap_apply hb v).symm

variable (hι : Manifold.IsSmoothEmbedding IZ IM n (Subtype.val : TauCeti.MapFiber proj b → M))

@[simp]
theorem mapFiberDiffeomorph_apply (x : TauCeti.MapFiber proj b) :
    e.mapFiberDiffeomorph he hb hι x = (e x).2 :=
  (rfl)

@[simp]
theorem mapFiberDiffeomorph_symm_apply (v : F) :
    (e.mapFiberDiffeomorph he hb hι).symm v =
      ⟨e.toOpenPartialHomeomorph.symm (b, v), e.proj_symm_apply' hb⟩ :=
  (rfl)

/-- The homeomorphism underlying `Bundle.Trivialization.mapFiberDiffeomorph` is
`Bundle.Trivialization.mapFiberHomeomorph`. -/
theorem toHomeomorph_mapFiberDiffeomorph :
    (e.mapFiberDiffeomorph he hb hι).toHomeomorph = e.mapFiberHomeomorph hb :=
  Homeomorph.ext fun x ↦ (e.mapFiberHomeomorph_apply hb x).symm

end mapFiberDiffeomorph

/-! ### Patch maps -/

variable (IB) in
/-- The patch map of a trivialization `e` over the extended chart `φ` of `B` at `b₀`: the map
`q ↦ e⁻¹ (φ⁻¹ q.1, q.2)` from `EB × F` to `M`, which reads `M` over the patch of the points `x`
of the target of `φ` with `φ⁻¹ x` in the base set of `e` as the product of that patch with
`F`. -/
def patchMap (b₀ : B) (q : EB × F) : M :=
  e.toOpenPartialHomeomorph.symm ((extChartAt IB b₀).symm q.1, q.2)

theorem patchMap_def (b₀ : B) (q : EB × F) :
    e.patchMap IB b₀ q = e.toOpenPartialHomeomorph.symm ((extChartAt IB b₀).symm q.1, q.2) :=
  (rfl)

variable (IB) in
/-- The patch chart of a trivialization `e` over the extended chart `φ` of `B` at `b₀`: the map
`p ↦ (φ (proj p), (e p).2)` from `M` to `EB × F`. On the points of the source of `e` over the
source of `φ` it is inverted by the patch map `Bundle.Trivialization.patchMap`. -/
def patchChart (b₀ : B) (p : M) : EB × F :=
  (extChartAt IB b₀ (proj p), (e p).2)

theorem patchChart_def (b₀ : B) (p : M) :
    e.patchChart IB b₀ p = (extChartAt IB b₀ (proj p), (e p).2) :=
  (rfl)

@[simp]
theorem fst_patchChart (b₀ : B) (p : M) :
    (e.patchChart IB b₀ p).1 = extChartAt IB b₀ (proj p) :=
  (rfl)

/-- The base coordinate of the patch chart is the chart of `B` after `proj`. -/
theorem fst_comp_patchChart (b₀ : B) :
    Prod.fst ∘ e.patchChart IB b₀ = extChartAt IB b₀ ∘ proj :=
  (rfl)

/-- The base component of the derivative of the patch chart `p ↦ (φ (proj p), (e p).2)` of a
trivialization `e` over the extended chart `φ` of `B` at `b₀` is `dφ ∘ d proj`, at a point `p`
where the patch chart and `proj` are differentiable and `proj p` lies in the source of the chart
of `B` at `b₀`. -/
theorem fst_mfderiv_patchChart_apply [IsManifold IB 1 B] {b₀ : B} {p : M}
    (hΦ : MDifferentiableAt IM (𝓘(𝕜, EB).prod IF) (e.patchChart IB b₀) p)
    (hproj : MDifferentiableAt IM IB proj p) (hp : proj p ∈ (chartAt HB b₀).source)
    (v : TangentSpace IM p) :
    (mfderiv IM (𝓘(𝕜, EB).prod IF) (e.patchChart IB b₀) p v).1 =
      mfderiv IB 𝓘(𝕜, EB) (extChartAt IB b₀) (proj p) (mfderiv IM IB proj p v) := by
  have h := mfderiv_comp p mdifferentiableAt_fst hΦ
  rw [e.fst_comp_patchChart b₀, mfderiv_comp p
    ((contMDiffAt_extChartAt' (n := 1) hp).mdifferentiableAt one_ne_zero) hproj,
    mfderiv_fst] at h
  exact (congrArg (fun L ↦ L v) h).symm

@[simp]
theorem snd_patchChart (b₀ : B) (p : M) : (e.patchChart IB b₀ p).2 = (e p).2 :=
  (rfl)

variable (IB) in
/-- The patch of a trivialization `e` over the extended chart `φ` of `B` at `b₀`: the set of the
points `x` of the target of `φ` with `φ⁻¹ x` in the base set of `e`. On the points `q` with `q.1`
in it, the patch chart inverts the patch map. -/
def patchSet (b₀ : B) : Set EB :=
  (extChartAt IB b₀).target ∩ (extChartAt IB b₀).symm ⁻¹' e.baseSet

theorem patchSet_def (b₀ : B) :
    e.patchSet IB b₀ = (extChartAt IB b₀).target ∩ (extChartAt IB b₀).symm ⁻¹' e.baseSet :=
  (rfl)

variable {e}

theorem mem_patchSet_iff {b₀ : B} {x : EB} :
    x ∈ e.patchSet IB b₀ ↔
      x ∈ (extChartAt IB b₀).target ∧ (extChartAt IB b₀).symm x ∈ e.baseSet := by
  rw [patchSet_def, mem_inter_iff, mem_preimage]

/-- A point `c` of the source of the extended chart `φ` of `B` at `b₀` is sent by `φ` into the
patch of `e` if and only if it lies in the base set of `e`. -/
theorem extChartAt_mem_patchSet_iff {b₀ c : B} (hc : c ∈ (extChartAt IB b₀).source) :
    extChartAt IB b₀ c ∈ e.patchSet IB b₀ ↔ c ∈ e.baseSet := by
  rw [mem_patchSet_iff, (extChartAt IB b₀).left_inv hc]
  exact and_iff_right ((extChartAt IB b₀).map_source hc)

/-- The extended chart `φ` of `B` at `b₀` sends a point of the base set of `e` in the source of
the chart of `B` at `b₀` into the patch of `e`. -/
theorem extChartAt_mem_patchSet {b₀ c : B} (hc : c ∈ e.baseSet ∩ (chartAt HB b₀).source) :
    extChartAt IB b₀ c ∈ e.patchSet IB b₀ :=
  (extChartAt_mem_patchSet_iff (by rw [extChartAt_source]; exact hc.2)).2 hc.1

/-- The patch map sends `q` to a point over `φ⁻¹ q.1` when `φ⁻¹ q.1` lies in the base set of
`e`. -/
theorem proj_patchMap {b₀ : B} {q : EB × F} (hq : (extChartAt IB b₀).symm q.1 ∈ e.baseSet) :
    proj (e.patchMap IB b₀ q) = (extChartAt IB b₀).symm q.1 := by
  rw [patchMap_def, e.proj_symm_apply' hq]

/-- On the fibre `{x} × F` over a point `x` with `φ⁻¹ x` in the base set of `e`, the patch map is
the fibre inclusion of `e` over `φ⁻¹ x`. -/
theorem patchMap_comp_prodMk {b₀ : B} {x : EB} (hx : (extChartAt IB b₀).symm x ∈ e.baseSet) :
    e.patchMap IB b₀ ∘ Prod.mk x = e.fiberInclusionMap hx := by
  ext y
  rw [Function.comp_apply, patchMap_def, fiberInclusionMap_apply]

/-- The patch map inverts the patch chart on the points `p` of the source of `e` with `proj p` in
the source of the chart of `B` at `b₀`. -/
theorem patchMap_patchChart {b₀ : B} {p : M} (hp : p ∈ e.source)
    (hpb : proj p ∈ (chartAt HB b₀).source) :
    e.patchMap IB b₀ (e.patchChart IB b₀ p) = p := by
  rw [patchChart_def, patchMap_def, (extChartAt IB b₀).left_inv (by rwa [extChartAt_source]),
    e.symm_apply_mk_proj hp]

/-- The patch chart inverts the patch map on the points `q` with `q.1` in the patch. -/
theorem patchChart_patchMap {b₀ : B} {q : EB × F} (hq : q.1 ∈ e.patchSet IB b₀) :
    e.patchChart IB b₀ (e.patchMap IB b₀ q) = q := by
  rw [mem_patchSet_iff] at hq
  rw [patchChart_def, proj_patchMap hq.2, (extChartAt IB b₀).right_inv hq.1, patchMap_def,
    e.apply_symm_apply' hq.2]

variable (e)

variable (IB) in
/-- The patch chart sends the points of the source of `e` over the source of the chart of `B` at
`b₀` into the product of the patch with `F`. -/
theorem mapsTo_patchChart (b₀ : B) :
    MapsTo (e.patchChart IB b₀) (e.source ∩ proj ⁻¹' (chartAt HB b₀).source)
      (e.patchSet IB b₀ ×ˢ univ) := by
  intro p hp
  rw [mem_prod, fst_patchChart]
  exact ⟨extChartAt_mem_patchSet ⟨e.mem_source.1 hp.1, hp.2⟩, mem_univ _⟩

variable (IB) in
/-- The patch map sends the product of the patch with `F` into the points of the source of `e`
over the source of the chart of `B` at `b₀`. -/
theorem mapsTo_patchMap (b₀ : B) :
    MapsTo (e.patchMap IB b₀) (e.patchSet IB b₀ ×ˢ univ)
      (e.source ∩ proj ⁻¹' (chartAt HB b₀).source) := by
  intro q hq
  have hq' := mem_patchSet_iff.1 hq.1
  refine ⟨?_, ?_⟩
  · rw [patchMap_def]
    exact e.map_target (e.mem_target.2 hq'.2)
  · rw [mem_preimage, proj_patchMap hq'.2, ← extChartAt_source IB]
    exact (extChartAt IB b₀).map_target hq'.1

variable (IB) in
/-- The patch chart of a trivialization `e` over the extended chart of `B` at `b₀`, as a partial
equivalence from the points of the source of `e` over the source of that chart to the product of
the patch with `F`, with inverse the patch map. -/
def patchPartialEquiv (b₀ : B) : PartialEquiv M (EB × F) where
  toFun := e.patchChart IB b₀
  invFun := e.patchMap IB b₀
  source := e.source ∩ proj ⁻¹' (chartAt HB b₀).source
  target := e.patchSet IB b₀ ×ˢ univ
  map_source' := e.mapsTo_patchChart IB b₀
  map_target' := e.mapsTo_patchMap IB b₀
  left_inv' _ hp := patchMap_patchChart hp.1 hp.2
  right_inv' _ hq := patchChart_patchMap hq.1

@[simp]
theorem coe_patchPartialEquiv (b₀ : B) : ⇑(e.patchPartialEquiv IB b₀) = e.patchChart IB b₀ :=
  (rfl)

@[simp]
theorem coe_patchPartialEquiv_symm (b₀ : B) :
    ⇑(e.patchPartialEquiv IB b₀).symm = e.patchMap IB b₀ :=
  (rfl)

@[simp]
theorem patchPartialEquiv_source (b₀ : B) :
    (e.patchPartialEquiv IB b₀).source = e.source ∩ proj ⁻¹' (chartAt HB b₀).source :=
  (rfl)

@[simp]
theorem patchPartialEquiv_target (b₀ : B) :
    (e.patchPartialEquiv IB b₀).target = e.patchSet IB b₀ ×ˢ univ :=
  (rfl)

variable (IB) in
/-- The patch partial equivalence of `e` over the extended chart `φ` of `B` at `b₀` agrees, on
its source, with the composite of `e` and `φ × id`, and has the same source. The two forward maps
differ off the source of `e`, where `e p` need not lie over `proj p`. -/
theorem patchPartialEquiv_eqOnSource (b₀ : B) :
    (e.patchPartialEquiv IB b₀).EqOnSource
      (e.toPartialEquiv.trans ((extChartAt IB b₀).prod (PartialEquiv.refl F))) := by
  refine ⟨?_, fun p hp ↦ ?_⟩
  · ext p
    simp +contextual
  · simp_all [patchChart_def]

/-- For a trivialization `e` over a boundaryless base, the patch of `e` over the extended chart of
`B` at `b₀` is open. -/
theorem isOpen_patchSet [IB.Boundaryless] (b₀ : B) : IsOpen (e.patchSet IB b₀) := by
  simpa only [patchSet_def, (isOpen_extChartAt_target b₀).interior_eq] using
    e.isOpen_interior_extChartAt_target_inter_symm_preimage_baseSet (IB := IB) b₀

/-! ### Pull-back along a diffeomorphism over a diffeomorphism of the base -/

section compHomeomorphOver

variable {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] {HB' : Type*}
  [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'} {B' : Type*} [TopologicalSpace B']
  [ChartedSpace HB' B'] {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] {proj' : M' → B'} {Φ : M' ≃ₜ M} {ψ : B' ≃ₜ B}
  (h : ∀ p, proj (Φ p) = ψ (proj' p))

/-- Let `Φ` be a homeomorphism of total spaces over a homeomorphism `ψ` of bases, with `Φ` and
`ψ⁻¹` both `C^n`. The pull-back along `Φ` of a trivialization that is `C^n` on its source is
`C^n` on its source. -/
theorem contMDiffOn_compHomeomorphOver (he : ContMDiffOn IM (IB.prod IF) n e e.source)
    (hΦ : ContMDiff IM' IM n Φ) (hψ : ContMDiff IB IB' n ψ.symm) :
    ContMDiffOn IM' (IB'.prod IF) n (e.compHomeomorphOver Φ ψ h)
      (e.compHomeomorphOver Φ ψ h).source := by
  have hmaps : MapsTo Φ (e.compHomeomorphOver Φ ψ h).source e.source := fun p hp ↦ by
    rw [compHomeomorphOver_source] at hp
    rw [e.mem_source, h p]
    exact hp
  have H := he.comp hΦ.contMDiffOn hmaps
  refine ((hψ.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn H)).prodMk
    (contMDiff_snd.comp_contMDiffOn H)).congr fun p hp ↦ ?_
  have hp' : ψ (proj' p) ∈ e.baseSet := by
    rwa [compHomeomorphOver_source] at hp
  simp only [compHomeomorphOver_apply _ _ _ _ hp', comp_apply,
    e.coe_fst (hmaps hp), h p, Homeomorph.symm_apply_apply]

/-- Let `Φ` be a homeomorphism of total spaces over a homeomorphism `ψ` of bases, with `ψ` and
`Φ⁻¹` both `C^n`. The pull-back along `Φ` of a trivialization whose inverse is `C^n` on its
target has inverse `C^n` on its target. -/
theorem contMDiffOn_compHomeomorphOver_symm
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    (hΦ : ContMDiff IM IM' n Φ.symm) (hψ : ContMDiff IB' IB n ψ) :
    ContMDiffOn (IB'.prod IF) IM' n (e.compHomeomorphOver Φ ψ h).toOpenPartialHomeomorph.symm
      (e.compHomeomorphOver Φ ψ h).target := by
  refine (hΦ.comp_contMDiffOn (he.comp (hψ.prodMap contMDiff_id).contMDiffOn
    fun x hx ↦ ?_)).congr fun x _ ↦ ?_
  · rw [compHomeomorphOver_target] at hx
    exact e.mem_target.2 hx.1
  · rw [compHomeomorphOver_symm_apply, comp_apply, comp_apply, Prod.map_apply, id]

variable {e} in
/-- Let `Φ` be a homeomorphism of total spaces over a homeomorphism `ψ` of bases, with `Φ`, `ψ`
and their inverses all `C^n`. The pull-back along `Φ` of a `C^n` trivialization is `C^n`. -/
theorem IsContMDiff.compHomeomorphOver (he : e.IsContMDiff n IB IF IM)
    (hΦ : ContMDiff IM' IM n Φ) (hΦ_symm : ContMDiff IM IM' n Φ.symm) (hψ : ContMDiff IB' IB n ψ)
    (hψ_symm : ContMDiff IB IB' n ψ.symm) :
    (e.compHomeomorphOver Φ ψ h).IsContMDiff n IB' IF IM' :=
  ⟨e.contMDiffOn_compHomeomorphOver h he.contMDiffOn hΦ hψ_symm,
    e.contMDiffOn_compHomeomorphOver_symm h he.contMDiffOn_symm hΦ_symm hψ⟩

end compHomeomorphOver

/-! ### Gluing over open sets on whose overlap the trivializations agree -/

section glueOfEqOn

variable {U U' : Set B} (hU : IsOpen U) (hU' : IsOpen U') (hUe : U ⊆ e.baseSet)
  (hUe' : U' ⊆ e'.baseSet) (heq : EqOn e e' (proj ⁻¹' (U ∩ U')))

/-- The gluing of two trivializations over open sets on whose overlap they agree is `C^n` on its
source when both trivializations are `C^n` on their sources. -/
theorem contMDiffOn_glueOfEqOn (he : ContMDiffOn IM (IB.prod IF) n e e.source)
    (he' : ContMDiffOn IM (IB.prod IF) n e' e'.source) :
    ContMDiffOn IM (IB.prod IF) n (e.glueOfEqOn e' hU hU' hUe hUe' heq)
      (e.glueOfEqOn e' hU hU' hUe hUe' heq).source := by
  rw [glueOfEqOn_source, preimage_union, contMDiffOn_union_iff_of_isOpen
    (e.isOpen_preimage hU hUe) (e'.isOpen_preimage hU' hUe')]
  exact ⟨(he.mono (e.preimage_subset_source hUe)).congr fun _ ↦
      glueOfEqOn_apply_of_mem_left e e' hU hU' hUe hUe' heq,
    (he'.mono (e'.preimage_subset_source hUe')).congr fun _ ↦
      glueOfEqOn_apply_of_mem_right e e' hU hU' hUe hUe' heq⟩

/-- The gluing of two trivializations over open sets on whose overlap they agree has a `C^n`
inverse on its target when both trivializations have `C^n` inverses on their targets. -/
theorem contMDiffOn_glueOfEqOn_symm
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn (IB.prod IF) IM n e'.toOpenPartialHomeomorph.symm e'.target) :
    ContMDiffOn (IB.prod IF) IM n (e.glueOfEqOn e' hU hU' hUe hUe' heq).toOpenPartialHomeomorph.symm
      (e.glueOfEqOn e' hU hU' hUe hUe' heq).target := by
  rw [glueOfEqOn_target, union_prod, contMDiffOn_union_iff_of_isOpen (hU.prod isOpen_univ)
    (hU'.prod isOpen_univ)]
  exact ⟨(he.mono fun _ (hq : _ ∈ U ×ˢ univ) ↦ e.mem_target.2 (hUe hq.1)).congr fun _ hq ↦
      glueOfEqOn_symm_apply_of_mem_left e e' hU hU' hUe hUe' heq hq.1,
    (he'.mono fun _ (hq : _ ∈ U' ×ˢ univ) ↦ e'.mem_target.2 (hUe' hq.1)).congr fun _ hq ↦
      glueOfEqOn_symm_apply_of_mem_right e e' hU hU' hUe hUe' heq hq.1⟩

variable {e e'} in
/-- The gluing of two `C^n` trivializations over open sets on whose overlap they agree is
`C^n`. -/
theorem IsContMDiff.glueOfEqOn (he : e.IsContMDiff n IB IF IM) (he' : e'.IsContMDiff n IB IF IM) :
    (e.glueOfEqOn e' hU hU' hUe hUe' heq).IsContMDiff n IB IF IM :=
  ⟨e.contMDiffOn_glueOfEqOn e' hU hU' hUe hUe' heq he.contMDiffOn he'.contMDiffOn,
    e.contMDiffOn_glueOfEqOn_symm e' hU hU' hUe hUe' heq he.contMDiffOn_symm he'.contMDiffOn_symm⟩

end glueOfEqOn

/-! ### Restriction to an open set of the base -/

/-- The restriction of a trivialization that is `C^n` on its source to an open set of the base
is `C^n` on its source. -/
theorem contMDiffOn_restrOpen {s : Set B} (hs : IsOpen s)
    (he : ContMDiffOn IM (IB.prod IF) n e e.source) :
    ContMDiffOn IM (IB.prod IF) n (e.restrOpen s hs) (e.restrOpen s hs).source := by
  rw [coe_restrOpen, restrOpen_source]
  exact he.mono inter_subset_left

/-- The restriction of a trivialization with a `C^n` inverse on its target to an open set of the
base has a `C^n` inverse on its target. -/
theorem contMDiffOn_restrOpen_symm {s : Set B} (hs : IsOpen s)
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target) :
    ContMDiffOn (IB.prod IF) IM n (e.restrOpen s hs).toOpenPartialHomeomorph.symm
      (e.restrOpen s hs).target := by
  rw [coe_restrOpen_symm, restrOpen_target]
  exact he.mono inter_subset_left

variable {e} in
/-- The restriction of a `C^n` trivialization to an open set of the base is `C^n`. -/
theorem IsContMDiff.restrOpen (he : e.IsContMDiff n IB IF IM) {s : Set B} (hs : IsOpen s) :
    (e.restrOpen s hs).IsContMDiff n IB IF IM :=
  ⟨e.contMDiffOn_restrOpen hs he.contMDiffOn, e.contMDiffOn_restrOpen_symm hs he.contMDiffOn_symm⟩

end Bundle.Trivialization

/-! ### Smooth atlases -/

namespace TauCeti.MapFiber.Atlas

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {proj : M → B} {A : Atlas F proj}

/-- The trivializations of a `C^n` atlas are `C^n`. -/
theorem IsContMDiff.isContMDiff_trivAt (hA : A.IsContMDiff n IB IF IM) (b : B) :
    (A.trivAt b).IsContMDiff n IB IF IM :=
  ⟨hA.contMDiffOn_trivAt b, hA.contMDiffOn_trivAt_symm b⟩

/-- An atlas is `C^n` exactly when its charts are `C^n` trivializations. -/
theorem isContMDiff_iff_forall_isContMDiff :
    A.IsContMDiff n IB IF IM ↔ ∀ t ∈ A.charts, t.IsContMDiff n IB IF IM :=
  ⟨fun hA _ ht ↦ ⟨hA.contMDiffOn ht, hA.contMDiffOn_symm ht⟩,
    fun h ↦ ⟨fun ht ↦ (h _ ht).contMDiffOn, fun ht ↦ (h _ ht).contMDiffOn_symm⟩⟩

/-- The atlas `Atlas.ofTrivAt e he` is `C^n` exactly when every `e b` is a `C^n`
trivialization. -/
theorem isContMDiff_ofTrivAt_iff {e : B → Trivialization F proj} {he : ∀ b, b ∈ (e b).baseSet} :
    (ofTrivAt e he).IsContMDiff n IB IF IM ↔ ∀ b, (e b).IsContMDiff n IB IF IM := by
  rw [isContMDiff_iff_forall_isContMDiff, charts_ofTrivAt, Set.forall_mem_range]

/-- The trivializations of a `C^n` atlas, `n ≠ 0`, are differentiable with differentiable
inverses. -/
theorem IsContMDiff.mdifferentiable_trivAt (hA : A.IsContMDiff n IB IF IM) (hn : n ≠ 0)
    (b : B) : (A.trivAt b).toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF) :=
  (hA.isContMDiff_trivAt b).mdifferentiable hn

/-- **The dimension count of an atlas.** If `proj : M → B` has a `C^n` atlas with model fibre
`F`, `n ≠ 0`, `M` is finite-dimensional and has a point, then `dim M = dim B + dim F`: the
derivative of a chart at a point of its source identifies the tangent space of `M` with
`EB × EF`. -/
theorem IsContMDiff.finrank_eq_add [FiniteDimensional 𝕜 EM] (hA : A.IsContMDiff n IB IF IM)
    (hn : n ≠ 0) (x : M) :
    Module.finrank 𝕜 EM = Module.finrank 𝕜 EB + Module.finrank 𝕜 EF := by
  -- The tangent spaces of `M` and `B × F` are `EM` and `EB × EF` by definition; the type ascription
  -- states this, so that `Module.finrank_prod` applies.
  let L : EM ≃ₗ[𝕜] EB × EF := ((hA.mdifferentiable_trivAt hn (proj x)).mfderiv
    ((A.trivAt (proj x)).mem_source.2 (A.mem_baseSet_trivAt (proj x)))).toLinearEquiv
  have : Module.Finite 𝕜 (EB × EF) := Module.Finite.equiv L
  have : Module.Finite 𝕜 EB :=
    Module.Finite.of_surjective (LinearMap.fst 𝕜 EB EF) LinearMap.fst_surjective
  have : Module.Finite 𝕜 EF :=
    Module.Finite.of_surjective (LinearMap.snd 𝕜 EB EF) LinearMap.snd_surjective
  rw [← Module.finrank_prod, L.finrank_eq]

/-- **The dimension of the fibre.** If `proj : M → B` has a `C^n` atlas with model fibre `F`,
`n ≠ 0`, and `M` is nonempty and finite-dimensional, then `dim M - dim B = dim F`. -/
theorem IsContMDiff.finrank_sub_finrank_eq [FiniteDimensional 𝕜 EM] [Nonempty M]
    (hA : A.IsContMDiff n IB IF IM) (hn : n ≠ 0) :
    Module.finrank 𝕜 EM - Module.finrank 𝕜 EB = Module.finrank 𝕜 EF := by
  rw [hA.finrank_eq_add hn (Classical.arbitrary M), Nat.add_sub_cancel_left]

/-- The fibre coordinate `y ↦ (A.trivAt b y).2` of a chart of a `C^n` atlas is `C^n` on the
source of the chart. -/
theorem IsContMDiff.contMDiffOn_snd_trivAt (hA : A.IsContMDiff n IB IF IM) (b : B) :
    ContMDiffOn IM IF n (fun y ↦ (A.trivAt b y).2) (A.trivAt b).source :=
  (A.trivAt b).contMDiffOn_snd (hA.contMDiffOn_trivAt b)

/-- The fibre coordinate `y ↦ (A.trivAt b y).2` of a chart of a `C^n` atlas is `C^n` at every
point of `M` over the base set of the chart. -/
theorem IsContMDiff.contMDiffAt_snd_trivAt (hA : A.IsContMDiff n IB IF IM) {b : B} {x : M}
    (hx : proj x ∈ (A.trivAt b).baseSet) :
    ContMDiffAt IM IF n (fun y ↦ (A.trivAt b y).2) x :=
  (hA.contMDiffOn_snd_trivAt b).contMDiffAt
    ((A.trivAt b).open_source.mem_nhds ((A.trivAt b).mem_source.2 hx))

/-- Over the base set of a chart `e = A.trivAt b'` of a `C^n` atlas and the source of the chart
of `B` at `b`, the patch chart `p ↦ (φ (proj p), (e p).2)` of `e` over the extended chart `φ`
of `B` at `b` is `C^m` for every `m ≤ n` for which `B` is a `C^m` manifold. -/
theorem IsContMDiff.contMDiffAt_patchChart {m : ℕ∞ω} [IsManifold IB m B]
    (hA : A.IsContMDiff n IB IF IM) (hmn : m ≤ n) {b' b : B} {x : M}
    (hx : proj x ∈ (A.trivAt b').baseSet) (hxb : proj x ∈ (chartAt HB b).source) :
    ContMDiffAt IM (𝓘(𝕜, EB).prod IF) m ((A.trivAt b').patchChart IB b) x := by
  rw [show (A.trivAt b').patchChart IB b = _ from funext ((A.trivAt b').patchChart_def b)]
  exact ((contMDiffAt_extChartAt' hxb).comp x ((hA.contMDiff_proj x).of_le hmn)).prodMk
    ((hA.contMDiffAt_snd_trivAt hx).of_le hmn)

/-- Over the base set of a chart `e = A.trivAt b'` of a `C^n` atlas, `n ≠ 0`, and the source of
the chart of `B` at `b`, the patch chart `p ↦ (φ (proj p), (e p).2)` of `e` over the extended
chart `φ` of `B` at `b` has onto derivative: near `x` it is `e` followed by `Prod.map φ id`,
both of which have invertible derivatives there. -/
theorem IsContMDiff.surjective_mfderiv_patchChart [IsManifold IB 1 B]
    (hA : A.IsContMDiff n IB IF IM) (hn : n ≠ 0) {b' b : B} {x : M}
    (hx : proj x ∈ (A.trivAt b').baseSet) (hxb : proj x ∈ (chartAt HB b).source) :
    Surjective (mfderiv IM (𝓘(𝕜, EB).prod IF) ((A.trivAt b').patchChart IB b) x) := by
  set e := A.trivAt b'
  have hxe : x ∈ e.source := e.mem_source.2 hx
  -- Near `x` the map is `Prod.map φ id ∘ e`, since the first coordinate of `e` is `proj`.
  have heq : e.patchChart IB b =ᶠ[𝓝 x] Prod.map (extChartAt IB b) id ∘ e := by
    filter_upwards [e.open_source.mem_nhds hxe] with y hy
    rw [e.patchChart_def]
    exact congrArg (fun c ↦ (extChartAt IB b c, (e y).2)) (e.coe_fst hy).symm
  have he := hA.mdifferentiable_trivAt hn b'
  have hex : (e x).1 = proj x := e.coe_fst hxe
  have hψ : MDifferentiableAt IB 𝓘(𝕜, EB) (extChartAt IB b) (e x).1 := by
    rw [hex]
    exact (contMDiffAt_extChartAt' (n := 1) hxb).mdifferentiableAt one_ne_zero
  have hmap : MDifferentiableAt (IB.prod IF) (𝓘(𝕜, EB).prod IF) (Prod.map (extChartAt IB b) id)
      (e x) := hψ.prodMap mdifferentiableAt_id
  rw [heq.mfderiv_eq, mfderiv_comp x hmap (he.mdifferentiableAt hxe),
    mfderiv_prodMap hψ mdifferentiableAt_id, mfderiv_id]
  have hinv := isInvertible_mfderiv_extChartAt (I := IB) (x := b) (y := (e x).1)
    (by rw [hex, extChartAt_source]; exact hxb)
  -- The derivative of `Prod.map φ id` at `e x` is onto, `dφ` being invertible there.
  have hL : Surjective ((mfderiv IB 𝓘(𝕜, EB) (extChartAt IB b) (e x).1).prodMap
      (ContinuousLinearMap.id 𝕜 (TangentSpace IF (e x).2))) :=
    hinv.surjective.prodMap Function.surjective_id
  -- The cast between the tangent spaces at equal points is the identity.
  exact fun q ↦ let ⟨p, hp⟩ := hL.comp (he.mfderiv_surjective hxe) q; ⟨p, hp⟩

/-- The patch map of a chart `e = A.trivAt b'` of a `C^n` atlas over the extended chart of `B` at
`b₀` is `C^n` on the product with `F` of the patch of `e` over that chart. -/
theorem IsContMDiff.contMDiffOn_patchMap [IsManifold IB n B]
    (hA : A.IsContMDiff n IB IF IM) (b' b₀ : B) :
    ContMDiffOn (𝓘(𝕜, EB).prod IF) IM n ((A.trivAt b').patchMap IB b₀)
      ((A.trivAt b').patchSet IB b₀ ×ˢ univ) := by
  rw [show (A.trivAt b').patchMap IB b₀ = _ from funext ((A.trivAt b').patchMap_def b₀)]
  refine (hA.contMDiffOn_trivAt_symm b').comp
    (((contMDiffOn_extChartAt_symm b₀).comp contMDiffOn_fst ?_).prodMk contMDiffOn_snd) ?_
  · exact fun _ hq ↦ ((A.trivAt b').mem_patchSet_iff.1 hq.1).1
  · exact fun _ hq ↦ (A.trivAt b').mem_target.2 ((A.trivAt b').mem_patchSet_iff.1 hq.1).2

/-- The patch map of a chart `e = A.trivAt b'` of a `C^n` atlas over a boundaryless base and the
extended chart of `B` at `b₀` is `C^n` at each `q` with `q.1` in the patch of `e` over that
chart. -/
theorem IsContMDiff.contMDiffAt_patchMap [IB.Boundaryless] [IsManifold IB n B]
    (hA : A.IsContMDiff n IB IF IM) {b' b₀ : B} {q : EB × F}
    (hq : q.1 ∈ (A.trivAt b').patchSet IB b₀) :
    ContMDiffAt (𝓘(𝕜, EB).prod IF) IM n ((A.trivAt b').patchMap IB b₀) q :=
  (hA.contMDiffOn_patchMap b' b₀).contMDiffAt
    ((((A.trivAt b').isOpen_patchSet b₀).prod
      isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩)

/-- The product atlas of `Prod.fst : B × F → B` is `C^n` for the product manifold structure on
`B × F`: its charts and their inverses are the identity. -/
theorem isContMDiff_productAtlas :
    (productAtlas B F).IsContMDiff n IB IF (IB.prod IF) := by
  -- The one chart of the product atlas is the identity of `B × F`.
  refine ⟨fun {t} ht ↦ ?_, fun {t} ht ↦ ?_⟩ <;>
    rw [charts_productAtlas, Set.mem_singleton_iff] at ht <;> subst ht
  · exact contMDiffOn_id.congr fun _ _ ↦ by simp
  · exact contMDiffOn_id.congr fun _ _ ↦ by simp

end TauCeti.MapFiber.Atlas

/-! ### Functions constant along fibres -/

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {proj : M → B} {A : Atlas F proj} {n : ℕ∞ω}

/-- **Functions constant along a fibre.** Let `A` be a `C^n` atlas of `proj`, `n ≠ 0`, with
preconnected model fibre `F`, and let `g : M → ℝ` be differentiable at every point over `proj x`,
with derivative zero there on every vertical vector. Then `g x = g y` whenever
`proj x = proj y`. -/
theorem apply_eq_of_mfderiv_eq_zero_of_proj_eq [IsManifold IF 1 F] [PreconnectedSpace F]
    (hA : A.IsContMDiff n IB IF IM) (hn : n ≠ 0) {g : M → ℝ} {x y : M} (hxy : proj x = proj y)
    (hg : ∀ z, proj z = proj x → MDifferentiableAt IM 𝓘(ℝ, ℝ) g z)
    (h0 : ∀ z, proj z = proj x → ∀ η : TangentSpace IM z, mfderiv IM IB proj z η = 0 →
      mfderiv IM 𝓘(ℝ, ℝ) g z η = 0) :
    g x = g y := by
  let e := A.trivAt (proj x)
  have hb : proj x ∈ e.baseSet := A.mem_baseSet_trivAt (proj x)
  have hι := e.mdifferentiable_fiberInclusionMap (hA.mdifferentiable_trivAt hn (proj x)) hb
  have hgι : MDifferentiable IF 𝓘(ℝ, ℝ) (g ∘ e.fiberInclusionMap hb) := fun p ↦
    (hg _ (e.proj_fiberInclusionMap hb p)).comp p (hι p)
  have hzero (p : F) : mfderiv IF 𝓘(ℝ, ℝ) (g ∘ e.fiberInclusionMap hb) p = 0 := by
    ext ε
    rw [mfderiv_comp p (hg _ (e.proj_fiberInclusionMap hb p)) (hι p),
      ContinuousLinearMap.comp_apply, zero_apply]
    exact h0 _ (e.proj_fiberInclusionMap hb p) _
      (e.mfderiv_proj_mfderiv_fiberInclusionMap_apply hb p ε)
  have hxι : e.fiberInclusionMap hb (e x).2 = x := e.fiberInclusionMap_snd_apply hb
  have hyι : e.fiberInclusionMap hb (e y).2 = y := by
    rw [e.fiberInclusionMap_apply, hxy, e.symm_apply_mk_proj (e.mem_source.2 (hxy ▸ hb))]
  have h := hgι.apply_eq_of_mfderiv_eq_zero hzero (e x).2 (e y).2
  rwa [Function.comp_apply, Function.comp_apply, hxι, hyι] at h

end TauCeti.MapFiber.Atlas

namespace TauCeti.MapFiber.Atlas.IsContMDiff

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [FiniteDimensional 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB n B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [FiniteDimensional 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [IM.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM n M] {proj : M → B} {A : Atlas F proj}

/-- **The map of a smooth atlas is a submersion.** If `proj : M → B` has a `C^n` atlas, `1 ≤ n`,
between finite-dimensional manifolds with `M` boundaryless, then `proj` is a `C^n` submersion. -/
theorem isSubmersion (hA : A.IsContMDiff n IB IF IM) (hn : 1 ≤ n) :
    Manifold.IsSubmersion IM IB n proj :=
  (hA.contMDiff_proj.isSubmersionOfComplement_of_surjective_mfderiv hn
    fun x ↦ TauCeti.isRegularPoint_iff.1
      (hA.isRegularPoint_proj (ne_of_gt (zero_lt_one.trans_le hn)) x)).isSubmersion

/-- **The vertical distribution of a smooth atlas.** If `proj : M → B` has a `C^n` atlas, with
`M` boundaryless and both models finite-dimensional, then for `m + 1 ≤ n` the vertical spaces, the
kernels of the derivative of `proj`, form a `C^m` distribution of rank `dim M - dim B`. -/
theorem isContMDiffDistribution_ker_mfderiv [IsManifold IM 1 M] (hA : A.IsContMDiff n IB IF IM)
    {m : ℕ∞ω} (hmn : m + 1 ≤ n) :
    TauCeti.IsContMDiffDistribution IM m (Module.finrank 𝕜 EM - Module.finrank 𝕜 EB)
      fun x ↦ (mfderiv IM IB proj x).ker :=
  have hn : 1 ≤ n := le_add_self.trans hmn
  have := FiniteDimensional.completeSpace 𝕜 EM
  (hA.isSubmersion hn).isContMDiffDistribution_ker_mfderiv hmn

/-- **The vertical bundle of a smooth atlas.** With the bundle structure of
`isContMDiffDistribution_ker_mfderiv`, the vertical spaces of a map with a `C^n` atlas form a
`C^m` vector bundle with fibre `Fin (dim M - dim B) → 𝕜`, for `m + 1 ≤ n`. -/
theorem contMDiffVectorBundle_ker_mfderiv [IsManifold IM 1 M] (hA : A.IsContMDiff n IB IF IM)
    {m : ℕ∞ω} (hmn : m + 1 ≤ n) :
    letI := (hA.isContMDiffDistribution_ker_mfderiv hmn).fiberBundle
    letI := (hA.isContMDiffDistribution_ker_mfderiv hmn).vectorBundle
    ContMDiffVectorBundle m (Fin (Module.finrank 𝕜 EM - Module.finrank 𝕜 EB) → 𝕜)
      (fun x ↦ (mfderiv IM IB proj x).ker) IM :=
  have : IsManifold IM (m + 1) M := .of_le hmn
  have := FiniteDimensional.completeSpace 𝕜 EM
  (hA.isContMDiffDistribution_ker_mfderiv hmn).contMDiffVectorBundle

end TauCeti.MapFiber.Atlas.IsContMDiff

/-! ### The atlas of a smooth fibre bundle -/

namespace TauCeti.ManifoldTotalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E]

variable (F E) in
/-- The atlas of the projection of the charted total space of a fibre bundle: at each point `b`
of the base, the bundle's trivialization at `b`, read on the charted total space. -/
def mapFiberAtlas :
    MapFiber.Atlas F (fun x : ManifoldTotalSpace F E ↦ ((homeomorph F E).symm x).proj) where
  trivAt b := (trivializationAt F E b).compHomeomorph (homeomorph F E).symm
  mem_baseSet_trivAt b := FiberBundle.mem_baseSet_trivializationAt F E b
  charts := Set.range fun b ↦ (trivializationAt F E b).compHomeomorph (homeomorph F E).symm
  trivAt_mem_charts b := Set.mem_range_self b

theorem trivAt_mapFiberAtlas (b : B) :
    (mapFiberAtlas F E).trivAt b =
      (trivializationAt F E b).compHomeomorph (homeomorph F E).symm :=
  (rfl)

/-- The chart at `b` of the atlas of a fibre bundle has the base set of the bundle's
trivialization at `b`. -/
@[simp]
theorem baseSet_trivAt_mapFiberAtlas (b : B) :
    ((mapFiberAtlas F E).trivAt b).baseSet = (trivializationAt F E b).baseSet := by
  rw [trivAt_mapFiberAtlas, Trivialization.compHomeomorph_baseSet]

/-- The chart at `b` of the atlas of a fibre bundle sends a point `x` of the charted total space
to the image of the corresponding point of the total space under the bundle's trivialization at
`b`. -/
@[simp]
theorem trivAt_mapFiberAtlas_apply (b : B) (x : ManifoldTotalSpace F E) :
    (mapFiberAtlas F E).trivAt b x = trivializationAt F E b ((homeomorph F E).symm x) := by
  rw [trivAt_mapFiberAtlas, Trivialization.compHomeomorph_apply]

/-- The source of the chart at `b` of the atlas of a fibre bundle is the preimage, in the charted
total space, of the source of the bundle's trivialization at `b`. -/
@[simp]
theorem source_trivAt_mapFiberAtlas (b : B) :
    ((mapFiberAtlas F E).trivAt b).source =
      (homeomorph F E).symm ⁻¹' (trivializationAt F E b).source := by
  rw [trivAt_mapFiberAtlas, Trivialization.compHomeomorph_source]

/-- A point `x` of the charted total space lies in the source of the chart at `b` of the atlas of a
fibre bundle exactly when the corresponding point of the total space lies in the source of the
bundle's trivialization at `b`. -/
theorem mem_source_trivAt_mapFiberAtlas_iff {b : B} {x : ManifoldTotalSpace F E} :
    x ∈ ((mapFiberAtlas F E).trivAt b).source ↔
      (homeomorph F E).symm x ∈ (trivializationAt F E b).source := by
  rw [source_trivAt_mapFiberAtlas, Set.mem_preimage]

/-- The inverse of the chart at `b` of the atlas of a fibre bundle sends `z` to the point of the
charted total space given by the image of `z` under the inverse of the bundle's trivialization at
`b`. -/
@[simp]
theorem trivAt_mapFiberAtlas_symm_apply (b : B) (z : B × F) :
    ((mapFiberAtlas F E).trivAt b).toOpenPartialHomeomorph.symm z =
      homeomorph F E ((trivializationAt F E b).toOpenPartialHomeomorph.symm z) := by
  rw [trivAt_mapFiberAtlas, Trivialization.compHomeomorph_symm_apply, Homeomorph.symm_symm]

/-- A point `z` lies in the target of the chart at `b` of the atlas of a fibre bundle exactly when
`z.1` lies in the base set of the bundle's trivialization at `b`. -/
theorem mem_target_trivAt_mapFiberAtlas_iff {b : B} {z : B × F} :
    z ∈ ((mapFiberAtlas F E).trivAt b).target ↔ z.1 ∈ (trivializationAt F E b).baseSet := by
  rw [Trivialization.mem_target, baseSet_trivAt_mapFiberAtlas]

/-- The coordinate changes of the atlas of a fibre bundle are those of the bundle. -/
@[simp]
theorem coordChange_mapFiberAtlas (b b' x : B) :
    ((mapFiberAtlas F E).trivAt b).coordChange ((mapFiberAtlas F E).trivAt b') x =
      (trivializationAt F E b).coordChange (trivializationAt F E b') x := by
  rw [trivAt_mapFiberAtlas, trivAt_mapFiberAtlas, Trivialization.coordChange_compHomeomorph]

/-- **The atlas of a smooth fibre bundle is smooth.** The trivializations of a `C^n` fibre bundle,
read on its charted total space, are `C^n` with `C^n` inverses. -/
theorem isContMDiff_mapFiberAtlas [ContMDiffFiberBundle n F E IB IF] :
    (mapFiberAtlas F E).IsContMDiff n IB IF (IB.prod IF) := by
  refine ⟨?_, ?_⟩ <;> rintro _ ⟨b, rfl⟩
  · exact contMDiffOn_trivialization (trivializationAt F E b)
  · exact contMDiffOn_trivialization_symm (trivializationAt F E b)

/-- The trivializations of a `C^n` fibre bundle, `n ≠ 0`, read on its charted total space, are
differentiable with differentiable inverses. -/
theorem mdifferentiable_trivAt_mapFiberAtlas [ContMDiffFiberBundle n F E IB IF] (hn : n ≠ 0)
    (b : B) :
    ((mapFiberAtlas F E).trivAt b).toOpenPartialHomeomorph.MDifferentiable (IB.prod IF)
      (IB.prod IF) :=
  isContMDiff_mapFiberAtlas.mdifferentiable_trivAt hn b

end TauCeti.ManifoldTotalSpace

end
