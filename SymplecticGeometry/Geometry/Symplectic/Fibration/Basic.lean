/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.FiberDiffeomorph
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.RestrictsTo
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import SymplecticGeometry.Geometry.Manifold.Orientation.PositiveForm
import SymplecticGeometry.LinearAlgebra.BilinearForm.Nondegenerate
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.Orientation.Prod
import SymplecticGeometry.Geometry.Manifold.Orientation.Sign
import SymplecticGeometry.Geometry.Symplectic.Manifold.Family
import SymplecticGeometry.Geometry.Symplectic.Manifold.Surface
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume
import SymplecticGeometry.Geometry.Symplectic.Orientation
import SymplecticGeometry.LinearAlgebra.Symplectic.Prod

/-!
# Vertically nondegenerate two-forms and forms compatible with an oriented atlas

A two-form `τ` on `M` is *vertically nondegenerate* for a map `proj : M → B` when it is
nondegenerate on the kernel of the derivative of `proj` at every point. For a trivialization that
is differentiable with differentiable inverse, that kernel is the
image of the tangent space of the fibre, so a form that restricts to a nondegenerate `σ` along a
smooth atlas is vertically nondegenerate, and a vertically nondegenerate form pulls back to a
nondegenerate form along every fibre inclusion of a smooth trivialization.

For orientations `oB` of the base and `oF` of the model fibre, a symplectic form on `M` is
compatible with an oriented smooth atlas when it pulls back to a nondegenerate form on every
fibre, with symplectic orientation `oF` there, and every chart carries its symplectic orientation
to the product orientation `oB × oF`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsVerticallyNondegenerate IB proj τ`: the form `τ` is nondegenerate on
  the kernel of the derivative of `proj` at every point.
* `TauCeti.MapFiber.Atlas.IsOrientedCompatible hA oB oF τ`: the symplectic form `τ` is compatible
  with the smooth atlas `A` and the orientations `oB` of the base and `oF` of the fibre.

## Main results

* `Bundle.Trivialization.nondegenerate_restrict_ker_mfderiv_iff_separatingLeft`: at a point of a
  fibre of a differentiable trivialization, a two-form is nondegenerate on the kernel of the
  derivative of `proj` exactly when its pull-back to the fibre is nondegenerate there.
* `Bundle.Trivialization.bilinFormAt_mpullback_fiberInclusionMap_apply`: at a point `x` of the
  source of a differentiable trivialization `e`, the pull-back of a two-form `τ` to the fibre
  over `(e x).1`, at `(e x).2`, is `τ_x` on the vectors `D⁻¹ (0, w)`, where `D` is the
  derivative of `e` at `x`; `Bundle.Trivialization.bilinFormAt_mpullback_fiberInclusionMap_apply'`
  is the same identity at a point `v` of the model fibre and the point `e⁻¹ (b, v)` of `M`.
* `TauCeti.MapFiber.Atlas.RestrictsTo.isVerticallyNondegenerate`: along a smooth atlas, a form
  that restricts to a nondegenerate form is vertically nondegenerate.
* `TauCeti.SmoothTwoForm.IsVerticallyNondegenerate.isNondegenerate_mpullback_fiberInclusionMap`:
  a vertically nondegenerate form pulls back to a nondegenerate form along the fibre inclusions of
  a smooth trivialization, and conversely
  `TauCeti.MapFiber.Atlas.isVerticallyNondegenerate_of_isNondegenerate_mpullback`.
* `IsVerticallyNondegenerate.exists_forall_ge_forall_nondegenerate_add_smul_comp` (in
  `TauCeti.SmoothTwoForm`): on a compact `M`, if `proj` has surjective derivative everywhere, a
  vertically nondegenerate form plus `K` times the pull-back of a nondegenerate form on the base
  is nondegenerate at every point once `K` is large.
* `TauCeti.MapFiber.Atlas.IsOrientedCompatible.isVerticallyNondegenerate`: a form compatible with
  an oriented atlas is vertically nondegenerate.
* `TauCeti.MapFiber.Atlas.IsOrientedCompatible.finrank_eq`: if `M` has a point, a form compatible
  with an oriented atlas forces the dimension of `M` to be `m + k`.
* `TauCeti.MapFiber.Atlas.IsOrientedCompatible.isPositive_mpullback`: when the fibre is a
  surface, a compatible form pulls back on each fibre to a form positive for its orientation,
  and conversely `TauCeti.MapFiber.Atlas.IsOrientedCompatible.of_isPositive_mpullback`.
* `TauCeti.MapFiber.Atlas.IsOrientedCompatible.of_apply_mfderiv_symm_eq_prod_shear`: over a
  surface base and fibre, a closed form is compatible when every chart reads it, through the
  inverse of its derivative, as the product of two linear symplectic forms on the tangent
  spaces, with the orientations of `oB` and `oF` there, followed by a shear
  `(a, w) ↦ (a, w + N a)`.
* `TauCeti.MapFiber.Atlas.IsOrientedCompatible.mpullback_diffeomorph_symm`: along a
  diffeomorphism `Φ` over the base whose fibre diffeomorphisms
  (`Bundle.Trivialization.fiberDiffeomorph`), read over each point through the chart of the
  first atlas at that point and a chart of the second, carry `oF` to `oF'`, the
  push-forward `(Φ⁻¹)^* τ` of a compatible form is compatible with the second atlas for `oB` and
  `oF'`; for fibre maps reversing `oF`, it is compatible for `-oF`
  (`IsOrientedCompatible.mpullback_diffeomorph_symm_of_isOrientationReversingAt`).

## Implementation notes

The results identify the kernel of the derivative of `proj` with the tangent space of the model
fibre through the derivative of a fibre inclusion,
`Bundle.Trivialization.mfderivFiberInclusionMapEquiv`, which holds in any dimension.

The symplectic orientations in `IsOrientedCompatible` are Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`, which may be indexed by `Fin k` for any `k`
equal to the dimension. So the orientation of `M` is indexed by `Fin (m + k)`, as the product
orientation is, and no reindexing is needed. The dimension of `M` is then `m + k` wherever a chart
has a point (`IsOrientedCompatible.finrank_eq`), and the chart condition gives this equation
with the orientations.

For the push-forward along a diffeomorphism `Φ` over the base, the fibre forms through the second
atlas pull back along the fibre maps of `Φ` to those through the first, and a chart of the second
atlas composed with `Φ` is, near each point, a chart of the first followed by a map of `B × F`
that fixes the base coordinate; such a map carries `oB × oF` to `oB × oF'` when its fibre map
carries `oF` to `oF'`
(`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.of_eventually_fst_eq`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.1, Definition 6.2.1 and Theorem 6.3.3.
-/

public section

open Bundle Function Set
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {proj : M → B}

/-- **Two-forms on the tangent spaces of a fibre.** Let `e` be a trivialization of `proj` that is
differentiable with differentiable inverse. A two-form `τ` on `M` is
nondegenerate on the kernel of the derivative of `proj` at the point `e.fiberInclusionMap hb v`
exactly when its pull-back along the fibre inclusion of `e` over `b` is nondegenerate at `v`. -/
theorem nondegenerate_restrict_ker_mfderiv_iff_separatingLeft [IsManifold IF ∞ F]
    [IsManifold IM ∞ M] {e : Trivialization F proj}
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) {b : B}
    (hb : b ∈ e.baseSet) (hι : ContMDiff IF IM ∞ (e.fiberInclusionMap hb))
    (τ : TauCeti.SmoothTwoForm IM M) (v : F) :
    ((τ.bilinFormAt (e.fiberInclusionMap hb v)).restrict
        (mfderiv IM IB proj (e.fiberInclusionMap hb v)).ker).Nondegenerate ↔
      ((TauCeti.SmoothForm.mpullback (e.fiberInclusionMap hb) hι τ).bilinFormAt
        v).SeparatingLeft := by
  have hrefl : ((τ.bilinFormAt (e.fiberInclusionMap hb v)).restrict
      (mfderiv IM IB proj (e.fiberInclusionMap hb v)).ker).IsRefl :=
    (TauCeti.SmoothForm.isAlt_bilinFormAt τ _).isRefl.domRestrict _
  let i := mfderivFiberInclusionMapEquiv he hb v
  refine hrefl.nondegenerate_iff_separatingLeft.trans ?_
  rw [← LinearMap.separatingLeft_congr_iff i.symm.toLinearEquiv i.symm.toLinearEquiv]
  convert Iff.rfl
  ext u w
  simp [i]

/-- **Fibre pull-backs through the derivative of a trivialization, at a fibre point.** Let `e` be
a trivialization of `proj` that is differentiable with differentiable inverse, `b` a point of its
base set, `v` a point of the model fibre and `D` the derivative of `e` at the point
`e.fiberInclusionMap hb v`. The pull-back of a two-form `τ` on `M` along the fibre inclusion of
`e` over `b`, evaluated at `v` on `w` and `w'`, is `τ (D⁻¹ (0, w), D⁻¹ (0, w'))` at
`e.fiberInclusionMap hb v`. -/
theorem bilinFormAt_mpullback_fiberInclusionMap_apply' [IsManifold IF ∞ F] [IsManifold IM ∞ M]
    {e : Trivialization F proj} (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF))
    {b : B} (hb : b ∈ e.baseSet) (hι : ContMDiff IF IM ∞ (e.fiberInclusionMap hb))
    (τ : TauCeti.SmoothTwoForm IM M) (v : F) (w w' : TangentSpace IF v) :
    (TauCeti.SmoothForm.mpullback (e.fiberInclusionMap hb) hι τ).bilinFormAt v w w' =
      τ.bilinFormAt (e.fiberInclusionMap hb v)
        ((he.mfderiv (e.fiberInclusionMap_mem_source hb v)).symm (0, w))
        ((he.mfderiv (e.fiberInclusionMap_mem_source hb v)).symm (0, w')) := by
  have hs : MDifferentiableAt (IB.prod IF) IM e.toOpenPartialHomeomorph.symm (b, v) :=
    he.mdifferentiableAt_symm (e.mem_target.2 hb)
  have hey : e.toOpenPartialHomeomorph (e.fiberInclusionMap hb v) = (b, v) :=
    e.apply_fiberInclusionMap hb v
  rw [TauCeti.SmoothForm.bilinFormAt_mpullback, LinearMap.BilinForm.comp_apply,
    ContinuousLinearMap.coe_coe, e.mfderiv_fiberInclusionMap_apply hb v hs,
    e.mfderiv_fiberInclusionMap_apply hb v hs, he.coe_mfderiv_symm, hey]

/-- **Fibre pull-backs through the derivative of a trivialization.** Let `e` be a trivialization
of `proj` that is differentiable with differentiable inverse, `x` a point of its source and `D`
the derivative of `e` at `x`. The pull-back of a two-form `τ` on `M` along the fibre inclusion of
`e` over `(e x).1`, evaluated at `(e x).2` on `w` and `w'`, is `τ_x (D⁻¹ (0, w), D⁻¹ (0, w'))`. -/
theorem bilinFormAt_mpullback_fiberInclusionMap_apply [IsManifold IF ∞ F] [IsManifold IM ∞ M]
    {e : Trivialization F proj} (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF))
    {x : M} (hx : x ∈ e.source) (hb : (e x).1 ∈ e.baseSet)
    (hι : ContMDiff IF IM ∞ (e.fiberInclusionMap hb)) (τ : TauCeti.SmoothTwoForm IM M)
    (w w' : TangentSpace IF (e x).2) :
    (TauCeti.SmoothForm.mpullback (e.fiberInclusionMap hb) hι τ).bilinFormAt (e x).2 w w' =
      τ.bilinFormAt x ((he.mfderiv hx).symm (0, w)) ((he.mfderiv hx).symm (0, w')) := by
  rw [e.bilinFormAt_mpullback_fiberInclusionMap_apply' he hb hι τ]
  -- The fibre point `e.fiberInclusionMap hb (e x).2` is `x`, but the derivatives of `e` at the two
  -- points have different types, so the equation is used after generalizing the proof that it
  -- lies in the source.
  have hxx : e.fiberInclusionMap hb (e x).2 = x := by
    rw [fiberInclusionMap_apply, Prod.mk.eta, ← coe_coe]
    exact e.toOpenPartialHomeomorph.left_inv hx
  generalize e.fiberInclusionMap_mem_source hb (e x).2 = hy
  revert hy
  rw [hxx]
  exact fun _ ↦ rfl

end Bundle.Trivialization

/-! ### Vertically nondegenerate two-forms -/

namespace TauCeti.SmoothTwoForm

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF ∞ F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {proj : M → B} {τ : SmoothTwoForm IM M}

/-- A two-form `τ` on `M` is *vertically nondegenerate* for a map `proj : M → B` when, at every
point `x`, its restriction to the vertical space, the kernel of the derivative of `proj` at `x`,
is nondegenerate. For a map with a smooth atlas, it implies
that `τ` pulls back to a nondegenerate form on every fibre. -/
def IsVerticallyNondegenerate (proj : M → B) (τ : SmoothTwoForm IM M) : Prop :=
  ∀ x, ((τ.bilinFormAt x).restrict (mfderiv IM IB proj x).ker).Nondegenerate

variable {IB}

theorem isVerticallyNondegenerate_iff :
    IsVerticallyNondegenerate IB proj τ ↔
      ∀ x, ((τ.bilinFormAt x).restrict (mfderiv IM IB proj x).ker).Nondegenerate :=
  Iff.rfl

/-- Vertical nondegeneracy in terms of vectors: a vertical vector on which `τ` pairs to zero with
every vertical vector is zero. One side suffices, since `τ` is alternating. -/
theorem isVerticallyNondegenerate_iff_forall :
    IsVerticallyNondegenerate IB proj τ ↔
      ∀ x, ∀ u ∈ (mfderiv IM IB proj x).ker,
        (∀ w ∈ (mfderiv IM IB proj x).ker, τ.bilinFormAt x u w = 0) → u = 0 :=
  forall_congr' fun x ↦ (SmoothForm.isAlt_bilinFormAt τ x).isRefl.nondegenerate_restrict_iff

/-- **The fibres of a vertically nondegenerate form.** Let `e` be a trivialization of `proj`
that is smooth with smooth inverse. If `τ` is vertically
nondegenerate, then its pull-back along each fibre inclusion of `e` is a nondegenerate form on the
model fibre. -/
theorem IsVerticallyNondegenerate.isNondegenerate_mpullback_fiberInclusionMap
    (hτ : IsVerticallyNondegenerate IB proj τ)
    {e : Trivialization F proj} (he : e.IsContMDiff ∞ IB IF IM) {b : B} (hb : b ∈ e.baseSet) :
    IsNondegenerate
      (SmoothForm.mpullback (e.fiberInclusionMap hb)
        (e.contMDiff_fiberInclusionMap he.contMDiffOn_symm hb) τ) := by
  have hd : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF) :=
    he.mdifferentiable (by simp)
  rw [isNondegenerate_iff_separatingLeft]
  intro v u hu
  exact (e.nondegenerate_restrict_ker_mfderiv_iff_separatingLeft hd hb _ τ v).1
    (isVerticallyNondegenerate_iff.1 hτ _) u
    fun w ↦ by rw [SmoothForm.bilinFormAt_apply]; exact hu w

omit [IsManifold IF ∞ F] in
/-- **Vertically nondegenerate forms plus a large multiple of a base form are nondegenerate.**
Let `M` be compact, `proj : M → B` a `C¹` map with surjective derivative at every point, `τ` a
two-form on `M` that is vertically nondegenerate for `proj`, and `β` a nondegenerate two-form
on `B`. Then there is `K₀` such that, for every `K ≥ K₀` and every point `x`, the bilinear form
`τ_x + K β_{proj x}(d_x proj ·, d_x proj ·)` is nondegenerate. -/
theorem IsVerticallyNondegenerate.exists_forall_ge_forall_nondegenerate_add_smul_comp
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [CompactSpace M]
    (hv : IsVerticallyNondegenerate IB proj τ) (hproj : ContMDiff IM IB 1 proj)
    (hs : ∀ x, Surjective (mfderiv IM IB proj x)) {β : SmoothTwoForm IB B}
    (hβ : β.IsNondegenerate) :
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ x, (τ.bilinFormAt x + K • (β.bilinFormAt (proj x)).comp
      (mfderiv IM IB proj x : TangentSpace IM x →ₗ[ℝ] _) (mfderiv IM IB proj x)).Nondegenerate :=
  SmoothTwoForm.exists_forall_ge_forall_nondegenerate_add_smul_comp hproj τ β
    (fun x ↦ hβ.nondegenerate_bilinFormAt (proj x)) fun x ↦
      (LinearMap.BilinForm.nondegenerate_pullbackProd_zero_iff
        (SmoothForm.isAlt_bilinFormAt τ x) (SmoothForm.isAlt_bilinFormAt β (proj x))
        (hβ.nondegenerate_bilinFormAt (proj x)) (hs x)).2
        (isVerticallyNondegenerate_iff.1 hv x)

end TauCeti.SmoothTwoForm

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF ∞ F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {τ : SmoothTwoForm IM M}

/-- **Forms with nondegenerate fibres are vertically nondegenerate.** Along a smooth atlas of
`proj`, a two-form `τ` whose pull-back to the fibre over each `b`, read through the chart
`A.trivAt b`, is nondegenerate is vertically nondegenerate. This is the
converse of `IsVerticallyNondegenerate.isNondegenerate_mpullback_fiberInclusionMap`. -/
theorem isVerticallyNondegenerate_of_isNondegenerate_mpullback
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hτ : ∀ b, SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback
      ((A.trivAt b).fiberInclusionMap (A.mem_baseSet_trivAt b))
      ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b)
        (A.mem_baseSet_trivAt b)) τ)) :
    SmoothTwoForm.IsVerticallyNondegenerate IB proj τ := by
  refine SmoothTwoForm.isVerticallyNondegenerate_iff.2 fun x ↦ ?_
  have hb := A.mem_baseSet_trivAt (proj x)
  refine (A.trivAt (proj x)).fiberInclusionMap_snd_apply hb ▸
    ((A.trivAt (proj x)).nondegenerate_restrict_ker_mfderiv_iff_separatingLeft
      (hA.mdifferentiable_trivAt (by simp) _) hb
      ((A.trivAt (proj x)).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm _) hb) τ _).2
      fun u hu ↦ SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 (hτ (proj x)) _ u
        fun w ↦ by rw [← SmoothForm.bilinFormAt_apply]; exact hu w

/-- **Restricting forms are vertically nondegenerate.** If a two-form `τ` restricts to a
nondegenerate form `σ` along a smooth atlas of `proj`, then
`τ` is vertically nondegenerate: the vertical space at each point is the image of the tangent
space of the fibre. -/
theorem RestrictsTo.isVerticallyNondegenerate
    (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate) (hτ : A.RestrictsTo σ τ) :
    SmoothTwoForm.IsVerticallyNondegenerate IB proj τ := by
  refine isVerticallyNondegenerate_of_isNondegenerate_mpullback hA fun b ↦ ?_
  rw [hτ.mpullback_fiberInclusionMap_eq hA]
  exact hσ

/-! ### Symplectic forms compatible with an oriented atlas -/

section Oriented

variable [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF]
  [FiniteDimensional ℝ EM] {m k : ℕ}

/-- A two-form `τ` on `M` is *compatible with the oriented atlas* `A` of `proj`, for orientations
`oB` of the base and `oF` of the model fibre, when `τ` is symplectic, its pull-back to every fibre
read through a chart of `A` is a nondegenerate form whose symplectic orientation is `oF`, and every
chart `A.trivAt b` carries the symplectic orientation of `τ` to the product orientation `oB × oF`
at every point of its source. The fibre pull-backs are smooth forms because `A` is smooth (`hA`).
This is Definition 6.2.1 of [McDuffSalamon2017]. -/
structure IsOrientedCompatible (hA : A.IsContMDiff ∞ IB IF IM)
    (oB : TauCeti.Manifold.Orientation IB B (Fin m))
    (oF : TauCeti.Manifold.Orientation IF F (Fin k)) (τ : SmoothTwoForm IM M) : Prop where
  /-- The form is symplectic. -/
  isSymplectic : τ.IsSymplectic
  /-- The pull-back of the form to each fibre, read through a chart, is nondegenerate. -/
  isNondegenerate_mpullback : ∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback ((A.trivAt b).fiberInclusionMap hb')
      ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') τ)
  /-- The symplectic orientation of each fibre pull-back is the orientation `oF` of the fibre. -/
  orientation_mpullback : ∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
    (isNondegenerate_mpullback b b' hb').orientation (oF.card_eq.symm.trans (Fintype.card_fin k)) =
      oF
  /-- Each chart preserves orientation, from the symplectic orientation of `M` to the product
  orientation of `B × F`, at every point of its source. -/
  exists_isOrientationPreservingAt : ∀ b, ∀ x ∈ (A.trivAt b).source,
    ∃ hM : Module.finrank ℝ EM = m + k,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (isSymplectic.isNondegenerate.orientation hM) (oB.prod oF) (A.trivAt b) x

namespace IsOrientedCompatible

variable {hA : A.IsContMDiff ∞ IB IF IM} {oB : TauCeti.Manifold.Orientation IB B (Fin m)}
  {oF : TauCeti.Manifold.Orientation IF F (Fin k)}

/-- If `τ` is compatible with an oriented atlas and `M` has a point, then the dimension of `M` is
the sum `m + k` of the indices of the orientations of the base and of the fibre. -/
theorem finrank_eq (h : A.IsOrientedCompatible hA oB oF τ) (x : M) :
    Module.finrank ℝ EM = m + k :=
  (h.exists_isOrientationPreservingAt (proj x) x
    ((A.trivAt (proj x)).mem_source.2 (A.mem_baseSet_trivAt (proj x)))).1

/-- Each chart of an oriented atlas preserves orientation, from the symplectic orientation of a
compatible form `τ` to the product orientation `oB × oF`, at every point of its source, for any
proof `hM` of the dimension equation, such as one given by `IsOrientedCompatible.finrank_eq`. -/
theorem isOrientationPreservingAt (h : A.IsOrientedCompatible hA oB oF τ)
    (hM : Module.finrank ℝ EM = m + k) {b : B} {x : M} (hx : x ∈ (A.trivAt b).source) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (h.isSymplectic.isNondegenerate.orientation hM) (oB.prod oF) (A.trivAt b) x := by
  obtain ⟨_, hx⟩ := h.exists_isOrientationPreservingAt b x hx
  -- The orientation depends on the dimension equation only through its proof, which is unique.
  exact hx

/-- A form compatible with an oriented atlas is vertically nondegenerate: it is nondegenerate on
the kernel of the derivative of `proj` at every point. -/
theorem isVerticallyNondegenerate (h : A.IsOrientedCompatible hA oB oF τ) :
    SmoothTwoForm.IsVerticallyNondegenerate IB proj τ :=
  isVerticallyNondegenerate_of_isNondegenerate_mpullback hA fun b ↦
    h.isNondegenerate_mpullback b b (A.mem_baseSet_trivAt b)

/-- **Compatible forms are positive on the fibres of a surface bundle.** If the model fibre is
oriented by an orientation `oF` indexed by `Fin 2`, then the pull-back of a form `τ` compatible
with an oriented atlas to each fibre, read through a chart, is positive for `oF`. -/
theorem isPositive_mpullback {oF : TauCeti.Manifold.Orientation IF F (Fin 2)}
    (h : A.IsOrientedCompatible hA oB oF τ) (b : B) {b' : B} (hb' : b' ∈ (A.trivAt b).baseSet) :
    oF.IsPositive (SmoothForm.mpullback ((A.trivAt b).fiberInclusionMap hb')
      ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') τ).val :=
  ((h.isNondegenerate_mpullback b b' hb').orientation_eq_iff_isPositive
    (oF.card_eq.symm.trans (Fintype.card_fin 2))).1 (h.orientation_mpullback b b' hb')

/-- **Compatibility from positive fibre forms.** Over a surface fibre oriented by `oF`, a
symplectic form `τ` is compatible with the oriented atlas `A` when its pull-back to each fibre,
read through a chart, is positive for `oF`, and every chart carries the symplectic orientation of
`τ` to `oB × oF` at every point of its source. This is the converse of
`IsOrientedCompatible.isPositive_mpullback`. -/
theorem of_isPositive_mpullback {oF : TauCeti.Manifold.Orientation IF F (Fin 2)}
    (hτ : τ.IsSymplectic)
    (hpos : ∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
      oF.IsPositive (SmoothForm.mpullback ((A.trivAt b).fiberInclusionMap hb')
        ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') τ).val)
    (horient : ∀ b, ∀ x ∈ (A.trivAt b).source,
      ∃ hM : Module.finrank ℝ EM = m + 2,
        TauCeti.Manifold.Orientation.IsOrientationPreservingAt
          (hτ.isNondegenerate.orientation hM) (oB.prod oF) (A.trivAt b) x) :
    A.IsOrientedCompatible hA oB oF τ where
  isSymplectic := hτ
  isNondegenerate_mpullback b b' hb' := (hpos b b' hb').isSymplectic.isNondegenerate
  orientation_mpullback b b' hb' :=
    (hpos b b' hb').isSymplectic.isNondegenerate.orientation_eq_of_isPositive _ (hpos b b' hb')
  exists_isOrientationPreservingAt := horient

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EM] in
/-- The fibre step of `IsOrientedCompatible.of_apply_mfderiv_symm_eq_prod_shear`: if at each
point `x` of the source of a chart `e = A.trivAt b`, with derivative `D` there, the form `τ` on
`D⁻¹ (0, w)` and `D⁻¹ (0, w')` is `σ (w, w')` for a symplectic form `σ` on the tangent space of
`F` at `(e x).2` with the orientation of `oF` there, then the pull-back of `τ` to each fibre,
read through a chart, is positive for `oF`. -/
private theorem isPositive_mpullback_of_apply_mfderiv_symm_eq
    {oF : TauCeti.Manifold.Orientation IF F (Fin 2)}
    (hchart : ∀ b x (hx : x ∈ (A.trivAt b).source),
      ∃ σ : TauCeti.SymplecticForm (TangentSpace IF ((A.trivAt b) x).2),
        σ.orientation (oF.card_eq.symm.trans (Fintype.card_fin 2)) =
          oF.orientationAt ((A.trivAt b) x).2 ∧
        ∀ w w' : TangentSpace IF ((A.trivAt b) x).2,
          τ.bilinFormAt x
              (((hA.mdifferentiable_trivAt (by simp) b).mfderiv hx).toLinearEquiv.symm (0, w))
              (((hA.mdifferentiable_trivAt (by simp) b).mfderiv hx).toLinearEquiv.symm (0, w')) =
            σ w w')
    (b b' : B) (hb' : b' ∈ (A.trivAt b).baseSet) :
    oF.IsPositive (SmoothForm.mpullback ((A.trivAt b).fiberInclusionMap hb')
      ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') τ).val := by
  have hF : Module.finrank ℝ EF = 2 := oF.card_eq.symm.trans (Fintype.card_fin 2)
  -- At the fibre point of `x`, the pull-back to the fibre over `(e x).1` is the form `σ`.
  have hfibAt {x : M} (hx : x ∈ (A.trivAt b).source) (hxb : ((A.trivAt b) x).1 = b') :
      ∃ σ : TauCeti.SymplecticForm (TangentSpace IF ((A.trivAt b) x).2),
        σ.orientation hF = oF.orientationAt ((A.trivAt b) x).2 ∧
        (SmoothForm.mpullback ((A.trivAt b).fiberInclusionMap hb')
          ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb')
          τ).bilinFormAt ((A.trivAt b) x).2 = σ.toBilinForm := by
    subst hxb
    obtain ⟨σ, hσ, hN⟩ := hchart b x hx
    exact ⟨σ, hσ, LinearMap.ext₂ fun w w' ↦
      ((A.trivAt b).bilinFormAt_mpullback_fiberInclusionMap_apply
        (hA.mdifferentiable_trivAt (by simp) b) hx _ _ τ w w').trans (hN w w')⟩
  -- Every point `u` of the fibre is the fibre point of `x = e⁻¹ (b', u)`.
  have hfib (u : F) :
      ∃ σ : TauCeti.SymplecticForm (TangentSpace IF u),
        σ.orientation hF = oF.orientationAt u ∧
        (SmoothForm.mpullback ((A.trivAt b).fiberInclusionMap hb')
          ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb')
          τ).bilinFormAt u = σ.toBilinForm := by
    have hu : (b', u) ∈ (A.trivAt b).target := (A.trivAt b).mem_target.2 hb'
    have he := (A.trivAt b).apply_symm_apply hu
    have h := hfibAt ((A.trivAt b).map_target hu) (by rw [he])
    rwa [he] at h
  exact SmoothTwoForm.isPositive_of_forall_exists_symplecticForm hF hfib

/-- **Compatibility from charts that read the form as a sheared product.** Let the base and the
model fibre be surfaces oriented by `oB` and `oF`, and let `τ` be a closed two-form on `M`.
Suppose that at each point `x` of the source of a chart `e = A.trivAt b`, with derivative `D`
there, there are a symplectic form `β` on the tangent space of `B` at `(e x).1` whose symplectic
orientation is that of `oB` there, a symplectic form `σ` on the tangent space of `F` at
`(e x).2` whose symplectic orientation is that of `oF` there, and a linear map `N` from the first
tangent space to the second, such that
`τ_x (D⁻¹ X, D⁻¹ Y) = β (X.1, Y.1) + σ (X.2 + N X.1, Y.2 + N Y.1)` for all `X` and `Y`. Then `τ`
is compatible with the oriented atlas `A`. -/
theorem of_apply_mfderiv_symm_eq_prod_shear {oB : TauCeti.Manifold.Orientation IB B (Fin 2)}
    {oF : TauCeti.Manifold.Orientation IF F (Fin 2)} (hτ : τ.IsClosed)
    (hchart : ∀ b x (hx : x ∈ (A.trivAt b).source),
      ∃ β : TauCeti.SymplecticForm (TangentSpace IB ((A.trivAt b) x).1),
        β.orientation (oB.card_eq.symm.trans (Fintype.card_fin 2)) =
          oB.orientationAt ((A.trivAt b) x).1 ∧
      ∃ σ : TauCeti.SymplecticForm (TangentSpace IF ((A.trivAt b) x).2),
        σ.orientation (oF.card_eq.symm.trans (Fintype.card_fin 2)) =
          oF.orientationAt ((A.trivAt b) x).2 ∧
      ∃ N : TangentSpace IB ((A.trivAt b) x).1 →ₗ[ℝ] TangentSpace IF ((A.trivAt b) x).2,
        ∀ X Y : TangentSpace IB ((A.trivAt b) x).1 × TangentSpace IF ((A.trivAt b) x).2,
          τ.bilinFormAt x
              (((hA.mdifferentiable_trivAt (by simp) b).mfderiv hx).toLinearEquiv.symm X)
              (((hA.mdifferentiable_trivAt (by simp) b).mfderiv hx).toLinearEquiv.symm Y) =
            β X.1 Y.1 + σ (X.2 + N X.1) (Y.2 + N Y.1)) :
    A.IsOrientedCompatible hA oB oF τ := by
  have hd (b : B) : (A.trivAt b).toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF) :=
    hA.mdifferentiable_trivAt (by simp) b
  have hω : τ.IsNondegenerate := by
    refine SmoothTwoForm.isNondegenerate_def.2 fun x ↦ ?_
    obtain ⟨β, -, σ, -, N, hN⟩ :=
      hchart _ x ((A.trivAt _).mem_source.2 (A.mem_baseSet_trivAt _))
    exact TauCeti.SymplecticForm.nondegenerate_of_apply_symm_eq_prod_shear β σ N _ hN
  -- On the vectors `D⁻¹ (0, w)` the chart identity has no base and no shear term.
  have hpos := isPositive_mpullback_of_apply_mfderiv_symm_eq (hA := hA) fun b x hx ↦ by
    obtain ⟨β, -, σ, hσ, N, hN⟩ := hchart b x hx
    exact ⟨σ, hσ, fun w w' ↦ (hN (0, w) (0, w')).trans (by simp)⟩
  refine .of_isPositive_mpullback ⟨hτ, hω⟩ hpos fun b x hx ↦ ?_
  have hM : Module.finrank ℝ EM = 2 + 2 := by
    rw [hA.finrank_eq_add (by simp) x, ← oB.card_eq, ← oF.card_eq, Fintype.card_fin]
  refine ⟨hM, ?_⟩
  obtain ⟨β, hβ, σ, hσ, N, hN⟩ := hchart b x hx
  rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff]
  refine ⟨(hd b).mfderiv hx, ContinuousLinearMap.ext fun u ↦ congrFun ((hd b).coe_mfderiv hx) u,
    ?_⟩
  rw [TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation,
    TauCeti.Manifold.Orientation.orientationAt_prod, ← hβ, ← hσ]
  refine TauCeti.SymplecticForm.map_orientation_of_apply_symm_eq_prod_shear
    (V := TangentSpace IM x) _ _ N _ (hω.symplecticFormAt x) (fun X Y ↦ ?_) _ _ hM
  rw [TauCeti.SmoothTwoForm.IsNondegenerate.toBilinForm_symplecticFormAt]
  exact hN X Y

section Transport

open scoped Topology

variable {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [FiniteDimensional ℝ EM']
  {HM' : Type*} [TopologicalSpace HM'] {IM' : ModelWithCorners ℝ EM' HM'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace HM' M'] [IsManifold IM' ∞ M'] {proj' : M' → B}
  {A' : Atlas F proj'} {hA' : A'.IsContMDiff ∞ IB IF IM'}
  {oF' : TauCeti.Manifold.Orientation IF F (Fin k)}

omit [FiniteDimensional ℝ EM'] in
/-- The fibre step of `IsOrientedCompatible.mpullback_diffeomorph_symm`: the push-forward of
`τ` pulls back to a nondegenerate form with symplectic orientation `oF'` on each fibre of `A'`.
-/
private theorem exists_isNondegenerate_mpullback_diffeomorph_symm
    (h : A.IsOrientedCompatible hA oB oF τ) (Φ : M ≃ₘ⟮IM, IM'⟯ M')
    (hΦ : ∀ x, proj' (Φ x) = proj x)
    (hfib : ∀ b' c (hc' : c ∈ (A'.trivAt b').baseSet) v,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt oF oF'
        ((A.trivAt c).fiberDiffeomorph (A'.trivAt b') (hA.isContMDiff_trivAt c)
          (hA'.isContMDiff_trivAt b') Φ hΦ (A.mem_baseSet_trivAt c) hc') v)
    (b' c : B) (hc' : c ∈ (A'.trivAt b').baseSet) :
    ∃ hn : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback
      ((A'.trivAt b').fiberInclusionMap hc')
      ((A'.trivAt b').contMDiff_fiberInclusionMap (hA'.contMDiffOn_trivAt_symm b') hc')
      (SmoothForm.mpullback Φ.symm Φ.symm.contMDiff τ)),
      hn.orientation (oF'.card_eq.symm.trans (Fintype.card_fin k)) = oF' := by
  set τ' : SmoothTwoForm IM' M' := SmoothForm.mpullback Φ.symm Φ.symm.contMDiff τ
  have hpull : SmoothForm.mpullback Φ Φ.contMDiff τ' = τ :=
    SmoothForm.mpullback_mpullback_symm Φ τ
  set e := A.trivAt c
  set e' := A'.trivAt b'
  have hc := A.mem_baseSet_trivAt c
  have hι := e.contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm c) hc
  have hι' := e'.contMDiff_fiberInclusionMap (hA'.contMDiffOn_trivAt_symm b') hc'
  set g := e.fiberDiffeomorph e' (hA.isContMDiff_trivAt c) (hA'.isContMDiff_trivAt b') Φ hΦ hc hc'
  have hcomm : ⇑(e'.fiberInclusionMap hc') ∘ g = ⇑Φ ∘ e.fiberInclusionMap hc :=
    e.fiberInclusionMap_comp_fiberDiffeomorph e' _ _ Φ hΦ hc hc'
  have hω : SmoothForm.mpullback g g.contMDiff
        (SmoothForm.mpullback (e'.fiberInclusionMap hc') hι' τ') =
      SmoothForm.mpullback (e.fiberInclusionMap hc) hι τ := by
    rw [SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (Φ.contMDiff.comp hι) hcomm,
      ← SmoothForm.mpullback_mpullback _ _ hι Φ.contMDiff, hpull]
  have hn := h.isNondegenerate_mpullback c c hc
  have hn' :
      SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (e'.fiberInclusionMap hc') hι' τ') := by
    refine SmoothTwoForm.isNondegenerate_def.2 fun w ↦ ?_
    obtain ⟨v, rfl⟩ := g.surjective w
    have hinv := (hfib b' c hc' v).isInvertible_mfderiv
    refine (SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_iff g.contMDiff _
      ⟨hinv.injective, hinv.surjective⟩).1 ?_
    rw [hω]
    exact hn.nondegenerate_bilinFormAt v
  refine ⟨hn', TauCeti.Manifold.Orientation.ext fun w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := g.surjective w
  have hsymp_g := hn.isOrientationPreservingAt_orientation
    (oF.card_eq.symm.trans (Fintype.card_fin k)) hn'
    (oF'.card_eq.symm.trans (Fintype.card_fin k)) g.contMDiff hω v
  rw [h.orientation_mpullback c c hc] at hsymp_g
  exact hsymp_g.orientationAt_eq (hfib b' c hc' v)

/-- The chart step of `IsOrientedCompatible.mpullback_diffeomorph_symm`: each chart of `A'`
carries the symplectic orientation of the push-forward of `τ` to `oB × oF'`. -/
private theorem isOrientationPreservingAt_trivAt_diffeomorph_symm
    (hA' : A'.IsContMDiff ∞ IB IF IM') (h : A.IsOrientedCompatible hA oB oF τ)
    (Φ : M ≃ₘ⟮IM, IM'⟯ M') (hΦ : ∀ x, proj' (Φ x) = proj x)
    (hfib : ∀ b' c (hc' : c ∈ (A'.trivAt b').baseSet) v,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt oF oF'
        ((A.trivAt c).fiberDiffeomorph (A'.trivAt b') (hA.isContMDiff_trivAt c)
          (hA'.isContMDiff_trivAt b') Φ hΦ (A.mem_baseSet_trivAt c) hc') v)
    (hsymp : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback Φ.symm Φ.symm.contMDiff τ))
    (b' : B) (x' : M') (hx' : x' ∈ (A'.trivAt b').source) :
    ∃ hM : Module.finrank ℝ EM' = m + k,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (hsymp.isNondegenerate.orientation hM) (oB.prod oF') (A'.trivAt b') x' := by
  have hΦsymm (y : M') : proj (Φ.symm y) = proj' y := by
    rw [← hΦ, Φ.apply_symm_apply]
  set x := Φ.symm x' with hx_def
  set e := A.trivAt (proj x)
  set e' := A'.trivAt b'
  have hxe : x ∈ e.source := e.mem_source.2 (A.mem_baseSet_trivAt (proj x))
  have hM₀ : Module.finrank ℝ EM = m + k := h.finrank_eq x
  have hM : Module.finrank ℝ EM' = m + k :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq.symm.trans hM₀
  refine ⟨hM, ?_⟩
  -- `Φ⁻¹` carries the symplectic orientation of `τ'` to that of `τ`.
  have hΦo := hsymp.isNondegenerate.isOrientationPreservingAt_orientation hM
    h.isSymplectic.isNondegenerate hM₀ Φ.symm.contMDiff rfl x'
  -- The chart change `q ↦ e' (Φ (e⁻¹ q))` over `B` preserves `oB × oF` to `oB × oF'`.
  set ψ : B × F → B × F := fun q ↦ e' (Φ (e.toOpenPartialHomeomorph.symm q)) with hψ_def
  have hpe : e x ∈ e.target := e.map_source hxe
  have hxx : e.toOpenPartialHomeomorph.symm (e x) = x := e.left_inv hxe
  have hΦx : Φ x = x' := Φ.apply_symm_apply x'
  have hde := hA.mdifferentiable_trivAt (by simp) (proj x)
  have hde' := hA'.mdifferentiable_trivAt (by simp) b'
  have hψd : MDifferentiableAt (IB.prod IF) (IB.prod IF) ψ (e x) := by
    have h₁ : MDifferentiableAt IM' (IB.prod IF) e' (Φ (e.toOpenPartialHomeomorph.symm (e x))) := by
      rw [hxx, hΦx]
      exact hde'.mdifferentiableAt hx'
    have h₂ : MDifferentiableAt (IB.prod IF) IM' (fun q ↦ Φ (e.toOpenPartialHomeomorph.symm q))
        (e x) := (Φ.mdifferentiable (by simp) _).comp (e x) (hde.mdifferentiableAt_symm hpe)
    exact h₁.comp (e x) h₂
  have hcont : ContinuousAt (fun q ↦ Φ (e.toOpenPartialHomeomorph.symm q)) (e x) :=
    Φ.continuous.continuousAt.comp (e.continuousAt_symm hpe)
  have hnear : ∀ᶠ q in 𝓝 (e x),
      q ∈ e.target ∧ Φ (e.toOpenPartialHomeomorph.symm q) ∈ e'.source :=
    Filter.Eventually.and (e.open_target.mem_nhds hpe) (hcont.preimage_mem_nhds
      (e'.open_source.mem_nhds (by rw [hxx, hΦx]; exact hx')))
  have hfst : ∀ᶠ q in 𝓝 (e x), (ψ q).1 = q.1 := hnear.mono fun q ⟨hq, hq'⟩ ↦ by
    rw [hψ_def, e'.coe_fst hq', hΦ, e.proj_symm_apply hq]
  have hex : (e x).1 = proj x := e.coe_fst hxe
  have hc' : proj x ∈ e'.baseSet := by
    rw [hx_def, hΦsymm]
    exact e'.mem_source.1 hx'
  -- The slice of `ψ` at the base point is the fibre map of `Φ` over `proj x`.
  have hslice : TauCeti.Manifold.Orientation.IsOrientationPreservingAt oF oF'
      (fun y ↦ (ψ ((e x).1, y)).2) (e x).2 := by
    convert hfib b' (proj x) hc' (e x).2 using 1
    ext y
    rw [hex, Trivialization.fiberDiffeomorph_apply]
  have hψo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt (oB.prod oF) (oB.prod oF')
      ψ (e x) := .of_eventually_fst_eq hψd hfst hslice
  -- Hence `e' ∘ Φ` preserves orientation at `x`, since it agrees with `ψ ∘ e` near `x`.
  have hcomp : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (h.isSymplectic.isNondegenerate.orientation hM₀) (oB.prod oF') (e' ∘ Φ) x :=
    (hψo.comp (h.isOrientationPreservingAt hM₀ hxe)).congr_of_eventuallyEq <|
      Filter.Eventually.mono (e.open_source.mem_nhds hxe) fun y hy ↦ by
        simp only [Function.comp_apply, hψ_def]
        exact congrArg (fun z ↦ e' (Φ z)) (e.toOpenPartialHomeomorph.left_inv hy)
  convert hcomp.comp hΦo using 1
  exact funext fun y ↦ by simp

/-- **Carrying a compatible form along a diffeomorphism over the base.** Let `A` and `A'` be
smooth atlases of `proj : M → B` and `proj' : M' → B` with the same model fibre `F`, and let
`Φ : M → M'` be a diffeomorphism over `B`. Suppose that over each point `c` of the base set of a
chart of `A'`, the fibre diffeomorphism of `Φ` (`Bundle.Trivialization.fiberDiffeomorph`), read
through the chart of `A` at `c` and that chart of `A'`, preserves orientation from `oF` to `oF'`
at every point. If `τ` is compatible with `A` for `oB`
and `oF`, then its push-forward `(Φ⁻¹)^* τ` is compatible with `A'` for `oB` and `oF'`. With
`oF' = oF` the fibre maps preserve `oF`; with `oF' = -oF` they reverse it
(`mpullback_diffeomorph_symm_of_isOrientationReversingAt`).
-/
theorem mpullback_diffeomorph_symm (h : A.IsOrientedCompatible hA oB oF τ)
    (Φ : M ≃ₘ⟮IM, IM'⟯ M') (hΦ : ∀ x, proj' (Φ x) = proj x)
    (hfib : ∀ b' c (hc' : c ∈ (A'.trivAt b').baseSet) v,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt oF oF'
        ((A.trivAt c).fiberDiffeomorph (A'.trivAt b') (hA.isContMDiff_trivAt c)
          (hA'.isContMDiff_trivAt b') Φ hΦ (A.mem_baseSet_trivAt c) hc') v) :
    A'.IsOrientedCompatible hA' oB oF' (SmoothForm.mpullback Φ.symm Φ.symm.contMDiff τ) :=
  have hsymp := (Φ.symm.isLocalDiffeomorph.isSymplectic_mpullback_iff Φ.symm.surjective).2
    h.isSymplectic
  { isSymplectic := hsymp
    isNondegenerate_mpullback := fun b' c hc' ↦
      (exists_isNondegenerate_mpullback_diffeomorph_symm (hA' := hA') h Φ hΦ hfib b' c hc').1
    orientation_mpullback := fun b' c hc' ↦
      (exists_isNondegenerate_mpullback_diffeomorph_symm (hA' := hA') h Φ hΦ hfib b' c hc').2
    exists_isOrientationPreservingAt :=
      isOrientationPreservingAt_trivAt_diffeomorph_symm hA' h Φ hΦ hfib hsymp }

/-- **Carrying a compatible form along a diffeomorphism that reverses the fibres.** If each fibre
diffeomorphism (`Bundle.Trivialization.fiberDiffeomorph`) of a diffeomorphism `Φ : M → M'` over
`B`, read over a point `c` through the chart of `A` at `c` and a chart of `A'` whose base set
contains `c`, reverses `oF` at every point, then the
push-forward `(Φ⁻¹)^* τ` of a form `τ` compatible with `A` for `oB` and `oF` is compatible with
`A'` for `oB` and `-oF`. -/
theorem mpullback_diffeomorph_symm_of_isOrientationReversingAt
    (h : A.IsOrientedCompatible hA oB oF τ) (Φ : M ≃ₘ⟮IM, IM'⟯ M')
    (hΦ : ∀ x, proj' (Φ x) = proj x)
    (hfib : ∀ b' c (hc' : c ∈ (A'.trivAt b').baseSet) v,
      TauCeti.Manifold.Orientation.IsOrientationReversingAt oF oF
        ((A.trivAt c).fiberDiffeomorph (A'.trivAt b') (hA.isContMDiff_trivAt c)
          (hA'.isContMDiff_trivAt b') Φ hΦ (A.mem_baseSet_trivAt c) hc') v) :
    A'.IsOrientedCompatible hA' oB (-oF) (SmoothForm.mpullback Φ.symm Φ.symm.contMDiff τ) :=
  h.mpullback_diffeomorph_symm Φ hΦ fun b' c hc' v ↦
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_right _ _ _ _).2
      (hfib b' c hc' v)

end Transport

end IsOrientedCompatible

end Oriented

end TauCeti.MapFiber.Atlas

end
