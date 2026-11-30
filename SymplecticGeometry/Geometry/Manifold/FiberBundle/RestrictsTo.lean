/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Descent
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.PartitionOfUnity
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.PartitionOfUnity
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic

/-!
# Forms that restrict to the fibre forms

Let `A` be an atlas of a map `proj : M → B` with model fibre a manifold `F`
(`TauCeti.MapFiber.Atlas`), and let `σ` be a `k`-form on `F`. A `k`-form `τ` on `M`
*restricts to `σ` along `A`* when, for every chart `e` of `A` and every point `b` of its base set,
the pull-back of `τ` along the fibre inclusion `v ↦ e⁻¹ (b, v)` is `σ`. Nothing here needs `σ`
to be symplectic: it may be any form, such as a volume form. For a symplectic fibration, whose
fibre forms are the forms that the charts carry to `σ`, the predicate says that `τ` restricts to
the fibre form on every fibre.

When the coordinate changes of `A` preserve `σ`, that is, when `A` has structure group the
stabilizer `TauCeti.SmoothForm.diffeomorphStabilizer σ`, one chart at each point is enough, and
the predicate passes to every atlas compatible with `A` through that stabilizer: it depends only
on the fibre forms. Conversely, a smooth atlas along which some form restricts to `σ` has that
stabilizer as structure group.

The forms that restrict to `σ` form an affine space: `τ + β` restricts to `σ` exactly when `β`
pulls back to zero on every fibre, as the pull-back `proj^* β` of a form of positive degree on the
base does. This gives Thurston's forms `τ + K proj^* β`, and also the forms `τ + proj^* b ∧ α`,
whose added wedge pulls back to zero on every fibre too.

## Main definitions

* `TauCeti.MapFiber.Atlas.RestrictsTo A σ τ`: the form `τ` on `M` pulls back to `σ` along every
  fibre inclusion of the atlas `A`.
* `TauCeti.MapFiber.Atlas.glueForm A ρ σ`: the form on `M` glued from the pull-backs of a family
  of forms `σ i` on `F`, one for each index `i`, along the fibre coordinates of the charts
  `A.trivAt i`, with the weights `ρ i ∘ proj` of a partition of unity `ρ` of the base.
* `TauCeti.MapFiber.Atlas.descendForm hA hH hloc`: along a smooth atlas whose coordinate changes
  preserve `σ` and are locally constant in the base point, the form on `M` whose value at `x` is
  that of the pull-back of `σ` along the fibre coordinate of `A.trivAt (proj x)`.

## Main results

* `Bundle.Trivialization.mpullback_fiberInclusionMap_eq_mpullback_coordChange`: the pull-backs of a
  form along the fibre inclusions of two trivializations over a point differ by the coordinate
  change.
* `Bundle.Trivialization.mpullback_fiberInclusionMap_eq_of_mem_diffeomorphStabilizer`: a form that
  one chart pulls back to `σ` over a point is pulled back to `σ` by every chart whose coordinate
  change to the first one preserves `σ`.
* `Bundle.Trivialization.mpullback_fiberInclusionMap_mpullback_snd`: pulling a form on the fibre
  back along the fibre coordinate of a chart and then along its fibre inclusion gives it back.
* `Bundle.Trivialization.apply_eq_of_mpullback_fiberInclusionMap_eq`: two forms with the same
  pull-back to the fibre through `x` agree at `x` on vertical vectors.
* `TauCeti.MapFiber.Atlas.mpullback_snd_trivAt_apply_eq`: when the coordinate changes preserve
  `σ`, the pull-backs of `σ` along the fibre coordinates of any two charts agree on vertical
  vectors.
* `TauCeti.MapFiber.Atlas.RestrictsTo.mpullback_fiberInclusionMap_eq`: along a smooth atlas, the
  smooth pull-back of a form that restricts to `σ` along each fibre inclusion is `σ`.
* `TauCeti.MapFiber.Atlas.RestrictsTo.apply_eq`: two forms that restrict to the same `σ` along a
  smooth atlas agree on tuples of vertical vectors.
* `TauCeti.MapFiber.Atlas.RestrictsTo.apply_eq_mpullback_snd_trivAt`: on vertical vectors, a form
  that restricts to `σ` along a smooth atlas is the pull-back of `σ` by the fibre coordinate of
  any chart over the point; `apply_eq_mpullback_snd_trivAt_of_mpullback_fiberInclusionMap_eq`
  needs this restriction only along the fibre inclusions of that chart.
* `TauCeti.MapFiber.Atlas.RestrictsTo.wedge_mpullback_apply_eq`: when the base has dimension at
  most `q`, wedging such a form with the pull-back of a `q`-form on the base gives the same as
  wedging that pull-back of `σ` with it, a case of
  `TauCeti.RoughForm.IsSemibasicAt.wedge_apply_eq_of_forall_apply_eq_of_finrank_le`;
  `wedge_mpullback_apply_eq_of_mpullback_fiberInclusionMap_eq` is the one-chart version.
* `TauCeti.MapFiber.Atlas.mextDeriv_apply_eq_zero_of_mem_closedForms`: a form whose pull-back to
  the fibre through a point is closed has exterior derivative zero there on tuples of vertical
  vectors.
* `TauCeti.MapFiber.Atlas.mextDeriv_apply_pair_eq_zero_of_mem_closedForms`: the same for a
  one-form, on pairs of vertical vectors.
* `TauCeti.MapFiber.Atlas.RestrictsTo.mextDeriv_apply_eq_zero`: a form that restricts to a closed
  form along a smooth atlas has exterior derivative zero on tuples of vertical vectors.
* `TauCeti.MapFiber.Atlas.RestrictsTo.isClosed`: a form on `F` to which a closed form restricts
  along a smooth atlas over a nonempty base is closed.
* `TauCeti.MapFiber.Atlas.restrictsTo_iff_forall_exists`: for a smooth atlas with structure group
  the stabilizer of `σ`, it suffices that one chart at each point pull `τ` back to `σ`.
* `TauCeti.MapFiber.Atlas.RestrictsTo.of_coordChangeMem`: the predicate passes to an atlas
  compatible with a smooth one through the stabilizer of `σ`.
* `TauCeti.MapFiber.Atlas.RestrictsTo.hasStructureGroup`: a smooth atlas along which a form
  restricts to `σ` has structure group the stabilizer of `σ`.
* `Bundle.Trivialization.mpullback_fiberInclusionMap_mpullback_eq_zero`: the pull-back of a form of
  positive degree on the base vanishes on every fibre, and
  `Bundle.Trivialization.mpullback_fiberInclusionMap_eq_zero_of_isSemibasic`: so does that of a
  form of positive degree semibasic for `proj`.
* `Bundle.Trivialization.smoothForm_mpullback_fiberInclusionMap_mpullback_eq_zero`: the same
  vanishing for the smooth pull-backs of smooth forms.
* `Bundle.Trivialization.mextDeriv_apply_eq_zero_of_mextDeriv_mpullback`: a `C¹` form whose
  pull-back to the fibre through `x` is closed has exterior derivative zero at `x` on tuples of
  vertical vectors. Both vanishing results for the exterior derivative on vertical vectors
  follow from it.
* `Bundle.Trivialization.mextDeriv_apply_eq_zero_of_isSemibasic`: the exterior derivative of a
  `C¹` form of positive degree semibasic for `proj` vanishes on tuples of vertical vectors, as
  its pull-back to each fibre is zero.
* `TauCeti.MapFiber.Atlas.isSmoothForm_glueForm`: along a smooth atlas, with `ρ` subordinate to
  the base sets of the charts, the glued form of a family of smooth forms is smooth.
* `TauCeti.MapFiber.Atlas.glueForm_eq_glueForms`: with `ρ` subordinate to the base sets, the glued
  form is the gluing `SmoothPartitionOfUnity.glueForms` of the pull-backs of the `σ i`, restricted
  to the sources of the charts.
* `TauCeti.MapFiber.Atlas.mextDeriv_glueForm_apply_of_mem_ker`: on tuples of vertical vectors, the
  exterior derivative of the glued form of the `σ i` is the glued form of the `dσ i`.
* `TauCeti.MapFiber.Atlas.mpullback_fiberInclusionMap_glueForm`: along a smooth atlas, the glued
  form pulls back to the fibre over `b'` of a chart as the combination, with the weights at `b'`,
  of the pull-backs of the `σ i` along the coordinate changes over `b'`.
* `TauCeti.MapFiber.Atlas.mpullback_glueForm_apply`: the pull-back of the glued form along a map
  `Φ` is, at each point, the combination with the weights at its image of the pull-backs of the
  `σ i` along the fibre coordinates composed with `Φ`; in
  `TauCeti.MapFiber.Atlas.mpullback_glueForm_apply_eq_sum_coordChange`, each term is read in a
  chart `A.trivAt b` around the image, as a pull-back along a coordinate change.
* `TauCeti.MapFiber.Atlas.glueForm_apply_eq_mpullback_snd_trivAt`: when the coordinate changes
  preserve `σ` and are locally constant in the base point, the glued form of the constant family
  `σ` is, on the source of each chart, the pull-back of `σ` along its fibre coordinate;
  `TauCeti.MapFiber.Atlas.mpullback_glueForm_apply_eq_mpullback_snd_trivAt` is the same for its
  pull-back along a map. Then the glued form is closed when `σ` is
  (`TauCeti.MapFiber.Atlas.mextDeriv_glueForm_eq_zero`), and its wedge with itself vanishes when
  that of `σ` does (`TauCeti.MapFiber.Atlas.wedge_glueForm_self_eq_zero`).
* `TauCeti.MapFiber.Atlas.restrictsTo_of_apply_eq_sum`: when the coordinate changes preserve `σ`,
  a form that on vertical vectors is a sum of the pull-backs of `σ` along the fibre coordinates of
  the charts, with the weights of a subordinate partition of unity of the base, restricts to `σ`.
  The glued form of the constant family `σ` is one, which gives
  `TauCeti.MapFiber.Atlas.restrictsTo_glueForm`.
* `TauCeti.MapFiber.Atlas.exists_isSubordinate_baseSet_trivAt`: a smooth partition of unity of
  the base subordinate to the base sets of the charts.
* `TauCeti.MapFiber.Atlas.descendForm_val_eq_glueForm`: the descended form is the glued form of
  `σ` for every such partition of unity. So every chart reads it as the pull-back of `σ` along
  its fibre coordinate (`TauCeti.MapFiber.Atlas.descendForm_apply_eq_mpullback_snd_trivAt`, and
  `mpullback_descendForm_apply_eq_mpullback_snd_trivAt` after a pull-back), it is closed when `σ`
  is (`isClosed_descendForm`), it has square zero when `σ` has (`wedge_descendForm_self`), and it
  restricts to `σ` (`restrictsTo_descendForm`).
* `TauCeti.MapFiber.Atlas.restrictsTo_add_iff`, `TauCeti.MapFiber.Atlas.RestrictsTo.add_mpullback`
  and `TauCeti.MapFiber.Atlas.convex_setOfPred_restrictsTo`: the affine structure of the forms that
  restrict to `σ`. In degree two, `TauCeti.MapFiber.Atlas.RestrictsTo.of_apply_eq`: a form that
  agrees with one that restricts to `σ` on every pair whose second vector is vertical restricts
  to `σ` too.
* `TauCeti.MapFiber.Atlas.RestrictsTo.add_wedge_mpullback` and
  `TauCeti.MapFiber.Atlas.RestrictsTo.add_sum_wedge_mpullback`: adding `proj^* b ∧ α`, or a finite
  sum of such wedges, with `b` of positive degree on the base, keeps a form restricting to `σ`.

## Implementation notes

The predicate is stated with Tau Ceti's rough pull-back `TauCeti.mpullback`, so that it needs no
proof that the fibre inclusions are smooth. The results that compare two fibre inclusions use the
chain rule, and so take the smoothness of the atlas as a hypothesis.

The glued form is smooth by the library's
`SmoothPartitionOfUnity.isSmoothForm_sum_finsupport_smul`, each term being smooth by
`SmoothPartitionOfUnity.IsSubordinate.isSmoothForm_fun_smul_mpullback`. Its derivative on vertical
vectors comes from the library's `SmoothPartitionOfUnity.mextDeriv_glueForms_apply_of_mem_ker`, and
the naturality of the exterior derivative, Tau Ceti's `TauCeti.mpullback_mextDeriv_at`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.1 (Definition 6.1.2 and the proof of Theorem 6.1.4).
* [W. P. Thurston, *Some simple examples of symplectic manifolds*][Thurston1976].
-/

public section

open Bundle Function Set
open scoped Manifold ContDiff

/-! ### Fibre inclusions and pull-backs -/

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {proj : M → B} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **Fibre inclusions through two charts.** If `e'` is differentiable with differentiable
inverse and the coordinate change from `e` to `e'` over `b` is differentiable, then the pull-back
of a form along the fibre inclusion of `e` over `b` is the pull-back, along that coordinate
change, of its pull-back along the fibre inclusion of `e'`. -/
theorem mpullback_fiberInclusionMap_eq_mpullback_coordChange {e e' : Trivialization F proj}
    (he' : e'.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) {b : B}
    (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) (hc : MDifferentiable IF IF (e.coordChange e' b))
    (α : TauCeti.RoughForm IM M V k) :
    TauCeti.mpullback IF IM (e.fiberInclusionMap hb) α =
      TauCeti.mpullback IF IF (e.coordChange e' b)
        (TauCeti.mpullback IF IM (e'.fiberInclusionMap hb') α) := by
  funext v
  rw [e.coe_fiberInclusionMap_eq_comp_coordChange e' hb hb']
  exact TauCeti.mpullback_comp_at (hc v) (mdifferentiable_fiberInclusionMap he' hb' _) α

/-- **Charts related by a stabilizing coordinate change.** If the coordinate change from `e` to
`e'` over `b` is a diffeomorphism `φ` that preserves a form `σ` on the fibre, and a form `α` on
the total space pulls back to `σ` along the fibre inclusion of `e'` over `b`, then `α` pulls back
to `σ` along that of `e` too. -/
theorem mpullback_fiberInclusionMap_eq_of_mem_diffeomorphStabilizer [IsManifold IF 1 F]
    {e e' : Trivialization F proj}
    (he' : e'.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) {b : B}
    (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) {σ : TauCeti.SmoothForm IF F V k}
    {φ : F ≃ₘ⟮IF, IF⟯ F} (hφ : φ ∈ TauCeti.SmoothForm.diffeomorphStabilizer σ)
    (hφe : ⇑φ = e.coordChange e' b) {α : TauCeti.RoughForm IM M V k}
    (h : TauCeti.mpullback IF IM (e'.fiberInclusionMap hb') α = σ.val) :
    TauCeti.mpullback IF IM (e.fiberInclusionMap hb) α = σ.val := by
  rw [e.mpullback_fiberInclusionMap_eq_mpullback_coordChange he' hb hb'
    (hφe ▸ φ.mdifferentiable (by simp)), h, ← hφe]
  exact funext (TauCeti.SmoothForm.mem_diffeomorphStabilizer_iff_forall.1 hφ)

/-- **The fibre coordinate is a left inverse of the fibre inclusion.** For a trivialization `e`
that is differentiable with differentiable inverse, pulling a form on `F` back to `M` along the
fibre coordinate `x ↦ (e x).2`, and then to `F` along the fibre inclusion of `e` over `b`, gives
the form back. -/
theorem mpullback_fiberInclusionMap_mpullback_snd {e : Trivialization F proj}
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) {b : B} (hb : b ∈ e.baseSet)
    (α : TauCeti.RoughForm IF F V k) :
    TauCeti.mpullback IF IM (e.fiberInclusionMap hb)
      (TauCeti.mpullback IM IF (fun x ↦ (e x).2) α) = α := by
  funext v
  have hg : MDifferentiableAt IM IF (fun x ↦ (e x).2) (e.fiberInclusionMap hb v) :=
    mdifferentiableAt_snd.comp _ (he.mdifferentiableAt (e.fiberInclusionMap_mem_source hb v))
  rw [← TauCeti.mpullback_comp_at (mdifferentiable_fiberInclusionMap he hb v) hg,
    (e.leftInverse_snd_fiberInclusionMap hb).comp_eq_id, TauCeti.mpullback_id]

/-- **Forms are determined on vertical vectors by their pull-backs to a fibre, at one point.**
For a trivialization `e` that is differentiable with differentiable inverse, two forms on `M`
whose pull-backs along the fibre inclusion of `e` over `proj x` agree at the fibre coordinate of
`x` take the same value at `x` on every tuple of vertical vectors, since the derivative of that
fibre inclusion has the vertical space as range. -/
theorem apply_eq_of_mpullback_fiberInclusionMap_apply_eq {e : Trivialization F proj}
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) {x : M}
    (hx : proj x ∈ e.baseSet) {α β : TauCeti.RoughForm IM M V k}
    (h : TauCeti.mpullback IF IM (e.fiberInclusionMap hx) α (e x).2 =
      TauCeti.mpullback IF IM (e.fiberInclusionMap hx) β (e x).2)
    {u : Fin k → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    α x u = β x u := by
  -- Read `x` as the image of its fibre coordinate under the fibre inclusion; the statement is
  -- generalized over that point, since the tangent vectors depend on it.
  have key : ∀ (y : M) (_ : y = e.fiberInclusionMap hx (e x).2) {u : Fin k → TangentSpace IM y},
      (∀ i, u i ∈ (mfderiv IM IB proj y).ker) → α y u = β y u := by
    rintro y rfl u hu
    have hr := e.range_mfderiv_fiberInclusionMap he hx (e x).2
    choose w hw using fun i ↦ (hr ▸ hu i : u i ∈ LinearMap.range _)
    have hu' : u = fun i ↦ mfderiv IF IM (e.fiberInclusionMap hx) (e x).2 (w i) :=
      funext fun i ↦ (hw i).symm
    rw [hu', ← TauCeti.mpullback_apply, ← TauCeti.mpullback_apply, h]
  exact key x (e.fiberInclusionMap_snd_apply hx).symm hu

/-- **Forms are determined on vertical vectors by their pull-backs to a fibre.** For a
trivialization `e` that is differentiable with differentiable inverse, two forms on `M` with the
same pull-back along the fibre inclusion of `e` over `proj x` take the same value at `x` on every
tuple of vertical vectors, since the derivative of that fibre inclusion has the vertical space as
range. -/
theorem apply_eq_of_mpullback_fiberInclusionMap_eq {e : Trivialization F proj}
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) {x : M}
    (hx : proj x ∈ e.baseSet) {α β : TauCeti.RoughForm IM M V k}
    (h : TauCeti.mpullback IF IM (e.fiberInclusionMap hx) α =
      TauCeti.mpullback IF IM (e.fiberInclusionMap hx) β)
    {u : Fin k → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    α x u = β x u :=
  e.apply_eq_of_mpullback_fiberInclusionMap_apply_eq he hx (congrFun h _) hu

/-- **Semibasic forms vanish on the fibres.** The pull-back to a fibre of a form of positive
degree that is semibasic for `proj` is zero, since `proj` is constant on the fibre. No smoothness
is needed (Tau Ceti's `TauCeti.range_mfderiv_le_ker_mfderiv_of_eventually_eq`). -/
theorem mpullback_fiberInclusionMap_eq_zero_of_isSemibasic (e : Trivialization F proj) {b : B}
    (hb : b ∈ e.baseSet) {α : TauCeti.RoughForm IM M V (k + 1)}
    (hα : TauCeti.RoughForm.IsSemibasic IB proj α) :
    TauCeti.mpullback IF IM (e.fiberInclusionMap hb) α = 0 := by
  funext v
  ext w
  rw [TauCeti.mpullback_apply, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  exact hα.apply_eq_zero _ _ 0 (TauCeti.range_mfderiv_le_ker_mfderiv_of_eventually_eq
    (Filter.Eventually.of_forall (e.proj_fiberInclusionMap hb)) ⟨w 0, rfl⟩)

/-- **Forms from the base vanish on the fibres.** The pull-back to a fibre of the pull-back
`proj^* β` of a form of positive degree on the base is zero, since `proj^* β` is semibasic for
`proj`. No smoothness is needed. -/
theorem mpullback_fiberInclusionMap_mpullback_eq_zero (e : Trivialization F proj) {b : B}
    (hb : b ∈ e.baseSet) (hk : k ≠ 0) (β : TauCeti.RoughForm IB B V k) :
    TauCeti.mpullback IF IM (e.fiberInclusionMap hb) (TauCeti.mpullback IM IB proj β) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact e.mpullback_fiberInclusionMap_eq_zero_of_isSemibasic hb
    (TauCeti.RoughForm.isSemibasic_mpullback IB proj β)

/-- **Smooth forms from the base vanish on the fibres.** The smooth pull-back to a fibre of the
smooth pull-back `proj^* β` of a form of positive degree on the base is zero. -/
@[simp]
theorem smoothForm_mpullback_fiberInclusionMap_mpullback_eq_zero [IsManifold IB 1 B]
    [IsManifold IF 1 F] [IsManifold IM 1 M] (e : Trivialization F proj) {b : B}
    (hb : b ∈ e.baseSet) (hι : ContMDiff IF IM ∞ (e.fiberInclusionMap hb)) (hk : k ≠ 0)
    (hproj : ContMDiff IM IB ∞ proj) (β : TauCeti.SmoothForm IB B V k) :
    TauCeti.SmoothForm.mpullback (e.fiberInclusionMap hb) hι
      (TauCeti.SmoothForm.mpullback proj hproj β) = 0 := by
  apply Subtype.ext
  rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.SmoothForm.coe_mpullback,
    e.mpullback_fiberInclusionMap_mpullback_eq_zero hb hk, ZeroMemClass.coe_zero]

/-- **Vertical exterior derivative from the fibres.** Let `e` be a trivialization of `proj` that
is differentiable, with `C²` inverse, and let `α` be a `C¹` form on `M`. If the pull-back of `α`
to the fibre through `x` is closed, then the exterior derivative of `α` vanishes at `x` on every
tuple of vertical vectors: its pull-back to the fibre is the derivative of the pull-back of `α`. -/
theorem mextDeriv_apply_eq_zero_of_mextDeriv_mpullback [IsManifold IF 2 F] [IsManifold IM 2 M]
    {e : Trivialization F proj} (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF))
    (he' : ContMDiffOn (IB.prod IF) IM 2 e.toOpenPartialHomeomorph.symm e.target)
    {α : TauCeti.RoughForm IM M V k}
    (hα' : TauCeti.IsSmoothBundleForm (I := IM) (F := V) (V := Trivial M V) 1 α) {x : M}
    (hx : proj x ∈ e.baseSet)
    (h : TauCeti.mextDeriv (TauCeti.mpullback IF IM (e.fiberInclusionMap hx) α) = 0)
    {u : Fin (k + 1) → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    TauCeti.mextDeriv α x u = 0 := by
  have h' : TauCeti.mpullback IF IM (e.fiberInclusionMap hx) (TauCeti.mextDeriv α) =
      TauCeti.mpullback IF IM (e.fiberInclusionMap hx) 0 := by
    rw [TauCeti.mpullback_mextDeriv (e.contMDiff_fiberInclusionMap he' hx) hα', h,
      TauCeti.mpullback_zero]
  exact e.apply_eq_of_mpullback_fiberInclusionMap_eq he hx h' hu

/-- **The derivative of a semibasic form on vertical vectors.** Let `e` be a trivialization of
`proj` that is differentiable, with `C²` inverse. The exterior derivative of a `C¹` form of
positive degree that is semibasic for `proj` vanishes at every point over the base set of `e` on
every tuple of vertical vectors: its pull-back to the fibre is the derivative of the pull-back of
the form, which is zero. -/
theorem mextDeriv_apply_eq_zero_of_isSemibasic [IsManifold IF 2 F] [IsManifold IM 2 M]
    {e : Trivialization F proj} (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF))
    (he' : ContMDiffOn (IB.prod IF) IM 2 e.toOpenPartialHomeomorph.symm e.target)
    {α : TauCeti.RoughForm IM M V (k + 1)} (hα : TauCeti.RoughForm.IsSemibasic IB proj α)
    (hα' : TauCeti.IsSmoothBundleForm (I := IM) (F := V) (V := Trivial M V) 1 α) {x : M}
    (hx : proj x ∈ e.baseSet) {u : Fin (k + 1 + 1) → TangentSpace IM x}
    (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) : TauCeti.mextDeriv α x u = 0 :=
  e.mextDeriv_apply_eq_zero_of_mextDeriv_mpullback he he' hα' hx
    (by rw [e.mpullback_fiberInclusionMap_eq_zero_of_isSemibasic hx hα, TauCeti.mextDeriv_zero])
    hu

end Bundle.Trivialization

/-! ### Forms that restrict to a form on the fibre -/

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF 1 F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM 1 M]
  {proj : M → B} {A A' : Atlas F proj} {k : ℕ} {σ : SmoothForm IF F ℝ k} {τ : SmoothForm IM M ℝ k}

/-- A form `τ` on the total space *restricts to* the form `σ` on the model fibre along the atlas
`A` when, for every chart `A.trivAt b` and every point `b'` of its base set, the pull-back of `τ`
along the fibre inclusion `v ↦ (A.trivAt b)⁻¹ (b', v)` is `σ`. -/
def RestrictsTo (A : Atlas F proj) (σ : SmoothForm IF F ℝ k) (τ : SmoothForm IM M ℝ k) : Prop :=
  ∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
    TauCeti.mpullback IF IM ((A.trivAt b).fiberInclusionMap hb') τ.val = σ.val

theorem restrictsTo_iff :
    A.RestrictsTo σ τ ↔ ∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
      TauCeti.mpullback IF IM ((A.trivAt b).fiberInclusionMap hb') τ.val = σ.val :=
  Iff.rfl

/-- **The smooth pull-back to a fibre.** If `τ` restricts to `σ` along a smooth atlas `A`, then
the smooth pull-back of `τ` along the fibre inclusion `v ↦ (A.trivAt b)⁻¹ (b', v)` of every chart
`A.trivAt b`, over every point `b'` of its base set, is `σ`. -/
theorem RestrictsTo.mpullback_fiberInclusionMap_eq (hA : A.IsContMDiff ∞ IB IF IM)
    (hτ : A.RestrictsTo σ τ) {b b' : B} (hb' : b' ∈ (A.trivAt b).baseSet) :
    SmoothForm.mpullback _
      ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') τ = σ :=
  (SmoothForm.mpullback_eq_iff _).2 (restrictsTo_iff.1 hτ b b' hb')

/-- **Forms with the same restriction agree on vertical vectors.** If two forms `τ` and `τ'`
restrict to the same form `σ` along a smooth atlas, then at every point they take the same value
on every tuple of vertical vectors. -/
theorem RestrictsTo.apply_eq (hA : A.IsContMDiff ∞ IB IF IM) (hτ : A.RestrictsTo σ τ)
    {τ' : SmoothForm IM M ℝ k} (hτ' : A.RestrictsTo σ τ') {x : M}
    {u : Fin k → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    τ.val x u = τ'.val x u :=
  (A.trivAt (proj x)).apply_eq_of_mpullback_fiberInclusionMap_eq
    (hA.mdifferentiable_trivAt (by simp) _) (A.mem_baseSet_trivAt (proj x))
    ((restrictsTo_iff.1 hτ _ _ _).trans (restrictsTo_iff.1 hτ' _ _ _).symm) hu

/-- **On vertical vectors, a form is the pull-back of its fibre form by a fibre coordinate, one
chart at a time.** If `τ` pulls back to `σ` along the fibre inclusion of the chart `A.trivAt b` of
a smooth atlas over every point of its base set, then at every point `x` such that `proj x` lies
in that base set, `τ` and the pull-back of `σ` along the fibre coordinate `y ↦ (A.trivAt b y).2`
take the same value on every tuple of vertical vectors. -/
theorem apply_eq_mpullback_snd_trivAt_of_mpullback_fiberInclusionMap_eq
    (hA : A.IsContMDiff ∞ IB IF IM) {b : B}
    (hτ : ∀ b' (hb' : b' ∈ (A.trivAt b).baseSet),
      TauCeti.mpullback IF IM ((A.trivAt b).fiberInclusionMap hb') τ.val = σ.val)
    {x : M} (hx : proj x ∈ (A.trivAt b).baseSet)
    {u : Fin k → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    τ.val x u = TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b y).2) σ.val x u := by
  have he := hA.mdifferentiable_trivAt (by simp) b
  exact (A.trivAt b).apply_eq_of_mpullback_fiberInclusionMap_eq he hx
    ((hτ _ hx).trans ((A.trivAt b).mpullback_fiberInclusionMap_mpullback_snd he hx σ.val).symm) hu

/-- **On vertical vectors, a form is the pull-back of its fibre form by a fibre coordinate.** If
`τ` restricts to `σ` along a smooth atlas, then at every point `x` such that `proj x` lies in the
base set of the chart `A.trivAt b`, `τ` and the pull-back of `σ` along the fibre coordinate
`y ↦ (A.trivAt b y).2` take the same value on every tuple of vertical vectors. -/
theorem RestrictsTo.apply_eq_mpullback_snd_trivAt (hA : A.IsContMDiff ∞ IB IF IM)
    (hτ : A.RestrictsTo σ τ) {b : B} {x : M} (hx : proj x ∈ (A.trivAt b).baseSet)
    {u : Fin k → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    τ.val x u = TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b y).2) σ.val x u :=
  apply_eq_mpullback_snd_trivAt_of_mpullback_fiberInclusionMap_eq hA (restrictsTo_iff.1 hτ b) hx hu

/-- **The wedge with a pulled-back form of top degree, through one chart.** Let the model space
`EB` of the base have dimension at most `q`, and `γ` be a `q`-form on `B`. If `τ` pulls back to `σ`
along the fibre inclusion of the chart `A.trivAt b` of a smooth atlas over every point of its base
set, then at every point `x` such that `proj x` lies in that base set, the wedge `τ ∧ proj^* γ`
agrees with the wedge of the pull-back of `σ` along the fibre coordinate `y ↦ (A.trivAt b y).2`
with `proj^* γ`. -/
theorem wedge_mpullback_apply_eq_of_mpullback_fiberInclusionMap_eq [FiniteDimensional ℝ EB]
    {q : ℕ} (hA : A.IsContMDiff ∞ IB IF IM) (hq : Module.finrank ℝ EB ≤ q) {b : B}
    (hτ : ∀ b' (hb' : b' ∈ (A.trivAt b).baseSet),
      TauCeti.mpullback IF IM ((A.trivAt b).fiberInclusionMap hb') τ.val = σ.val)
    {x : M} (hx : proj x ∈ (A.trivAt b).baseSet) (γ : TauCeti.RoughForm IB B ℝ q) :
    TauCeti.RoughForm.wedge τ.val (TauCeti.mpullback IM IB proj γ) x =
      TauCeti.RoughForm.wedge (TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b y).2) σ.val)
        (TauCeti.mpullback IM IB proj γ) x :=
  TauCeti.RoughForm.IsSemibasicAt.wedge_apply_eq_of_forall_apply_eq_of_finrank_le hq
    (TauCeti.RoughForm.isSemibasicAt_mpullback IB proj γ x)
    fun _ hv ↦ apply_eq_mpullback_snd_trivAt_of_mpullback_fiberInclusionMap_eq hA hτ hx hv

/-- **The wedge with a pulled-back form of top degree, through a chart.** Let the model space
`EB` of the base have dimension at most `q`, and `γ` be a `q`-form on `B`. If `τ` restricts to
`σ` along a smooth atlas, then at every point `x` such that `proj x` lies in the base set of the
chart `A.trivAt b`, the wedge `τ ∧ proj^* γ` agrees with the wedge of the pull-back of `σ` along
the fibre coordinate `y ↦ (A.trivAt b y).2` with `proj^* γ`. -/
theorem RestrictsTo.wedge_mpullback_apply_eq [FiniteDimensional ℝ EB] {q : ℕ}
    (hA : A.IsContMDiff ∞ IB IF IM) (hτ : A.RestrictsTo σ τ) (hq : Module.finrank ℝ EB ≤ q)
    {b : B} {x : M} (hx : proj x ∈ (A.trivAt b).baseSet) (γ : TauCeti.RoughForm IB B ℝ q) :
    TauCeti.RoughForm.wedge τ.val (TauCeti.mpullback IM IB proj γ) x =
      TauCeti.RoughForm.wedge (TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b y).2) σ.val)
        (TauCeti.mpullback IM IB proj γ) x :=
  wedge_mpullback_apply_eq_of_mpullback_fiberInclusionMap_eq hA hq (restrictsTo_iff.1 hτ b) hx γ

/-- **Forms closed on a fibre are closed on vertical vectors.** Let `A` be a smooth atlas and `x`
a point of `M`. If the smooth pull-back of a form `α` along the fibre inclusion of the chart
`A.trivAt (proj x)` over `proj x` is closed, then the exterior derivative of `α` at `x` vanishes
on every tuple of vertical vectors. -/
theorem mextDeriv_apply_eq_zero_of_mem_closedForms [IsManifold IF 2 F] [IsManifold IM 2 M]
    (hA : A.IsContMDiff ∞ IB IF IM) {α : SmoothForm IM M ℝ k} {x : M}
    (hα : SmoothForm.mpullback _ ((A.trivAt (proj x)).contMDiff_fiberInclusionMap
      (hA.contMDiffOn_trivAt_symm _) (A.mem_baseSet_trivAt (proj x))) α ∈ closedForms IF F k)
    {u : Fin (k + 1) → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    TauCeti.mextDeriv α.val x u = 0 :=
  (A.trivAt (proj x)).mextDeriv_apply_eq_zero_of_mextDeriv_mpullback
    (hA.mdifferentiable_trivAt (by simp) _) ((hA.contMDiffOn_trivAt_symm _).of_le (by simp))
    ((isSmoothBundleForm_def 1 _).2 (α.isSmoothForm.of_le (by simp)).contMDiff)
    (A.mem_baseSet_trivAt (proj x))
    (by
      rw [← SmoothForm.coe_mpullback _ ((A.trivAt (proj x)).contMDiff_fiberInclusionMap
        (hA.contMDiffOn_trivAt_symm _) _)]
      exact (mem_closedForms _ _).1 hα) hu

/-- **One-forms closed on a fibre are closed on pairs of vertical vectors.** Let `A` be a smooth
atlas and `x` a point of `M`. If the smooth pull-back of a one-form `α` along the fibre inclusion
of the chart `A.trivAt (proj x)` over `proj x` is closed, then the exterior derivative of `α` at
`x` vanishes on every pair `η₁, η₂` of vertical vectors. This is the case `k = 1` of
`mextDeriv_apply_eq_zero_of_mem_closedForms`, stated for pairs. -/
theorem mextDeriv_apply_pair_eq_zero_of_mem_closedForms [IsManifold IF 2 F] [IsManifold IM 2 M]
    (hA : A.IsContMDiff ∞ IB IF IM) {α : SmoothForm IM M ℝ 1} {x : M}
    (hα : SmoothForm.mpullback _ ((A.trivAt (proj x)).contMDiff_fiberInclusionMap
      (hA.contMDiffOn_trivAt_symm _) (A.mem_baseSet_trivAt (proj x))) α ∈ closedForms IF F 1) :
    ∀ η₁ ∈ (mfderiv IM IB proj x).ker, ∀ η₂ ∈ (mfderiv IM IB proj x).ker,
      TauCeti.mextDeriv α.val x ![η₁, η₂] = 0 :=
  fun _ hη₁ _ hη₂ ↦
    mextDeriv_apply_eq_zero_of_mem_closedForms hA hα (Fin.forall_fin_two.2 ⟨hη₁, hη₂⟩)

/-- **Forms restricting to a closed form are closed on vertical vectors.** If `τ` restricts to a
closed form `σ` along a smooth atlas, then at every point the exterior derivative of `τ` vanishes
on every tuple of vertical vectors: its pull-back to each fibre is the derivative of `σ`. -/
theorem RestrictsTo.mextDeriv_apply_eq_zero [IsManifold IF 2 F] [IsManifold IM 2 M]
    (hA : A.IsContMDiff ∞ IB IF IM) (hτ : A.RestrictsTo σ τ) (hσ : σ.IsClosed) {x : M}
    {u : Fin (k + 1) → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    TauCeti.mextDeriv τ.val x u = 0 :=
  mextDeriv_apply_eq_zero_of_mem_closedForms hA ((hτ.mpullback_fiberInclusionMap_eq hA _).symm ▸
    (mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 hσ)) hu

/-- **The fibre form of a closed form is closed.** If a closed form `τ` restricts to `σ` along a
smooth atlas over a nonempty base, then `σ` is closed: it is the pull-back of `τ` along a smooth
fibre inclusion. Over an empty base every form `σ` satisfies the hypothesis. -/
theorem RestrictsTo.isClosed [IsManifold IF 2 F] [IsManifold IM 2 M] [Nonempty B]
    (hA : A.IsContMDiff ∞ IB IF IM) (hτ : A.RestrictsTo σ τ) (hτc : τ.IsClosed) :
    σ.IsClosed := by
  obtain ⟨b⟩ := ‹Nonempty B›
  rw [← hτ.mpullback_fiberInclusionMap_eq hA (A.mem_baseSet_trivAt b)]
  exact hτc.mpullback _ _

/-- **One chart at each point suffices.** For a smooth atlas whose coordinate changes preserve
`σ`, a form `τ` restricts to `σ` exactly when, for each point `b'` of the base, some chart whose
base set contains `b'` pulls `τ` back to `σ` over `b'`. -/
theorem restrictsTo_iff_forall_exists (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) :
    A.RestrictsTo σ τ ↔ ∀ b', ∃ b, ∃ hb' : b' ∈ (A.trivAt b).baseSet,
      TauCeti.mpullback IF IM ((A.trivAt b).fiberInclusionMap hb') τ.val = σ.val := by
  refine ⟨fun h b' ↦ ⟨b', A.mem_baseSet_trivAt b', h _ _ _⟩, fun h b b' hb' ↦ ?_⟩
  obtain ⟨b₀, hb₀, h₀⟩ := h b'
  obtain ⟨φ, hφ, hφe⟩ := hasStructureGroup_iff.1 hH b b₀ b' hb' hb₀
  exact Trivialization.mpullback_fiberInclusionMap_eq_of_mem_diffeomorphStabilizer
    (hA.mdifferentiable_trivAt (by simp) b₀) hb' hb₀ hφ hφe h₀

omit [IsManifold IM 1 M] in
/-- **Fibre coordinates of charts with stabilizing coordinate changes.** For a smooth atlas whose
coordinate changes preserve `σ`, the pull-back of `σ` along the fibre coordinate
`x ↦ (A.trivAt b₀ x).2` of a chart pulls back to `σ` along the fibre inclusion of every chart over
every point `b'` of the base set of `A.trivAt b₀`. -/
theorem mpullback_fiberInclusionMap_mpullback_snd_trivAt (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) {b₀ b b' : B}
    (hb₀ : b' ∈ (A.trivAt b₀).baseSet) (hb : b' ∈ (A.trivAt b).baseSet) :
    TauCeti.mpullback IF IM ((A.trivAt b).fiberInclusionMap hb)
      (TauCeti.mpullback IM IF (fun x ↦ (A.trivAt b₀ x).2) σ.val) = σ.val := by
  obtain ⟨φ, hφ, hφe⟩ := hasStructureGroup_iff.1 hH b b₀ b' hb hb₀
  have he₀ := hA.mdifferentiable_trivAt (by simp) b₀
  exact Trivialization.mpullback_fiberInclusionMap_eq_of_mem_diffeomorphStabilizer he₀ hb hb₀ hφ
    hφe ((A.trivAt b₀).mpullback_fiberInclusionMap_mpullback_snd he₀ hb₀ σ.val)

omit [IsManifold IM 1 M] in
/-- **Fibre coordinates of two charts agree on vertical vectors.** For a smooth atlas whose
coordinate changes preserve `σ`, the pull-backs of `σ` along the fibre coordinates of two charts
whose base sets contain `proj x` take the same value at `x` on every tuple of vertical vectors. -/
theorem mpullback_snd_trivAt_apply_eq (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) {b₀ b₁ : B} {x : M}
    (h₀ : proj x ∈ (A.trivAt b₀).baseSet) (h₁ : proj x ∈ (A.trivAt b₁).baseSet)
    {u : Fin k → TangentSpace IM x} (hu : ∀ i, u i ∈ (mfderiv IM IB proj x).ker) :
    TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b₀ y).2) σ.val x u =
      TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b₁ y).2) σ.val x u :=
  (A.trivAt (proj x)).apply_eq_of_mpullback_fiberInclusionMap_eq
    (hA.mdifferentiable_trivAt (by simp) _) (A.mem_baseSet_trivAt _)
    ((mpullback_fiberInclusionMap_mpullback_snd_trivAt hA hH h₀ _).trans
      (mpullback_fiberInclusionMap_mpullback_snd_trivAt hA hH h₁ _).symm) hu

/-- **Independence of the atlas.** If `τ` restricts to `σ` along a smooth atlas `A`, then it
does along every atlas `A'` compatible with `A` through the stabilizer of `σ`. -/
theorem RestrictsTo.of_coordChangeMem (hA : A.IsContMDiff ∞ IB IF IM)
    (h : A.CoordChangeMem A' (SmoothForm.diffeomorphStabilizer σ)) (hτ : A.RestrictsTo σ τ) :
    A'.RestrictsTo σ τ := fun b b' hb' ↦ by
  obtain ⟨φ, hφ, hφe⟩ := coordChangeMem_iff.1 h.symm b b' b' hb' (A.mem_baseSet_trivAt b')
  exact Trivialization.mpullback_fiberInclusionMap_eq_of_mem_diffeomorphStabilizer
    (hA.mdifferentiable_trivAt (by simp) b') hb' (A.mem_baseSet_trivAt b') hφ hφe (hτ _ _ _)

/-- **Restricting forms give atlases with structure group the stabilizer.** If a form
restricts to `σ` along a smooth atlas, the coordinate changes of the atlas preserve `σ`: the
atlas has structure group the stabilizer of `σ`; for a symplectic `σ`, a symplectic atlas. -/
theorem RestrictsTo.hasStructureGroup (hA : A.IsContMDiff ∞ IB IF IM) (hτ : A.RestrictsTo σ τ) :
    A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ) := by
  refine hasStructureGroup_iff.2 fun b b' x hb hb' ↦ ?_
  obtain ⟨φ, -, hφe⟩ := hasStructureGroup_iff.1 hA.hasStructureGroup_top b b' x hb hb'
  refine ⟨φ, SmoothForm.mem_diffeomorphStabilizer_iff_forall.2 fun v ↦ ?_, hφe⟩
  rw [hφe, ← hτ b' x hb', ← (A.trivAt b).mpullback_fiberInclusionMap_eq_mpullback_coordChange
      (hA.mdifferentiable_trivAt (by simp) b') hb hb' (hφe ▸ φ.mdifferentiable (by simp)),
    hτ b x hb, hτ b' x hb']

/-! ### Forms glued from the fibre coordinates -/

section GlueForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (A) in
/-- The form on `M` glued from a family of forms `σ i` on the model fibre, one for each index
`i`, by a partition of unity `ρ` of the base: at `x`, the sum over `i` of `ρ i (proj x)` times the
pull-back of `σ i` along the fibre coordinate `y ↦ (A.trivAt i y).2` of the chart `A.trivAt i`.
For a single form `σ`, take the constant family `fun _ ↦ σ`. -/
noncomputable def glueForm (ρ : SmoothPartitionOfUnity B IB B univ)
    (σ : B → TauCeti.RoughForm IF F V k) : TauCeti.RoughForm IM M V k :=
  fun x ↦ ∑ i ∈ ρ.finsupport (proj x),
    ρ i (proj x) • TauCeti.mpullback IM IF (fun y ↦ (A.trivAt i y).2) (σ i) x

omit [IsManifold IF 1 F] [IsManifold IM 1 M] in
theorem glueForm_apply (ρ : SmoothPartitionOfUnity B IB B univ)
    (σ : B → TauCeti.RoughForm IF F V k) (x : M) :
    glueForm A ρ σ x = ∑ i ∈ ρ.finsupport (proj x),
      ρ i (proj x) • TauCeti.mpullback IM IF (fun y ↦ (A.trivAt i y).2) (σ i) x :=
  (rfl)

omit [IsManifold IF 1 F] [IsManifold IM 1 M] in
/-- **The glued form as a gluing of forms on open sets.** For a partition of unity `ρ` of the
base subordinate to the base sets of the charts, the glued form of the `σ i` is the gluing
`ρ.glueForms proj` of the restrictions of the pull-backs of the `σ i` along the fibre coordinates
to the sources of the charts. -/
theorem glueForm_eq_glueForms {ρ : SmoothPartitionOfUnity B IB B univ}
    (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet) (σ : B → TauCeti.RoughForm IF F V k) :
    glueForm A ρ σ = ρ.glueForms proj (fun i ↦ ⟨(A.trivAt i).source, (A.trivAt i).open_source⟩)
      fun i ↦ TauCeti.mpullback IM IM Subtype.val
        (TauCeti.mpullback IM IF (fun y ↦ (A.trivAt i y).2) (σ i)) := by
  funext x
  rw [glueForm_apply, SmoothPartitionOfUnity.glueForms_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [TauCeti.RoughForm.extendByZeroOfOpens_apply_of_mem _
      ((A.trivAt i).mem_source.2 (hρ.mem_of_mem_finsupport hi)),
    TauCeti.mpullback_subtype_val_apply]

/-- **The derivative of the glued form on vertical vectors.** Along a smooth atlas, for a
partition of unity `ρ` of the base subordinate to the base sets of the charts and a family of
smooth real forms `σ i` on the fibre, the exterior derivative of the glued form of the `σ i`
agrees, on tuples of tangent vectors in the kernel of the differential of `proj`, with the glued
form of the `dσ i`. -/
theorem mextDeriv_glueForm_apply_of_mem_ker [IsManifold IF 2 F] [IsManifold IM 2 M]
    (hA : A.IsContMDiff ∞ IB IF IM)
    {ρ : SmoothPartitionOfUnity B IB B univ}
    (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet) (σ : B → SmoothForm IF F ℝ k) (x : M)
    {v : Fin (k + 1) → TangentSpace IM x} (hv : ∀ j, v j ∈ (mfderiv IM IB proj x).ker) :
    TauCeti.mextDeriv (glueForm A ρ fun i ↦ (σ i).val) x v =
      glueForm A ρ (fun i ↦ TauCeti.mextDeriv (σ i).val) x v := by
  have hθ : ∀ i, ∀ y, proj y ∈ (A.trivAt i).baseSet → ContMDiffAt IM
      (IM.prod 𝓘(ℝ, EM [⋀^Fin k]→L[ℝ] ℝ)) ∞ (fun z ↦ TotalSpace.mk' (EM [⋀^Fin k]→L[ℝ] ℝ) z
        (TauCeti.mpullback IM IF (fun y ↦ (A.trivAt i y).2) (σ i).val z)) y := fun i y hy ↦
    ((σ i).contMDiff _).mpullback_form (hA.contMDiffAt_snd_trivAt hy) (by simp)
  rw [glueForm_eq_glueForms hρ, SmoothPartitionOfUnity.mextDeriv_glueForms_apply_of_mem_ker
    (hA.contMDiff_proj.of_le (by simp)) (fun i y hy ↦ (A.trivAt i).mem_source.2 (hρ i hy))
    (fun i ↦ TauCeti.isSmoothForm_mpullback_subtypeVal_of_contMDiffOn fun y hy ↦
      ((hθ i y ((A.trivAt i).mem_source.1 hy)).of_le (by simp)).contMDiffWithinAt) x hv,
    glueForm_apply, ContinuousAlternatingMap.sum_apply]
  calc _ = ∑ i ∈ (ρ.fintsupport (proj x)).attach, ρ i.val (proj x) *
        TauCeti.mpullback IM IF (fun y ↦ (A.trivAt i.val y).2)
          (TauCeti.mextDeriv (σ i.val).val) x v :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi := hρ i.val ((ρ.mem_fintsupport_iff _ i.val).1 i.property)
        rw [← TauCeti.mpullback_subtypeVal_mextDeriv, TauCeti.mpullback_subtype_val_apply,
          TauCeti.mpullback_mextDeriv_at ((hA.contMDiffAt_snd_trivAt hi).of_le (by simp))
            (((σ i.val).contMDiff _).of_le (by simp))]
        -- The two sides differ only in the point `↑⟨x, _⟩`, which is `x` by definition.
        rfl
    _ = ∑ i ∈ ρ.fintsupport (proj x), ρ i (proj x) *
        TauCeti.mpullback IM IF (fun y ↦ (A.trivAt i y).2) (TauCeti.mextDeriv (σ i).val) x v :=
      Finset.sum_attach _ fun i ↦ ρ i (proj x) *
        TauCeti.mpullback IM IF (fun y ↦ (A.trivAt i y).2) (TauCeti.mextDeriv (σ i).val) x v
    _ = _ := by
      refine (Finset.sum_subset (ρ.finsupport_subset_fintsupport _) fun i _ hi ↦ ?_).symm.trans
        (Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul])
      rw [show ρ i (proj x) = 0 by simpa [ρ.mem_finsupport] using hi, zero_mul]

/-- **The glued form is smooth.** Along a smooth atlas, for a partition of unity of the base
subordinate to the base sets of the charts, the form glued from a family of smooth forms on the
fibre is smooth. -/
theorem isSmoothForm_glueForm (hA : A.IsContMDiff ∞ IB IF IM)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    (σ : B → SmoothForm IF F V k) : TauCeti.IsSmoothForm IM ∞ (glueForm A ρ fun i ↦ (σ i).val) :=
  SmoothPartitionOfUnity.isSmoothForm_sum_finsupport_smul A.continuous_proj fun i ↦
    hρ.isSmoothForm_fun_smul_mpullback (A.trivAt i).open_baseSet hA.contMDiff_proj
      (fun _ hx ↦ hA.contMDiffAt_snd_trivAt hx) le_rfl (by simp) (σ i).isSmoothForm

section Pullback

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X]

omit [IsManifold IF 1 F] [IsManifold IM 1 M] in
/-- **The pull-back of the glued form along a map.** Along a `C^n` atlas with `n ≠ 0`, for a
partition of unity `ρ` of the base subordinate to the base sets of the charts and a map
`Φ : X → M` differentiable at `p`, the pull-back of the glued form of the `σ i` along `Φ` at `p`
is the sum over `i` of `ρ i (proj (Φ p))` times the pull-back of `σ i` at `p` along
`q ↦ (A.trivAt i (Φ q)).2`. -/
theorem mpullback_glueForm_apply {n : WithTop ℕ∞} (hA : A.IsContMDiff n IB IF IM) (hn : n ≠ 0)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    (σ : B → TauCeti.RoughForm IF F V k) {Φ : X → M} {p : X} (hΦ : MDifferentiableAt IX IM Φ p) :
    TauCeti.mpullback IX IM Φ (glueForm A ρ σ) p =
      ∑ i ∈ ρ.finsupport (proj (Φ p)),
        ρ i (proj (Φ p)) • TauCeti.mpullback IX IF (fun q ↦ (A.trivAt i (Φ q)).2) (σ i) p := by
  rw [funext (glueForm_apply ρ σ), TauCeti.mpullback_sum_smul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← TauCeti.mpullback_comp_at hΦ
    ((hA.contMDiffAt_snd_trivAt (hρ.mem_of_mem_finsupport hi)).mdifferentiableAt hn)]
  -- The composite `(fun y ↦ (A.trivAt i y).2) ∘ Φ` is the map on the right by `Function.comp`.
  rfl

omit [IsManifold IF 1 F] [IsManifold IM 1 M] in
/-- **The pull-back of the glued form along a map, in a chart.** Under the hypotheses of
`mpullback_glueForm_apply`, if moreover `Φ p` lies in the source of the chart `A.trivAt b`, the
pull-back of the glued form of the `σ i` along `Φ` at `p` is the sum over `i` of
`ρ i (proj (Φ p))` times the pull-back of `σ i` at `p` along
`q ↦ g_i (proj (Φ q)) (A.trivAt b (Φ q)).2`, where `g_i` is the coordinate change from
`A.trivAt b` to `A.trivAt i`. -/
theorem mpullback_glueForm_apply_eq_sum_coordChange {n : WithTop ℕ∞}
    (hA : A.IsContMDiff n IB IF IM) (hn : n ≠ 0) {ρ : SmoothPartitionOfUnity B IB B univ}
    (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet) (σ : B → TauCeti.RoughForm IF F V k)
    {Φ : X → M} {p : X} (hΦ : MDifferentiableAt IX IM Φ p) {b : B}
    (hp : Φ p ∈ (A.trivAt b).source) :
    TauCeti.mpullback IX IM Φ (glueForm A ρ σ) p =
      ∑ i ∈ ρ.finsupport (proj (Φ p)), ρ i (proj (Φ p)) • TauCeti.mpullback IX IF
        (fun q ↦ (A.trivAt b).coordChange (A.trivAt i) (proj (Φ q)) (A.trivAt b (Φ q)).2)
        (σ i) p := by
  rw [mpullback_glueForm_apply hA hn hρ σ hΦ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Near `p`, `Φ q` stays in the source of `A.trivAt b`, where the coordinate change from
  -- `A.trivAt b` to `A.trivAt i` carries the fibre coordinate of the one to that of the other.
  have hev : (fun q ↦ (A.trivAt i (Φ q)).2) =ᶠ[nhds p]
      fun q ↦ (A.trivAt b).coordChange (A.trivAt i) (proj (Φ q)) (A.trivAt b (Φ q)).2 :=
    Filter.eventually_of_mem (hΦ.continuousAt.preimage_mem_nhds
      ((A.trivAt b).open_source.mem_nhds hp)) fun q hq ↦
        ((A.trivAt b).coordChange_apply_snd (A.trivAt i) ((A.trivAt b).mem_source.1 hq)).symm
  rw [hev.mpullback_eq]

omit [IsManifold IM 1 M] in
/-- **The pull-back of the glued form of one form, with locally constant coordinate changes.**
Along a `C^n` atlas with `n ≠ 0` whose coordinate changes preserve `σ` and are locally constant
in the base point, for a partition of unity `ρ` of the base subordinate to the base sets of the
charts and a map `Φ : X → M` differentiable at `p` with `Φ p` in the source of `A.trivAt b`, the
pull-back along `Φ` at `p` of the glued form of the constant family `σ` is the pull-back of `σ`
at `p` along `q ↦ (A.trivAt b (Φ q)).2`. -/
theorem mpullback_glueForm_apply_eq_mpullback_snd_trivAt {n : WithTop ℕ∞}
    (hA : A.IsContMDiff n IB IF IM) (hn : n ≠ 0) {σ : SmoothForm IF F V k}
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hloc : ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A.trivAt b').baseSet →
      (fun y ↦ (A.trivAt b).coordChange (A.trivAt b') y) =ᶠ[nhds x]
        fun _ ↦ (A.trivAt b).coordChange (A.trivAt b') x)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    {Φ : X → M} {p : X} (hΦ : MDifferentiableAt IX IM Φ p) {b : B}
    (hp : Φ p ∈ (A.trivAt b).source) :
    TauCeti.mpullback IX IM Φ (glueForm A ρ fun _ ↦ σ.val) p =
      TauCeti.mpullback IX IF (fun q ↦ (A.trivAt b (Φ q)).2) σ.val p := by
  have hb := (A.trivAt b).mem_source.1 hp
  have hg : MDifferentiableAt IX IF (fun q ↦ (A.trivAt b (Φ q)).2) p :=
    ((hA.contMDiffAt_snd_trivAt hb).mdifferentiableAt hn).comp p hΦ
  -- Near `p`, the coordinate change to each chart `A.trivAt i` that the sum sees is one
  -- diffeomorphism `φ` of the fibre that preserves `σ`.
  have hterm : ∀ i ∈ ρ.finsupport (proj (Φ p)), TauCeti.mpullback (F := V) IX IF
      (fun q ↦ (A.trivAt b).coordChange (A.trivAt i) (proj (Φ q)) (A.trivAt b (Φ q)).2) σ.val p =
        TauCeti.mpullback (F := V) IX IF (fun q ↦ (A.trivAt b (Φ q)).2) σ.val p := fun i hi ↦ by
    have hi := hρ.mem_of_mem_finsupport hi
    obtain ⟨φ, hφH, hφ⟩ := hasStructureGroup_iff.1 hH b i _ hb hi
    have hev : (fun q ↦ (A.trivAt b).coordChange (A.trivAt i) (proj (Φ q)) (A.trivAt b (Φ q)).2)
        =ᶠ[nhds p] φ ∘ fun q ↦ (A.trivAt b (Φ q)).2 :=
      ((A.continuous_proj.continuousAt.comp hΦ.continuousAt).tendsto.eventually
        (hloc b i _ hb hi)).mono fun q hq ↦ by rw [comp_apply, hφ]; exact congrFun hq _
    -- The `show` fixes the coefficient space `V`, which `rw` cannot infer from the coercion.
    rw [hev.mpullback_eq,
      TauCeti.mpullback_comp_at hg (φ.mdifferentiable (by simp) _),
      show TauCeti.mpullback (F := V) IF IF φ σ.val = σ.val from
        funext (SmoothForm.mem_diffeomorphStabilizer_iff_forall.1 hφH)]
  rw [mpullback_glueForm_apply_eq_sum_coordChange hA hn hρ _ hΦ hp,
    Finset.sum_congr rfl fun i hi ↦ by rw [hterm i hi], ← Finset.sum_smul,
    ρ.sum_finsupport _ (mem_univ _), one_smul]

end Pullback

omit [IsManifold IM 1 M] in
/-- **The glued form of one form, with locally constant coordinate changes.** Along a `C^n` atlas
with `n ≠ 0` whose coordinate changes preserve `σ` and are locally constant in the base point,
for a partition of unity `ρ` of the base subordinate to the base sets of the charts, the glued
form of the constant family `σ` is, on the source of each chart `A.trivAt b`, the pull-back of
`σ` along the fibre coordinate `y ↦ (A.trivAt b y).2`. -/
theorem glueForm_apply_eq_mpullback_snd_trivAt {n : WithTop ℕ∞}
    (hA : A.IsContMDiff n IB IF IM) (hn : n ≠ 0) {σ : SmoothForm IF F V k}
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hloc : ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A.trivAt b').baseSet →
      (fun y ↦ (A.trivAt b).coordChange (A.trivAt b') y) =ᶠ[nhds x]
        fun _ ↦ (A.trivAt b).coordChange (A.trivAt b') x)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    {b : B} {x : M} (hx : x ∈ (A.trivAt b).source) :
    glueForm A ρ (fun _ ↦ σ.val) x = TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b y).2) σ.val x :=
  by simpa only [TauCeti.mpullback_id, id_eq] using
    mpullback_glueForm_apply_eq_mpullback_snd_trivAt (IX := IM) hA hn hH hloc hρ
      (Φ := id) mdifferentiableAt_id hx

omit [IsManifold IM 1 M] in
/-- **The glued form of a closed form is closed.** Along a smooth atlas whose coordinate changes
preserve a closed form `σ` and are locally constant in the base point, for a partition of unity
of the base subordinate to the base sets of the charts, the glued form of the constant family `σ`
has exterior derivative zero. -/
theorem mextDeriv_glueForm_eq_zero [IsManifold IF 2 F] [IsManifold IM 2 M]
    (hA : A.IsContMDiff ∞ IB IF IM) {σ : SmoothForm IF F V k}
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hloc : ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A.trivAt b').baseSet →
      (fun y ↦ (A.trivAt b).coordChange (A.trivAt b') y) =ᶠ[nhds x]
        fun _ ↦ (A.trivAt b).coordChange (A.trivAt b') x)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    (hσ : σ.IsClosed) :
    TauCeti.mextDeriv (glueForm A ρ (fun _ ↦ σ.val) : TauCeti.RoughForm IM M V k) = 0 := by
  funext x
  have hb := A.mem_baseSet_trivAt (proj x)
  rw [TauCeti.mextDeriv_congr_of_eventuallyEq (Filter.eventually_of_mem
      ((A.trivAt (proj x)).open_source.mem_nhds ((A.trivAt _).mem_source.2 hb))
      fun y hy ↦ glueForm_apply_eq_mpullback_snd_trivAt hA (by simp) hH hloc hρ hy),
    ← TauCeti.mpullback_mextDeriv_at ((hA.contMDiffAt_snd_trivAt hb).of_le (by simp))
      ((σ.contMDiff _).of_le (by simp)), (SmoothForm.isClosed_def _).1 hσ,
    TauCeti.mpullback_zero]

omit [IsManifold IM 1 M] in
/-- **The glued form of a form of square zero has square zero.** Along a `C^n` atlas with
`n ≠ 0` whose coordinate changes preserve `σ` and are locally constant in the base point, for a
partition of unity of the base subordinate to the base sets of the charts, if `σ ∧ σ = 0` then the
glued form of the constant family `σ` wedged with itself is zero. -/
theorem wedge_glueForm_self_eq_zero {n : WithTop ℕ∞}
    (hA : A.IsContMDiff n IB IF IM) (hn : n ≠ 0)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hloc : ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A.trivAt b').baseSet →
      (fun y ↦ (A.trivAt b).coordChange (A.trivAt b') y) =ᶠ[nhds x]
        fun _ ↦ (A.trivAt b).coordChange (A.trivAt b') x)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    (hσ : RoughForm.wedge σ.val σ.val = 0) :
    RoughForm.wedge (glueForm A ρ (fun _ ↦ σ.val) : TauCeti.RoughForm IM M ℝ k)
      (glueForm A ρ fun _ ↦ σ.val) = 0 := by
  funext x
  -- The wedge of a form with itself at `x` depends only on the value of the form at `x`.
  have hx : ∀ φ ψ : TauCeti.RoughForm IM M ℝ k, φ x = ψ x → φ.wedge φ x = ψ.wedge ψ x :=
    fun φ ψ h ↦ by
      rw [RoughForm.wedge_def, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
        RoughForm.wedgeWith_apply', h]
  rw [hx _ _ (glueForm_apply_eq_mpullback_snd_trivAt hA hn hH hloc hρ
      ((A.trivAt (proj x)).mem_source.2 (A.mem_baseSet_trivAt _))),
    ← TauCeti.mpullback_wedge, hσ, TauCeti.mpullback_zero]

omit [IsManifold IF 1 F] [IsManifold IM 1 M] in
/-- **The glued form on a fibre.** Along a smooth atlas, for a partition of unity `ρ` of the base
subordinate to the base sets of the charts, the pull-back of the glued form along the fibre
inclusion of `A.trivAt b` over `b'` is the sum over `i` of `ρ i b'` times the pull-back of
`σ i` along the coordinate change from `A.trivAt b` to `A.trivAt i` over `b'`. -/
theorem mpullback_fiberInclusionMap_glueForm (hA : A.IsContMDiff ∞ IB IF IM)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    (σ : B → TauCeti.RoughForm IF F V k) {b b' : B} (hb' : b' ∈ (A.trivAt b).baseSet) :
    TauCeti.mpullback IF IM ((A.trivAt b).fiberInclusionMap hb') (glueForm A ρ σ) =
      ∑ i ∈ ρ.finsupport b',
        ρ i b' • TauCeti.mpullback IF IF ((A.trivAt b).coordChange (A.trivAt i) b') (σ i) := by
  funext v
  rw [mpullback_glueForm_apply_eq_sum_coordChange hA (by simp) hρ σ
    ((A.trivAt b).mdifferentiable_fiberInclusionMap (hA.mdifferentiable_trivAt (by simp) b) hb' v)
    ((A.trivAt b).fiberInclusionMap_mem_source hb' v), Finset.sum_apply]
  simp only [(A.trivAt b).proj_fiberInclusionMap hb', (A.trivAt b).apply_fiberInclusionMap hb',
    Pi.smul_apply]

/-- **Weighted sums of fibre coordinates restrict to `σ`.** Along a smooth atlas whose coordinate
changes preserve `σ`, let `ρ` be a partition of unity of the base subordinate to the base sets of
the charts. A form that at each `x`, on every tuple of vertical vectors, is the sum over `c` of
`ρ c (proj x)` times the pull-back of `σ` along the fibre coordinate `y ↦ (A.trivAt c y).2`
restricts to `σ`. Only the values on vertical vectors matter, as they are all that the fibre
inclusions see. -/
theorem restrictsTo_of_apply_eq_sum (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun c ↦ (A.trivAt c).baseSet)
    (hτ : ∀ (x : M) {u : Fin k → TangentSpace IM x},
      (∀ i, u i ∈ (mfderiv IM IB proj x).ker) → τ.val x u = ∑ c ∈ ρ.fintsupport (proj x),
        ρ c (proj x) * TauCeti.mpullback IM IF (fun y ↦ (A.trivAt c y).2) σ.val x u) :
    A.RestrictsTo σ τ := by
  refine restrictsTo_iff.2 fun b b' hb' ↦ funext fun v ↦ ?_
  ext w
  set j := (A.trivAt b).fiberInclusionMap hb'
  have hp : proj (j v) = b' := (A.trivAt b).proj_fiberInclusionMap hb' v
  have hu : ∀ i, mfderiv IF IM j v (w i) ∈ (mfderiv IM IB proj (j v)).ker := fun i ↦
    TauCeti.range_mfderiv_le_ker_mfderiv_of_eventually_eq
      (Filter.Eventually.of_forall ((A.trivAt b).proj_fiberInclusionMap hb')) ⟨w i, rfl⟩
  -- Each term pulls back to `σ` along `j`, and the weights sum to one.
  have hterm : ∀ c ∈ ρ.fintsupport b', ρ c b' * TauCeti.mpullback IM IF
      (fun y ↦ (A.trivAt c y).2) σ.val (j v) (fun i ↦ mfderiv IF IM j v (w i)) =
        ρ c b' * σ.val v w := fun c hc ↦ by
    rw [← TauCeti.mpullback_apply, mpullback_fiberInclusionMap_mpullback_snd_trivAt hA hH
      (hρ c ((ρ.mem_fintsupport_iff b' c).1 hc)) hb']
  rw [TauCeti.mpullback_apply, hτ _ hu, hp, Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    ρ.sum_finsupport' _ (mem_univ b') (ρ.finsupport_subset_fintsupport _), one_mul]

/-- **The glued form restricts to `σ`.** Along a smooth atlas whose coordinate changes preserve
`σ`, for a partition of unity of the base subordinate to the base sets of the charts, a form
whose values are those of the glued form of the constant family `σ` restricts to `σ`. -/
theorem restrictsTo_glueForm (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    (hτ : τ.val = glueForm A ρ fun _ ↦ σ.val) : A.RestrictsTo σ τ :=
  restrictsTo_of_apply_eq_sum hA hH hρ fun x u _ ↦ by
    rw [hτ, glueForm_apply, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_subset (ρ.finsupport_subset_fintsupport _) (fun c _ hc ↦ ?_)
      |>.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
    · rw [ρ.mem_finsupport, mem_support, not_not] at hc
      simp [hc]
    · simp

end GlueForm

/-! ### The form that descends from a fibre form -/

section DescendForm

omit [IsManifold IF 1 F] [IsManifold IM 1 M] in
variable (IB) in
/-- Over a Hausdorff, σ-compact, smooth base modelled on a finite-dimensional space, there is a
smooth partition of unity of the base subordinate to the base sets of the charts of an atlas. -/
theorem exists_isSubordinate_baseSet_trivAt [FiniteDimensional ℝ EB] [T2Space B]
    [SigmaCompactSpace B] [IsManifold IB ∞ B] (A : Atlas F proj) :
    ∃ ρ : SmoothPartitionOfUnity B IB B univ, ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet :=
  SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ _
    (fun i ↦ (A.trivAt i).open_baseSet) A.iUnion_baseSet_trivAt.ge

variable [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] [IsManifold IB ∞ B]

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : SmoothForm IF F V k}

/-- **The descended form.** Along a smooth atlas whose coordinate changes preserve the form `σ`
on the fibre and are locally constant in the base point, the pull-backs of `σ` along the fibre
coordinates of the charts agree where the charts overlap, and form one smooth form on `M`. Its
value at `x` is that of the pull-back of `σ` along the fibre coordinate of the chart
`A.trivAt (proj x)`, so that it involves no choice; every chart reads it in the same way on its
source (`descendForm_apply_eq_mpullback_snd_trivAt`). -/
noncomputable def descendForm (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hloc : ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A.trivAt b').baseSet →
      (fun y ↦ (A.trivAt b).coordChange (A.trivAt b') y) =ᶠ[nhds x]
        fun _ ↦ (A.trivAt b).coordChange (A.trivAt b') x) :
    SmoothForm IM M V k :=
  ⟨fun x ↦ TauCeti.mpullback IM IF (fun y ↦ (A.trivAt (proj x) y).2) σ.val x, by
    obtain ⟨ρ, hρ⟩ := A.exists_isSubordinate_baseSet_trivAt IB
    have h := isSmoothForm_glueForm hA hρ fun _ ↦ σ
    rw [show (glueForm A ρ fun _ ↦ σ.val) = _ from funext fun x ↦
      glueForm_apply_eq_mpullback_snd_trivAt hA (by simp) hH hloc hρ
        ((A.trivAt (proj x)).mem_source.2 (A.mem_baseSet_trivAt _))] at h
    exact h.mem_smoothBundleForms⟩

variable {hA : A.IsContMDiff ∞ IB IF IM}
  {hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)}
  {hloc : ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A.trivAt b').baseSet →
    (fun y ↦ (A.trivAt b).coordChange (A.trivAt b') y) =ᶠ[nhds x]
      fun _ ↦ (A.trivAt b).coordChange (A.trivAt b') x}

theorem descendForm_def :
    (descendForm hA hH hloc).val =
      fun x ↦ TauCeti.mpullback IM IF (fun y ↦ (A.trivAt (proj x) y).2) σ.val x :=
  (rfl)

/-- The descended form is the form glued from the constant family `σ` by any partition of unity
of the base subordinate to the base sets of the charts. -/
theorem descendForm_val_eq_glueForm {ρ : SmoothPartitionOfUnity B IB B univ}
    (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet) :
    (descendForm hA hH hloc).val = glueForm A ρ fun _ ↦ σ.val := by
  funext x
  rw [descendForm_def, glueForm_apply_eq_mpullback_snd_trivAt hA (by simp) hH hloc hρ
    ((A.trivAt (proj x)).mem_source.2 (A.mem_baseSet_trivAt _))]

/-- **Every chart reads the descended form as `σ`.** On the source of each chart `A.trivAt b`,
the descended form is the pull-back of `σ` along the fibre coordinate `y ↦ (A.trivAt b y).2`. -/
theorem descendForm_apply_eq_mpullback_snd_trivAt {b : B} {x : M}
    (hx : x ∈ (A.trivAt b).source) :
    (descendForm hA hH hloc).val x =
      TauCeti.mpullback IM IF (fun y ↦ (A.trivAt b y).2) σ.val x := by
  obtain ⟨ρ, hρ⟩ := A.exists_isSubordinate_baseSet_trivAt IB
  rw [descendForm_val_eq_glueForm hρ]
  exact glueForm_apply_eq_mpullback_snd_trivAt hA (by simp) hH hloc hρ hx

/-- **The descended form after a pull-back, in a chart.** For a map `Φ : X → M` differentiable at
`p`, with `Φ p` in the source of the chart `A.trivAt b`, the pull-back of the descended form
along `Φ` at `p` is the pull-back of `σ` at `p` along `q ↦ (A.trivAt b (Φ q)).2`. -/
theorem mpullback_descendForm_apply_eq_mpullback_snd_trivAt {EX : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {Φ : X → M} {p : X}
    (hΦ : MDifferentiableAt IX IM Φ p) {b : B} (hp : Φ p ∈ (A.trivAt b).source) :
    TauCeti.mpullback IX IM Φ (descendForm hA hH hloc).val p =
      TauCeti.mpullback (F := V) IX IF (fun q ↦ (A.trivAt b (Φ q)).2) σ.val p := by
  obtain ⟨ρ, hρ⟩ := A.exists_isSubordinate_baseSet_trivAt IB
  rw [descendForm_val_eq_glueForm hρ]
  exact mpullback_glueForm_apply_eq_mpullback_snd_trivAt hA (by simp) hH hloc hρ hΦ hp

/-- **The descended form of a closed form is closed.** -/
theorem isClosed_descendForm [IsManifold IF 2 F] [IsManifold IM 2 M] (hσ : σ.IsClosed) :
    (descendForm hA hH hloc).IsClosed := by
  obtain ⟨ρ, hρ⟩ := A.exists_isSubordinate_baseSet_trivAt IB
  rw [SmoothForm.isClosed_def, descendForm_val_eq_glueForm hρ]
  exact mextDeriv_glueForm_eq_zero hA hH hloc hρ hσ

end General

variable {hA : A.IsContMDiff ∞ IB IF IM}
  {hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)}
  {hloc : ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A.trivAt b').baseSet →
    (fun y ↦ (A.trivAt b).coordChange (A.trivAt b') y) =ᶠ[nhds x]
      fun _ ↦ (A.trivAt b).coordChange (A.trivAt b') x}

/-- **The descended form of a form of square zero has square zero.** If `σ ∧ σ = 0`, then the
descended form wedged with itself is zero. -/
theorem wedge_descendForm_self (hσ : RoughForm.wedge σ.val σ.val = 0) :
    RoughForm.wedge (descendForm hA hH hloc).val (descendForm hA hH hloc).val = 0 := by
  obtain ⟨ρ, hρ⟩ := A.exists_isSubordinate_baseSet_trivAt IB
  rw [descendForm_val_eq_glueForm hρ]
  exact wedge_glueForm_self_eq_zero hA (by simp) hH hloc hρ hσ

/-- **The descended form restricts to `σ`.** Its pull-back along the fibre inclusion of every
chart over every point of its base set is `σ`. -/
theorem restrictsTo_descendForm : A.RestrictsTo σ (descendForm hA hH hloc) := by
  obtain ⟨ρ, hρ⟩ := A.exists_isSubordinate_baseSet_trivAt IB
  exact restrictsTo_glueForm hA hH hρ (descendForm_val_eq_glueForm hρ)

end DescendForm

/-! ### The affine structure -/

/-- **Adding a form.** If `τ` restricts to `σ`, then `τ + β` does exactly when `β` pulls back to
zero along every fibre inclusion of the atlas. -/
theorem restrictsTo_add_iff (hτ : A.RestrictsTo σ τ) (β : SmoothForm IM M ℝ k) :
    A.RestrictsTo σ (τ + β) ↔ ∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
      TauCeti.mpullback IF IM ((A.trivAt b).fiberInclusionMap hb') β.val = 0 := by
  refine forall₃_congr fun b b' hb' ↦ ?_
  rw [Submodule.coe_add, TauCeti.mpullback_add, hτ b b' hb', add_eq_left]

/-- A two-form that agrees with `τ₂` on every pair whose second vector is vertical restricts to
`σ` along `A` when `τ₂` does: the two differ by a semibasic form, which vanishes on the
fibres. -/
theorem RestrictsTo.of_apply_eq {σ : SmoothForm IF F ℝ 2} {τ₁ τ₂ : SmoothForm IM M ℝ 2}
    (hτ₂ : A.RestrictsTo σ τ₂)
    (h : ∀ (x : M) (u v : TangentSpace IM x), mfderiv IM IB proj x v = 0 →
      τ₁.val x ![u, v] = τ₂.val x ![u, v]) :
    A.RestrictsTo σ τ₁ := by
  rw [← add_sub_cancel τ₂ τ₁]
  exact (restrictsTo_add_iff hτ₂ _).2 fun b _ hb' ↦
    (A.trivAt b).mpullback_fiberInclusionMap_eq_zero_of_isSemibasic hb'
      (SmoothForm.isSemibasic_sub_of_apply_eq h)

/-- **Thurston's forms.** If `τ` restricts to `σ`, `k ≠ 0` and `proj` is smooth, then
`τ + K proj^* β` restricts to `σ` for every form `β` of degree `k` on the base and every real
`K`. -/
theorem RestrictsTo.add_mpullback [IsManifold IB 1 B] (hτ : A.RestrictsTo σ τ) (hk : k ≠ 0)
    (hproj : ContMDiff IM IB ∞ proj) (β : SmoothForm IB B ℝ k) (K : ℝ) :
    A.RestrictsTo σ (τ + K • SmoothForm.mpullback proj hproj β) := by
  refine (restrictsTo_add_iff hτ _).2 fun b b' hb' ↦ ?_
  rw [Submodule.coe_smul, SmoothForm.coe_mpullback, TauCeti.mpullback_smul,
    (A.trivAt b).mpullback_fiberInclusionMap_mpullback_eq_zero hb' hk, smul_zero]

/-- **Adding a wedge with a form from the base.** If `τ` restricts to `σ`, `p ≠ 0` and `proj` is
smooth, then `τ + proj^* b ∧ α` restricts to `σ` for every form `b` of degree `p` on the base and
every form `α` of degree `q` on `M`: the pull-back of `proj^* b` to each fibre is zero. -/
theorem RestrictsTo.add_wedge_mpullback [IsManifold IB 1 B] {p q : ℕ}
    {σ : SmoothForm IF F ℝ (p + q)} {τ : SmoothForm IM M ℝ (p + q)} (hτ : A.RestrictsTo σ τ)
    (hp : p ≠ 0) (hproj : ContMDiff IM IB ∞ proj) (b : SmoothForm IB B ℝ p)
    (α : SmoothForm IM M ℝ q) :
    A.RestrictsTo σ (τ + SmoothForm.wedge (SmoothForm.mpullback proj hproj b) α) := by
  refine (restrictsTo_add_iff hτ _).2 fun b₀ b' hb' ↦ ?_
  rw [SmoothForm.coe_wedge, TauCeti.mpullback_wedge, SmoothForm.coe_mpullback,
    (A.trivAt b₀).mpullback_fiberInclusionMap_mpullback_eq_zero hb' hp, RoughForm.wedge_zero_left]

/-- **Adding a sum of wedges with forms from the base.** If `τ` restricts to `σ`, `p ≠ 0` and
`proj` is smooth, then `τ + ∑ k ∈ s, proj^* (b k) ∧ α k` restricts to `σ` for every finite family
of forms `b k` of degree `p` on the base and `α k` of degree `q` on `M`. -/
theorem RestrictsTo.add_sum_wedge_mpullback [IsManifold IB 1 B] {p q : ℕ}
    {σ : SmoothForm IF F ℝ (p + q)} {τ : SmoothForm IM M ℝ (p + q)} (hτ : A.RestrictsTo σ τ)
    (hp : p ≠ 0) (hproj : ContMDiff IM IB ∞ proj) {ι : Type*} (s : Finset ι)
    (b : ι → SmoothForm IB B ℝ p) (α : ι → SmoothForm IM M ℝ q) :
    A.RestrictsTo σ
      (τ + ∑ k ∈ s, SmoothForm.wedge (SmoothForm.mpullback proj hproj (b k)) (α k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hτ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← add_assoc, add_right_comm]
    exact ih.add_wedge_mpullback hp hproj (b a) (α a)

/-- **Convexity.** The forms that restrict to `σ` along an atlas form a convex set. -/
theorem convex_setOfPred_restrictsTo (A : Atlas F proj) (σ : SmoothForm IF F ℝ k) :
    Convex ℝ {τ : SmoothForm IM M ℝ k | A.RestrictsTo σ τ} := by
  intro τ₁ hτ₁ τ₂ hτ₂ a c _ _ hac b b' hb'
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, TauCeti.mpullback_add,
    TauCeti.mpullback_smul, TauCeti.mpullback_smul, hτ₁ b b' hb', hτ₂ b b' hb', ← add_smul, hac,
    one_smul]

end TauCeti.MapFiber.Atlas

end
