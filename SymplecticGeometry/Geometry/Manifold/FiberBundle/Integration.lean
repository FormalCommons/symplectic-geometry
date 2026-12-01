/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.FiberBundle.MapFiber
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.RestrictsTo
import Mathlib.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Geometry.Manifold.Orientation.Preserving
import SymplecticGeometry.Topology.FiberBundle.Trivialization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Topology.Maps.Proper.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Prod
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Topology.PartitionOfUnity.Basic

/-!
# Integrals over the total space of a trivialization

Let `e` be a trivialization of a map `proj : M → B` with model fibre `F`, and let `φ : U → B` be a
map whose range lies in the base set of `e`. This file studies the map
`Φ : U × F → M`, `Φ (u, y) = e⁻¹ (φ u, y)`, which reads the part of `M` over the range of `φ`
through `φ` and `e`. Applied to a chart `e = A.trivAt b` of a smooth atlas `A` of `proj`
(`TauCeti.MapFiber.Atlas.IsContMDiff`), whose inverse is smooth on its target by
`TauCeti.MapFiber.Atlas.IsContMDiff.contMDiffOn_trivAt_symm`, it computes integrals of top forms
over `M` supported over the range of `φ` as integrals over `U × F`.

The file also names the integral of a form on `M` along one fibre inclusion
`v ↦ (A.trivAt x)⁻¹ (b, v)` of a smooth atlas `A`, over the model fibre with a given orientation,
and the predicates saying that these integrals take a given value `c` over the base set of one
chart, or the value `1` over the base sets of all charts.

Finally, for a `2`-form `η` on `M` that pulls back to a fixed `2`-form `σ` along every fibre
inclusion of one chart, over a surface `B`, it computes `∫_M η ∧ proj^* β = (∫_F σ) (∫_B β)` for
a `2`-form `β` with compact support in the base set of that chart. Neither form need be closed.
Over a compact surface, the same formula then holds for every `2`-form `β` when `η` restricts to
`σ` on the fibres of every chart.

## Main definitions

* `TauCeti.MapFiber.Atlas.IsContMDiff.fiberInclusionIntegral hA o hb α`: the integral over the
  model fibre `F`, oriented by `o`, of the pull-back of `α` along the fibre inclusion of the chart
  of `A` at `x` at a point `b` of its base set.
* `TauCeti.MapFiber.Atlas.IsContMDiff.HasFiberIntegralAt hA o x c α`: `α` has integral `c` along
  the fibre inclusion of the chart of `A` at `x` over every point of its base set.
* `TauCeti.MapFiber.Atlas.IsContMDiff.HasFiberIntegralOne hA o α`: `α` has integral `1` along
  every fibre inclusion of every chart of `A`.

## Main results

* `Bundle.Trivialization.isOrientationPreservingAt_symm_comp_prodMap`: if `φ` preserves
  orientation from `oU` to `oB`, `e` preserves orientation from `oM` to `oB.prod oF` on its source
  and the inverse of `e` is differentiable on its target, then `Φ` preserves orientation from
  `oU.prod oF` to `oM` at every point.
* `Bundle.Trivialization.integralTopForm_mpullback_symm_comp_prodMap`: under these hypotheses, and
  if `φ` is an open embedding, the integral over `U × F` of the pull-back along `Φ` of a top form
  on `M` supported in `proj ⁻¹' range φ` is its integral over `M`.
* `TauCeti.MapFiber.Atlas.IsContMDiff.HasFiberIntegralAt.smul_mpullback_add_smul`: if `α` has
  fibre integral `c` at a chart, then `κ proj^* β + t α` has fibre integral `t c` there.
* `TauCeti.MapFiber.Atlas.IsContMDiff.mpullback_symm_val_prod_mpullback_proj`: for an open set
  `U` of the base set of a chart `e`, the pull-back of `proj^* β` along `(u, y) ↦ e⁻¹ (u, y)` on
  `U × F` is `pr₁^* (β|_U)`.
* `TauCeti.MapFiber.Atlas.mpullback_symm_val_prod_wedge_mpullback`: if `η` pulls back to `σ`
  on the fibres of one chart, and `β` is a `q`-form on `B` with `q` at least the dimension of
  `B`, then the pull-back of `η ∧ proj^* β` along `(u, y) ↦ e⁻¹ (u, y)` on `U × F` is
  `pr₂^* σ ∧ pr₁^* (β|_U)`.
* `TauCeti.MapFiber.Atlas.IsContMDiff.integralTopForm_mpullback_symm_val_prod`: for a top form
  on `M` supported over an open set `U` of the base set of a chart `e`, its integral over `M` is
  that of its pull-back along `(u, y) ↦ e⁻¹ (u, y)` over `U × F`.
* `TauCeti.MapFiber.Atlas.IsContMDiff.integralTopForm_wedge_mpullback_of_tsupport_subset`:
  `∫_M η ∧ proj^* β = (∫_F σ) (∫_B β)` for `η` restricting to `σ` on the fibres of one chart and
  `β` supported in its base set.
* `TauCeti.MapFiber.Atlas.IsContMDiff.integralTopForm_wedge_mpullback_of_restrictsTo`: the same
  formula for every `β`, when `B` is compact and `A.RestrictsTo σ η`.

## Implementation notes

The range of `Φ`, and the fact that it is an open embedding when `φ` is, are
`Bundle.Trivialization.range_symm_comp_prodMap` and
`Bundle.Trivialization.isOpenEmbedding_symm_comp_prodMap`. The orientation statement composes
Tau Ceti's `TauCeti.Manifold.Orientation.IsOrientationPreservingAt.prodMap` with the inverse of
`e`, which preserves orientation by
`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.openPartialHomeomorph_symm`. The integral
is then Tau Ceti's change of variables
`Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt`.

The formula for `η ∧ proj^* β` follows the proof of the library's
`SymplecticGeometry.integralTopForm_wedge_mpullback_of_isSmoothlyContractible`
(`Geometry/Manifold/DeRham/SphereBundle.lean`), which treats a closed form with fibre the Riemann
sphere, with its homotopy step replaced by a pointwise one. Over the base set of the chart, a wedge
with `proj^* β` only sees the values of `η` on vertical vectors
(`TauCeti.MapFiber.Atlas.wedge_mpullback_apply_eq_of_mpullback_fiberInclusionMap_eq`), and there
`η` agrees with the pull-back of `σ` along the fibre coordinate of the chart. Through the chart the
integral becomes one of `pr₁^* γ ∧ pr₂^* σ` over a product with `γ` the restriction of `β`, which
splits by `TauCeti.integralTopForm_wedge_mpullback_fst_mpullback_subtypeVal_snd`
(`Geometry/Manifold/DifferentialForm/Integration/Prod.lean`).

For a general `β`, a smooth partition of unity on the compact base subordinate to the base sets
of the charts writes `β` as a finite sum of forms each supported in one base set, and both sides
of the formula are linear in `β`. Unlike the library's
`SymplecticGeometry.integralTopForm_wedge_mpullback`, this uses no cohomology, so `η` need not
be closed and `B` need not be connected.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 16.6.
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §6.
-/

public section

open Function Set Topology
open scoped Manifold

namespace Bundle.Trivialization

section Orientation

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 1 F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU} {U : Type*}
  [TopologicalSpace U] [ChartedSpace HU U] [IsManifold IU 1 U]
  {proj : M → B} (e : Trivialization F proj) {φ : U → B} {m k : ℕ}
  {oB : TauCeti.Manifold.Orientation IB B (Fin m)} {oF : TauCeti.Manifold.Orientation IF F (Fin k)}
  {oM : TauCeti.Manifold.Orientation IM M (Fin (m + k))}
  {oU : TauCeti.Manifold.Orientation IU U (Fin m)}

/-- Let `e` be a trivialization of `proj` whose inverse is differentiable on its target and which
preserves orientation, from `oM` to the product orientation `oB.prod oF`, at every point of its
source. If `φ : U → B` preserves orientation from `oU` to `oB` at every point and has range in the
base set of `e`, the map `(u, y) ↦ e⁻¹ (φ u, y)` preserves orientation from `oU.prod oF` to `oM`
at every point of `U × F`. -/
theorem isOrientationPreservingAt_symm_comp_prodMap
    (hd : MDifferentiableOn (IB.prod IF) IM e.toOpenPartialHomeomorph.symm e.target)
    (he : ∀ x ∈ e.source, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oM (oB.prod oF)
      e x)
    (hφ : ∀ u, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oU oB φ u)
    (hφe : range φ ⊆ e.baseSet) (p : U × F) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt (oU.prod oF) oM
      (fun p : U × F ↦ e.toOpenPartialHomeomorph.symm (φ p.1, p.2)) p := by
  have hq : (φ p.1, p.2) ∈ e.target := e.mem_target.2 (hφe ⟨p.1, rfl⟩)
  have hsymm : TauCeti.Manifold.Orientation.IsOrientationPreservingAt (oB.prod oF) oM
      e.toOpenPartialHomeomorph.symm (φ p.1, p.2) :=
    .openPartialHomeomorph_symm hq (he _ (e.map_target hq))
      ((hd _ hq).mdifferentiableAt (e.open_target.mem_nhds hq))
  exact hsymm.comp (f := Prod.map φ id) <|
    (hφ p.1).prodMap (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id oF p.2)

/-- **Integrals over the total space through a trivialization.** Let `e` be a trivialization of
`proj` whose inverse is differentiable on its target and which preserves orientation, from `oM` to
`oB.prod oF`, at every point of its source. Let `φ : U → B` be an open embedding that preserves
orientation from `oU` to `oB` at every point, with range in the base set of `e`. Then for every top
form `η` on `M` supported in `proj ⁻¹' range φ`, the integral of the pull-back of `η` along
`(u, y) ↦ e⁻¹ (φ u, y)` over `U × F`, oriented by `oU.prod oF`, is the integral of `η` over `M`,
oriented by `oM`. -/
theorem integralTopForm_mpullback_symm_comp_prodMap
    (hd : MDifferentiableOn (IB.prod IF) IM e.toOpenPartialHomeomorph.symm e.target)
    (he : ∀ x ∈ e.source, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oM (oB.prod oF)
      e x)
    (hφo : IsOpenEmbedding φ)
    (hφ : ∀ u, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oU oB φ u)
    (hφe : range φ ⊆ e.baseSet) {η : TauCeti.RoughForm IM M ℝ (m + k)}
    (hη : tsupport (α := EM [⋀^Fin (m + k)]→L[ℝ] ℝ) η ⊆ proj ⁻¹' range φ) :
    TauCeti.integralTopForm (oU.prod oF) (TauCeti.mpullback (IU.prod IF) IM
      (fun p : U × F ↦ e.toOpenPartialHomeomorph.symm (φ p.1, p.2)) η) =
      TauCeti.integralTopForm oM η :=
  (e.isOpenEmbedding_symm_comp_prodMap hφo
    hφe).integralTopForm_mpullback_of_isOrientationPreservingAt
    (e.isOrientationPreservingAt_symm_comp_prodMap hd he hφ hφe)
    (hη.trans (e.range_symm_comp_prodMap hφe).ge)

end Orientation

end Bundle.Trivialization

namespace TauCeti.MapFiber.Atlas.IsContMDiff

open scoped ContDiff

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF 1 F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM 1 M]
  {proj : M → B} {A : Atlas F proj} {k : ℕ}

/-- The integral of a `k`-form `α` on `M` along a fibre inclusion of the smooth atlas `A`: the
integral over the model fibre `F`, oriented by `o`, of the pull-back of `α` along the fibre
inclusion `v ↦ (A.trivAt x)⁻¹ (b, v)` of the chart of `A` at `x`, at a point `b` of its base
set. -/
noncomputable def fiberInclusionIntegral (hA : A.IsContMDiff ∞ IB IF IM)
    (o : Manifold.Orientation IF F (Fin k)) {x b : B} (hb : b ∈ (A.trivAt x).baseSet)
    (α : SmoothForm IM M ℝ k) : ℝ :=
  integralTopForm o (SmoothForm.mpullback ((A.trivAt x).fiberInclusionMap hb)
    ((A.trivAt x).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm x) hb) α).val

theorem fiberInclusionIntegral_def (hA : A.IsContMDiff ∞ IB IF IM)
    (o : Manifold.Orientation IF F (Fin k)) {x b : B} (hb : b ∈ (A.trivAt x).baseSet)
    (α : SmoothForm IM M ℝ k) :
    hA.fiberInclusionIntegral o hb α =
      integralTopForm o (SmoothForm.mpullback ((A.trivAt x).fiberInclusionMap hb)
        ((A.trivAt x).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm x) hb) α).val :=
  (rfl)

/-- A `k`-form `α` on `M` has fibre integral `c` at the chart of the smooth atlas `A` at `x`, for
the orientation `o` of the model fibre `F`, when for every point `b` of the base set of that chart
the integral of `α` along the fibre inclusion of the chart at `b`
(`TauCeti.MapFiber.Atlas.IsContMDiff.fiberInclusionIntegral`) is `c`. -/
def HasFiberIntegralAt (hA : A.IsContMDiff ∞ IB IF IM) (o : Manifold.Orientation IF F (Fin k))
    (x : B) (c : ℝ) (α : SmoothForm IM M ℝ k) : Prop :=
  ∀ b (hb : b ∈ (A.trivAt x).baseSet), hA.fiberInclusionIntegral o hb α = c

theorem hasFiberIntegralAt_def {hA : A.IsContMDiff ∞ IB IF IM}
    {o : Manifold.Orientation IF F (Fin k)} {x : B} {c : ℝ} {α : SmoothForm IM M ℝ k} :
    hA.HasFiberIntegralAt o x c α ↔
      ∀ b (hb : b ∈ (A.trivAt x).baseSet), hA.fiberInclusionIntegral o hb α = c :=
  Iff.rfl

/-- If `α` has fibre integral `c` at the chart of `A` at `x`, then its integral along the fibre
inclusion of that chart at any point `b` of its base set is `c`. -/
theorem HasFiberIntegralAt.fiberInclusionIntegral_eq {hA : A.IsContMDiff ∞ IB IF IM}
    {o : Manifold.Orientation IF F (Fin k)} {x b : B} {c : ℝ} {α : SmoothForm IM M ℝ k}
    (hα : hA.HasFiberIntegralAt o x c α) (hb : b ∈ (A.trivAt x).baseSet) :
    hA.fiberInclusionIntegral o hb α = c :=
  hasFiberIntegralAt_def.1 hα b hb

/-- A `k`-form `α` on `M` has fibre integral `1` for the smooth atlas `A` and the orientation `o`
of `F` when it has fibre integral `1` at every chart of `A`, in the sense of
`TauCeti.MapFiber.Atlas.IsContMDiff.HasFiberIntegralAt`. -/
def HasFiberIntegralOne (hA : A.IsContMDiff ∞ IB IF IM) (o : Manifold.Orientation IF F (Fin k))
    (α : SmoothForm IM M ℝ k) : Prop :=
  ∀ x, hA.HasFiberIntegralAt o x 1 α

theorem hasFiberIntegralOne_def {hA : A.IsContMDiff ∞ IB IF IM}
    {o : Manifold.Orientation IF F (Fin k)} {α : SmoothForm IM M ℝ k} :
    hA.HasFiberIntegralOne o α ↔ ∀ x, hA.HasFiberIntegralAt o x 1 α :=
  Iff.rfl

/-- A form of fibre integral `1` for `A` has fibre integral `1` at each chart of `A`. -/
theorem HasFiberIntegralOne.hasFiberIntegralAt {hA : A.IsContMDiff ∞ IB IF IM}
    {o : Manifold.Orientation IF F (Fin k)} {α : SmoothForm IM M ℝ k}
    (hα : hA.HasFiberIntegralOne o α) (x : B) : hA.HasFiberIntegralAt o x 1 α :=
  hasFiberIntegralOne_def.1 hα x

/-- A form of fibre integral `1` for `A` has integral `1` along every fibre inclusion of a chart
of `A`. -/
theorem HasFiberIntegralOne.fiberInclusionIntegral_eq_one {hA : A.IsContMDiff ∞ IB IF IM}
    {o : Manifold.Orientation IF F (Fin k)} {α : SmoothForm IM M ℝ k}
    (hα : hA.HasFiberIntegralOne o α) {x b : B} (hb : b ∈ (A.trivAt x).baseSet) :
    hA.fiberInclusionIntegral o hb α = 1 :=
  (hα.hasFiberIntegralAt x).fiberInclusionIntegral_eq hb

/-- **Fibre integrals of `κ proj^* β + t α`.** If the `k`-form `α`, with `k ≠ 0`, has fibre
integral `c` at the chart of `A` at `x`, then for every `k`-form `β` on the base and all real
numbers `κ` and `t`, the form `κ proj^* β + t α` has fibre integral `t c` there: `proj^* β`
vanishes on the fibres. -/
theorem HasFiberIntegralAt.smul_mpullback_add_smul [IsManifold IB 1 B]
    {hA : A.IsContMDiff ∞ IB IF IM} {o : Manifold.Orientation IF F (Fin k)} {x : B} {c : ℝ}
    {α : SmoothForm IM M ℝ k} (hα : hA.HasFiberIntegralAt o x c α) (hk : k ≠ 0) (κ t : ℝ)
    (β : SmoothForm IB B ℝ k) :
    hA.HasFiberIntegralAt o x (t * c)
      (κ • SmoothForm.mpullback proj hA.contMDiff_proj β + t • α) :=
  hasFiberIntegralAt_def.2 fun _ hb ↦ by
    have h := hα.fiberInclusionIntegral_eq hb
    rw [fiberInclusionIntegral_def] at h ⊢
    rw [map_add, map_smul, map_smul,
      Bundle.Trivialization.smoothForm_mpullback_fiberInclusionMap_mpullback_eq_zero _ _ _ hk,
      smul_zero, zero_add, Submodule.coe_smul, integralTopForm_smul, h]

omit [FiniteDimensional ℝ EF] in
/-- **The pull-back of `proj^* β` through one chart.** Let `e = A.trivAt x` be a chart of a
smooth atlas of `proj : M → B`, let `U` be an open set in the base set of `e`, and
`Φ (u, y) = e⁻¹ (u, y)` on `U × F`. Then for every `q`-form `β` on `B`, with restriction `β|_U`
to `U`, `Φ^* (proj^* β) = pr₁^* (β|_U)`. -/
theorem mpullback_symm_val_prod_mpullback_proj
    [IsManifold IB 1 B] (hA : A.IsContMDiff ∞ IB IF IM) {x : B} {U : TopologicalSpace.Opens B}
    (hU : (U : Set B) ⊆ (A.trivAt x).baseSet) {q : ℕ} (β : SmoothForm IB B ℝ q) :
    SmoothForm.mpullback (fun p : U × F ↦ (A.trivAt x).toOpenPartialHomeomorph.symm (p.1, p.2))
        ((A.trivAt x).contMDiff_symm_val_prod (hA.contMDiffOn_trivAt_symm x) hU)
        (SmoothForm.mpullback proj hA.contMDiff_proj β) =
      SmoothForm.mpullback (I := IB.prod IF) Prod.fst contMDiff_fst
        (SmoothForm.mpullback (Subtype.val : U → B) contMDiff_subtypeVal β) :=
  SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _
    (funext fun p ↦ (A.trivAt x).proj_symm_apply' (hU p.1.property)) β

end TauCeti.MapFiber.Atlas.IsContMDiff

namespace TauCeti

open scoped ContDiff

section WedgeMpullback

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → B} {A : MapFiber.Atlas F proj}

/-- **The pull-back of `η ∧ proj^* β` through one chart.** Let `e = A.trivAt x` be a chart of a
smooth atlas of `proj : M → B`, with `B` modelled on a space of dimension at most `q`, let `U`
be an open set in the base set of `e`, and `Φ (u, y) = e⁻¹ (u, y)` on `U × F`. If the `k`-form
`η` on `M` pulls back to the `k`-form `σ` on `F` along the fibre inclusion of `e` over every
point of its base set, then for every `q`-form `β` on `B`, with restriction `β|_U` to `U`,
`Φ^* (η ∧ proj^* β) = pr₂^* σ ∧ pr₁^* (β|_U)`. -/
theorem MapFiber.Atlas.mpullback_symm_val_prod_wedge_mpullback (hA : A.IsContMDiff ∞ IB IF IM)
    {q k : ℕ} (hq : Module.finrank ℝ EB ≤ q) {x : B} {σ : SmoothForm IF F ℝ k}
    {η : SmoothForm IM M ℝ k} (hη : ∀ b (hb : b ∈ (A.trivAt x).baseSet),
      mpullback IF IM ((A.trivAt x).fiberInclusionMap hb) η.val = σ.val)
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ (A.trivAt x).baseSet)
    (β : SmoothForm IB B ℝ q) :
    mpullback (IB.prod IF) IM (fun p : U × F ↦ (A.trivAt x).toOpenPartialHomeomorph.symm (p.1, p.2))
        (RoughForm.wedge η.val (mpullback IM IB proj β.val)) =
      RoughForm.wedge (mpullback (IB.prod IF) IF Prod.snd σ.val)
        (mpullback (IB.prod IF) IB Prod.fst
          (SmoothForm.mpullback (Subtype.val : U → B) contMDiff_subtypeVal β).val) := by
  set e := A.trivAt x
  have he := hA.mdifferentiable_trivAt (by simp) x
  -- The chart `Φ` of `M` over `U`, and the fibre coordinate `s` of `e`.
  set Φ : U × F → M := fun p ↦ e.toOpenPartialHomeomorph.symm (p.1, p.2)
  have hΦ : ContMDiff (IB.prod IF) IM ∞ Φ :=
    e.contMDiff_symm_val_prod (hA.contMDiffOn_trivAt_symm x) hU
  set s : M → F := fun y ↦ (e y).2
  have hΦ_mem : ∀ p : U × F, ((p.1 : B), p.2) ∈ e.target := fun p ↦ e.mem_target.2 (hU p.1.property)
  have hsΦ : s ∘ Φ = Prod.snd := funext fun p ↦ congrArg Prod.snd (e.apply_symm_apply (hΦ_mem p))
  have hprojΦ : proj ∘ Φ = Subtype.val ∘ Prod.fst :=
    funext fun p ↦ e.proj_symm_apply' (hU p.1.property)
  have hP : mpullback (IB.prod IF) IM Φ (mpullback IM IB proj β.val) =
      mpullback (IB.prod IF) IB Prod.fst
        (SmoothForm.mpullback (Subtype.val : U → B) contMDiff_subtypeVal β).val := by
    simpa only [SmoothForm.coe_mpullback] using
      congrArg Subtype.val (hA.mpullback_symm_val_prod_mpullback_proj hU β)
  funext p
  ext v
  -- Over the base set of `e`, `η ∧ proj^* β` only sees the values of `η` on vertical vectors,
  -- where `η` agrees with `s^* σ`.
  have hx : proj (Φ p) ∈ e.baseSet := by
    rw [← comp_apply (f := proj), hprojΦ]; exact hU p.1.property
  rw [mpullback_apply,
    MapFiber.Atlas.wedge_mpullback_apply_eq_of_mpullback_fiberInclusionMap_eq hA hq hη hx,
    ← mpullback_apply, mpullback_wedge, hP, RoughForm.wedge_def, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply', ← hsΦ,
    mpullback_comp_at (g := s) ((hΦ p).mdifferentiableAt (by simp))
      (mdifferentiableAt_snd.comp _ (he.mdifferentiableAt (e.map_target (hΦ_mem p))))]

variable [FiniteDimensional ℝ EF] [FiniteDimensional ℝ EM]

/-- **The integral of a top form through one chart.** Let `e = A.trivAt x` be a chart of a
smooth atlas of `proj : M → B`, with `B` oriented by `oB` and model fibre `F` oriented by `oF`,
and let `oM` be an orientation of `M` that `e` carries to `oB.prod oF` on its source. Let `U` be
an open set in the base set of `e`, oriented as a subset of `B`, and `Φ (u, y) = e⁻¹ (u, y)` on
`U × F`. Then for a top form `θ` on `M` supported in `proj ⁻¹' U`, the integral of `Φ^* θ` over
`U × F` is that of `θ` over `M`. -/
theorem MapFiber.Atlas.IsContMDiff.integralTopForm_mpullback_symm_val_prod
    {m k : ℕ} (hA : A.IsContMDiff ∞ IB IF IM) (oB : Manifold.Orientation IB B (Fin m))
    (oF : Manifold.Orientation IF F (Fin k)) (oM : Manifold.Orientation IM M (Fin (m + k)))
    {x : B} (hoM : ∀ p ∈ (A.trivAt x).source,
      Manifold.Orientation.IsOrientationPreservingAt oM (oB.prod oF) (A.trivAt x) p)
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ (A.trivAt x).baseSet)
    {θ : RoughForm IM M ℝ (m + k)}
    (hθ : tsupport (α := EM [⋀^Fin (m + k)]→L[ℝ] ℝ) θ ⊆ proj ⁻¹' U) :
    integralTopForm ((oB.restrict U).prod oF)
        (mpullback (IB.prod IF) IM
          (fun p : U × F ↦ (A.trivAt x).toOpenPartialHomeomorph.symm (p.1, p.2)) θ) =
      integralTopForm oM θ :=
  (A.trivAt x).integralTopForm_mpullback_symm_comp_prodMap (φ := (Subtype.val : U → B))
    ((hA.contMDiffOn_trivAt_symm x).mdifferentiableOn (by simp)) hoM
    U.isOpen.isOpenEmbedding_subtypeVal
    (Manifold.Orientation.isOrientationPreservingAt_restrict oB U)
    (Subtype.range_coe.le.trans hU) (by rwa [Subtype.range_coe])

variable [IB.Boundaryless] [T2Space B] [IF.Boundaryless] [T2Space F] [CompactSpace F]

/-- **The integral of `η ∧ proj^* β` over one chart.** Let `e = A.trivAt x` be a chart of a
smooth atlas of `proj : M → B`, over a boundaryless surface `B` oriented by `oB`, with compact
boundaryless model fibre `F` oriented by `oF`, and let `oM` be an orientation of `M` that `e`
carries to `oB.prod oF` on its source. Let `η` be a `2`-form on `M` that pulls back to the `2`-form
`σ` on `F` along the fibre inclusion of `e` over every point of its base set, and `β` a `2`-form on
`B` with compact support in that base set. Then `∫_M η ∧ proj^* β = (∫_F σ) (∫_B β)`. Neither `η`
nor `σ` need be closed. -/
theorem MapFiber.Atlas.IsContMDiff.integralTopForm_wedge_mpullback_of_tsupport_subset
    (hA : A.IsContMDiff ∞ IB IF IM) (oB : Manifold.Orientation IB B (Fin 2))
    (oF : Manifold.Orientation IF F (Fin 2)) (oM : Manifold.Orientation IM M (Fin (2 + 2)))
    {x : B} (hoM : ∀ p ∈ (A.trivAt x).source,
      Manifold.Orientation.IsOrientationPreservingAt oM (oB.prod oF) (A.trivAt x) p)
    {σ : SmoothForm IF F ℝ 2} {η : SmoothForm IM M ℝ 2}
    (hη : ∀ b (hb : b ∈ (A.trivAt x).baseSet),
      mpullback IF IM ((A.trivAt x).fiberInclusionMap hb) η.val = σ.val)
    {β : SmoothForm IB B ℝ 2} (hβc : IsCompact (tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) β.val))
    (hβe : tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) β.val ⊆ (A.trivAt x).baseSet) :
    integralTopForm oM (SmoothForm.wedge η (SmoothForm.mpullback proj hA.contMDiff_proj β)).val =
      integralTopForm oF σ.val * integralTopForm oB β.val := by
  set U : TopologicalSpace.Opens B := ⟨(A.trivAt x).baseSet, (A.trivAt x).open_baseSet⟩
  -- Move the integral to `U × F` through the chart.
  rw [SmoothForm.coe_wedge, SmoothForm.coe_mpullback,
    ← hA.integralTopForm_mpullback_symm_val_prod oB oF oM hoM (U := U) subset_rfl
      ((RoughForm.tsupport_wedge_mpullback_subset_preimage A.continuous_proj _ _).trans
        (preimage_mono hβe)),
    MapFiber.Atlas.mpullback_symm_val_prod_wedge_mpullback hA (by simpa using oB.card_eq.ge) hη
      subset_rfl β]
  -- There the integrand is `pr₂^* σ ∧ pr₁^* (β|_U)`: swap its factors of even degree and split.
  set γ := SmoothForm.mpullback (Subtype.val : U → B) contMDiff_subtypeVal β
  have hswap := congrArg Subtype.val (SmoothForm.wedge_comm_of_even even_two
    (SmoothForm.mpullback (I := IB.prod IF) Prod.snd contMDiff_snd σ)
    (SmoothForm.mpullback (I := IB.prod IF) Prod.fst contMDiff_fst γ))
  simp only [SmoothForm.coe_wedge, SmoothForm.coe_mpullback] at hswap
  rw [hswap, SmoothForm.coe_mpullback,
    integralTopForm_wedge_mpullback_fst_mpullback_subtypeVal_snd oB oF
      (β.isSmoothForm.of_le bot_le) hβc hβe (σ.isSmoothForm.of_le bot_le)
      (isClosed_tsupport _).isCompact, mul_comm]

/-- **The integral of `η ∧ proj^* β` over a fibre bundle.** Let `A` be a smooth atlas of a map
`proj : M → B` to a compact boundaryless surface `B` oriented by `oB`, with compact boundaryless
model fibre `F` oriented by `oF`, and let `oM` be an orientation of `M` that every chart of `A`
carries to `oB.prod oF` on its source. If the `2`-form `η` on `M` restricts to the `2`-form `σ` on
`F` along `A`, then for every `2`-form `β` on `B`, `∫_M η ∧ proj^* β = (∫_F σ) (∫_B β)`. Neither
`η` nor `σ` need be closed, and `B` need not be connected. -/
theorem MapFiber.Atlas.IsContMDiff.integralTopForm_wedge_mpullback_of_restrictsTo
    [CompactSpace B] (hA : A.IsContMDiff ∞ IB IF IM) (oB : Manifold.Orientation IB B (Fin 2))
    (oF : Manifold.Orientation IF F (Fin 2)) (oM : Manifold.Orientation IM M (Fin (2 + 2)))
    (hoM : ∀ x, ∀ p ∈ (A.trivAt x).source,
      Manifold.Orientation.IsOrientationPreservingAt oM (oB.prod oF) (A.trivAt x) p)
    {σ : SmoothForm IF F ℝ 2} {η : SmoothForm IM M ℝ 2} (hη : A.RestrictsTo σ η)
    (β : SmoothForm IB B ℝ 2) :
    integralTopForm oM (SmoothForm.wedge η (SmoothForm.mpullback proj hA.contMDiff_proj β)).val =
      integralTopForm oF σ.val * integralTopForm oB β.val := by
  have : CompactSpace M := A.isProperMap_proj.compactSpace
  -- A smooth partition of unity on `B` subordinate to the base sets of the charts, of which
  -- only finitely many functions are not zero, as `B` is compact.
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ
    (fun x ↦ (A.trivAt x).baseSet) (fun x ↦ (A.trivAt x).open_baseSet)
    A.iUnion_baseSet_trivAt.ge
  obtain ⟨s, hs, -⟩ := ρ.toPartitionOfUnity.exists_finset_eq_sum_smul
    (show B → EB [⋀^Fin 2]→L[ℝ] ℝ from β.val)
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)) (subset_univ _)
  have hβ : β = ∑ i ∈ s, SmoothForm.funSMulₗ (ρ i) β :=
    -- `simp` leaves the two sums with `β` coerced along different paths.
    Subtype.ext (hs.trans (funext fun x ↦ by simp; rfl))
  -- Each piece is supported in the base set of a chart, where the formula holds.
  have hloc (i : B) : integralTopForm oM (SmoothForm.wedge η
      (SmoothForm.mpullback proj hA.contMDiff_proj (SmoothForm.funSMulₗ (ρ i) β))).val =
      integralTopForm oF σ.val * integralTopForm oB (SmoothForm.funSMulₗ (ρ i) β).val :=
    hA.integralTopForm_wedge_mpullback_of_tsupport_subset oB oF oM (hoM i)
      (fun b hb ↦ restrictsTo_iff.1 hη i b hb) (isClosed_tsupport _).isCompact
      (by rw [SmoothForm.coe_funSMulₗ]; exact (tsupport_smul_subset_left _ _).trans (hρ i))
  rw [← SmoothForm.integralTopFormₗ_apply, ← SmoothForm.integralTopFormₗ_apply oB, hβ, map_sum,
    map_sum, map_sum, map_sum, Finset.mul_sum]
  simp only [SmoothForm.integralTopFormₗ_apply, hloc]

end WedgeMpullback

end TauCeti

end
