/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Lie.Complexification.Polar
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import Mathlib.Analysis.CStarAlgebra.Classes
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.ContMDiff
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import SymplecticGeometry.Topology.Algebra.GroupAction.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import SymplecticGeometry.Geometry.Lie.FundamentalVectorField
import SymplecticGeometry.Geometry.Lie.GroupLieAlgebra.Model
import SymplecticGeometry.Geometry.Lie.GroupLieAlgebra.Normed
import SymplecticGeometry.Geometry.Lie.MaurerCartan
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Dual
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.ContMDiff
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Geometry.Manifold.GroupAction.Restrict

/-!
# Complexified actions, stability and the gradient of the moment map

Let `C : LieComplexification I G IC Gc` be a complexification of a real Lie group `G`, and suppose
that `G` and `Gc` both act on `M`, which carries the almost complex structure `J`. The action of
`Gc` is a *complexified action* of that of `G` if it extends it along the inclusion `C.toHom`, and
if, for every `ξ` in the Lie algebra of `G`, the fundamental vector field of the imaginary
direction `C.cplx (C.lieMap ξ)` is `J` applied to that of `ξ`: `X_{iξ} = J X_ξ`. This is the
infinitesimal form of the holomorphicity of the action of `Gc`, the only form in which the
Kempf–Ness theory uses it.

For an action of `Gc` on `M`, a point `p` is *polystable* for `μ` if its `Gc`-orbit meets the
zero set of `μ`, *semistable* if the closure of that orbit does, and *stable* if it is
polystable with a discrete stabilizer in `Gc`, following [McDuffSalamon2017], §5.7, and
[GeorgoulasRobbinSalamon2021]. Later files characterize them through the Kempf–Ness function
and the moment weights.

## Main definitions

* `SymplecticGeometry.IsComplexifiedAction C J`: the action of `Gc` on `M` is a complexified
  action of that of `G`, for `C` and `J`.
* `SymplecticGeometry.IsSemistable C μ p`, `SymplecticGeometry.IsPolystable C μ p`,
  `SymplecticGeometry.IsStable C μ p`: the stability predicates.
* `SymplecticGeometry.polystableLocus C μ`: the polystable points, as a sub-action of `Gc`.

## Main results

* `SymplecticGeometry.IsComplexifiedAction.fundamentalVectorField_lieMap`: the fundamental vector
  field of `C.lieMap ξ` for the action of `Gc` is that of `ξ` for the action of `G`.
* `SymplecticGeometry.IsComplexifiedAction.fundamentalVectorField_cplx_lieMap`: the fundamental
  vector field of `C.cplx (C.lieMap ξ)` for the action of `Gc` is `J X_ξ`.
* `SymplecticGeometry.IsComplexifiedAction.lieMap_mem_isotropy`,
  `SymplecticGeometry.IsComplexifiedAction.cplx_lieMap_mem_isotropy`: `C.lieMap` and
  `C.cplx ∘ C.lieMap` map the isotropy algebra of `x` for `G` into that for `Gc`.
* `SymplecticGeometry.IsComplexifiedAction.fundamentalVectorField_eq_re_add_im`: the fundamental
  vector field of any `ζ` for the action of `Gc` is `X_{C.re ζ} + J X_{C.im ζ}`, so that of
  `C.cplx ζ` is `J X_ζ`
  (`SymplecticGeometry.IsComplexifiedAction.fundamentalVectorField_cplx_apply`).
* `SymplecticGeometry.IsComplexifiedAction.isMIntegralCurve_expI_smul`: the curve
  `t ↦ C.expI (t • ξ) • p` is an integral curve of `x ↦ J x (X_ξ x)`.
* `SymplecticGeometry.IsComplexifiedAction.expI_smul_smul_eq_self_iff`:
  `C.expI (t • ξ)` fixes `x` for every `t` exactly when `X_ξ` vanishes at `x`.
* `SymplecticGeometry.isComplexifiedAction_circle`: the action of `ℂˣ` on `ℂ` by multiplication,
  with `J` multiplication by `i`, is a complexified action of the rotation action of `Circle`, for
  the complexification `LieComplexification.circle`.
* `SymplecticGeometry.IsComplexifiedAction.contMDiffSMul`: the action of `G` is smooth, as that
  of `Gc` along `C.toHom`, by Tau Ceti's `Manifold.IsSmoothEmbedding.contMDiffSMul`.
* `SymplecticGeometry.IsComplexifiedAction.moment_toHom_smul`: if `-μ` is an equivariant moment
  map, then `μ (C.toHom u • x) = Ad*_u (μ x)`.
* `SymplecticGeometry.IsStable.isPolystable`, `SymplecticGeometry.IsPolystable.isSemistable`:
  stable points are polystable, and polystable points semistable.
* `SymplecticGeometry.isSemistable_smul_iff`, `SymplecticGeometry.isPolystable_smul_iff`,
  `SymplecticGeometry.isStable_smul_iff`: each predicate holds at `g • p` exactly when it holds
  at `p`.
* `SymplecticGeometry.isPolystable_of_moment_eq_zero`: a zero of `μ` is polystable.
* `SymplecticGeometry.isSemistable_of_moment_eq_zero`: a zero of `μ` is semistable.
* `SymplecticGeometry.isStable_of_moment_eq_zero`: a zero of `μ` whose stabilizer in `Gc` is
  discrete is stable.
* `SymplecticGeometry.mgradient_moment_apply`: if `-μ` is a moment map for `σ` and the metric is
  `g(u, w) = σ(u, J w)`, the gradient of `x ↦ μ x ξ` is `-J X_ξ`.
* `SymplecticGeometry.hasDerivAt_moment_apply_expI`: for a complexified action,
  `s ↦ μ (C.expI (s • η) • p) ξ` has derivative `-⟪X_ξ, X_η⟫` at the moving point.
* `SymplecticGeometry.hasDerivAt_moment_expI`, `SymplecticGeometry.antitone_moment_expI`: for a
  complexified action, `t ↦ μ (C.expI (t • ξ) • p) ξ` has derivative `-‖X_ξ‖²` at the moving
  point, so it is antitone.
* `SymplecticGeometry.moment_expI_neg_smul_apply_pos`: if moreover `μ p = 0` and `X_ξ(p) ≠ 0`,
  then `0 < μ (C.expI (-ξ) • p) ξ`.
* `SymplecticGeometry.maximalIntegralCurve_neg_mgradient_moment`: for a complexified action and
  a `C¹` metric, `t ↦ C.expI (t • ξ) • p` is the maximal integral curve of `-grad ⟨μ, ξ⟩`
  through `p`.
* `SymplecticGeometry.expI_smul_eq_self_of_moment_apply_le`: for a complexified action, if
  `μ x ξ ≤ μ (C.expI ξ • x) ξ`, then `C.expI ξ` fixes `x`.
* `SymplecticGeometry.differentiable_moment_inv_smul_im_mfderiv`: along a smooth map `γ` from a
  normed space to `Gc`, the function `z ↦ μ ((γ z)⁻¹ • p) (C.im (a_v z))` is differentiable.
* `SymplecticGeometry.fderiv_moment_inv_smul_im_comm`: for a smooth map `γ` from a normed space
  to `Gc`, with left-trivialized derivatives `a_u`, the functions
  `z ↦ μ ((γ z)⁻¹ • p) (C.im (a_u z))` satisfy `∂_v A_w = ∂_w A_v`. This is the closedness of the
  one-form `ĝ ↦ μ (g⁻¹ • p) (C.im (g⁻¹ ĝ))` on `Gc`, stated along maps so that no form on `Gc`
  is built.
* `SymplecticGeometry.inner_fundamentalVectorField_almostComplex_eq_zero_of_moment_eq_zero`: at
  a zero `x` of `μ`, the orbit of `G` through `x` is isotropic, so `X_ξ x` and `J x (X_η x)` are
  orthogonal.
* `SymplecticGeometry.IsComplexifiedAction.fundamentalVectorField_eq_zero_iff_of_moment_eq_zero`:
  at a zero `q` of `μ`, the fundamental vector field of `ζ` vanishes at `q` exactly when those
  of `C.re ζ` and `C.im ζ` do.
* `SymplecticGeometry.IsComplexifiedAction.discreteTopology_stabilizer_iff_of_moment_eq_zero`: at
  a zero `q` of `μ`, the stabilizer of `q` in `Gc` is discrete exactly when no nonzero `ξ` in
  the Lie algebra of `G` has `X_ξ(q) = 0`.

The integral curve is Tau Ceti's `TauCeti.isMIntegralCurve_mulInvariantExp_smul_smul` for the
action of `Gc` and the direction `C.cplx (C.lieMap ξ)`. In the example, the orbit maps of `ℂˣ` are
holomorphic, so their real differentials commute with multiplication by `i`
(`MDifferentiableAt.mfderiv_ofComplexManifold_apply`). The smoothness of the action of `ℂˣ` on `ℂ`
for the real structures, which the results on complexified actions assume, is found by instance
search: Mathlib's `Units.contMDiffSMul` and `ContMDiffMul.contMDiffSMul` from Tau Ceti's
`TauCeti.realComplexContMDiffRing`.

The gradient of `x ↦ μ x ξ` is computed as in Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.apply_hamiltonianVectorField_eq_mgradient`, read for the
component `-μ_ξ` with Hamiltonian vector field `X_ξ`; no nondegeneracy is needed, since the
gradient is tested directly against the moment map identity, through
`TauCeti.SmoothAlmostComplexStructure.apply_eq_mgradient_of_eval₂_eq`. The derivative along
`exp(itξ)` follows Tau Ceti's `TauCeti.hasDerivAt_comp_maximalIntegralCurve_neg_mgradient`: the
chain rule along the integral curve `isMIntegralCurve_expI_smul` of `J X_ξ`, and `J` is
orthogonal for `g` (`TauCeti.SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq`).
These results take any metric with `g(u, w) = σ(u, J w)`; for a compatible pair, Tau Ceti's
`TauCeti.SmoothTwoForm.Compatible.inner_eq_eval₂` says that `Compatible.metric` is one.

The closedness follows [GeorgoulasRobbinSalamon2021], Lemma 2.1. The moving point
`(γ z)⁻¹ • p` has derivative `-(X_{re a} + J X_{im a})`, by `mfderiv_inv_smul_comp_apply` and the
complexified action; the moment map equation turns the derivatives of `μ` into values of `σ`;
the terms with `J` are inner products, which are symmetric; infinitesimal equivariance
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_eq_zero`) turns the other terms into
values of `μ` on brackets, and these cancel against the structure equation
`fderiv_leftMaurerCartanForm_mfderiv_sub`, read through `C.im` (`LieComplexification.im_lie`).

The step about the stabilizer at a zero `q` of `μ` follows [GeorgoulasRobbinSalamon2021],
Theorem 4.3. Write `X_ζ(q) = u + J v` with `u = X_{C.re ζ}(q)` and `v = X_{C.im ζ}(q)`. Since the
cocycle of the equivariant moment map vanishes and `μ q = 0`, `σ(v, u) = 0`, so `u` and `J v` are
orthogonal for `g` (`TauCeti.SmoothAlmostComplexStructure.inner_apply_left_of_inner_eq`), and
`u + J v = 0` forces `u = 0` and then `v = 0`. Discreteness of the stabilizer is the triviality of
the isotropy algebra of `Gc` at `q` (`TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot`),
and the first step reduces it to that of `G` through `C.lieMap_re_add_cplx_lieMap_im` and the
injectivity of `C.lieMap`.

## References

* [V. Georgoulas, J. W. Robbin and D. A. Salamon, *The Moment-Weight Inequality and the
  Hilbert–Mumford Criterion*][GeorgoulasRobbinSalamon2021], §2 and Theorem 4.3.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §5.7.
-/

public section

noncomputable section

open Function Manifold TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-! ### The stability predicates -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc] [BoundarylessManifold IC Gc]
  {M : Type*} [MulAction Gc M]

/-- A point `p` is *polystable* for `μ` if its orbit under the complexification `Gc` meets the
zero level set of `μ`. -/
def IsPolystable (_C : LieComplexification I G IC Gc)
    (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (p : M) : Prop :=
  ∃ x ∈ MulAction.orbit Gc p, μ x = 0

/-- A point `p` is *stable* for `μ` if it is polystable and its stabilizer in the
complexification `Gc` is discrete. -/
def IsStable (C : LieComplexification I G IC Gc)
    (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (p : M) : Prop :=
  IsPolystable C μ p ∧ DiscreteTopology (MulAction.stabilizer Gc p)

/-- A point `p` is *semistable* for `μ` if the closure of its orbit under the complexification
`Gc` meets the zero level set of `μ`. -/
def IsSemistable [TopologicalSpace M] (_C : LieComplexification I G IC Gc)
    (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (p : M) : Prop :=
  ∃ x ∈ closure (MulAction.orbit Gc p), μ x = 0

variable {C : LieComplexification I G IC Gc} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {p : M}

theorem isPolystable_iff : IsPolystable C μ p ↔ ∃ x ∈ MulAction.orbit Gc p, μ x = 0 :=
  Iff.rfl

/-- `p` is polystable exactly when `μ` vanishes at `g • p` for some `g` in `Gc`. -/
theorem isPolystable_iff_exists_smul : IsPolystable C μ p ↔ ∃ g : Gc, μ (g • p) = 0 := by
  simp [isPolystable_iff, MulAction.mem_orbit_iff]

theorem isStable_iff :
    IsStable C μ p ↔ IsPolystable C μ p ∧ DiscreteTopology (MulAction.stabilizer Gc p) :=
  Iff.rfl

/-- A stable point is polystable. -/
theorem IsStable.isPolystable (h : IsStable C μ p) : IsPolystable C μ p :=
  h.1

theorem IsStable.discreteTopology_stabilizer (h : IsStable C μ p) :
    DiscreteTopology (MulAction.stabilizer Gc p) :=
  h.2

/-- A zero of `μ` is polystable. -/
theorem isPolystable_of_moment_eq_zero (h : μ p = 0) : IsPolystable C μ p :=
  ⟨p, MulAction.mem_orbit_self p, h⟩

/-- A zero of `μ` with a discrete stabilizer in `Gc` is stable. -/
theorem isStable_of_moment_eq_zero (h : μ p = 0) [DiscreteTopology (MulAction.stabilizer Gc p)] :
    IsStable C μ p :=
  ⟨isPolystable_of_moment_eq_zero h, ‹_›⟩

/-- Polystability is invariant along the orbits of `Gc`. -/
@[simp]
theorem isPolystable_smul_iff (g : Gc) : IsPolystable C μ (g • p) ↔ IsPolystable C μ p := by
  simp only [isPolystable_iff, MulAction.orbit_smul]

/-- Stability is invariant along the orbits of `Gc`. -/
@[simp]
theorem isStable_smul_iff (g : Gc) : IsStable C μ (g • p) ↔ IsStable C μ p := by
  have := continuousMul_of_contMDiffMul IC ∞ (G := Gc)
  rw [isStable_iff, isStable_iff, isPolystable_smul_iff,
    MulAction.discreteTopology_stabilizer_smul_iff]

/-- The *polystable locus*: the set of polystable points, as a sub-action of `Gc`. -/
def polystableLocus (C : LieComplexification I G IC Gc)
    (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) : SubMulAction Gc M where
  carrier := {p | IsPolystable C μ p}
  smul_mem' g _ hp := (isPolystable_smul_iff (C := C) g).2 hp

@[simp]
theorem mem_polystableLocus : p ∈ polystableLocus C μ ↔ IsPolystable C μ p :=
  Iff.rfl

@[simp]
theorem coe_polystableLocus : (polystableLocus C μ : Set M) = {p | IsPolystable C μ p} :=
  (rfl)

/-- The zero level set of `μ` lies in the polystable locus. -/
theorem setOfPred_moment_eq_zero_subset_polystableLocus :
    {x | μ x = 0} ⊆ (polystableLocus C μ : Set M) :=
  fun _ hx ↦ isPolystable_of_moment_eq_zero (C := C) hx

variable [TopologicalSpace M]

theorem isSemistable_iff : IsSemistable C μ p ↔ ∃ x ∈ closure (MulAction.orbit Gc p), μ x = 0 :=
  Iff.rfl

/-- A polystable point is semistable. -/
theorem IsPolystable.isSemistable (h : IsPolystable C μ p) : IsSemistable C μ p :=
  let ⟨x, hx, hμ⟩ := h
  ⟨x, subset_closure hx, hμ⟩

theorem IsStable.isSemistable (h : IsStable C μ p) : IsSemistable C μ p :=
  h.isPolystable.isSemistable

/-- A zero of `μ` is semistable. -/
theorem isSemistable_of_moment_eq_zero (h : μ p = 0) : IsSemistable C μ p :=
  (isPolystable_of_moment_eq_zero h).isSemistable

/-- Semistability is invariant along the orbits of `Gc`. -/
@[simp]
theorem isSemistable_smul_iff (g : Gc) : IsSemistable C μ (g • p) ↔ IsSemistable C μ p := by
  simp only [isSemistable_iff, MulAction.orbit_smul]

end Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc] [BoundarylessManifold IC Gc]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [MulAction Gc M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The action of the complexification `Gc` on `M` is a *complexified action* of that of `G`,
for the complexification `C` and the almost complex structure `J` of `M`: it extends the action of
`G` along `C.toHom`, and for every `ξ` in the Lie algebra of `G` the fundamental vector field of
`C.cplx (C.lieMap ξ)` is `J` applied to that of `C.lieMap ξ`, at every point. -/
structure IsComplexifiedAction (C : LieComplexification I G IC Gc)
    (J : SmoothAlmostComplexStructure I' M) : Prop where
  /-- The action of `Gc` extends that of `G` along `C.toHom`. -/
  toHom_smul (u : G) (x : M) : C.toHom u • x = u • x
  /-- The fundamental vector field of an imaginary direction is `J` applied to that of the real
  direction: `X_{iξ} = J X_ξ`. -/
  fundamentalVectorField_cplx (ξ : GroupLieAlgebra I G) (x : M) :
    fundamentalVectorField I' (C.cplx (C.lieMap ξ)) x =
      J x (fundamentalVectorField I' (C.lieMap ξ) x)

namespace IsComplexifiedAction

variable [ContMDiffSMul IC I' ∞ Gc M] {C : LieComplexification I G IC Gc}
  {J : SmoothAlmostComplexStructure I' M}

/-- For a complexified action, the fundamental vector field of `C.lieMap ξ` for the action of
`Gc` is that of `ξ` for the action of `G`. -/
theorem fundamentalVectorField_lieMap (h : IsComplexifiedAction C J) (ξ : GroupLieAlgebra I G) :
    fundamentalVectorField I' (C.lieMap ξ) =
      (fundamentalVectorField I' ξ : ∀ x : M, TangentSpace I' x) := by
  rw [LieComplexification.lieMap_def, ContMDiffMonoidMorphism.coe_groupLieAlgebraLieHom]
  exact C.toHom.toMonoidHom.fundamentalVectorField_groupLieAlgebraMap
    (C.toHom.contMDiff_toFun.mdifferentiableAt (by simp)) (fun u x ↦ (h.toHom_smul u x).symm) ξ

/-- For a complexified action, the fundamental vector field of `C.cplx (C.lieMap ξ)` for the
action of `Gc` is `J` applied to the fundamental vector field of `ξ` for the action of `G`:
`X_{iξ} = J X_ξ`. -/
theorem fundamentalVectorField_cplx_lieMap (h : IsComplexifiedAction C J)
    (ξ : GroupLieAlgebra I G) (x : M) :
    fundamentalVectorField I' (C.cplx (C.lieMap ξ)) x = J x (fundamentalVectorField I' ξ x) := by
  rw [h.fundamentalVectorField_cplx, h.fundamentalVectorField_lieMap]

/-- For a complexified action, if `ξ` lies in the isotropy algebra of `x` for the action of `G`,
then `C.lieMap ξ` lies in the isotropy algebra of `x` for the action of `Gc`. -/
theorem lieMap_mem_isotropy [CompleteSpace E'] [ContMDiffSMul I I' ∞ G M]
    (h : IsComplexifiedAction C J) {x : M}
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x) :
    C.lieMap ξ ∈ (InfinitesimalAction.fundamental IC Gc I' M).isotropy x := by
  rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply,
    h.fundamentalVectorField_lieMap, ← InfinitesimalAction.fundamental_apply]
  exact (InfinitesimalAction.mem_isotropy_iff _ x).1 ξ.property

/-- For a complexified action, if `ξ` lies in the isotropy algebra of `x` for the action of `G`,
then `C.cplx (C.lieMap ξ)` lies in the isotropy algebra of `x` for the action of `Gc`. -/
theorem cplx_lieMap_mem_isotropy [CompleteSpace E'] [ContMDiffSMul I I' ∞ G M]
    (h : IsComplexifiedAction C J)
    {x : M} (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x) :
    C.cplx (C.lieMap ξ) ∈ (InfinitesimalAction.fundamental IC Gc I' M).isotropy x := by
  have hξ := (InfinitesimalAction.mem_isotropy_iff _ x).1 ξ.property
  rw [InfinitesimalAction.fundamental_apply] at hξ
  rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply,
    h.fundamentalVectorField_cplx_lieMap, hξ]
  exact map_zero (J.toEndomorphism x)

/-- For a complexified action, the fundamental vector field of any `ζ` in the Lie algebra of `Gc`
is `X_{C.re ζ} + J X_{C.im ζ}`, where `X_{C.re ζ}` and `X_{C.im ζ}` are fundamental vector fields
for the action of `G`. -/
theorem fundamentalVectorField_eq_re_add_im [FiniteDimensional ℝ E]
    (h : IsComplexifiedAction C J) (ζ : GroupLieAlgebra IC Gc) (x : M) :
    fundamentalVectorField I' ζ x =
      fundamentalVectorField I' (C.re ζ) x + J x (fundamentalVectorField I' (C.im ζ) x) := by
  conv_lhs => rw [← C.lieMap_re_add_cplx_lieMap_im ζ]
  rw [fundamentalVectorField_add, Pi.add_apply, h.fundamentalVectorField_cplx_lieMap,
    h.fundamentalVectorField_lieMap]

/-- For a complexified action, the fundamental vector field of `C.cplx ζ` is `J` applied to that
of `ζ`, for every `ζ` in the Lie algebra of `Gc`: `X_{iζ} = J X_ζ`. -/
theorem fundamentalVectorField_cplx_apply [FiniteDimensional ℝ E]
    (h : IsComplexifiedAction C J) (ζ : GroupLieAlgebra IC Gc) (x : M) :
    fundamentalVectorField I' (C.cplx ζ) x = J x (fundamentalVectorField I' ζ x) := by
  rw [h.fundamentalVectorField_eq_re_add_im, h.fundamentalVectorField_eq_re_add_im ζ,
    LieComplexification.re_cplx, LieComplexification.im_cplx, fundamentalVectorField_neg,
    Pi.neg_apply]
  simp only [map_add, SmoothAlmostComplexStructure.apply_apply]
  abel

/-- **The imaginary one-parameter subgroups move points along `J X_ξ`.** For a complexified
action, the curve `t ↦ C.expI (t • ξ) • p` is an integral curve of the vector field
`x ↦ J x (X_ξ x)`, where `X_ξ` is the fundamental vector field of `ξ` for the action of `G`. -/
theorem isMIntegralCurve_expI_smul (h : IsComplexifiedAction C J) (ξ : GroupLieAlgebra I G)
    (p : M) :
    IsMIntegralCurve (fun t : ℝ ↦ C.expI (t • ξ) • p)
      (fun x ↦ J x (fundamentalVectorField I' ξ x)) := by
  have hγ : (fun t : ℝ ↦ C.expI (t • ξ) • p) =
      fun t : ℝ ↦ mulInvariantExp (t • C.cplx (C.lieMap ξ)) • p :=
    funext fun t ↦ by rw [C.expI_smul]
  have hv : fundamentalVectorField I' (C.cplx (C.lieMap ξ)) =
      fun x ↦ J x (fundamentalVectorField I' ξ x) :=
    funext (h.fundamentalVectorField_cplx_lieMap ξ)
  rw [hγ, ← hv]
  exact isMIntegralCurve_mulInvariantExp_smul_smul (I' := I') (C.cplx (C.lieMap ξ)) p

/-- **The imaginary one-parameter subgroups that fix a point.** For a complexified action on a
Hausdorff manifold without boundary, `C.expI (t • ξ)` fixes `x` for every `t` exactly when the
fundamental vector field of `ξ` for the action of `G` vanishes at `x`. -/
theorem expI_smul_smul_eq_self_iff [T2Space M] [BoundarylessManifold I' M]
    (h : IsComplexifiedAction C J) {ξ : GroupLieAlgebra I G} {x : M} :
    (∀ t : ℝ, C.expI (t • ξ) • x = x) ↔ fundamentalVectorField I' ξ x = 0 := by
  simp only [LieComplexification.expI_smul]
  rw [mulInvariantExp_smul_smul_eq_iff (I' := I'), h.fundamentalVectorField_cplx_lieMap]
  exact ⟨fun h0 ↦ J.injective x (h0.trans (map_zero _).symm), fun h0 ↦ by simp [h0]⟩

/-- For a complexified action, the action of `G` on `M` is smooth, since it is the smooth action
of `Gc` along the smooth homomorphism `C.toHom`: Tau Ceti's
`Manifold.IsSmoothEmbedding.contMDiffSMul` for the identity embedding of `M`. -/
theorem contMDiffSMul (h : IsComplexifiedAction C J) : ContMDiffSMul I I' ∞ G M :=
  Manifold.IsSmoothEmbedding.id.contMDiffSMul C.toHom.contMDiff_toFun
    fun u x ↦ (h.toHom_smul u x).symm

omit [ContMDiffSMul IC I' ∞ Gc M] in
/-- For a complexified action and a map `μ` whose negative is an equivariant moment map, `μ` is
equivariant along `C.toHom`: `μ (C.toHom u • x) = Ad*_u (μ x)`. -/
theorem moment_toHom_smul [CompleteSpace E'] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : IsComplexifiedAction C J)
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x) (u : G) (x : M) :
    μ (C.toHom u • x) = Lie.coadjointRepresentation ℝ I G u (μ x) := by
  rw [h.toHom_smul]
  exact neg_injective ((hμ.apply_smul u x).trans (map_neg _ _))

end IsComplexifiedAction

/-! ### The gradient of a component of the moment map -/

section Gradient

open _root_.Bundle
open scoped RealInnerProductSpace

variable [FiniteDimensional ℝ E'] [ContMDiffSMul I I' ∞ G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The gradient of a component of the moment map.** Let `-μ` be a moment map for `σ` of the
action of `G` by fundamental vector fields, and let the metric be `g(u, w) = σ(u, J w)`. Then the
gradient of `x ↦ μ x ξ` is `-J X_ξ`, where `X_ξ` is the fundamental vector field of `ξ`. -/
theorem mgradient_moment_apply
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w))
    (ξ : GroupLieAlgebra I G) (x : M) :
    Manifold.mgradient I' (fun y ↦ μ y ξ) x = -J x (fundamentalVectorField I' ξ x) := by
  -- `J X_ξ` is the gradient of the component `x ↦ (-μ x) ξ` of the moment map `-μ`.
  have h := J.apply_eq_mgradient_of_eval₂_eq hg (hμ.eval₂_apply ξ x)
  rw [InfinitesimalAction.fundamental_apply] at h
  rw [show (fun y ↦ μ y ξ) = -fun y ↦ (-μ y) ξ by ext; simp, Manifold.mgradient_neg, ← h]

/-- **The derivative of `⟨μ, ξ⟩` along `exp(itη)`.** For a complexified action, with `-μ` a
moment map for `σ` and the metric `g(u, w) = σ(u, J w)`, the function
`s ↦ μ (C.expI (s • η) • p) ξ` has derivative `-⟪X_ξ, X_η⟫` at time `t`, both fundamental
vector fields taken at the point `C.expI (t • η) • p`. -/
theorem hasDerivAt_moment_apply_expI [ContMDiffSMul IC I' ∞ Gc M]
    {C : LieComplexification I G IC Gc} (h : IsComplexifiedAction C J)
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w))
    (ξ η : GroupLieAlgebra I G) (p : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ μ (C.expI (s • η) • p) ξ)
      (-⟪fundamentalVectorField I' ξ (C.expI (t • η) • p),
        fundamentalVectorField I' η (C.expI (t • η) • p)⟫) t := by
  have hd : MDifferentiableAt I' 𝓘(ℝ) (fun y ↦ μ y ξ) (C.expI (t • η) • p) :=
    (hμ.contMDiff_of_neg ξ).mdifferentiableAt (by simp)
  have hD := Manifold.hasDerivAt_comp_curve hd (h.isMIntegralCurve_expI_smul η p t)
  rwa [← Manifold.inner_mgradient, mgradient_moment_apply hμ hg, inner_neg_left,
    SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hg] at hD

/-- **The derivative of `⟨μ, ξ⟩` along `exp(itξ)`.** For a complexified action, with `-μ` a
moment map for `σ` and the metric `g(u, w) = σ(u, J w)`, the function
`t ↦ μ (C.expI (t • ξ) • p) ξ` has derivative `-‖X_ξ‖²` at the point `C.expI (t • ξ) • p`. -/
theorem hasDerivAt_moment_expI [ContMDiffSMul IC I' ∞ Gc M] {C : LieComplexification I G IC Gc}
    (h : IsComplexifiedAction C J)
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w))
    (ξ : GroupLieAlgebra I G) (p : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ μ (C.expI (s • ξ) • p) ξ)
      (-‖fundamentalVectorField I' ξ (C.expI (t • ξ) • p)‖ ^ 2) t := by
  simpa only [real_inner_self_eq_norm_sq] using hasDerivAt_moment_apply_expI h hμ hg ξ ξ p t

/-- **`⟨μ, ξ⟩` decreases along `exp(itξ)`.** For a complexified action, with `-μ` a moment map
for `σ` and the metric `g(u, w) = σ(u, J w)`, the function `t ↦ μ (C.expI (t • ξ) • p) ξ` is
antitone. -/
theorem antitone_moment_expI [ContMDiffSMul IC I' ∞ Gc M] {C : LieComplexification I G IC Gc}
    (h : IsComplexifiedAction C J)
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w))
    (ξ : GroupLieAlgebra I G) (p : M) :
    Antitone fun t : ℝ ↦ μ (C.expI (t • ξ) • p) ξ :=
  antitone_of_hasDerivAt_nonpos (hasDerivAt_moment_expI h hμ hg ξ p)
    fun _ ↦ neg_nonpos.2 (sq_nonneg _)

/-- **`⟨μ, ξ⟩` is positive at `exp(-iξ) p` when `μ p = 0`.** For a complexified action, with `-μ` a
moment map for `σ` and the metric `g(u, w) = σ(u, J w)`, let `μ p = 0` and let the fundamental
vector field of `ξ` not vanish at `p`. Then `0 < μ (C.expI (-ξ) • p) ξ`. -/
theorem moment_expI_neg_smul_apply_pos [ContMDiffSMul IC I' ∞ Gc M]
    {C : LieComplexification I G IC Gc} (h : IsComplexifiedAction C J)
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) {p : M} (hp : μ p = 0)
    {ξ : GroupLieAlgebra I G} (hξ : fundamentalVectorField I' ξ p ≠ 0) :
    0 < μ (C.expI (-ξ) • p) ξ := by
  -- `t ↦ -μ (C.expI (t • ξ) • p) ξ` vanishes at `0` with derivative `‖X_ξ p‖² > 0` there, so
  -- `μ (C.expI (t • ξ) • p) ξ` is positive just left of `0`; it is antitone in `t`.
  have hD := hasDerivAt_moment_expI h hμ hg ξ p 0
  rw [zero_smul, C.expI_zero, one_smul] at hD
  have h0 : μ (C.expI ((0 : ℝ) • ξ) • p) ξ = 0 := by
    rw [zero_smul, C.expI_zero, one_smul, hp, LinearMap.zero_apply]
  have hpos : 0 < -(-‖fundamentalVectorField I' ξ p‖ ^ 2) := by
    rw [neg_neg]
    exact pow_pos (norm_pos_iff.2 hξ) 2
  obtain ⟨t, ht, hts⟩ := ((hD.neg.hasDerivWithinAt (s := Set.Iio 0)).eventually_nhdsLT_lt_of_pos
    hpos |>.and (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))).exists
  simp only [Pi.neg_apply, h0, neg_zero, neg_lt_zero] at ht
  have hanti := antitone_moment_expI h hμ hg ξ p hts.1.le
  simp only [neg_one_smul] at hanti
  exact ht.trans_le hanti

/-- **The curves `exp(itξ) p` are the negative gradient lines of `⟨μ, ξ⟩`.** For a complexified
action on a Hausdorff manifold without boundary, with `-μ` a moment map for `σ` and the `C¹` metric
`g(u, w) = σ(u, J w)`, the maximal
integral curve of `-grad ⟨μ, ξ⟩` through `p` is `t ↦ C.expI (t • ξ) • p`. -/
theorem maximalIntegralCurve_neg_mgradient_moment [T2Space M] [BoundarylessManifold I' M]
    [ContMDiffSMul IC I' ∞ Gc M]
    [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)]
    {C : LieComplexification I G IC Gc} (h : IsComplexifiedAction C J)
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w))
    (ξ : GroupLieAlgebra I G) (p : M) :
    maximalIntegralCurve (-Manifold.mgradient I' fun y ↦ μ y ξ) p =
      fun t : ℝ ↦ C.expI (t • ξ) • p := by
  have hf : ContMDiff I' 𝓘(ℝ) 2 fun y ↦ μ y ξ := (hμ.contMDiff_of_neg ξ).of_le (by simp)
  have hv : -Manifold.mgradient I' (fun y ↦ μ y ξ) =
      fun x ↦ J x (fundamentalVectorField I' ξ x) := by
    funext x
    rw [Pi.neg_apply, mgradient_moment_apply hμ hg, neg_neg]
  have hγ := h.isMIntegralCurve_expI_smul ξ p
  rw [← hv] at hγ
  funext t
  simpa using hγ.maximalIntegralCurve_eq (Manifold.contMDiff_neg_mgradient_one hf) t

/-- **`⟨μ, ξ⟩` stays constant along `exp(itξ)` only at a fixed point.** For a complexified
action, with `-μ` a moment map for `σ` and the metric `g(u, w) = σ(u, J w)`: if
`μ x ξ ≤ μ (C.expI ξ • x) ξ`, then `C.expI ξ` fixes `x`. -/
theorem expI_smul_eq_self_of_moment_apply_le [ContMDiffSMul IC I' ∞ Gc M]
    {C : LieComplexification I G IC Gc} (h : IsComplexifiedAction C J)
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w))
    {ξ : GroupLieAlgebra I G} {x : M} (hle : μ x ξ ≤ μ (C.expI ξ • x) ξ) :
    C.expI ξ • x = x := by
  -- `t ↦ μ (C.expI (t • ξ) • x) ξ` is antitone and does not drop from `0` to `1`, so it is
  -- constant on `[0, 1]` and its derivative `-‖X_ξ‖²` vanishes there; the curve, of velocity
  -- `J X_ξ`, is then constant.
  have hanti := antitone_moment_expI h hμ hg ξ x
  have hf0 : μ (C.expI ((0 : ℝ) • ξ) • x) ξ = μ x ξ := by
    rw [zero_smul, C.expI_zero, one_smul]
  have hf1 : μ (C.expI ((1 : ℝ) • ξ) • x) ξ = μ x ξ :=
    le_antisymm (hf0 ▸ hanti zero_le_one) (by rwa [one_smul])
  -- The fundamental vector field of `ξ` vanishes along the curve on `[0, 1]`.
  have hX (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      fundamentalVectorField I' ξ (C.expI (t • ξ) • x) = 0 := by
    have hD := hasDerivAt_moment_expI h hμ hg ξ x t
    have hft : μ (C.expI (t • ξ) • x) ξ = μ x ξ :=
      le_antisymm (hf0 ▸ hanti ht.1) (hf1 ▸ hanti ht.2)
    have h0 : -‖fundamentalVectorField I' ξ (C.expI (t • ξ) • x)‖ ^ 2 = 0 := by
      rcases ht.2.lt_or_eq with ht1 | rfl
      · -- Left of `1` the function stays above its value at `t`.
        refine IsLocalMin.hasDerivAt_eq_zero ?_ hD
        filter_upwards [Iio_mem_nhds ht1] with s hs
        exact (hft.trans hf1.symm).trans_le (hanti (Set.mem_Iio.1 hs).le)
      · -- Right of `0` the function stays below its value at `1`.
        refine IsLocalMax.hasDerivAt_eq_zero ?_ hD
        filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
        exact (hanti (Set.mem_Ioi.1 hs).le).trans_eq (hf0.trans hft.symm)
    simpa using h0
  have hconst := (convex_Icc (0 : ℝ) 1).apply_eq_of_hasMFDerivWithinAt_zero (J := I')
    (g := fun t : ℝ ↦ C.expI (t • ξ) • x) (fun t ht ↦ ?_) (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)
  · simpa only [zero_smul, C.expI_zero, one_smul] using hconst.symm
  · have hγ := (h.isMIntegralCurve_expI_smul ξ x t).hasMFDerivWithinAt (s := Set.Icc 0 1)
    beta_reduce at hγ
    rwa [hX t ht, map_zero, ContinuousLinearMap.smulRight_zero] at hγ

end Gradient

/-! ### The Kempf–Ness one-form is closed -/

section Closed

open _root_.Bundle
open scoped RealInnerProductSpace GroupLieAlgebra

variable [FiniteDimensional ℝ E] [CompleteSpace E']
  [ContMDiffSMul I I' ∞ G M] [ContMDiffSMul IC I' ∞ Gc M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {C : LieComplexification I G IC Gc}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [IsManifold I' ∞ M] [MulAction G M] [CompleteSpace E'] [ContMDiffSMul I I' ∞ G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)] in
/-- The Kempf–Ness one-form along a map into `Gc` is differentiable: for a smooth map
`γ : F → Gc` from a normed space and a direction `v`, the function
`z ↦ μ ((γ z)⁻¹ • p) (C.im (d(L_{(γ z)⁻¹})(dγ_z v)))` is differentiable when `Gc` acts smoothly
and each component `x ↦ μ x ξ` of `μ` is smooth. -/
theorem differentiable_moment_inv_smul_im_mfderiv
    (hμ : ∀ ξ, ContMDiff I' 𝓘(ℝ) ∞ fun x ↦ μ x ξ) (p : M) {γ : F → Gc}
    (hγ : ContMDiff 𝓘(ℝ, F) IC ∞ γ) (v : F) :
    Differentiable ℝ fun z ↦ μ ((γ z)⁻¹ • p)
      (C.im (mfderiv IC IC ((γ z)⁻¹ * ·) (γ z) (mfderiv 𝓘(ℝ, F) IC γ z v))) := by
  have := C.finiteDimensional
  -- The function pairs a smooth family of covectors with `C.im` of the left-trivialized
  -- derivative of `γ`.
  have hx : ContMDiff 𝓘(ℝ, F) I' ∞ fun z ↦ (γ z)⁻¹ • p :=
    ((contMDiff_inv IC ∞).comp hγ).smul contMDiff_const
  refine differentiable_dual_comp_apply (fun ξ ↦ (hμ ξ).mdifferentiable (by simp))
    (hx.mdifferentiable (by simp))
    ((LinearMap.toContinuousLinearMap C.im).differentiable.comp
      (differentiable_mfderiv_inv_mul_mfderiv hγ v))

/-- **The Kempf–Ness one-form is closed along maps into `Gc`.** Let the action of `Gc` be a
complexified action, let `-μ` be an equivariant moment map for `σ`, and let the metric be
`g(u, w) = σ(u, J w)`. For a smooth map `γ : F → Gc` from a normed space, write
`a_u z = d(L_{(γ z)⁻¹})(dγ_z u)` for the left-trivialized derivative of `γ` in the direction `u`,
and `A_u z = μ ((γ z)⁻¹ • p) (C.im (a_u z))`. Then `∂_v A_w = ∂_w A_v`: the one-form
`ĝ ↦ μ (g⁻¹ • p) (C.im (g⁻¹ ĝ))` on `Gc` pulls back along `γ` to a closed form. For
`F = ℝ × ℝ` and the coordinate directions this is `∂_s A = ∂_t B`, with `A` built from the
derivative in `t` and `B` from that in `s`. -/
theorem fderiv_moment_inv_smul_im_comm (h : IsComplexifiedAction C J)
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w))
    (p : M) {γ : F → Gc} (hγ : ContMDiff 𝓘(ℝ, F) IC ∞ γ) (y v w : F) :
    fderiv ℝ (fun z ↦ μ ((γ z)⁻¹ • p)
        (C.im (mfderiv IC IC ((γ z)⁻¹ * ·) (γ z) (mfderiv 𝓘(ℝ, F) IC γ z w)))) y v =
      fderiv ℝ (fun z ↦ μ ((γ z)⁻¹ • p)
        (C.im (mfderiv IC IC ((γ z)⁻¹ * ·) (γ z) (mfderiv 𝓘(ℝ, F) IC γ z v)))) y w := by
  have := C.finiteDimensional
  -- The left trivializations of the derivatives of `γ` are the left Maurer–Cartan form along `γ`.
  set θ := leftMaurerCartanForm IC Gc
  set a : F → F → GroupLieAlgebra IC Gc := fun u z ↦ θ.val (γ z) ![mfderiv 𝓘(ℝ, F) IC γ z u]
  have ha (u z : F) : mfderiv IC IC ((γ z)⁻¹ * ·) (γ z) (mfderiv 𝓘(ℝ, F) IC γ z u) = a u z := by
    simp [a, θ, leftMaurerCartanForm_apply]
  simp only [ha]
  have hμc := hμ.toIsMomentMap.contMDiff_of_neg
  have hx : ContMDiff 𝓘(ℝ, F) I' ∞ fun z ↦ (γ z)⁻¹ • p :=
    ((contMDiff_inv IC ∞).comp hγ).smul contMDiff_const
  have hda (u : F) : Differentiable ℝ (a u) := by
    have hd := differentiable_mfderiv_inv_mul_mfderiv hγ u
    simp only [ha] at hd
    -- `hd` is stated in the model space `EC`, with its norm, which is the norm of the Lie algebra.
    exact hd
  set imL := LinearMap.toContinuousLinearMap C.im
  have hdim (u : F) (r : F) : fderiv ℝ (fun z ↦ C.im (a u z)) y r = C.im (fderiv ℝ (a u) y r) :=
    congr($(imL.fderiv_comp_left (hda u y)) r)
  -- The derivative of the moving point is minus the fundamental vector field of `a u`.
  have hdx (u : F) : mfderiv 𝓘(ℝ, F) I' (fun z ↦ (γ z)⁻¹ • p) y u =
      -(fundamentalVectorField I' (C.re (a u y)) ((γ y)⁻¹ • p) +
        J ((γ y)⁻¹ • p) (fundamentalVectorField I' (C.im (a u y)) ((γ y)⁻¹ • p))) := by
    rw [mfderiv_inv_smul_comp_apply (hγ.mdifferentiableAt (by simp))
      (((ContMDiffSMul.contMDiff_smul_const (n := ∞) p).comp (contMDiff_inv IC ∞)
        ).mdifferentiableAt (by simp)) u, ha, h.fundamentalVectorField_eq_re_add_im]
  set x₀ := (γ y)⁻¹ • p
  have hside (u u' : F) : fderiv ℝ (fun z ↦ μ ((γ z)⁻¹ • p) (C.im (a u' z))) y u =
      μ x₀ (C.im (fderiv ℝ (a u') y u)) +
        σ.eval₂ x₀ (fundamentalVectorField I' (C.im (a u' y)) x₀)
          (fundamentalVectorField I' (C.re (a u y)) x₀) +
        ⟪fundamentalVectorField I' (C.im (a u' y)) x₀,
          fundamentalVectorField I' (C.im (a u y)) x₀⟫ := by
    have hc : DifferentiableAt ℝ (fun z ↦ C.im (a u' z)) y := by
      simpa [imL, Function.comp_def] using imL.differentiableAt.comp y (hda u' y)
    rw [fderiv_dual_comp_apply (fun ξ ↦ (hμc ξ).mdifferentiableAt (by simp))
        (hx.mdifferentiableAt (by simp)) hc u, hdim, hμ.toIsMomentMap.mvfderiv_apply_of_neg,
      InfinitesimalAction.fundamental_apply, hdx, SmoothBundleForm.eval₂_neg_right,
      SmoothBundleForm.eval₂_add_right, hg]
    ring
  have hcoc := SmoothTwoForm.momentCocycle_eq_zero_iff.1 (hμ.momentCocycle_eq_zero x₀)
  simp only [InfinitesimalAction.fundamental_apply] at hcoc
  -- The structure equation, read through `C.im` and `μ x₀`.
  have hs0 : fderiv ℝ (a w) y v - fderiv ℝ (a v) y w = -⁅a v y, a w y⁆ := by
    have h := fderiv_leftMaurerCartanForm_mfderiv_sub hγ y v w
    rwa [GroupLieAlgebra.bracketL_apply, tangentSpaceCastModel_apply,
      tangentSpaceCastModel_symm_apply, tangentSpaceCastModel_symm_apply] at h
  have hs := congrArg (fun ξ ↦ μ x₀ (C.im ξ)) hs0
  simp only [map_sub, map_neg, LieComplexification.im_lie, map_add] at hs
  rw [hside, hside, hcoc, hcoc, real_inner_comm, ← lie_skew (C.im (a w y))]
  simp only [LinearMap.neg_apply, map_neg]
  linarith

end Closed

/-! ### The infinitesimal stabilizer at a zero of the moment map -/

section Stabilizer

open _root_.Bundle
open scoped RealInnerProductSpace

variable [FiniteDimensional ℝ E] [CompleteSpace E']
  [ContMDiffSMul I I' ∞ G M] [ContMDiffSMul IC I' ∞ Gc M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {C : LieComplexification I G IC Gc}

/-- **The orbit through a zero of the moment map is isotropic.** If `-μ` is an equivariant moment
map for `σ`, the metric is `g(u, w) = σ(u, J w)` and `μ x = 0`, then `X_ξ x` and `J x (X_η x)`
are orthogonal for all `ξ, η`. -/
theorem inner_fundamentalVectorField_almostComplex_eq_zero_of_moment_eq_zero
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) {x : M} (hx : μ x = 0)
    (ξ η : GroupLieAlgebra I G) :
    ⟪fundamentalVectorField I' ξ x, J x (fundamentalVectorField I' η x)⟫ = 0 := by
  have hcoc := SmoothTwoForm.momentCocycle_eq_zero_iff.1 (hμ.momentCocycle_eq_zero x) η ξ
  simp only [InfinitesimalAction.fundamental_apply, hx, neg_zero, LinearMap.zero_apply] at hcoc
  rw [real_inner_comm, SmoothAlmostComplexStructure.inner_apply_left_of_inner_eq hg]
  exact hcoc

/-- **The infinitesimal stabilizer in `Gc` at a zero of the moment map.** For a complexified
action, with `-μ` an equivariant moment map for `σ` and the metric `g(u, w) = σ(u, J w)`, let
`μ q = 0`. Then the fundamental vector field of `ζ` in the Lie algebra of `Gc` vanishes at `q`
exactly when the fundamental vector fields of `C.re ζ` and of `C.im ζ` for the action of `G` both
vanish at `q`. -/
theorem IsComplexifiedAction.fundamentalVectorField_eq_zero_iff_of_moment_eq_zero
    (h : IsComplexifiedAction C J) (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) {q : M} (hq : μ q = 0)
    (ζ : GroupLieAlgebra IC Gc) :
    fundamentalVectorField I' ζ q = 0 ↔
      fundamentalVectorField I' (C.re ζ) q = 0 ∧ fundamentalVectorField I' (C.im ζ) q = 0 := by
  rw [h.fundamentalVectorField_eq_re_add_im]
  set u := fundamentalVectorField I' (C.re ζ) q
  set v := fundamentalVectorField I' (C.im ζ) q
  refine ⟨fun h0 ↦ ?_, fun ⟨hu, hv⟩ ↦ by simp [hu, hv]⟩
  -- At a zero of `μ` the orbit of `G` is isotropic, so `u` and `J v` are orthogonal.
  have horth : ⟪u, J q v⟫ = 0 :=
    inner_fundamentalVectorField_almostComplex_eq_zero_of_moment_eq_zero hμ hg hq _ _
  have hu : u = 0 := by
    have := congrArg (fun w ↦ ⟪u, w⟫) h0
    rw [inner_add_right, horth, add_zero, inner_zero_right] at this
    exact inner_self_eq_zero.1 this
  refine ⟨hu, ?_⟩
  rw [hu, zero_add] at h0
  simpa [SmoothAlmostComplexStructure.apply_apply] using congrArg (J q) h0

/-- **Discreteness of the stabilizer in `Gc` at a zero of the moment map.** For a complexified
action, with `-μ` an equivariant moment map for `σ` and the metric `g(u, w) = σ(u, J w)`, let
`μ q = 0`. Then the stabilizer of `q` in `Gc` is discrete exactly when `ξ = 0` is the only
element of the Lie algebra of `G` whose fundamental vector field vanishes at `q`. -/
theorem IsComplexifiedAction.discreteTopology_stabilizer_iff_of_moment_eq_zero [T2Space M]
    [BoundarylessManifold I' M] (h : IsComplexifiedAction C J)
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) {q : M} (hq : μ q = 0) :
    DiscreteTopology (MulAction.stabilizer Gc q) ↔
      ∀ ξ : GroupLieAlgebra I G, fundamentalVectorField I' ξ q = 0 → ξ = 0 := by
  have := C.finiteDimensional
  rw [Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := IC) (I' := I'),
    LieSubalgebra.eq_bot_iff]
  simp only [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply]
  refine ⟨fun H ξ hξ ↦ C.lieMap_injective ?_, fun H ζ hζ ↦ ?_⟩
  · rw [map_zero]
    exact H _ (by rw [h.fundamentalVectorField_lieMap]; exact hξ)
  · obtain ⟨hre, him⟩ :=
      (h.fundamentalVectorField_eq_zero_iff_of_moment_eq_zero hμ hg hq ζ).1 hζ
    rw [← C.lieMap_re_add_cplx_lieMap_im ζ, H _ hre, H _ him, map_zero, map_zero, add_zero]

end Stabilizer

/-! ### The example: `ℂˣ` acting on `ℂ` -/

section Circle

open Complex

/-- **`ℂˣ` acting on `ℂ` is a complexified action.** The action of `ℂˣ` on `ℂ` by multiplication,
with the almost complex structure of `ℂ` given by multiplication by `i`
(`SmoothAlmostComplexStructure.ofComplexManifold`), is a complexified action of the rotation
action of `Circle`, for the complexification `LieComplexification.circle`. -/
theorem isComplexifiedAction_circle :
    IsComplexifiedAction LieComplexification.circle
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) where
  toHom_smul u z := by
    rw [Units.smul_def, LieComplexification.circle_toHom, Circle.coe_contMDiffToUnits_apply,
      Circle.smul_def]
  fundamentalVectorField_cplx ξ z := by
    -- The orbit map of `z` is holomorphic, so its real differential commutes with `i`.
    have hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun g : ℂˣ ↦ g • z) 1 :=
      (ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := 1)
        z).mdifferentiableAt one_ne_zero
    rw [fundamentalVectorField_apply, fundamentalVectorField_apply,
      LieComplexification.circle_cplx, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    -- The two sides are `i` times the same vector, at the points `1 • z` and `z`.
    exact (hf.mfderiv_ofComplexManifold_apply _).trans
      ((SmoothAlmostComplexStructure.ofComplexManifold_apply _ _).trans
        (SmoothAlmostComplexStructure.ofComplexManifold_apply _ _).symm)

end Circle

end SymplecticGeometry
