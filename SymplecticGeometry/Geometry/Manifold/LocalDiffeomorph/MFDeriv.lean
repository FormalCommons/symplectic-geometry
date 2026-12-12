/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The differential of the inverse of a partial diffeomorphism

At a point `y` of the target of a partial diffeomorphism `Φ`, the differential of `Φ.symm` at `y`
and that of `Φ` at `Φ.symm y` are mutually inverse (Tau Ceti's
`PartialDiffeomorph.mfderiv_symm_apply_mfderiv_apply` and
`PartialDiffeomorph.mfderiv_apply_mfderiv_symm_apply`), so together they form one continuous
linear equivalence.

For a partial diffeomorphism `Φ` into a normed space `E` and a chart of a manifold modelled on
`E`, the transitions between them, in both directions, are smooth with derivatives of nonzero
determinant on their sources. Smoothness is Tau Ceti's
`OpenPartialHomeomorph.contDiffOn_symm_trans_of_contMDiffOn`, and the determinants are Tau
Ceti's `TauCeti.det_fderiv_symm_trans_ne_zero`, since `Φ` lies in the maximal atlas of the
manifold. For a partial diffeomorphism `Φ` from a normed space to such a manifold, `Φ` followed
by a chart is smooth on its source and its inverse on its target, by Tau Ceti's
`OpenPartialHomeomorph.contDiffOn_symm_trans_and_symm_of_contMDiffOn`.

For a partial diffeomorphism `Φ` from a manifold into a normed space, the derivative of
`g ∘ Φ.symm` is the differential of `g` composed with that of `Φ.symm`, for any `g` into a normed
space, differentiable or not: `Φ.symm` is a local diffeomorphism at each point of the target of
`Φ` (Mathlib's `PartialDiffeomorph.isLocalDiffeomorphAt`), so this is Tau Ceti's chain rule
`IsLocalDiffeomorphAt.mfderiv_comp`. A chart `e` of the maximal atlas of a manifold modelled on
`E` is such a partial diffeomorphism (Tau Ceti's `OpenPartialHomeomorph.toPartialDiffeomorph`),
so the same rule for `f ∘ e.symm` is a corollary. With Tau Ceti's
`PartialDiffeomorph.mfderiv_symm_apply_mfderiv_apply`, it also gives the differential of any `f`
at a point `x` of the source of `Φ` as the derivative of `f ∘ Φ.symm` at `Φ x` after the
differential of `Φ` at `x`. The same rule of Tau Ceti, at a point of the source of a partial
diffeomorphism `Φ` from a normed space into `M`, gives the derivative of `g ∘ Φ`.

For two `C^n` partial diffeomorphisms `Φ` and `Ψ` from a manifold into normed spaces, the
transition `Ψ ∘ Φ⁻¹` is `C^n` on its source and, for `n ≠ 0`, differentiable there, with the
chain rule `dΨ = dτ ∘ dΦ` at the points of its source. If `Φ` and `Ψ` take values in the same
space and pull a form `B` there back to the same form on the tangent space at `Φ⁻¹ w`, the
derivative of the transition at `w` preserves `B`. The proof of this last fact follows that of
Tau Ceti's `PartialDiffeomorph.inner_fderiv_comp_symm`, with `B` in place of the inner product.

If the differential of `Φ` carries a field `A` of linear maps of the tangent spaces to a field
`B` on the source, that of `Φ⁻¹` carries `B` to `A` on the target. The proof adapts that of Tau
Ceti's `PartialDiffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`, from vector fields to
fields of linear maps of the tangent spaces; its one new step writes the tangent vector at the
image point as the image of a tangent vector at the source point.

## Main definitions

* `PartialDiffeomorph.mfderivSymmEquiv`: the differential of `Φ.symm` at a point `y` of the target,
  as a continuous linear equivalence whose inverse is the differential of `Φ` at `Φ.symm y`.
* `PartialDiffeomorph.mfderivSymmEquivOrAt`: the same equivalences at the points of the target,
  extended to all of `N` by the value at a fixed point of the target, for families that must be
  indexed by every point.

## Main results

* `PartialDiffeomorph.toOpenPartialHomeomorph_mdifferentiable`: `Φ` and its inverse are
  differentiable, in the sense of `OpenPartialHomeomorph.MDifferentiable`.
* `PartialDiffeomorph.mfderiv_symm_apply_mfderiv_apply_of_mem_target`: for `y` in the target of
  `Φ`, `d(Φ⁻¹)_y ∘ dΦ_{Φ⁻¹ y}` is the identity.
* `PartialDiffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply`: if `dΦ` carries a field `A` of
  linear maps to a field `B` on the source of `Φ`, then `d(Φ⁻¹)` carries `B` to `A` on its target.
* `OpenPartialHomeomorph.mfderiv_symm_apply_mfderiv_apply_of_mem_maximalAtlas` and
  `OpenPartialHomeomorph.mfderiv_apply_mfderiv_symm_apply_of_mem_maximalAtlas`: for a chart `e`
  of the `C^1` maximal atlas and `z` in its target, `d(e⁻¹)_z` and `de_{e⁻¹ z}` are mutually
  inverse.
* `OpenPartialHomeomorph.eventuallyEq_of_eventually_mfderiv_apply_eq`: two vector fields whose
  readings in such a chart agree near `e p` agree near `p`.
* `PartialDiffeomorph.isInvertible_fderiv`: a partial diffeomorphism between normed spaces has
  invertible derivative at each point of its source.
* `PartialDiffeomorph.mvfderiv_apply_mfderiv_symm_apply`: for `Φ` into a normed space and `w` in
  its target, `dΦ_{Φ⁻¹ w} ∘ d(Φ⁻¹)_w` is the identity, with `dΦ` read as a map into the space.
* `PartialDiffeomorph.mfderiv_symm_apply_mvfderiv_apply`: for `Φ` into a normed space and `x` in
  its source, `d(Φ⁻¹)_{Φ x} ∘ dΦ_x` is the identity, with `dΦ` read as a map into the space.
* `PartialDiffeomorph.mfderiv_symm_apply_mvfderiv_apply_of_mem_target`: the same at `Φ⁻¹ w`, for
  `w` in the target: `d(Φ⁻¹)_w ∘ dΦ_{Φ⁻¹ w}` is the identity.
* `PartialDiffeomorph.fderiv_comp_symm`: for a partial diffeomorphism `Φ` from `M` into a normed
  space, `n ≠ 0`, and any `g` from `M` into a normed space, the derivative of `g ∘ Φ.symm` is the
  differential of `g` composed with that of `Φ.symm`.
* `PartialDiffeomorph.fderiv_comp_symm_apply`: the same, applied to a vector of `F`.
* `PartialDiffeomorph.fderiv_comp`: for a partial diffeomorphism `Φ` from a normed space into
  `M`, `n ≠ 0`, and any `g` from `M` into a normed space, the derivative of `g ∘ Φ` is the
  differential of `g` composed with that of `Φ`.
* `PartialDiffeomorph.fderiv_comp_eq_of_mfderiv_eq`,
  `PartialDiffeomorph.fderiv_comp_eq_smul_of_mfderiv_eq_smul` and
  `PartialDiffeomorph.fderiv_comp_eq_of_mvfderiv_eq`: for such a `Φ`, maps `f` and `g` whose
  differentials at `Φ x` are equal, or proportional, have derivatives after `Φ` at `x` that are
  equal, or proportional with the same factor.
* `OpenPartialHomeomorph.fderiv_comp_symm_apply_of_mem_maximalAtlas`: its corollary for a chart
  `e` of the `C^n` maximal atlas, `n ≠ 0`, and any `f` into a normed space: the derivative of
  `f ∘ e.symm` is the differential of `f` composed with that of `e.symm`.
* `OpenPartialHomeomorph.mvfderiv_apply_mfderiv_symm_apply_of_mem_maximalAtlas`: for a chart `e`
  of the `C^1` maximal atlas of a manifold modelled on `E` and `z` in its target,
  `de_{e⁻¹ z} ∘ d(e⁻¹)_z` is the identity, with `de` read as a map into `E`.
* `OpenPartialHomeomorph.mfderiv_symm_apply_mvfderiv_apply_of_mem_maximalAtlas`: for such a chart
  `e` and `z` in its target, `d(e⁻¹)_z ∘ de_{e⁻¹ z}` is the identity, with `de` read as a map
  into `E`.
* `PartialDiffeomorph.mvfderiv_apply_eq_fderiv_comp_symm`: for a partial diffeomorphism `Φ` into a
  normed space and any `f` into a normed space, `df_x v` is the derivative of `f ∘ Φ.symm` at
  `Φ x` on `dΦ_x v`.
* `PartialDiffeomorph.contDiffOn_symm_trans_chartAt`,
  `PartialDiffeomorph.contDiffOn_chartAt_symm_trans`,
  `PartialDiffeomorph.det_fderiv_symm_trans_chartAt_ne_zero` and
  `PartialDiffeomorph.det_fderiv_chartAt_symm_trans_ne_zero`: the transitions between `Φ` and a
  chart are smooth, with derivatives of nonzero determinant.
* `PartialDiffeomorph.contDiffOn_trans_chartAt`: for `Φ` from a normed space, `Φ` followed by a
  chart is smooth on its source, and its inverse on its target.
* `PartialDiffeomorph.isInvertible_fderiv_extChartAt_comp_comp`: for `Φ` from a normed space, the
  reading of `Φ` in a chart of the target, after a linear equivalence, has invertible derivative.
* `PartialDiffeomorph.differentiableAt_chartAt_comp` and
  `PartialDiffeomorph.differentiableAt_symm_comp_chartAt_symm`: for `Φ` from a normed space and
  `1 ≤ n`, the readings `e ∘ Φ` and `Φ⁻¹ ∘ e⁻¹` in a chart `e` are differentiable where defined.
* `PartialDiffeomorph.fderiv_comp_eq_fderiv_comp_chartAt_symm_comp` and
  `PartialDiffeomorph.fderiv_comp_chartAt_symm_eq_fderiv_comp_comp`: the chain rules between
  `f ∘ Φ` and the reading `f ∘ e⁻¹` of `f` in a chart `e`.
* `PartialDiffeomorph.continuousAt_fderiv_chartAt_comp_symm` and
  `PartialDiffeomorph.continuousAt_fderiv_symm_comp_chartAt_symm`: the derivatives of `e ∘ Φ` at
  `Φ⁻¹ y` and of `Φ⁻¹ ∘ e⁻¹` at `e y` depend continuously on `y`.
* `PartialDiffeomorph.contDiffOn_symm_trans`, `PartialDiffeomorph.differentiableAt_symm_trans`
  and `PartialDiffeomorph.mvfderiv_eq_fderiv_symm_trans_comp`: the transition between two
  partial diffeomorphisms into normed spaces is smooth, and the chain rule through it.
* `PartialDiffeomorph.apply_fderiv_symm_trans_eq_of_mvfderiv`: the derivative of the transition
  between two partial diffeomorphisms, at a point `w`, preserves a form that both pull back to the
  same form at `Φ⁻¹ w`.
* `PartialDiffeomorph.mpullback_symm_apply`: the pullback of a vector field along `Φ⁻¹` is its
  image under `dΦ` at the points of the target.
* `PartialDiffeomorph.mpullback_apply_symm` and `PartialDiffeomorph.eqOn_mpullback`: the pullback
  of a vector field along `Φ` is its image under `d(Φ⁻¹)` at the points of the target, and a field
  whose image under `dΦ` is `Y` on a set is the pullback of `Y` at the points sent into that set.
* `PartialDiffeomorph.mfderiv_apply_mpullback_apply_symm`: at `Φ⁻¹ y`, for `y` in the target, `dΦ`
  sends the value of the pullback of a vector field `V` to `V y`.
-/

public section

open scoped Manifold Topology

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

section MFDerivSymmEquiv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A partial diffeomorphism of nonzero regularity, as an open partial homeomorphism, is
differentiable together with its inverse. -/
theorem toOpenPartialHomeomorph_mdifferentiable (Φ : PartialDiffeomorph I J M N n) (hn : n ≠ 0) :
    Φ.toOpenPartialHomeomorph.MDifferentiable I J :=
  ⟨Φ.mdifferentiableOn hn, Φ.symm.mdifferentiableOn hn⟩

/-- At a point `y` of the target of a partial diffeomorphism `Φ` of nonzero regularity, the
differential of `Φ.symm` at `y` undoes the differential of `Φ` at `Φ.symm y`. -/
theorem mfderiv_symm_apply_mfderiv_apply_of_mem_target (Φ : PartialDiffeomorph I J M N n)
    (hn : n ≠ 0) {y : N} (hy : y ∈ Φ.target) (v : TangentSpace I (Φ.symm y)) :
    mfderiv J I Φ.symm y (mfderiv I J Φ (Φ.symm y) v) = v := by
  have h := Φ.mfderiv_symm_apply_mfderiv_apply hn (Φ.map_target hy) v
  rwa [Φ.right_inv hy] at h

/-- If the differential of a partial diffeomorphism `Φ` of nonzero regularity carries a field `A`
of linear maps of the tangent spaces of `M` to a field `B` of linear maps of those of `N` at each
point of its source, then the differential of `Φ.symm` carries `B` to `A` at each point of its
target. -/
theorem mfderiv_symm_apply_eq_of_mfderiv_apply (Φ : PartialDiffeomorph I J M N n) (hn : n ≠ 0)
    {A : (x : M) → TangentSpace I x →L[𝕜] TangentSpace I x}
    {B : (y : N) → TangentSpace J y →L[𝕜] TangentSpace J y}
    (hAB : ∀ x ∈ Φ.source, ∀ v, mfderiv I J Φ x (A x v) = B (Φ x) (mfderiv I J Φ x v))
    {y : N} (hy : y ∈ Φ.target) (w : TangentSpace J y) :
    mfderiv J I Φ.symm y (B y w) = A (Φ.symm y) (mfderiv J I Φ.symm y w) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Φ.source, Φ x = y := ⟨_, Φ.map_target hy, Φ.right_inv hy⟩
  -- `w` is the image under `dΦ_x` of a tangent vector at `x`.
  obtain ⟨v, rfl⟩ := (Φ.isInvertible_mfderiv hn hx).surjective w
  rw [← hAB x hx v, Φ.mfderiv_symm_apply_mfderiv_apply hn hx,
    Φ.mfderiv_symm_apply_mfderiv_apply hn hx]
  -- The tangent spaces at `x` and at `Φ⁻¹ (Φ x) = x` are both the model space `E`.
  exact congrArg (fun z ↦ (A z v : E)) (Φ.left_inv hx).symm

/-- For a point `y` of the target of a partial diffeomorphism `Φ` of nonzero regularity, the
differential of `Φ.symm` at `y`, as a continuous linear equivalence from the tangent space at `y`
to the tangent space at `Φ.symm y`. Its inverse is the differential of `Φ` at `Φ.symm y`
(`PartialDiffeomorph.coe_mfderivSymmEquiv_symm`). -/
noncomputable def mfderivSymmEquiv (Φ : PartialDiffeomorph I J M N n) (hn : n ≠ 0) {y : N}
    (hy : y ∈ Φ.target) : TangentSpace J y ≃L[𝕜] TangentSpace I (Φ.symm y) :=
  .ofContinuousLinearMap (mfderiv J I Φ.symm y) (mfderiv I J Φ (Φ.symm y))
    (ContinuousLinearMap.ext (Φ.mfderiv_symm_apply_mfderiv_apply_of_mem_target hn hy))
    (ContinuousLinearMap.ext (Φ.mfderiv_apply_mfderiv_symm_apply hn hy))

@[simp]
theorem coe_mfderivSymmEquiv (Φ : PartialDiffeomorph I J M N n) (hn : n ≠ 0) {y : N}
    (hy : y ∈ Φ.target) : ⇑(Φ.mfderivSymmEquiv hn hy) = mfderiv J I Φ.symm y :=
  (rfl)

@[simp]
theorem coe_mfderivSymmEquiv_symm (Φ : PartialDiffeomorph I J M N n) (hn : n ≠ 0) {y : N}
    (hy : y ∈ Φ.target) : ⇑(Φ.mfderivSymmEquiv hn hy).symm = mfderiv I J Φ (Φ.symm y) :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_mfderivSymmEquiv (Φ : PartialDiffeomorph I J M N n) (hn : n ≠ 0)
    {y : N} (hy : y ∈ Φ.target) :
    (Φ.mfderivSymmEquiv hn hy : TangentSpace J y →L[𝕜] TangentSpace I (Φ.symm y)) =
      mfderiv J I Φ.symm y :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_mfderivSymmEquiv_symm (Φ : PartialDiffeomorph I J M N n)
    (hn : n ≠ 0) {y : N} (hy : y ∈ Φ.target) :
    ((Φ.mfderivSymmEquiv hn hy).symm : TangentSpace I (Φ.symm y) →L[𝕜] TangentSpace J y) =
      mfderiv I J Φ (Φ.symm y) :=
  (rfl)

/-- The differential of `Φ.symm`, as a continuous linear equivalence, at each point `y` of the
target of a partial diffeomorphism `Φ` of nonzero regularity, and its differential at a fixed
point `y₀` of the target at the points outside it: a family of equivalences
`T_y N ≃L T_{Φ.symm y} M` indexed by all of `N`, which agrees with the differential of `Φ.symm`
on the target (`PartialDiffeomorph.toContinuousLinearMap_mfderivSymmEquivOrAt`). The tangent
spaces are those of the model spaces at every point, so the value at `y₀` has the right type. -/
noncomputable def mfderivSymmEquivOrAt (Φ : PartialDiffeomorph I J M N n) (hn : n ≠ 0) {y₀ : N}
    (hy₀ : y₀ ∈ Φ.target) (y : N) : TangentSpace J y ≃L[𝕜] TangentSpace I (Φ.symm y) :=
  open scoped Classical in
  if hy : y ∈ Φ.target then Φ.mfderivSymmEquiv hn hy else (Φ.mfderivSymmEquiv hn hy₀ :)

/-- At a point `y` of the target, `Φ.mfderivSymmEquivOrAt hn hy₀ y` is
`Φ.mfderivSymmEquiv hn hy`. -/
@[simp]
theorem mfderivSymmEquivOrAt_of_mem (Φ : PartialDiffeomorph I J M N n) (hn : n ≠ 0) {y₀ : N}
    (hy₀ : y₀ ∈ Φ.target) {y : N} (hy : y ∈ Φ.target) :
    Φ.mfderivSymmEquivOrAt hn hy₀ y = Φ.mfderivSymmEquiv hn hy := by
  simp [mfderivSymmEquivOrAt, hy]

/-- At a point `y` outside the target, `Φ.mfderivSymmEquivOrAt hn hy₀ y` is the differential of
`Φ.symm` at `y₀`, as an equivalence. -/
theorem mfderivSymmEquivOrAt_of_notMem (Φ : PartialDiffeomorph I J M N n) (hn : n ≠ 0)
    {y₀ : N} (hy₀ : y₀ ∈ Φ.target) {y : N} (hy : y ∉ Φ.target) :
    Φ.mfderivSymmEquivOrAt hn hy₀ y = (Φ.mfderivSymmEquiv hn hy₀ :) := by
  unfold mfderivSymmEquivOrAt
  exact dite_eq_right hy

/-- At a point of the target, `Φ.mfderivSymmEquivOrAt hn hy₀` is the differential of `Φ.symm`. -/
theorem toContinuousLinearMap_mfderivSymmEquivOrAt (Φ : PartialDiffeomorph I J M N n)
    (hn : n ≠ 0) {y₀ : N} (hy₀ : y₀ ∈ Φ.target) {y : N} (hy : y ∈ Φ.target) :
    (Φ.mfderivSymmEquivOrAt hn hy₀ y : TangentSpace J y →L[𝕜] TangentSpace I (Φ.symm y)) =
      mfderiv J I Φ.symm y := by
  rw [Φ.mfderivSymmEquivOrAt_of_mem hn hy₀ hy, toContinuousLinearMap_mfderivSymmEquiv]

end MFDerivSymmEquiv

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of a partial diffeomorphism of nonzero regularity between normed spaces is
invertible at each point of its source. -/
theorem isInvertible_fderiv (Φ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, F) E F n) (hn : n ≠ 0) {x : E}
    (hx : x ∈ Φ.source) : (fderiv 𝕜 Φ x).IsInvertible := by
  have := Φ.isInvertible_mfderiv hn hx
  rwa [mfderiv_eq_fderiv] at this

end NormedSpace

section CompSymm

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- For a partial diffeomorphism `Φ` of nonzero regularity from `M` into a normed space `F` and a
point `w` of its target, the differential of `Φ` at `Φ.symm w`, as a map into `F`, undoes the
differential of `Φ.symm` at `w`. -/
theorem mvfderiv_apply_mfderiv_symm_apply (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n) (hn : n ≠ 0)
    {w : F} (hw : w ∈ Φ.target) (u : F) :
    mvfderiv I Φ (Φ.symm w) (mfderiv 𝓘(𝕜, F) I Φ.symm w u) = u := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact Φ.mfderiv_apply_mfderiv_symm_apply hn hw u

/-- For a partial diffeomorphism `Φ` of nonzero regularity from `M` into a normed space `F` and a
point `x` of its source, the differential of `Φ.symm` at `Φ x` undoes the differential of `Φ` at
`x`, read as a map into `F`. -/
theorem mfderiv_symm_apply_mvfderiv_apply (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n) (hn : n ≠ 0)
    {x : M} (hx : x ∈ Φ.source) (v : TangentSpace I x) :
    mfderiv 𝓘(𝕜, F) I Φ.symm (Φ x) (mvfderiv I Φ x v) = v := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact Φ.mfderiv_symm_apply_mfderiv_apply hn hx v

/-- For a partial diffeomorphism `Φ` of nonzero regularity from `M` into a normed space `F` and a
point `w` of its target, the differential of `Φ.symm` at `w` undoes the differential of `Φ` at
`Φ.symm w`, read as a map into `F`. -/
theorem mfderiv_symm_apply_mvfderiv_apply_of_mem_target (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n)
    (hn : n ≠ 0) {w : F} (hw : w ∈ Φ.target) (v : TangentSpace I (Φ.symm w)) :
    mfderiv 𝓘(𝕜, F) I Φ.symm w (mvfderiv I Φ (Φ.symm w) v) = v := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact Φ.mfderiv_symm_apply_mfderiv_apply_of_mem_target hn hw v

/-- **The derivative of a map read through a partial diffeomorphism.** For a partial
diffeomorphism `Φ` from `M` into a normed space `F`, of nonzero regularity, and `w` in its target,
the derivative of `g ∘ Φ.symm` at `w` is the differential of `g` at `Φ.symm w` composed with that
of `Φ.symm` at `w`, for any map `g` from `M` into a normed space, differentiable or not. -/
theorem fderiv_comp_symm (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n) (hn : n ≠ 0) (g : M → G)
    {w : F} (hw : w ∈ Φ.target) :
    fderiv 𝕜 (g ∘ Φ.symm) w =
      (mfderiv I 𝓘(𝕜, G) g (Φ.symm w)).comp (mfderiv 𝓘(𝕜, F) I Φ.symm w) := by
  have h := (Φ.symm.isLocalDiffeomorphAt _ _ _ (by simpa using hw)).mfderiv_comp (I' := 𝓘(𝕜, G))
    hn g
  rwa [mfderiv_eq_fderiv] at h

/-- **The derivative of a map composed with a partial diffeomorphism.** For a partial
diffeomorphism `Φ` from a normed space `F` into `M`, of nonzero regularity, and `x` in its source,
the derivative of `g ∘ Φ` at `x` is the differential of `g` at `Φ x` composed with that of `Φ` at
`x`, for any map `g` from `M` into a normed space, differentiable or not. -/
theorem fderiv_comp (Φ : PartialDiffeomorph 𝓘(𝕜, F) I F M n) (hn : n ≠ 0) (g : M → G)
    {x : F} (hx : x ∈ Φ.source) :
    fderiv 𝕜 (g ∘ Φ) x = (mfderiv I 𝓘(𝕜, G) g (Φ x)).comp (mfderiv 𝓘(𝕜, F) I Φ x) := by
  have h := (Φ.isLocalDiffeomorphAt _ _ _ hx).mfderiv_comp (I' := 𝓘(𝕜, G)) hn g
  rwa [mfderiv_eq_fderiv] at h

/-- For a partial diffeomorphism `Φ` from a normed space `F` into `M`, of nonzero regularity, and
`x` in its source, two maps `f` and `g` from `M` into a normed space whose differentials at `Φ x`
agree have the same derivative after composition with `Φ` at `x`. -/
theorem fderiv_comp_eq_of_mfderiv_eq (Φ : PartialDiffeomorph 𝓘(𝕜, F) I F M n) (hn : n ≠ 0)
    {f g : M → G} {x : F} (hx : x ∈ Φ.source)
    (h : mfderiv I 𝓘(𝕜, G) f (Φ x) = mfderiv I 𝓘(𝕜, G) g (Φ x)) :
    fderiv 𝕜 (f ∘ Φ) x = fderiv 𝕜 (g ∘ Φ) x := by
  rw [Φ.fderiv_comp hn f hx, Φ.fderiv_comp hn g hx]
  -- The differentials of `f` and `g` take values in the tangent spaces of `G` at `f (Φ x)` and at
  -- `g (Φ x)`, which are `G` by definition but differ syntactically, so `h` is applied pointwise.
  exact ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h _

/-- For a partial diffeomorphism `Φ` from a normed space `F` into `M`, of nonzero regularity, and
`x` in its source, if the differential of `f` at `Φ x` is `c` times that of `g`, then the
derivative of `f ∘ Φ` at `x` is `c` times that of `g ∘ Φ`. -/
theorem fderiv_comp_eq_smul_of_mfderiv_eq_smul (Φ : PartialDiffeomorph 𝓘(𝕜, F) I F M n)
    (hn : n ≠ 0) {f g : M → G} {x : F} (hx : x ∈ Φ.source) {c : 𝕜}
    (h : mfderiv I 𝓘(𝕜, G) f (Φ x) = c • mfderiv I 𝓘(𝕜, G) g (Φ x)) :
    fderiv 𝕜 (f ∘ Φ) x = c • fderiv 𝕜 (g ∘ Φ) x := by
  rw [Φ.fderiv_comp hn f hx, Φ.fderiv_comp hn g hx]
  -- As in `PartialDiffeomorph.fderiv_comp_eq_of_mfderiv_eq`, `h` is applied pointwise.
  exact ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h _

/-- `PartialDiffeomorph.fderiv_comp_eq_of_mfderiv_eq` with the differentials of `f` and `g` read
as maps into the normed space `G`. -/
theorem fderiv_comp_eq_of_mvfderiv_eq (Φ : PartialDiffeomorph 𝓘(𝕜, F) I F M n) (hn : n ≠ 0)
    {f g : M → G} {x : F} (hx : x ∈ Φ.source) (h : mvfderiv I f (Φ x) = mvfderiv I g (Φ x)) :
    fderiv 𝕜 (f ∘ Φ) x = fderiv 𝕜 (g ∘ Φ) x := by
  rw [mvfderiv_eq_mfderiv, mvfderiv_eq_mfderiv] at h
  exact Φ.fderiv_comp_eq_of_mfderiv_eq hn hx h

/-- `PartialDiffeomorph.fderiv_comp_symm` applied to a vector: for a partial diffeomorphism `Φ`
from `M` into a normed space `F`, of nonzero regularity, `w` in its target and `u : F`, the
derivative of `g ∘ Φ.symm` at `w` on `u` is the differential of `g` at `Φ.symm w` on the image of
`u` under the differential of `Φ.symm` at `w`, for any map `g` from `M` into a normed space. -/
theorem fderiv_comp_symm_apply (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n) (hn : n ≠ 0)
    (g : M → G) {w : F} (hw : w ∈ Φ.target) (u : F) :
    fderiv 𝕜 (g ∘ Φ.symm) w u = mvfderiv I g (Φ.symm w) (mfderiv 𝓘(𝕜, F) I Φ.symm w u) := by
  rw [Φ.fderiv_comp_symm hn g hw, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
  NormedSpace.fromTangentSpace_apply]
  -- The composite applied to `u`: `ContinuousLinearMap.comp_apply` does not rewrite here, since
  -- `u` lives in `F` and not in its type synonym `TangentSpace 𝓘(𝕜, F) w`.
  rfl

/-- **The chain rule through a partial diffeomorphism into a normed space.** For a partial
diffeomorphism `Φ` of nonzero regularity from `M` into a normed space `F`, a point `x` of its
source and any function `f` from `M` into a normed space, differentiable or not, the differential
of `f` at `x` on a tangent vector `v` is the derivative of `f ∘ Φ.symm` at `Φ x` on the image of
`v` under the differential of `Φ`. -/
theorem mvfderiv_apply_eq_fderiv_comp_symm (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n)
    (hn : n ≠ 0) {x : M} (hx : x ∈ Φ.source) (f : M → G) (v : TangentSpace I x) :
    mvfderiv I f x v = fderiv 𝕜 (f ∘ Φ.symm) (Φ x) (mvfderiv I Φ x v) := by
  rw [Φ.fderiv_comp_symm_apply hn f (Φ.map_source hx), Φ.mfderiv_symm_apply_mvfderiv_apply hn hx]
  -- `Φ.left_inv hx` does not rewrite here, since `v` lives in the tangent space at `x`.
  generalize hy : Φ.symm (Φ x) = y
  obtain rfl : y = x := hy ▸ Φ.left_inv hx
  rfl

end CompSymm

section ChartInverse

/-- For a chart `e` of the `C^1` maximal atlas and a point `z` of its target, the derivative of
`e.symm` at `z` undoes the derivative of `e` at `e.symm z`. -/
theorem _root_.OpenPartialHomeomorph.mfderiv_symm_apply_mfderiv_apply_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) {z : H}
    (hz : z ∈ e.target) (v : TangentSpace I (e.symm z)) :
    mfderiv I I e.symm z (mfderiv I I e (e.symm z) v) = v := by
  have h := (e.toPartialDiffeomorph he).mfderiv_symm_apply_mfderiv_apply_of_mem_target
    one_ne_zero (by simpa using hz) v
  rwa [e.coe_toPartialDiffeomorph_symm, e.coe_toPartialDiffeomorph] at h

/-- For a chart `e` of the `C^1` maximal atlas and a point `z` of its target, the derivative of
`e` at `e.symm z` undoes the derivative of `e.symm` at `z`. -/
theorem _root_.OpenPartialHomeomorph.mfderiv_apply_mfderiv_symm_apply_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) {z : H}
    (hz : z ∈ e.target) (u : TangentSpace I z) :
    mfderiv I I e (e.symm z) (mfderiv I I e.symm z u) = u :=
  e.mfderiv_apply_mfderiv_symm_apply hz
    (mdifferentiableAt_of_mem_maximalAtlas he (e.map_target hz))
    (mdifferentiableAt_symm_of_mem_maximalAtlas he hz) u

/-- Two vector fields whose readings in a chart `e` of the `C^1` maximal atlas agree near `e p`,
for a point `p` of the source of `e`, agree near `p`. -/
theorem _root_.OpenPartialHomeomorph.eventuallyEq_of_eventually_mfderiv_apply_eq
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) {p : M}
    (hp : p ∈ e.source) {V W : (x : M) → TangentSpace I x}
    (h : ∀ᶠ z in 𝓝 (e p),
      mfderiv I I e (e.symm z) (V (e.symm z)) = mfderiv I I e (e.symm z) (W (e.symm z))) :
    V =ᶠ[𝓝 p] W := by
  filter_upwards [e.open_source.mem_nhds hp, (e.continuousAt hp).tendsto.eventually h]
    with x hxs hx
  rw [e.left_inv hxs] at hx
  exact (TauCeti.mdifferentiable_of_mem_maximalAtlas he).mfderiv_injective hxs hx

end ChartInverse

section ChartComp

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']

/-- **The derivative of a function read in a chart.** For a chart `e` of the `C^n` maximal atlas,
`n ≠ 0`, and a point `z` of its target, the derivative of `f ∘ e.symm` at `z` is the differential
of `f` at `e.symm z` composed with that of `e.symm` at `z`. No differentiability of `f` is
needed. -/
theorem _root_.OpenPartialHomeomorph.fderiv_comp_symm_apply_of_mem_maximalAtlas
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {e : OpenPartialHomeomorph M' E}
    (hn : n ≠ 0) (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M') {z : E} (hz : z ∈ e.target)
    (f : M' → F) (u : E) :
    fderiv 𝕜 (f ∘ e.symm) z u =
      mvfderiv 𝓘(𝕜, E) f (e.symm z) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm z u) := by
  have h := (e.toPartialDiffeomorph he).fderiv_comp_symm_apply hn f (by simpa using hz) u
  rwa [e.coe_toPartialDiffeomorph_symm] at h

/-- For a chart `e` of the `C^1` maximal atlas of a manifold modelled on `E` and a point `z` of its
target, the differential of `e` at `e.symm z`, as a map into `E`, undoes the differential of
`e.symm` at `z`. -/
theorem _root_.OpenPartialHomeomorph.mvfderiv_apply_mfderiv_symm_apply_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M' E} (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M') {z : E}
    (hz : z ∈ e.target) (u : E) :
    mvfderiv 𝓘(𝕜, E) e (e.symm z) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm z u) = u := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact e.mfderiv_apply_mfderiv_symm_apply_of_mem_maximalAtlas he hz u

/-- For a chart `e` of the `C^1` maximal atlas of a manifold modelled on `E` and a point `z` of its
target, the differential of `e.symm` at `z` undoes the differential of `e` at `e.symm z`, read as
a map into `E`. -/
theorem _root_.OpenPartialHomeomorph.mfderiv_symm_apply_mvfderiv_apply_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M' E} (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M') {z : E}
    (hz : z ∈ e.target) (v : TangentSpace 𝓘(𝕜, E) (e.symm z)) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm z (mvfderiv 𝓘(𝕜, E) e (e.symm z) v) = v := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact e.mfderiv_symm_apply_mfderiv_apply_of_mem_maximalAtlas he hz v

end ChartComp

section ChartTransition

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] {n : WithTop ℕ∞}
  [IsManifold 𝓘(𝕜, E) n M']

/-- For a `C^n` partial diffeomorphism `Φ` from `M'` into `E` and `x : M'`, the transition
`chartAt E x ∘ Φ⁻¹` is `C^n` on its source. -/
theorem contDiffOn_symm_trans_chartAt (Φ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) M' E n) (x : M') :
    ContDiffOn 𝕜 n (Φ.toOpenPartialHomeomorph.symm ≫ₕ chartAt E x)
      (Φ.toOpenPartialHomeomorph.symm ≫ₕ chartAt E x).source :=
  OpenPartialHomeomorph.contDiffOn_symm_trans_of_contMDiffOn contMDiffOn_chart
    Φ.symm.contMDiffOn

/-- For a `C^n` partial diffeomorphism `Φ` from `M'` into `E` and `x : M'`, the transition
`Φ ∘ (chartAt E x)⁻¹` is `C^n` on its source. -/
theorem contDiffOn_chartAt_symm_trans (Φ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) M' E n) (x : M') :
    ContDiffOn 𝕜 n ((chartAt E x).symm ≫ₕ Φ.toOpenPartialHomeomorph)
      ((chartAt E x).symm ≫ₕ Φ.toOpenPartialHomeomorph).source :=
  OpenPartialHomeomorph.contDiffOn_symm_trans_of_contMDiffOn
    Φ.contMDiffOn (contMDiffOn_chart_symm (x := x))

/-- For a `C^n` partial diffeomorphism `Φ` from a normed space `F` to `M'` and `y : M'`, the
map `Φ` followed by the chart of `M'` at `y` is `C^n` on its source, and its inverse on its
target. -/
theorem contDiffOn_trans_chartAt {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (Φ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, E) F M' n) (y : M') :
    ContDiffOn 𝕜 n (Φ.toOpenPartialHomeomorph ≫ₕ chartAt E y)
        (Φ.toOpenPartialHomeomorph ≫ₕ chartAt E y).source ∧
      ContDiffOn 𝕜 n (Φ.toOpenPartialHomeomorph ≫ₕ chartAt E y).symm
        (Φ.toOpenPartialHomeomorph ≫ₕ chartAt E y).target := by
  have h := Φ.toOpenPartialHomeomorph.symm.contDiffOn_symm_trans_and_symm_of_contMDiffOn
    (ψ₂ := chartAt E y) Φ.symm.contMDiffOn Φ.contMDiffOn contMDiffOn_chart
    contMDiffOn_chart_symm
  rwa [OpenPartialHomeomorph.symm_symm] at h

/-- For a `C^n` partial diffeomorphism `Φ` from `M'` into `E`, `n ≠ 0`, and `x : M'`, the
derivative of the transition `chartAt E x ∘ Φ⁻¹` has nonzero determinant on its source. -/
theorem det_fderiv_symm_trans_chartAt_ne_zero
    (Φ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) M' E n) (hn : n ≠ 0) (x : M') {z : E}
    (hz : z ∈ (Φ.toOpenPartialHomeomorph.symm ≫ₕ chartAt E x).source) :
    (fderiv 𝕜 (Φ.toOpenPartialHomeomorph.symm ≫ₕ chartAt E x) z).det ≠ 0 :=
  TauCeti.det_fderiv_symm_trans_ne_zero hn
    (Φ.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn Φ.contMDiffOn Φ.symm.contMDiffOn)
    (IsManifold.chart_mem_maximalAtlas x) hz

/-- For a `C^n` partial diffeomorphism `Φ` from `M'` into `E`, `n ≠ 0`, and `x : M'`, the
derivative of the transition `Φ ∘ (chartAt E x)⁻¹` has nonzero determinant on its source. -/
theorem det_fderiv_chartAt_symm_trans_ne_zero
    (Φ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) M' E n) (hn : n ≠ 0) (x : M') {z : E}
    (hz : z ∈ ((chartAt E x).symm ≫ₕ Φ.toOpenPartialHomeomorph).source) :
    (fderiv 𝕜 ((chartAt E x).symm ≫ₕ Φ.toOpenPartialHomeomorph) z).det ≠ 0 :=
  TauCeti.det_fderiv_symm_trans_ne_zero hn (IsManifold.chart_mem_maximalAtlas x)
    (Φ.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn Φ.contMDiffOn Φ.symm.contMDiffOn)
    hz

end ChartTransition

section ChartReading

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(𝕜, E) 1 M']

/-- For a `C^n` partial diffeomorphism `Φ` from a normed space `F` to `M'`, `n ≠ 0`, a continuous
linear equivalence `L : F' ≃L[𝕜] F` and `p ∈ Φ.source`, the reading `κ ∘ Φ ∘ L` of `Φ` in the
extended chart `κ` at `x`, whose source contains `Φ p`, has invertible derivative at `L⁻¹ p`. -/
theorem isInvertible_fderiv_extChartAt_comp_comp {F F' : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (Φ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, E) F M' n) (hn : n ≠ 0) (L : F' ≃L[𝕜] F) {p : F}
    (hp : p ∈ Φ.source) {x : M'} (hx : Φ p ∈ (chartAt E x).source) :
    (fderiv 𝕜 (extChartAt 𝓘(𝕜, E) x ∘ Φ ∘ L) (L.symm p)).IsInvertible := by
  have hκ := isInvertible_mfderiv_extChartAt (I := 𝓘(𝕜, E)) (x := x)
    (by rwa [extChartAt_source])
  have h := TauCeti.isInvertible_mfderiv_comp hκ (Φ.isInvertible_mfderiv hn hp)
  rw [mfderiv_eq_fderiv] at h
  rw [← Function.comp_assoc, L.comp_right_fderiv, L.apply_symm_apply]
  exact h.comp ⟨L, rfl⟩

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- For a `C^n` partial diffeomorphism `Φ` from a normed space to `M'`, `1 ≤ n`, the reading
`chartAt E x ∘ Φ` is differentiable at each point `p` of the source of `Φ` with `Φ p` in the
source of the chart at `x`. -/
theorem differentiableAt_chartAt_comp (Φ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, E) F M' n)
    (hn : 1 ≤ n) {p : F} (hp : p ∈ Φ.source) {x : M'} (hx : Φ p ∈ (chartAt E x).source) :
    DifferentiableAt 𝕜 (chartAt E x ∘ Φ) p :=
  have h : ContDiffOn 𝕜 1 (chartAt E x ∘ Φ) (Φ.source ∩ Φ ⁻¹' (chartAt E x).source) := by
    simpa using ((Φ.contMDiffOn.of_le hn).mono Set.inter_subset_left).contDiffOn_extChartAt_comp
      (α := x) fun _ hy ↦ by simpa using hy.2
  (h.contDiffAt ((Φ.isOpen_inter_preimage
    (chartAt E x).open_source).mem_nhds ⟨hp, hx⟩)).differentiableAt one_ne_zero

/-- For a `C^n` partial diffeomorphism `Φ` from a normed space to `M'`, `1 ≤ n`, the map
`Φ.symm ∘ (chartAt E x).symm` is differentiable at `chartAt E x y`, for each point `y` of the
target of `Φ` in the source of the chart at `x`. -/
theorem differentiableAt_symm_comp_chartAt_symm (Φ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, E) F M' n)
    (hn : 1 ≤ n) {y : M'} (hy : y ∈ Φ.target) {x : M'} (hx : y ∈ (chartAt E x).source) :
    DifferentiableAt 𝕜 (Φ.symm ∘ (chartAt E x).symm) (chartAt E x y) := by
  have hmem : chartAt E x y ∈ (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' Φ.target :=
    ⟨(chartAt E x).map_source hx, by rwa [Set.mem_preimage, (chartAt E x).left_inv hx]⟩
  exact (((Φ.symm.contMDiffOn.of_le hn).contDiffOn_comp_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x)).contDiffAt
    (((chartAt E x).isOpen_inter_preimage_symm Φ.open_target).mem_nhds hmem)).differentiableAt
    one_ne_zero

/-- **The chain rule through a chart.** For a `C^n` partial diffeomorphism `Φ` from a normed space
to `M'`, `1 ≤ n`, a point `p` of its source with `Φ p` in the source of the chart `e` at `x`, and
`f : M' → G` whose reading `f ∘ e.symm` is differentiable at `e (Φ p)`, the derivative of `f ∘ Φ`
at `p` is that of `f ∘ e.symm` at `e (Φ p)` after that of `e ∘ Φ` at `p`. -/
theorem fderiv_comp_eq_fderiv_comp_chartAt_symm_comp
    (Φ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, E) F M' n) (hn : 1 ≤ n) {f : M' → G} {p : F}
    (hp : p ∈ Φ.source) {x : M'} (hx : Φ p ∈ (chartAt E x).source)
    (hf : DifferentiableAt 𝕜 (f ∘ (chartAt E x).symm) (chartAt E x (Φ p))) :
    fderiv 𝕜 (f ∘ Φ) p =
      (fderiv 𝕜 (f ∘ (chartAt E x).symm) (chartAt E x (Φ p))).comp
        (fderiv 𝕜 (chartAt E x ∘ Φ) p) := by
  have heq : f ∘ Φ =ᶠ[𝓝 p] (f ∘ (chartAt E x).symm) ∘ (chartAt E x ∘ Φ) := by
    have hΦp : ContinuousAt Φ p := Φ.toOpenPartialHomeomorph.continuousAt hp
    filter_upwards [hΦp.preimage_mem_nhds ((chartAt E x).open_source.mem_nhds hx)] with p' hp'
    simp only [Function.comp_apply, (chartAt E x).left_inv hp']
  rw [heq.fderiv_eq]
  exact _root_.fderiv_comp p hf (Φ.differentiableAt_chartAt_comp hn hp hx)

/-- **The chain rule back through a chart.** For a `C^n` partial diffeomorphism `Φ` from a normed
space to `M'`, `1 ≤ n`, a point `p` of its source with `Φ p` in the source of the chart `e` at
`x`, and `f : M' → G` with `f ∘ Φ` differentiable at `p`, the derivative of `f ∘ e.symm` at
`e (Φ p)` is that of `f ∘ Φ` at `p` after that of `Φ.symm ∘ e.symm` at `e (Φ p)`. -/
theorem fderiv_comp_chartAt_symm_eq_fderiv_comp_comp
    (Φ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, E) F M' n) (hn : 1 ≤ n) {f : M' → G} {p : F}
    (hp : p ∈ Φ.source) {x : M'} (hx : Φ p ∈ (chartAt E x).source)
    (hf : DifferentiableAt 𝕜 (f ∘ Φ) p) :
    fderiv 𝕜 (f ∘ (chartAt E x).symm) (chartAt E x (Φ p)) =
      (fderiv 𝕜 (f ∘ Φ) p).comp
        (fderiv 𝕜 (Φ.symm ∘ (chartAt E x).symm) (chartAt E x (Φ p))) := by
  have hmem : chartAt E x (Φ p) ∈ (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' Φ.target :=
    ⟨(chartAt E x).map_source hx, by
      rw [Set.mem_preimage, (chartAt E x).left_inv hx]; exact Φ.map_source hp⟩
  have heq : f ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x (Φ p))]
      (f ∘ Φ) ∘ (Φ.symm ∘ (chartAt E x).symm) := by
    filter_upwards [((chartAt E x).isOpen_inter_preimage_symm Φ.open_target).mem_nhds hmem]
      with z hz
    exact (congrArg f (Φ.right_inv hz.2)).symm
  have hpt : (Φ.symm ∘ (chartAt E x).symm) (chartAt E x (Φ p)) = p := by
    simp only [Function.comp_apply, (chartAt E x).left_inv hx,
      ← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.left_inv hp]
  have h1 : HasFDerivAt (f ∘ Φ) (fderiv 𝕜 (f ∘ Φ) p)
      ((Φ.symm ∘ (chartAt E x).symm) (chartAt E x (Φ p))) := by
    rw [hpt]; exact hf.hasFDerivAt
  rw [heq.fderiv_eq]
  exact (h1.comp _ (Φ.differentiableAt_symm_comp_chartAt_symm hn
    (Φ.map_source hp) hx).hasFDerivAt).fderiv

/-- For a `C^n` partial diffeomorphism `Φ` from a normed space to `M'`, `1 ≤ n`, the derivative of
the reading `chartAt E x ∘ Φ` at `Φ.symm z` depends continuously on `z` at each point `y` of the
target of `Φ` in the source of the chart at `x`. -/
theorem continuousAt_fderiv_chartAt_comp_symm (Φ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, E) F M' n)
    (hn : 1 ≤ n) {y : M'} (hy : y ∈ Φ.target) {x : M'} (hx : y ∈ (chartAt E x).source) :
    ContinuousAt (fun z ↦ fderiv 𝕜 (chartAt E x ∘ Φ) (Φ.symm z)) y := by
  have ho := Φ.isOpen_inter_preimage (chartAt E x).open_source
  have hmem : Φ.symm y ∈ Φ.source ∩ Φ ⁻¹' (chartAt E x).source :=
    ⟨Φ.map_target hy, by
      rwa [Set.mem_preimage, ← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.right_inv hy]⟩
  have h : ContDiffOn 𝕜 1 (chartAt E x ∘ Φ) (Φ.source ∩ Φ ⁻¹' (chartAt E x).source) := by
    simpa using ((Φ.contMDiffOn.of_le hn).mono Set.inter_subset_left).contDiffOn_extChartAt_comp
      (α := x) fun _ hy ↦ by simpa using hy.2
  exact ((h.continuousOn_fderiv_of_isOpen ho le_rfl).continuousAt (ho.mem_nhds hmem)).comp
    (Φ.toOpenPartialHomeomorph.continuousAt_symm hy)

/-- For a `C^n` partial diffeomorphism `Φ` from a normed space to `M'`, `1 ≤ n`, the derivative of
`Φ.symm ∘ (chartAt E x).symm` at `chartAt E x z` depends continuously on `z` at each point `y` of
the target of `Φ` in the source of the chart at `x`. -/
theorem continuousAt_fderiv_symm_comp_chartAt_symm
    (Φ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, E) F M' n) (hn : 1 ≤ n) {y : M'} (hy : y ∈ Φ.target)
    {x : M'} (hx : y ∈ (chartAt E x).source) :
    ContinuousAt (fun z ↦ fderiv 𝕜 (Φ.symm ∘ (chartAt E x).symm) (chartAt E x z)) y := by
  have ho := (chartAt E x).isOpen_inter_preimage_symm Φ.open_target
  have hmem : chartAt E x y ∈ (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' Φ.target :=
    ⟨(chartAt E x).map_source hx, by rwa [Set.mem_preimage, (chartAt E x).left_inv hx]⟩
  exact ((((Φ.symm.contMDiffOn.of_le hn).contDiffOn_comp_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x)).continuousOn_fderiv_of_isOpen ho
    le_rfl).continuousAt (ho.mem_nhds hmem)).comp ((chartAt E x).continuousAt hx)

end ChartReading

section SymmTrans

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F']
  [NormedSpace 𝕜 F']

/-- For `C^n` partial diffeomorphisms `Φ` and `Ψ` from `M` into normed spaces, the transition
`Ψ ∘ Φ⁻¹` is `C^n` on its source. -/
theorem contDiffOn_symm_trans (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n)
    (Ψ : PartialDiffeomorph I 𝓘(𝕜, F') M F' n) :
    ContDiffOn 𝕜 n (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph)
      (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph).source :=
  OpenPartialHomeomorph.contDiffOn_symm_trans_of_contMDiffOn Ψ.contMDiffOn Φ.symm.contMDiffOn

/-- For `C^n` partial diffeomorphisms `Φ` and `Ψ` from `M` into normed spaces, `n ≠ 0`, the
transition `Ψ ∘ Φ⁻¹` is differentiable at each point of its source. -/
theorem differentiableAt_symm_trans (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n)
    (Ψ : PartialDiffeomorph I 𝓘(𝕜, F') M F' n) (hn : n ≠ 0) {w : F}
    (hw : w ∈ (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph).source) :
    DifferentiableAt 𝕜 (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph) w :=
  ((Φ.contDiffOn_symm_trans Ψ).differentiableOn hn w hw).differentiableAt
    ((Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph).open_source.mem_nhds hw)

/-- **The chain rule through a transition.** For `C^n` partial diffeomorphisms `Φ` and `Ψ` from
`M` into normed spaces, `n ≠ 0`, and `w` in the source of the transition `Ψ ∘ Φ⁻¹`, the
derivative of `Ψ` at `Φ⁻¹ w` is the derivative of the transition at `w` after the derivative of
`Φ` at `Φ⁻¹ w`. -/
theorem mvfderiv_eq_fderiv_symm_trans_comp (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n)
    (Ψ : PartialDiffeomorph I 𝓘(𝕜, F') M F' n) (hn : n ≠ 0) {w : F}
    (hw : w ∈ (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph).source) :
    mvfderiv I Ψ (Φ.symm w) =
      (fderiv 𝕜 (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph) w).comp
        (mvfderiv I Φ (Φ.symm w)) := by
  have hw' : w ∈ Φ.target ∧ Φ.symm w ∈ Ψ.source := by simpa using hw
  exact Φ.toOpenPartialHomeomorph.mvfderiv_eq_fderiv_symm_trans_comp hw
    (Φ.mdifferentiableAt hn (Φ.map_target hw'.1)) (Φ.differentiableAt_symm_trans Ψ hn hw)

/-- **Transitions between charts that pull back the same form preserve it.** Let `Φ` and `Ψ` be
`C^n` partial diffeomorphisms from `M` into `F`, `n ≠ 0`, and `w` a point of the source of the
transition `Ψ ∘ Φ⁻¹`. If `Φ` and `Ψ` pull the form `B` on `F` back to the same form on the
tangent space at `Φ⁻¹ w`, then the derivative `T` of the transition at `w` satisfies
`B (T u) (T v) = B u v`. -/
theorem apply_fderiv_symm_trans_eq_of_mvfderiv {R : Type*}
    (Φ Ψ : PartialDiffeomorph I 𝓘(𝕜, F) M F n) (hn : n ≠ 0) (B : F → F → R) {w : F}
    (hw : w ∈ (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph).source)
    (hB : ∀ u v, B (mvfderiv I Ψ (Φ.symm w) u) (mvfderiv I Ψ (Φ.symm w) v) =
      B (mvfderiv I Φ (Φ.symm w) u) (mvfderiv I Φ (Φ.symm w) v))
    (u v : F) :
    B (fderiv 𝕜 (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph) w u)
        (fderiv 𝕜 (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph) w v) =
      B u v := by
  have hw' : w ∈ Φ.target ∧ Φ.symm w ∈ Ψ.source := by simpa using hw
  -- The preimage of a vector under the derivative of `Φ` at `Φ⁻¹ w`.
  have hinv := Φ.mvfderiv_apply_mfderiv_symm_apply hn hw'.1
  have hT (u : F) :
      fderiv 𝕜 (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph) w u =
        mvfderiv I Ψ (Φ.symm w) (mfderiv 𝓘(𝕜, F) I Φ.symm w u) := by
    rw [Φ.mvfderiv_eq_fderiv_symm_trans_comp Ψ hn hw, ContinuousLinearMap.comp_apply, hinv]
  rw [hT, hT, hB, hinv, hinv]

end SymmTrans

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (ψ : PartialDiffeomorph I J M N n)

open VectorField

/-- At a point of the target of a partial diffeomorphism `ψ`, `n ≠ 0`, the pullback of a vector
field `V` along `ψ` takes the value `dψ⁻¹ (V y)` at `ψ⁻¹ y`. -/
theorem mpullback_apply_symm (hn : n ≠ 0) (V : Π y : N, TangentSpace J y) {y : N}
    (hy : y ∈ ψ.target) : mpullback I J ψ V (ψ.symm y) = mfderiv J I ψ.symm y (V y) := by
  set L := mfderiv I J ψ (ψ.symm y)
  -- The tangent spaces at `y` and at `ψ (ψ⁻¹ y)` are both the model space `F`.
  have key : ∀ y' : N, y = y' → L.inverse (V y') = mfderiv J I ψ.symm y (V y) := by
    rintro _ rfl
    exact (congrArg L.inverse (ψ.mfderiv_apply_mfderiv_symm_apply hn hy (V y)).symm).trans
      ((ψ.isInvertible_mfderiv hn (ψ.map_target hy)).inverse_apply_self _)
  rw [mpullback_apply]
  exact key _ (ψ.right_inv hy).symm

/-- At a point `y` of the target of a partial diffeomorphism `ψ`, `n ≠ 0`, the differential of `ψ`
at `ψ⁻¹ y` sends the value there of the pullback of a vector field `V` along `ψ` to `V y`. -/
theorem mfderiv_apply_mpullback_apply_symm (hn : n ≠ 0) (V : Π y : N, TangentSpace J y) {y : N}
    (hy : y ∈ ψ.target) : mfderiv I J ψ (ψ.symm y) (mpullback I J ψ V (ψ.symm y)) = V y :=
  -- `rw` cannot turn `ψ (ψ⁻¹ y)` into `y` here: the type of `V`'s value depends on the point.
  (mfderiv_apply_mpullback (ψ.isInvertible_mfderiv hn (ψ.map_target hy)) V).trans
    (by rw [ψ.right_inv hy])

/-- At a point `y` of the target of a partial diffeomorphism `ψ`, `n ≠ 0`, the pullback of a
vector field `Y` on `M` along `ψ⁻¹` takes the value `dψ (Y (ψ⁻¹ y))` at `y`. -/
theorem mpullback_symm_apply (hn : n ≠ 0) (Y : Π x : M, TangentSpace I x) {y : N}
    (hy : y ∈ ψ.target) :
    mpullback J I ψ.symm Y y = mfderiv I J ψ (ψ.symm y) (Y (ψ.symm y)) := by
  have hy' : y ∈ ψ.symm.source := by
    rwa [symm_source]
  have hL := ψ.symm.isInvertible_mfderiv hn hy'
  rw [mpullback_apply]
  apply hL.injective
  rw [hL.self_apply_inverse, ψ.mfderiv_symm_apply_mfderiv_apply_of_mem_target hn hy]

/-- If a vector field `Y` on `N` is the image of the vector field `W` on `M` under a partial
diffeomorphism `ψ`, `n ≠ 0`, at the points of a set `U`, then `W` is the pullback of `Y` along `ψ`
at the points of the source of `ψ` that `ψ` sends into `U`. -/
theorem eqOn_mpullback (hn : n ≠ 0) {W : Π x : M, TangentSpace I x} {Y : Π y : N, TangentSpace J y}
    {U : Set N} (hY : ∀ y ∈ U, Y y = mfderiv I J ψ (ψ.symm y) (W (ψ.symm y))) :
    Set.EqOn W (mpullback I J ψ Y) (ψ.source ∩ ψ ⁻¹' U) := by
  intro x hx
  -- The tangent spaces at `x` and at `ψ⁻¹ (ψ x)` are both the model space `E`.
  have key : ∀ x' : M, x' = x →
      W x = (mfderiv I J ψ x).inverse (mfderiv I J ψ x' (W x')) := by
    rintro _ rfl
    exact ((ψ.isInvertible_mfderiv hn hx.1).inverse_apply_self _).symm
  rw [mpullback_apply, hY _ hx.2]
  exact key _ (ψ.left_inv hx.1)

end Pullback

end PartialDiffeomorph
