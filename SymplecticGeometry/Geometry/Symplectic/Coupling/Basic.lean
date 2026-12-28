/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.RealChernClass
public import SymplecticGeometry.Geometry.Manifold.GroupAction.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Algebra.Group.Action.Opposite
import SymplecticGeometry.Algebra.Group.Action.Trivial
import SymplecticGeometry.Geometry.Lie.FundamentalVectorField
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.Circle
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.ExtDeriv
import SymplecticGeometry.LinearAlgebra.BilinearForm.Nondegenerate
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.BasicForm

/-!
# Coupling forms

Let `P` be a smooth principal `Circle`-bundle over `B`, with charted total space
`TauCeti.ManifoldTotalSpace Circle P` and projection `π`, and let `a < b`. A **coupling form**
for a family `τ : Set.Icc a b → SmoothTwoForm IB B` of two-forms on the base is a closed two-form
`σ` on `ManifoldTotalSpace Circle P × Set.Icc a b` which

* is invariant under the circle action `(p, t) ↦ (p • z, t)`;
* has the coordinate `t ↦ t` of the interval as Hamiltonian for the period-one circle action, in
  the sign `ι_{(X, 0)} σ = -dt`, where `X` is the fundamental vector field of the period-one
  action. This is the library's sign `ι_{X_H} ω = -dH` (`DESIGN.md`, *The Hamiltonian sign*).
  McDuff–Salamon use the opposite sign (Remark 3.1.6), so in their convention the Hamiltonian
  of a coupling form is `-t`;
* has slice `π^* (τ t)` at each level `t`: its pull-back along `p ↦ (p, t)` is the pull-back of
  `τ t` along `π`.

These are the forms of McDuff–Salamon, Proposition 5.1.9. There, a compact band `H⁻¹([a, b])` of
a Hamiltonian circle action that is free on it is identified with `P × [a, b]`, the levels of `H`
becoming the slices `t = const`, and the reduced form at level `t` becoming `τ t` on `B`.

## Main definitions

* `SymplecticGeometry.couplingField IB P a b`: the field `(X, 0)` on the product, where
  `X = rightFundamentalVectorField (IB.prod (𝓡 1)) circlePeriodOneGenerator` is the fundamental
  vector field of the period-one circle action.
* `SymplecticGeometry.IsCouplingForm σ τ`: `σ` is a coupling form for `τ`.

## Main results

* `SymplecticGeometry.IsCouplingForm.apply_couplingField`: pointwise, `σ((X, 0), v) = -dt(v)`.
* `SymplecticGeometry.isHamiltonianVectorField_couplingField_iff` and
  `SymplecticGeometry.IsCouplingForm.isHamiltonianVectorField_couplingField`: the condition
  `ι_{(X, 0)} σ = -dt` says that `(X, 0)` is the Hamiltonian vector field of `-t` in Tau Ceti's
  sign `ι_X σ = d f` (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField`).
* `SymplecticGeometry.IsCouplingForm.isClosed_apply`: each `τ t` is closed, since its pull-back
  along the submersion `π` is the closed slice of `σ`; so it has a de Rham class.
* `SymplecticGeometry.IsCouplingForm.lineMap`: coupling forms for the same `τ` form an affine
  space: `σ₀ + s • (σ₁ - σ₀)` is one for every real `s`.
* `SymplecticGeometry.IsCouplingForm.eval₂_inl_inl`: on vectors tangent to a slice, `σ` is the
  pull-back of `τ t`.
* `SymplecticGeometry.IsCouplingForm.isNondegenerate` and `isSymplectic`: a coupling form for a
  family of nondegenerate forms is nondegenerate, hence symplectic, at every point of
  `P × [a, b]`, the boundary included.
* `SymplecticGeometry.IsCouplingForm.mk_sub_mk_eq_neg_smul_realFirstChernClass`: the de Rham
  classes of the forms `τ t` satisfy `[τ t] - [τ s] = -(t - s) c₁(P)`, where `c₁(P)` is the real
  first Chern class `SymplecticGeometry.realFirstChernClass`. This needs the base to be a
  finite-dimensional, boundaryless, Hausdorff, σ-compact manifold, where that class is defined.

## Implementation notes

The product is taken in the order `P × [a, b]`, total space first, as in McDuff–Salamon: the
Hamiltonian is then the second coordinate `x.2`, and the slice at `t` is `p ↦ (p, t)`. The
constructions on families of forms over a parameter manifold (`TauCeti.verticalForm`,
`SymplecticGeometry.moserField`, `TauCeti.SmoothForm.timeExtend`,
`SymplecticGeometry.IsSmoothFamily.exists_extend`) put the parameter first,
on `N × M`; results stated in that order are reached from this one through `Prod.swap`.
The interval `Set.Icc a b` carries Mathlib's structure of a manifold with boundary, modelled on
`𝓡∂ 1`, and its tangent spaces are all of `EuclideanSpace ℝ (Fin 1)`, endpoints included.

The circle of McDuff–Salamon has period one, so its generator is
`SymplecticGeometry.circlePeriodOneGenerator`, that is `2π • circleLieGenerator`. The connection
forms of this library (`SymplecticGeometry.IsCircleConnectionForm`) are normalized on
`circleLieGenerator` instead, so a connection form that takes the value `1` on `X` is `(2π)⁻¹`
times one of them; part 39 of `DESIGN.md` records this choice.

The Hamiltonian condition is written out with `TauCeti.RoughForm.interior` rather than with Tau
Ceti's moment maps, which are stated for left actions, while the action here is the right action
of a principal bundle.

Nondegeneracy is proved at each point `(p, t)` with
`LinearMap.BilinForm.IsRefl.nondegenerate_of_ker_restrict_eq_span_singleton`. The hyperplane is
the `σ`-orthogonal of `(X, 0)`, which is the kernel of `dt` by the Hamiltonian identity. On it `σ`
is `π^* (τ t)`, whose radical is the vertical line spanned by `X`
(`SymplecticGeometry.exists_eq_smul_rightFundamentalVectorField_of_mfderiv_proj_eq_zero`), and
`σ((X, 0), ∂_t) = -1`. Since the tangent spaces of `Set.Icc a b` are the whole model space at the
endpoints too, the argument is the same on the boundary.

The cohomological condition is Tau Ceti's
`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mextDerivₗ`, the variation one-form of
an equivariant homotopy along which a moment map moves linearly. That theorem is stated for left
actions, so the proof lets the circle act on the left on the total space and on `P × [a, b]` by
the maps of its right action, `z • x = x • z`, as local instances; on `P × [a, b]` the circle acts
on the first factor only. The field `(X, 0)` is then the fundamental vector field of the
period-one generator `ξ₁`, and it is the Hamiltonian vector field of `-t` in Tau Ceti's sign
`ι_X σ = d f`, so `x ↦ -t ξ₁*` is a moment map, `ξ₁*` being the coordinate along `ξ₁`
(`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.isMomentMap_smul_circlePeriodOneCoord`). Along
the equivariant map `Φ (p, u) = (p, (1 - u) s + u t)`, from `P × [0, 1]`, it moves linearly from
`-s ξ₁*` to `-t ξ₁*`. Tau Ceti's theorem then gives an invariant one-form `β` on the total space
with `d β = π^* (τ t - τ s)`, the difference of the end slices of `Φ^* σ`, that takes the value
`(2π)⁻¹ (t - s)` on the fundamental field of `circleLieGenerator`. So for a connection form `α`,
the form `β - (2π)⁻¹ (t - s) α` is the pull-back `π^* γ` of a form on `B`
(`SymplecticGeometry.IsCircleConnectionForm.existsUnique_eq_add_mpullback`), and
`τ t - τ s = (2π)⁻¹ (t - s) F_α + d γ`, as pull-back along `π` is injective.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Proposition 5.1.9 (coupling forms and their cohomological condition) and §2.7 (connection forms
  of circle bundles).
* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268 (the variation of the classes of
  reduced forms, here `[τ t] - [τ s] = -(t - s) c₁(P)`).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  {a b : ℝ} [Fact (a < b)]

/-! ### The fundamental vector field on the product -/

variable (IB P a b) in
/-- The vector field `(X, 0)` on `P × [a, b]`, where
`X = rightFundamentalVectorField (IB.prod (𝓡 1)) circlePeriodOneGenerator` is the fundamental
vector field of the circle action of period one on the total space of `P`. -/
def couplingField (x : ManifoldTotalSpace Circle P × Set.Icc a b) :
    TangentSpace ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) x :=
  (rightFundamentalVectorField (IB.prod (𝓡 1)) circlePeriodOneGenerator x.1,
    (0 : EuclideanSpace ℝ (Fin 1)))

theorem couplingField_def (x : ManifoldTotalSpace Circle P × Set.Icc a b) :
    couplingField IB P a b x =
      (rightFundamentalVectorField (IB.prod (𝓡 1)) circlePeriodOneGenerator x.1,
        (0 : EuclideanSpace ℝ (Fin 1))) :=
  (rfl)

/-- The first component of `couplingField` is the period-one fundamental vector field. -/
@[simp]
theorem couplingField_fst (x : ManifoldTotalSpace Circle P × Set.Icc a b) :
    (couplingField IB P a b x).1 =
      rightFundamentalVectorField (IB.prod (𝓡 1)) circlePeriodOneGenerator x.1 :=
  (rfl)

/-- The component of `couplingField` along the interval vanishes. -/
@[simp]
theorem couplingField_snd (x : ManifoldTotalSpace Circle P × Set.Icc a b) :
    (couplingField IB P a b x).2 = 0 :=
  (rfl)

/-! ### Coupling forms -/

variable [IsManifold IB ∞ B] [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]

/-- A **coupling form** for a family `τ` of two-forms on `B`, indexed by `t ∈ [a, b]`: a closed
two-form `σ` on `P × [a, b]` that is invariant under the circle action on the first factor, whose
contraction with the period-one fundamental field `(X, 0)` is `-dt`, the differential of minus the
coordinate of the interval, and whose slice at each `t` is the pull-back of `τ t` along the
projection of `P`. The sign `ι_{(X, 0)} σ = -dt` is the library's Hamiltonian sign
`ι_{X_H} ω = -dH`. -/
structure IsCouplingForm
    (σ : SmoothTwoForm ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) (ManifoldTotalSpace Circle P × Set.Icc a b))
    (τ : Set.Icc a b → SmoothTwoForm IB B) : Prop where
  /-- A coupling form is closed. -/
  isClosed : σ.IsClosed
  /-- A coupling form is invariant under the circle action on the total space. -/
  mpullback_smul (z : Circle) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace Circle P × Set.Icc a b ↦ (op z • x.1, x.2))
      (((contMDiff_const_smul (op z)).comp contMDiff_fst).prodMk contMDiff_snd) σ = σ
  /-- The contraction of a coupling form with `(X, 0)` is `-dt`. -/
  interior_eq : RoughForm.interior (couplingField IB P a b) σ.val =
    -mextDeriv (RoughForm.ofFunction ((IB.prod (𝓡 1)).prod (𝓡∂ 1))
      fun x : ManifoldTotalSpace Circle P × Set.Icc a b ↦ (x.2 : ℝ))
  /-- The slice of a coupling form at `t` is the pull-back of `τ t` along the projection. -/
  mpullback_slice (t : Set.Icc a b) :
    SmoothForm.mpullback (fun p : ManifoldTotalSpace Circle P ↦ (p, t))
      (contMDiff_id.prodMk contMDiff_const) σ =
    SmoothForm.mpullback (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
      (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff (τ t)

omit [PrincipalBundle Circle P] in
/-- The field `(X, 0)` is a Hamiltonian vector field of `-t` for a two-form `σ`, in Tau Ceti's
sign `ι_X σ = d f`, if and only if its contraction with `σ` is `-dt`, the condition
`IsCouplingForm.interior_eq` of a coupling form. -/
theorem isHamiltonianVectorField_couplingField_iff
    {σ : SmoothTwoForm ((IB.prod (𝓡 1)).prod (𝓡∂ 1))
      (ManifoldTotalSpace Circle P × Set.Icc a b)} :
    σ.IsHamiltonianVectorField (fun y ↦ -(y.2 : ℝ)) (couplingField IB P a b) ↔
      RoughForm.interior (couplingField IB P a b) σ.val =
        -mextDeriv (RoughForm.ofFunction ((IB.prod (𝓡 1)).prod (𝓡∂ 1))
          fun x : ManifoldTotalSpace Circle P × Set.Icc a b ↦ (x.2 : ℝ)) := by
  rw [SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq, mextDeriv_ofFunction_fun_neg]

namespace IsCouplingForm

variable {σ σ₀ σ₁ :
    SmoothTwoForm ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) (ManifoldTotalSpace Circle P × Set.Icc a b)}
  {τ : Set.Icc a b → SmoothTwoForm IB B}

/-- The Hamiltonian identity of a coupling form at a point: `σ((X, 0), v) = -dt(v)`. -/
theorem apply_couplingField (h : IsCouplingForm σ τ)
    (x : ManifoldTotalSpace Circle P × Set.Icc a b)
    (v : TangentSpace ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) x) :
    σ.val x ![couplingField IB P a b x, v] =
      -mfderiv ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) 𝓘(ℝ)
        (fun y : ManifoldTotalSpace Circle P × Set.Icc a b ↦ (y.2 : ℝ)) x v := by
  have := congrArg (fun β ↦ β x ![v]) h.interior_eq
  simp only [RoughForm.interior_apply, Pi.neg_apply, neg_apply,
    mextDeriv_ofFunction_apply] at this
  -- `this` states the same equation in the fibre `Bundle.Trivial _ ℝ x`, which is `ℝ`.
  exact this

/-- For a coupling form `σ`, the field `(X, 0)` is the Hamiltonian vector field of `-t` in Tau
Ceti's sign `ι_X σ = d f`. -/
theorem isHamiltonianVectorField_couplingField (h : IsCouplingForm σ τ) :
    σ.IsHamiltonianVectorField (fun y ↦ -(y.2 : ℝ)) (couplingField IB P a b) :=
  isHamiltonianVectorField_couplingField_iff.2 h.interior_eq

/-- Each form `τ t` of a coupling form is closed: its pull-back along the projection is the slice
of the closed form `σ` at `t`, and pull-back along the submersion `π` detects closedness. -/
theorem isClosed_apply (h : IsCouplingForm σ τ) (t : Set.Icc a b) : (τ t).IsClosed := by
  have hπ := ManifoldTotalSpace.isSubmersion_projContMDiffMap ∞ Circle P IB (𝓡 1)
  rw [← hπ.isClosed_mpullback_iff
      (by simpa using ManifoldTotalSpace.proj_surjective Circle P),
    ← h.mpullback_slice t]
  exact h.isClosed.mpullback _ _

/-- **Coupling forms are an affine space.** For two coupling forms `σ₀` and `σ₁` for the same
family `τ` and every real `s`, the form `σ₀ + s • (σ₁ - σ₀)` is a coupling form for `τ`. -/
theorem lineMap (h₀ : IsCouplingForm σ₀ τ) (h₁ : IsCouplingForm σ₁ τ) (s : ℝ) :
    IsCouplingForm (σ₀ + s • (σ₁ - σ₀)) τ where
  isClosed := h₀.isClosed.add ((h₁.isClosed.sub h₀.isClosed).smul s)
  mpullback_smul z := by
    rw [map_add, map_smul, map_sub, h₀.mpullback_smul, h₁.mpullback_smul]
  interior_eq := by
    have e : σ₀ + s • (σ₁ - σ₀) = (1 - s) • σ₀ + s • σ₁ := by module
    rw [e]
    simp [h₀.interior_eq, h₁.interior_eq]
    module
  mpullback_slice t := by
    rw [map_add, map_smul, map_sub, h₀.mpullback_slice, h₁.mpullback_slice, sub_self, smul_zero,
      add_zero]

/-- On vectors tangent to the slice at `t`, a coupling form is the pull-back of `τ t` along the
projection: `σ((v, 0), (w, 0)) = τ t (dπ v, dπ w)`. -/
theorem eval₂_inl_inl (h : IsCouplingForm σ τ) (p : ManifoldTotalSpace Circle P)
    (t : Set.Icc a b) (v w : TangentSpace (IB.prod (𝓡 1)) p) :
    SmoothBundleForm.eval₂ σ (p, t)
        ((v, 0) : TangentSpace ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) (p, t)) (w, 0) =
      SmoothBundleForm.eval₂ (τ t) (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1) p)
        (mfderiv (IB.prod (𝓡 1)) IB (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)) p
          v)
        (mfderiv (IB.prod (𝓡 1)) IB (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)) p
          w) := by
  have := congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ p v w) (h.mpullback_slice t)
  simp only [SmoothForm.eval₂_mpullback, mfderiv_prodMk_left_apply] at this
  -- `(p, t).1` is `p` by definition
  exact this

/-- The Hamiltonian identity of a coupling form in terms of the second component:
`σ((X, 0), v) = -v₂`, where `v₂` is the component of `v` along the interval, read in `ℝ` through
the inclusion `[a, b] → ℝ`. -/
theorem apply_couplingField_eq_neg_mfderiv_snd (h : IsCouplingForm σ τ)
    (x : ManifoldTotalSpace Circle P × Set.Icc a b)
    (v : TangentSpace ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) x) :
    σ.val x ![couplingField IB P a b x, v] =
      -mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Set.Icc a b → ℝ) x.2 v.2 := by
  rw [h.apply_couplingField]
  -- `fun y ↦ (y.2 : ℝ)` is `Subtype.val ∘ Prod.snd` by definition of composition
  exact congrArg (fun c ↦ -c) (DFunLike.congr_fun
    (mfderiv_comp_snd (I := IB.prod (𝓡 1)) (I'' := 𝓘(ℝ)) Subtype.val x) v)

/-- At a point `(p, t)`, the radical of a coupling form over a nondegenerate `τ t`, restricted to
the `σ`-orthogonal of `(X, 0)` (the kernel of `dt`), is the line spanned by `(X, 0)`. -/
private theorem ker_restrict_eq_span_couplingField (h : IsCouplingForm σ τ) {t : Set.Icc a b}
    (hτ : (τ t).IsNondegenerate) (p : ManifoldTotalSpace Circle P) :
    LinearMap.ker ((σ.bilinFormAt (p, t)).restrict
      (LinearMap.ker (σ.bilinFormAt (p, t) (couplingField IB P a b (p, t))))) =
      ℝ ∙ ⟨couplingField IB P a b (p, t),
        LinearMap.mem_ker.mpr (SmoothForm.isAlt_bilinFormAt σ (p, t) _)⟩ := by
  ext ⟨w, hw⟩
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hk
    -- `w` has no component along the interval, since the inclusion `[a, b] → ℝ` has injective
    -- derivative
    have hw0 : w.2 = 0 := by
      have hw' := LinearMap.mem_ker.mp hw
      rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
        h.apply_couplingField_eq_neg_mfderiv_snd] at hw'
      exact (isImmersionOfComplement_subtypeVal_Icc (n := 1)).mfderiv_injective one_ne_zero _
        (((neg_eq_zero (α := ℝ)).mp hw').trans (map_zero _).symm)
    have hwe : ((w.1, 0) : TangentSpace ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) (p, t)) = w :=
      Prod.ext rfl hw0.symm
    have hd : mfderiv (IB.prod (𝓡 1)) IB (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)) p
        w.1 = 0 := by
      refine (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hτ) _ _ fun z ↦ ?_
      obtain ⟨u, rfl⟩ :=
        (ManifoldTotalSpace.isSubmersion_proj ∞ Circle P IB (𝓡 1)).surjective_mfderiv
          (by simp) p z
      let u₀ : TangentSpace ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) (p, t) := (u, 0)
      have hu0 : u₀ ∈ LinearMap.ker (σ.bilinFormAt (p, t) (couplingField IB P a b (p, t))) := by
        refine LinearMap.mem_ker.mpr ?_
        rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
          h.apply_couplingField_eq_neg_mfderiv_snd]
        -- the second component of `u₀` is `0`, by definition of the product tangent space
        exact neg_eq_zero.mpr (map_zero _)
      refine (h.eval₂_inl_inl p t w.1 u).symm.trans ?_
      rw [hwe]
      exact (SmoothForm.bilinFormAt_apply σ (p, t) w _).symm.trans
        (LinearMap.congr_fun hk ⟨u₀, hu0⟩)
    obtain ⟨c, hc⟩ := exists_eq_smul_rightFundamentalVectorField_of_mfderiv_proj_eq_zero
      circlePeriodOneGenerator_ne_zero hd
    refine ⟨c, Subtype.ext ?_⟩
    refine Eq.trans ?_ hwe
    simp only [Submodule.coe_smul]
    rw [hc, couplingField_def]
    -- the tangent space of the product is the product of the tangent spaces, by definition
    exact Prod.ext rfl (smul_zero _)
  · rintro ⟨c, hc⟩
    refine LinearMap.ext fun u ↦ ?_
    simp only [← hc, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      map_smul, LinearMap.smul_apply, LinearMap.mem_ker.mp u.property, smul_zero,
      LinearMap.zero_apply]

/-- **Coupling forms over nondegenerate forms are nondegenerate.** If every `τ t` is
nondegenerate, then so is a coupling form for `τ`, at every point of `P × [a, b]`, the two
boundary levels included. -/
theorem isNondegenerate (h : IsCouplingForm σ τ) (hτ : ∀ t, (τ t).IsNondegenerate) :
    σ.IsNondegenerate := by
  refine SmoothTwoForm.isNondegenerate_def.2 fun ⟨p, t⟩ ↦ ?_
  -- `ℓ = σ((X, 0), ·)`, which is `-dt`
  set ℓ := σ.bilinFormAt (p, t) (couplingField IB P a b (p, t))
  -- the vector `∂_t`, on which `ℓ` is `-1`
  let e : TangentSpace ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) (p, t) :=
    LinearMap.inr ℝ (TangentSpace (IB.prod (𝓡 1)) p) (TangentSpace (𝓡∂ 1) t) 1
  have he : ℓ e = -1 := by
    rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
      h.apply_couplingField_eq_neg_mfderiv_snd]
    -- the second component of `e` is `1`, and the value lies in `Bundle.Trivial _ ℝ (p, t)`,
    -- which is `ℝ`
    exact congrArg (fun c ↦ -c) (mfderiv_subtypeVal_Icc_one t)
  have hℓe : ℓ e ≠ 0 := by rw [he]; exact neg_ne_zero.mpr one_ne_zero
  refine LinearMap.BilinForm.IsRefl.nondegenerate_of_ker_restrict_eq_span_singleton
    (SmoothForm.isAlt_bilinFormAt σ (p, t)).isRefl
    (h.ker_restrict_eq_span_couplingField (hτ t) p) (e := e) ?_ hℓe
  rw [sup_comm]
  exact LinearMap.span_singleton_sup_ker_eq_top ℓ hℓe

/-- **Coupling forms over nondegenerate forms are symplectic.** -/
theorem isSymplectic (h : IsCouplingForm σ τ) (hτ : ∀ t, (τ t).IsNondegenerate) :
    σ.IsSymplectic :=
  ⟨h.isClosed, h.isNondegenerate hτ⟩

/-! ### The cohomological condition -/

section Cohomology

variable (P) in
/-- The map `(p, u) ↦ (p, (1 - u) s + u t)` from `P × [0, 1]` to `P × [a, b]`. -/
private def segmentMap (s t : Set.Icc a b) :
    ManifoldTotalSpace Circle P × Set.Icc (0 : ℝ) 1 → ManifoldTotalSpace Circle P × Set.Icc a b :=
  Prod.map id (Set.Icc.convexComb s t)

omit [∀ b, MulAction Circleᵐᵒᵖ (P b)] [IsManifold IB ∞ B] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] in
variable (P) in
private theorem contMDiff_segmentMap (s t : Set.Icc a b) :
    ContMDiff ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) ∞
      (segmentMap P s t) :=
  contMDiff_id.prodMap (contMDiff_const.convexComb contMDiff_const contMDiff_id)

/-! Tau Ceti's moment maps are stated for left actions. The circle acts on the left on the total
space and on `P × [a, b]` by the maps of its right actions, `z • x = x • z`, which is possible as
`Circle` is commutative; on `P × [a, b]` the right action is that of the first factor, the
circle acting trivially on the interval (`MulAction.trivial`). These actions are local instances
of this section. -/

/-- The trivial right action of `Circle` on the interval. It is a reducible definition rather than
an anonymous local instance, so that the actions on `P × [a, b]` below unfold to it in the
smoothness and moment-map proofs of this section. -/
private abbrev intervalRightAction : MulAction Circleᵐᵒᵖ (Set.Icc a b) := .trivial _ _

attribute [local instance] intervalRightAction

/-- The left action of `Circle` on the total space, `z • x = x • z`. -/
private abbrev totalSpaceLeftAction : MulAction Circle (ManifoldTotalSpace Circle P) :=
  MulAction.ofMulOpposite _ _

/-- The left action of `Circle` on `P × [a, b]`, `z • (x, t) = (x • z, t)`. -/
private abbrev prodLeftAction : MulAction Circle (ManifoldTotalSpace Circle P × Set.Icc a b) :=
  MulAction.ofMulOpposite _ _

attribute [local instance] totalSpaceLeftAction prodLeftAction

omit [TopologicalSpace B] [∀ b, TopologicalSpace (P b)] [FiberBundle Circle P]
  [IsManifold IB ∞ B] [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] in
/-- The left action on the total space is by the maps of the right one. -/
private theorem isCentralScalar_totalSpace :
    IsCentralScalar Circle (ManifoldTotalSpace Circle P) :=
  MulAction.isCentralScalar_ofMulOpposite

omit [TopologicalSpace B] [∀ b, TopologicalSpace (P b)] [FiberBundle Circle P] [Fact (a < b)]
  [IsManifold IB ∞ B] [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] in
/-- The left action on `P × [a, b]` is by the maps of the right one. -/
private theorem isCentralScalar_prod :
    IsCentralScalar Circle (ManifoldTotalSpace Circle P × Set.Icc a b) :=
  MulAction.isCentralScalar_ofMulOpposite

attribute [local instance] isCentralScalar_totalSpace isCentralScalar_prod

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] in
/-- The left circle action on the total space is smooth. -/
private theorem contMDiffSMul_totalSpace :
    ContMDiffSMul (𝓡 1) (IB.prod (𝓡 1)) ∞ Circle (ManifoldTotalSpace Circle P) :=
  ⟨PrincipalBundle.contMDiff_op_smul.comp (contMDiff_snd.prodMk contMDiff_fst)⟩

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] in
/-- The left circle action on `P × [a, b]` is smooth. -/
private theorem contMDiffSMul_prod :
    ContMDiffSMul (𝓡 1) ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) ∞ Circle
      (ManifoldTotalSpace Circle P × Set.Icc a b) :=
  ⟨(PrincipalBundle.contMDiff_op_smul.comp
    ((contMDiff_fst.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk
    (contMDiff_snd.comp contMDiff_snd)⟩

attribute [local instance] contMDiffSMul_totalSpace contMDiffSMul_prod

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] in
/-- The field `(X, 0)` is the right fundamental vector field of the period-one generator for the
right action of the circle on `P × [a, b]`. -/
private theorem couplingField_eq_rightFundamentalVectorField :
    couplingField IB P a b =
      rightFundamentalVectorField ((IB.prod (𝓡 1)).prod (𝓡∂ 1)) circlePeriodOneGenerator := by
  funext x
  have hM : MDifferentiableAt (𝓡 1) (IB.prod (𝓡 1)) (fun g : Circle ↦ op g • x.1) 1 :=
    (PrincipalBundle.contMDiff_op_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (n := ∞) (by simp)
  rw [rightFundamentalVectorField_prod_apply hM mdifferentiableAt_const, couplingField_def]
  refine Prod.ext ?_ ?_
  · rw [Manifold.prodVectorField_fst]
  · rw [Manifold.prodVectorField_snd,
      rightFundamentalVectorField_eq_zero_of_forall_op_smul_eq (x := x.2) (fun _ ↦ rfl)]; rfl

/-- A coupling form has the moment map `x ↦ -t ξ₁*` for the left circle action on `P × [a, b]`,
where `ξ₁*` is the coordinate along the period-one generator. -/
private theorem isMomentMap [CompleteSpace EB] (h : IsCouplingForm σ τ) :
    σ.IsMomentMap (InfinitesimalAction.fundamental (𝓡 1) Circle ((IB.prod (𝓡 1)).prod (𝓡∂ 1))
      (ManifoldTotalSpace Circle P × Set.Icc a b)) fun x ↦ (-(x.2 : ℝ)) • circlePeriodOneCoord := by
  have hH := h.isHamiltonianVectorField_couplingField
  rw [couplingField_eq_rightFundamentalVectorField] at hH
  exact hH.isMomentMap_smul_circlePeriodOneCoord
    ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).neg)

variable [IB.Boundaryless] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]

/-- **The cohomological condition on a coupling form.** If `σ` is a coupling form for `τ`, then
the de Rham classes of the forms `τ t` move linearly with `t`, with slope minus the real first
Chern class of `P`: `[τ t] - [τ s] = -(t - s) c₁(P)`. -/
theorem mk_sub_mk_eq_neg_smul_realFirstChernClass (h : IsCouplingForm σ τ) (t s : Set.Icc a b) :
    deRhamCohomology.mk IB 2 ⟨τ t, (h.isClosed_apply t).mem_closedForms⟩ -
        deRhamCohomology.mk IB 2 ⟨τ s, (h.isClosed_apply s).mem_closedForms⟩ =
      -((t : ℝ) - s) • realFirstChernClass IB P := by
  obtain ⟨α, hα⟩ := exists_isCircleConnectionForm (IB := IB) (P := P)
  set c : ℝ := (2 * Real.pi)⁻¹ * ((t : ℝ) - s)
  -- along `Φ (p, u) = (p, (1 - u) s + u t)` the moment map `-t ξ₁*` moves linearly from `-s ξ₁*`
  -- to `-t ξ₁*`, so Tau Ceti gives an invariant `β` with `Φ₁^* σ = Φ₀^* σ + d β`
  -- the left action on `P × [a, b]` is `(x, t) ↦ (x • z, t)` by definition, so the invariance of
  -- `σ` and the equivariance of `Φ` are those of the definition of a coupling form and of `Φ`
  obtain ⟨β, hβinv, hβX, hdβ⟩ := h.isMomentMap.exists_mpullback_eq_add_mextDerivₗ h.isClosed
    h.mpullback_smul (contMDiff_segmentMap P s t)
    (c₀ := (-(s : ℝ)) • circlePeriodOneCoord) (c₁ := (-(t : ℝ)) • circlePeriodOneCoord)
    (fun p u ↦ by
      simp only [segmentMap, Prod.map_snd, Set.Icc.coe_convexComb]
      module)
    fun _ _ _ ↦ rfl
  -- `β` takes the value `c` on the fundamental vector field of `circleLieGenerator`
  have hβc (x : ManifoldTotalSpace Circle P) :
      β.val x ![rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator x] = c := by
    rw [← fundamentalVectorField_eq_rightFundamentalVectorField, hβX]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply,
      circlePeriodOneCoord_circleLieGenerator, smul_eq_mul, c]
    ring
  -- `α + (β - c α)` is a connection form, so `β - c α` is the pull-back of a form `γ` on `B`
  have hα' : IsCircleConnectionForm (α + (β - c • α)) := by
    refine ⟨fun z ↦ ?_, fun x ↦ ?_⟩
    · rw [map_add, map_sub, map_smul, hα.mpullback_op_smul]
      -- `z • x` is `op z • x` by the definition of the local left action
      rw [show SmoothForm.mpullback (fun x : ManifoldTotalSpace Circle P ↦ op z • x)
        (contMDiff_const_smul (op z)) β = β from hβinv z]
    · simp only [SmoothBundleForm.add_apply, SmoothBundleForm.sub_apply,
        SmoothBundleForm.smul_apply, add_apply,
        sub_apply, smul_apply,
        hα.apply_rightFundamentalVectorField]
      simp [hβc]
  obtain ⟨γ, hγ, -⟩ := hα.existsUnique_eq_add_mpullback hα'
  have hβ := add_left_cancel hγ
  -- the end slices of `Φ^* σ` are `π^* (τ s)` and `π^* (τ t)`
  have hslice (u : Set.Icc (0 : ℝ) 1) (r : Set.Icc a b) (hu : Set.Icc.convexComb s t u = r) :
      SmoothForm.mpullback (fun p ↦ segmentMap P s t (p, u))
          ((contMDiff_segmentMap P s t).comp (contMDiff_id.prodMk contMDiff_const)) σ =
        SmoothForm.mpullback (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1))
          (ManifoldTotalSpace.projContMDiffMap ∞ Circle P IB (𝓡 1)).contMDiff (τ r) := by
    have hf : (fun p ↦ segmentMap P s t (p, u)) = fun p ↦ (p, r) :=
      funext fun p ↦ by simp [segmentMap, hu]
    rw [← h.mpullback_slice]
    simp only [hf]
  -- so `τ t - τ s = c F + d γ`, by injectivity of the pull-back along `π`
  have hτ : τ t - τ s = c • hα.curvature + mextDerivₗ IB 1 γ := by
    refine ManifoldTotalSpace.mpullback_projContMDiffMap_injective Circle P IB (𝓡 1) ?_
    rw [map_sub, ← hslice 1 t (by simp), ← hslice 0 s (by simp), hdβ, add_sub_cancel_left,
      map_add, map_smul, hα.mpullback_curvature, ← SmoothForm.mextDerivₗ_mpullback, ← hβ]
    simp [map_sub, map_smul]
  refine (hα.mk_sub_mk_eq_smul_realFirstChernClass_iff _ _ _).2 ?_
  rw [hτ, exactForms_succ]
  convert LinearMap.mem_range_self _ γ using 1
  module

end Cohomology

end IsCouplingForm

end SymplecticGeometry

end
