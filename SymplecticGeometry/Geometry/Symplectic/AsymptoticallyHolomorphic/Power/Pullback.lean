/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Sphere
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.RealChernClass
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Topology.VectorBundle.Associated.Pullback
import SymplecticGeometry.Topology.VectorBundle.Associated.Pullback
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Pullback.Section
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.SectionCoord

/-!
# The connection on the powers of a pulled-back circle bundle

Let `f : B' → B` be a smooth map, `P → B` a smooth principal `Circle`-bundle with a connection
form `α`, and `k` an integer. The pull-back bundle `f *ᵖ P` carries the pulled-back connection
form `f^* α` (`SymplecticGeometry.IsCircleConnectionForm.mpullback_pullbackLift`), and
`PowerBundle (f *ᵖ P) k` is identified fibrewise with the fibre of `PowerBundle P k` at `f b` by
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv ℂ f b`. This file shows that, under this
identification, the connection `powerConnection (f^* α) k` is covariant differentiation along `f`
for `powerConnection α k` (Tau Ceti's `CovariantDerivative.alongMap`): the pull-back of `D_k` is
the power connection of the pulled-back form.

The proof is first done for sections along a further map `h : R → B'` differentiable at `z`, and
reads both sides in the preferred trivializations. Let `τ` be the preferred local section of `P`
at `f (h z)`. Near `z`, a section of `PowerBundle P k` along `f ∘ h` and the corresponding
section of `PowerBundle (f *ᵖ P) k` along `h` have the same coordinates
(`TauCeti.AssociatedBundle.sectionCoord_pullbackContinuousLinearEquiv_symm`), and near `h z` the
preferred local section of `f *ᵖ P` at `h z` is `τ ∘ f`
(`TauCeti.PrincipalBundle.manifoldLocalSection_pullback`). This section pulls `f^* α` back to
`f^* (τ^* α)` (`TauCeti.ManifoldTotalSpace.mpullback_mpullback_pullbackLift`), so the Christoffel
forms of both sides (`SymplecticGeometry.christoffelForm_powerConnection`) agree, with
`mfderiv (f ∘ h) z = mfderiv f (h z) ∘ mfderiv h z`. The case `h = id` gives the derivative of
`powerConnection (f^* α) k` itself, by Tau Ceti's `CovariantDerivative.alongMap_id`.

For a section `u₀` of `PowerBundle P k` differentiable at `f b`, Tau Ceti's
`CovariantDerivative.alongMap_pullback` then gives the naturality of the connection covector of
`UnitFrame.lean`: the covector of the pulled-back section at `b` is that of `u₀` at `f b`
composed with `mfderiv f b`, since the comparison preserves the real inner product of the fibres
(`TauCeti.AssociatedBundle.inner_pullbackEquiv`). Applied to the projection of the bundle of
unitary frames of `PowerBundle (f *ᵖ P) k`, the case of a further map computes the connection
form `PowerBundle.sphereConnectionForm` of `f^* α` through the connection of `P`.

## Main results

* `SymplecticGeometry.pullbackContinuousLinearEquiv_alongMap_powerConnection_mpullback_pullbackLift`
  says that the derivative along a map `h` for `powerConnection (f^* α) k` of a section along `h`,
  read back in `PowerBundle P k`, is its derivative along `f ∘ h` for `powerConnection α k`.
* `SymplecticGeometry.pullbackContinuousLinearEquiv_powerConnection_mpullback_pullbackLift`: the
  case `h = id`, for the derivative of `powerConnection (f^* α) k` itself.
* `SymplecticGeometry.sphereConnectionForm_mpullback_pullbackLift_apply`: the connection form of
  the frame bundle of `PowerBundle (f *ᵖ P) k`, read through the comparison in
  `PowerBundle P k`.
* `SymplecticGeometry.connectionCovector_mpullback_pullbackLift`: the connection covector of the
  pull-back of a section `u₀` at `b` is that of `u₀` at `f b`, composed with `mfderiv f b`.
* `SymplecticGeometry.connectionCovector_mpullback_pullbackLift_apply_mfderiv`: the connection
  covector of a section of `PowerBundle (f *ᵖ P) k` on the image of `mfderiv h z`, through its
  derivative along `f ∘ h` read in `PowerBundle P k`.
* `SymplecticGeometry.pullbackContinuousLinearEquiv_symm_inv_norm_smul`: the comparison commutes
  with normalization.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter II, §6
  (the connection induced on a pulled-back bundle).
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.Manifold TauCeti.PrincipalBundle
open scoped Manifold ContDiff Topology InnerProductSpace

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, Nonempty (P b)] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  {EB' HB' B' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners ℝ EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  [IsManifold IB' ∞ B']

variable {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} (k : ℤ)
  (f : C^∞⟮IB', B'; IB, B⟯)

/-- **The pull-back of the power connection, along a further map.** Let `f : B' → B` be smooth,
`α` a real one-form on the total space of `P` and `f^* α` its pull-back to `f *ᵖ P`. Let
`h : R → B'` be differentiable at `z` and `u` a section of `PowerBundle P k` along `f ∘ h`. The
derivative along `h` at `z`, for `powerConnection (f^* α) k`, of the corresponding section
`p ↦ (e (h p))⁻¹ (u p)` of `PowerBundle (f *ᵖ P) k` along `h`, followed by the comparison
`e (h z)`, is the derivative of `u` along `f ∘ h` for `powerConnection α k`. Here `e y` is
`AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y`. -/
theorem pullbackContinuousLinearEquiv_alongMap_powerConnection_mpullback_pullbackLift
    {ER HR R : Type*} [NormedAddCommGroup ER] [NormedSpace ℝ ER] [TopologicalSpace HR]
    {K : ModelWithCorners ℝ ER HR} [TopologicalSpace R] [ChartedSpace HR R]
    {h : R → B'} {u : Π p, PowerBundle P k (f (h p))} {z : R}
    (hh : MDifferentiableAt K IB' h z) (w : TangentSpace K z) :
    AssociatedBundle.pullbackContinuousLinearEquiv ℂ f (h z)
        ((powerConnection (SmoothForm.mpullback _
          (ManifoldTotalSpace.contMDiff_pullbackLift ∞ (𝓡 1) f f.contMDiff) α) k).alongMap K h
          (fun p ↦ (AssociatedBundle.pullbackContinuousLinearEquiv ℂ f (h p)).symm (u p)) z w) =
      (powerConnection α k).alongMap K ((f : B' → B) ∘ h) u z w := by
  set τ : ∀ y, P y := localSection Circle P (f (h z))
  set e₀ := trivializationAt (PowerModel k) (PowerBundle P k) (f (h z))
  set e₁ := trivializationAt (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) (h z)
  have hy₀ := mem_baseSet_trivializationAt Circle P (f (h z))
  have hy₀e : f (h z) ∈ e₀.baseSet := by rwa [AssociatedBundle.baseSet_trivializationAt]
  have hb₀e : h z ∈ e₁.baseSet := by rwa [AssociatedBundle.baseSet_trivializationAt]
  have hf : MDifferentiableAt IB' IB f (h z) := (f.contMDiff (h z)).mdifferentiableAt (by simp)
  -- Near `z`, the two sections have the same coordinates in the preferred trivializations.
  have hc := AssociatedBundle.sectionCoord_pullbackContinuousLinearEquiv_symm (𝕜 := ℝ) (𝕜' := ℂ)
    f hh.continuousAt u
  -- The comparison `e (h z)` sends the preferred frame at `h z` to that at `f (h z)`.
  have hsymm (x : PowerModel k) :
      AssociatedBundle.pullbackContinuousLinearEquiv (P := P) (F := PowerModel k) ℂ f (h z)
        (e₁.symmL ℝ (h z) x) = e₀.symmL ℝ (f (h z)) x := by
    rw [Trivialization.symmL_apply _ hb₀e, Trivialization.symmL_apply _ hy₀e,
      AssociatedBundle.trivializationAt_symm_eq_mk (P := (f : B' → B) *ᵖ P) hy₀,
      AssociatedBundle.trivializationAt_symm_eq_mk hy₀, localSection_pullback f hy₀,
      AssociatedBundle.pullbackContinuousLinearEquiv_apply (F := PowerModel k),
      AssociatedBundle.pullbackEquiv_mk (F := PowerModel k)]
  -- The section `τ`, in the charted total space, is the preferred local section of `P` at
  -- `f (h z)`; near `h z`, the preferred local section of `f *ᵖ P` at `h z` is `τ ∘ f`.
  have hτ : (fun x ↦ ManifoldTotalSpace.homeomorph Circle P ⟨x, τ x⟩) =
      manifoldLocalSection Circle P (f (h z)) :=
    funext fun x ↦ (PrincipalBundle.manifoldLocalSection_def Circle P (f (h z)) x).symm
  have hτf := manifoldLocalSection_pullback (G := Circle) (P := P) f (h z)
  set g := sectionCoord ℝ (F := PowerModel k) ((f : B' → B) ∘ h) u (f (h z))
  set c : ℂ := Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
    (manifoldLocalSection Circle P (f (h z))) α.val (f (h z))
      ![mfderiv IB' IB f (h z) (mfderiv K IB' h z w)] : ℝ)
  -- Both sides, read in the preferred trivializations.
  have hR : (powerConnection α k).alongMap K ((f : B' → B) ∘ h) u z w =
      e₀.symmL ℝ (f (h z)) (mvfderiv K g z w) + c • u z := by
    rw [CovariantDerivative.alongMap_apply, christoffelForm_powerConnection,
      powerConnectionForm_apply, mfderiv_comp z hf hh, ContinuousLinearMap.comp_apply]
    rfl
  have hL : (powerConnection (SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_pullbackLift ∞ (𝓡 1) f f.contMDiff) α) k).alongMap K h
        (fun p ↦ (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ f (h p)).symm (u p)) z w =
      e₁.symmL ℝ (h z) (mvfderiv K g z w) +
        c • (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ f (h z)).symm (u z) := by
    rw [CovariantDerivative.alongMap_apply, hc.mvfderiv_eq, christoffelForm_powerConnection,
      powerConnectionForm_apply, hτf.mpullback_eq, SmoothForm.coe_mpullback,
      ManifoldTotalSpace.mpullback_mpullback_pullbackLift f ((f.contMDiff (h z)).of_le (by simp))
        (hτ ▸ (PrincipalBundle.contMDiffAt_manifoldLocalSection (IB := IB) (IG := 𝓡 1) (n := 1)
          (f (h z)))),
      mpullback_apply_one, hτ]
  rw [hL, hR, map_add, map_smul, hsymm, ContinuousLinearEquiv.apply_symm_apply
    (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P) (F := PowerModel k) ℂ f
      (h z)) (u z)]
  -- The two sides differ only in the instances of the fibre at `f (h z)`, seen as a fibre of the
  -- pull-back `f *ᵖ PowerBundle P k` on the left.
  rfl

/-- **The pull-back of the power connection.** Let `f : B' → B` be smooth, `α` a real one-form on
the total space of `P` and `f^* α` its pull-back to `f *ᵖ P`. Let `u` be a section of
`PowerBundle P k` along `f` whose coordinate in the preferred trivialization at `f b` is
differentiable at `b`, as it is when `u` is differentiable at `b` as a section of
`f *ᵖ PowerBundle P k`
(`TauCeti.Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback`). The derivative
at `b` of the corresponding section `y ↦ (e y)⁻¹ (u y)` of `PowerBundle (f *ᵖ P) k` for
`powerConnection (f^* α) k`, followed by the comparison `e b`, is the derivative of `u` along `f`
for `powerConnection α k`. Here `e y` is `AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y`. -/
theorem pullbackContinuousLinearEquiv_powerConnection_mpullback_pullbackLift
    {u : Π y, PowerBundle P k (f y)} {b : B'}
    (hu : MDifferentiableAt IB' 𝓘(ℝ, PowerModel k)
      (sectionCoord ℝ (F := PowerModel k) (f : B' → B) u (f b)) b)
    (v : TangentSpace IB' b) :
    AssociatedBundle.pullbackContinuousLinearEquiv ℂ f b
        (powerConnection (SmoothForm.mpullback _
          (ManifoldTotalSpace.contMDiff_pullbackLift ∞ (𝓡 1) f f.contMDiff) α) k
          (fun y ↦ (AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y).symm (u y)) b v) =
      (powerConnection α k).alongMap IB' f u b v := by
  -- The section of `PowerBundle (f *ᵖ P) k` is differentiable at `b`, since near `b` its
  -- coordinate is that of `u`.
  have hX : MDifferentiableAt IB' (IB'.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y
        ((AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ f y).symm (u y))) b :=
    (mdifferentiableAt_sectionCoord_iff (𝕜 := ℝ) (F := PowerModel k) id _ mdifferentiableAt_id
      (mem_baseSet_trivializationAt (PowerModel k) _ b)).1
      (hu.congr_of_eventuallyEq
        (AssociatedBundle.sectionCoord_pullbackContinuousLinearEquiv_symm (𝕜 := ℝ) (𝕜' := ℂ) f
          continuousAt_id u))
  rw [← CovariantDerivative.alongMap_id _ hX]
  exact pullbackContinuousLinearEquiv_alongMap_powerConnection_mpullback_pullbackLift k f
    mdifferentiableAt_id v

/-- **The connection covector under pull-back.** Let `f : B' → B` be smooth, `α` a real one-form
on the total space of `P` and `f^* α` its pull-back to `f *ᵖ P`. For a section `u₀` of
`PowerBundle P k` differentiable at `f b`, the connection covector at `b` of its pull-back
`y ↦ (e y)⁻¹ (u₀ (f y))`, a section of `PowerBundle (f *ᵖ P) k`, for `powerConnection (f^* α) k`, is
the connection covector of `u₀` at `f b` for `powerConnection α k`, composed with `mfderiv f b`.
Here `e y` is `AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y`. -/
theorem connectionCovector_mpullback_pullbackLift
    {u₀ : Π y, PowerBundle P k y} {b : B'}
    (hu₀ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u₀ y)) (f b))
    (v : TangentSpace IB' b) :
    connectionCovector (SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_pullbackLift ∞ (𝓡 1) f f.contMDiff) α) k
        (fun y ↦ (AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y).symm (u₀ (f y))) b v =
      connectionCovector α k u₀ (f b) (mfderiv IB' IB f b v) := by
  have hf : MDifferentiableAt IB' IB f b := (f.contMDiff b).mdifferentiableAt (by simp)
  have hg := mdifferentiableAt_sectionCoord (𝕜 := ℝ) (F := PowerModel k) (f : B' → B)
    (fun y ↦ u₀ (f y)) (hu₀.comp b hf) (mem_baseSet_trivializationAt (PowerModel k) _ (f b))
  -- The comparison `e b` lands in the fibre of `PowerBundle P k` at `f b`, written as a pull-back.
  have he : AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℂ f b
      ((AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℂ f b).symm (u₀ (f b))) = u₀ (f b) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  rw [connectionCovector_apply, connectionCovector_apply,
    ← AssociatedBundle.inner_pullbackEquiv f b,
    ← AssociatedBundle.pullbackContinuousLinearEquiv_apply (𝕜 := ℂ) f b,
    ← AssociatedBundle.pullbackContinuousLinearEquiv_apply (𝕜 := ℂ) f b, map_smul,
    pullbackContinuousLinearEquiv_powerConnection_mpullback_pullbackLift k f hg,
    he, CovariantDerivative.alongMap_pullback _ _ hf hu₀, ContinuousLinearMap.comp_apply]
  -- The two sides differ only in the instances of the fibre at `f b`, seen as a fibre of the
  -- pull-back `f *ᵖ PowerBundle P k` on the left.
  rfl

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [IsManifold IB' ∞ B'] in
/-- The comparison `e y = AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y` commutes with
normalization: `e y⁻¹ (‖v‖⁻¹ • v) = ‖e y⁻¹ v‖⁻¹ • e y⁻¹ v` for `v` in the fibre of
`PowerBundle P k` at `f y`. -/
theorem pullbackContinuousLinearEquiv_symm_inv_norm_smul (y : B') (v : PowerBundle P k (f y)) :
    (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P) (F := PowerModel k) ℂ
        f y).symm (‖v‖⁻¹ • v) =
      ‖(AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℂ f y).symm v‖⁻¹ •
        (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ f y).symm v := by
  set e := AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
    (F := PowerModel k) ℂ f y
  have hv : (e (e.symm v) : PowerBundle P k (f y)) = v := e.apply_symm_apply v
  have hn : ‖(e (e.symm v) : PowerBundle P k (f y))‖ = ‖e.symm v‖ := by simp [e]
  apply e.injective
  refine (e.apply_symm_apply _).trans (Eq.trans ?_
    (map_real_smul e e.continuous _ (e.symm v)).symm)
  rw [← hn, hv]
  -- The two sides differ only in the instances of the fibre at `f y`.
  rfl

/-- **The connection covector of a pulled-back section, along a further map.** Let `f : B' → B`
be smooth, `α` a real one-form on the total space of `P` and `f^* α` its pull-back to `f *ᵖ P`.
Let `h : R → B'` be differentiable at `z` and `W` a section of `PowerBundle (f *ᵖ P) k`
differentiable at `h z`. On `mfderiv h z w`, the connection covector of `W` at `h z` for
`powerConnection (f^* α) k` is `⟪i e (W (h z)), D_k (e ∘ W ∘ h) w⟫`, where
`e y = AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y` and `D_k` is the derivative along
`f ∘ h` for `powerConnection α k`. -/
theorem connectionCovector_mpullback_pullbackLift_apply_mfderiv
    {ER HR R : Type*} [NormedAddCommGroup ER] [NormedSpace ℝ ER] [TopologicalSpace HR]
    {K : ModelWithCorners ℝ ER HR} [TopologicalSpace R] [ChartedSpace HR R]
    {h : R → B'} {W : Π y, PowerBundle ((f : B' → B) *ᵖ P) k y} {z : R}
    (hh : MDifferentiableAt K IB' h z)
    (hW : MDifferentiableAt IB' (IB'.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (W y)) (h z))
    (w : TangentSpace K z) :
    connectionCovector (SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_pullbackLift ∞ (𝓡 1) f f.contMDiff) α) k W (h z)
        (mfderiv K IB' h z w) =
      ⟪Complex.I • AssociatedBundle.pullbackContinuousLinearEquiv (P := P) (F := PowerModel k) ℂ
          f (h z) (W (h z)),
        (powerConnection α k).alongMap K ((f : B' → B) ∘ h)
          (fun p ↦ AssociatedBundle.pullbackContinuousLinearEquiv (P := P) (F := PowerModel k) ℂ
            f (h p) (W (h p))) z w⟫_ℝ := by
  have hc := TauCeti.Manifold.mdifferentiableAt_sectionCoord (𝕜 := ℝ) (F := PowerModel k) id _
    hW (mem_baseSet_trivializationAt (PowerModel k) _ (h z))
  have hcomp := (powerConnection (SmoothForm.mpullback _
    (ManifoldTotalSpace.contMDiff_pullbackLift ∞ (𝓡 1) f f.contMDiff) α) k).alongMap_comp
      id _ hh mdifferentiableAt_id hc
  rw [CovariantDerivative.alongMap_id _ hW] at hcomp
  have key := pullbackContinuousLinearEquiv_alongMap_powerConnection_mpullback_pullbackLift k f
    (α := α) (u := fun p ↦ AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
      (F := PowerModel k) ℂ f (h p) (W (h p))) hh w
  simp only [ContinuousLinearEquiv.symm_apply_apply] at key
  rw [connectionCovector_apply, ← ContinuousLinearMap.comp_apply, ← hcomp,
    ← AssociatedBundle.inner_pullbackEquiv f,
    ← AssociatedBundle.pullbackContinuousLinearEquiv_apply (𝕜 := ℂ),
    ← AssociatedBundle.pullbackContinuousLinearEquiv_apply (𝕜 := ℂ), map_smul]
  -- `key` is stated along `h`, the goal along `id ∘ h`, which unfolds to it.
  erw [key]

attribute [local instance] finrank_real_complex_fact' Bundle.contMDiffFiberBundle_circleFiber in
/-- **The connection form of the frame bundle of a pulled-back power.** Let `f : B' → B` be
smooth, `α` a connection form on `P` and `f^* α` its pull-back to `f *ᵖ P`. At a unitary frame `φ`
of `PowerBundle (f *ᵖ P) k` over `π φ`, the connection form
`PowerBundle.sphereConnectionForm` of `f^* α` takes on `v` the value `⟪i u φ, D_k u v⟫`, where
`u = (φ ↦ e (π φ) (φ 1))` is the tautological vector carried to `PowerBundle P k` by the
comparison `e y = AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y`, and `D_k u` is its
derivative along `f ∘ π` for `powerConnection α k`. -/
theorem sphereConnectionForm_mpullback_pullbackLift_apply (hα : IsCircleConnectionForm α)
    (φ : ManifoldTotalSpace Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) ℂ))
    (v : TangentSpace (IB'.prod (𝓡 1)) φ) :
    (PowerBundle.sphereConnectionForm (hα.mpullback_pullbackLift f) k).val φ ![v] =
      ⟪Complex.I • AssociatedBundle.pullbackContinuousLinearEquiv (P := P) (F := PowerModel k) ℂ
          f
          ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
          (((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1),
        (powerConnection α k).alongMap (IB'.prod (𝓡 1))
          ((f : B' → B) ∘ fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
          (fun φ ↦ AssociatedBundle.pullbackContinuousLinearEquiv (P := P) (F := PowerModel k)
            ℂ f
            ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
            (((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1)) φ v⟫_ℝ := by
  have hπ := (ManifoldTotalSpace.contMDiff_proj 1 _ _ IB' (𝓡 1) _).mdifferentiableAt one_ne_zero
    (x := φ)
  have key := pullbackContinuousLinearEquiv_alongMap_powerConnection_mpullback_pullbackLift k f
    (α := α) (u := fun φ ↦ AssociatedBundle.pullbackContinuousLinearEquiv (P := P)
      (F := PowerModel k) ℂ f
      ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
      (((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1)) hπ v
  simp only [ContinuousLinearEquiv.symm_apply_apply] at key
  rw [PowerBundle.sphereConnectionForm_apply, ← key, ← AssociatedBundle.inner_pullbackEquiv f,
    ← AssociatedBundle.pullbackContinuousLinearEquiv_apply (𝕜 := ℂ),
    ← AssociatedBundle.pullbackContinuousLinearEquiv_apply (𝕜 := ℂ), map_smul]

end SymplecticGeometry

end
