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

The proof reads both sides in the preferred local section `τ` of `P` at `f b`. A section `u` of
`PowerBundle P k` along `f` reads `[τ ∘ f, g]` near `b`, for `g` its coordinate
(`TauCeti.Manifold.sectionCoord`); the section `τ ∘ f` of `f *ᵖ P` is smooth near `b`
(`TauCeti.ManifoldTotalSpace.contMDiffOn_pullback_comp`), and pulls `f^* α` back to `f^* (τ^* α)`
(`TauCeti.ManifoldTotalSpace.mpullback_mpullback_pullbackLift`), so the local formula
`powerConnection_apply_frame` gives `[τ (f b), dg + i k (τ^* α)(df ·) g(b)]` on the left. On the
right, `alongMap` is the derivative of `g` plus the Christoffel form of `D_k` in the preferred frame
at `f b`, which is the same `i k τ^* α` (`SymplecticGeometry.christoffelForm_powerConnection`).

For a section `u₀` of `PowerBundle P k` differentiable at `f b`, Tau Ceti's
`CovariantDerivative.alongMap_pullback` then gives the naturality of the connection covector of
`UnitFrame.lean`: the covector of the pulled-back section at `b` is that of `u₀` at `f b`
composed with `mfderiv f b`, since the comparison preserves the real inner product of the fibres
(`TauCeti.AssociatedBundle.inner_pullbackEquiv`).

The same holds for sections along a further map `h : R → B'` differentiable at `z`. Here both
sides are read directly in the preferred trivializations: near `z`, a section along `h` of
`PowerBundle (f *ᵖ P) k` and its image along `f ∘ h` have the same coordinates
(`TauCeti.AssociatedBundle.trivializationAt_pullbackEquiv_snd`), since the preferred local section
of `f *ᵖ P` at `h z` is `τ ∘ f` (`TauCeti.PrincipalBundle.localSection_pullback`); the two
Christoffel terms agree as above, with `mfderiv (f ∘ h) z = mfderiv f (h z) ∘ mfderiv h z`.
Applied to the projection of the bundle of unitary frames of `PowerBundle (f *ᵖ P) k`, this
computes the connection form `PowerBundle.sphereConnectionForm` of `f^* α` through the
connection of `P`.

## Main results

* `SymplecticGeometry.pullbackContinuousLinearEquiv_powerConnection_mpullback_pullbackLift`: the
  derivative for `powerConnection (f^* α) k` of a section along `f`, read back in
  `PowerBundle P k`, is its derivative along `f` for `powerConnection α k`.
* `pullbackContinuousLinearEquiv_alongMap_powerConnection_mpullback_pullbackLift`:
  the same for sections along a further map `h`, differentiated along `h` and along `f ∘ h`.
* `SymplecticGeometry.sphereConnectionForm_mpullback_pullbackLift_apply`: the connection form of
  the frame bundle of `PowerBundle (f *ᵖ P) k`, read through the comparison in
  `PowerBundle P k`.
* `SymplecticGeometry.connectionCovector_mpullback_pullbackLift`: the connection covector of the
  pull-back of a section `u₀` at `b` is that of `u₀` at `f b`, composed with `mfderiv f b`.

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

/-- **The pull-back of the power connection.** Let `f : B' → B` be smooth, `α` a connection form
on `P` and `f^* α` its pull-back to `f *ᵖ P`. Let `u` be a section of `PowerBundle P k` along `f`
whose coordinate in the preferred trivialization at `f b` is differentiable at `b`, as it is when
`u` is differentiable at `b` as a section of `f *ᵖ PowerBundle P k`
(`TauCeti.Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback`). The derivative
at `b` of the corresponding section `y ↦ (e y)⁻¹ (u y)` of `PowerBundle (f *ᵖ P) k` for
`powerConnection (f^* α) k`, followed by the comparison `e b`, is the derivative of `u` along `f`
for `powerConnection α k`. Here `e y` is `AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y`. -/
theorem pullbackContinuousLinearEquiv_powerConnection_mpullback_pullbackLift
    (hα : IsCircleConnectionForm α) {u : Π y, PowerBundle P k (f y)} {b : B'}
    (hu : MDifferentiableAt IB' 𝓘(ℝ, PowerModel k)
      (sectionCoord ℝ (F := PowerModel k) (f : B' → B) u (f b)) b)
    (v : TangentSpace IB' b) :
    AssociatedBundle.pullbackContinuousLinearEquiv ℂ f b
        (powerConnection (SmoothForm.mpullback _
          (ManifoldTotalSpace.contMDiff_pullbackLift ∞ (𝓡 1) f f.contMDiff) α) k
          (fun y ↦ (AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y).symm (u y)) b v) =
      (powerConnection α k).alongMap IB' f u b v := by
  set y₀ := f b
  set τ : ∀ y, P y := localSection Circle P y₀
  set U := (trivializationAt Circle P y₀).baseSet
  set e₀ := trivializationAt (PowerModel k) (PowerBundle P k) y₀
  set g : B' → PowerModel k := sectionCoord ℝ (F := PowerModel k) (f : B' → B) u y₀
  have hU : IsOpen U := (trivializationAt Circle P y₀).open_baseSet
  have hy₀ : y₀ ∈ U := mem_baseSet_trivializationAt Circle P y₀
  have heU : e₀.baseSet = U := AssociatedBundle.baseSet_trivializationAt y₀
  have hy₀e : y₀ ∈ e₀.baseSet := heU ▸ hy₀
  -- Where `f y ∈ U`, the section `u` reads `[τ (f y), g y]`.
  have hug (y : B') (hy : f y ∈ U) :
      u y = AssociatedBundle.mk Circle (τ (f y)) (g y) := by
    rw [← AssociatedBundle.trivializationAt_symm_eq_mk hy,
      show g y = _ from sectionCoord_apply (𝕜 := ℝ) (F := PowerModel k) (f : B' → B) u y₀ y,
      e₀.continuousLinearMapAt_apply_of_mem ℝ (heU ▸ hy)]
    exact (e₀.symm_apply_apply_mk (heU ▸ hy) (u y)).symm
  -- The section `τ`, in the charted total space, is the preferred local section of `P` at `y₀`.
  have hτ : (fun x ↦ ManifoldTotalSpace.homeomorph Circle P ⟨x, τ x⟩) =
      manifoldLocalSection Circle P y₀ :=
    funext fun x ↦ (PrincipalBundle.manifoldLocalSection_def Circle P y₀ x).symm
  -- The section `τ ∘ f` of `f *ᵖ P` is smooth over `f ⁻¹' U`.
  have hσ := ManifoldTotalSpace.contMDiffOn_pullback_comp f f.contMDiff (s := τ)
    (hτ ▸ PrincipalBundle.contMDiffOn_manifoldLocalSection (IB := IB) (IG := 𝓡 1) (n := ∞) y₀)
  have hb : b ∈ (f : B' → B) ⁻¹' U := hy₀
  have hUf : IsOpen ((f : B' → B) ⁻¹' U) := hU.preimage f.contMDiff.continuous
  -- The left side, by the local formula in the section `τ ∘ f` of `f *ᵖ P`.
  have hL := powerConnection_apply_frame _ k (hα.mpullback_pullbackLift f) hUf hσ hb hu
    (s := fun y ↦ (AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y).symm (u y))
    (fun y hy ↦ (AssociatedBundle.pullbackContinuousLinearEquiv_symm_apply
      (F := PowerModel k) f y (u y)).trans (by
        rw [hug y hy]
        exact AssociatedBundle.pullbackEquiv_symm_mk (F := PowerModel k) f y _ _)) v
  -- The pull-back of `f^* α` along `τ ∘ f` is the pull-back of `τ^* α` along `f`.
  rw [hL, CovariantDerivative.alongMap_apply, christoffelForm_powerConnection,
    powerConnectionForm_apply, hug b hy₀, Trivialization.symmL_apply _ hy₀e,
    AssociatedBundle.trivializationAt_symm_eq_mk hy₀, ← AssociatedBundle.mk_smul_scalar,
    ← AssociatedBundle.mk_add, SmoothForm.coe_mpullback,
    ManifoldTotalSpace.mpullback_mpullback_pullbackLift f ((f.contMDiff b).of_le (by simp))
      (hτ ▸ (PrincipalBundle.contMDiffAt_manifoldLocalSection (IB := IB) (IG := 𝓡 1) (n := 1)
        y₀)),
    mpullback_apply_one, hτ,
    AssociatedBundle.pullbackContinuousLinearEquiv_apply (F := PowerModel k),
    AssociatedBundle.pullbackEquiv_mk (F := PowerModel k)]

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
  set U := (trivializationAt Circle P (f (h z))).baseSet
  set e₀ := trivializationAt (PowerModel k) (PowerBundle P k) (f (h z))
  set e₁ := trivializationAt (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) (h z)
  have hU : IsOpen U := (trivializationAt Circle P (f (h z))).open_baseSet
  have hy₀ : f (h z) ∈ U := mem_baseSet_trivializationAt Circle P (f (h z))
  have hy₀e : f (h z) ∈ e₀.baseSet := by rwa [AssociatedBundle.baseSet_trivializationAt]
  have hb₀e : h z ∈ e₁.baseSet := by rwa [AssociatedBundle.baseSet_trivializationAt]
  have hf : MDifferentiableAt IB' IB f (h z) := (f.contMDiff (h z)).mdifferentiableAt (by simp)
  -- Near `z`, the two sections have the same coordinates in the preferred trivializations.
  have hc : sectionCoord ℝ (F := PowerModel k) h
        (fun p ↦ (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ f (h p)).symm (u p)) (h z)
        =ᶠ[𝓝 z] sectionCoord ℝ (F := PowerModel k) ((f : B' → B) ∘ h) u (f (h z)) := by
    filter_upwards [(f.contMDiff.continuous.continuousAt.comp hh.continuousAt).preimage_mem_nhds
      (hU.mem_nhds hy₀)] with p hp
    rw [sectionCoord_apply, e₁.continuousLinearMapAt_apply_of_mem ℝ
        (by rwa [AssociatedBundle.baseSet_trivializationAt]),
      AssociatedBundle.trivializationAt_pullbackEquiv_snd f hp,
      AssociatedBundle.pullbackContinuousLinearEquiv_symm_apply (G := Circle) (F := PowerModel k)
        (𝕜 := ℂ) f (h p) (u p),
      Equiv.apply_symm_apply (AssociatedBundle.pullbackEquiv (G := Circle) (P := P)
        (F := PowerModel k) f (h p)) (u p),
      show sectionCoord ℝ (F := PowerModel k) ((f : B' → B) ∘ h) u (f (h z)) p = _ from
        sectionCoord_apply (𝕜 := ℝ) (F := PowerModel k) ((f : B' → B) ∘ h) u (f (h z)) p,
      e₀.continuousLinearMapAt_apply_of_mem ℝ (by rwa [AssociatedBundle.baseSet_trivializationAt])]
    -- The two sides differ only in the instances of the fibre of `PowerBundle P k` at `f (h p)`.
    rfl
  -- The comparison `e (h z)` sends the preferred frame at `h z` to that at `f (h z)`.
  have hsymm (x : PowerModel k) :
      AssociatedBundle.pullbackContinuousLinearEquiv (P := P) (F := PowerModel k) ℂ f (h z)
        (e₁.symmL ℝ (h z) x) = e₀.symmL ℝ (f (h z)) x := by
    rw [Trivialization.symmL_apply _ hb₀e, Trivialization.symmL_apply _ hy₀e,
      AssociatedBundle.trivializationAt_symm_eq_mk (P := (f : B' → B) *ᵖ P) hy₀,
      AssociatedBundle.trivializationAt_symm_eq_mk hy₀, localSection_pullback f hy₀,
      AssociatedBundle.pullbackContinuousLinearEquiv_apply (F := PowerModel k),
      AssociatedBundle.pullbackEquiv_mk (F := PowerModel k)]
  -- Near `h z`, the preferred local section of `f *ᵖ P` at `h z` is `τ ∘ f`.
  have hτ : (fun x ↦ ManifoldTotalSpace.homeomorph Circle P ⟨x, τ x⟩) =
      manifoldLocalSection Circle P (f (h z)) :=
    funext fun x ↦ (PrincipalBundle.manifoldLocalSection_def Circle P (f (h z)) x).symm
  have hτf : manifoldLocalSection Circle ((f : B' → B) *ᵖ P) (h z) =ᶠ[𝓝 (h z)]
      fun y ↦ ManifoldTotalSpace.homeomorph Circle ((f : B' → B) *ᵖ P)
        ⟨y, (τ (f y) : ((f : B' → B) *ᵖ P) y)⟩ := by
    filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hy₀)]
      with y hy
    rw [PrincipalBundle.manifoldLocalSection_def, localSection_pullback f hy]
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
/-- **The connection covector under pull-back.** Let `f : B' → B` be smooth, `α` a connection form
on `P` and `f^* α` its pull-back to `f *ᵖ P`. For a section `u₀` of `PowerBundle P k`
differentiable at `f b`, the connection covector at `b` of its pull-back
`y ↦ (e y)⁻¹ (u₀ (f y))`, a section of `PowerBundle (f *ᵖ P) k`, for `powerConnection (f^* α) k`, is
the connection covector of `u₀` at `f b` for `powerConnection α k`, composed with `mfderiv f b`.
Here `e y` is `AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y`. -/
theorem connectionCovector_mpullback_pullbackLift (hα : IsCircleConnectionForm α)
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
    pullbackContinuousLinearEquiv_powerConnection_mpullback_pullbackLift k f hα hg,
    he, CovariantDerivative.alongMap_pullback _ _ hf hu₀, ContinuousLinearMap.comp_apply]
  -- The two sides differ only in the instances of the fibre at `f b`, seen as a fibre of the
  -- pull-back `f *ᵖ PowerBundle P k` on the left.
  rfl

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
