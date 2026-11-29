/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.RealChernClass
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Topology.VectorBundle.Associated.Pullback
import SymplecticGeometry.Topology.VectorBundle.Associated.Pullback
import SymplecticGeometry.Topology.FiberBundle.Associated.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic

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
(`TauCeti.Manifold.sectionCoord`); the section `τ ∘ f` of `f *ᵖ P` is smooth near `b`, and
pulls `f^* α` back to `f^* (τ^* α)`, so the local formula `powerConnection_apply_frame` gives
`[τ (f b), dg + i k (τ^* α)(df ·) g(b)]` on the left. On the right, `alongMap` is the derivative
of `g` plus the Christoffel form of `D_k` in the preferred frame at `f b`, which is the same
`i k τ^* α` by `powerConnection_apply_trivializationAt` on sections with constant coordinate.

For a section `u₀` of `PowerBundle P k` differentiable at `f b`, Tau Ceti's
`CovariantDerivative.alongMap_pullback` then gives the naturality of the connection covector of
`UnitFrame.lean`: the covector of the pulled-back section at `b` is that of `u₀` at `f b`
composed with `mfderiv f b`.

## Main results

* `SymplecticGeometry.pullbackContinuousLinearEquiv_powerConnection_mpullback_pullbackLift`: the
  derivative for `powerConnection (f^* α) k` of a section along `f`, read back in
  `PowerBundle P k`, is its derivative along `f` for `powerConnection α k`.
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
  have hg : MDifferentiableAt IB' 𝓘(ℝ, PowerModel k) g b := hu
  -- Where `f y ∈ U`, the section `u` reads `[τ (f y), g y]`.
  have hug (y : B') (hy : f y ∈ U) :
      u y = AssociatedBundle.mk Circle (τ (f y)) (g y) := by
    rw [← AssociatedBundle.trivializationAt_symm_eq_mk hy,
      show g y = _ from sectionCoord_apply (𝕜 := ℝ) (F := PowerModel k) (f : B' → B) u y₀ y,
      e₀.continuousLinearMapAt_apply_of_mem ℝ (heU ▸ hy)]
    exact (e₀.symm_apply_apply_mk (heU ▸ hy) (u y)).symm
  -- The section `τ ∘ f` of `f *ᵖ P` is smooth over `f ⁻¹' U`.
  have hσ : ContMDiffOn IB' (IB'.prod (𝓡 1)) ∞
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle ((f : B' → B) *ᵖ P)
        ⟨y, (τ (f y) : ((f : B' → B) *ᵖ P) y)⟩) ((f : B' → B) ⁻¹' U) := by
    intro y hy
    refine (ManifoldTotalSpace.contMDiffWithinAt_pullback_iff f (f.contMDiff _)).2
      ⟨contMDiffWithinAt_id, ?_⟩
    simp only [Pullback.lift_mk]
    simpa only [Function.comp_def, PrincipalBundle.manifoldLocalSection_def] using
      ((PrincipalBundle.contMDiffOn_manifoldLocalSection (IB := IB) (IG := 𝓡 1) (n := ∞)
      y₀) _ hy).comp y (f.contMDiff y).contMDiffWithinAt
      (Set.mapsTo_preimage _ _)
  have hb : b ∈ (f : B' → B) ⁻¹' U := hy₀
  have hUf : IsOpen ((f : B' → B) ⁻¹' U) := hU.preimage f.contMDiff.continuous
  -- The left side, by the local formula in the section `τ ∘ f` of `f *ᵖ P`.
  have hL := powerConnection_apply_frame _ k (hα.mpullback_pullbackLift f) hUf hσ hb hg
    (s := fun y ↦ (AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y).symm (u y))
    (fun y hy ↦ (AssociatedBundle.pullbackContinuousLinearEquiv_symm_apply
      (F := PowerModel k) f y (u y)).trans (by
        rw [hug y hy]
        exact AssociatedBundle.pullbackEquiv_symm_mk (F := PowerModel k) f y _ _)) v
  -- The right side: the Christoffel form of `D_k` in the preferred frame at `y₀`.
  have hΓ (w : PowerModel k) (v' : TangentSpace IB y₀) :
      christoffelForm (Module.finBasis ℝ (PowerModel k))
        ((powerConnection α k).isCovariantDerivativeOn (s := e₀.baseSet)) y₀ (e₀.symm y₀ w) v' =
      AssociatedBundle.mk Circle (τ y₀)
        ((Complex.I * k * (TauCeti.mpullback IB (IB.prod (𝓡 1))
          (manifoldLocalSection Circle P y₀) α.val y₀ ![v'] : ℝ)) • w) := by
    rw [← covariantDerivative_symm_eq_christoffelForm _ _ hy₀e w,
      powerConnection_apply_trivializationAt α k (f := fun _ ↦ w) mdifferentiableAt_const
        (Filter.eventually_of_mem (hU.mem_nhds hy₀) fun y hy ↦
          AssociatedBundle.trivializationAt_symm_eq_mk hy w) v']
    congr 1
    convert zero_add _ using 2
    simp only [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]
    -- The zero of the tangent space of the model fibre is that of the model fibre.
    rfl
  -- The pull-back of `f^* α` along `τ ∘ f` is the pull-back of `τ^* α` along `f`.
  have hlift : (fun z : ManifoldTotalSpace Circle ((f : B' → B) *ᵖ P) ↦
        ManifoldTotalSpace.homeomorph Circle P
          (Pullback.lift f ((ManifoldTotalSpace.homeomorph Circle ((f : B' → B) *ᵖ P)).symm z))) ∘
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle ((f : B' → B) *ᵖ P)
        ⟨y, (τ (f y) : ((f : B' → B) *ᵖ P) y)⟩) =
      manifoldLocalSection Circle P y₀ ∘ f := by
    funext y
    simp [PrincipalBundle.manifoldLocalSection_def, τ]
  have hA : TauCeti.mpullback IB' (IB'.prod (𝓡 1))
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle ((f : B' → B) *ᵖ P)
        ⟨y, (τ (f y) : ((f : B' → B) *ᵖ P) y)⟩)
      (SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_pullbackLift ∞ (𝓡 1) f f.contMDiff) α).val b ![v] =
      TauCeti.mpullback IB (IB.prod (𝓡 1)) (manifoldLocalSection Circle P y₀) α.val y₀
        ![mfderiv IB' IB f b v] := by
    rw [SmoothForm.coe_mpullback, ← mpullback_comp_at
        ((hσ.contMDiffAt (hUf.mem_nhds hb)).mdifferentiableAt (by simp))
        ((ManifoldTotalSpace.contMDiff_pullbackLift ∞ (𝓡 1) f f.contMDiff).mdifferentiableAt
          (by simp)), hlift, mpullback_comp_at ((f.contMDiff b).mdifferentiableAt (by simp))
        ((PrincipalBundle.contMDiffAt_manifoldLocalSection (IB := IB) (IG := 𝓡 1) (n := ∞)
          y₀).mdifferentiableAt (by simp)), mpullback_apply]
    congr 1
    ext i
    fin_cases i
    rfl
  have hub : u b = e₀.symm y₀ (g b) := by
    rw [hug b hy₀, AssociatedBundle.trivializationAt_symm_eq_mk hy₀]
  rw [hL, CovariantDerivative.alongMap_apply, hub, hΓ, Trivialization.symmL_apply _ hy₀e,
    AssociatedBundle.trivializationAt_symm_eq_mk hy₀, ← AssociatedBundle.mk_add, hA,
    AssociatedBundle.pullbackContinuousLinearEquiv_apply (F := PowerModel k),
    AssociatedBundle.pullbackEquiv_mk (F := PowerModel k)]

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
    ← AssociatedBundle.inner_pullbackContinuousLinearEquiv (𝕜 := ℂ) f b, map_smul,
    pullbackContinuousLinearEquiv_powerConnection_mpullback_pullbackLift k f hα hg,
    he, CovariantDerivative.alongMap_pullback _ _ hf hu₀, ContinuousLinearMap.comp_apply]
  -- The two sides differ only in the instances of the fibre at `f b`, seen as a fibre of the
  -- pull-back `f *ᵖ PowerBundle P k` on the left.
  rfl

end SymplecticGeometry

end
