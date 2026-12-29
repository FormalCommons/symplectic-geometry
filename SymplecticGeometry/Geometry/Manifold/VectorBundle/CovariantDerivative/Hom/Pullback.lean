/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback

/-!
# The induced connection on endomorphisms of a pullback bundle

Let `f : N → M` be a continuous map, `V` a vector bundle over `M` with a covariant derivative `∇`,
and `f *ᵖ V` the pullback bundle with Tau Ceti's pullback connection
`CovariantDerivative.pullback`. If `f` is differentiable at `y` and `A` is a field of
endomorphisms of `V` differentiable at `f y`, then the derivative at `y` of the pulled-back field
`z ↦ A (f z)` for the connection that the pullback connection induces on the endomorphisms of
`f *ᵖ V` is the pullback of `∇A`: `(f^*∇) (A ∘ f) = ∇A ∘ df`
(`CovariantDerivative.hom_pullback_apply_comp`). This is the analogue for endomorphism fields of
Tau Ceti's `CovariantDerivative.pullback_apply_comp`, from which it follows by Tau Ceti's
`CovariantDerivative.hom_apply`.

The proof follows the computation in the proof of Tau Ceti's
`CovariantDerivative.IsHermitianLine.pullback`, which shows that a parallel complex structure
pulls back to a parallel one: it tests both sides on the pullback of a section of `V`.

## Main results

* `CovariantDerivative.hom_pullback_apply_comp`: `(f^*∇) (A ∘ f) = ∇A ∘ df`.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  (cov : CovariantDerivative I F V)

/-- **The pullback connection on endomorphisms.** Let `f` be a continuous map, differentiable at
`y`, and `A` a field of endomorphisms of `V` differentiable at `f y`. For the connection that the
pullback connection `cov.pullback f` induces on the endomorphisms of `f *ᵖ V`, the derivative of
`z ↦ A (f z)` at `y` is the derivative of `A` at `f y`, for the connection that `cov` induces on
endomorphisms, composed with the differential of `f` at `y`. -/
theorem hom_pullback_apply_comp (f : C(N, M))
    [ContMDiffVectorBundle 1 F ((f : N → M) *ᵖ V) IN] {A : Π x : M, V x →L[𝕜] V x} {y : N}
    (hf : MDifferentiableAt IN I f y)
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] F)) (fun x ↦ TotalSpace.mk' (F →L[𝕜] F)
      (E := fun x ↦ V x →L[𝕜] V x) x (A x)) (f y)) :
    (cov.pullback (J := IN) f).hom
        (cov.pullback (J := IN) f) (fun z ↦ A (f z)) y =
      (cov.hom cov A (f y)).comp (mfderiv IN I f y) := by
  have hAf := (Bundle.Pullback.mdifferentiableAt_hom_section_iff (V := V) (W := V)
    f hf fun z ↦ A (f z)).2 (hA.comp y hf)
  ext v w
  -- Test on the pullback of a section of `V` through `w`. The fibre of `f *ᵖ V` at `y` is
  -- `V (f y)` by definition, so `show` retypes `w` to extend it to a section of `V`.
  let s : Π x : M, V x := extend F (show V (f y) from w)
  have hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (T% s) (f y) := mdifferentiableAt_extend ..
  have hsf : MDifferentiableAt IN (IN.prod 𝓘(𝕜, F))
      (fun z ↦ TotalSpace.mk' F (E := f *ᵖ V) z (TauCeti.sectionPullback f s z)) y :=
    TauCeti.Manifold.mdifferentiableAt_sectionPullback f hf hs
  have hw : s (f y) = w := extend_apply_self (F := F) (show V (f y) from w)
  -- Tau Ceti's `pullback_apply_comp` writes the pulled-back section pointwise.
  have hsf' : TauCeti.sectionPullback f s = fun z ↦ s (f z) :=
    funext (TauCeti.sectionPullback_apply f s)
  have h₁ := pullback_apply_comp (J := IN) cov f hf hs
  have h₂ := pullback_apply_comp (J := IN) cov f
    (X := fun x ↦ A x (s x)) hf (hA.clm_bundle_apply hs)
  have h := hom_apply (cov.pullback (J := IN) f)
    (cov.pullback (J := IN) f) hAf hsf v
  rw [hsf'] at h
  -- The fibres of `f *ᵖ V` are those of `V` only up to unfolding `Bundle.Pullback`, so the
  -- equations are chained through the fibres `V (f y)` rather than rewritten, as in the proof of
  -- `CovariantDerivative.IsHermitianLine.pullback`.
  rw [← hw]
  refine h.trans ?_
  refine (congrArg₂ (fun (L L' : TangentSpace IN y →L[𝕜] V (f y)) ↦ L v - A (f y) (L' v))
    h₂ h₁).trans ?_
  exact (hom_apply cov cov hA hs (mfderiv IN I f y v)).symm

end CovariantDerivative

end
