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

Let `f : N → M` be a smooth map, `V` a vector bundle over `M` with a covariant derivative `∇`,
and `f *ᵖ V` the pullback bundle with Tau Ceti's pullback connection
`CovariantDerivative.pullback`. For a field `A` of endomorphisms of `V` differentiable at `f y`,
the derivative of the pulled-back field `z ↦ A (f z)` for the connection that the pullback
connection induces on the endomorphisms of `f *ᵖ V` is the pullback of `∇A`:
`(f^*∇) (A ∘ f) = ∇A ∘ df` (`CovariantDerivative.hom_pullback_apply_comp`). This is the analogue
for endomorphism fields of Tau Ceti's `CovariantDerivative.pullback_apply_comp`, from which it
follows by Tau Ceti's `CovariantDerivative.hom_apply`.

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  (cov : CovariantDerivative I F V)

/-- **The pullback connection on endomorphisms.** Let `f` be a smooth map and `A` a field of
endomorphisms of `V` differentiable at `f y`. For the connection that the pullback connection
`cov.pullback f` induces on the endomorphisms of `f *ᵖ V`, the derivative of `z ↦ A (f z)` at `y`
is the derivative of `A` at `f y`, for the connection that `cov` induces on endomorphisms,
composed with the differential of `f` at `y`. -/
theorem hom_pullback_apply_comp (f : C^∞⟮IN, N; I, M⟯) {A : Π x : M, V x →L[ℝ] V x} {y : N}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] F)) (fun x ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun x ↦ V x →L[ℝ] V x) x (A x)) (f y)) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).hom
        (cov.pullback (J := IN) (ContinuousMap.ofClass f)) (fun z ↦ A (f z)) y =
      (cov.hom cov A (f y)).comp (mfderiv IN I f y) := by
  have hf : MDifferentiableAt IN I (ContinuousMap.ofClass f) y :=
    (f.contMDiff y).mdifferentiableAt (by simp)
  have hAf := (Bundle.Pullback.mdifferentiableAt_hom_section_iff (V := V) (W := V)
    (ContinuousMap.ofClass f) hf fun z ↦ A (f z)).2 (hA.comp y hf)
  ext v w
  -- Test on the pullback of a section of `V` through `w`. The fibre of `f *ᵖ V` at `y` is
  -- `V (f y)` by definition, so `show` retypes `w` to extend it to a section of `V`.
  let s : Π x : M, V x := extend F (show V (f y) from w)
  have hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s) (f y) := mdifferentiableAt_extend ..
  have hsf : MDifferentiableAt IN (IN.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := ContinuousMap.ofClass f *ᵖ V) z (s (f z))) y :=
    TauCeti.Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt (ContinuousMap.ofClass f)
      (σ := fun z ↦ s (f z)) (hs.comp y hf)
  have hw : s (f y) = w := extend_apply_self (F := F) (show V (f y) from w)
  have h₁ := pullback_apply_comp (J := IN) cov (ContinuousMap.ofClass f) hf hs
  have h₂ := pullback_apply_comp (J := IN) cov (ContinuousMap.ofClass f)
    (X := fun x ↦ A x (s x)) hf (hA.clm_bundle_apply hs)
  have h := hom_apply (cov.pullback (J := IN) (ContinuousMap.ofClass f))
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)) hAf hsf v
  -- The fibres of `f *ᵖ V` are those of `V` only up to unfolding `Bundle.Pullback`, so the
  -- equations are chained through the fibres `V (f y)` rather than rewritten, as in the proof of
  -- `CovariantDerivative.IsHermitianLine.pullback`.
  rw [← hw]
  refine h.trans ?_
  refine (congrArg₂ (fun (L L' : TangentSpace IN y →L[ℝ] V (f y)) ↦ L v - A (f y) (L' v))
    h₂ h₁).trans ?_
  exact (hom_apply cov cov hA hs (mfderiv IN I f y v)).symm

end CovariantDerivative

end
