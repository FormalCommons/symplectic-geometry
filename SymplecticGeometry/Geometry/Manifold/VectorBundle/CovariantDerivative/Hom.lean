/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Finite regularity of the induced connection on a Hom bundle

Tau Ceti's `CovariantDerivative.hom` is the connection on the bundle `Hom(V, W)` induced by
connections on `V` and `W`, and Tau Ceti shows that it is smooth when they are
(`CovariantDerivative.contMDiff_hom` and the instance after it). This file gives the same for a
finite order of regularity `n`: if the connections on `V` and `W` are `C^n`, the covariant
derivative of a `C^(n + 1)` section of `Hom(V, W)` is a `C^n` section of `Hom(TM, Hom(V, W))`. In
particular continuous connections induce a continuous connection on the Hom bundle. The bundles
themselves are still smooth.

The proof is that of Tau Ceti's `CovariantDerivative.contMDiff_hom`: a section of a Hom bundle
with finite-dimensional source is `C^n` when its values on smooth sections are
(`TauCeti.Manifold.contMDiffOn_hom_of_forall_contMDiff`), and on smooth sections the evaluation
rule `((∇ A)(X)) s = ∇_X (A s) - A (∇_X s)` writes the covariant derivative in terms of the
connections on `V` and `W`.

## Main results

* `CovariantDerivative.contMDiff_hom_of_le`: the covariant derivative of a `C^(n + 1)` section of
  `Hom(V, W)` is `C^n` for `C^n` connections on `V` and `W`.
* The instance `ContMDiffCovariantDerivative (covV.hom covW) n` for `C^n` connections.

## References

* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176 (2018),
  Ch. 4 (induced connections on tensor bundles).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
  {n : ℕ∞ω} [ENat.LEInfty n]
  [ContMDiffCovariantDerivative covV n] [ContMDiffCovariantDerivative covW n]

/-- For `C^n` connections on `V` and `W`, with `n ≤ ∞`, the covariant derivative of a `C^(n + 1)`
section `A` of `Hom(V, W)` is a `C^n` section of `Hom(TM, Hom(V, W))`. -/
theorem contMDiff_hom_of_le {A : Π x : M, V x →L[ℝ] W x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) (n + 1)
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun y ↦ V y →L[ℝ] W y) x (A x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] G)
        (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] W y) x
        (covV.hom covW A x)) := by
  have hn : n ≤ ∞ := ENat.LEInfty.out
  refine contMDiffOn_univ.1 (TauCeti.Manifold.contMDiffOn_hom_of_forall_contMDiff hn le_rfl
    fun X hX ↦ contMDiffOn_univ.2 ?_)
  refine contMDiffOn_univ.1 (TauCeti.Manifold.contMDiffOn_hom_of_forall_contMDiff hn le_rfl
    fun s hs ↦ contMDiffOn_univ.2 ?_)
  have hX' : CMDiff n (T% X) := hX.of_le hn
  have hn1 : n + 1 ≤ ∞ := by
    cases n using WithTop.recTopCoe with
    | top => exact absurd hn (WithTop.not_top_le_coe _)
    | coe k => exact_mod_cast le_top
  have hs' : CMDiff (n + 1) (T% s) := hs.of_le hn1
  have hAs := hA.clm_bundle_apply hs'
  have hWs := covW.contMDiff_apply hX' (by simpa using hAs)
  have hVs := covV.contMDiff_apply hX' hs'
  refine (hWs.sub_section ((hA.of_le le_self_add).clm_bundle_apply hVs)).congr fun x ↦ ?_
  exact congrArg (TotalSpace.mk' G x) (hom_apply covV covW
    (hA.mdifferentiableAt (by simp)) (hs'.mdifferentiableAt (by simp)) (X x))

/-- `C^n` connections on `V` and `W`, with `n ≤ ∞`, induce a `C^n` connection on `Hom(V, W)`. -/
instance : ContMDiffCovariantDerivative (covV.hom covW) n where
  contMDiff.contMDiff {A} hA := by
    rw [contMDiffOn_univ] at hA ⊢
    exact contMDiff_hom_of_le covV covW (by simpa using hA)

end CovariantDerivative

end
