/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.FrameMap
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Axioms
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# Line bundles over a surface with equal Chern numbers have diffeomorphic associated bundles

Let `S` be a closed connected oriented surface, `V` a smooth complex line bundle over `S` whose
fibres carry Hermitian products and real inner products for the same norm, the real ones smooth
(`IsContMDiffRiemannianBundle`), and `V'` a complex line bundle with a smooth Hermitian metric
(`SymplecticGeometry.Bundle.ContMDiffHermitianMetric`). If the two have the same first Chern
number, then for every manifold `X` with a smooth action of the circle the associated bundles
`P ×_{S¹} X` and `P' ×_{S¹} X` of their unitary frame bundles `P`, `P'` are diffeomorphic over
`S`. A Hermitian line bundle with the scoped fibre instances of its metric is a case of `V`, and so
is a bundle with fibre instances of its own, such as Tau Ceti's metric on an associated line bundle.

The real inner products of `V` form a smooth metric, Tau Ceti's
`Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace`, invariant under `i`, so the symplectic
bundle `SymplecticSurfaceBundle.hermitian` of that metric is defined; the scoped instances of that
metric are kept closed, so that they do not compete with those of `V`. When the Chern numbers
agree, the isomorphism property of the first Chern number
(`SymplecticSurfaceBundle.symplecticChernNumber_nonempty_iso_iff`) gives a smooth family of real
isomorphisms preserving the forms `⟪i v, w⟫_ℝ`, and
`SymplecticGeometry.Bundle.diffeomorphicOver_associatedBundle_of_real_inner_I_smul` of
`Hermitian/FrameMap.lean` turns it into the diffeomorphism.

## Main results

* `SymplecticGeometry.diffeomorphicOver_associatedBundle_of_chernNumber_eq`: line bundles over `S`
  with the same first Chern number have associated bundles of unitary frames that are
  diffeomorphic over `S`, for every fibre with a smooth circle action.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7 and
  Lemma 6.2.3.
-/

public section

noncomputable section

open Bundle Module TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

open SymplecticGeometry.Bundle
open scoped VectorBundle.ComplexToReal

attribute [local instance] finrank_real_complex_fact' contMDiffFiberBundle_circleFiber

variable {S : ClosedConnectedOrientedSurface}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : S → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 2)] [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]
  [ContinuousFiberNorm F V]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [IsScalarTower ℝ ℂ F'] [Fact (finrank ℂ F' = 1)]
  {V' : S → Type} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)]
  [∀ x, IsScalarTower ℝ ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]
  [∀ x, ContinuousConstSMul ℂ (V' x)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  [ContMDiffVectorBundle ∞ F' V' (𝓡 2)] [ContMDiffHermitianMetric (𝓡 2) ∞ F' V']
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [MulAction Circle X]
  [ContinuousSMul Circle X] [ContMDiffSMul (𝓡 1) IX ∞ Circle X]

omit [ContinuousFiberNorm F V] in
/-- A line bundle `V` with given Hermitian products and a Hermitian line bundle `V'` with the same
first Chern number have a smooth family of real isomorphisms that carries the forms
`⟪i v, w⟫_ℝ` of `V` to those of the metric of `V'`. -/
private theorem exists_real_inner_I_smul_of_chernNumber_eq
    (h : chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F V =
      chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F' V') :
    ∃ Ψ : ∀ x, V x →ₗ[ℝ] V' x,
      (∀ x v w, (ContMDiffHermitianMetric.metric (I := 𝓡 2) (F := F') (V := V')).inner x
        (Complex.I • Ψ x v) (Ψ x w) = inner ℝ (Complex.I • v) w) ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, F)) ((𝓡 2).prod 𝓘(ℝ, F')) ∞
        (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (Ψ p.proj p.snd)) := by
  have : FiniteDimensional ℂ F := Module.finite_of_finrank_eq_succ (Fact.out (p := _ = 1))
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have : FiniteDimensional ℂ F' := Module.finite_of_finrank_eq_succ (Fact.out (p := _ = 1))
  have : FiniteDimensional ℝ F' := Module.Finite.trans ℂ F'
  -- The real inner products of `V`, as a smooth metric invariant under `i`.
  let g := ContMDiffRiemannianMetric.ofInnerProductSpace (𝓡 2) ∞ F V
  have hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w :=
    fun x v w ↦ by
      rw [ContMDiffRiemannianMetric.ofInnerProductSpace_inner,
        ContMDiffRiemannianMetric.ofInnerProductSpace_inner,
        real_inner_smul_smul_of_norm_eq_one Complex.norm_I]
  -- Its scoped instances are not opened here, so they do not compete with those of `V`.
  let hV : ContMDiffHermitianMetric (𝓡 2) ∞ F V := ⟨g, hI⟩
  obtain ⟨Φ⟩ := (SymplecticSurfaceBundle.symplecticChernNumber_nonempty_iso_iff
    (E := SymplecticSurfaceBundle.hermitian S F V)
    (E' := SymplecticSurfaceBundle.hermitian S F' V')).2
    ⟨by rw [SymplecticSurfaceBundle.hermitian_n, SymplecticSurfaceBundle.hermitian_n,
        Fact.out (p := finrank ℂ F = 1), Fact.out (p := finrank ℂ F' = 1)],
      (SymplecticSurfaceBundle.symplecticChernNumber_hermitian F V).trans
        (h.trans (SymplecticSurfaceBundle.symplecticChernNumber_hermitian F' V').symm)⟩
  refine ⟨fun x ↦ (Φ.toFun x : V x →ₗ[ℝ] V' x), fun x v w ↦ ?_, Φ.contMDiff⟩
  have h := Φ.form_apply_toFun x v w
  rw [SymplecticSurfaceBundle.hermitian_form_apply, SymplecticSurfaceBundle.hermitian_form_apply,
    ContMDiffHermitianMetric.real_inner_eq, ContMDiffHermitianMetric.real_inner_eq] at h
  exact h.trans (ContMDiffRiemannianMetric.ofInnerProductSpace_inner x _ _)

open scoped ContMDiffHermitianMetric

/-- **Line bundles with equal Chern numbers have diffeomorphic associated bundles.** Let `V` be a
smooth complex line bundle over `S` whose fibres carry Hermitian products and real inner products
for the same norm, the real ones smooth, and `V'` a complex line bundle with a smooth Hermitian
metric, with the same first Chern number. Then for every manifold `X` with a smooth action of the
circle, the associated bundles with fibre `X` of the unitary frame bundles of `V` and of `V'` are
diffeomorphic over `S`. -/
theorem diffeomorphicOver_associatedBundle_of_chernNumber_eq
    (h : chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F V =
      chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F' V') :
    ManifoldTotalSpace.DiffeomorphicOver ((𝓡 2).prod IX) ((𝓡 2).prod IX) ∞
      X (AssociatedBundle Circle (Fiber ℂ F V ℂ) X)
      X (AssociatedBundle Circle (Fiber ℂ F' V' ℂ) X) := by
  have : FiniteDimensional ℂ F' := Module.finite_of_finrank_eq_succ (Fact.out (p := _ = 1))
  have : FiniteDimensional ℝ F' := Module.Finite.trans ℂ F'
  obtain ⟨Ψ, hΨ, hs⟩ := exists_real_inner_I_smul_of_chernNumber_eq h
  refine diffeomorphicOver_associatedBundle_of_real_inner_I_smul (fun x v w ↦ ?_) hs
  rw [ContMDiffHermitianMetric.real_inner_eq]
  exact hΨ x v w

end SymplecticGeometry

end
