/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.FirstJet.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization

/-!
# Covariant derivatives at a zero of a section

Let `σ` be a section of a `C^1` vector bundle `V → M` of finite rank, differentiable at a zero
`x`. Its intrinsic linearization `TauCeti.sectionLinearization I id σ x : TₓM → Vₓ` is defined
without any connection, by differentiating `σ` in a trivialization. This file shows that every
covariant derivative `∇` computes it: `∇σ(x)` is this linearization.

The proof goes through first jets: at a zero, the first jet `j¹σ(x)` is the jet of its
linearization under the inclusion `Hom(TₓM, Vₓ) → J¹Vₓ`
(`TauCeti.FirstJetBundle.jet_eq_ofDeriv_sectionLinearization`), and Tau Ceti's splitting
`TauCeti.FirstJetBundle.covariantDerivative` of the first-jet sequence by `∇` sends `j¹σ(x)` to
`∇σ(x)` and is a left inverse of that inclusion.

## Main results

* `IsCovariantDerivativeOn.apply_eq_sectionLinearization`: a covariant derivative on a set
  containing a zero `x` of a section differentiable at `x` sends it to its linearization at `x`;
  `CovariantDerivative.apply_eq_sectionLinearization` is the case of a global covariant
  derivative.
* `CovariantDerivative.sectionLinearization_prod_eq`: at a zero of a section of a direct sum
  `V₁ ×ᵇ V₂`, the linearization is the pair of the covariant derivatives of the two components,
  for any covariant derivatives on `V₁` and `V₂`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix A.3 (the linearization of a section at a zero).
-/

public section

open Bundle
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V] [FiniteDimensional 𝕜 F]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] {σ : Π x : M, V x} {x : M}

namespace IsCovariantDerivativeOn

/-- **Covariant derivatives at a zero are the linearization.** If `cov` is a covariant derivative
on a set `u` containing a zero `x` of a section `σ` differentiable at `x`, then `cov σ x` is the
intrinsic linearization of `σ` at `x`. -/
theorem apply_eq_sectionLinearization
    {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {u : Set M}
    (hcov : IsCovariantDerivativeOn F cov u) (hx : x ∈ u) (hσ : MDiffAt (T% σ) x)
    (hzero : σ x = 0) :
    cov σ x = TauCeti.sectionLinearization (F := F) I id σ x := by
  rw [← TauCeti.FirstJetBundle.covariantDerivative_jet hcov hx hσ,
    TauCeti.FirstJetBundle.jet_eq_ofDeriv_sectionLinearization hzero,
    TauCeti.FirstJetBundle.covariantDerivative_ofDeriv]

end IsCovariantDerivativeOn

namespace CovariantDerivative

/-- **A covariant derivative at a zero is the linearization.** At a zero `x` of a section `σ`
differentiable at `x`, the covariant derivative `cov σ x` is the intrinsic linearization of `σ`
at `x`. -/
theorem apply_eq_sectionLinearization (cov : CovariantDerivative I F V)
    (hσ : MDiffAt (T% σ) x) (hzero : σ x = 0) :
    cov σ x = TauCeti.sectionLinearization (F := F) I id σ x :=
  cov.isCovariantDerivativeOn.apply_eq_sectionLinearization (Set.mem_univ x) hσ hzero

section Prod

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul 𝕜 (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [ContMDiffVectorBundle 1 F₁ V₁ I]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul 𝕜 (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [ContMDiffVectorBundle 1 F₂ V₂ I] {s : Π x : M, V₁ x × V₂ x}

/-- **Covariant derivatives at a zero of a section of a direct sum.** At a zero `x` of a section
`s` of `V₁ ×ᵇ V₂` whose two components are differentiable at `x`, the intrinsic linearization of
`s` at `x` is the pair of the covariant derivatives `cov₁` and `cov₂` of its components, for any
covariant derivatives `cov₁` on `V₁` and `cov₂` on `V₂`. -/
theorem sectionLinearization_prod_eq (cov₁ : CovariantDerivative I F₁ V₁)
    (cov₂ : CovariantDerivative I F₂ V₂) (h₁ : MDiffAt (T% (fun y ↦ (s y).1)) x)
    (h₂ : MDiffAt (T% (fun y ↦ (s y).2)) x) (hzero : s x = 0) :
    TauCeti.sectionLinearization (F := F₁ × F₂) (E := V₁ ×ᵇ V₂) I id s x =
      (cov₁ (fun y ↦ (s y).1) x).prod (cov₂ (fun y ↦ (s y).2) x) := by
  rw [TauCeti.sectionLinearization_prod (b := id) ((mdifferentiableAt_section_iff _ _).1 h₁)
      ((mdifferentiableAt_section_iff _ _).1 h₂),
    cov₁.apply_eq_sectionLinearization h₁ (by rw [hzero, Prod.fst_zero]),
    cov₂.apply_eq_sectionLinearization h₂ (by rw [hzero, Prod.snd_zero])]

end Prod

end CovariantDerivative
