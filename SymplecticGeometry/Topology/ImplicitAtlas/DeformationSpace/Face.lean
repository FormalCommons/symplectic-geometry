/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Quadrant

/-!
# Local homology of a deformation space along its faces

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) and `I ⊆ J ⊆ B`
finite sets of indices. The deformation space `D_(I,J,B)`
(`TauCeti.ImplicitAtlas.Core.deformationSpace`) is locally a topological manifold with corners,
whose corner coordinates are the parameters `t_α`, `α ∈ I`
(`TauCeti.ImplicitAtlasWithBoundary.exists_homeomorph_deformationSpace`). Its faces are the sets
where some `t_α`, `α ∈ I`, vanishes.

This file proves that local homology of `D_(I,J,B)` vanishes at the points of these faces: if
`t_α = 0` at `p` for some `α ∈ I`, then `Hₖ(D_(I,J,B), D_(I,J,B) ∖ {p}) = 0` in every degree, with
coefficients in any object of an abelian category with coproducts
(`isZero_localHomology_deformationSpace_singleton_of_param_eq_zero`, in the namespace
`TauCeti.ImplicitAtlasWithBoundary`).
In a corner chart at `p` the point has a vanishing corner coordinate, and the local homology of a
quadrant chart vanishes at such points
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_quadrant`); near the boundary `∂X_J` the
normal coordinate of the half-space is one more corner coordinate
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_prod_nnreal_quadrant`). The case split
and the regrouping of the chart model follow the proof of Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_of_isCompact_deformationSpace`.

The hypothesis `I ⊆ J` cannot be dropped: a parameter `t_α` with `α ∈ I ∖ J` vanishes at every
point, while `D_(I,J,B) = D_(I ∩ J,J,B)` has points off its faces.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.2 (deformation spaces
  are topological manifolds with corners) and Section 4.3.
-/

public section

open CategoryTheory Limits Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas (positiveIndices)

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {I J B : Finset A}
  {𝒞 : Type*} [Category 𝒞] [HasCoproducts.{u} 𝒞] [Abelian 𝒞] (R : 𝒞)

/-- **Local homology of a deformation space vanishes at the points of its faces.** For an implicit
atlas with boundary and `I ⊆ J ⊆ B`, let `p = (e, t, x)` be a point of the deformation space
`D_(I,J,B)` whose parameter `t_α` vanishes for some `α ∈ I`. Then the local homology
`Hₖ(D_(I,J,B), D_(I,J,B) ∖ {p})` with coefficients in `R` vanishes in every degree `k`. -/
theorem isZero_localHomology_deformationSpace_singleton_of_param_eq_zero (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {p : 𝒜.deformationSpace I hJB} {α : A} (hα : α ∈ I)
    (hp : p.val.2.1 ⟨α, hJB (hIJ hα)⟩ = 0) (k : ℕ) : IsZero (localHomology R {p} k) := by
  rcases exists_homeomorph_deformationSpace hIJ hJB p with
    ⟨m, ⟨-, U, O, hU, hpU, hO, φ, hφ⟩ | ⟨-, U, O, hU, hpU, hO, φ, hφ⟩⟩
  · -- Regroup the chart model `ℝ^m × (E_(B \ S) × ℝ^I)` as `(ℝ^m × E_(B \ S)) × ℝ^I`.
    let e := Homeomorph.prodAssoc (EuclideanSpace ℝ (Fin m))
      ((α : ↥(B \ positiveIndices p.val.2.1)) → E α) (↥I → ℝ)
    let ψ : U ≃ₜ ↥(e ⁻¹' O ∩ {x | ∀ i, 0 ≤ x.2 i}) := φ.trans (e.symm.subtype fun _ ↦ by
      rw [mem_inter_iff, mem_inter_iff, mem_preimage, e.apply_symm_apply]
      simp only [e, ← Homeomorph.coe_symm_toEquiv, Homeomorph.prodAssoc_toEquiv,
        Equiv.prodAssoc_symm_apply, mem_ofPred_eq])
    refine isZero_localHomology_singleton_of_homeomorph_quadrant R hU
      (hO.preimage e.continuous) ψ hpU (j := ⟨α, hα⟩) ?_ k
    simpa [ψ, e, Homeomorph.subtype, ← Homeomorph.coe_symm_toEquiv,
      Homeomorph.prodAssoc_toEquiv, Equiv.prodAssoc_symm_apply, hφ] using hp
  · refine isZero_localHomology_singleton_of_homeomorph_prod_nnreal_quadrant R hU hO φ hpU
      (j := ⟨α, hα⟩) ?_ k
    rw [hφ]
    exact hp

end TauCeti.ImplicitAtlasWithBoundary

end
