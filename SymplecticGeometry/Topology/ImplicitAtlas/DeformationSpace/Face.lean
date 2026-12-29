/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Quadrant
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.OnePoint
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.Topology.ImplicitAtlas.DeformationSpace.LocalHomology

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
corner chart vanishes at such points
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_prod_quadrant`); near the boundary `∂X_J` the
normal coordinate of the half-space is one more corner coordinate
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_prod_nnreal_quadrant`). The case split
follows the proof of Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_of_isCompact_deformationSpace`.

The hypothesis `I ⊆ J` cannot be dropped: a parameter `t_α` with `α ∈ I ∖ J` vanishes at every
point, while `D_(I,J,B) = D_(I ∩ J,J,B)` has points off its faces.

With coefficients in a module, the vanishing extends to every closed subset `W` of the union of
the faces, compact or not (`isZero_localHomology_deformationSpace_of_subset_face`): local homology
of `D_(I,J,B)` along compact sets is bounded above
(`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_of_isCompact_deformationSpace`), so the
pointwise vanishing gives the vanishing along `W`
(`SymplecticGeometry.isZero_localHomology_of_isClosed_of_isZero_singleton`). Hence the open part
`D⁺` of `D_(I,J,B)` where every `t_α`, `α ∈ I`, is positive
(`TauCeti.ImplicitAtlas.Core.deformationSpacePos`) computes the local homology of `D_(I,J,B)`
along every closed set `T`: the inclusion `(D⁺, D⁺ ∖ T) ⟶ (D_(I,J,B), D_(I,J,B) ∖ T)` is an
isomorphism on homology (`isIso_localHomologyMap_deformationSpacePos`), since `T ∖ D⁺` is a closed
subset of the faces (`TauCeti.isIso_localHomologyMap_of_isZero_diff_range`). This applies to the
supports `Z_K` of closed sets `K ⊆ X`, which are closed.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Section 4.2 (deformation spaces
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
  · refine isZero_localHomology_singleton_of_homeomorph_prod_quadrant R hU hO φ hpU
      (j := ⟨α, hα⟩) ?_ k
    rw [hφ]
    exact hp
  · refine isZero_localHomology_singleton_of_homeomorph_prod_nnreal_quadrant R hU hO φ hpU
      (j := ⟨α, hα⟩) ?_ k
    rw [hφ]
    exact hp

section Module

variable {Λ : Type u} [Ring Λ] (N : ModuleCat.{u} Λ)

/-- **Local homology of a deformation space vanishes along closed subsets of its faces.** For an
implicit atlas with boundary and `I ⊆ J ⊆ B`, let `W` be a closed subset of the deformation space
`D_(I,J,B)`, compact or not, at each point of which some parameter `t_α`, `α ∈ I`, vanishes. Then
the local homology `Hₖ(D_(I,J,B), D_(I,J,B) ∖ W)` with coefficients in a module `N` vanishes in
every degree `k`. -/
theorem isZero_localHomology_deformationSpace_of_subset_face (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {W : Set (𝒜.deformationSpace I hJB)} (hW : IsClosed W)
    (hWI : ∀ p ∈ W, ∃ α : I, p.val.2.1 ⟨α, hJB (hIJ α.property)⟩ = 0) (k : ℕ) :
    IsZero (localHomology N W k) :=
  SymplecticGeometry.isZero_localHomology_of_isClosed_of_isZero_singleton N hW
    (fun p hp k ↦ by
      obtain ⟨α, hα⟩ := hWI p hp
      exact isZero_localHomology_deformationSpace_singleton_of_param_eq_zero N hIJ hJB α.property
        hα k)
    (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_deformationSpace N hJB
      (Int.self_le_toNat _) hK hk) k

/-- **The positive part of a deformation space computes its local homology along closed sets.**
For an implicit atlas with boundary and `I ⊆ J ⊆ B`, let `D⁺` be the open part of the deformation
space `D_(I,J,B)` where every parameter `t_α`, `α ∈ I`, is positive, and `T` a closed subset of
`D_(I,J,B)`. Then the inclusion of pairs `(D⁺, D⁺ ∖ T) ⟶ (D_(I,J,B), D_(I,J,B) ∖ T)` is an
isomorphism on singular homology with coefficients in a module `N`, in every degree. This applies
to the support `Z_K` of every closed `K ⊆ X`
(`TauCeti.ImplicitAtlas.Core.isClosed_deformationSupport`). -/
theorem isIso_localHomologyMap_deformationSpacePos (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {T : Set (𝒜.deformationSpace I hJB)} (hT : IsClosed T) (k : ℕ) :
    IsIso (localHomologyMap N (ContinuousMap.subtypeVal (𝒜.deformationSpacePos hIJ hJB))
      (T := T) subset_rfl k) := by
  have hD := 𝒜.isOpen_deformationSpacePos hIJ hJB
  -- the part of `T` outside `D⁺` is a closed subset of the faces
  have hW (k : ℕ) : IsZero (localHomology N (T \ range (ContinuousMap.subtypeVal
      (𝒜.deformationSpacePos hIJ hJB))) k) := by
    rw [show range (ContinuousMap.subtypeVal (𝒜.deformationSpacePos hIJ hJB)) =
        𝒜.deformationSpacePos hIJ hJB by ext; simp]
    exact isZero_localHomology_deformationSpace_of_subset_face N hIJ hJB
      (hT.sdiff hD) (fun p hp ↦ ImplicitAtlas.Core.notMem_deformationSpacePos_iff.1 hp.2) k
  exact isIso_localHomologyMap_of_isZero_diff_range N _ hD.isOpenEmbedding_subtypeVal rfl hT k
    (hW k) (hW (k + 1))

end Module

end TauCeti.ImplicitAtlasWithBoundary

end
