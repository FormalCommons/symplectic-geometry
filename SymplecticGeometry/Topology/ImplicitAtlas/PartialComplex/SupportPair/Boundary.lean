/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Basic
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute

/-!
# The inclusion of the physical boundary pairs as a map of pairs along supports

Tau Ceti's `TauCeti.ImplicitAtlasWithBoundary.boundaryPairInclusion` is the equivariant map of
pairs `(∂ₓD, ∂ₓD ∖ Z_K) ⟶ (D_(I,J,B), D_(I,J,B) ∖ Z_K)`, natural in the compact set `K`, induced
by the inclusion of the physical boundary `∂ₓD ⊆ D_(I,J,B)`. Both K-presheaves of pairs are
pairs along families of supports (`TauCeti.ImplicitAtlas.supportPairPresheaf`), and this file
shows that the inclusion is the map of pairs along supports induced by `Subtype.val`
(`TauCeti.ImplicitAtlasWithBoundary.boundaryPairInclusion_eq_supportPairPresheafHom`). Composites
with it can then be computed by
`TauCeti.ImplicitAtlas.supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq`, from the
composites of the underlying continuous maps.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5 (the deformation
  pairs) and Section 5.2 (their restrictions to the boundary) [Pardon2016].
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The inclusion of the physical boundary pairs is a map of pairs along supports**: it is the
map `TauCeti.ImplicitAtlas.supportPairPresheafHom` induced by the inclusion
`∂ₓD ⟶ D_(I,J,B)`. -/
theorem boundaryPairInclusion_eq_supportPairPresheafHom (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    𝒜.boundaryPairInclusion I hJB =
      supportPairPresheafHom ⟨Subtype.val, continuous_subtypeVal⟩ (fun _ _ ↦ rfl)
        (𝒜.mapsTo_val_compl_boundarySupportHom I hJB) :=
  NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦
      (𝒜.boundaryPairInclusion_app_app_fst_apply I hJB K Y p).trans
        (supportPairPresheafHom_app_app_fst_apply (Z := 𝒜.boundarySupportHom I hJB)
          (Z' := 𝒜.deformationSupportHom I hJB) ⟨Subtype.val, continuous_subtypeVal⟩
          (fun _ _ ↦ rfl) (𝒜.mapsTo_val_compl_boundarySupportHom I hJB) K Y p).symm)))

end TauCeti.ImplicitAtlasWithBoundary

end
