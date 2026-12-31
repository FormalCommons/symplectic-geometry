/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopCat.Proper
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Total
public import TauCeti.Topology.ImplicitAtlas.Boundary.PartialComplex
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Basic

/-!
# The boundary chain maps on the top summand of the virtual complex

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `(X, ∂X)`, and `B` a finite
set of indices. Tau Ceti's boundary chain maps `boundaryPartialVirtualDiagramι` form a map of
interval diagrams from the boundary partial complexes, which are the partial virtual complexes of
the boundary atlas `𝒜.boundaryAtlas` pushed forward along `∂X ⊆ X`, to the partial virtual
complexes of `𝒜` in the virtual dimension `d - 1` (Pardon [Pardon2016], Definition 4.2.5). On flag
totals, after the flag total of the pushed-forward diagram is read as the pushforward of the
virtual complex of the boundary atlas (`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`),
they give a map from that pushforward to the virtual complex of `𝒜` in the virtual dimension
`d - 1`.

## Main statements

On the pushforward of the summand `R_BB` of the virtual complex of the boundary atlas, this map is
Tau Ceti's boundary chain map of the top partial complexes, followed by the summand `R_BB` of the
virtual complex of `𝒜`:
`pushforward_map_virtualComplexTopι_comp_intervalDiagramTotalMap_boundaryPartialVirtualDiagramι`,
in the namespace `TauCeti.ImplicitAtlasWithBoundary`.

It follows from `TopCat.KPresheaf.pushforward_map_intervalDiagramTotalVertexι_comp` at the vertex
`⊤`, as the summand `R_BB` is the inclusion of that vertex
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_eq_intervalDiagramTotalVertexι`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5
  and 4.2.6.
-/

public section

noncomputable section

open CategoryTheory Module TopCat

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

/-- **The boundary chain maps on flag totals, on the top summand.** Read the flag total of Tau
Ceti's boundary partial complexes as the pushforward along `∂X ⊆ X` of the virtual complex of the
boundary atlas (`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`). On the pushforward of
the summand `R_BB` of the boundary atlas (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), the
map of flag totals of the boundary chain maps `boundaryPartialVirtualDiagramι` is the boundary
chain map `N_BB ⟶ R_BB^(d-1)` followed by the summand `R_BB` of the virtual complex of `𝒜` in the
virtual dimension `d - 1`. -/
@[reassoc]
theorem
    pushforward_map_virtualComplexTopι_comp_intervalDiagramTotalMap_boundaryPartialVirtualDiagramι :
    (KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
        𝒜.isClosed_baseBoundary.isProperMap_ofHom_subtypeVal).map
        (𝒜.boundaryAtlas.virtualComplexTopι k hΓ (d - 1) B) ≫
      (KPresheaf.intervalDiagramTotalPushforwardIso _ _
        (𝒜.boundaryAtlas.partialVirtualDiagram k hΓ (d - 1) B) _).inv ≫
      KPresheaf.intervalDiagramTotalMap _ (𝒜.boundaryPartialVirtualDiagramι k hΓ B) =
    𝒜.boundaryPartialVirtualComplexι k B (subset_refl B) ≫
      𝒜.virtualComplexTopι k hΓ (d - 1) B := by
  have h := KPresheaf.pushforward_map_intervalDiagramTotalVertexι_comp
    (TopCat.ofHom (ContinuousMap.subtypeVal bd))
    𝒜.isClosed_baseBoundary.isProperMap_ofHom_subtypeVal
    (𝒜.boundaryAtlas.partialVirtualDiagram k hΓ (d - 1) B) (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
    (𝒜.boundaryPartialVirtualDiagramι k hΓ B) ⊤
  rw [boundaryPartialVirtualDiagramι_app] at h
  rw [ImplicitAtlas.Core.virtualComplexTopι_eq_intervalDiagramTotalVertexι,
    ImplicitAtlas.Core.virtualComplexTopι_eq_intervalDiagramTotalVertexι]
  -- the virtual complex of the boundary atlas is the flag total of its partial virtual diagram
  -- only by definition, so the two sides of `h` are typed differently from the goal's
  exact h

end TauCeti.ImplicitAtlasWithBoundary
