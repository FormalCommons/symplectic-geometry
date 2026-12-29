/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic

/-!
# Implicit atlases seen as implicit atlases with empty boundary

Tau Ceti views an implicit atlas `𝒜` (`TauCeti.ImplicitAtlas`) as an implicit atlas with empty
boundary, `TauCeti.ImplicitAtlas.toImplicitAtlasWithBoundary` (Pardon, Definition 3.2.1), with
the same core (`TauCeti.ImplicitAtlas.toCore_toImplicitAtlasWithBoundary`). This file states the
consequences for the data that the core determines, so that other files rewrite these directly.
It also gives the extensionality lemma for implicit atlases with boundary.

## Main results

* `TauCeti.ImplicitAtlas.regLocus_toImplicitAtlasWithBoundary`: an implicit atlas, seen as an
  implicit atlas with empty boundary, has the same regular loci; likewise its footprints and its
  Kuranishi maps (`TauCeti.ImplicitAtlas.footprint_toImplicitAtlasWithBoundary`,
  `TauCeti.ImplicitAtlas.kuranishi_toImplicitAtlasWithBoundary`), its footprint maps
  (`TauCeti.ImplicitAtlas.footprintMap_toImplicitAtlasWithBoundary`), and its base homeomorphism
  (`TauCeti.ImplicitAtlas.baseHomeomorph_toImplicitAtlasWithBoundary`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocus_toImplicitAtlasWithBoundary_boundaryAtlas`: the
  regular locus at `I` of the boundary atlas (Pardon, Definition 3.2.3), seen as an implicit atlas
  with empty boundary, is the set of points of `∂X_I` in `X_I^reg`.
* `TauCeti.ImplicitAtlasWithBoundary.ext`: an implicit atlas with boundary is determined by its
  core and its boundaries `∂X_I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  and 3.2.3.
-/

public section

namespace TauCeti.ImplicitAtlas

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ}
  (𝒜 : ImplicitAtlas Γ E ρ T act X d)

/-- An implicit atlas, seen as an implicit atlas with empty boundary, has the same homeomorphism
from its zero set over the empty index set onto the base. -/
theorem baseHomeomorph_toImplicitAtlasWithBoundary :
    𝒜.toImplicitAtlasWithBoundary.baseHomeomorph = 𝒜.baseHomeomorph :=
  congrArg ImplicitAtlas.Core.baseHomeomorph (toCore_toImplicitAtlasWithBoundary _)

/-- An implicit atlas, seen as an implicit atlas with empty boundary, has the same Kuranishi
maps. -/
theorem kuranishi_toImplicitAtlasWithBoundary :
    𝒜.toImplicitAtlasWithBoundary.kuranishi = 𝒜.kuranishi := by
  rw [toCore_toImplicitAtlasWithBoundary]

/-- An implicit atlas, seen as an implicit atlas with empty boundary, has the same regular
loci. -/
theorem regLocus_toImplicitAtlasWithBoundary (I : Finset A) :
    𝒜.toImplicitAtlasWithBoundary.regLocus I = 𝒜.regLocus I := by
  rw [toCore_toImplicitAtlasWithBoundary]

/-- An implicit atlas, seen as an implicit atlas with empty boundary, has the same footprint
maps. -/
theorem footprintMap_toImplicitAtlasWithBoundary {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.toImplicitAtlasWithBoundary.kuranishi I J) :
    𝒜.toImplicitAtlasWithBoundary.footprintMap h x =
      𝒜.footprintMap h ⟨x.val, by
        simpa only [kuranishi_toImplicitAtlasWithBoundary] using x.property⟩ := by
  -- `ImplicitAtlas.toImplicitAtlasWithBoundary` is not exposed, and `rw` cannot rewrite the
  -- core under the dependent pair: the claim is proved for any core equal to that of `𝒜`
  have key : ∀ (c : type_of% 𝒜.toCore) (hc : c = 𝒜.toCore) (y : kuranishiZeroSet c.kuranishi I J),
      c.footprintMap h y = 𝒜.footprintMap h ⟨y.val, hc ▸ y.property⟩ := by
    rintro c rfl y
    rfl
  exact key _ (toCore_toImplicitAtlasWithBoundary _) x

/-- An implicit atlas, seen as an implicit atlas with empty boundary, has the same regular
footprints. -/
theorem footprint_toImplicitAtlasWithBoundary (I : Finset A) :
    𝒜.toImplicitAtlasWithBoundary.footprint I = 𝒜.footprint I := by
  rw [toCore_toImplicitAtlasWithBoundary]

end TauCeti.ImplicitAtlas

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- Two implicit atlases with boundary are equal when they have the same core and the same
boundaries. -/
@[ext]
theorem ext {𝒜₁ 𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
    (h : 𝒜₁.toCore = 𝒜₂.toCore) (hb : ∀ I, 𝒜₁.boundary I = 𝒜₂.boundary I) : 𝒜₁ = 𝒜₂ := by
  obtain ⟨C₁, b₁⟩ := 𝒜₁
  obtain ⟨C₂, b₂⟩ := 𝒜₂
  dsimp only at h hb
  subst h
  obtain rfl := funext hb
  rfl

/-- The regular locus at `I` of the boundary atlas, seen as an implicit atlas with boundary, is
the set of points of `∂T_I` that lie in the regular locus `X_I^reg` of `𝒜`. -/
theorem regLocus_toImplicitAtlasWithBoundary_boundaryAtlas (I : Finset A) :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I = Subtype.val ⁻¹' 𝒜.regLocus I := by
  rw [ImplicitAtlas.regLocus_toImplicitAtlasWithBoundary, regLocus_boundaryAtlas]

end TauCeti.ImplicitAtlasWithBoundary

end
