/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart.Basic

/-!
# Change of the dimension of an implicit atlas with boundary

The virtual dimension `d` of an implicit atlas with boundary
`TauCeti.ImplicitAtlasWithBoundary Γ E ρ T act X bd d` (Pardon, Definition 3.2.1) enters only the
axiom on the local product models, which asks for charts of dimension `d + m_I` on the regular
loci. So an equality `h : d = d'` of integers turns such an atlas into one of virtual dimension
`d'` with the same thickenings, actions, Kuranishi maps, regular loci, footprint maps and
boundaries: `TauCeti.ImplicitAtlasWithBoundary.castDim`. This is needed where the dimension in the
type of an atlas is a term that equals the wanted one only by a proof, not by definition.

The construction follows `TauCeti.ImplicitAtlasWithBoundary.transport`, which keeps the same data
and changes only the base identification.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.castDim`: the atlas of virtual dimension `d'` given by
  `h : d = d'`.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.toCore_castDim`,
  `TauCeti.ImplicitAtlasWithBoundary.boundary_castDim`: the data are those of the given atlas.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusDim_castDim`: the dimensions of the regular loci are
  unchanged.
* `TauCeti.ImplicitAtlasWithBoundary.castDim_rfl`,
  `TauCeti.ImplicitAtlasWithBoundary.castDim_castDim`: the change along `rfl` gives the same
  atlas, and two changes compose.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 3.2.1.
-/

public section

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d d' d'' : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The implicit atlas with boundary of virtual dimension `d'` given by an equality `h : d = d'`:
it has the same thickenings, actions, Kuranishi maps, regular loci, footprint maps, base
identification and boundaries as `𝒜`. -/
@[expose] def castDim (h : d = d') : ImplicitAtlasWithBoundary Γ E ρ T act X bd d' where
  toCore := 𝒜.toCore
  boundary := 𝒜.boundary
  isClosed_boundary := 𝒜.isClosed_boundary
  act_mem_boundary := 𝒜.act_mem_boundary
  boundary_empty := 𝒜.boundary_empty
  footprintMap_mem_boundary_iff := 𝒜.footprintMap_mem_boundary_iff
  exists_openPartialHomeomorph := by
    subst h
    exact 𝒜.exists_openPartialHomeomorph

variable (h : d = d')

@[simp]
theorem toCore_castDim : (𝒜.castDim h).toCore = 𝒜.toCore :=
  (rfl)

@[simp]
theorem boundary_castDim : (𝒜.castDim h).boundary = 𝒜.boundary :=
  (rfl)

/-- The regular loci of `𝒜.castDim h` are those of `𝒜`. -/
theorem regLocus_castDim : (𝒜.castDim h).regLocus = 𝒜.regLocus :=
  (rfl)

/-- The regular footprints of `𝒜.castDim h` are those of `𝒜`. -/
theorem footprint_castDim : (𝒜.castDim h).footprint = 𝒜.footprint :=
  (rfl)

/-- The footprint maps of `𝒜.castDim h` are those of `𝒜`. -/
theorem footprintMap_castDim {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet (𝒜.castDim h).kuranishi I J) :
    (𝒜.castDim h).footprintMap hIJ x = 𝒜.footprintMap hIJ x :=
  (rfl)

/-- The dimension `(d' + m_I).toNat` of the regular locus `X_I^reg` of `𝒜.castDim h` is the
dimension `(d + m_I).toNat` of that of `𝒜`. -/
@[simp]
theorem regLocusDim_castDim (I : Finset A) : (𝒜.castDim h).regLocusDim I = 𝒜.regLocusDim I := by
  rw [regLocusDim_def, regLocusDim_def, h]

/-- The change of dimension along `rfl` gives the same atlas. -/
@[simp]
theorem castDim_rfl : 𝒜.castDim rfl = 𝒜 :=
  (rfl)

/-- Changing the dimension along `h : d = d'` and then along `h' : d' = d''` is changing it along
`h.trans h'`. -/
@[simp]
theorem castDim_castDim (h' : d' = d'') : (𝒜.castDim h).castDim h' = 𝒜.castDim (h.trans h') :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary

end
