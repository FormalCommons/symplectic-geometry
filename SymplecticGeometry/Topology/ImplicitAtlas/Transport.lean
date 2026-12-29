/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.Iso

/-!
# Transport of implicit atlases along a homeomorphism of the base

An implicit atlas on `X` (Pardon, Definition 3.1.1) has as data, besides its thickenings,
Kuranishi maps, regular loci and footprint maps, an identification `X_∅ ≃ₜ X` of its thickening at
the empty index set with the base. Only this identification and the covering axiom mention `X`.
So for a homeomorphism `e : X ≃ₜ X'` the same data, with the identification `X_∅ ≃ₜ X` followed
by `e`, form an implicit atlas on `X'`: the *transport* of the atlas along `e`. The regular
footprints `V_I ⊆ X'` of the transport are the images under `e` of those of the given atlas.
For an implicit atlas with boundary `∂X` (Pardon, Definition 3.2.1), the transport has the
boundaries `∂X_I` of the given atlas and the base boundary `∂X' = e(∂X)`; it is stated for any
`∂X' ⊆ X'` with `∂X = e⁻¹(∂X')`, so that it applies without rewriting the image `e(∂X)`.

## Main definitions

* `TauCeti.ImplicitAtlas.Core.transport`: the transport of the data and axioms other than the
  local product model.
* `TauCeti.ImplicitAtlas.transport`: the transport of an implicit atlas.
* `TauCeti.ImplicitAtlasWithBoundary.transport`: the transport of an implicit atlas with boundary.
* `TauCeti.ImplicitAtlas.Core.Iso.transport`: an isomorphism of atlases on `X` transported to an
  isomorphism of their transports.

## Main results

* `TauCeti.ImplicitAtlas.Core.transport_refl`, `TauCeti.ImplicitAtlas.Core.transport_trans`:
  transport along the identity gives the same atlas, and transport is compatible with composition;
  likewise for implicit atlases and implicit atlases with boundary.
* `TauCeti.ImplicitAtlas.Core.footprint_transport`: the regular footprints of the transport along
  `e` are the images under `e` of the given ones.
* `TauCeti.ImplicitAtlas.transport_toImplicitAtlasWithBoundary`: transport commutes with viewing
  an atlas as an atlas with empty boundary.
* `TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas_transport`: the boundary atlas of the transport
  along `e` is the transport of the boundary atlas along the restriction `∂X ≃ₜ ∂X'` of `e`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 3.1.1 and 3.2.1.
-/

public section

open Set

namespace TauCeti

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X X' X'' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  {d : ℤ}

namespace ImplicitAtlas.Core

/-- Two atlases on `X` with the same base identification, Kuranishi maps, regular loci and
footprint maps are equal. -/
theorem ext' {𝒜 𝒜' : ImplicitAtlas.Core Γ E ρ T act X}
    (hb : 𝒜.baseHomeomorph = 𝒜'.baseHomeomorph) (hk : 𝒜.kuranishi = 𝒜'.kuranishi)
    (hr : 𝒜.regLocus = 𝒜'.regLocus)
    (hf : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J) (x : kuranishiZeroSet 𝒜.kuranishi I J),
      𝒜.footprintMap h x = 𝒜'.footprintMap h ⟨x.val, hk ▸ x.property⟩) :
    𝒜 = 𝒜' := by
  cases 𝒜
  cases 𝒜'
  dsimp only at hb hk hr hf
  subst hb hr
  revert hf
  obtain rfl := hk
  intro hf
  congr
  funext I J h x
  exact hf h x

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- The **transport** of an atlas on `X` along a homeomorphism `e : X ≃ₜ X'`: the atlas on `X'`
with the same thickenings, actions, Kuranishi maps, regular loci and footprint maps, and with the
base identification `X_∅ ≃ₜ X` followed by `e`. -/
@[expose] def transport (e : X ≃ₜ X') : ImplicitAtlas.Core Γ E ρ T act X' where
  __ := 𝒜
  baseHomeomorph := 𝒜.baseHomeomorph.trans e
  exists_footprintMap_eq y := by
    obtain ⟨I, x, hx, hy⟩ := 𝒜.exists_footprintMap_eq (e.symm y)
    exact ⟨I, x, hx, by rw [Homeomorph.trans_apply, hy, Homeomorph.apply_symm_apply]⟩

variable (e : X ≃ₜ X')

@[simp]
theorem baseHomeomorph_transport :
    (𝒜.transport e).baseHomeomorph = 𝒜.baseHomeomorph.trans e :=
  (rfl)

@[simp]
theorem kuranishi_transport : (𝒜.transport e).kuranishi = 𝒜.kuranishi :=
  (rfl)

@[simp]
theorem regLocus_transport : (𝒜.transport e).regLocus = 𝒜.regLocus :=
  (rfl)

/-- The footprint maps of the transport are those of the given atlas. -/
theorem footprintMap_transport {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet (𝒜.transport e).kuranishi I J) :
    (𝒜.transport e).footprintMap h x = 𝒜.footprintMap h x :=
  (rfl)

/-- The regular footprints `V_I ⊆ X'` of the transport along `e` are the images under `e` of the
regular footprints of the given atlas. -/
@[simp]
theorem footprint_transport (I : Finset A) :
    (𝒜.transport e).footprint I = e '' 𝒜.footprint I := by
  ext y
  simp only [mem_footprint, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Transport along the identity of `X` gives the same atlas. -/
@[simp]
theorem transport_refl : 𝒜.transport (Homeomorph.refl X) = 𝒜 :=
  ext' (Homeomorph.ext fun _ ↦ rfl) rfl rfl fun _ _ _ _ ↦ rfl

/-- Transport along `e` and then along `e'` is transport along their composite. -/
theorem transport_trans (e' : X' ≃ₜ X'') :
    (𝒜.transport e).transport e' = 𝒜.transport (e.trans e') :=
  ext' (Homeomorph.ext fun _ ↦ rfl) rfl rfl fun _ _ _ _ ↦ rfl

/-- Transport along `e` and then along `e.symm` gives the same atlas. -/
@[simp]
theorem transport_transport_symm : (𝒜.transport e).transport e.symm = 𝒜 := by
  rw [transport_trans, Homeomorph.self_trans_symm, transport_refl]

/-- Transport along `e.symm` and then along `e` gives the same atlas. -/
@[simp]
theorem transport_symm_transport (𝒜' : ImplicitAtlas.Core Γ E ρ T act X') :
    (𝒜'.transport e.symm).transport e = 𝒜' := by
  rw [transport_trans, Homeomorph.symm_trans_self, transport_refl]

variable {Γ' : A → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
  {E' : A → Type*} [∀ α, NormedAddCommGroup (E' α)] [∀ α, NormedSpace ℝ (E' α)]
  [∀ α, FiniteDimensional ℝ (E' α)] {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
  {𝒜} {𝒜' : ImplicitAtlas.Core Γ' E' ρ' T' act' X}

/-- An isomorphism of atlases on `X` is an isomorphism of their transports along `e`, with the
same identifications of groups, obstruction spaces and thickenings. -/
def Iso.transport (Φ : 𝒜.Iso 𝒜') : (𝒜.transport e).Iso (𝒜'.transport e) where
  __ := Φ
  baseHomeomorph_thickeningHomeomorph x := by
    simp only [baseHomeomorph_transport, Homeomorph.trans_apply,
      Φ.baseHomeomorph_thickeningHomeomorph]
  footprintMap_thickeningHomeomorph _ _ h x hx := Φ.footprintMap_thickeningHomeomorph h x hx

@[simp]
theorem Iso.transport_groupEquiv (Φ : 𝒜.Iso 𝒜') (α : A) :
    (Φ.transport e).groupEquiv α = Φ.groupEquiv α :=
  (rfl)

@[simp]
theorem Iso.transport_obstructionEquiv (Φ : 𝒜.Iso 𝒜') (α : A) :
    (Φ.transport e).obstructionEquiv α = Φ.obstructionEquiv α :=
  (rfl)

@[simp]
theorem Iso.transport_thickeningHomeomorph (Φ : 𝒜.Iso 𝒜') (I : Finset A) :
    (Φ.transport e).thickeningHomeomorph I = Φ.thickeningHomeomorph I :=
  (rfl)

end ImplicitAtlas.Core

namespace ImplicitAtlas

/-- An implicit atlas is determined by its data other than the local product model. -/
theorem toCore_injective :
    Function.Injective
      (toCore : ImplicitAtlas Γ E ρ T act X d → ImplicitAtlas.Core Γ E ρ T act X) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

variable (𝒜 : ImplicitAtlas Γ E ρ T act X d) (e : X ≃ₜ X')

/-- The **transport** of an implicit atlas on `X` along a homeomorphism `e : X ≃ₜ X'`: the
implicit atlas on `X'` of the same virtual dimension with the same data and local product models,
and with the base identification `X_∅ ≃ₜ X` followed by `e`
(`TauCeti.ImplicitAtlas.Core.transport`). -/
@[expose] def transport : ImplicitAtlas Γ E ρ T act X' d where
  toCore := 𝒜.toCore.transport e
  exists_openPartialHomeomorph := 𝒜.exists_openPartialHomeomorph

@[simp]
theorem toCore_transport : (𝒜.transport e).toCore = 𝒜.toCore.transport e :=
  (rfl)

/-- Transport along the identity of `X` gives the same atlas. -/
@[simp]
theorem transport_refl : 𝒜.transport (Homeomorph.refl X) = 𝒜 :=
  toCore_injective (Core.transport_refl _)

/-- Transport along `e` and then along `e'` is transport along their composite. -/
theorem transport_trans (e' : X' ≃ₜ X'') :
    (𝒜.transport e).transport e' = 𝒜.transport (e.trans e') :=
  toCore_injective (Core.transport_trans _ _ _)

end ImplicitAtlas

namespace ImplicitAtlasWithBoundary

/-- An implicit atlas with boundary is determined by its data other than the local product model
and by its boundaries. -/
theorem ext' {bd : Set X} {𝒜 𝒜' : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
    (hc : 𝒜.toCore = 𝒜'.toCore) (hb : 𝒜.boundary = 𝒜'.boundary) : 𝒜 = 𝒜' := by
  obtain ⟨_, _⟩ := 𝒜
  obtain ⟨_, _⟩ := 𝒜'
  dsimp only at hc hb
  subst hc hb
  rfl

variable {bd : Set X} (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (e : X ≃ₜ X')
  {bd' : Set X'} (hbd : bd = e ⁻¹' bd')

include hbd in
/-- The **transport** of an implicit atlas with boundary `∂X` along a homeomorphism `e : X ≃ₜ X'`:
the implicit atlas with boundary on `X'` of the same virtual dimension with the same data,
boundaries `∂X_I` and local product models, and with the base identification `X_∅ ≃ₜ X` followed
by `e` (`TauCeti.ImplicitAtlas.Core.transport`). Its base boundary is any `∂X' ⊆ X'` with
`∂X = e⁻¹(∂X')`, that is, the image `e(∂X)`. -/
@[expose] def transport : ImplicitAtlasWithBoundary Γ E ρ T act X' bd' d where
  toCore := 𝒜.toCore.transport e
  boundary := 𝒜.boundary
  isClosed_boundary := 𝒜.isClosed_boundary
  act_mem_boundary := 𝒜.act_mem_boundary
  boundary_empty := by
    subst hbd
    exact 𝒜.boundary_empty
  footprintMap_mem_boundary_iff := 𝒜.footprintMap_mem_boundary_iff
  exists_openPartialHomeomorph := 𝒜.exists_openPartialHomeomorph

@[simp]
theorem toCore_transport : (𝒜.transport e hbd).toCore = 𝒜.toCore.transport e :=
  (rfl)

@[simp]
theorem boundary_transport : (𝒜.transport e hbd).boundary = 𝒜.boundary :=
  (rfl)

/-- Transport along the identity of `X` gives the same atlas. -/
@[simp]
theorem transport_refl : 𝒜.transport (Homeomorph.refl X) rfl = 𝒜 :=
  ext' (ImplicitAtlas.Core.transport_refl _) rfl

/-- Transport along `e` and then along `e'` is transport along their composite. -/
theorem transport_trans {bd'' : Set X''} (e' : X' ≃ₜ X'') (hbd' : bd' = e' ⁻¹' bd'') :
    (𝒜.transport e hbd).transport e' hbd' =
      𝒜.transport (e.trans e') (hbd.trans (congrArg (e ⁻¹' ·) hbd')) :=
  ext' (ImplicitAtlas.Core.transport_trans _ _ _) rfl

/-- The **boundary atlas of a transport** along `e : X ≃ₜ X'` is the transport of the boundary
atlas of `𝒜` along the restriction `∂X ≃ₜ ∂X'` of `e`. -/
theorem boundaryAtlas_transport :
    (𝒜.transport e hbd).boundaryAtlas = 𝒜.boundaryAtlas.transport (e.sets hbd) :=
  ImplicitAtlas.toCore_injective <| ImplicitAtlas.Core.ext'
    (Homeomorph.ext fun x ↦ Subtype.ext <|
      ((𝒜.transport e hbd).coe_baseHomeomorph_boundaryAtlas x).trans
        (congrArg e (𝒜.coe_baseHomeomorph_boundaryAtlas x).symm))
    (funext fun I ↦ funext fun α ↦ funext fun x ↦
      ((𝒜.transport e hbd).kuranishi_boundaryAtlas I α x).trans
        (𝒜.kuranishi_boundaryAtlas I α x).symm)
    (funext fun I ↦
      ((𝒜.transport e hbd).regLocus_boundaryAtlas I).trans (𝒜.regLocus_boundaryAtlas I).symm)
    fun _ _ h x ↦ Subtype.ext <|
      ((𝒜.transport e hbd).coe_footprintMap_boundaryAtlas h x).trans
        (𝒜.coe_footprintMap_boundaryAtlas h ⟨x.val, 𝒜.mem_kuranishiZeroSet_boundaryAtlas.2
          ((𝒜.transport e hbd).mem_kuranishiZeroSet_boundaryAtlas.1 x.property)⟩).symm

end ImplicitAtlasWithBoundary

/-- Transport commutes with viewing an implicit atlas as an implicit atlas with empty boundary. -/
theorem ImplicitAtlas.transport_toImplicitAtlasWithBoundary (𝒜 : ImplicitAtlas Γ E ρ T act X d)
    (e : X ≃ₜ X') :
    (𝒜.transport e).toImplicitAtlasWithBoundary =
      𝒜.toImplicitAtlasWithBoundary.transport e (preimage_empty).symm :=
  ImplicitAtlasWithBoundary.ext' (by simp) (funext fun _ ↦ by simp)

end TauCeti

end
