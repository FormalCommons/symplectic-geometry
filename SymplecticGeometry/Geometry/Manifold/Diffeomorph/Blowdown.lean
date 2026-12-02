/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Logic.Equiv.Set

/-!
# Smooth maps that are diffeomorphisms off a closed set

A blowdown map `β : X → M` collapses a closed subset `S` of `X`, its exceptional set, onto a
subset `B` of `M`, and is a diffeomorphism everywhere else. This file bundles that condition as
the predicate `SymplecticGeometry.IsBlowdown I I' n β S B`: `β` is `C^n`, `S` is closed,
`β '' S = B`, and `β` agrees on the open set `Sᶜ` with a `C^n` diffeomorphism onto the open set
`Bᶜ`. The blowdown of the blowup of a four-manifold at finitely many points, with `S` the union of
the exceptional divisors and `B` the set of points blown up, is the example that the library
uses.

## Main definitions

* `SymplecticGeometry.IsBlowdown`: `β` is smooth, maps the closed set `S` onto `B`, and is a
  diffeomorphism from `Sᶜ` onto `Bᶜ`.

## Main results

* `SymplecticGeometry.IsBlowdown.bijOn_compl`, `SymplecticGeometry.IsBlowdown.surjective`,
  `SymplecticGeometry.IsBlowdown.preimage_eq`: such a map is a bijection from `Sᶜ` onto `Bᶜ`, is
  onto, and `S` is the preimage of `B`.
* `SymplecticGeometry.IsBlowdown.id`: the identity, with empty exceptional set.
* `SymplecticGeometry.IsBlowdown.comp`: if `β₁` has exceptional set `S₁` over `B₁`, `β₂` has
  exceptional set `S₂` over `B₂`, and `β₁` maps `B₂` bijectively onto a set `D` disjoint from
  `B₁`, then `β₁ ∘ β₂` has exceptional set `S₂ ∪ β₂ ⁻¹' S₁` over `D ∪ B₁`; this is
  `Diffeomorph.exists_comp_compl_of_coe_eq`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1.
-/

public section

open Set Function TopologicalSpace
open scoped Manifold

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {n : WithTop ℕ∞}

variable (I I' n) in
/-- A `C^n` map `β : X → M` is a *blowdown with exceptional set `S` over `B`* when `S` is closed,
`β` maps `S` onto `B`, and `β` agrees on the open set `Sᶜ` with a `C^n` diffeomorphism onto the
open set `Bᶜ`. -/
structure IsBlowdown (β : X → M) (S : Set X) (B : Set M) : Prop where
  /-- The blowdown is `C^n`. -/
  contMDiff : ContMDiff I I' n β
  /-- The exceptional set is closed. -/
  isClosed : IsClosed S
  /-- The blowdown maps the exceptional set onto `B`. -/
  image_eq : β '' S = B
  /-- Off the exceptional set, the blowdown is a diffeomorphism onto the complement of `B`. -/
  exists_diffeomorph : ∃ (U : Opens X) (V : Opens M), (U : Set X) = Sᶜ ∧ (V : Set M) = Bᶜ ∧
    ∃ e : U ≃ₘ^n⟮I, I'⟯ V, ∀ x, (e x : M) = β x

namespace IsBlowdown

variable {β : X → M} {S : Set X} {B : Set M}

/-- A blowdown is continuous. -/
theorem continuous (h : IsBlowdown I I' n β S B) : Continuous β :=
  h.contMDiff.continuous

/-- The image `B` of the exceptional set is closed. -/
theorem isClosed_image (h : IsBlowdown I I' n β S B) : IsClosed B := by
  obtain ⟨-, V, -, hV, -⟩ := h.exists_diffeomorph
  rw [← isOpen_compl_iff, ← hV]
  exact V.isOpen

/-- A blowdown maps the complement of its exceptional set bijectively onto the complement of
`B`. -/
theorem bijOn_compl (h : IsBlowdown I I' n β S B) : BijOn β Sᶜ Bᶜ := by
  obtain ⟨U, V, hU, hV, e, he⟩ := h.exists_diffeomorph
  have := e.toEquiv.bijOn_of_coe_eq he
  rwa [hU, hV] at this

/-- A blowdown is injective off its exceptional set. -/
theorem injOn_compl (h : IsBlowdown I I' n β S B) : InjOn β Sᶜ :=
  h.bijOn_compl.injOn

/-- A blowdown is onto. -/
theorem surjective (h : IsBlowdown I I' n β S B) : Surjective β := by
  refine surjOn_univ.1 ?_
  rw [← union_compl_self S, ← union_compl_self B]
  exact (h.image_eq ▸ surjOn_image β S).union_union h.bijOn_compl.surjOn

/-- The exceptional set of a blowdown is the preimage of `B`. -/
theorem preimage_eq (h : IsBlowdown I I' n β S B) : β ⁻¹' B = S := by
  refine Subset.antisymm (fun x hx ↦ not_not.1 fun hxS ↦ h.bijOn_compl.mapsTo hxS hx) ?_
  rw [← h.image_eq]
  exact subset_preimage_image β S

variable (I n) in
/-- The identity is a blowdown with empty exceptional set over the empty set. -/
theorem id : IsBlowdown I I n (id : X → X) ∅ ∅ :=
  ⟨contMDiff_id, isClosed_empty, image_empty _, ⊤, ⊤, by simp, by simp,
    Diffeomorph.refl _ _ _, fun _ ↦ rfl⟩

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁} {X₁ : Type*} [TopologicalSpace X₁]
  [ChartedSpace H₁ X₁]

/-- Let `β₁ : X₁ → M` be a blowdown with exceptional set `S₁` over `B₁`, and `β₂ : X → X₁` one
with exceptional set `S₂` over `B₂`. If `β₁` maps `B₂` bijectively onto a set `D` disjoint from
`B₁`, then `β₁ ∘ β₂` is a blowdown with exceptional set `S₂ ∪ β₂ ⁻¹' S₁` over `D ∪ B₁`. -/
theorem comp {β₁ : X₁ → M} {S₁ : Set X₁} {B₁ : Set M} {β₂ : X → X₁} {S₂ : Set X}
    {B₂ : Set X₁} {D : Set M} (h₁ : IsBlowdown I₁ I' n β₁ S₁ B₁)
    (h₂ : IsBlowdown I I₁ n β₂ S₂ B₂) (hB₂ : BijOn β₁ B₂ D) (hD : Disjoint D B₁) :
    IsBlowdown I I' n (β₁ ∘ β₂) (S₂ ∪ β₂ ⁻¹' S₁) (D ∪ B₁) := by
  obtain ⟨U₁, V₁, hU₁, hV₁, e₁, he₁⟩ := h₁.exists_diffeomorph
  obtain ⟨U₂, V₂, hU₂, hV₂, e₂, he₂⟩ := h₂.exists_diffeomorph
  obtain ⟨hS, U, V, hU, hV, e, he⟩ := e₂.exists_comp_compl_of_coe_eq e₁
    (fun x ↦ (he₂ x).symm) (fun y ↦ (he₁ y).symm) hU₂ hV₂ hU₁ hV₁ h₂.image_eq h₁.image_eq hB₂ hD
  exact ⟨h₁.contMDiff.comp h₂.contMDiff, h₂.isClosed.union (h₁.isClosed.preimage h₂.continuous),
    hS, U, V, hU, hV, e, fun x ↦ (he x).symm⟩

end IsBlowdown

end SymplecticGeometry

end
