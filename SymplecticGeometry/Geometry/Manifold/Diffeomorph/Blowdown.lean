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
the predicate `SymplecticGeometry.IsBlowdown I I' n β S B`: `β` is `C^n`, `β '' S = B`, and `β`
agrees on `Sᶜ`, which is open, with a `C^n` diffeomorphism onto `Bᶜ`, which is open too; so `S`
and `B` are closed. The blowdown of the blowup at a point, with `S` the exceptional divisor
(`SymplecticGeometry.Blowup.isBlowdown_blowdown`), and the blowdown of a four-manifold blown up
at finitely many points are the examples that the library uses.

## Main definitions

* `SymplecticGeometry.IsBlowdown`: `β` is smooth, maps the closed set `S` onto `B`, and is a
  diffeomorphism from `Sᶜ` onto `Bᶜ`.

## Main results

* `SymplecticGeometry.IsBlowdown.isClosed`, `SymplecticGeometry.IsBlowdown.isClosed_image`: `S`
  and `B` are closed.
* `SymplecticGeometry.IsBlowdown.bijOn_compl`, `SymplecticGeometry.IsBlowdown.surjective`,
  `SymplecticGeometry.IsBlowdown.preimage_eq`: such a map is a bijection from `Sᶜ` onto `Bᶜ`, is
  onto, and `S` is the preimage of `B`.
* `SymplecticGeometry.IsBlowdown.id`, `Diffeomorph.isBlowdown`: the identity, and every
  diffeomorphism, with empty exceptional set.
* `SymplecticGeometry.IsBlowdown.comp`: if `β₁` has exceptional set `S₁` over `B₁`, `β₂` has
  exceptional set `S₂` over `B₂`, and `β₁` maps `B₂` onto a set `D` disjoint from `B₁`, then
  `β₁ ∘ β₂` has exceptional set `S₂ ∪ β₂ ⁻¹' S₁` over `D ∪ B₁`. The diffeomorphism off the
  exceptional set is built with `Diffeomorph.exists_comp_of_coe_eq`.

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
/-- A `C^n` map `β : X → M` is a *blowdown with exceptional set `S` over `B`* when `β` maps `S`
onto `B`, and `Sᶜ` and `Bᶜ` are open and `β` agrees on `Sᶜ` with a `C^n` diffeomorphism onto
`Bᶜ`. Then `S` and `B` are closed (`IsBlowdown.isClosed`, `IsBlowdown.isClosed_image`). -/
structure IsBlowdown (β : X → M) (S : Set X) (B : Set M) : Prop where
  /-- The blowdown is `C^n`. -/
  contMDiff : ContMDiff I I' n β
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

/-- The exceptional set of a blowdown is closed. -/
theorem isClosed (h : IsBlowdown I I' n β S B) : IsClosed S := by
  obtain ⟨U, -, hU, -⟩ := h.exists_diffeomorph
  rw [← isOpen_compl_iff, ← hU]
  exact U.isOpen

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
  ⟨contMDiff_id, image_empty _, ⊤, ⊤, by simp, by simp,
    Diffeomorph.refl _ _ _, fun _ ↦ rfl⟩

/-- A diffeomorphism is a blowdown with empty exceptional set over the empty set. -/
theorem _root_.Diffeomorph.isBlowdown (φ : X ≃ₘ^n⟮I, I'⟯ M) : IsBlowdown I I' n φ ∅ ∅ :=
  ⟨φ.contMDiff, image_empty _, ⊤, ⊤, by simp, by simp, φ.subtype fun _ ↦ by simp,
    φ.subtype_apply_coe _⟩

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁} {X₁ : Type*} [TopologicalSpace X₁]
  [ChartedSpace H₁ X₁]

/-- Let `β₁ : X₁ → M` be a blowdown with exceptional set `S₁` over `B₁`, and `β₂ : X → X₁` one
with exceptional set `S₂` over `B₂`. If `β₁` maps `B₂` onto a set `D` disjoint from `B₁`, then
`β₁ ∘ β₂` is a blowdown with exceptional set `S₂ ∪ β₂ ⁻¹' S₁` over `D ∪ B₁`. -/
theorem comp {β₁ : X₁ → M} {S₁ : Set X₁} {B₁ : Set M} {β₂ : X → X₁} {S₂ : Set X}
    {B₂ : Set X₁} {D : Set M} (h₁ : IsBlowdown I₁ I' n β₁ S₁ B₁)
    (h₂ : IsBlowdown I I₁ n β₂ S₂ B₂) (hB₂ : β₁ '' B₂ = D) (hD : Disjoint D B₁) :
    IsBlowdown I I' n (β₁ ∘ β₂) (S₂ ∪ β₂ ⁻¹' S₁) (D ∪ B₁) := by
  obtain ⟨U₁, V₁, hU₁, hV₁, e₁, he₁⟩ := h₁.exists_diffeomorph
  obtain ⟨U₂, V₂, hU₂, hV₂, e₂, he₂⟩ := h₂.exists_diffeomorph
  have hf₁ (y : U₁) : β₁ y = e₁ y := (he₁ y).symm
  have hf₂ (x : U₂) : β₂ x = e₂ x := (he₂ x).symm
  -- Off `S₁`, `β₁` sends exactly the points of `B₂` into `D`.
  have hmem (y : X₁) (hy : y ∉ S₁) : β₁ y ∈ D ↔ y ∈ B₂ := by
    refine ⟨fun h ↦ ?_, fun h ↦ hB₂ ▸ mem_image_of_mem β₁ h⟩
    obtain ⟨z, hz, hzy⟩ := hB₂.symm ▸ h
    have hzS : z ∉ S₁ := fun hzS ↦ disjoint_left.1 hD (hB₂ ▸ mem_image_of_mem β₁ hz)
      (h₁.image_eq ▸ mem_image_of_mem β₁ hzS)
    rwa [← h₁.injOn_compl hzS hy hzy]
  have hEo : IsOpen (S₂ ∪ β₂ ⁻¹' S₁)ᶜ :=
    (h₂.isClosed.union (h₁.isClosed.preimage h₂.continuous)).isOpen_compl
  -- The complement of `D ∪ B₁` is the image under `e₁` of the points of `U₁` in `V₂`.
  have hDo : IsOpen (D ∪ B₁)ᶜ := by
    convert V₁.isOpen.isOpenMap_subtypeVal _
      (V₂.isOpen.preimage (continuous_subtypeVal.comp e₁.symm.continuous)) using 1
    have key (z : V₁) : (z : M) ∈ D ↔ (e₁.symm z : X₁) ∉ V₂ := by
      have hy : (e₁.symm z : X₁) ∉ S₁ := by
        rw [← mem_compl_iff, ← hU₁]; exact (e₁.symm z).property
      rw [← SetLike.mem_coe (p := V₂), hV₂, mem_compl_iff, not_not, ← hmem _ hy, hf₁,
        Diffeomorph.apply_symm_apply]
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · have hz₁ : z ∈ V₁ := by rw [← SetLike.mem_coe, hV₁]; exact fun h ↦ hz (Or.inr h)
      exact ⟨⟨z, hz₁⟩, not_not.1 fun h ↦ hz (Or.inl ((key ⟨z, hz₁⟩).2 h)), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz₁ : (z : M) ∈ B₁ᶜ := hV₁ ▸ z.property
      rintro (h | h)
      exacts [(key z).1 h hz, hz₁ h]
  refine ⟨h₁.contMDiff.comp h₂.contMDiff, ?_, ⟨_, hEo⟩, ⟨_, hDo⟩, rfl, rfl, ?_⟩
  · rw [image_comp, image_union, h₂.image_eq, image_preimage_eq _ h₂.surjective, image_union,
      h₁.image_eq, hB₂]
  refine (e₂.exists_comp_of_coe_eq e₁ hf₂ hf₁ (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    (fun y hy hyD ↦ ?_) fun x hx ↦ ?_).imp fun e he x ↦ (he x).symm
  · rw [← SetLike.mem_coe, hU₂]
    exact fun h ↦ hx (Or.inl h)
  · rw [← SetLike.mem_coe, hV₁]
    exact fun h ↦ hy (Or.inr h)
  · rw [← SetLike.mem_coe, hU₁] at hy
    rw [← SetLike.mem_coe, hV₂]
    exact fun h ↦ hyD (Or.inl ((hmem y hy).2 h))
  · rw [← SetLike.mem_coe, hU₂] at hx
    have hxB : β₂ x ∉ B₂ := h₂.bijOn_compl.mapsTo hx
    have hB₁ : β₂ x ∉ S₁ → β₁ (β₂ x) ∉ B₁ := fun h ↦ h₁.bijOn_compl.mapsTo h
    have := hmem (β₂ x)
    rw [← SetLike.mem_coe (p := U₁), hU₁]
    simp only [Opens.mem_mk, mem_compl_iff, mem_union, mem_preimage] at hx ⊢
    tauto

end IsBlowdown

end SymplecticGeometry

end
