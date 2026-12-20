/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Identities between morphisms conjugated by isomorphisms

Given isomorphisms `eᵢ : Aᵢ ≅ Bᵢ` and morphisms `m : Bᵢ ⟶ Bⱼ`, or `m : Bᵢ ⊗ Bⱼ ⟶ Bₖ`, the
conjugates `eᵢ.hom ≫ m ≫ eⱼ.inv`, or `(eᵢ.hom ⊗ₘ eⱼ.hom) ≫ m ≫ eₖ.inv`, are morphisms between
the `Aᵢ`. The lemmas of this file say that identities of the shapes of associativity and of
compatibility with a morphism on one factor, which hold between the `m` and maps `p`, `p'`, `f`
out of the `Bᵢ`, still hold after conjugation, with `p`, `p'`, `f` precomposed by the `eᵢ.hom`.

These are the identities of a flow module, and the lemmas transport them along isomorphisms of
the objects; see `SymplecticGeometry.PartialFlowModule`.

## Main results

* `CategoryTheory.conj_comp_eq_conj_comp`: for two morphisms out of `B₂` in any category.
* `CategoryTheory.MonoidalCategory.conj_prod_assoc`: for associativity of two products.
* `CategoryTheory.MonoidalCategory.conj_whiskerRight_comp` and
  `CategoryTheory.MonoidalCategory.conj_whiskerLeft_comp`: for a product and a morphism on its
  left or right factor.

All of them come with `@[reassoc]` forms.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category* C]

/-- If `d₁ ≫ f₁ = d₃ ≫ f₃`, then the same holds for the conjugates of `d₁`, `d₃` by isomorphisms
`eᵢ : Aᵢ ≅ Bᵢ`, with `f₁`, `f₃` precomposed by `e₁.hom`, `e₃.hom`. -/
@[reassoc]
theorem conj_comp_eq_conj_comp {A₁ A₂ A₃ B₁ B₂ B₃ W : C} {e₁ : A₁ ≅ B₁} {e₂ : A₂ ≅ B₂}
    {e₃ : A₃ ≅ B₃} {d₁ : B₂ ⟶ B₁} {d₃ : B₂ ⟶ B₃} {f₁ : B₁ ⟶ W} {f₃ : B₃ ⟶ W}
    (hf : d₁ ≫ f₁ = d₃ ≫ f₃) :
    (e₂.hom ≫ d₁ ≫ e₁.inv) ≫ e₁.hom ≫ f₁ = (e₂.hom ≫ d₃ ≫ e₃.inv) ≫ e₃.hom ≫ f₃ := by
  simp [hf]

namespace MonoidalCategory

variable [MonoidalCategory C]

/-- If `(m₁₂ ▷ B₃) ≫ p = (α_ _ _ _).hom ≫ (B₁ ◁ m₂₃) ≫ p'`, then the same holds for the conjugates
of `m₁₂`, `m₂₃` by isomorphisms `eᵢ : Aᵢ ≅ Bᵢ`, with `p`, `p'` precomposed by tensor products of
the `eᵢ.hom`. -/
@[reassoc]
theorem conj_prod_assoc {A₁ A₂ A₃ A₁₂ A₂₃ B₁ B₂ B₃ B₁₂ B₂₃ W : C} {e₁ : A₁ ≅ B₁}
    {e₂ : A₂ ≅ B₂} {e₃ : A₃ ≅ B₃} {e₁₂ : A₁₂ ≅ B₁₂} {e₂₃ : A₂₃ ≅ B₂₃} {m₁₂ : B₁ ⊗ B₂ ⟶ B₁₂}
    {m₂₃ : B₂ ⊗ B₃ ⟶ B₂₃} {p : B₁₂ ⊗ B₃ ⟶ W} {p' : B₁ ⊗ B₂₃ ⟶ W}
    (hp : (m₁₂ ▷ B₃) ≫ p = (α_ _ _ _).hom ≫ (B₁ ◁ m₂₃) ≫ p') :
    (((e₁.hom ⊗ₘ e₂.hom) ≫ m₁₂ ≫ e₁₂.inv) ▷ A₃) ≫ (e₁₂.hom ⊗ₘ e₃.hom) ≫ p =
      (α_ _ _ _).hom ≫ (A₁ ◁ ((e₂.hom ⊗ₘ e₃.hom) ≫ m₂₃ ≫ e₂₃.inv)) ≫
        (e₁.hom ⊗ₘ e₂₃.hom) ≫ p' := by
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_whiskerRight_assoc, hp, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc]

/-- If `(d ▷ B₂) ≫ p = m ≫ f`, then the same holds for the conjugates of `d`, `m` by isomorphisms
`eᵢ : Aᵢ ≅ Bᵢ`, with `p`, `f` precomposed by `e₁.hom ⊗ₘ e₂.hom`, `e.hom`. -/
@[reassoc]
theorem conj_whiskerRight_comp {A₁ A₂ A₁' A B₁ B₂ B₁' B W : C} {e₁ : A₁ ≅ B₁} {e₂ : A₂ ≅ B₂}
    {e₁' : A₁' ≅ B₁'} {e : A ≅ B} {d : B₁' ⟶ B₁} {m : B₁' ⊗ B₂ ⟶ B} {p : B₁ ⊗ B₂ ⟶ W}
    {f : B ⟶ W} (hp : (d ▷ B₂) ≫ p = m ≫ f) :
    ((e₁'.hom ≫ d ≫ e₁.inv) ▷ A₂) ≫ (e₁.hom ⊗ₘ e₂.hom) ≫ p =
      ((e₁'.hom ⊗ₘ e₂.hom) ≫ m ≫ e.inv) ≫ e.hom ≫ f := by
  rw [whiskerRight_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_whiskerRight_assoc, hp]

/-- If `(B₁ ◁ d) ≫ p = m ≫ f`, then the same holds for the conjugates of `d`, `m` by isomorphisms
`eᵢ : Aᵢ ≅ Bᵢ`, with `p`, `f` precomposed by `e₁.hom ⊗ₘ e₂.hom`, `e.hom`. -/
@[reassoc]
theorem conj_whiskerLeft_comp {A₁ A₂ A₂' A B₁ B₂ B₂' B W : C} {e₁ : A₁ ≅ B₁} {e₂ : A₂ ≅ B₂}
    {e₂' : A₂' ≅ B₂'} {e : A ≅ B} {d : B₂' ⟶ B₂} {m : B₁ ⊗ B₂' ⟶ B} {p : B₁ ⊗ B₂ ⟶ W}
    {f : B ⟶ W} (hp : (B₁ ◁ d) ≫ p = m ≫ f) :
    (A₁ ◁ (e₂'.hom ≫ d ≫ e₂.inv)) ≫ (e₁.hom ⊗ₘ e₂.hom) ≫ p =
      ((e₁.hom ⊗ₘ e₂'.hom) ≫ m ≫ e.inv) ≫ e.hom ≫ f := by
  rw [whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_whiskerLeft_assoc, hp]

end MonoidalCategory

end CategoryTheory

end
