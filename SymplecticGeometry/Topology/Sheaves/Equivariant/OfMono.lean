/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom

/-!
# Equivariant structures induced along a monomorphism

Let a group `G` act on a space `Y` by homeomorphisms, through `ρ : G →* (Y ≃ₜ Y)`. Let
`c : F₁ ⟶ F₂` be a morphism of sheaves on `Y` whose components are monomorphisms, and let `e` be
a `G`-equivariant structure on `F₂`. Suppose that for each `g`, the pushforward of `c` along
`ρ g` followed by the isomorphism of `g` of `e` factors through `c`, by a morphism
`φ g : ρ(g)_* F₁ ⟶ F₁`. Since `c` is a monomorphism, the `φ g` satisfy the conditions of an
equivariant structure; they are isomorphisms, since each `φ g` is a monomorphism and the
condition for `g * g⁻¹ = 1` splits it. This gives a `G`-equivariant structure on `F₁`
(`SymplecticGeometry.EquivariantStructure.ofMono`), the only one for which `c` is equivariant
(`SymplecticGeometry.EquivariantStructure.isHom_ofMono`,
`SymplecticGeometry.EquivariantStructure.eq_ofMono_of_isHom`). Along an isomorphism `φ : F₁ ≅ F₂`
this transports `e` to `F₁` (`SymplecticGeometry.EquivariantStructure.ofIso`,
`SymplecticGeometry.EquivariantStructure.isHom_ofIso`), the only structure for which `φ` is
equivariant (`SymplecticGeometry.EquivariantStructure.eq_ofIso_of_isHom`).

For an action of a monoid, a morphism whose composite with an equivariant monomorphism is
equivariant is itself equivariant
(`SymplecticGeometry.EquivariantStructure.IsHom.of_comp_of_mono`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]: equivariant sheaves for finite
  group actions, Appendix A.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

section OfMono

variable {G : Type*} [Group G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {C : Type*} [Category* C]
  {F₁ F₂ : Y.Sheaf C} (e : EquivariantStructure ρ F₂) (c : F₁ ⟶ F₂)
  [hc : ∀ V, Mono (c.hom.app V)]
  (φ : ∀ g : G, (Presheaf.pushforward C (actionHom ρ g)).obj F₁.obj ⟶ F₁.obj)
  (hφ : ∀ g, φ g ≫ c.hom = (Presheaf.pushforward C (actionHom ρ g)).map c.hom ≫ (e.iso g).hom)

include hφ

omit hc in
/-- The factorization `φ g ≫ c = ρ(g)_* c ≫ e.iso g` on sections over `V`. -/
private theorem app_comp_app (g : G) (V : Opens Y) :
    (φ g).app (op V) ≫ c.hom.app (op V) =
      c.hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫ (e.iso g).hom.app (op V) := by
  have := NatTrans.congr_app (hφ g) (op V)
  rwa [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app] at this

private theorem app_of_eq_one {x : G} (hx : x = 1) (V : Opens Y) :
    (φ x).app (op V) =
      F₁.obj.map (eqToHom (congrArg op (by rw [hx]; exact map_actionHom_one_obj ρ V))) := by
  subst hx
  rw [← cancel_mono (c.hom.app (op V)), app_comp_app e c φ hφ, e.iso_one_hom_app]
  exact (c.hom.naturality _).symm

private theorem app_mul (g h : G) (V : Opens Y) :
    (φ (g * h)).app (op V) =
      F₁.obj.map (eqToHom (congrArg op (map_actionHom_mul_obj ρ g h V))) ≫
        (φ h).app (op ((Opens.map (actionHom ρ g)).obj V)) ≫ (φ g).app (op V) := by
  rw [← cancel_mono (c.hom.app (op V)), app_comp_app e c φ hφ, e.iso_mul_hom_app,
    Category.assoc, Category.assoc, app_comp_app e c φ hφ, ← Category.assoc (c.hom.app _),
    ← Category.assoc ((φ h).app _), app_comp_app e c φ hφ, ← c.hom.naturality]
  simp only [Category.assoc]

private theorem isIso_app (g : G) (V : Opens Y) : IsIso ((φ g).app (op V)) := by
  have : Mono ((φ g).app (op V)) := by
    have : Mono ((φ g).app (op V) ≫ c.hom.app (op V)) := by
      rw [app_comp_app e c φ hφ]
      infer_instance
    exact mono_of_mono _ (c.hom.app (op V))
  have hV : V = (Opens.map (actionHom ρ g⁻¹)).obj ((Opens.map (actionHom ρ g)).obj V) := by
    rw [← map_actionHom_mul_obj, mul_inv_cancel, map_actionHom_one_obj]
  have hV₁ : V = (Opens.map (actionHom ρ (g * g⁻¹))).obj V := by
    rw [mul_inv_cancel, map_actionHom_one_obj]
  have h := congrArg (F₁.obj.map (eqToHom (congrArg op hV₁)) ≫ ·) (app_mul e c φ hφ g g⁻¹ V)
  simp only [app_of_eq_one e c φ hφ (mul_inv_cancel g), ← Functor.map_comp_assoc,
    ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id] at h
  have : IsSplitEpi ((φ g).app (op V)) :=
    ⟨⟨{ section_ := F₁.obj.map (eqToHom (congrArg op hV)) ≫
          (φ g⁻¹).app (op ((Opens.map (actionHom ρ g)).obj V))
        id := by rw [Category.assoc]; exact h.symm }⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- The `G`-equivariant structure on `F₁` induced along a morphism `c : F₁ ⟶ F₂` whose components
are monomorphisms, from a `G`-equivariant structure `e` on `F₂`, given for each `g` a morphism
`φ g : ρ(g)_* F₁ ⟶ F₁` through which the pushforward of `c` along `ρ g` followed by the
isomorphism of `g` of `e` factors as `φ g ≫ c`. Its isomorphism of `g` is `φ g`
(`EquivariantStructure.ofMono_iso_hom`). -/
noncomputable def ofMono : EquivariantStructure ρ F₁ :=
  have (g : G) : IsIso (φ g) :=
    have (V : (Opens Y)ᵒᵖ) : IsIso ((φ g).app V) := isIso_app e c φ hφ g V.unop
    NatIso.isIso_of_isIso_app _
  mk' ρ (fun g ↦ asIso (φ g)) (fun V ↦ app_of_eq_one e c φ hφ rfl V)
    (fun g h V ↦ app_mul e c φ hφ g h V)

@[simp]
theorem ofMono_iso_hom (g : G) : ((ofMono e c φ hφ).iso g).hom = φ g := by
  rw [ofMono, mk'_iso, asIso_hom]

/-- The morphism `c` is equivariant from the structure induced along it to `e`. -/
theorem isHom_ofMono : IsHom (ofMono e c φ hφ) e c :=
  ⟨fun g ↦ by rw [ofMono_iso_hom, hφ]⟩

/-- A `G`-equivariant structure on `F₁` for which `c` is equivariant is the structure induced
along `c`. -/
theorem eq_ofMono_of_isHom {e₁ : EquivariantStructure ρ F₁} (h : IsHom e₁ e c) :
    e₁ = ofMono e c φ hφ := by
  have : Mono c.hom := NatTrans.mono_of_mono_app _
  ext g : 2
  apply Iso.ext
  rw [← cancel_mono c.hom, ofMono_iso_hom, hφ, h.comm]

end OfMono

section OfIso

variable {G : Type*} [Group G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {C : Type*} [Category* C]
  {F₁ F₂ : Y.Sheaf C} (e : EquivariantStructure ρ F₂) (φ : F₁ ≅ F₂)

/-- The `G`-equivariant structure on `F₁` transported from a `G`-equivariant structure `e` on
`F₂` along an isomorphism `φ : F₁ ≅ F₂`, the structure induced along the monomorphism `φ`. Its
isomorphism of `g` is the pushforward of `φ` along `ρ g`, followed by the isomorphism of `g` of
`e` and by `φ⁻¹` (`EquivariantStructure.ofIso_iso_hom`), and `φ` is equivariant for it
(`EquivariantStructure.isHom_ofIso`). -/
noncomputable def ofIso : EquivariantStructure ρ F₁ :=
  ofMono e φ.hom (hc := fun _ ↦ inferInstance)
    (fun g ↦ (Presheaf.pushforward C (actionHom ρ g)).map φ.hom.hom ≫ (e.iso g).hom ≫ φ.inv.hom)
    fun g ↦ by
      rw [Category.assoc, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
        Iso.inv_hom_id, ObjectProperty.FullSubcategory.id_hom, Category.comp_id]

@[simp]
theorem ofIso_iso_hom (g : G) :
    ((ofIso e φ).iso g).hom =
      (Presheaf.pushforward C (actionHom ρ g)).map φ.hom.hom ≫ (e.iso g).hom ≫ φ.inv.hom := by
  rw [ofIso, ofMono_iso_hom]

/-- On sections over an open `V`, the isomorphism of `g` of the transported structure is `φ` over
`ρ(g)⁻¹ V`, followed by the isomorphism of `g` of `e` over `V` and by `φ⁻¹` over `V`. -/
theorem ofIso_iso_hom_app (g : G) (V : Opens Y) :
    ((ofIso e φ).iso g).hom.app (op V) =
      φ.hom.hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫ (e.iso g).hom.app (op V) ≫
        φ.inv.hom.app (op V) := by
  rw [ofIso_iso_hom, NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app]

/-- The isomorphism `φ` is equivariant from the transported structure to `e`. -/
theorem isHom_ofIso : IsHom (ofIso e φ) e φ.hom :=
  isHom_ofMono e φ.hom (hc := fun _ ↦ inferInstance) _ _

/-- A `G`-equivariant structure on `F₁` for which `φ` is equivariant is the transported
structure. -/
theorem eq_ofIso_of_isHom {e₁ : EquivariantStructure ρ F₁} (h : IsHom e₁ e φ.hom) :
    e₁ = ofIso e φ := by
  rw [ofIso]
  exact eq_ofMono_of_isHom e φ.hom (hc := fun _ ↦ inferInstance) _ _ h

end OfIso

section Cancel

variable {G : Type*} [Monoid G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {C : Type*} [Category* C]
  {F₁ F₂ F₃ : Y.Sheaf C} {e₁ : EquivariantStructure ρ F₁} {e₂ : EquivariantStructure ρ F₂}
  {e₃ : EquivariantStructure ρ F₃} {φ : F₁ ⟶ F₂} {c : F₂ ⟶ F₃}

/-- **Cancellation of an equivariant monomorphism.** If `c : F₂ ⟶ F₃` is equivariant and a
monomorphism of presheaves, and `φ ≫ c` is equivariant, then `φ : F₁ ⟶ F₂` is equivariant. -/
theorem IsHom.of_comp_of_mono [Mono c.hom] (h : IsHom e₁ e₃ (φ ≫ c)) (hc : IsHom e₂ e₃ c) :
    IsHom e₁ e₂ φ :=
  ⟨fun g ↦ by
    rw [← cancel_mono c.hom, Category.assoc, ← hc.comm, ← Category.assoc, ← Functor.map_comp,
      ← ObjectProperty.FullSubcategory.comp_hom, h.comm, ObjectProperty.FullSubcategory.comp_hom,
      Category.assoc]⟩

end Cancel

end EquivariantStructure

end SymplecticGeometry

end
