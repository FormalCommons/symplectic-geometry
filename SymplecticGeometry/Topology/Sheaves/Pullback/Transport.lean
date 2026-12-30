/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Twisted composites of sheaves under transport along commutative squares

For a functor `G` and a commutative square `f ≫ g = f' ≫ g'` of continuous maps, the
identification `f^* g^* ≅ f'^* g'^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` commutes with moving
`G` past the pullbacks by `TopCat.Sheaf.pullbackSheafComposeIso`
(`TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app` and its
inverse form). For a natural transformation `η : G ⟶ Hom(L₁ ⊗ L₂, -)`,
`TopCat.Sheaf.pullback_map_sheafCompose_map_app_comp_sheafComposeIhomTensorIso_hom_app` writes the
pullback of `η` followed by the currying as moving the twists past the pullback.

For sheaves of modules over a commutative ring `k`, this is used to transport composites of the
following shape along commutative squares. For maps `ι : W ⟶ Z`, `ψ : W ⟶ Y`, sheaves `F` on `Z`
and `G` on `Y`, modules `LZ`, `LY`, `Λ`, a natural transformation `σ : ihom LZ ⟶ ihom (Λ ⊗ LY)`
and a morphism `Φ : Hom(Λ, ι^* F) ⟶ ψ^* G`, the composite `ι^* Hom(LZ, F) ⟶ ψ^* Hom(LY, G)`
moves the twist past `ι^*`, applies `σ` and the currying
`CategoryTheory.Sheaf.sheafComposeIhomTensorIso`, then `Hom(LY, Φ)`, and moves the twist back
past `ψ^*`. `TopCat.Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport` compares
two such composites, on `W` and on `W'`, along a map `e : W' ⟶ W` that fits into commutative
squares with maps `Z' ⟶ Z` and `Y' ⟶ Y`, given isomorphisms of the sheaves on `Z'`, `Y'` with
pullbacks of `F`, `G` and changes of the three modules. It is the transport counterpart of the
composition law `TopCat.Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_trans`, and is
proved in the same way: after moving every twist past the pullbacks, both sides are composites of
twisted morphisms of sheaves on `W'`, and the two hypotheses identify them.

The composites are those of the isomorphisms `ψ_IJ^* (o_(X_J) ⊗ o_(E_J)^∨) ≅ o_(X_I) ⊗ o_(E_I)^∨`
of the virtual orientation sheaf of an implicit atlas, and the transport gives their compatibility
with relabelling the atlas, with the union of two atlases and with shrinking an atlas.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  and §5.2, where these compatibilities are used; the argument is general sheaf theory.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe w v u

namespace TopCat.Sheaf

section Square

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {W X Y Z : TopCat.{u}} {f : W ⟶ X} {g : X ⟶ Z} {f' : W ⟶ Y} {g' : Y ⟶ Z}
  (w : f ≫ g = f' ≫ g')
  [(Opens.grothendieckTopology W).HasSheafCompose G]
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]
  [(Opens.grothendieckTopology Z).HasSheafCompose G]
  [∀ x : W, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
  [∀ z : Z, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G]

/-- For a commutative square `f ≫ g = f' ≫ g'`, the identification `f^* g^* ≅ f'^* g'^*` of
`pullbackCompIsoOfComm` commutes with moving `G` past the pullbacks: the inverses of
`pullbackSheafComposeIso` along `f` and, pulled back by `f`, along `g`, then the identification
for `G ∘ F`, then the isomorphisms along `g'`, pulled back by `f'`, and along `f'`, is `G` applied
to the identification for `F`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app (F : Z.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app ((pullback A g).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeIso G g).inv.app F) ≫
        (pullbackCompIsoOfComm B w).hom.app ((sheafCompose _ G).obj F) ≫
        (pullback B f').map ((pullbackSheafComposeIso G g').hom.app F) ≫
        (pullbackSheafComposeIso G f').hom.app ((pullback A g').obj F) =
      (sheafCompose _ G).map ((pullbackCompIsoOfComm A w).hom.app F) := by
  simp only [pullbackCompIsoOfComm_hom_app, Category.assoc]
  rw [pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc,
    pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc]
  simp [-pullbackSheafComposeIso_hom]

/-- The inverse form of `pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app`:
the inverses of `pullbackSheafComposeIso` along `f'` and, pulled back by `f'`, along `g'`, then
the inverse identification `f'^* g'^* ≅ f^* g^*` for `G ∘ F`, then the isomorphisms along `g`,
pulled back by `f`, and along `f`, is `G` applied to the inverse identification for `F`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_inv_app (F : Z.Sheaf A) :
    (pullbackSheafComposeIso G f').inv.app ((pullback A g').obj F) ≫
        (pullback B f').map ((pullbackSheafComposeIso G g').inv.app F) ≫
        (pullbackCompIsoOfComm B w).inv.app ((sheafCompose _ G).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeIso G g).hom.app F) ≫
        (pullbackSheafComposeIso G f).hom.app ((pullback A g).obj F) =
      (sheafCompose _ G).map ((pullbackCompIsoOfComm A w).inv.app F) := by
  simp only [pullbackCompIsoOfComm_inv_app, Category.assoc]
  rw [pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc,
    pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc]
  simp [-pullbackSheafComposeIso_hom]

end Square

section IhomTensor

open MonoidalCategory

variable {A : Type v} [Category.{u} A] [MonoidalCategory A] [MonoidalClosed A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y) (L₁ L₂ : A)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L₁)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L₁)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L₂)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L₂)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom (L₁ ⊗ L₂))]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom (L₁ ⊗ L₂))]

/-- The form of `pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app` with the
isomorphism for `G` moved to the other side: for a natural transformation
`η : G ⟶ Hom(L₁ ⊗ L₂, -)`, the pullback by `f` of `η` at `F`, followed by the pullback of the
currying `Hom(L₁ ⊗ L₂, -) ≅ Hom(L₂, Hom(L₁, -))` of
`CategoryTheory.Sheaf.sheafComposeIhomTensorIso`, is the isomorphism `f^* (G ∘ F) ≅ G ∘ f^* F` of
`pullbackSheafComposeIso`, then `η` and the currying at `f^* F`, then `Hom(L₂, -)` of the inverse
isomorphism for `Hom(L₁, -)`, then the inverse isomorphism for `Hom(L₂, -)`. -/
@[reassoc]
theorem pullback_map_sheafCompose_map_app_comp_sheafComposeIhomTensorIso_hom_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L₁)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L₁)]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L₂)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L₂)]
    {G : A ⥤ A} (η : G ⟶ ihom (L₁ ⊗ L₂)) [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] (F : Y.Sheaf A) :
    (pullback A f).map ((sheafCompose_map _ η).app F) ≫
        (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app F) =
      (pullbackSheafComposeIso G f).hom.app F ≫ (sheafCompose_map _ η).app ((pullback A f).obj F) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app ((pullback A f).obj F) ≫
          (sheafCompose _ (ihom L₂)).map ((pullbackSheafComposeIso (ihom L₁) f).inv.app F) ≫
            (pullbackSheafComposeIso (ihom L₂) f).inv.app ((sheafCompose _ (ihom L₁)).obj F) := by
  rw [← cancel_epi ((pullbackSheafComposeIso G f).inv.app _), Iso.inv_hom_id_app_assoc,
    pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app]

/-- The pullback by `f` of the uncurrying `Hom(L₂, Hom(L₁, F)) ≅ Hom(L₁ ⊗ L₂, F)`, the inverse of
`CategoryTheory.Sheaf.sheafComposeIhomTensorIso`, is the twist by `L₂` moved past `f^*`, then
`Hom(L₂, -)` of the twist by `L₁` moved past `f^*`, then the uncurrying at `f^* F`, then the twist
by `L₁ ⊗ L₂` moved back past `f^*`. -/
@[reassoc]
theorem pullback_map_sheafComposeIhomTensorIso_inv_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L₁)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L₁)]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L₂)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L₂)]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom (L₁ ⊗ L₂))]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom (L₁ ⊗ L₂))] (F : Y.Sheaf A) :
    (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).inv.app F) =
      (pullbackSheafComposeIso (ihom L₂) f).hom.app ((sheafCompose _ (ihom L₁)).obj F) ≫
        (sheafCompose _ (ihom L₂)).map ((pullbackSheafComposeIso (ihom L₁) f).hom.app F) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).inv.app ((pullback A f).obj F) ≫
        (pullbackSheafComposeIso (ihom (L₁ ⊗ L₂)) f).inv.app F := by
  have h := pullback_map_sheafCompose_map_app_comp_sheafComposeIhomTensorIso_hom_app f L₁ L₂
    (𝟙 _) F
  simp only [sheafCompose_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.id_comp] at h
  rw [← cancel_epi ((pullback A f).map
    ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app F)), ← Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  erw [h]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  -- The identity left sits at an object written through a composite functor.
  dsimp only [Functor.comp_obj]
  simp [-pullbackSheafComposeIso_hom]

end IhomTensor

section Transport

variable {k : Type u} [CommRing k]

open MonoidalCategory

/-- **Transport of twisted four-step composites along commutative squares.** Let
`ι : W ⟶ Z`, `ψ : W ⟶ Y`, `ι' : W' ⟶ Z'`, `ψ' : W' ⟶ Y'`, `e : W' ⟶ W`, `eZ : Z' ⟶ Z` and
`eY : Y' ⟶ Y` be continuous maps with `e ≫ ι = ι' ≫ eZ` (`hZ`) and `e ≫ ψ = ψ' ≫ eY` (`hY`), and
let `F`, `G`, `F'`, `G'` be sheaves of `k`-modules on `Z`, `Y`, `Z'`, `Y'` with isomorphisms
`RZ : eZ^* F ≅ F'` and `RY : eY^* G ≅ G'`. Let `τZ : ihom LZ' ⟶ ihom LZ`,
`τY : ihom LY' ⟶ ihom LY` and `τΛ : ihom Λ ⟶ ihom Λ'` change the twisting modules, and
`σ : ihom LZ ⟶ ihom (Λ ⊗ LY)`, `σ' : ihom LZ' ⟶ ihom (Λ' ⊗ LY')`,
`Φ : Hom(Λ, ι^* F) ⟶ ψ^* G` and `Φ' : Hom(Λ', ι'^* F') ⟶ ψ'^* G'`.

Write `C(ι, ψ, σ, Φ) : ι^* Hom(LZ, F) ⟶ ψ^* Hom(LY, G)` for the twist moved past `ι^*`, then `σ`,
the currying `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`, `Hom(LY, Φ)`, and the twist moved
back past `ψ^*`; and `T_Z : Hom(LZ', F') ⟶ eZ^* Hom(LZ, F)` for `Hom(LZ', RZ⁻¹)`, then `τZ`, then
the twist moved past `eZ^*`, and `T_Y` in the same way.

Suppose that `e^* Φ`, followed by the identification `e^* ψ^* ≅ ψ'^* eY^*` and by `RY`, is the
twist moved past `e^*`, then the identification `e^* ι^* ≅ ι'^* eZ^*` and `RZ` inside the twist,
then `τΛ` and `Φ'` (`hΦ`); and that `τZ` followed by `σ`, the currying
and `τΛ` inside the outer twist is `σ'` followed by the currying and `τY`, on the sheaf
`ι'^* F'` (`hσ`). Then `ι'^* T_Z`, followed by the identification `ι'^* eZ^* ≅ e^* ι^*`, by
`e^* C(ι, ψ, σ, Φ)` and by the identification `e^* ψ^* ≅ ψ'^* eY^*`, is `C(ι', ψ', σ', Φ')`
followed by `ψ'^* T_Y`. -/
theorem pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport
    {LZ LY Λ LZ' LY' Λ' : ModuleCat.{u} k} [PreservesFilteredColimits (ihom LZ)]
    [PreservesFilteredColimits (ihom LY)] [PreservesFilteredColimits (ihom Λ)]
    [PreservesFilteredColimits (ihom LZ')] [PreservesFilteredColimits (ihom LY')]
    {W W' Z Y Z' Y' : TopCat.{u}} {ι : W ⟶ Z} {ψ : W ⟶ Y} {ι' : W' ⟶ Z'} {ψ' : W' ⟶ Y'}
    {e : W' ⟶ W} {eZ : Z' ⟶ Z} {eY : Y' ⟶ Y} (hZ : e ≫ ι = ι' ≫ eZ) (hY : e ≫ ψ = ψ' ≫ eY)
    {F : Z.Sheaf (ModuleCat.{u} k)} {G : Y.Sheaf (ModuleCat.{u} k)}
    {F' : Z'.Sheaf (ModuleCat.{u} k)} {G' : Y'.Sheaf (ModuleCat.{u} k)}
    (RZ : (pullback (ModuleCat.{u} k) eZ).obj F ≅ F')
    (RY : (pullback (ModuleCat.{u} k) eY).obj G ≅ G')
    (τZ : ihom LZ' ⟶ ihom LZ) (τY : ihom LY' ⟶ ihom LY) (τΛ : ihom Λ ⟶ ihom Λ')
    (σ : ihom LZ ⟶ ihom (Λ ⊗ LY)) (σ' : ihom LZ' ⟶ ihom (Λ' ⊗ LY'))
    (Φ : (sheafCompose _ (ihom Λ)).obj ((pullback (ModuleCat.{u} k) ι).obj F) ⟶
      (pullback (ModuleCat.{u} k) ψ).obj G)
    (Φ' : (sheafCompose _ (ihom Λ')).obj ((pullback (ModuleCat.{u} k) ι').obj F') ⟶
      (pullback (ModuleCat.{u} k) ψ').obj G')
    (hΦ : (pullback (ModuleCat.{u} k) e).map Φ ≫
        (pullbackCompIsoOfComm (ModuleCat.{u} k) hY).hom.app G ≫
        (pullback (ModuleCat.{u} k) ψ').map RY.hom =
      (pullbackSheafComposeIso (ihom Λ) e).hom.app ((pullback (ModuleCat.{u} k) ι).obj F) ≫
        (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfComm (ModuleCat.{u} k) hZ).hom.app F ≫
          (pullback (ModuleCat.{u} k) ι').map RZ.hom) ≫
        (sheafCompose_map _ τΛ).app ((pullback (ModuleCat.{u} k) ι').obj F') ≫ Φ')
    (hσ : (sheafCompose_map _ τZ).app ((pullback (ModuleCat.{u} k) ι').obj F') ≫
        (sheafCompose_map _ σ).app ((pullback (ModuleCat.{u} k) ι').obj F') ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ LY).hom.app
          ((pullback (ModuleCat.{u} k) ι').obj F') ≫
        (sheafCompose _ (ihom LY)).map
          ((sheafCompose_map _ τΛ).app ((pullback (ModuleCat.{u} k) ι').obj F')) =
      (sheafCompose_map _ σ').app ((pullback (ModuleCat.{u} k) ι').obj F') ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ' LY').hom.app
          ((pullback (ModuleCat.{u} k) ι').obj F') ≫
        (sheafCompose_map _ τY).app
          ((sheafCompose _ (ihom Λ')).obj ((pullback (ModuleCat.{u} k) ι').obj F'))) :
    (pullback (ModuleCat.{u} k) ι').map ((sheafCompose _ (ihom LZ')).map RZ.inv ≫
        (sheafCompose_map _ τZ).app _ ≫ (pullbackSheafComposeIso (ihom LZ) eZ).inv.app F) ≫
      (pullbackCompIsoOfComm (ModuleCat.{u} k) hZ).inv.app ((sheafCompose _ (ihom LZ)).obj F) ≫
      (pullback (ModuleCat.{u} k) e).map ((pullbackSheafComposeIso (ihom LZ) ι).hom.app F ≫
        (sheafCompose_map _ σ).app _ ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ LY).hom.app _ ≫
        (sheafCompose _ (ihom LY)).map Φ ≫ (pullbackSheafComposeIso (ihom LY) ψ).inv.app G) ≫
      (pullbackCompIsoOfComm (ModuleCat.{u} k) hY).hom.app ((sheafCompose _ (ihom LY)).obj G) =
    (pullbackSheafComposeIso (ihom LZ') ι').hom.app F' ≫ (sheafCompose_map _ σ').app _ ≫
      (CategoryTheory.Sheaf.sheafComposeIhomTensorIso Λ' LY').hom.app _ ≫
      (sheafCompose _ (ihom LY')).map Φ' ≫ (pullbackSheafComposeIso (ihom LY') ψ').inv.app G' ≫
      (pullback (ModuleCat.{u} k) ψ').map ((sheafCompose _ (ihom LY')).map RY.inv ≫
        (sheafCompose_map _ τY).app _ ≫ (pullbackSheafComposeIso (ihom LY) eY).inv.app G) := by
  -- Cancel the outer moves of the twist: past `ι'^*` at the start, and past `eY^*` and `ψ'^*`
  -- at the end.
  rw [← cancel_epi ((pullbackSheafComposeIso (ihom LZ') ι').inv.app F'),
    ← cancel_mono ((pullback (ModuleCat.{u} k) ψ').map
        ((pullbackSheafComposeIso (ihom LY) eY).hom.app G) ≫
      (pullbackSheafComposeIso (ihom LY) ψ').hom.app _)]
  simp only [Functor.map_comp, Category.assoc]
  -- Move the twists past `e^*` inside the pullback of the composite on `W`, then use the square
  -- lemmas to turn both identifications of pullbacks into twisted identifications of sheaves.
  rw [pullback_map_sheafCompose_map_app_comp_sheafComposeIhomTensorIso_hom_app_assoc,
    pullbackSheafComposeIso_inv_naturality_assoc,
    pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app_assoc,
    pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_inv_app_assoc,
    pullbackSheafComposeIso_inv_naturality_assoc,
    pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app]
  -- Cancel the remaining round trips of the twists; both sides are now morphisms on `W'`.
  rw [Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc (pullback (ModuleCat.{u} k) ψ')
      ((pullbackSheafComposeIso (ihom LY) eY).inv.app G), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, pullbackSheafComposeIso_inv_naturality_assoc,
    pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app_assoc,
    Iso.inv_hom_id_app]
  -- `hΦ`, with the move of `Hom(Λ, -)` past `e^*` and the inverse of `RY` taken to the other side.
  have hΦ' : (pullbackSheafComposeIso (ihom Λ) e).inv.app ((pullback (ModuleCat.{u} k) ι).obj F) ≫
      (pullback (ModuleCat.{u} k) e).map Φ ≫
        (pullbackCompIsoOfComm (ModuleCat.{u} k) hY).hom.app G =
      (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfComm (ModuleCat.{u} k) hZ).hom.app F ≫
          (pullback (ModuleCat.{u} k) ι').map RZ.hom) ≫
        (sheafCompose_map _ τΛ).app ((pullback (ModuleCat.{u} k) ι').obj F') ≫ Φ' ≫
        (pullback (ModuleCat.{u} k) ψ').map RY.inv := by
    rw [← cancel_epi ((pullbackSheafComposeIso (ihom Λ) e).hom.app _), Iso.hom_inv_id_app_assoc,
      ← cancel_mono ((pullback (ModuleCat.{u} k) ψ').map RY.hom)]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
    exact hΦ
  -- Use `hσ` and the naturality of `τZ`, `τY`, `τΛ` and the currying to bring both sides to the
  -- same twisted morphism followed by `Hom(LY, -)` of a morphism into `ψ'^* eY^* G`.
  simp only [Functor.comp_obj, Category.comp_id]
  conv_rhs => rw [NatTrans.naturality, NatTrans.naturality_assoc, ← reassoc_of% hσ]
  rw [NatTrans.naturality_assoc]
  refine whisker_eq _ ?_
  rw [← Functor.map_comp_assoc, NatTrans.naturality_assoc,
    CategoryTheory.Sheaf.sheafComposeIhomTensorIso_hom_naturality_assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  simp only [← Functor.map_comp]
  congr 1
  -- What is left is `hΦ'`.
  rw [hΦ', ← Functor.map_comp_assoc]
  simp

end Transport

end TopCat.Sheaf
