/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange.Iso

/-!
# The base change morphism of pasted squares

For two commutative squares pasted along `i`, `f' ≫ i = i' ≫ f` and `g' ≫ k = i ≫ g`, the base
change morphism of the outer square `(f' ≫ g') ≫ k = i' ≫ (f ≫ g)` is that of the lower square,
pulled back along `f`, followed by that of the upper square, up to the isomorphisms
`TopCat.Sheaf.pullbackCompIsoOfEq` between the pullback along a composite and the
composite of the pullbacks. Both sides are determined by their composites with the unit of
`(f ≫ g)^* ⊣ (f ≫ g)_*` (`TopCat.Sheaf.pullback_hom_ext`), and on sections these are computed by
the characterization of the base change morphism through units and by
`TopCat.Sheaf.pullbackPushforwardUnit_comp_app`, the unit for a composite map. The statement and
this route adapt Tau Ceti's `AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange_horiz_comp`,
from sheaves of modules on schemes to sheaves on spaces: it also compares the adjoint transposes
under the adjunction of the composite, splits the unit of the composite into those of its factors,
and moves them past the two base change morphisms.

For two commutative squares pasted side by side along `f₂`, `f₁ ≫ i₁ = i₁' ≫ f₂` and
`f₂ ≫ i₂ = i₂' ≫ f₃`, the base change morphism of the outer square
`f₁ ≫ (i₁ ≫ i₂) = (i₁' ≫ i₂') ≫ f₃` is that of the right square at `i₁_* G` followed by
`i₂'_*` of that of the left square, up to the isomorphisms `TopCat.Sheaf.pushforwardCompIsoOfEq`
between the pushforward along a composite and the composite of the pushforwards. The proof
compares the adjoint transposes under `f₃^* ⊣ f₃_*`. That of the outer square is the pushforward
of the unit of `f₁`. That of the composite, computed through the base change morphism of the right
square (`TopCat.Sheaf.homEquiv_map_comp_pullbackPushforwardBaseChange_app_comp`), is the
pushforward along `i₂'` of the transpose of the left square, and so again the pushforward of the
unit of `f₁`, once the identifications of pushforwards along the two squares are pasted
(`TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app_comp_pushforwardCompPushforwardIso_hom_app`).

## Main declarations

* `TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app`: the base change morphism of two pasted
  commutative squares is the composite of theirs.
* `TopCat.Sheaf.pullbackPushforwardBaseChange_app_of_comp_eq`: the same when the vertical sides
  of the outer square are equal to the composites, not equal to them by definition.
* `TopCat.Sheaf.pullbackPushforwardBaseChange_hcomp_app`: the same for two commutative squares
  pasted side by side, up to the identifications of the pushforwards along composites.
* `TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app_of_comp_eq`: for two pairs of squares
  pasted along their horizontal sides between the same outer maps, whose composites agree, the
  two pasted base change morphisms agree up to the identifications of iterated pullbacks;
  `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_comp_of_comp_eq` states the same
  with the inverse isomorphisms when the horizontal maps are isomorphisms.

## References

* [R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3][Hartshorne1977]
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits Topology

universe u v

namespace TopCat.Sheaf

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X X' Y Y' : TopCat.{v}}
  {f' : X' ⟶ Y'} {i : Y' ⟶ Y} {i' : X' ⟶ X} {f : X ⟶ Y}

variable {Z Z' : TopCat.{v}} {g' : Y' ⟶ Z'} {k : Z' ⟶ Z} {g : Y ⟶ Z}

/-- The base change morphism of two commutative squares pasted along `i : Y' ⟶ Y`,
```
  X' --i'--> X
  |          |
  f'         f
  v          v
  Y' --i---> Y
  |          |
  g'         g
  v          v
  Z' --k---> Z
```
that is, of `f' ≫ i = i' ≫ f` and `g' ≫ k = i ≫ g`: at a sheaf `G` on `Z'`, the base change
morphism `(f ≫ g)^* k_* G ⟶ i'_* (f' ≫ g')^* G` of the outer square is the base change morphism
`g^* k_* G ⟶ i_* g'^* G` of the lower square pulled back along `f`, followed by the base change
morphism `f^* i_* (g'^* G) ⟶ i'_* f'^* (g'^* G)` of the upper square, read through the
isomorphisms `g^* ⋙ f^* ≅ (f ≫ g)^*` and `g'^* ⋙ f'^* ≅ (f' ≫ g')^*` of
`TopCat.Sheaf.pullbackCompIsoOfEq`. -/
theorem pullbackPushforwardBaseChange_comp_app (h₁ : f' ≫ i = i' ≫ f) (h₂ : g' ≫ k = i ≫ g)
    (G : Z'.Sheaf A) :
    (pullbackPushforwardBaseChange A (show (f' ≫ g') ≫ k = i' ≫ f ≫ g by
        rw [Category.assoc, h₂, reassoc_of% h₁])).app G =
      (pullbackCompIsoOfEq A (f := f) (g := g) rfl).inv.app ((pushforward A k).obj G) ≫
        (pullback A f).map ((pullbackPushforwardBaseChange A h₂).app G) ≫
        (pullbackPushforwardBaseChange A h₁).app ((pullback A g').obj G) ≫
        (pushforward A i').map ((pullbackCompIsoOfEq A (f := f') (g := g') rfl).hom.app G) := by
  -- the two sides agree after the unit of `(f ≫ g)^* ⊣ (f ≫ g)_*`, on sections over each `W`,
  -- and after the identification of the sections of `i'_* (f' ≫ g')^* G` over `(f ≫ g)⁻¹ W`
  refine pullback_hom_ext' (NatTrans.ext (funext fun W ↦ ?_))
  induction W with | op W => ?_
  simp only [NatTrans.comp_app]
  rw [← cancel_mono (pushforwardObjObjIso i' ((pullback A (f' ≫ g')).obj G)
      ((Opens.map (f ≫ g)).obj W)).hom,
    Presheaf.pushforward_map_app, Presheaf.pushforward_map_app, Category.assoc,
    pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  -- the right side: the unit for `f ≫ g` is that for `g` followed by that for `f`, which moves
  -- past the pullback along `f` of the base change morphism of the lower square
  -- applied by `refine`, since `(f ≫ g)⁻¹ W` is `f⁻¹ (g⁻¹ W)` only by definition
  refine Eq.symm ((pullbackPushforwardUnit_comp_app_comp_pullbackCompIsoOfEq_inv_app_assoc f g _
    W _).trans ?_)
  refine (whisker_eq _ (pullbackPushforwardUnit_naturality_app_assoc f
    ((pullbackPushforwardBaseChange A h₂).app G) ((Opens.map g).obj W) _).symm).trans ?_
  -- the characterizations of the two base change morphisms, through the identifications of
  -- sections of pushforwards: the one of `i_* g'^* G` over `g⁻¹ W` links them, and the one of
  -- `k_* G` over `W` begins both sides
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (pushforward_map_hom_app_comp_pushforwardObjObjIso_hom i' _ _))))).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app_assoc A h₁
      ((pullback A g').obj G) ((Opens.map g).obj W) _))).trans ?_
  refine (pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app_assoc A h₂ G
    W _).trans (congrArg (_ ≫ ·) ?_)
  -- what is left is the unit for `f' ≫ g'` through those for `g'` and `f'`, and restrictions
  refine (whisker_eq _
    ((pullbackPushforwardUnit f' ((pullback A g').obj G)).naturality_assoc _ _)).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (((pullback A f').obj ((pullback A g').obj G)).presheaf.map_comp_assoc _ _ _).symm)).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (((pullbackCompIsoOfEq A (f := f') (g := g') rfl).hom.app G).hom.naturality _))).trans ?_
  refine (pullbackPushforwardUnit_comp_app_assoc f' g' G ((Opens.map k).obj W) _).symm.trans ?_
  -- two restrictions of `(f' ≫ g')^* G` with the same source and target agree
  exact (whisker_eq _
    ((((pullback A (f' ≫ g')).obj G).presheaf.map_comp _ _).symm.trans
      (congrArg ((pullback A (f' ≫ g')).obj G).presheaf.map
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))))

/-- The base change morphism of two commutative squares `f' ≫ i = i' ≫ f` and
`g' ≫ k = i ≫ g` pasted along `i : Y' ⟶ Y`, for an outer square `e' ≫ k = i' ≫ e` whose vertical
sides are equal to the composites, `f ≫ g = e` and `f' ≫ g' = e'`: at a sheaf `G` on `Z'`, the
base change morphism `e^* k_* G ⟶ i'_* e'^* G` of the outer square is the base change morphism
of the lower square pulled back along `f`, followed by that of the upper square at `g'^* G`, read
through the isomorphisms `g^* ⋙ f^* ≅ e^*` and `g'^* ⋙ f'^* ≅ e'^*` of
`TopCat.Sheaf.pullbackCompIsoOfEq` for these equalities. With `e = f ≫ g` and `e' = f' ≫ g'`
this is `TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app`. The outer square `h` follows from
the others; it is an argument so that any proof of it may be given. -/
theorem pullbackPushforwardBaseChange_app_of_comp_eq {e : X ⟶ Z} {e' : X' ⟶ Z'}
    (h₁ : f' ≫ i = i' ≫ f) (h₂ : g' ≫ k = i ≫ g) (he : f ≫ g = e) (he' : f' ≫ g' = e')
    (h : e' ≫ k = i' ≫ e) (G : Z'.Sheaf A) :
    (pullbackPushforwardBaseChange A h).app G =
      (pullbackCompIsoOfEq A he).inv.app ((pushforward A k).obj G) ≫
        (pullback A f).map ((pullbackPushforwardBaseChange A h₂).app G) ≫
        (pullbackPushforwardBaseChange A h₁).app ((pullback A g').obj G) ≫
        (pushforward A i').map ((pullbackCompIsoOfEq A he').hom.app G) := by
  subst he he'
  exact pullbackPushforwardBaseChange_comp_app A h₁ h₂ G

section Paste

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : TopCat.{v}} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃}
  {i₁ : Y₁ ⟶ Y₂} {i₂ : Y₂ ⟶ Y₃} {i₁' : X₁ ⟶ X₂} {i₂' : X₂ ⟶ X₃} {i : Y₁ ⟶ Y₃} {i' : X₁ ⟶ X₃}

/-- **Pasting base change morphisms side by side.** For commutative squares
`f₁ ≫ i₁ = i₁' ≫ f₂` and `f₂ ≫ i₂ = i₂' ≫ f₃`, pasted along `f₂`, with `i = i₁ ≫ i₂` and
`i' = i₁' ≫ i₂'`: at a sheaf `G` on `Y₁`, the base change morphism
`f₃^* i_* G ⟶ i'_* f₁^* G` of the outer square `f₁ ≫ i = i' ≫ f₃`, followed by the
identification `i'_* ≅ i₂'_* i₁'_*`, is the identification `i_* ≅ i₂_* i₁_*` pulled back along
`f₃`, followed by the base change morphism of the second square at `i₁_* G` and by `i₂'_*` of
that of the first square at `G`. The square `h` follows from the others; it is an argument so
that any proof of it may be given. Compare `pullbackPushforwardBaseChange_comp_app`, which pastes
squares along their horizontal sides. -/
theorem pullbackPushforwardBaseChange_hcomp_app
    (hi : i₁ ≫ i₂ = i) (hi' : i₁' ≫ i₂' = i') (h₁ : f₁ ≫ i₁ = i₁' ≫ f₂)
    (h₂ : f₂ ≫ i₂ = i₂' ≫ f₃) (h : f₁ ≫ i = i' ≫ f₃) (G : Y₁.Sheaf A) :
    (pullback A f₃).map ((pushforwardCompIsoOfEq A hi).inv.app G) ≫
        (pullbackPushforwardBaseChange A h₂).app ((pushforward A i₁).obj G) ≫
        (pushforward A i₂').map ((pullbackPushforwardBaseChange A h₁).app G) =
      (pullbackPushforwardBaseChange A h).app G ≫
        (pushforwardCompIsoOfEq A hi').inv.app ((pullback A f₁).obj G) := by
  apply ((pullbackPushforwardAdjunction A f₃).homEquiv _ _).injective
  have eL := homEquiv_map_comp_pullbackPushforwardBaseChange_app_comp A h₂
    ((pushforwardCompIsoOfEq A hi).inv.app G) ((pullbackPushforwardBaseChange A h₁).app G) (𝟙 _)
  -- `erw`: the identity is that of an object written with a composite functor
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at eL
  rw [eL, Adjunction.homEquiv_naturality_right]
  -- `erw`: the targets of the base change morphisms are images of composite functors
  erw [homEquiv_pullbackPushforwardBaseChange_app, homEquiv_pullbackPushforwardBaseChange_app]
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  -- `F := G`: the unit's component has source `(𝟭 _).obj G`, which `rw` does not see as `G`
  rw [← pushforwardCompIsoOfEq_inv_naturality_assoc A hi (F := G)
    ((pullbackPushforwardAdjunction A f₁).unit.app G)]
  congr 1
  refine Eq.trans ?_
    (pushforwardCompIsoOfEq_inv_app_comp_pushforwardCompPushforwardIso_hom_app A hi hi' h₁ h₂ h _)
  exact whisker_eq _ (whisker_eq _ (Category.comp_id _))

end Paste

section Cube

variable {X X' Y₁ Y₁' Y₂ Y₂' Z Z' : TopCat.{v}} {i' : X' ⟶ X} {k : Z' ⟶ Z}
  {f₁ : X ⟶ Y₁} {g₁ : Y₁ ⟶ Z} {f₁' : X' ⟶ Y₁'} {g₁' : Y₁' ⟶ Z'} {i₁ : Y₁' ⟶ Y₁}
  {f₂ : X ⟶ Y₂} {g₂ : Y₂ ⟶ Z} {f₂' : X' ⟶ Y₂'} {g₂' : Y₂' ⟶ Z'} {i₂ : Y₂' ⟶ Y₂}

/-- **Two ways of pasting base change morphisms through a cube.** Let `i' : X' ⟶ X` and
`k : Z' ⟶ Z` be joined by two pairs of commutative squares pasted along their horizontal sides,
`f₁' ≫ i₁ = i' ≫ f₁`, `g₁' ≫ k = i₁ ≫ g₁` through `i₁ : Y₁' ⟶ Y₁`, and
`f₂' ≫ i₂ = i' ≫ f₂`, `g₂' ≫ k = i₂ ≫ g₂` through `i₂ : Y₂' ⟶ Y₂`, whose composites agree:
`f₂ ≫ g₂ = f₁ ≫ g₁` and `f₂' ≫ g₂' = f₁' ≫ g₁'`. At a sheaf `G` on `Z'`, the two morphisms
`f₁^* g₁^* k_* G ⟶ i'_* f₂'^* g₂'^* G` that paste the base change morphisms of each pair agree,
the iterated pullbacks being identified by `TopCat.Sheaf.pullbackCompIsoOfEq`. Up to these
identifications, both are the base change morphism of the outer square, by
`pullbackPushforwardBaseChange_comp_app`. -/
theorem pullbackPushforwardBaseChange_comp_app_of_comp_eq (h₁ : f₁' ≫ i₁ = i' ≫ f₁)
    (h₂ : g₁' ≫ k = i₁ ≫ g₁) (h₃ : f₂' ≫ i₂ = i' ≫ f₂) (h₄ : g₂' ≫ k = i₂ ≫ g₂)
    (hfg : f₂ ≫ g₂ = f₁ ≫ g₁) (hfg' : f₂' ≫ g₂' = f₁' ≫ g₁') (G : Z'.Sheaf A) :
    (pullbackCompIsoOfEq A (f := f₁) (g := g₁) rfl).hom.app ((pushforward A k).obj G) ≫
        (pullbackCompIsoOfEq A hfg).inv.app ((pushforward A k).obj G) ≫
        (pullback A f₂).map ((pullbackPushforwardBaseChange A h₄).app G) ≫
        (pullbackPushforwardBaseChange A h₃).app ((pullback A g₂').obj G) =
      (pullback A f₁).map ((pullbackPushforwardBaseChange A h₂).app G) ≫
        (pullbackPushforwardBaseChange A h₁).app ((pullback A g₁').obj G) ≫
        (pushforward A i').map ((pullbackCompIsoOfEq A (f := f₁') (g := g₁') rfl).hom.app G ≫
          (pullbackCompIsoOfEq A hfg').inv.app G) := by
  have e₁ := pullbackPushforwardBaseChange_comp_app A h₁ h₂ G
  have e₂ := pullbackPushforwardBaseChange_comp_app A h₃ h₄ G
  -- the base change morphisms of the two outer squares, whose sides are equal maps
  have key : ∀ (u : X ⟶ Z) (hu : f₂ ≫ g₂ = u) (e : X' ⟶ Z') (he : f₂' ≫ g₂' = e)
      (hsq : e ≫ k = i' ≫ u),
      (pullbackCompIsoOfEq A hu).inv.app ((pushforward A k).obj G) ≫
          (pullbackCompIsoOfEq A (f := f₂) (g := g₂) rfl).hom.app ((pushforward A k).obj G) ≫
          (pullbackPushforwardBaseChange A (show (f₂' ≫ g₂') ≫ k = i' ≫ f₂ ≫ g₂ by
            rw [Category.assoc, h₄, reassoc_of% h₃])).app G =
        (pullbackPushforwardBaseChange A hsq).app G ≫
          (pushforward A i').map ((pullbackCompIsoOfEq A he).inv.app G ≫
            (pullbackCompIsoOfEq A (f := f₂') (g := g₂') rfl).hom.app G) := by
    rintro u rfl e rfl hsq
    simp
  have e₁' := congrArg (fun φ ↦ (pullbackCompIsoOfEq A (f := f₁) (g := g₁) rfl).hom.app _ ≫ φ ≫
    (pushforward A i').map ((pullbackCompIsoOfEq A (f := f₁') (g := g₁') rfl).inv.app G)) e₁
  have e₂' := congrArg (fun φ ↦ (pullbackCompIsoOfEq A (f := f₂) (g := g₂) rfl).hom.app _ ≫ φ ≫
    (pushforward A i').map ((pullbackCompIsoOfEq A (f := f₂') (g := g₂') rfl).inv.app G)) e₂
  simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    Category.assoc] at e₁' e₂'
  -- `erw`: the identities are those of objects written with composite functors
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at e₁' e₂'
  rw [← e₂', ← reassoc_of% e₁', reassoc_of% (key _ hfg _ hfg'
    (by rw [Category.assoc, h₂, reassoc_of% h₁]))]
  simp [← Functor.map_comp]

/-- **The cube of base change squares, for the inverse isomorphisms.** The form of
`pullbackPushforwardBaseChange_comp_app_of_comp_eq` for squares whose horizontal maps are
isomorphisms `Hi' : X' ≅ X`, `Hk : Z' ≅ Z`, `H₁ : Y₁' ≅ Y₁` and `H₂ : Y₂' ≅ Y₂`, read with the
inverses of the base change isomorphisms `pullbackPushforwardBaseChangeIsoOfIso`: at a sheaf `G`
on `Z'`, the identification `f₁'^* g₁'^* G ≅ f₂'^* g₂'^* G` pushed forward along `Hi'`, followed
by the inverse base change isomorphisms of the squares through `Y₂`, is the inverse base change
isomorphisms of the squares through `Y₁`, followed by the identification
`f₁^* g₁^* ≅ f₂^* g₂^*` at `Hk.hom_* G`. -/
theorem pullbackPushforwardBaseChangeIsoOfIso_inv_app_comp_of_comp_eq (Hi' : X' ≅ X) (Hk : Z' ≅ Z)
    (H₁ : Y₁' ≅ Y₁) (H₂ : Y₂' ≅ Y₂) (h₁ : f₁' ≫ H₁.hom = Hi'.hom ≫ f₁)
    (h₂ : g₁' ≫ Hk.hom = H₁.hom ≫ g₁) (h₃ : f₂' ≫ H₂.hom = Hi'.hom ≫ f₂)
    (h₄ : g₂' ≫ Hk.hom = H₂.hom ≫ g₂) (hfg : f₂ ≫ g₂ = f₁ ≫ g₁) (hfg' : f₂' ≫ g₂' = f₁' ≫ g₁')
    (G : Z'.Sheaf A) :
    (pushforward A Hi'.hom).map ((pullbackCompIsoOfEq A (f := f₁') (g := g₁') rfl).hom.app G ≫
        (pullbackCompIsoOfEq A hfg').inv.app G) ≫
      (pullbackPushforwardBaseChangeIsoOfIso A H₂ Hi' h₃).inv.app ((pullback A g₂').obj G) ≫
      (pullback A f₂).map ((pullbackPushforwardBaseChangeIsoOfIso A Hk H₂ h₄).inv.app G) =
    (pullbackPushforwardBaseChangeIsoOfIso A H₁ Hi' h₁).inv.app ((pullback A g₁').obj G) ≫
      (pullback A f₁).map ((pullbackPushforwardBaseChangeIsoOfIso A Hk H₁ h₂).inv.app G) ≫
      (pullbackCompIsoOfEq A (f := f₁) (g := g₁) rfl).hom.app ((pushforward A Hk.hom).obj G) ≫
      (pullbackCompIsoOfEq A hfg).inv.app ((pushforward A Hk.hom).obj G) := by
  have e := pullbackPushforwardBaseChange_comp_app_of_comp_eq A h₁ h₂ h₃ h₄ hfg hfg' G
  rw [← pullbackPushforwardBaseChangeIsoOfIso_hom A Hk H₁ h₂,
    ← pullbackPushforwardBaseChangeIsoOfIso_hom A H₁ Hi' h₁,
    ← pullbackPushforwardBaseChangeIsoOfIso_hom A Hk H₂ h₄,
    ← pullbackPushforwardBaseChangeIsoOfIso_hom A H₂ Hi' h₃] at e
  rw [← cancel_epi ((pullback A f₁).map ((pullbackPushforwardBaseChangeIsoOfIso A Hk H₁ h₂).hom.app
      G) ≫ (pullbackPushforwardBaseChangeIsoOfIso A H₁ Hi' h₁).hom.app ((pullback A g₁').obj G)),
    ← cancel_mono ((pullback A f₂).map ((pullbackPushforwardBaseChangeIsoOfIso A Hk H₂ h₄).hom.app
      G))]
  rw [← cancel_mono ((pullbackPushforwardBaseChangeIsoOfIso A H₂ Hi' h₃).hom.app _)]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  -- `erw`: the identity is that of an object written with a composite functor
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact e.symm

end Cube

end TopCat.Sheaf

end
