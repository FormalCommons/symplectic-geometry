/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Stalks.Basic
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# The base change morphism of a pushforward

Consider a commutative square of continuous maps
```
  X' --i'--> X
  |          |
  f'         f
  v          v
  Y' --i---> Y
```
that is, `f' ≫ i = i' ≫ f`. For a sheaf `G` on `Y'`, the base change morphism is the morphism
`f^* i_* G ⟶ i'_* f'^* G` of sheaves on `X`, for Mathlib's sheaf pullback `TopCat.Sheaf.pullback`
and sheaf pushforward `TopCat.Sheaf.pushforward`. It is the mate, for the adjunctions
`f'^* ⊣ f'_*` and `f^* ⊣ f_*` (`TopCat.Sheaf.pullbackPushforwardAdjunction`), of the natural
isomorphism `i_* f'_* ≅ f_* i'_*` between the pushforwards along the two sides of the square
(`TopCat.Sheaf.pushforwardCompPushforwardIso`, built from `TopCat.Sheaf.pushforwardComp` and
`TopCat.Sheaf.pushforwardEq`). Concretely, its adjoint transpose
`i_* G ⟶ f_* i'_* f'^* G` is the pushforward along `i` of the unit `G ⟶ f'_* f'^* G`, followed
by that isomorphism. Being a mate, it is a natural transformation between the composite functors
`i_* ⋙ f^*` and `f'^* ⋙ i'_*`, so it is natural in `G`.

The construction and its characterization through the units adapt Tau Ceti's
`AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange` and
`AlgebraicGeometry.Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app`, from
sheaves of modules on schemes to sheaves on topological spaces with values in a concrete category
`A`: the same mate of the identification of composite pushforwards, characterized by the same
lemma `CategoryTheory.unit_mateEquiv_symm`. The statement of
`pullback_map_pullbackPushforwardAdjunction_unit_app_comp_pullbackPushforwardBaseChange_app`,
which compares the pullback of a unit followed by the base change morphism with a unit followed
by the pushforward of the identification of composite pullbacks, is adapted from Tau Ceti's
`AlgebraicGeometry.Scheme.Modules.pullback_map_unit_comp_pushforwardBaseChange_app`; its proof,
by adjoint transposes, is not Tau Ceti's. With the naturality of the base change morphism,
it gives the inverse image form
`homEquiv_symm_pullback_map_comp_pullbackPushforwardBaseChange_app`: for `a : F ⟶ i_* G`, the
adjoint transpose under `i'^* ⊣ i'_*` of `f^* a` followed by the base change morphism is the
identification `i'^* f^* ≅ f'^* i^*` at `F` followed by `f'^*` of the transpose of `a`.
Its statement and proof adapt Tau Ceti's
`CategoryTheory.CommSq.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map`, for sheaves
of modules on schemes, which states the same equality with the transposes taken the other way.
The sources below construct the morphism for sheaves of modules on schemes, where they also show
that it is an isomorphism in the flat case; this file gives the morphism for sheaves on spaces,
and no such statement.

On the stalks at the image `i' x'` of a point `x'` of `X'`, the base change morphism sends the
germ of a section of `G` to the germ of the same section, read through the isomorphisms
`TopCat.Sheaf.stalkPullbackIso` of the stalks of a sheaf pullback and Mathlib's comparison maps
`TopCat.Presheaf.stalkPushforward`.
When `i` and `i'` are inducing, these comparison maps are the isomorphisms
`TopCat.Presheaf.stalkPushforwardIso`, so the morphism is an isomorphism on the stalks at the
points `i' x'`. When moreover `i'` is surjective, as for a square whose horizontal maps are
homeomorphisms, these are all the points of `X`, so the base change morphism is an isomorphism of
sheaves, and gives a natural isomorphism `f^* i_* ≅ i'_* f'^*`.

At an arbitrary point `x` of `X`, the morphism on stalks is described through the germs of the
stalk of `i_* G` at `f x`: such a germ goes to the germ at `x` of its image under the unit of
`f'`; the description at the points `i' x'` above follows from it.

For the square `𝟙 Y' ≫ i = i ≫ 𝟙 Y`, with identities as the two vertical maps, the base change
morphism `(𝟙 Y)^* i_* G ⟶ i_* (𝟙 Y')^* G` is the isomorphism `(𝟙 Y)^* ≅ 𝟭` at `i_* G` followed
by `i_*` of the inverse of the isomorphism `(𝟙 Y')^* ≅ 𝟭` at `G`, for the isomorphisms
`TopCat.Sheaf.pullbackIdIso`. Both sides are determined by their adjoint
transposes; that of the right side is computed from Mathlib's `CategoryTheory.unit_conjugateEquiv`
and Tau Ceti's `CategoryTheory.Functor.conjugateEquiv_sheafPullbackId'_hom`, and the
identifications of pushforwards along identities compare it with that of the base change
morphism.

The base change morphism of squares whose horizontal maps are isomorphisms is in
`SymplecticGeometry.Topology.Sheaves.BaseChange.Iso`, that of pasted squares in
`SymplecticGeometry.Topology.Sheaves.BaseChange.Comp`, and the case of the restriction of a map
over an open set in `SymplecticGeometry.Topology.Sheaves.BaseChange.Opens`.

## Main declarations

* `TopCat.Sheaf.pullbackPushforwardBaseChange`: the base change morphism
  `f^* i_* ⟶ i'_* f'^*` of a commutative square, as a natural transformation, and
  `TopCat.Sheaf.pullbackPushforwardBaseChange_naturality`, its naturality square.
* `TopCat.Sheaf.homEquiv_pullbackPushforwardBaseChange_app`: its adjoint transpose is the
  pushforward of the unit of `f'` followed by `TopCat.Sheaf.pushforwardCompPushforwardIso`;
  `TopCat.Sheaf.pullbackPushforwardUnit_comp_pullbackPushforwardBaseChange_app` says the same on
  underlying presheaves, with `TopCat.Sheaf.pullbackPushforwardUnit`, and
  `TopCat.Sheaf.homEquiv_map_comp_pullbackPushforwardBaseChange_app_comp` gives the adjoint
  transpose of a composite through the base change morphism.
* `TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app`: the
  same on sections over an open of `Y`, with the identifications
  `TopCat.Sheaf.pushforwardObjObjIso` of the sections of the two pushforwards written out.
* `pullbackPushforwardUnit_app_comp_map_comp_pullbackPushforwardBaseChange_app_hom_app`, in
  `TopCat.Sheaf`: the same from an open `W` of `Y` to an open `O ⊆ f⁻¹ W` of `X`, through the
  units restricted to smaller opens.
* `TopCat.Sheaf.isIso_pullbackPushforwardBaseChange_app_hom_app_of_isOpenEmbedding`: so the base
  change morphism is an isomorphism over an open of `X` on which `f` is an open embedding, when
  `f'` is one on its preimage in `X'`, with the preimage of the image of `f` as image.
* `pullback_map_pullbackPushforwardAdjunction_unit_app_comp_pullbackPushforwardBaseChange_app`, in
  `TopCat.Sheaf`: the pullback along `f` of the unit of `i`, followed by the base change morphism,
  is the unit of `i'` followed by the pushforward of `TopCat.Sheaf.pullbackCompIsoOfComm`.
* `TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app`: the base change morphism of
  a commutative square on the stalks at the images `i' x'` of the points of `X'`.
* `TopCat.Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app`: when `i` and `i'` are
  inducing, the base change morphism is an isomorphism on the stalks at the points `i' x'`.
* `TopCat.Sheaf.isIso_pullbackPushforwardBaseChange_app`: when moreover `i'` is surjective, the
  base change morphism is an isomorphism of sheaves, and
  `TopCat.Sheaf.pullbackPushforwardBaseChangeIso` is the resulting natural isomorphism
  `f^* i_* ≅ i'_* f'^*`, with the base change morphism as its `hom`
  (`TopCat.Sheaf.pullbackPushforwardBaseChangeIso_hom`).
* `TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackPushforwardBaseChange_app`:
  the base change morphism on germs, at any point of `X`.
* `TopCat.Sheaf.pullbackPushforwardBaseChange_id`: the base change morphism of the square
  `𝟙 Y' ≫ i = i ≫ 𝟙 Y` through the isomorphisms `TopCat.Sheaf.pullbackIdIso`.

## References

* [R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3][Hartshorne1977]
* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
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

/-- The base change morphism `f^* i_* G ⟶ i'_* f'^* G` of a commutative square
`f' ≫ i = i' ≫ f` of continuous maps, natural in the sheaf `G` on `Y'`: the mate, for the
adjunctions `f'^* ⊣ f'_*` and `f^* ⊣ f_*`, of the identification `i_* f'_* ≅ f_* i'_*` of the
pushforwards along the two sides of the square. Its adjoint transpose is described by
`TopCat.Sheaf.homEquiv_pullbackPushforwardBaseChange_app`. -/
noncomputable def pullbackPushforwardBaseChange (h : f' ≫ i = i' ≫ f) :
    pushforward A i ⋙ pullback A f ⟶ pullback A f' ⋙ pushforward A i' :=
  (mateEquiv (pullbackPushforwardAdjunction A f') (pullbackPushforwardAdjunction A f)).symm
    (pushforwardCompPushforwardIso A h).hom

theorem pullbackPushforwardBaseChange_def (h : f' ≫ i = i' ≫ f) :
    pullbackPushforwardBaseChange A h =
      (mateEquiv (pullbackPushforwardAdjunction A f') (pullbackPushforwardAdjunction A f)).symm
        (pushforwardCompPushforwardIso A h).hom :=
  (rfl)

/-- Naturality of the base change morphism of a commutative square `f' ≫ i = i' ≫ f` at a
morphism `α : F ⟶ G` of sheaves on `Y'`: `f^* i_* α` followed by the base change morphism at
`G` is the base change morphism at `F` followed by `i'_* f'^* α`. -/
@[reassoc]
theorem pullbackPushforwardBaseChange_naturality (h : f' ≫ i = i' ≫ f) {F G : Y'.Sheaf A}
    (α : F ⟶ G) :
    (pullback A f).map ((pushforward A i).map α) ≫ (pullbackPushforwardBaseChange A h).app G =
      (pullbackPushforwardBaseChange A h).app F ≫
        (pushforward A i').map ((pullback A f').map α) :=
  (pullbackPushforwardBaseChange A h).naturality α

/-- The adjoint transpose `i_* G ⟶ f_* i'_* f'^* G`, under `f^* ⊣ f_*`, of the base change
morphism at `G` is the pushforward along `i` of the unit `G ⟶ f'_* f'^* G` of `f'^* ⊣ f'_*`,
followed by the identification `i_* f'_* ≅ f_* i'_*`. Since the transpose is a bijection, this
determines the base change morphism. -/
theorem homEquiv_pullbackPushforwardBaseChange_app (h : f' ≫ i = i' ≫ f) (G : Y'.Sheaf A) :
    (pullbackPushforwardAdjunction A f).homEquiv ((pushforward A i).obj G)
        ((pushforward A i').obj ((pullback A f').obj G))
        ((pullbackPushforwardBaseChange A h).app G) =
      (pushforward A i).map ((pullbackPushforwardAdjunction A f').unit.app G) ≫
        (pushforwardCompPushforwardIso A h).hom.app ((pullback A f').obj G) := by
  rw [Adjunction.homEquiv_unit, pullbackPushforwardBaseChange_def]
  exact (unit_mateEquiv_symm (pullbackPushforwardAdjunction A f')
    (pullbackPushforwardAdjunction A f) (pushforwardCompPushforwardIso A h).hom G).symm

/-- The adjoint transpose, under `f^* ⊣ f_*`, of a morphism `f^* F ⟶ F'` that factors as
`f^* a`, the base change morphism at `G`, `i'_* φ` and `b`, for morphisms `a : F ⟶ i_* G`,
`φ : f'^* G ⟶ G'` and `b : i'_* G' ⟶ F'`, is `a` followed by the pushforward along `i` of the
adjoint transpose of `φ` under `f'^* ⊣ f'_*`, the identification `i_* f'_* ≅ f_* i'_*` at `G'`,
and `f_* b`. -/
theorem homEquiv_map_comp_pullbackPushforwardBaseChange_app_comp (h : f' ≫ i = i' ≫ f)
    {F : Y.Sheaf A} {G : Y'.Sheaf A} {G' : X'.Sheaf A} {F' : X.Sheaf A}
    (a : F ⟶ (pushforward A i).obj G) (φ : (pullback A f').obj G ⟶ G')
    (b : (pushforward A i').obj G' ⟶ F') :
    (pullbackPushforwardAdjunction A f).homEquiv _ _
        ((pullback A f).map a ≫ (pullbackPushforwardBaseChange A h).app G ≫
          (pushforward A i').map φ ≫ b) =
      a ≫ (pushforward A i).map ((pullbackPushforwardAdjunction A f').homEquiv _ _ φ) ≫
        (pushforwardCompPushforwardIso A h).hom.app G' ≫ (pushforward A f).map b := by
  rw [Adjunction.homEquiv_naturality_left, ← Category.assoc, ← Category.assoc,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  -- `erw`: the target of the base change morphism is written as the image of a composite functor
  erw [homEquiv_pullbackPushforwardBaseChange_app]
  rw [Category.assoc, Category.assoc, ← pushforwardCompPushforwardIso_hom_naturality_assoc,
    Adjunction.homEquiv_unit,
    Functor.map_comp, Category.assoc, Category.assoc]

/-- The base change morphism `f^* i_* ⟶ i'_* f'^*` of a commutative square `f' ≫ i = i' ≫ f`
and the units of the adjunctions `i^* ⊣ i_*` and `i'^* ⊣ i'_*`: for a sheaf `G` on `Y`, the
pullback along `f` of the unit `G ⟶ i_* i^* G`, followed by the base change morphism at `i^* G`,
is the unit `f^* G ⟶ i'_* i'^* f^* G`, followed by the pushforward along `i'` of the
identification `i'^* f^* G ≅ f'^* i^* G` of `TopCat.Sheaf.pullbackCompIsoOfComm`. -/
@[reassoc]
theorem pullback_map_pullbackPushforwardAdjunction_unit_app_comp_pullbackPushforwardBaseChange_app
    (h : f' ≫ i = i' ≫ f) (G : Y.Sheaf A) :
    (pullback A f).map ((pullbackPushforwardAdjunction A i).unit.app G) ≫
        (pullbackPushforwardBaseChange A h).app ((pullback A i).obj G) =
      (pullbackPushforwardAdjunction A i').unit.app ((pullback A f).obj G) ≫
        (pushforward A i').map ((pullbackCompIsoOfComm A h.symm).hom.app G) := by
  -- compare the adjoint transposes under `f^* ⊣ f_*`, on sections, where both sides send a section
  -- of `G` to its image under two units, restricted to the same open
  apply ((pullbackPushforwardAdjunction A f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  -- `erw`: the target of the base change morphism is written as the image of a composite functor
  erw [homEquiv_pullbackPushforwardBaseChange_app]
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit]
  ext ⟨U⟩ : 3
  rw [← cancel_mono ((pushforwardObjObjIso f ((pushforward A i').obj _) U).hom ≫
    (pushforwardObjObjIso i' _ ((Opens.map f).obj U)).hom)]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  rw [pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom]
  -- `erw`: the sections of the pushforwards are those of the sheaves only by unfolding, and one
  -- sheaf is written `(𝟭 _).obj G`
  erw [pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom_assoc]
  refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  simp only [ConcreteCategory.comp_apply]
  exact (pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply h.symm G U t).symm

/-- The inverse image form of the base change morphism of a commutative square
`f' ≫ i = i' ≫ f`: for a morphism `a : F ⟶ i_* G`, the adjoint transpose under `i'^* ⊣ i'_*` of
the pullback along `f` of `a` followed by the base change morphism at `G` is the identification
`i'^* f^* F ≅ f'^* i^* F` of `TopCat.Sheaf.pullbackCompIsoOfComm`, followed by the pullback along
`f'` of the adjoint transpose `i^* F ⟶ G` of `a` under `i^* ⊣ i_*`. -/
theorem homEquiv_symm_pullback_map_comp_pullbackPushforwardBaseChange_app
    (h : f' ≫ i = i' ≫ f) {F : Y.Sheaf A} {G : Y'.Sheaf A} (a : F ⟶ (pushforward A i).obj G) :
    ((pullbackPushforwardAdjunction A i').homEquiv _ _).symm
        ((pullback A f).map a ≫ (pullbackPushforwardBaseChange A h).app G) =
      (pullbackCompIsoOfComm A h.symm).hom.app F ≫
        (pullback A f').map (((pullbackPushforwardAdjunction A i).homEquiv _ _).symm a) := by
  obtain ⟨b, rfl⟩ := ((pullbackPushforwardAdjunction A i).homEquiv _ _).surjective a
  have hu :=
    pullback_map_pullbackPushforwardAdjunction_unit_app_comp_pullbackPushforwardBaseChange_app A h F
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc,
    pullbackPushforwardBaseChange_naturality,
    reassoc_of% hu, ← Functor.map_comp, ← Adjunction.homEquiv_unit, Equiv.symm_apply_apply]

/-- On underlying presheaves: the unit `i_* G ⟶ f_* f^* i_* G` followed by the pushforward along
`f` of the base change morphism at `G` is the pushforward along `i` of the unit
`G ⟶ f'_* f'^* G`, followed by the identification `i_* f'_* ≅ f_* i'_*`. The identifications
`TopCat.Sheaf.pushforwardObjIso` of the presheaf of a pushforward sheaf with the pushforward of
its presheaf join the two descriptions. -/
@[reassoc]
theorem pullbackPushforwardUnit_comp_pullbackPushforwardBaseChange_app (h : f' ≫ i = i' ≫ f)
    (G : Y'.Sheaf A) :
    pullbackPushforwardUnit f ((pushforward A i).obj G) ≫
        (Presheaf.pushforward A f).map ((pullbackPushforwardBaseChange A h).app G).hom =
      (pushforwardObjIso i G).hom ≫
        (Presheaf.pushforward A i).map
          (pullbackPushforwardUnit f' G ≫ (pushforwardObjIso f' ((pullback A f').obj G)).inv) ≫
        (pushforwardObjIso i _).inv ≫
        ((pushforwardCompPushforwardIso A h).hom.app ((pullback A f').obj G)).hom ≫
        (pushforwardObjIso f _).hom := by
  have := congrArg (fun φ ↦ φ.hom) (homEquiv_pullbackPushforwardBaseChange_app A h G)
  rw [Adjunction.homEquiv_unit] at this
  rw [pullbackPushforwardUnit_def, pullbackPushforwardUnit_def]
  rw [pushforwardObjIso_hom_def, pushforwardObjIso_inv_def, pushforwardObjIso_inv_def,
    pushforwardObjIso_hom_def]
  -- the identities are those of objects that agree only after unfolding the pushforward, so
  -- `simp` does not cancel them
  exact this.trans ((Category.id_comp _).trans (congrArg₂ (· ≫ ·) (congrArg _ (Category.comp_id _))
    ((Category.id_comp _).trans (Category.comp_id _)))).symm

/-- On sections over an open `W` of `Y`: the unit `i_* G ⟶ f_* f^* i_* G` over `W`, followed by
the base change morphism over `f⁻¹ W`, is the unit `G ⟶ f'_* f'^* G` over `i⁻¹ W`, followed by
the restriction of `f'^* G` from `f'⁻¹ (i⁻¹ W)` to the equal open `i'⁻¹ (f⁻¹ W)`. The sections of
`i_* G` over `W` are read as those of `G` over `i⁻¹ W`, and those of `i'_* f'^* G` over `f⁻¹ W` as
those of `f'^* G` over `i'⁻¹ (f⁻¹ W)`, through the identifications
`TopCat.Sheaf.pushforwardObjObjIso`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app
    (h : f' ≫ i = i' ≫ f) (G : Y'.Sheaf A) (W : Opens Y) :
    (pullbackPushforwardUnit f ((pushforward A i).obj G)).app (op W) ≫
        ((pullbackPushforwardBaseChange A h).app G).hom.app (op ((Opens.map f).obj W)) ≫
          (pushforwardObjObjIso i' ((pullback A f').obj G) ((Opens.map f).obj W)).hom =
      (pushforwardObjObjIso i G W).hom ≫
        (pullbackPushforwardUnit f' G).app (op ((Opens.map i).obj W)) ≫
          ((pullback A f').obj G).presheaf.map
            (eqToHom (X := op ((Opens.map f').obj ((Opens.map i).obj W)))
              (Y := op ((Opens.map i').obj ((Opens.map f).obj W)))
              (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) := by
  have e := congrArg (fun φ ↦ φ.hom.app (op W)) (homEquiv_pullbackPushforwardBaseChange_app A h G)
  rw [Adjunction.homEquiv_unit] at e
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at e
  rw [← pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom,
    Category.assoc, ← pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc, reassoc_of% e]
  -- the sheaf in the middle is now written `(pullback A f' ⋙ pushforward A i').obj G`, which
  -- `rw` cannot turn into the form of the lemma, since the identifications depend on it
  refine (whisker_eq _
    (pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom h _ W)).trans ?_
  rw [pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pullbackPushforwardAdjunction_unit_app_hom_app_comp_pushforwardObjObjIso_hom_assoc]

/-- On sections, for a commutative square `f' ≫ i = i' ≫ f`, an open `W` of `Y` and an open
`O ⊆ f⁻¹ W` of `X`: the unit `i_* G ⟶ f_* f^* i_* G` over `W`, restricted to `O`, followed by the
base change morphism over `O`, is the unit `G ⟶ f'_* f'^* G` over `i⁻¹ W`, restricted to
`i'⁻¹ O ⊆ f'⁻¹ (i⁻¹ W)`. The sections of `i_* G` over `W` are read as those of `G` over `i⁻¹ W`,
and those of `i'_* f'^* G` over `O` as those of `f'^* G` over `i'⁻¹ O`, through the
identifications `TopCat.Sheaf.pushforwardObjObjIso`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_map_comp_pullbackPushforwardBaseChange_app_hom_app
    (h : f' ≫ i = i' ≫ f) (G : Y'.Sheaf A) {W : Opens Y} {O : Opens X}
    (e : O ⟶ (Opens.map f).obj W)
    (e' : (Opens.map i').obj O ⟶ (Opens.map f').obj ((Opens.map i).obj W)) :
    (pullbackPushforwardUnit f ((pushforward A i).obj G)).app (op W) ≫
        ((pullback A f).obj ((pushforward A i).obj G)).presheaf.map e.op ≫
        ((pullbackPushforwardBaseChange A h).app G).hom.app (op O) ≫
          (pushforwardObjObjIso i' ((pullback A f').obj G) O).hom =
      (pushforwardObjObjIso i G W).hom ≫
        (pullbackPushforwardUnit f' G).app (op ((Opens.map i).obj W)) ≫
          ((pullback A f').obj G).presheaf.map e'.op := by
  -- by `refine`: the sheaf in the middle is spelled differently on the two sides of the
  -- naturality square, so `rw` does not find it
  refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker
    (((pullbackPushforwardBaseChange A h).app G).hom.naturality e.op) _).trans
      (Category.assoc _ _ _)))).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (pushforwardObjObjIso_hom_naturality i' ((pullback A f').obj G) e.op))).trans ?_
  refine (pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app_assoc
    A h G W _).trans (congrArg (_ ≫ ·) ?_)
  -- two restrictions of `f'^* G` with the same source and target agree
  exact whisker_eq _ ((((pullback A f').obj G).presheaf.map_comp _ _).symm.trans
    (congrArg ((pullback A f').obj G).presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))

/-- For a commutative square `f' ≫ i = i' ≫ f`, an open `O` of `X` on which `f` is an open
embedding with image `W`, such that `f'` is an open embedding on `i'⁻¹ O` with image `i⁻¹ W`: the
base change morphism `f^* i_* G ⟶ i'_* f'^* G` is an isomorphism on sections over `O`. Through the
units of `f` and `f'`, restricted to `O` and to `i'⁻¹ O`, which are isomorphisms
(`TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map`), both sides are the sections of `G`
over `i⁻¹ W`. -/
theorem isIso_pullbackPushforwardBaseChange_app_hom_app_of_isOpenEmbedding
    (h : f' ≫ i = i' ≫ f) (G : Y'.Sheaf A) {O : Opens X}
    (hO : IsOpenEmbedding (f ∘ ((↑) : O → X))) {W : Opens Y} (hW : (W : Set Y) = f '' O)
    (hO' : IsOpenEmbedding (f' ∘ ((↑) : (Opens.map i').obj O → X')))
    (hW' : ((Opens.map i).obj W : Set Y') = f' '' (Opens.map i').obj O) :
    IsIso (((pullbackPushforwardBaseChange A h).app G).hom.app (op O)) := by
  have e : O ⟶ (Opens.map f).obj W := homOfLE fun x hx ↦ hW.superset ⟨x, hx, rfl⟩
  have e' : (Opens.map i').obj O ⟶ (Opens.map f').obj ((Opens.map i).obj W) :=
    homOfLE fun x hx ↦ hW'.superset ⟨x, hx, rfl⟩
  have := isIso_pullbackPushforwardUnit_app_comp_map ((pushforward A i).obj G) hO hW e
  have := isIso_pullbackPushforwardUnit_app_comp_map G hO' hW' e'
  -- both sides of the comparison of restricted units are isomorphisms
  have hL : IsIso (((pullbackPushforwardUnit f ((pushforward A i).obj G)).app (op W) ≫
      ((pullback A f).obj ((pushforward A i).obj G)).presheaf.map e.op) ≫
        ((pullbackPushforwardBaseChange A h).app G).hom.app (op O) ≫
          (pushforwardObjObjIso i' ((pullback A f').obj G) O).hom) := by
    rw [Category.assoc,
      pullbackPushforwardUnit_app_comp_map_comp_pullbackPushforwardBaseChange_app_hom_app
        A h G e e']
    infer_instance
  -- instance search misses `Iso.isIso_hom` on the right factor as it appears in `hL`
  exact (isIso_comp_right_iff _ (pushforwardObjObjIso i' ((pullback A f').obj G) O).hom).1
    ((isIso_comp_left_iff _ _).1 hL)

/-- At a point `x` of `X`, not necessarily in the range of `i'`, the base change morphism
`f^* i_* G ⟶ i'_* f'^* G` of a commutative square `f' ≫ i = i' ≫ f`, preceded by
`TopCat.Sheaf.stalkPullbackIso` for `f`, sends the germ at `f x` of a section `s` of `i_* G`
over `W`, that is of `G` over `i⁻¹ W`, to the germ at `x` of the section of `i'_* f'^* G` over
`f⁻¹ W` given by the image of `s` under the unit `G ⟶ f'_* f'^* G`, restricted from
`f'⁻¹ (i⁻¹ W)` to the equal open `i'⁻¹ (f⁻¹ W)`. -/
theorem germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackPushforwardBaseChange_app
    (h : f' ≫ i = i' ≫ f) (G : Y'.Sheaf A) (x : X) (W : Opens Y) (hx : f x ∈ W) :
    ((pushforward A i).obj G).presheaf.germ W (f x) hx ≫
        (stalkPullbackIso _ f ((pushforward A i).obj G) x).hom ≫
        (Presheaf.stalkFunctor A x).map ((pullbackPushforwardBaseChange A h).app G).hom =
      (pullbackPushforwardUnit f' G).app (op ((Opens.map i).obj W)) ≫
        ((pullback A f').obj G).presheaf.map
          (eqToHom (X := op ((Opens.map f').obj ((Opens.map i).obj W)))
            (Y := op ((Opens.map i').obj ((Opens.map f).obj W)))
            (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) ≫
        ((pushforward A i').obj ((pullback A f').obj G)).presheaf.germ ((Opens.map f).obj W) x
          (Opens.mem_map.2 hx) := by
  rw [germ_stalkPullbackIso_hom_assoc, Presheaf.stalkFunctor_map_germ]
  have e := pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app_assoc A h G W
    ((pushforwardObjObjIso i' ((pullback A f').obj G) ((Opens.map f).obj W)).inv ≫
      ((pushforward A i').obj ((pullback A f').obj G)).presheaf.germ ((Opens.map f).obj W) x
        (Opens.mem_map.2 hx))
  rw [Iso.hom_inv_id_assoc, pushforwardObjObjIso_hom_def, pushforwardObjObjIso_inv_def] at e
  -- the germs on the two sides are those of the same presheaf, written differently, and the
  -- identities are those of sections that agree only after unfolding the pushforwards
  exact e.trans ((Category.id_comp _).trans (whisker_eq _ (whisker_eq _ (Category.id_comp _))))

/-- `germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackPushforwardBaseChange_app` followed by a
further morphism `φ`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite on the right is
-- spelled differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the right side as `(_ ≫ _) ≫ φ`.
theorem germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackPushforwardBaseChange_app_assoc
    (h : f' ≫ i = i' ≫ f) (G : Y'.Sheaf A) (x : X) (W : Opens Y) (hx : f x ∈ W) {Z : A}
    (φ : _ ⟶ Z) :
    ((pushforward A i).obj G).presheaf.germ W (f x) hx ≫
        (stalkPullbackIso _ f ((pushforward A i).obj G) x).hom ≫
        (Presheaf.stalkFunctor A x).map ((pullbackPushforwardBaseChange A h).app G).hom ≫ φ =
      (pullbackPushforwardUnit f' G).app (op ((Opens.map i).obj W)) ≫
        ((pullback A f').obj G).presheaf.map
          (eqToHom (X := op ((Opens.map f').obj ((Opens.map i).obj W)))
            (Y := op ((Opens.map i').obj ((Opens.map f).obj W)))
            (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) ≫
        ((pushforward A i').obj ((pullback A f').obj G)).presheaf.germ ((Opens.map f).obj W) x
          (Opens.mem_map.2 hx) ≫ φ :=
  ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans <|
    (eq_whisker
      (germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackPushforwardBaseChange_app A h G x W hx)
      φ).trans ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))

/-- At a point `x'` of `X'`, the base change morphism `f^* i_* G ⟶ i'_* f'^* G` of a commutative
square `f' ≫ i = i' ≫ f` acts on the stalks at `i' x'` as follows: followed by Mathlib's
comparison map `TopCat.Presheaf.stalkPushforward` for `i'` and the inverse of
`TopCat.Sheaf.stalkPullbackIso` for `f'`, it is the inverse of `TopCat.Sheaf.stalkPullbackIso` for
`f`, then the identification
`TopCat.Presheaf.stalkSpecializes` of the stalks of `i_* G` at the equal points `f (i' x')` and
`i (f' x')`, then `TopCat.Presheaf.stalkPushforward` for `i`.
On germs, it sends the germ of a section `s` of `G` to the germ of `s`. -/
theorem stalkFunctor_map_pullbackPushforwardBaseChange_app (h : f' ≫ i = i' ≫ f)
    (G : Y'.Sheaf A) (x' : X') :
    (Presheaf.stalkFunctor A (i' x')).map ((pullbackPushforwardBaseChange A h).app G).hom ≫
        ((pullback A f').obj G).presheaf.stalkPushforward A i' x' ≫
        (stalkPullbackIso _ f' G x').inv =
      (stalkPullbackIso _ f ((pushforward A i).obj G) (i' x')).inv ≫
        ((pushforward A i).obj G).presheaf.stalkSpecializes
          (specializes_of_eq (by rw [← ConcreteCategory.comp_apply, h,
            ConcreteCategory.comp_apply])) ≫
        G.presheaf.stalkPushforward A i (f' x') := by
  rw [Iso.eq_inv_comp]
  refine Presheaf.stalk_hom_ext _ fun W hW ↦ ?_
  have hx : i' x' ∈ (Opens.map f).obj W := Opens.mem_map.2 hW
  refine (germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackPushforwardBaseChange_app_assoc
    A h G (i' x') W hW _).trans ?_
  -- the stalks of the pushforward sheaves are those of the presheaf pushforwards only by
  -- unfolding: the goal is not type correct at reducible transparency, so the steps below are
  -- applied by `refine`
  refine Eq.trans ?_ (Presheaf.germ_stalkSpecializes_assoc _ _ _ _).symm
  refine Eq.trans ?_ (Presheaf.stalkPushforward_germ A i G.presheaf W (f' x') _).symm
  refine (whisker_eq _ (whisker_eq _
    (Presheaf.stalkPushforward_germ_assoc A i' _ _ x' hx _))).trans ?_
  refine (whisker_eq _
    (Presheaf.germ_res'_assoc ((pullback A f').obj G).presheaf _ x' hx _)).trans ?_
  exact germ_stalkPullbackIso_inv f' G x' _ _

/-- `TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app` followed by a further
morphism `φ`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composites are spelled
-- differently as the targets of the first morphisms and the sources of the second, so the
-- generated form keeps both sides as `(_ ≫ _) ≫ φ`.
theorem stalkFunctor_map_pullbackPushforwardBaseChange_app_assoc (h : f' ≫ i = i' ≫ f)
    (G : Y'.Sheaf A) (x' : X') {Z : A} (φ : _ ⟶ Z) :
    (Presheaf.stalkFunctor A (i' x')).map ((pullbackPushforwardBaseChange A h).app G).hom ≫
        ((pullback A f').obj G).presheaf.stalkPushforward A i' x' ≫
        (stalkPullbackIso _ f' G x').inv ≫ φ =
      (stalkPullbackIso _ f ((pushforward A i).obj G) (i' x')).inv ≫
        ((pushforward A i).obj G).presheaf.stalkSpecializes
          (specializes_of_eq (by rw [← ConcreteCategory.comp_apply, h,
            ConcreteCategory.comp_apply])) ≫
        G.presheaf.stalkPushforward A i (f' x') ≫ φ :=
  ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans <|
    (eq_whisker (stalkFunctor_map_pullbackPushforwardBaseChange_app A h G x') φ).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))

/-- For a commutative square `f' ≫ i = i' ≫ f` in which `i` and `i'` are inducing, the base
change morphism `f^* i_* G ⟶ i'_* f'^* G` induces isomorphisms on the stalks at the points
`i' x'` of the range of `i'`. -/
theorem isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app (h : f' ≫ i = i' ≫ f)
    (hi : Topology.IsInducing i) (hi' : Topology.IsInducing i') (G : Y'.Sheaf A) (x' : X') :
    IsIso ((Presheaf.stalkFunctor A (i' x')).map
      ((pullbackPushforwardBaseChange A h).app G).hom) := by
  have hxy : f (i' x') = i (f' x') := by
    rw [← ConcreteCategory.comp_apply, ← h, ConcreteCategory.comp_apply]
  have e := stalkFunctor_map_pullbackPushforwardBaseChange_app A h G x'
  rw [← Presheaf.stalkPushforwardIso_hom hi', ← Presheaf.stalkPushforwardIso_hom hi,
    ← Presheaf.stalkCongr_hom _ (Inseparable.of_eq hxy)] at e
  -- instance search fails on the right factor as it appears in `e`, whose objects agree with
  -- those of the stalk isomorphisms only after unfolding, and succeeds once that factor is given
  -- explicitly; the right side is composed through `IsIso.comp_isIso'`
  exact IsIso.of_isIso_fac_right
    (f := (Presheaf.stalkPushforwardIso hi' _ x').hom ≫ (stalkPullbackIso A f' G x').inv)
    (hh := IsIso.comp_isIso' (Iso.isIso_inv _)
      (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom _))) e

/-- For a commutative square `f' ≫ i = i' ≫ f` in which `i` is inducing and `i'` is a surjective
inducing map, such as a square whose horizontal maps `i` and `i'` are homeomorphisms, the base
change morphism `f^* i_* G ⟶ i'_* f'^* G` is an isomorphism of sheaves on `X`: every point of
`X` is a point `i' x'`, where it is an isomorphism on the stalks. -/
theorem isIso_pullbackPushforwardBaseChange_app (h : f' ≫ i = i' ≫ f)
    (hi : Topology.IsInducing i) (hi' : Topology.IsInducing i') (hi's : Function.Surjective i')
    (G : Y'.Sheaf A) :
    IsIso ((pullbackPushforwardBaseChange A h).app G) := by
  have : ∀ x, IsIso ((Presheaf.stalkFunctor A x).map
      ((pullbackPushforwardBaseChange A h).app G).hom) := fun x ↦ by
    obtain ⟨x', rfl⟩ := hi's x
    exact isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app A h hi hi' G x'
  exact Presheaf.isIso_of_stalkFunctor_map_iso _

/-- For a commutative square `f' ≫ i = i' ≫ f` in which `i` is inducing and `i'` is a surjective
inducing map, such as a square whose horizontal maps `i` and `i'` are homeomorphisms, the
isomorphism `f^* i_* G ≅ i'_* f'^* G`, natural in the sheaf `G` on `Y'`, whose `hom` is the base
change morphism `TopCat.Sheaf.pullbackPushforwardBaseChange`. -/
noncomputable def pullbackPushforwardBaseChangeIso (h : f' ≫ i = i' ≫ f)
    (hi : Topology.IsInducing i) (hi' : Topology.IsInducing i')
    (hi's : Function.Surjective i') :
    pushforward A i ⋙ pullback A f ≅ pullback A f' ⋙ pushforward A i' :=
  have := isIso_pullbackPushforwardBaseChange_app A h hi hi' hi's
  have := NatIso.isIso_of_isIso_app (pullbackPushforwardBaseChange A h)
  asIso (pullbackPushforwardBaseChange A h)

@[simp]
theorem pullbackPushforwardBaseChangeIso_hom (h : f' ≫ i = i' ≫ f)
    (hi : Topology.IsInducing i) (hi' : Topology.IsInducing i')
    (hi's : Function.Surjective i') :
    (pullbackPushforwardBaseChangeIso A h hi hi' hi's).hom = pullbackPushforwardBaseChange A h :=
  (rfl)

/-- The base change morphism of a square whose horizontal maps are inducing, the lower one
surjective, followed by the inverse of the isomorphism `pullbackPushforwardBaseChangeIso` that it
is, is the identity. -/
@[reassoc (attr := simp)]
theorem pullbackPushforwardBaseChange_app_comp_pullbackPushforwardBaseChangeIso_inv_app
    (h : f' ≫ i = i' ≫ f) (hi : Topology.IsInducing i) (hi' : Topology.IsInducing i')
    (hi's : Function.Surjective i') (G : Y'.Sheaf A) :
    (pullbackPushforwardBaseChange A h).app G ≫
        (pullbackPushforwardBaseChangeIso A h hi hi' hi's).inv.app G = 𝟙 _ := by
  rw [← pullbackPushforwardBaseChangeIso_hom A h hi hi' hi's, Iso.hom_inv_id_app]

/-- The identity law of the base change morphism: for the square `𝟙 Y' ≫ i = i ≫ 𝟙 Y`, the base
change morphism `(𝟙 Y)^* i_* ⟶ i_* (𝟙 Y')^*` is the isomorphism `(𝟙 Y)^* ≅ 𝟭` at `i_* G`
followed by `i_*` of the inverse of the isomorphism `(𝟙 Y')^* ≅ 𝟭` at `G`, for the
isomorphisms `TopCat.Sheaf.pullbackIdIso` of the pullbacks along the identities. -/
theorem pullbackPushforwardBaseChange_id {i : Y' ⟶ Y} (h : 𝟙 Y' ≫ i = i ≫ 𝟙 Y) :
    pullbackPushforwardBaseChange A h =
      Functor.whiskerLeft (pushforward A i) (pullbackIdIso A Y).hom ≫
        Functor.whiskerRight (pullbackIdIso A Y').inv (pushforward A i) := by
  ext G : 2
  apply ((pullbackPushforwardAdjunction A (𝟙 Y)).homEquiv _ _).injective
  refine (homEquiv_pullbackPushforwardBaseChange_app A h G).trans ?_
  rw [Adjunction.homEquiv_unit]
  set e' := pullbackIdIso A Y'
  rw [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.map_comp, pullbackPushforwardAdjunction_id_unit_app_comp_pushforward_map_assoc,
    pullbackPushforwardAdjunction_id_unit_app,
    Functor.map_comp, Category.assoc]
  rw [pushforwardCompPushforwardIso_hom_naturality h (e'.inv.app G)]
  -- `erw`: the object is `(𝟭 _).obj G`, not `G`
  erw [pushforward_map_pushforwardId_inv_app_comp_pushforwardCompPushforwardIso_hom_app_assoc]
  -- the two sides differ only by `(𝟭 _).obj G` in place of `G`, equal by `Functor.id_obj`, which
  -- `rw` cannot rewrite here since the morphisms depend on it
  rfl

end TopCat.Sheaf

end
