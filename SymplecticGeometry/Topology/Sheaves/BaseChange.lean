/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Stalks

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

The main case is that of an open `V` of `Y`, its preimage `U = f⁻¹ V`, the restriction
`f⁻¹ V → V` of `f`, and the inclusions of `U` and `V`; then the morphism is
`f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`.

The construction and its characterization through the units adapt Tau Ceti's
`AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange` and
`AlgebraicGeometry.Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app`, from
sheaves of modules on schemes to sheaves on topological spaces with values in a concrete category
`A`: the same mate of the identification of composite pushforwards, characterized by the same
lemma `CategoryTheory.unit_mateEquiv_symm`. The sources below construct the morphism for sheaves
of modules on schemes, where they also show that it is an isomorphism in the flat case; this file
gives the morphism for sheaves on spaces, and no such statement.

On the stalks at the image `i' x'` of a point `x'` of `X'`, the base change morphism sends the
germ of a section of `G` to the germ of the same section, read through the isomorphisms
`TopCat.Sheaf.stalkPullbackIso` of the stalks of a sheaf pullback and Mathlib's comparison maps
`TopCat.Presheaf.stalkPushforward`.
When `i` and `i'` are inducing, as the two inclusions of the main case are, these comparison maps
are the isomorphisms `TopCat.Presheaf.stalkPushforwardIso`, so the morphism is an isomorphism on
the stalks at the points `i' x'`; in the main case, at the points of `U`.

## Main declarations

* `TopCat.Sheaf.pullbackPushforwardBaseChange`: the base change morphism
  `f^* i_* ⟶ i'_* f'^*` of a commutative square, as a natural transformation.
* `TopCat.Sheaf.homEquiv_pullbackPushforwardBaseChange_app`: its adjoint transpose is the
  pushforward of the unit of `f'` followed by `TopCat.Sheaf.pushforwardCompPushforwardIso`;
  `TopCat.Sheaf.pullbackPushforwardUnit_comp_pullbackPushforwardBaseChange_app` says the same on
  underlying presheaves, with `TopCat.Sheaf.pullbackPushforwardUnit`.
* `TopologicalSpace.Opens.ofHom_restrictPreimage_comp_inclusion'`: the square formed by the
  restriction of `f` over an open `V` and the inclusions of `V` and `f⁻¹ V` commutes.
* `TopologicalSpace.Opens.pullbackPushforwardBaseChange`: the base change morphism of that square.
* `TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app`: the base change morphism of
  a commutative square on the stalks at the images `i' x'` of the points of `X'`.
* `TopologicalSpace.Opens.stalkFunctor_map_pullbackPushforwardBaseChange_app`: at a point `x` of
  `U = f⁻¹ V`, the base change morphism is the identity of the stalk of `G` at `f|_U x`, up to
  the isomorphisms of stalks of pullbacks and pushforwards.
* `TopCat.Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app`: when `i` and `i'` are
  inducing, the base change morphism is an isomorphism on the stalks at the points `i' x'`;
  `TopologicalSpace.Opens.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app` is the case
  of the points of `U = f⁻¹ V`.

## References

* [R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3][Hartshorne1977]
* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits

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

/-- At a point `x'` of `X'`, the base change morphism `f^* i_* G ⟶ i'_* f'^* G` of a commutative
square `f' ≫ i = i' ≫ f` acts on the stalks at `i' x'` as follows: followed by Mathlib's
comparison map `TopCat.Presheaf.stalkPushforward` for `i'` and `TopCat.Sheaf.stalkPullbackIso`
for `f'`, it is `TopCat.Sheaf.stalkPullbackIso` for `f`, then the identification
`TopCat.Presheaf.stalkSpecializes` of the stalks of `i_* G` at the equal points `f (i' x')` and
`i (f' x')`, then `TopCat.Presheaf.stalkPushforward` for `i`.
On germs, it sends the germ of a section `s` of `G` to the germ of `s`. -/
@[reassoc]
theorem stalkFunctor_map_pullbackPushforwardBaseChange_app (h : f' ≫ i = i' ≫ f)
    (G : Y'.Sheaf A) (x' : X') :
    (Presheaf.stalkFunctor A (i' x')).map ((pullbackPushforwardBaseChange A h).app G).hom ≫
        ((pullback A f').obj G).presheaf.stalkPushforward A i' x' ≫
        (stalkPullbackIso f' G x').hom =
      (stalkPullbackIso f ((pushforward A i).obj G) (i' x')).hom ≫
        ((pushforward A i).obj G).presheaf.stalkSpecializes
          (specializes_of_eq (by rw [← ConcreteCategory.comp_apply, h,
            ConcreteCategory.comp_apply])) ≫
        G.presheaf.stalkPushforward A i (f' x') := by
  have e := homEquiv_pullbackPushforwardBaseChange_app A h G
  rw [← Equiv.eq_symm_apply] at e
  rw [e, stalkFunctor_map_homEquiv_symm_eq_stalkPushforward_assoc]
  congr 1
  refine Presheaf.stalk_hom_ext _ fun W hW ↦ ?_
  have hx : i' x' ∈ (Opens.map f).obj W := Opens.mem_map.2 hW
  -- the stalks of the pushforward sheaves are those of the presheaf pushforwards only by
  -- unfolding: the goal is not type correct at reducible transparency, so the steps below are
  -- applied by `refine`
  refine Eq.trans ?_ (Presheaf.germ_stalkSpecializes_assoc _ _ _ _).symm
  refine Eq.trans ?_ (Presheaf.stalkPushforward_germ A i G.presheaf W (f' x') _).symm
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ?_
  refine (Presheaf.stalkFunctor_map_germ_assoc _ _ _ _ _).trans ?_
  refine (whisker_eq _ (Presheaf.stalkPushforward_germ_assoc A f _ W (i' x') hx _)).trans ?_
  refine (whisker_eq _ (Presheaf.stalkPushforward_germ_assoc A i' _ _ x' hx _)).trans ?_
  have r := pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom h
    ((pullback A f').obj G) W
  have q := pushforward_map_hom_app_comp_pushforwardObjObjIso_hom i
    ((pullbackPushforwardAdjunction A f').unit.app G) W
  rw [pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def,
    pushforwardObjObjIso_hom_def] at r
  rw [pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def] at q
  -- the identities are those of objects that agree only after unfolding the pushforward
  erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.id_comp] at r
  erw [Category.id_comp, Category.comp_id] at q
  have c : ((pushforward A i).map ((pullbackPushforwardAdjunction A f').unit.app G) ≫
      (pushforwardCompPushforwardIso A h).hom.app ((pullback A f').obj G)).hom.app (op W) =
      (pullbackPushforwardUnit f' G).app (op ((Opens.map i).obj W)) ≫
        ((pullback A f').obj G).presheaf.map
          (eqToHom (X := op ((Opens.map f').obj ((Opens.map i).obj W)))
            (Y := op ((Opens.map i').obj ((Opens.map f).obj W)))
            (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) := by
    rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, pullbackPushforwardUnit_def]
    -- `q` and `r` are the two components, with their objects written as unfolded pushforwards
    exact congrArg₂ (· ≫ ·) q r
  refine ((eq_whisker c _).trans (Category.assoc _ _ _)).trans ?_
  refine (whisker_eq _
    (Presheaf.germ_res'_assoc ((pullback A f').obj G).presheaf _ x' hx _)).trans ?_
  exact germ_stalkPullbackIso_hom f' G x' _ _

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
  -- the isomorphisms of stalks are composed through `IsIso.comp_isIso'`: instance search does not
  -- see their composites as isomorphisms
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _
    (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom _))
    (IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso'
      (Iso.isIso_hom _) (Iso.isIso_hom _))) e

end TopCat.Sheaf

namespace TopologicalSpace.Opens

variable {X Y : TopCat.{v}}

/-- For a continuous map `f : X ⟶ Y` and an open `V` of `Y`, the restriction `f⁻¹ V → V` of `f`
followed by the inclusion of `V` is the inclusion of `f⁻¹ V` followed by `f`. -/
theorem ofHom_restrictPreimage_comp_inclusion' (f : X ⟶ Y) (V : Opens Y) :
    (TopCat.ofHom (f.hom.restrictPreimage V) : TopCat.of ((Opens.map f).obj V) ⟶ TopCat.of V) ≫
      V.inclusion' = ((Opens.map f).obj V).inclusion' ≫ f :=
  rfl

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- For a continuous map `f : X ⟶ Y` and an open `V` of `Y`, with `U = f⁻¹ V`, the base change
morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`, natural in the sheaf `G` on `V`, where `j_V` and
`j_U` are the inclusions of `V` and `U` and `f|_U : U → V` is the restriction of `f`. It is
`TopCat.Sheaf.pullbackPushforwardBaseChange` for the square
`TopologicalSpace.Opens.ofHom_restrictPreimage_comp_inclusion'`. -/
noncomputable def pullbackPushforwardBaseChange (f : X ⟶ Y) (V : Opens Y) :
    TopCat.Sheaf.pushforward A V.inclusion' ⋙ TopCat.Sheaf.pullback A f ⟶
      TopCat.Sheaf.pullback A (TopCat.ofHom (f.hom.restrictPreimage V) :
          TopCat.of ((Opens.map f).obj V) ⟶ TopCat.of V) ⋙
        TopCat.Sheaf.pushforward A ((Opens.map f).obj V).inclusion' :=
  TopCat.Sheaf.pullbackPushforwardBaseChange A (ofHom_restrictPreimage_comp_inclusion' f V)

theorem pullbackPushforwardBaseChange_def (f : X ⟶ Y) (V : Opens Y) :
    pullbackPushforwardBaseChange A f V =
      TopCat.Sheaf.pullbackPushforwardBaseChange A (ofHom_restrictPreimage_comp_inclusion' f V) :=
  (rfl)

/-- For a continuous map `f : X ⟶ Y`, an open `V` of `Y` with preimage `U = f⁻¹ V`, a sheaf `G`
on `V` and a point `x` of `U`, the base change morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`
acts on the stalks at `x` as the identity of the stalk of `G` at `f|_U x`: through
`TopCat.Sheaf.stalkPullbackIso` for `f` and `TopCat.Presheaf.stalkPushforwardIso` for `j_V` on
the source, and `TopCat.Presheaf.stalkPushforwardIso` for `j_U` and
`TopCat.Sheaf.stalkPullbackIso` for `f|_U` on the target. -/
@[reassoc]
theorem stalkFunctor_map_pullbackPushforwardBaseChange_app (f : X ⟶ Y) (V : Opens Y)
    (G : (TopCat.of V).Sheaf A) (x : (Opens.map f).obj V) :
    (TopCat.Presheaf.stalkFunctor A x.val).map ((pullbackPushforwardBaseChange A f V).app G).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso (X := TopCat.of ((Opens.map f).obj V))
          ((Opens.map f).obj V).isOpenEmbedding.isInducing
          ((TopCat.Sheaf.pullback A (TopCat.ofHom (f.hom.restrictPreimage V))).obj G).presheaf
          x).hom ≫
        (TopCat.Sheaf.stalkPullbackIso (TopCat.ofHom (f.hom.restrictPreimage V)) G x).hom =
      (TopCat.Sheaf.stalkPullbackIso f
          ((TopCat.Sheaf.pushforward (X := TopCat.of V) A V.inclusion').obj G) x.val).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso (X := TopCat.of V) V.isOpenEmbedding.isInducing
          G.presheaf (f.hom.restrictPreimage V x)).hom := by
  have e := TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app A
    (ofHom_restrictPreimage_comp_inclusion' f V) G x
  have h₁ := TopCat.Presheaf.stalkPushforwardIso_hom (C := A) (X := TopCat.of ((Opens.map f).obj V))
    ((Opens.map f).obj V).isOpenEmbedding.isInducing
    ((TopCat.Sheaf.pullback A (TopCat.ofHom (f.hom.restrictPreimage V))).obj G).presheaf x
  have h₂ := TopCat.Presheaf.stalkPushforwardIso_hom (C := A) (X := TopCat.of V)
    V.isOpenEmbedding.isInducing G.presheaf (f.hom.restrictPreimage V x)
  refine (whisker_eq _ (eq_whisker h₁ _)).trans (Eq.trans ?_ (whisker_eq _ h₂).symm)
  rw [pullbackPushforwardBaseChange_def]
  -- the two stalks of `(j_V)_* G` are at `f x` and `j_V (f|_U x)`, equal points only by
  -- unfolding, so the identification `stalkSpecializes` between them is the identity by `exact`
  exact e.trans (whisker_eq _ ((eq_whisker (TopCat.Presheaf.stalkSpecializes_refl _ _) _).trans
    (Category.id_comp _)))

/-- For a continuous map `f : X ⟶ Y`, an open `V` of `Y` with preimage `U = f⁻¹ V`, a sheaf `G`
on `V` and a point `x` of `U`, the base change morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`
induces an isomorphism on the stalks at `x`. -/
theorem isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app (f : X ⟶ Y) (V : Opens Y)
    (G : (TopCat.of V).Sheaf A) (x : (Opens.map f).obj V) :
    IsIso ((TopCat.Presheaf.stalkFunctor A x.val).map
      ((pullbackPushforwardBaseChange A f V).app G).hom) :=
  TopCat.Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app A _
    V.isOpenEmbedding.isInducing ((Opens.map f).obj V).isOpenEmbedding.isInducing G x

end TopologicalSpace.Opens

end
