/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Stalks
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget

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

At an arbitrary point `x` of `X`, the morphism on stalks is described through the germs of the
stalk of `i_* G` at `f x`: such a germ goes to the germ at `x` of its image under the unit of
`f'`. In the main case with `f` a local homeomorphism, this makes the morphism an isomorphism on
the stalks at every point of `X`, also outside `U`: near any point, `f` is an open embedding, and
there `f|_U` identifies sections of `G` with sections of `(f|_U)^* G`
(`TopCat.Sheaf.bijective_pullbackPushforwardUnit_app_comp_map`).

## Main declarations

* `TopCat.Sheaf.pullbackPushforwardBaseChange`: the base change morphism
  `f^* i_* ⟶ i'_* f'^*` of a commutative square, as a natural transformation.
* `TopCat.Sheaf.homEquiv_pullbackPushforwardBaseChange_app`: its adjoint transpose is the
  pushforward of the unit of `f'` followed by `TopCat.Sheaf.pushforwardCompPushforwardIso`;
  `TopCat.Sheaf.pullbackPushforwardUnit_comp_pullbackPushforwardBaseChange_app` says the same on
  underlying presheaves, with `TopCat.Sheaf.pullbackPushforwardUnit`.
* `TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app`: the
  same on sections over an open of `Y`.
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
* `TopCat.Sheaf.germ_stalkPullbackIso_inv_stalkFunctor_map_pullbackPushforwardBaseChange_app`:
  the base change morphism on germs, at any point of `X`; the lemma of the same name in
  `TopologicalSpace.Opens` states it for the main case.
* In `TopologicalSpace.Opens`,
  `isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph`: for a local
  homeomorphism `f`, the base change morphism of the main case is an isomorphism on the stalks
  at every point of `X`.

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

/-- On sections over an open `W` of `Y`: the unit `i_* G ⟶ f_* f^* i_* G` over `W`, followed by
the base change morphism over `f⁻¹ W`, is the unit `G ⟶ f'_* f'^* G` over `i⁻¹ W`, followed by
the restriction of `f'^* G` from `f'⁻¹ (i⁻¹ W)` to the equal open `i'⁻¹ (f⁻¹ W)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app
    (h : f' ≫ i = i' ≫ f) (G : Y'.Sheaf A) (W : Opens Y) :
    (pullbackPushforwardUnit f ((pushforward A i).obj G)).app (op W) ≫
        ((pullbackPushforwardBaseChange A h).app G).hom.app (op ((Opens.map f).obj W)) =
      (pullbackPushforwardUnit f' G).app (op ((Opens.map i).obj W)) ≫
        ((pullback A f').obj G).presheaf.map
          (eqToHom (X := op ((Opens.map f').obj ((Opens.map i).obj W)))
            (Y := op ((Opens.map i').obj ((Opens.map f).obj W)))
            (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) := by
  have e := congrArg (fun φ ↦ φ.hom.app (op W)) (homEquiv_pullbackPushforwardBaseChange_app A h G)
  rw [Adjunction.homEquiv_unit] at e
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at e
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
  rw [pullbackPushforwardUnit_def, pullbackPushforwardUnit_def]
  -- `e` and `q`, `r` state the two sides with their objects written as unfolded pushforwards
  exact e.trans (congrArg₂ (· ≫ ·) q r)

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
  have c : ((pushforward A i).map ((pullbackPushforwardAdjunction A f').unit.app G) ≫
      (pushforwardCompPushforwardIso A h).hom.app ((pullback A f').obj G)).hom.app (op W) =
      (pullbackPushforwardUnit f' G).app (op ((Opens.map i).obj W)) ≫
        ((pullback A f').obj G).presheaf.map
          (eqToHom (X := op ((Opens.map f').obj ((Opens.map i).obj W)))
            (Y := op ((Opens.map i').obj ((Opens.map f).obj W)))
            (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) := by
    have e' := congrArg (fun φ ↦ φ.hom.app (op W))
      (homEquiv_pullbackPushforwardBaseChange_app A h G)
    rw [Adjunction.homEquiv_unit] at e'
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at e'
    have u := pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app A h G W
    rw [pullbackPushforwardUnit_def, pullbackPushforwardUnit_def] at u
    rw [pullbackPushforwardUnit_def]
    -- both sides of `e'` are components of composites, with their objects written as unfolded
    -- pushforwards
    exact e'.symm.trans u
  refine ((eq_whisker c _).trans (Category.assoc _ _ _)).trans ?_
  refine (whisker_eq _
    (Presheaf.germ_res'_assoc ((pullback A f').obj G).presheaf _ x' hx _)).trans ?_
  exact germ_stalkPullbackIso_hom f' G x' _ _

/-- At a point `x` of `X`, not necessarily in the range of `i'`, the base change morphism
`f^* i_* G ⟶ i'_* f'^* G` of a commutative square `f' ≫ i = i' ≫ f`, preceded by the inverse of
`TopCat.Sheaf.stalkPullbackIso` for `f`, sends the germ at `f x` of a section `s` of `i_* G`
over `W`, that is of `G` over `i⁻¹ W`, to the germ at `x` of the section of `i'_* f'^* G` over
`f⁻¹ W` given by the image of `s` under the unit `G ⟶ f'_* f'^* G`, restricted from
`f'⁻¹ (i⁻¹ W)` to the equal open `i'⁻¹ (f⁻¹ W)`. -/
theorem germ_stalkPullbackIso_inv_stalkFunctor_map_pullbackPushforwardBaseChange_app
    (h : f' ≫ i = i' ≫ f) (G : Y'.Sheaf A) (x : X) (W : Opens Y) (hx : f x ∈ W) :
    ((pushforward A i).obj G).presheaf.germ W (f x) hx ≫
        (stalkPullbackIso f ((pushforward A i).obj G) x).inv ≫
        (Presheaf.stalkFunctor A x).map ((pullbackPushforwardBaseChange A h).app G).hom =
      (pullbackPushforwardUnit f' G).app (op ((Opens.map i).obj W)) ≫
        ((pullback A f').obj G).presheaf.map
          (eqToHom (X := op ((Opens.map f').obj ((Opens.map i).obj W)))
            (Y := op ((Opens.map i').obj ((Opens.map f).obj W)))
            (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) ≫
        ((pushforward A i').obj ((pullback A f').obj G)).presheaf.germ ((Opens.map f).obj W) x
          (Opens.mem_map.2 hx) := by
  rw [germ_stalkPullbackIso_inv_assoc, Presheaf.stalkFunctor_map_germ,
    pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app_assoc]
  -- the two germs are those of the same presheaf, written differently
  exact Category.assoc _ _ _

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

/-- For a continuous map `f : X ⟶ Y`, an open `V` of `Y` with preimage `U = f⁻¹ V`, a sheaf `G`
on `V` and any point `x` of `X`, in `U` or not: the base change morphism
`f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`, preceded by the inverse of
`TopCat.Sheaf.stalkPullbackIso` for `f`, sends the germ at `f x` of a section `s` of
`(j_V)_* G` over `W`, that is of `G` over `W ∩ V`, to the germ at `x` of the image of `s` under
the unit `G ⟶ (f|_U)_* (f|_U)^* G`, a section of `(f|_U)^* G` over `f⁻¹ W ∩ U`. -/
theorem germ_stalkPullbackIso_inv_stalkFunctor_map_pullbackPushforwardBaseChange_app
    (f : X ⟶ Y) (V : Opens Y) (G : (TopCat.of V).Sheaf A) (x : X) (W : Opens Y) (hx : f x ∈ W) :
    ((TopCat.Sheaf.pushforward A V.inclusion').obj G).presheaf.germ W (f x) hx ≫
        (TopCat.Sheaf.stalkPullbackIso f
          ((TopCat.Sheaf.pushforward A V.inclusion').obj G) x).inv ≫
        (TopCat.Presheaf.stalkFunctor A x).map ((pullbackPushforwardBaseChange A f V).app G).hom =
      (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (f.hom.restrictPreimage V)) G).app
          (op ((Opens.map V.inclusion').obj W)) ≫
        ((TopCat.Sheaf.pushforward A ((Opens.map f).obj V).inclusion').obj
          ((TopCat.Sheaf.pullback A (TopCat.ofHom (f.hom.restrictPreimage V))).obj
            G)).presheaf.germ
          ((Opens.map f).obj W) x hx := by
  -- the two opens of `f|_U^* G` are equal by definition, so the restriction between them is the
  -- identity by `exact`
  exact (TopCat.Sheaf.germ_stalkPullbackIso_inv_stalkFunctor_map_pullbackPushforwardBaseChange_app
    A (ofHom_restrictPreimage_comp_inclusion' f V) G x W hx).trans
    (whisker_eq _ ((eq_whisker (CategoryTheory.Functor.map_id _ _) _).trans (Category.id_comp _)))

/-- For a local homeomorphism `f : X ⟶ Y`, an open `V` of `Y` with preimage `U = f⁻¹ V` and a
sheaf `G` on `V`, the base change morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G` induces an
isomorphism on the stalks at every point `x` of `X`, including the points outside `U`.

Near `x`, `f` is an open embedding on an open set `O`, so `f|_U` is an open embedding on `O ∩ U`
with image `f(O) ∩ V`, and the unit identifies the sections of `G` over `f(O) ∩ V` with those of
`(f|_U)^* G` over `O ∩ U` (`TopCat.Sheaf.bijective_pullbackPushforwardUnit_app_comp_map`). Both
stalks at `x` are colimits over such sets `O`. -/
theorem isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph
    {f : X ⟶ Y} (hf : IsLocalHomeomorph f) (V : Opens Y) (G : (TopCat.of V).Sheaf A) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor A x).map
      ((pullbackPushforwardBaseChange A f V).app G).hom) := by
  set U := (Opens.map f).obj V
  set f' : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom (f.hom.restrictPreimage V)
  set F := (TopCat.Sheaf.pushforward A V.inclusion').obj G
  set P := (TopCat.Sheaf.pullback A f').obj G
  set Q := (TopCat.Sheaf.pushforward A U.inclusion').obj P
  set φ :=
    (TopCat.Presheaf.stalkFunctor A x).map ((pullbackPushforwardBaseChange A f V).app G).hom
  set ψ := (TopCat.Sheaf.stalkPullbackIso f F x).inv ≫ φ
  have hgerm (W : Opens Y) (hW : f x ∈ W) (s : ToType (F.presheaf.obj (op W))) :
      ψ (F.presheaf.germ W (f x) hW s) = Q.presheaf.germ ((Opens.map f).obj W) x hW
          ((TopCat.Sheaf.pullbackPushforwardUnit f' G).app
            (op ((Opens.map V.inclusion').obj W)) s) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans ((ConcreteCategory.congr_hom
      (germ_stalkPullbackIso_inv_stalkFunctor_map_pullbackPushforwardBaseChange_app A f V G x W hW)
      s).trans (ConcreteCategory.comp_apply _ _ _))
  -- small neighbourhoods on which `f` is an open embedding
  have hloc (N : Opens X) (hxN : x ∈ N) : ∃ O : Opens X, O ≤ N ∧ x ∈ O ∧
      IsOpenEmbedding (f ∘ ((↑) : O → X)) ∧
      IsOpenEmbedding (f' ∘
        ((↑) : ((Opens.map (X := TopCat.of U) U.inclusion').obj O) → TopCat.of U)) := by
    obtain ⟨e, hxe, he⟩ := hf x
    refine ⟨N ⊓ ⟨e.source, e.open_source⟩, inf_le_left, ⟨hxN, hxe⟩, ?_, ?_⟩
    · refine .of_continuous_injective_isOpenMap (by fun_prop) (fun a b hab ↦ ?_)
        (hf.isOpenMap.comp (Opens.isOpenEmbedding _).isOpenMap)
      simp only [Function.comp_apply, he] at hab
      exact Subtype.ext (e.injOn a.property.2 b.property.2 hab)
    · refine .of_continuous_injective_isOpenMap (by fun_prop) (fun a b hab ↦ ?_)
        ((IsOpenMap.restrictPreimage hf.isOpenMap V).comp (Opens.isOpenEmbedding _).isOpenMap)
      have hab' : f a.val.val = f b.val.val := congrArg Subtype.val hab
      rw [he] at hab'
      exact Subtype.ext (Subtype.ext (e.injOn a.property.2 b.property.2 hab'))
  -- the image of such a neighbourhood, and the opens of `U` and `V` that it gives
  have himg (O : Opens X) (hO : IsOpenEmbedding (f ∘ ((↑) : O → X))) :
      ∃ Wy : Opens Y, (Wy : Set Y) = f '' O ∧
        (((Opens.map (X := TopCat.of V) V.inclusion').obj Wy) : Set (TopCat.of V)) =
          f' '' (((Opens.map (X := TopCat.of U) U.inclusion').obj O) : Set (TopCat.of U)) := by
    refine ⟨⟨f '' O, ?_⟩, rfl, ?_⟩
    · have := hO.isOpen_range
      rwa [Set.range_comp, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq] at this
    · ext v
      constructor
      · rintro ⟨o, ho, hov⟩
        exact ⟨⟨o, show f o ∈ V from hov ▸ v.property⟩, ho, Subtype.ext hov⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u.val, hu, rfl⟩
  have hi (O : Opens X) (Wy : Opens Y) (hWy : (Wy : Set Y) = f '' O) :
      ((Opens.map (X := TopCat.of U) U.inclusion').obj O) ≤
        (Opens.map f').obj ((Opens.map (X := TopCat.of V) V.inclusion').obj Wy) :=
    fun u hu ↦ show f u.val ∈ (Wy : Set Y) by rw [hWy]; exact ⟨u.val, hu, rfl⟩
  suffices hψ : Function.Bijective ψ by
    have : IsIso ψ := (ConcreteCategory.isIso_iff_bijective _).2 hψ
    exact IsIso.of_isIso_comp_left (TopCat.Sheaf.stalkPullbackIso f F x).inv φ
  constructor
  · intro a b hab
    obtain ⟨W₁, h₁, s₁, rfl⟩ := F.presheaf.exists_germ_eq a
    obtain ⟨W₂, h₂, s₂, rfl⟩ := F.presheaf.exists_germ_eq b
    obtain ⟨N, hxN, i₁, i₂, hN⟩ := Q.presheaf.germ_eq x h₁ h₂ _ _
      ((hgerm W₁ h₁ s₁).symm.trans (hab.trans (hgerm W₂ h₂ s₂)))
    obtain ⟨O, hON, hxO, hO, -⟩ := hloc N hxN
    obtain ⟨Wy, hWy, hW''⟩ := himg O hO
    have hxWy : f x ∈ Wy := by rw [← SetLike.mem_coe, hWy]; exact ⟨x, hxO, rfl⟩
    have hWyN (W : Opens Y) (iW : N ⟶ (Opens.map f).obj W) : Wy ≤ W := by
      intro y hy
      rw [← SetLike.mem_coe, hWy] at hy
      obtain ⟨o, ho, rfl⟩ := hy
      exact iW.le (hON ho)
    have hO'N : (Opens.map (X := TopCat.of U) U.inclusion').obj O ≤
        (Opens.map (X := TopCat.of U) U.inclusion').obj N := fun u hu ↦ hON hu
    -- on sections over `Wy`, the unit of `f'` followed by the restriction to `O ∩ U` is the
    -- restriction of the image under the unit of a section over `W`
    have hkey (W : Opens Y) (iW : N ⟶ (Opens.map f).obj W) :
        F.presheaf.map (homOfLE (hWyN W iW)).op ≫
            (TopCat.Sheaf.pullbackPushforwardUnit f' G).app
              (op ((Opens.map (X := TopCat.of V) V.inclusion').obj Wy)) ≫
            P.presheaf.map (homOfLE (hi O Wy hWy)).op =
          (TopCat.Sheaf.pullbackPushforwardUnit f' G).app
              (op ((Opens.map (X := TopCat.of V) V.inclusion').obj W)) ≫
            Q.presheaf.map iW.op ≫ P.presheaf.map (homOfLE hO'N).op := by
      have n := (TopCat.Sheaf.pullbackPushforwardUnit f' G).naturality
        ((Opens.map (X := TopCat.of V) V.inclusion').map (homOfLE (hWyN W iW))).op
      -- the restrictions of `F = (j_V)_* G` and `Q = (j_U)_* P` are those of `G` and `P`, by
      -- definition, and two restrictions of `P` with the same source and target agree
      exact (Category.assoc _ _ _).symm.trans ((n =≫ _).trans ((Category.assoc _ _ _).trans
        (whisker_eq _ ((P.presheaf.map_comp _ _).symm.trans
          ((congrArg P.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
            (P.presheaf.map_comp _ _))))))
    rw [← F.presheaf.germ_res_apply (homOfLE (hWyN W₁ i₁)) (f x) hxWy,
      ← F.presheaf.germ_res_apply (homOfLE (hWyN W₂ i₂)) (f x) hxWy]
    congr 1
    apply TopCat.Sheaf.injective_pullbackPushforwardUnit_app_comp_map G hW''.subset
      (homOfLE (hi O Wy hWy))
    have e₁ := ConcreteCategory.congr_hom (hkey W₁ i₁) s₁
    have e₂ := ConcreteCategory.congr_hom (hkey W₂ i₂) s₂
    rw [ConcreteCategory.comp_apply] at e₁ e₂
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    refine (ConcreteCategory.comp_apply _ _ _).trans
      (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
    refine (ConcreteCategory.comp_apply _ _ _).trans
      (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
    exact congrArg _ hN
  · intro b
    obtain ⟨W₀, hx₀, t, rfl⟩ := Q.presheaf.exists_germ_eq b
    obtain ⟨O, hON, hxO, hO, hO'⟩ := hloc W₀ hx₀
    obtain ⟨Wy, hWy, hW''⟩ := himg O hO
    obtain ⟨s, hs⟩ := (TopCat.Sheaf.bijective_pullbackPushforwardUnit_app_comp_map G hO' hW''
      (homOfLE (hi O Wy hWy))).2
        (P.presheaf.map (homOfLE (fun u hu ↦ hON hu) :
          (Opens.map (X := TopCat.of U) U.inclusion').obj O ⟶
            (Opens.map (X := TopCat.of U) U.inclusion').obj W₀).op t)
    have hxWy : f x ∈ Wy := by rw [← SetLike.mem_coe, hWy]; exact ⟨x, hxO, rfl⟩
    refine ⟨F.presheaf.germ Wy (f x) hxWy s, ?_⟩
    rw [ConcreteCategory.comp_apply] at hs
    -- the restrictions of `Q = (j_U)_* P` are those of `P`, by definition
    exact (hgerm Wy hxWy s).trans (((Q.presheaf.germ_res_apply (homOfLE fun o ho ↦
      show f o ∈ (Wy : Set Y) by rw [hWy]; exact ⟨o, ho, rfl⟩) x hxO _).symm.trans
      (congrArg _ hs)).trans (Q.presheaf.germ_res_apply (homOfLE hON) x hxO t))


end TopologicalSpace.Opens

end
