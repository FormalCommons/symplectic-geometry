/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange.Comp
public import SymplecticGeometry.Topology.Category.TopCat.Opens
public import Mathlib.Topology.IsLocalHomeomorph
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# The base change morphism of the restriction of a map over an open set

For a continuous map `f : X ⟶ Y`, an open `V` of `Y`, its preimage `U = f⁻¹ V`, the restriction
`f⁻¹ V → V` of `f`, and the inclusions of `U` and `V`, the base change morphism
`TopCat.Sheaf.pullbackPushforwardBaseChange` of
`SymplecticGeometry.Topology.Sheaves.BaseChange.Basic` is
`f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`. The two inclusions are inducing, so it is an isomorphism on
the stalks at the points of `U`.

When `f` is a local homeomorphism, the morphism is an isomorphism on the stalks at every point of
`X`, also outside `U`: near any point, `f` is an open embedding on an open set `O`, and on sections
over `O` the morphism is, up to the isomorphisms of
`TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map` for `f` and for `f|_U`, the identity
of the sections of `G` over `f(O) ∩ V`
(`TopCat.Presheaf.isIso_stalkFunctor_map_of_forall_exists_isIso_app`). The same holds for the
square of a subset `W` that is equal to `U` without being that term, such as the interior of a
manifold with corners, with the inclusions `ContinuousMap.subtypeVal` of `V` and `W` and a
restriction `W → V` of `f`
(`IsOpen.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph_of_eq`).

With `f = 𝟙 X`, the preimage of `V` is `V` by definition, so the description of the base change
morphism of the square `𝟙 Y' ≫ i = i ≫ 𝟙 Y` holds for the base change morphism of this case and
for the base change isomorphism of the local homeomorphism `𝟙 X`.
For `f : X ⟶ Y`, `g : Y ⟶ Z` and an open `W` of `Z`, the restriction of `f ≫ g`
over `W` is the composite of the restrictions of `g` over `W` and of `f` over `g⁻¹ W`, so the base
change morphism of `f ≫ g` over `W` is that of `g` over `W` followed by that of `f` over `g⁻¹ W`;
so is the base change isomorphism, for local homeomorphisms `f` and `g`.

## Main declarations

* `TopologicalSpace.Opens.pullbackPushforwardBaseChange`: the base change morphism of the square
  `TopologicalSpace.Opens.ofHomRestrictPreimage_comp_inclusion'`, formed by the restriction of `f`
  over an open `V` and the inclusions of `V` and `f⁻¹ V`.
* `TopologicalSpace.Opens.stalkFunctor_map_pullbackPushforwardBaseChange_app`: at a point `x` of
  `U = f⁻¹ V`, the base change morphism is the identity of the stalk of `G` at `f|_U x`, up to
  the isomorphisms of stalks of pullbacks and pushforwards, and
  `TopologicalSpace.Opens.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app` says that it
  is an isomorphism there.
* In `TopologicalSpace.Opens`,
  `isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph`: for a local
  homeomorphism `f`, the base change morphism is an isomorphism on the stalks at every point of
  `X`.
* `TopologicalSpace.Opens.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph`: hence
  it is an isomorphism of sheaves.
* `TopologicalSpace.Opens.pullbackPushforwardBaseChangeIso`: the resulting natural isomorphism
  `f^* (j_V)_* ≅ (j_U)_* (f|_U)^*` for a local homeomorphism `f`, with the base change morphism
  as its `hom` (`TopologicalSpace.Opens.pullbackPushforwardBaseChangeIso_hom`).
* `TopologicalSpace.Opens.pullbackPushforwardBaseChange_id` and
  `TopologicalSpace.Opens.pullbackPushforwardBaseChangeIso_id`: the case `f = 𝟙 X`.
* `TopologicalSpace.Opens.pullbackPushforwardBaseChange_comp_app`: the base change morphism of a
  composite `f ≫ g`, and
  `TopologicalSpace.Opens.pullbackPushforwardBaseChangeIso_comp_hom_app` for the isomorphism of
  local homeomorphisms.

## References

* [R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3][Hartshorne1977]
* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits Topology

universe u v

namespace TopologicalSpace.Opens

variable {X Y : TopCat.{v}}

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- For a continuous map `f : X ⟶ Y` and an open `V` of `Y`, with `U = f⁻¹ V`, the base change
morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`, natural in the sheaf `G` on `V`, where `j_V` and
`j_U` are the inclusions of `V` and `U` and `f|_U : U → V` is the restriction of `f`. It is
`TopCat.Sheaf.pullbackPushforwardBaseChange` for the square
`TopologicalSpace.Opens.ofHomRestrictPreimage_comp_inclusion'`. -/
noncomputable def pullbackPushforwardBaseChange (f : X ⟶ Y) (V : Opens Y) :
    TopCat.Sheaf.pushforward A V.inclusion' ⋙ TopCat.Sheaf.pullback A f ⟶
      TopCat.Sheaf.pullback A (V.ofHomRestrictPreimage f) ⋙
        TopCat.Sheaf.pushforward A ((Opens.map f).obj V).inclusion' :=
  TopCat.Sheaf.pullbackPushforwardBaseChange A (ofHomRestrictPreimage_comp_inclusion' f V)

theorem pullbackPushforwardBaseChange_def (f : X ⟶ Y) (V : Opens Y) :
    pullbackPushforwardBaseChange A f V =
      TopCat.Sheaf.pullbackPushforwardBaseChange A (ofHomRestrictPreimage_comp_inclusion' f V) :=
  (rfl)

/-- For a continuous map `f : X ⟶ Y`, an open `V` of `Y` with preimage `U = f⁻¹ V`, a sheaf `G`
on `V` and a point `x` of `U`, the base change morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`
acts on the stalks at `x` as the identity of the stalk of `G` at `f|_U x`: through
`TopCat.Sheaf.stalkPullbackIso` for `f` and `TopCat.Presheaf.stalkPushforwardIso` for `j_V` on
the source, and `TopCat.Presheaf.stalkPushforwardIso` for `j_U` and
`TopCat.Sheaf.stalkPullbackIso` for `f|_U` on the target. -/
theorem stalkFunctor_map_pullbackPushforwardBaseChange_app (f : X ⟶ Y) (V : Opens Y)
    (G : (TopCat.of V).Sheaf A) (x : (Opens.map f).obj V) :
    (TopCat.Presheaf.stalkFunctor A x.val).map ((pullbackPushforwardBaseChange A f V).app G).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso (X := TopCat.of ((Opens.map f).obj V))
          ((Opens.map f).obj V).isOpenEmbedding.isInducing
          ((TopCat.Sheaf.pullback A (V.ofHomRestrictPreimage f)).obj G).presheaf
          x).hom ≫
        (TopCat.Sheaf.stalkPullbackIso _ (V.ofHomRestrictPreimage f) G x).inv =
      (TopCat.Sheaf.stalkPullbackIso _ f
          ((TopCat.Sheaf.pushforward (X := TopCat.of V) A V.inclusion').obj G) x.val).inv ≫
        (TopCat.Presheaf.stalkPushforwardIso (X := TopCat.of V) V.isOpenEmbedding.isInducing
          G.presheaf (V.ofHomRestrictPreimage f x)).hom := by
  have e := TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app A
    (ofHomRestrictPreimage_comp_inclusion' f V) G x
  have h₁ := TopCat.Presheaf.stalkPushforwardIso_hom (C := A) (X := TopCat.of ((Opens.map f).obj V))
    ((Opens.map f).obj V).isOpenEmbedding.isInducing
    ((TopCat.Sheaf.pullback A (V.ofHomRestrictPreimage f)).obj G).presheaf x
  have h₂ := TopCat.Presheaf.stalkPushforwardIso_hom (C := A) (X := TopCat.of V)
    V.isOpenEmbedding.isInducing G.presheaf (V.ofHomRestrictPreimage f x)
  refine (whisker_eq _ (eq_whisker h₁ _)).trans (Eq.trans ?_ (whisker_eq _ h₂).symm)
  rw [pullbackPushforwardBaseChange_def]
  -- the two stalks of `(j_V)_* G` are at `f x` and `j_V (f|_U x)`, equal points only by
  -- unfolding, so the identification `stalkSpecializes` between them is the identity by `exact`
  exact e.trans (whisker_eq _ ((eq_whisker (TopCat.Presheaf.stalkSpecializes_refl _ _) _).trans
    (Category.id_comp _)))

/-- `TopologicalSpace.Opens.stalkFunctor_map_pullbackPushforwardBaseChange_app` followed by a
further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle objects of the composites are spelled
-- differently as the targets of the first morphisms and the sources of the second, so the
-- generated form keeps both sides as `(_ ≫ _) ≫ h`.
theorem stalkFunctor_map_pullbackPushforwardBaseChange_app_assoc (f : X ⟶ Y) (V : Opens Y)
    (G : (TopCat.of V).Sheaf A) (x : (Opens.map f).obj V) {Z : A} (h : _ ⟶ Z) :
    (TopCat.Presheaf.stalkFunctor A x.val).map ((pullbackPushforwardBaseChange A f V).app G).hom ≫
        (TopCat.Presheaf.stalkPushforwardIso (X := TopCat.of ((Opens.map f).obj V))
          ((Opens.map f).obj V).isOpenEmbedding.isInducing
          ((TopCat.Sheaf.pullback A (V.ofHomRestrictPreimage f)).obj G).presheaf
          x).hom ≫
        (TopCat.Sheaf.stalkPullbackIso _ (V.ofHomRestrictPreimage f) G x).inv ≫ h =
      (TopCat.Sheaf.stalkPullbackIso _ f
          ((TopCat.Sheaf.pushforward (X := TopCat.of V) A V.inclusion').obj G) x.val).inv ≫
        (TopCat.Presheaf.stalkPushforwardIso (X := TopCat.of V) V.isOpenEmbedding.isInducing
          G.presheaf (V.ofHomRestrictPreimage f x)).hom ≫ h :=
  ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans <|
    (eq_whisker (stalkFunctor_map_pullbackPushforwardBaseChange_app A f V G x) h).trans
      (Category.assoc _ _ _)

/-- For a continuous map `f : X ⟶ Y`, an open `V` of `Y` with preimage `U = f⁻¹ V`, a sheaf `G`
on `V` and a point `x` of `U`, the base change morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`
induces an isomorphism on the stalks at `x`. -/
theorem isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app (f : X ⟶ Y) (V : Opens Y)
    (G : (TopCat.of V).Sheaf A) (x : (Opens.map f).obj V) :
    IsIso ((TopCat.Presheaf.stalkFunctor A x.val).map
      ((pullbackPushforwardBaseChange A f V).app G).hom) :=
  TopCat.Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app A _
    V.isOpenEmbedding.isInducing ((Opens.map f).obj V).isOpenEmbedding.isInducing G x

/-- For a local homeomorphism `f : X ⟶ Y`, an open `V` of `Y` with preimage `U = f⁻¹ V` and a
sheaf `G` on `V`, the base change morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G` induces an
isomorphism on the stalks at every point `x` of `X`, including the points outside `U`.

Every neighbourhood of `x` contains an open set `O ∋ x` on which `f` is an open embedding, so that
`f|_U` is an open embedding on `O ∩ U` with image `f(O) ∩ V`. On sections over `O`, the base
change morphism preceded by the isomorphism `(j_V)_* G (f(O)) ≅ f^* (j_V)_* G (O)` of
`TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map` is that of the same lemma for `f|_U`,
`G (f(O) ∩ V) ≅ (f|_U)^* G (O ∩ U)`; so it is an isomorphism over every such `O`. -/
theorem isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph
    {f : X ⟶ Y} (hf : IsLocalHomeomorph f) (V : Opens Y) (G : (TopCat.of V).Sheaf A) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor A x).map
      ((pullbackPushforwardBaseChange A f V).app G).hom) := by
  set U := (Opens.map f).obj V
  set f' : TopCat.of U ⟶ TopCat.of V := V.ofHomRestrictPreimage f
  set F := (TopCat.Sheaf.pushforward A V.inclusion').obj G
  set P := (TopCat.Sheaf.pullback A f').obj G
  rw [pullbackPushforwardBaseChange_def]
  set α := ((TopCat.Sheaf.pullbackPushforwardBaseChange A
    (ofHomRestrictPreimage_comp_inclusion' f V)).app G).hom
  refine TopCat.Presheaf.isIso_stalkFunctor_map_of_forall_exists_isIso_app _ fun N hxN ↦ ?_
  obtain ⟨e, hxe, he⟩ := hf x
  set O : Opens X := N ⊓ ⟨e.source, e.open_source⟩
  set O' := (Opens.map (X := TopCat.of U) U.inclusion').obj O
  set Wy := hf.isOpenMap.functor.obj O
  set Wy' := (Opens.map (X := TopCat.of V) V.inclusion').obj Wy
  refine ⟨O, inf_le_left, ⟨hxN, hxe⟩, ?_⟩
  have hO : IsOpenEmbedding (f ∘ ((↑) : O → X)) :=
    he ▸ e.isOpenEmbedding_comp O.isOpen.isOpenEmbedding_subtypeVal
      (by rw [Subtype.range_coe]; exact fun y hy ↦ hy.2)
  have hO' : IsOpenEmbedding (f' ∘ ((↑) : O' → TopCat.of U)) := by
    have h := e.isOpenEmbedding_comp (U.isOpenEmbedding.comp O'.isOpen.isOpenEmbedding_subtypeVal)
      (by rintro _ ⟨u, rfl⟩; exact u.property.2)
    rw [← he] at h
    -- `j_V ∘ f|_U` is `f ∘ j_U` by definition (`ofHomRestrictPreimage_comp_inclusion'` is
    -- `rfl`), and the codomains of `f|_U` and of the open `V` agree only by unfolding, so the
    -- composite is not rewritten but given by `exact`
    exact V.isOpenEmbedding.of_comp _ h
  have hW' : (Wy' : Set (TopCat.of V)) = f' '' O' := by
    ext v
    constructor
    · rintro ⟨o, ho, hov⟩
      exact ⟨⟨o, show f o ∈ V from hov ▸ v.property⟩, ho, Subtype.ext hov⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.val, hu, rfl⟩
  have i : O ⟶ (Opens.map f).obj Wy := hf.isOpenMap.adjunction.unit.app O
  have i' : O' ⟶ (Opens.map f').obj Wy' := homOfLE fun u hu ↦ ⟨u.val, hu, rfl⟩
  have hL := TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map F hO rfl i
  -- compared through the identifications of the sections of `(j_V)_* G` over `f(O)` and of
  -- `(j_U)_* P` over `O`
  have key : (((TopCat.Sheaf.pullbackPushforwardUnit f F).app (op Wy) ≫
      ((TopCat.Sheaf.pullback A f).obj F).presheaf.map i.op) ≫ α.app (op O)) ≫
        (TopCat.Sheaf.pushforwardObjObjIso U.inclusion' P O).hom =
      (TopCat.Sheaf.pushforwardObjObjIso V.inclusion' G Wy).hom ≫
        (TopCat.Sheaf.pullbackPushforwardUnit f' G).app (op Wy') ≫ P.presheaf.map i'.op := by
    -- by `refine`: `rw` does not see through the local definitions above
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker (α.naturality i.op)
      _).trans (Category.assoc _ _ _)))).trans ?_
    refine (whisker_eq _ (whisker_eq _
      (TopCat.Sheaf.pushforwardObjObjIso_hom_naturality U.inclusion' P i.op))).trans ?_
    refine
      (TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app_assoc
        A (ofHomRestrictPreimage_comp_inclusion' f V) G Wy _).trans (congrArg (_ ≫ ·) ?_)
    -- two restrictions of `P` with the same source and target agree
    exact whisker_eq _ ((P.presheaf.map_comp _ _).symm.trans
      (congrArg P.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))
  have hR := TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map G hO' hW' i'
  -- `hR` and the identifications, which are isomorphisms, make both sides of `key` isomorphisms
  have hLα : IsIso ((((TopCat.Sheaf.pullbackPushforwardUnit f F).app (op Wy) ≫
      ((TopCat.Sheaf.pullback A f).obj F).presheaf.map i.op) ≫ α.app (op O)) ≫
        (TopCat.Sheaf.pushforwardObjObjIso U.inclusion' P O).hom) := by
    rw [key]
    exact IsIso.comp_isIso' inferInstance hR
  -- the left factor is found from `hLα`, and is an isomorphism by `hL`; instance search misses
  -- `Iso.isIso_hom` on the right factor as it appears in `hLα`, so that factor is given
  exact (isIso_comp_left_iff _ _).1 ((isIso_comp_right_iff _
    (TopCat.Sheaf.pushforwardObjObjIso U.inclusion' P O).hom).1 hLα)

/-- For a local homeomorphism `f : X ⟶ Y`, an open `V` of `Y` with preimage `U = f⁻¹ V` and a
sheaf `G` on `V`, the base change morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G` is an isomorphism
of sheaves on `X`, since it is one on every stalk. -/
theorem isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph {f : X ⟶ Y}
    (hf : IsLocalHomeomorph f) (V : Opens Y) (G : (TopCat.of V).Sheaf A) :
    IsIso ((pullbackPushforwardBaseChange A f V).app G) :=
  have := isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph A hf V G
  TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _

/-- For a local homeomorphism `f : X ⟶ Y` and an open `V` of `Y` with preimage `U = f⁻¹ V`, the
isomorphism `f^* (j_V)_* G ≅ (j_U)_* (f|_U)^* G`, natural in the sheaf `G` on `V`, whose `hom` is
the base change morphism `TopologicalSpace.Opens.pullbackPushforwardBaseChange`. -/
noncomputable def pullbackPushforwardBaseChangeIso {f : X ⟶ Y} (hf : IsLocalHomeomorph f)
    (V : Opens Y) :
    TopCat.Sheaf.pushforward A V.inclusion' ⋙ TopCat.Sheaf.pullback A f ≅
      TopCat.Sheaf.pullback A (V.ofHomRestrictPreimage f) ⋙
        TopCat.Sheaf.pushforward A ((Opens.map f).obj V).inclusion' :=
  have : ∀ G, IsIso ((pullbackPushforwardBaseChange A f V).app G) :=
    isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph A hf V
  have := NatIso.isIso_of_isIso_app (pullbackPushforwardBaseChange A f V)
  asIso (pullbackPushforwardBaseChange A f V)

@[simp]
theorem pullbackPushforwardBaseChangeIso_hom {f : X ⟶ Y} (hf : IsLocalHomeomorph f)
    (V : Opens Y) :
    (pullbackPushforwardBaseChangeIso A hf V).hom = pullbackPushforwardBaseChange A f V :=
  (rfl)

/-- The identity law of the base change morphism of the main case: for `f = 𝟙 X`, an open `V`
of `X` and its preimage `(𝟙 X)⁻¹ V`, which is `V` by definition, the base change morphism is that
of `TopCat.Sheaf.pullbackPushforwardBaseChange_id`, the isomorphism `(𝟙 X)^* ≅ 𝟭` at
`(j_V)_* G` followed by `(j_V)_*` of the inverse of the isomorphism `(𝟙 V)^* ≅ 𝟭` at `G`, for
the isomorphisms `TopCat.Sheaf.pullbackIdIso`. -/
theorem pullbackPushforwardBaseChange_id (V : Opens X) :
    pullbackPushforwardBaseChange A (𝟙 X) V =
      Functor.whiskerLeft (TopCat.Sheaf.pushforward A V.inclusion')
          (TopCat.Sheaf.pullbackIdIso A X).hom ≫
        Functor.whiskerRight (TopCat.Sheaf.pullbackIdIso A (TopCat.of V)).inv
          (TopCat.Sheaf.pushforward A V.inclusion') :=
  -- the restriction `(𝟙 X)⁻¹ V → V` of `𝟙 X` is `𝟙 V`, and `(𝟙 X)⁻¹ V` is `V`, by definition
  TopCat.Sheaf.pullbackPushforwardBaseChange_id A _

/-- The identity law of the base change isomorphism of a local homeomorphism, for `f = 𝟙 X` and
an open `V` of `X`: it is the isomorphism `(𝟙 X)^* ≅ 𝟭` at `(j_V)_* G` followed by `(j_V)_*` of
the inverse of the isomorphism `(𝟙 V)^* ≅ 𝟭` at `G`, for the isomorphisms
`TopCat.Sheaf.pullbackIdIso`. -/
theorem pullbackPushforwardBaseChangeIso_id (hf : IsLocalHomeomorph (𝟙 X)) (V : Opens X) :
    pullbackPushforwardBaseChangeIso A hf V =
      Functor.isoWhiskerLeft (TopCat.Sheaf.pushforward A V.inclusion')
          (TopCat.Sheaf.pullbackIdIso A X) ≪≫
        Functor.isoWhiskerRight (TopCat.Sheaf.pullbackIdIso A (TopCat.of V)).symm
          (TopCat.Sheaf.pushforward A V.inclusion') :=
  Iso.ext (pullbackPushforwardBaseChange_id A V)

variable {Z : TopCat.{v}}

/-- For continuous maps `f : X ⟶ Y` and `g : Y ⟶ Z` and an open `W` of `Z`, with `V = g⁻¹ W` and
`U = f⁻¹ V = (f ≫ g)⁻¹ W`, the base change morphism of `f ≫ g` over `W` at a sheaf `G` on `W` is
that of `g` over `W` pulled back along `f`, followed by that of `f` over `V` at `(g|_V)^* G`,
read through the isomorphisms `g^* ⋙ f^* ≅ (f ≫ g)^*` and `(g|_V)^* ⋙ (f|_U)^* ≅ (f|_U ≫ g|_V)^*`
of `TopCat.Sheaf.pullbackCompIsoOfEq`. The restriction of `f ≫ g` over `W` is the
composite `f|_U ≫ g|_V` of the restrictions by definition. -/
theorem pullbackPushforwardBaseChange_comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (W : Opens Z)
    (G : (TopCat.of W).Sheaf A) :
    (pullbackPushforwardBaseChange A (f ≫ g) W).app G =
      (TopCat.Sheaf.pullbackCompIsoOfEq A (f := f) (g := g) rfl).inv.app
          ((TopCat.Sheaf.pushforward A W.inclusion').obj G) ≫
        (TopCat.Sheaf.pullback A f).map ((pullbackPushforwardBaseChange A g W).app G) ≫
        (pullbackPushforwardBaseChange A f ((Opens.map g).obj W)).app
          ((TopCat.Sheaf.pullback A (W.ofHomRestrictPreimage g)).obj G) ≫
        (TopCat.Sheaf.pushforward A ((Opens.map (f ≫ g)).obj W).inclusion').map
          ((TopCat.Sheaf.pullbackCompIsoOfEq A
            (f := ((Opens.map g).obj W).ofHomRestrictPreimage f)
            (g := W.ofHomRestrictPreimage g) rfl).hom.app G) := by
  rw [pullbackPushforwardBaseChange_def, pullbackPushforwardBaseChange_def,
    pullbackPushforwardBaseChange_def]
  -- the square of `f ≫ g` is the pasting of those of `g` and `f` up to unfolding the restrictions
  exact TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app A
    (ofHomRestrictPreimage_comp_inclusion' f _) (ofHomRestrictPreimage_comp_inclusion' g W) G

/-- For local homeomorphisms `f : X ⟶ Y` and `g : Y ⟶ Z` and an open `W` of `Z`, with
`V = g⁻¹ W` and `U = f⁻¹ V`, the base change isomorphism of `f ≫ g` over `W` at a sheaf `G` on
`W` is that of `g` over `W` pulled back along `f`, followed by that of `f` over `V` at
`(g|_V)^* G`, read through the isomorphisms of `TopCat.Sheaf.pullbackCompIsoOfEq` as in
`TopologicalSpace.Opens.pullbackPushforwardBaseChange_comp_app`. -/
theorem pullbackPushforwardBaseChangeIso_comp_hom_app {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) (W : Opens Z)
    (G : (TopCat.of W).Sheaf A) :
    (pullbackPushforwardBaseChangeIso A (f := f ≫ g) (hg.comp hf) W).hom.app G =
      (TopCat.Sheaf.pullbackCompIsoOfEq A (f := f) (g := g) rfl).inv.app
          ((TopCat.Sheaf.pushforward A W.inclusion').obj G) ≫
        (TopCat.Sheaf.pullback A f).map ((pullbackPushforwardBaseChangeIso A hg W).hom.app G) ≫
        (pullbackPushforwardBaseChangeIso A hf ((Opens.map g).obj W)).hom.app
          ((TopCat.Sheaf.pullback A (W.ofHomRestrictPreimage g)).obj G) ≫
        (TopCat.Sheaf.pushforward A ((Opens.map (f ≫ g)).obj W).inclusion').map
          ((TopCat.Sheaf.pullbackCompIsoOfEq A
            (f := ((Opens.map g).obj W).ofHomRestrictPreimage f)
            (g := W.ofHomRestrictPreimage g) rfl).hom.app G) := by
  simp only [pullbackPushforwardBaseChangeIso_hom]
  exact pullbackPushforwardBaseChange_comp_app A f g W G

end TopologicalSpace.Opens

namespace IsOpen

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X Y : TopCat.{v}}

/-- For a local homeomorphism `f : X ⟶ Y`, an open subset `V` of `Y`, a subset `W` of `X` equal
to the preimage `f⁻¹ V`, and a map `f' : W ⟶ V` with `f' ≫ j_V = j_W ≫ f` (so `f'` is the
restriction of `f`), where `j_V` and `j_W` are the inclusions `ContinuousMap.subtypeVal` of the
subsets, the base change morphism `f^* (j_V)_* G ⟶ (j_W)_* f'^* G` of this square is an
isomorphism. This is
`TopologicalSpace.Opens.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph`
for a subset that is the preimage of `V` only up to an equality, such as the interior of a
manifold with corners. -/
theorem isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph_of_eq {f : X ⟶ Y}
    (hf : IsLocalHomeomorph f) {V : Set Y} (hV : IsOpen V) {W : Set X} (hW : f ⁻¹' V = W)
    {f' : TopCat.of W ⟶ TopCat.of V}
    (h : f' ≫ TopCat.ofHom (ContinuousMap.subtypeVal V) =
      TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ f)
    (G : (TopCat.of V).Sheaf A) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardBaseChange A h).app G) := by
  subst hW
  obtain rfl : f' = Opens.ofHomRestrictPreimage f ⟨V, hV⟩ := by
    ext x
    exact ConcreteCategory.congr_hom h x
  -- for the open set `⟨V, hV⟩`, `Opens.inclusion'` is `ContinuousMap.subtypeVal`, and the spaces
  -- `TopCat.of` of `⟨V, hV⟩` and of its preimage are those of the subsets, by definition
  exact Opens.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph A hf ⟨V, hV⟩ G

end IsOpen

end
