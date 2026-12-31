/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Stalks.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
public import SymplecticGeometry.Topology.Category.TopCat.Opens
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites
public import SymplecticGeometry.Topology.Category.TopCat.IsIso
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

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
When `i` and `i'` are inducing, as the two inclusions of the main case are, these comparison maps
are the isomorphisms `TopCat.Presheaf.stalkPushforwardIso`, so the morphism is an isomorphism on
the stalks at the points `i' x'`; in the main case, at the points of `U`. When moreover `i'` is
surjective, as for a square whose horizontal maps are homeomorphisms, these are all the points of
`X`, so the base change morphism is an isomorphism of sheaves, and gives a natural isomorphism
`f^* i_* ≅ i'_* f'^*`.

At an arbitrary point `x` of `X`, the morphism on stalks is described through the germs of the
stalk of `i_* G` at `f x`: such a germ goes to the germ at `x` of its image under the unit of
`f'`; the description at the points `i' x'` above follows from it. In the main case with `f` a
local homeomorphism, the morphism is an isomorphism on the stalks at every point of `X`, also
outside `U`: near any point, `f` is an open embedding on an open set `O`, and on sections over
`O` the morphism is, up to the isomorphisms of
`TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map` for `f` and for `f|_U`, the identity
of the sections of `G` over `f(O) ∩ V`
(`TopCat.Presheaf.isIso_stalkFunctor_map_of_forall_exists_isIso_app`). The same holds for the
square of a subset `W` that is equal to `U` without being that term, such as the interior of a
manifold with corners, with the inclusions `ContinuousMap.subtypeVal` of `V` and `W` and a
restriction `W → V` of `f`
(`IsOpen.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph_of_eq`).

For the square `𝟙 Y' ≫ i = i ≫ 𝟙 Y`, with identities as the two vertical maps, the base change
morphism `(𝟙 Y)^* i_* G ⟶ i_* (𝟙 Y')^* G` is the isomorphism `(𝟙 Y)^* ≅ 𝟭` at `i_* G` followed
by `i_*` of the inverse of the isomorphism `(𝟙 Y')^* ≅ 𝟭` at `G`, for the isomorphisms
`TopCat.Sheaf.pullbackIdIso`. Both sides are determined by their adjoint
transposes; that of the right side is computed from Mathlib's `CategoryTheory.unit_conjugateEquiv`
and Tau Ceti's `CategoryTheory.Functor.conjugateEquiv_sheafPullbackId'_hom`, and the
identifications of pushforwards along identities compare it with that of the base change
morphism. In the main case with `f = 𝟙 X`, the preimage of `V` is `V` by definition, so the same
description holds for the base change morphism of that case and for the base change isomorphism
of the local homeomorphism `𝟙 X`.

For an isomorphism `H : X ≅ Y` of spaces, such as `TopCat.isoOfHomeo e` for a homeomorphism
`e`, the base change isomorphism of the square `𝟙 X ≫ 𝟙 X = H.hom ≫ H.inv`, composed with the
identifications `(𝟙 X)_* ≅ 𝟭` and `(𝟙 X)^* ≅ 𝟭` (`TopCat.Sheaf.pushforwardId`,
`TopCat.Sheaf.pullbackIdIso`), is a natural isomorphism `H.inv^* ≅ H.hom_*` between the pullback
along the inverse and the pushforward. On stalks it is the identity, by the description of the base
change morphism at the points `i' x'` and the same statement for the two identifications
(`TopCat.Sheaf.stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward`,
`TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app`).
It is the isomorphism that Tau Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` gives for any
adjunction `Opens.map H.hom ⊣ Opens.map H.inv`, such as that of `Opens.mapMapIso H`. Both are
left adjoints of `H.inv_*`, so it is enough that ours carries
the unit of `H.inv^* ⊣ H.inv_*` to that of `H.hom_* ⊣ H.inv_*`, which reduces, on sections, to
two restrictions of the sheaf between the same opens.

For a commutative square `f' ≫ H.hom = H'.hom ≫ f` whose horizontal maps are isomorphisms
`H : Y' ≅ Y` and `H' : X' ≅ X`, the isomorphism `H'.inv^* ≅ H'.hom_*` at `f'^* G` is the
identification `H'.inv^* f'^* ≅ f^* H.inv^*` of the pullbacks along the two sides of the square
`H'.inv ≫ f' = f ≫ H.inv`, followed by `f^*` of the isomorphism for `H` and by the base change
morphism of the square. Both sides are compared on the stalks at the points `H'.hom x'`, where each
factor has a description: all of them come down to the identifications
`TopCat.Presheaf.stalkSpecializes` of the stalks of `G` at equal points.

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
In the main case, for `f : X ⟶ Y`, `g : Y ⟶ Z` and an open `W` of `Z`, the restriction of `f ≫ g`
over `W` is the composite of the restrictions of `g` over `W` and of `f` over `g⁻¹ W`, so the base
change morphism of `f ≫ g` over `W` is that of `g` over `W` followed by that of `f` over `g⁻¹ W`;
so is the base change isomorphism, for local homeomorphisms `f` and `g`.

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
* `pullback_map_pullbackPushforwardAdjunction_unit_app_comp_pullbackPushforwardBaseChange_app`, in
  `TopCat.Sheaf`: the pullback along `f` of the unit of `i`, followed by the base change morphism,
  is the unit of `i'` followed by the pushforward of `TopCat.Sheaf.pullbackCompIsoOfComm`.
* `TopologicalSpace.Opens.pullbackPushforwardBaseChange`: the base change morphism of the square
  `TopologicalSpace.Opens.ofHomRestrictPreimage_comp_inclusion'`, formed by the restriction of `f`
  over an open `V` and the inclusions of `V` and `f⁻¹ V`.
* `TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app`: the base change morphism of
  a commutative square on the stalks at the images `i' x'` of the points of `X'`.
* `TopologicalSpace.Opens.stalkFunctor_map_pullbackPushforwardBaseChange_app`: at a point `x` of
  `U = f⁻¹ V`, the base change morphism is the identity of the stalk of `G` at `f|_U x`, up to
  the isomorphisms of stalks of pullbacks and pushforwards.
* `TopCat.Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app`: when `i` and `i'` are
  inducing, the base change morphism is an isomorphism on the stalks at the points `i' x'`;
  `TopologicalSpace.Opens.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app` is the case
  of the points of `U = f⁻¹ V`.
* `TopCat.Sheaf.isIso_pullbackPushforwardBaseChange_app`: when moreover `i'` is surjective, the
  base change morphism is an isomorphism of sheaves, and
  `TopCat.Sheaf.pullbackPushforwardBaseChangeIso` is the resulting natural isomorphism
  `f^* i_* ≅ i'_* f'^*`, with the base change morphism as its `hom`
  (`TopCat.Sheaf.pullbackPushforwardBaseChangeIso_hom`).
* `TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_pullbackPushforwardBaseChange_app`:
  the base change morphism on germs, at any point of `X`.
* In `TopologicalSpace.Opens`,
  `isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph`: for a local
  homeomorphism `f`, the base change morphism of the main case is an isomorphism on the stalks
  at every point of `X`.
* `TopologicalSpace.Opens.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph`: hence
  it is an isomorphism of sheaves.
* `TopologicalSpace.Opens.pullbackPushforwardBaseChangeIso`: the resulting natural isomorphism
  `f^* (j_V)_* ≅ (j_U)_* (f|_U)^*` for a local homeomorphism `f`, with the base change morphism
  as its `hom` (`TopologicalSpace.Opens.pullbackPushforwardBaseChangeIso_hom`).
* `TopCat.Sheaf.pullbackPushforwardBaseChange_id`: the base change morphism of the square
  `𝟙 Y' ≫ i = i ≫ 𝟙 Y` through the isomorphisms `TopCat.Sheaf.pullbackIdIso`;
  `TopologicalSpace.Opens.pullbackPushforwardBaseChange_id` and
  `TopologicalSpace.Opens.pullbackPushforwardBaseChangeIso_id` are the main case with
  `f = 𝟙 X`.
* `TopCat.Sheaf.pullbackInvIsoPushforwardHom`: for an isomorphism `H : X ≅ Y` of spaces, the
  natural isomorphism `H.inv^* ≅ H.hom_*`, with `TopCat.Sheaf.pullbackInvIsoPushforwardHom_hom_app`
  for its morphism and
  `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app`
  for its action on stalks, and
  `stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp` for its
  action on stalks when followed by the pushforward of a morphism `S : G ⟶ F` and an isomorphism
  `H.hom_* F ≅ G'`, as the stalk map of `S` and `TopCat.Presheaf.stalkIsoOfPushforwardIso`, and
`stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp_of_homeomorph`
  for the same with `TopCat.Sheaf.stalkIsoOfHomeomorph`, for `H = TopCat.isoOfHomeo φ`;
  `TopCat.Sheaf.pullbackInvIsoPushforwardHom_eq_sheafPullbackIso`
  identifies it with Tau Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` for any adjunction
  `Opens.map H.hom ⊣ Opens.map H.inv`, such as that of `Opens.mapMapIso H`.
* `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso`: the base change isomorphism of a
  commutative square whose horizontal maps are isomorphisms `H` and `H'` of spaces, and
  `pullbackPushforwardBaseChangeIsoOfIso_inv_naturality` for the naturality of its inverse.
* `TopCat.Sheaf.pullbackInvIsoPushforwardHom_hom_app_pullback_obj`: for such a square, the
  isomorphism `H'.inv^* ≅ H'.hom_*` at `f'^* G` through that for `H` and the base change morphism
  of the square, and
  `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom` for
  the inverse of the base change isomorphism.
* `TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app`: the base change morphism of two pasted
  commutative squares is the composite of theirs.
* `TopCat.Sheaf.pullbackPushforwardBaseChange_app_of_comp_eq`: the same when the vertical sides
  of the outer square are equal to the composites, not equal to them by definition.
* `TopCat.Sheaf.pullbackPushforwardBaseChange_hcomp_app`: the same for two commutative squares
  pasted side by side, up to the identifications of the pushforwards along composites.
* `TopologicalSpace.Opens.pullbackPushforwardBaseChange_comp_app`: the same for the main case of
  a composite `f ≫ g`, and
  `TopologicalSpace.Opens.pullbackPushforwardBaseChangeIso_comp_hom_app` for the isomorphism of
  local homeomorphisms.
* `TopCat.Sheaf.pullbackPushforwardBaseChange_comp_app_of_comp_eq`: for two pairs of squares
  pasted along their horizontal sides between the same outer maps, whose composites agree, the
  two pasted base change morphisms agree up to the identifications of iterated pullbacks;
  `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_comp_of_comp_eq` states the same
  with the inverse isomorphisms when the horizontal maps are isomorphisms.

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

section IsoSquare

variable (H : Y' ≅ Y) (H' : X' ≅ X)

/-- For a commutative square `f' ≫ H.hom = H'.hom ≫ f` whose horizontal maps are isomorphisms
`H : Y' ≅ Y` and `H' : X' ≅ X` of topological spaces, the isomorphism
`f^* H.hom_* G ≅ H'.hom_* f'^* G`, natural in the sheaf `G` on `Y'`, whose `hom` is the base change
morphism `TopCat.Sheaf.pullbackPushforwardBaseChange`. It is
`TopCat.Sheaf.pullbackPushforwardBaseChangeIso` for this square, whose hypotheses hold because an
isomorphism of topological spaces is a surjective inducing map. -/
noncomputable def pullbackPushforwardBaseChangeIsoOfIso (h : f' ≫ H.hom = H'.hom ≫ f) :
    pushforward A H.hom ⋙ pullback A f ≅ pullback A f' ⋙ pushforward A H'.hom :=
  pullbackPushforwardBaseChangeIso A h (isInducing_of_isIso H.hom) (isInducing_of_isIso H'.hom)
    (ConcreteCategory.bijective_of_isIso H'.hom).2

theorem pullbackPushforwardBaseChangeIsoOfIso_def (h : f' ≫ H.hom = H'.hom ≫ f) :
    pullbackPushforwardBaseChangeIsoOfIso A H H' h =
      pullbackPushforwardBaseChangeIso A h (isInducing_of_isIso H.hom)
        (isInducing_of_isIso H'.hom) (ConcreteCategory.bijective_of_isIso H'.hom).2 :=
  (rfl)

@[simp]
theorem pullbackPushforwardBaseChangeIsoOfIso_hom (h : f' ≫ H.hom = H'.hom ≫ f) :
    (pullbackPushforwardBaseChangeIsoOfIso A H H' h).hom = pullbackPushforwardBaseChange A h := by
  rw [pullbackPushforwardBaseChangeIsoOfIso_def, pullbackPushforwardBaseChangeIso_hom]

/-- The base change morphism of a square whose horizontal maps are isomorphisms, followed by the
inverse of the isomorphism `pullbackPushforwardBaseChangeIsoOfIso` that it is, is the identity. -/
@[reassoc (attr := simp)]
theorem pullbackPushforwardBaseChange_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
    (h : f' ≫ H.hom = H'.hom ≫ f) (G : Y'.Sheaf A) :
    (pullbackPushforwardBaseChange A h).app G ≫
        (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app G = 𝟙 _ := by
  rw [← pullbackPushforwardBaseChangeIsoOfIso_hom A H H' h, Iso.hom_inv_id_app]

/-- Naturality of the inverse base change isomorphism `H'_* f'^* ≅ f^* H_*` of a square whose
horizontal maps are isomorphisms, at a morphism `α : F ⟶ G` of sheaves on `Y'`, with any
morphism `β` equal to `H_*` of `α` in its place on the right. -/
@[reassoc]
theorem pullbackPushforwardBaseChangeIsoOfIso_inv_naturality
    (h : f' ≫ H.hom = H'.hom ≫ f) {F G : Y'.Sheaf A} (α : F ⟶ G)
    {β : (pushforward A H.hom).obj F ⟶ (pushforward A H.hom).obj G}
    (hβ : (pushforward A H.hom).map α = β) :
    (pushforward A H'.hom).map ((pullback A f').map α) ≫
        (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app G =
      (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app F ≫ (pullback A f).map β := by
  subst hβ
  exact (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.naturality α

end IsoSquare

section Iso

variable (H : X ≅ Y)

/-- For an isomorphism `H : X ≅ Y` of topological spaces, that is a homeomorphism (such as
`TopCat.isoOfHomeo e` for `e : X ≃ₜ Y`), the pullback of sheaves along `H.inv : Y ⟶ X` is
naturally isomorphic to the pushforward along `H.hom : X ⟶ Y`. It is the inverse of
`TopCat.Sheaf.pushforwardId`, then the base change isomorphism
`H.inv^* (𝟙 X)_* ≅ H.hom_* (𝟙 X)^*` of the square `𝟙 X ≫ 𝟙 X = H.hom ≫ H.inv`
(`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso`), then `TopCat.Sheaf.pullbackIdIso`. This is
the sheaf version of Mathlib's `TopCat.Presheaf.pullbackInvIsoPushforwardHom`. It equals Tau
Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` for any adjunction
`Opens.map H.hom ⊣ Opens.map H.inv`, such as that of `Opens.mapMapIso H`
(`TopCat.Sheaf.pullbackInvIsoPushforwardHom_eq_sheafPullbackIso`); the construction here is the
one that gives the description on stalks below. -/
noncomputable def pullbackInvIsoPushforwardHom :
    pullback A H.inv ≅ pushforward A H.hom :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (pushforwardId A).symm _ ≪≫
    pullbackPushforwardBaseChangeIsoOfIso A (Iso.refl X) H
      ((Category.comp_id _).trans H.hom_inv_id.symm) ≪≫
    Functor.isoWhiskerRight (pullbackIdIso A X) _ ≪≫ Functor.leftUnitor _

theorem pullbackInvIsoPushforwardHom_def :
    pullbackInvIsoPushforwardHom A H =
      (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (pushforwardId A).symm _ ≪≫
        pullbackPushforwardBaseChangeIsoOfIso A (Iso.refl X) H
          ((Category.comp_id _).trans H.hom_inv_id.symm) ≪≫
        Functor.isoWhiskerRight (pullbackIdIso A X) _ ≪≫ Functor.leftUnitor _ :=
  (rfl)

/-- At a sheaf `F` on `X`, the morphism `H.inv^* F ⟶ H.hom_* F` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` is the pullback along `H.inv` of the inverse of
`TopCat.Sheaf.pushforwardId` at `F`, followed by the base change morphism of the square
`𝟙 X ≫ 𝟙 X = H.hom ≫ H.inv` at `F` and by the pushforward along `H.hom` of
`TopCat.Sheaf.pullbackIdIso` at `F`. -/
theorem pullbackInvIsoPushforwardHom_hom_app (F : X.Sheaf A) :
    (pullbackInvIsoPushforwardHom A H).hom.app F =
      (pullback A H.inv).map ((pushforwardId A).inv.app F) ≫
        (pullbackPushforwardBaseChange A ((Category.comp_id _).trans H.hom_inv_id.symm)).app F ≫
        (pushforward A H.hom).map ((pullbackIdIso A X).hom.app F) := by
  simp only [pullbackInvIsoPushforwardHom_def, Iso.trans_hom, NatTrans.comp_app]
  rw [pullbackPushforwardBaseChangeIsoOfIso_hom]
  simp

/-- The isomorphism `H.inv^* ≅ H.hom_*` of `TopCat.Sheaf.pullbackInvIsoPushforwardHom` is Tau
Ceti's `CategoryTheory.Adjunction.sheafPullbackIso` for any adjunction
`Opens.map H.hom ⊣ Opens.map H.inv` of the categories of opens, such as that of the equivalence
`Opens.mapMapIso H`. -/
theorem pullbackInvIsoPushforwardHom_eq_sheafPullbackIso
    (adj : Opens.map H.hom ⊣ Opens.map H.inv) :
    pullbackInvIsoPushforwardHom A H = adj.sheafPullbackIso A _ _ := by
  let adj₂ : pushforward A H.hom ⊣ pushforward A H.inv := adj.sheafPushforwardContinuous _ _
  rw [Adjunction.sheafPullbackIso_eq_leftAdjointUniq]
  -- both are left adjoints of `H.inv_*`: compare their adjoint transposes
  refine Iso.ext (NatTrans.ext (funext fun F ↦ ?_))
  apply ((pullbackPushforwardAdjunction A H.inv).homEquiv _ _).injective
  refine Eq.trans ?_ (Adjunction.homEquiv_leftAdjointUniq_hom_app
    (pullbackPushforwardAdjunction A H.inv) adj₂ F).symm
  rw [pullbackInvIsoPushforwardHom_hom_app, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  -- `erw`: the target is `((𝟙 X)^* ⋙ H.hom_*).obj F`, not `H.hom_* ((𝟙 X)^* F)`
  erw [homEquiv_pullbackPushforwardBaseChange_app]
  rw [pullbackPushforwardAdjunction_id_unit_app, Functor.map_comp, Category.assoc, Category.assoc,
    pushforwardCompPushforwardIso_hom_naturality_assoc,
    ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id_app]
  -- `erw`: the identity is that of `(𝟭 _).obj F`
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  -- on sections over `U`, both sides are restrictions of `F` between the same opens
  ext ⟨U⟩ : 3
  rw [← cancel_mono ((pushforwardObjObjIso H.inv ((pushforward A H.hom).obj F) U).hom ≫
    (pushforwardObjObjIso H.hom F ((Opens.map H.inv).obj U)).hom)]
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc,
    pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
    pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc]
  -- the object is `(𝟭 _).obj F`, which `rw` does not match with `F`
  refine (pushforwardId_inv_app_hom_app_comp_pushforwardObjObjIso_hom_assoc F U _).trans ?_
  have hu : (adj₂.unit.app F).hom.app (op U) ≫
      (pushforwardObjObjIso H.inv ((pushforward A H.hom).obj F) U).hom ≫
        (pushforwardObjObjIso H.hom F ((Opens.map H.inv).obj U)).hom =
      F.obj.map (adj.op.unit.app (op U)) := by
    simp [adj₂, pushforwardObjObjIso_hom_def]
  rw [hu, ← F.obj.map_comp, ← F.obj.map_comp]
  exact congrArg F.obj.map (Subsingleton.elim _ _)

/-- On stalks, the isomorphism `H.inv^* F ≅ H.hom_* F` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` is the identity: at a point `x` of `X`, read through
`TopCat.Sheaf.stalkPullbackIso` for `H.inv` at `H.hom x` and Mathlib's comparison map
`TopCat.Presheaf.stalkPushforward` for `H.hom` at `x`, its map on the stalks at `H.hom x` is the
identification `TopCat.Presheaf.stalkSpecializes` of the stalks of `F` at the equal points
`H.inv (H.hom x)` and `x`. -/
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app
    (F : X.Sheaf A) (x : X) :
    (stalkPullbackIso _ H.inv F (H.hom x)).hom ≫
        (Presheaf.stalkFunctor A (H.hom x)).map ((pullbackInvIsoPushforwardHom A H).hom.app F).hom ≫
        F.presheaf.stalkPushforward A H.hom x =
      F.presheaf.stalkSpecializes (specializes_of_eq (by simp)) := by
  have h1 := stalkFunctor_map_pullbackPushforwardBaseChange_app A
    ((Category.comp_id _).trans H.hom_inv_id.symm) F x
  have h2 := (Iso.hom_comp_eq_id _).1
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackIdIso_hom_app F x)
  have h3 := Presheaf.stalkPushforward_naturality (C := A) H.hom
    ((pullbackIdIso A X).hom.app F).hom x
  -- the steps go through `whisker_eq`: `rw` and `erw` with these equations give motives that
  -- are not type-correct
  rw [pullbackInvIsoPushforwardHom_hom_app, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp]
  refine (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (Category.assoc _ _ _)))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ h3))).trans ?_
  refine (whisker_eq _ (whisker_eq _ ((whisker_eq _ (whisker_eq _ h2)).trans h1))).trans ?_
  refine (stalkPullbackIso_hom_naturality_assoc H.inv ((pushforwardId A).inv.app F) (H.hom x)
    _).symm.trans ((whisker_eq _ (Iso.hom_inv_id_assoc _ _)).trans ?_)
  refine (Presheaf.stalkSpecializes_stalkFunctor_map_assoc _ _ _).symm.trans ?_
  exact (whisker_eq _ (stalkFunctor_map_pushforwardId_inv_app_comp_stalkPushforward F x)).trans
    (Category.comp_id _)

/-- `stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app` followed by
a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite on the left is
-- spelled differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_assoc
    (F : X.Sheaf A) (x : X) {Z : A} (h : _ ⟶ Z) :
    (stalkPullbackIso _ H.inv F (H.hom x)).hom ≫
        (Presheaf.stalkFunctor A (H.hom x)).map ((pullbackInvIsoPushforwardHom A H).hom.app F).hom ≫
        F.presheaf.stalkPushforward A H.hom x ≫ h =
      F.presheaf.stalkSpecializes (specializes_of_eq (by simp)) ≫ h :=
  ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans <|
    eq_whisker (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app A H
      F x) h

/-- On stalks, the isomorphism `H.inv^* G ≅ H.hom_* G` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom`, followed by the pushforward along `H.hom` of a
morphism `S : G ⟶ F` and by an isomorphism `α : H.hom_* F ≅ G'`, is the stalk map of `S`
followed by the stalk isomorphism of `α`: at a point `y` of `Y`, read through
`TopCat.Sheaf.stalkPullbackIso` for `H.inv` at `y`, its map on the stalks at `y` is the stalk map
of `S` at `H.inv y`, followed by `TopCat.Presheaf.stalkIsoOfPushforwardIso` of `α` at `H.inv y`
and by the identification of the stalks of `G'` at the equal points `H.hom (H.inv y)` and
`y`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp
    {F G : X.Sheaf A} {G' : Y.Sheaf A} (α : (pushforward A H.hom).obj F ≅ G') (S : G ⟶ F)
    (y : Y) :
    (stalkPullbackIso _ H.inv G y).hom ≫
        (Presheaf.stalkFunctor A y).map
          ((pullbackInvIsoPushforwardHom A H).hom.app G ≫ (pushforward A H.hom).map S ≫
            α.hom).hom =
      (Presheaf.stalkFunctor A (H.inv y)).map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso (isInducing_of_isIso H.hom)
          ((forget A Y).mapIso α) (H.inv y)).hom ≫
        eqToHom (congrArg G'.presheaf.stalk (by simp)) := by
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso H.hom).2 y
  -- the passage between the stalks at `x` and at the equal point `H.inv (H.hom x)`, moved past
  -- the stalk maps
  have h3 : ∀ (x' : X) (hx : x = x'),
      G.presheaf.stalkSpecializes (specializes_of_eq hx) ≫
        (Presheaf.stalkFunctor A x).map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso (isInducing_of_isIso H.hom)
          ((forget A Y).mapIso α) x).hom =
      (Presheaf.stalkFunctor A x').map S.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso (isInducing_of_isIso H.hom)
          ((forget A Y).mapIso α) x').hom ≫
        eqToHom (congrArg G'.presheaf.stalk (congrArg H.hom hx.symm)) := by
    rintro _ rfl
    rw [Presheaf.stalkSpecializes_refl, Category.id_comp]
    -- `exact`: the identification of the stalks at `H.hom x` and `H.hom x` is the identity
    exact (whisker_eq _ (Category.comp_id _)).symm
  rw [ObjectProperty.FullSubcategory.comp_hom]
  refine (whisker_eq _ (Functor.map_comp _ _ _)).trans ?_
  rw [stalkFunctor_map_pushforward_map_comp_iso_hom (isInducing_of_isIso H.hom) α S x]
  exact (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_assoc
    A H G x _).trans (h3 _ (by simp))

/-- `stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp` for the
isomorphism `TopCat.isoOfHomeo φ` of a homeomorphism `φ : X ≃ₜ Y`, read through the stalk
isomorphism `TopCat.Sheaf.stalkIsoOfHomeomorph` of `α` at `(TopCat.isoOfHomeo φ).inv y`: that is
the stalk map of `S` at that point, followed by `stalkIsoOfHomeomorph` and by the identification of
the stalks of `G'` at the equal points `φ ((TopCat.isoOfHomeo φ).inv y)` and `y`. -/
@[reassoc]
theorem
stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp_of_homeomorph
    (φ : X ≃ₜ Y) {F G : X.Sheaf A} {G' : Y.Sheaf A}
    (α : (pushforward A (isoOfHomeo φ).hom).obj F ≅ G') (S : G ⟶ F) (y : Y) :
    (stalkPullbackIso _ (isoOfHomeo φ).inv G y).hom ≫
        (Presheaf.stalkFunctor A y).map
          ((pullbackInvIsoPushforwardHom A (isoOfHomeo φ)).hom.app G ≫
            (pushforward A (isoOfHomeo φ).hom).map S ≫ α.hom).hom =
      (Presheaf.stalkFunctor A ((isoOfHomeo φ).inv y)).map S.hom ≫
        (stalkIsoOfHomeomorph φ α ((isoOfHomeo φ).inv y)).hom ≫
        eqToHom (congrArg G'.presheaf.stalk (by simp)) :=
  (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp A
    (isoOfHomeo φ) α S y).trans (whisker_eq _
      ((eq_whisker (stalkIsoOfHomeomorph_hom_comp_eqToHom φ α _ (by simp)).symm _).trans
        ((Category.assoc _ _ _).trans (whisker_eq _ (eqToHom_trans _ _)))))

end Iso

section IsoSquare

variable (H : Y' ≅ Y) (H' : X' ≅ X)

/-- For a commutative square `f' ≫ H.hom = H'.hom ≫ f` whose horizontal maps are isomorphisms
`H : Y' ≅ Y` and `H' : X' ≅ X` of topological spaces, and a sheaf `G` on `Y'`, the isomorphism
`H'.inv^* f'^* G ≅ H'.hom_* f'^* G` of `TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `H'` is
the identification `H'.inv^* f'^* G ≅ (f ≫ H.inv)^* G ≅ f^* H.inv^* G` of
`TopCat.Sheaf.pullbackCompIsoOfEq` for `H'.inv ≫ f' = f ≫ H.inv`, followed by the pullback along
`f` of the isomorphism `H.inv^* G ≅ H.hom_* G` of `TopCat.Sheaf.pullbackInvIsoPushforwardHom` for
`H`, and by the base change morphism `f^* H.hom_* G ⟶ H'.hom_* f'^* G` of the square. -/
theorem pullbackInvIsoPushforwardHom_hom_app_pullback_obj (h : f' ≫ H.hom = H'.hom ≫ f)
    (G : Y'.Sheaf A) :
    (pullbackInvIsoPushforwardHom A H').hom.app ((pullback A f').obj G) =
      (pullbackCompIsoOfEq A (f := H'.inv) (g := f') (h := f ≫ H.inv)
          (CommSq.mk h.symm).horiz_inv.w).hom.app G ≫
        (pullbackCompIsoOfEq A (f := f) (g := H.inv) rfl).inv.app G ≫
        (pullback A f).map ((pullbackInvIsoPushforwardHom A H).hom.app G) ≫
        (pullbackPushforwardBaseChange A h).app G := by
  -- compare the maps on the stalks at `H'.hom x'`, read through `stalkPullbackIso` for `H'.inv`
  -- and `f'` and through the comparison map `stalkPushforward` for `H'.hom`
  refine hom_ext_pushforward_of_stalkFunctor_map fun x' ↦ ?_
  rw [← cancel_epi (stalkPullbackIso _ H'.inv ((pullback A f').obj G) (H'.hom x')).hom]
  apply (cancel_mono ((Presheaf.stalkPushforwardIso (isInducing_of_isIso H'.hom)
    ((pullback A f').obj G).presheaf x').hom ≫ (stalkPullbackIso _ f' G x').inv)).1
  rw [Presheaf.stalkPushforwardIso_hom]
  -- the stalks of the sheaf pushforwards are those of the presheaf pushforwards only by
  -- unfolding, so the steps that compose with `stalkPushforward` are applied by `refine`
  refine ((Category.assoc _ _ _).trans
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_assoc A H'
      ((pullback A f').obj G) x' _)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  refine Eq.trans ?_ (whisker_eq _ (Category.assoc _ _ _)).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _)))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (stalkFunctor_map_pullbackPushforwardBaseChange_app A h G x'))))).symm
  rw [stalkPullbackIso_inv_naturality_assoc]
  -- move the map of `pullbackInvIsoPushforwardHom A H` from the stalk at `f (H'.hom x')` to that
  -- at the equal point `H.hom (f' x')`, where its description on stalks applies
  have e₁ := Presheaf.stalkSpecializes_stalkFunctor_map
    ((pullbackInvIsoPushforwardHom A H).hom.app G).hom
    (specializes_of_eq (by rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply]) :
      H.hom (f' x') ⤳ f (H'.hom x'))
  have e₂ := (Iso.eq_inv_comp _).2
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app A H G (f' x'))
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    ((Category.assoc _ _ _).symm.trans ((eq_whisker e₁.symm _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ e₂)))))))).symm
  rw [stalkSpecializes_comp_stalkPullbackIso_inv]
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (stalkSpecializes_comp_stalkPullbackIso_inv_assoc H.inv G _ _))))).symm
  have e₃ := stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv
    H'.inv f' f H.inv (CommSq.mk h.symm).horiz_inv.w rfl G (H'.hom x')
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc] at e₃
  -- what is left are identifications of stalks of `G` at equal points
  simp only [reassoc_of% e₃, Iso.hom_inv_id_assoc, Presheaf.stalkSpecializes_comp]
  rw [Presheaf.eqToHom_congrArg_stalk _
    (ConcreteCategory.congr_hom (CommSq.mk h.symm).horiz_inv.w (H'.hom x')),
    Presheaf.stalkSpecializes_comp]

/-- For a commutative square `f' ≫ H.hom = H'.hom ≫ f` whose horizontal maps are isomorphisms
`H : Y' ≅ Y` and `H' : X' ≅ X` of topological spaces, and a sheaf `G` on `Y'`, the inverse
`H'.hom_* f'^* G ⟶ f^* H.hom_* G` of the base change isomorphism of the square is the inverse of
the isomorphism `H'.inv^* f'^* G ≅ H'.hom_* f'^* G` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `H'`, followed by the identification
`H'.inv^* f'^* G ≅ (f ≫ H.inv)^* G ≅ f^* H.inv^* G` of `TopCat.Sheaf.pullbackCompIsoOfEq` and by
the pullback along `f` of the isomorphism `H.inv^* G ≅ H.hom_* G` of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `H`. -/
theorem pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom
    (h : f' ≫ H.hom = H'.hom ≫ f) (G : Y'.Sheaf A) :
    (pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app G =
      (pullbackInvIsoPushforwardHom A H').inv.app ((pullback A f').obj G) ≫
        (pullbackCompIsoOfEq A (f := H'.inv) (g := f') (h := f ≫ H.inv)
          (CommSq.mk h.symm).horiz_inv.w).hom.app G ≫
        (pullbackCompIsoOfEq A (f := f) (g := H.inv) rfl).inv.app G ≫
        (pullback A f).map ((pullbackInvIsoPushforwardHom A H).hom.app G) := by
  rw [← cancel_mono ((pullbackPushforwardBaseChangeIsoOfIso A H H' h).hom.app G),
    Iso.inv_hom_id_app, pullbackPushforwardBaseChangeIsoOfIso_hom, Category.assoc, Category.assoc,
    Category.assoc, ← pullbackInvIsoPushforwardHom_hom_app_pullback_obj, Iso.inv_hom_id_app]
  -- the two identities are those of one object, written once with the composite functor
  -- `pullback A f' ⋙ pushforward A H'.hom`; `rw [Functor.comp_obj]` gives a motive that is not
  -- type correct
  rfl

end IsoSquare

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
  have hn := (pushforwardCompIsoOfEq A hi).inv.naturality
    ((pullbackPushforwardAdjunction A f₁).unit.app G)
  simp only [Functor.comp_map] at hn
  -- `erw`: `hn` is stated at `(𝟭 _).obj G` and at the objects of composite functors
  erw [← reassoc_of% hn]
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
