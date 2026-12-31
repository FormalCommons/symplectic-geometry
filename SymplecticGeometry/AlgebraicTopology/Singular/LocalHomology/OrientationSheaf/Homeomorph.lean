/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk
public import SymplecticGeometry.Topology.Category.TopCat.Homeomorph
public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Stalks.Basic
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Homeomorph.Action
import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
import SymplecticGeometry.Topology.Homeomorph.IsHomeomorph
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# Transport of orientation sheaves along homeomorphisms

Let `M` and `N` be Hausdorff spaces charted with corners on the same finite-dimensional real
normed space `E`, with models `I` and `I'`, and let `f : M → N` be a homeomorphism.
`SymplecticGeometry.orientationSheafPushforwardIsoOfIsHomeomorph` identifies the pushforward
along `f` of `orientationSheaf k M I` with `orientationSheaf k N I'`, with its definition lemma
`orientationSheafPushforwardIsoOfIsHomeomorph_def`.

A homeomorphism between spaces charted with corners on spaces of the same finite dimension maps
the interior onto the interior, even for two different models
(`IsLocalHomeomorph.mem_modelWithCorners_interior_iff`). So `f` restricts to a homeomorphism
`M° → N°`, `Homeomorph.restrictModelWithCornersInterior`; for a single model this is Tau Ceti's
`Homeomorph.restrictInterior`. Both orientation sheaves are pushforwards from the interiors
(`SymplecticGeometry.orientationSheaf_def`), and the restriction commutes with the inclusions of
the interiors. So the pushforward along `f` of `orientationSheaf k M I` is the pushforward along
`N° → N` of the pushforward along `M° → N°` of the sheaf of the orientation K-sheaf of `M°` (by Tau
Ceti's `TopCat.Sheaf.pushforward_obj_of_eq_comp`), and
`orientationSheafPushforwardIso` for the restriction identifies that with the sheaf of the
orientation K-sheaf of `N°`.

`orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp` and
`orientationSheafPushforwardIsoOfIsHomeomorph_hom_id` say that the transport respects composition
and the identity. The first is stated for a homeomorphism `a` with
`TopCat.ofHom f ≫ TopCat.ofHom g = TopCat.ofHom a`, with the pushforward along `a` identified with
the iterated one by `TopCat.Sheaf.pushforwardCompIsoOfEq`. They follow from
`orientationSheafPushforwardIso_hom_comp` and `orientationSheafPushforwardIso_hom_id`, through
`orientationSheafPushforwardIso_congr`.

At each point `x` of `M`, the transport induces an isomorphism
`SymplecticGeometry.orientationSheafStalkIsoOfIsHomeomorph` from the stalk at `x` of the
orientation sheaf of `M` to the stalk at `f x` of the orientation sheaf of `N`. It is the
library's `TopCat.Presheaf.stalkIsoOfPushforwardIso` for the transport, which reads the stalk
at `x` as the stalk at `f x` of the pushforward along `f` (`f` is inducing) and applies the
transport there. Its germ lemma `germ_orientationSheafStalkIsoOfIsHomeomorph_hom` and its laws
`orientationSheafStalkIsoOfIsHomeomorph_hom_id` and
`orientationSheafStalkIsoOfIsHomeomorph_hom_comp` follow from the general ones for
`TopCat.Presheaf.stalkIsoOfPushforwardIso` (for composition, from its form for sheaves
`TopCat.Sheaf.stalkIsoOfPushforwardIso_hom_comp_of_eq`) and from the identity and composition laws
of the transport. For a morphism of sheaves `S` into the orientation sheaf of `M`, the stalk map at
`f x` of `f_* S` followed by the transport is the comparison map
`TopCat.Presheaf.stalkPushforward`, then the stalk map of `S` at `x` and the stalk isomorphism
(`stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom`, the
case of `TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom`). The same holds for a
pushforward along `f ≫ j`, `j : N → Z` continuous, read through `TopCat.Sheaf.pushforwardComp` and
the comparison map of `j`
(`stalkFunctor_map_pushforward_comp_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom`, the
case of `TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom`).

For a homeomorphism `φ : M ≃ₜ N`, `SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph`
is the transport along `φ` with its source written as the pushforward along
`(TopCat.isoOfHomeo φ).hom`, the target of `TopCat.Sheaf.pullbackInvIsoPushforwardHom` for
`TopCat.isoOfHomeo φ`; so the two compose without unfolding, and `@[reassoc]` applies to their
composite. `SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph` is its stalk isomorphism
`TopCat.Sheaf.stalkIsoOfHomeomorph`, which lands in the stalk at `φ x`, with its germ lemma
`germ_orientationSheafStalkIsoOfHomeomorph_hom`. They agree with the transports of `φ` as a
continuous map (`orientationSheafPushforwardIsoOfHomeomorph_def`,
`orientationSheafStalkIsoOfHomeomorph_eq_orientationSheafStalkIsoOfIsHomeomorph`); with the
identification `TopCat.Sheaf.pushforwardEq` of the pushforwards along `(TopCat.isoOfHomeo φ).hom`
and `TopCat.ofHom φ.toContinuousMap` in front, the first holds without unfolding
(`orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp`), and on germs
the inverses agree (`orientationSheafPushforwardIsoOfHomeomorph_inv_hom_app_comp_germ`). For
`f : M ≃ₜ N` and `g : N ≃ₜ P`, the transport along `f.trans g` is the pushforward along `g` of the
transport along `f` followed by the transport along `g`, once the pushforward along `f.trans g` is
identified with the iterated one by `TopCat.Sheaf.pushforwardCompIsoOfEq`
(`orientationSheafPushforwardIsoOfHomeomorph_hom_trans`, from
`orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp`). Along equal homeomorphisms, the
transports differ on sections over `V` by the identification `TopCat.Sheaf.pushforwardEq` of the
two pushforwards (`orientationSheafPushforwardIsoOfHomeomorph_hom_app_congr`).
The identification
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` of the pullback along `φ⁻¹` with the pushforward
along `φ`, followed by the transport, acts on the stalk at `y`, read through
`TopCat.Sheaf.stalkPullbackIso`, as the stalk isomorphism at `φ⁻¹ y` followed by the
identification of the stalks at `φ (φ⁻¹ y) = y`
(`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorph`, a case of
`stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp_of_homeomorph`
in `TopCat.Sheaf`).
The stalk maps of pushforwards along `φ`, and along `φ` followed by a continuous map, are read
as for continuous maps, at the point `(TopCat.isoOfHomeo φ).hom x` and followed by the
identification of the stalks there and at `φ x`
(`stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`,
`stalkFunctor_map_pushforward_comp_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`,
both from the general lemmas of `TopCat.Sheaf`).

For a homeomorphism `f : M → M` fixing `x`, the stalk isomorphism followed by the identification
of the stalks at `f x = x` is an endomorphism of the stalk at `x`,
`SymplecticGeometry.orientationSheafStalkEndOfIsHomeomorph`. It is the identity for the identity
of `M` (`orientationSheafStalkEndOfIsHomeomorph_id`), and for `f` and `g` fixing `x`, that of
`g ∘ f` is that of `f` followed by that of `g` (`orientationSheafStalkEndOfIsHomeomorph_comp`).

At a point `x` of the interior `M°`,
`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom` reads the
stalk isomorphism through `orientationSheafInteriorStalkIso` at `x` and at the image of `x` in
`N°`: it is the map `Hₙ(M°, M° ∖ {x}) → Hₙ(N°, N° ∖ {f x})` that the restriction `M° → N°` of `f`
induces, `n = dim E`. On a germ over `f⁻¹ V` both sides are components on `{x}` of sections,
and `orientationSheafPushforwardIso_hom_app_kRestrict` for the restriction `M° → N°` compares
them. Read further in `Hₙ(M, M ∖ {x})` and `Hₙ(N, N ∖ {f x})` through
`orientationSheafStalkIsoOfMemInterior`, the transport sends the germ at `x` of a section to that of
its image at `f x` by the map of local homology of `f`
(`orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_germ_comp_localHomologyMap`), and so the
stalk isomorphism is that map of local homology
(`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom`).
For `φ : M ≃ₜ N`, the first of these readings holds for `orientationSheafStalkIsoOfHomeomorph`
with the restriction `Homeomorph.restrictModelWithCornersInterior` of `φ` itself
(`orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom`). In the
other direction, the germ at `φ x` of a section over `V` is then the germ at `x` of the section
that the inverse of the transport gives over `φ⁻¹ V`, followed by that map
(`germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp`).

For a homeomorphism `f : M → M` fixing a point `x` of `M°`, the stalk endomorphism
`orientationSheafStalkEndOfIsHomeomorph` at `x` is carried by `orientationSheafInteriorStalkIso`
to the map of `Hₙ(M°, M° ∖ {x})` induced by the restriction of `f`
(`orientationSheafStalkEndOfIsHomeomorph_comp_orientationSheafInteriorStalkIso_hom`); so one is
multiplication by an integer exactly when the other is
(`orientationSheafStalkEndOfIsHomeomorph_eq_zsmul_iff`).

For a homeomorphism `φ : M ≃ₜ M` fixing `x`,
`SymplecticGeometry.orientationSheafStalkEndOfHomeomorph` is the same endomorphism built from
`orientationSheafStalkIsoOfHomeomorph`, so that callers with a `Homeomorph` need not pass
`φ.isHomeomorph`; it agrees with the endomorphism of `φ` as a continuous map
(`orientationSheafStalkEndOfHomeomorph_eq_orientationSheafStalkEndOfIsHomeomorph`). It has the same
laws for `Homeomorph.refl` and `Homeomorph.trans`, and the same reading at a point of `M°`
through the restriction `Homeomorph.restrictModelWithCornersInterior` of `φ`
(`orientationSheafStalkEndOfHomeomorph_comp_orientationSheafInteriorStalkIso_hom`,
`orientationSheafStalkEndOfHomeomorph_eq_zsmul_iff`).

For manifolds without boundary for models `I` and `I'`, also charted on `E` itself, every
point is interior, and the identification `orientationSheafStalkLocalHomologyIso` of the stalks
with local homology `Hₙ(M, M ∖ {x}; k)`, `n = dim E`, agrees with
`orientationSheafStalkIsoOfMemInterior`
(`orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso`). So the lemma
above for interior points reads the stalk isomorphism at `x` as the map
`Hₙ(M, M ∖ {x}) → Hₙ(N, N ∖ {f x})` of `f`
(`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkLocalHomologyIso_hom`,
and `orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkLocalHomologyIso_hom` for
`φ : M ≃ₜ N`, at the point `φ x`). For `M = N` and a point fixed by `φ`, the stalk endomorphism
of `φ` is read in the same way as the endomorphism of `Hₙ(M, M ∖ {x})` that `φ` induces
(`orientationSheafStalkEndOfHomeomorph_comp_orientationSheafStalkLocalHomologyIso_hom`).

For such manifolds, the transport `orientationSheafPushforwardIsoOfIsHomeomorph` of the
orientation sheaves and the transport `orientationSheafPushforwardIso` of the sheaves of the
orientation K-sheaves commute with `orientationSheafIsoOfBoundarylessManifold`
(`orientationSheafIsoOfBoundarylessManifold_naturality`): both sides are
`orientationSheafPushforwardIso` for the composite `M° → N`, by
`orientationSheafPushforwardIso_hom_comp` applied to `M° → N° → N` and to `M° → M → N`. So, with
the sections read in the orientation K-sheaves `K ↦ Hₙ(M, M ∖ K; k)`, the transport sends the
component at a compact `L ⊇ f⁻¹(K)` to the component at `K` by the map of local homology of `f`
(`orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_kRestrict`, from
`orientationSheafPushforwardIso_hom_app_kRestrict`, and
`orientationSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict` for `φ : M ≃ₜ N`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Manifold Module

universe w

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') [ChartedSpace H' N]

namespace SymplecticGeometry

variable [T2Space M] [T2Space N]

variable [FiniteDimensional ℝ E]

/-- For a homeomorphism `f : M → N`, the pushforward along `f` of the orientation sheaf of `M` is
isomorphic to the orientation sheaf of `N`, through `orientationSheafPushforwardIso` for the
homeomorphism `M° → N°` that `f` restricts to. -/
def orientationSheafPushforwardIsoOfIsHomeomorph (f : C(M, N)) (hf : IsHomeomorph f) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom f)).obj (orientationSheaf k M I) ≅
      orientationSheaf k N I' :=
  haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
  haveI := ChartedSpace.locallyCompactSpace E (I'.interior N)
  (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).mapIso
      (eqToIso (orientationSheaf_def k M I)) ≪≫
    eqToIso ((TopCat.Sheaf.pushforward_obj_of_eq_comp rfl _).symm.trans
      (TopCat.Sheaf.pushforward_obj_of_eq_comp (by ext; simp) _
        (f := TopCat.ofHom
          ((hf.homeomorph f).restrictModelWithCornersInterior I I' rfl).toContinuousMap)
        (g := TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N))))) ≪≫
    (TopCat.Sheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)))).mapIso
      (orientationSheafPushforwardIso k (E := E)
        ((hf.homeomorph f).restrictModelWithCornersInterior I I' rfl).toContinuousMap
        -- not `Homeomorph.isHomeomorph _`: its type mentions `⇑h` and not `⇑h.toContinuousMap`,
        -- and the `rw`s with `orientationSheafPushforwardIso_congr` below then fail to unify
        (by rw [Homeomorph.coe_toContinuousMap]; exact Homeomorph.isHomeomorph _)) ≪≫
    eqToIso (orientationSheaf_def k N I').symm

/-- The isomorphism `orientationSheafPushforwardIsoOfIsHomeomorph` writes both orientation sheaves
as pushforwards from the interiors, and applies the pushforward along `N° → N` of
`orientationSheafPushforwardIso` for the restriction `M° → N°` of `f`. -/
theorem orientationSheafPushforwardIsoOfIsHomeomorph_def (f : C(M, N)) (hf : IsHomeomorph f) :
    orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      haveI := ChartedSpace.locallyCompactSpace E (I'.interior N)
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).mapIso
          (eqToIso (orientationSheaf_def k M I)) ≪≫
        eqToIso ((TopCat.Sheaf.pushforward_obj_of_eq_comp rfl _).symm.trans
          (TopCat.Sheaf.pushforward_obj_of_eq_comp (by ext; simp) _
            (f := TopCat.ofHom
              ((hf.homeomorph f).restrictModelWithCornersInterior I I' rfl).toContinuousMap)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N))))) ≪≫
        (TopCat.Sheaf.pushforward _
            (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)))).mapIso
          (orientationSheafPushforwardIso k (E := E)
            ((hf.homeomorph f).restrictModelWithCornersInterior I I' rfl).toContinuousMap
            (by rw [Homeomorph.coe_toContinuousMap]; exact Homeomorph.isHomeomorph _)) ≪≫
        eqToIso (orientationSheaf_def k N I').symm :=
  (rfl)

/-- **The transport respects composition.** For homeomorphisms `f : M → N`, `g : N → P` and
`a : M → P` with `a = g ∘ f`, the isomorphism for `a` is the identification
`TopCat.Sheaf.pushforwardCompIsoOfEq` of the pushforward along `a` with the pushforward along `f`
followed by the one along `g`, then the pushforward along `g` of the isomorphism for `f`, then the
isomorphism for `g`. -/
@[reassoc]
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp {P : Type w}
    [TopologicalSpace P] [T2Space P] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E H'') [ChartedSpace H'' P] (f : C(M, N)) (hf : IsHomeomorph f)
    (g : C(N, P)) (hg : IsHomeomorph g) (a : C(M, P)) (ha : IsHomeomorph a)
    (e : TopCat.ofHom f ≫ TopCat.ofHom g = TopCat.ofHom a) :
    (orientationSheafPushforwardIsoOfIsHomeomorph k I I'' a ha).hom =
      (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k) e).inv.app (orientationSheaf k M I) ≫
        (TopCat.Sheaf.pushforward _ (TopCat.ofHom g)).map
          (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom ≫
        (orientationSheafPushforwardIsoOfIsHomeomorph k I' I'' g hg).hom := by
  obtain rfl : a = g.comp f := congrArg TopCat.Hom.hom e.symm
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  have := ChartedSpace.locallyCompactSpace E (I'.interior N)
  have := ChartedSpace.locallyCompactSpace E (I''.interior P)
  -- the restrictions of `f` and `g` to the interiors
  let f' : I.interior M ≃ₜ I'.interior N :=
    (hf.homeomorph f).restrictModelWithCornersInterior I I' rfl
  let g' : I'.interior N ≃ₜ I''.interior P :=
    (hg.homeomorph g).restrictModelWithCornersInterior I' I'' rfl
  have hf' : IsHomeomorph f'.toContinuousMap := f'.isHomeomorph
  have hg' : IsHomeomorph g'.toContinuousMap := g'.isHomeomorph
  -- the pushforward along `N° → N` followed by the one along `g` is the pushforward along the
  -- restriction `N° → P°` followed by the one along `P° → P`
  have hF : TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N))) ⋙
          TopCat.Sheaf.pushforward _ (TopCat.ofHom g) =
      TopCat.Sheaf.pushforward _ (TopCat.ofHom g'.toContinuousMap) ⋙
        TopCat.Sheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal (I''.interior P))) := by
    -- `exact`: the pushforward along a composite is the composite of the pushforwards
    exact congrArg (TopCat.Sheaf.pushforward (ModuleCat.{w} k))
      (show TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)) ≫ TopCat.ofHom g =
        TopCat.ofHom g'.toContinuousMap ≫ TopCat.ofHom (ContinuousMap.subtypeVal (I''.interior P))
        by ext; simp [g'])
  have key := Functor.congr_hom hF
    (orientationSheafPushforwardIso k (E := E) f'.toContinuousMap hf').hom
  simp only [Functor.comp_map] at key
  rw [orientationSheafPushforwardIsoOfIsHomeomorph_def,
    orientationSheafPushforwardIsoOfIsHomeomorph_def,
    orientationSheafPushforwardIsoOfIsHomeomorph_def,
    orientationSheafPushforwardIso_congr k (E := E)
      (g :=g'.toContinuousMap.comp f'.toContinuousMap) ?_ _ (hg'.comp hf')]
  swap
  · ext; simp [f', g']
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc, TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app]
  rw [orientationSheafPushforwardIso_hom_comp k _ hf' _ hg'
      (g'.toContinuousMap.comp f'.toContinuousMap) (hg'.comp hf') rfl, key,
    TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app]
  -- `erw`: the source of the composite is a pushforward along a composite of restrictions, which
  -- is the iterated pushforward only by definition
  erw [Functor.map_comp]
  simp only [TopCat.ofHom_comp, Category.assoc, Functor.comp_obj, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  -- the two sides differ only in the proofs of the equalities in `eqToHom`
  rfl

/-- **The transport respects the identity.** The isomorphism for the identity of `M` is the
identity. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_id
    (hid : IsHomeomorph (ContinuousMap.id M)) :
    (orientationSheafPushforwardIsoOfIsHomeomorph k I I (ContinuousMap.id M) hid).hom = 𝟙 _ := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  rw [orientationSheafPushforwardIsoOfIsHomeomorph_def,
    orientationSheafPushforwardIso_congr k (E := E) (g := ContinuousMap.id _) ?_ _
      IsHomeomorph.id]
  swap
  · ext; simp
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc]
  -- `erw`: the pushforward along `𝟙` is the sheaf itself only by definition, so the identities
  -- and the `eqToHom`s below are between objects that agree only up to unfolding
  erw [orientationSheafPushforwardIso_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    eqToHom_trans, eqToHom_refl]

/-- **The transport commutes with a change of models.** For equal models `I₁ = I₂` of `M` and
`I₁' = I₂'` of `N`, the transport along `f` for the models `I₁`, `I₁'`, followed over `V` by the
identification of the orientation sheaves of `N` for `I₁'` and `I₂'`, is the identification of
those of `M` for `I₁` and `I₂` over `f⁻¹ V`, followed by the transport for `I₂`, `I₂'`. -/
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_comp_eqToHom_hom_app
    {I₁ I₂ : ModelWithCorners ℝ E H} (hI : I₁ = I₂) {I₁' I₂' : ModelWithCorners ℝ E H'}
    (hI' : I₁' = I₂') (f : C(M, N)) (hf : IsHomeomorph f) (V : Opens N) :
    (orientationSheafPushforwardIsoOfIsHomeomorph k I₁ I₁' f hf).hom.hom.app (Opposite.op V) ≫
        (eqToHom (congrArg (fun I₀ ↦ orientationSheaf k N I₀) hI')).hom.app (Opposite.op V) =
      (eqToHom (congrArg (fun I₀ ↦ orientationSheaf k M I₀) hI)).hom.app
          (Opposite.op ((Opens.map (TopCat.ofHom f)).obj V)) ≫
        (orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂' f hf).hom.hom.app
          (Opposite.op V) := by
  subst hI hI'
  simp

/-- `orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_comp_eqToHom_hom_app`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_comp_eqToHom_hom_app_assoc
    {I₁ I₂ : ModelWithCorners ℝ E H} (hI : I₁ = I₂) {I₁' I₂' : ModelWithCorners ℝ E H'}
    (hI' : I₁' = I₂') (f : C(M, N)) (hf : IsHomeomorph f) (V : Opens N)
    {Z : ModuleCat.{w} k} (h : (orientationSheaf k N I₂').presheaf.obj (Opposite.op V) ⟶ Z) :
    (orientationSheafPushforwardIsoOfIsHomeomorph k I₁ I₁' f hf).hom.hom.app (Opposite.op V) ≫
        (eqToHom (congrArg (fun I₀ ↦ orientationSheaf k N I₀) hI')).hom.app (Opposite.op V) ≫ h =
      (eqToHom (congrArg (fun I₀ ↦ orientationSheaf k M I₀) hI)).hom.app
          (Opposite.op ((Opens.map (TopCat.ofHom f)).obj V)) ≫
        (orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂' f hf).hom.hom.app
          (Opposite.op V) ≫ h :=
  ((reassoc_of% orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_comp_eqToHom_hom_app
    k hI hI' f hf V) h).trans
    (Category.assoc _ _ _)

/-- For a homeomorphism `f : M → N` and a point `x` of `M`, the stalk at `x` of the orientation
sheaf of `M` is isomorphic to the stalk at `f x` of the orientation sheaf of `N`: this is
`TopCat.Presheaf.stalkIsoOfPushforwardIso` for `orientationSheafPushforwardIsoOfIsHomeomorph`. -/
def orientationSheafStalkIsoOfIsHomeomorph (f : C(M, N)) (hf : IsHomeomorph f) (x : M) :
    (orientationSheaf k M I).presheaf.stalk x ≅ (orientationSheaf k N I').presheaf.stalk (f x) :=
  TopCat.Presheaf.stalkIsoOfPushforwardIso (f := TopCat.ofHom f) hf.isInducing
    ((TopCat.Sheaf.forget _ _).mapIso (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf)) x

theorem orientationSheafStalkIsoOfIsHomeomorph_def (f : C(M, N)) (hf : IsHomeomorph f) (x : M) :
    orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x =
      TopCat.Presheaf.stalkIsoOfPushforwardIso (f := TopCat.ofHom f) hf.isInducing
        ((TopCat.Sheaf.forget _ _).mapIso
          (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf)) x :=
  (rfl)

/-- `orientationSheafStalkIsoOfIsHomeomorph` sends the germ at `x` of a section over the preimage
`f⁻¹ V` of an open set `V` of `N` to the germ at `f x` of its image over `V` under
`orientationSheafPushforwardIsoOfIsHomeomorph`. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
theorem germ_orientationSheafStalkIsoOfIsHomeomorph_hom (f : C(M, N)) (hf : IsHomeomorph f)
    (V : Opens N) (x : M) (hx : f x ∈ V) :
    (orientationSheaf k M I).presheaf.germ ((Opens.map (TopCat.ofHom f)).obj V) x hx ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom =
      (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom.hom.app (Opposite.op V) ≫
        (orientationSheaf k N I').presheaf.germ V (f x) hx := by
  rw [orientationSheafStalkIsoOfIsHomeomorph_def]
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).mapIso` is that of the sheaf morphism
  -- only by unfolding
  exact TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom (f := TopCat.ofHom f) _ _ V x hx

/-- `germ_orientationSheafStalkIsoOfIsHomeomorph_hom` composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem germ_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc (f : C(M, N)) (hf : IsHomeomorph f)
    (V : Opens N) (x : M) (hx : f x ∈ V)
    {Z : ModuleCat.{w} k} (h : (orientationSheaf k N I').presheaf.stalk (f x) ⟶ Z) :
    (orientationSheaf k M I).presheaf.germ ((Opens.map (TopCat.ofHom f)).obj V) x hx ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom ≫ h =
      (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom.hom.app (Opposite.op V) ≫
        (orientationSheaf k N I').presheaf.germ V (f x) hx ≫ h := by
  apply reassoc_of% @germ_orientationSheafStalkIsoOfIsHomeomorph_hom

/-- **The stalk isomorphism respects the identity.** The stalk isomorphism of the identity of `M`
is the identity. -/
-- Not `@[simp]`: `simp only` with this lemma leaves a goal `a = a` whose two sides have types
-- that agree only after unfolding past reducible transparency, so `simp` cannot close it.
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_id (hid : IsHomeomorph (ContinuousMap.id M))
    (x : M) :
    (orientationSheafStalkIsoOfIsHomeomorph k I I (ContinuousMap.id M) hid x).hom = 𝟙 _ := by
  rw [orientationSheafStalkIsoOfIsHomeomorph_def]
  refine TopCat.Presheaf.stalkIsoOfPushforwardIso_hom_id (X := TopCat.of M) _ _ _ ?_ x
  rw [Functor.mapIso_hom, orientationSheafPushforwardIsoOfIsHomeomorph_hom_id]
  exact (TopCat.Sheaf.forget _ _).map_id _

/-- **The stalk isomorphism respects composition.** For homeomorphisms `f : M → N`, `g : N → P`
and `a : M → P` with `TopCat.ofHom f ≫ TopCat.ofHom g = TopCat.ofHom a`, the stalk isomorphism of
`a` at `x` is that of `f` at `x`, followed by that of `g` at `f x` and the identification of the
stalks of the orientation sheaf of `P` at the equal points `g (f x)` and `a x`. -/
@[reassoc]
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_comp {P : Type w}
    [TopologicalSpace P] [T2Space P] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E H'') [ChartedSpace H'' P] (f : C(M, N)) (hf : IsHomeomorph f)
    (g : C(N, P)) (hg : IsHomeomorph g) (a : C(M, P)) (ha : IsHomeomorph a)
    (e : TopCat.ofHom f ≫ TopCat.ofHom g = TopCat.ofHom a) (x : M) :
    (orientationSheafStalkIsoOfIsHomeomorph k I I'' a ha x).hom =
      (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I' I'' g hg (f x)).hom ≫
          eqToHom (congrArg (orientationSheaf k P I'').presheaf.stalk
            (congrArg (fun φ : TopCat.of M ⟶ TopCat.of P ↦ φ x) e)) := by
  rw [orientationSheafStalkIsoOfIsHomeomorph_def, orientationSheafStalkIsoOfIsHomeomorph_def,
    orientationSheafStalkIsoOfIsHomeomorph_def]
  exact TopCat.Sheaf.stalkIsoOfPushforwardIso_hom_comp_of_eq hf.isInducing hg.isInducing
    ha.isInducing e _ _ _
    (orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp k I I' I'' f hf g hg a ha e) x

/-- For a homeomorphism `f : M → N` and a morphism of sheaves `S : G ⟶ orientationSheaf k M I` on
`M`, the stalk map at `f x` of the pushforward of `S` along `f` followed by
`orientationSheafPushforwardIsoOfIsHomeomorph` is the comparison map
`TopCat.Presheaf.stalkPushforward` from the stalk of `f_* G` at `f x` to that of `G` at `x`,
followed by the stalk map of `S` at `x` and the stalk isomorphism
`orientationSheafStalkIsoOfIsHomeomorph` at `x`. -/
theorem stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom
    (f : C(M, N)) (hf : IsHomeomorph f) {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)}
    (S : G ⟶ orientationSheaf k M I) (x : M) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (f x)).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom f)).map S ≫
          (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom).hom =
      G.presheaf.stalkPushforward (ModuleCat.{w} k) (TopCat.ofHom f) x ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map S.hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom := by
  rw [orientationSheafStalkIsoOfIsHomeomorph_def]
  exact TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom (f := TopCat.ofHom f)
    hf.isInducing (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf) S x

/-- `stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom` for a
pushforward along a composite `f ≫ j`, with `f : M → N` a homeomorphism and `j : N → Z` a
continuous map. For a morphism of sheaves `S : G ⟶ orientationSheaf k M I`, the stalk map at
`j (f x)` of the pushforward of `S` along `f ≫ j`, followed by the identification
`TopCat.Sheaf.pushforwardComp` of `(f ≫ j)_*` with `j_* f_*` and the pushforward along `j` of
`orientationSheafPushforwardIsoOfIsHomeomorph`, then by the comparison map
`TopCat.Presheaf.stalkPushforward` of `j` at `f x`, is the comparison map of `f ≫ j` at `x`,
followed by the stalk map of `S` at `x` and the stalk isomorphism
`orientationSheafStalkIsoOfIsHomeomorph` at `x`. -/
theorem stalkFunctor_map_pushforward_comp_map_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom
    {Z : TopCat.{w}} (f : C(M, N)) (hf : IsHomeomorph f) (j : TopCat.of N ⟶ Z)
    {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)} (S : G ⟶ orientationSheaf k M I) (x : M) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (j (f x))).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom f ≫ j)).map S ≫
          (TopCat.Sheaf.pushforwardComp (ModuleCat.{w} k) (TopCat.ofHom f) j).hom.app
            (orientationSheaf k M I) ≫
          (TopCat.Sheaf.pushforward (ModuleCat.{w} k) j).map
            (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom).hom ≫
        (orientationSheaf k N I').presheaf.stalkPushforward (ModuleCat.{w} k) j (f x) =
      G.presheaf.stalkPushforward (ModuleCat.{w} k) (TopCat.ofHom f ≫ j) x ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map S.hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom := by
  rw [orientationSheafStalkIsoOfIsHomeomorph_def]
  exact TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom hf.isInducing j
    (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf) S x

/-- For a homeomorphism `φ : M ≃ₜ N`, the transport `orientationSheafPushforwardIsoOfIsHomeomorph`
of `φ`, with its source written as the pushforward along `(TopCat.isoOfHomeo φ).hom`. In this form
it composes on the nose with `TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `TopCat.isoOfHomeo φ`,
whose target is that pushforward. -/
def orientationSheafPushforwardIsoOfHomeomorph (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj
        (orientationSheaf k M I) ≅
      orientationSheaf k N I' :=
  orientationSheafPushforwardIsoOfIsHomeomorph k I I' φ.toContinuousMap φ.isHomeomorph

/-- `orientationSheafPushforwardIsoOfHomeomorph` is `orientationSheafPushforwardIsoOfIsHomeomorph`
for the underlying continuous map. -/
theorem orientationSheafPushforwardIsoOfHomeomorph_def (φ : M ≃ₜ N) :
    orientationSheafPushforwardIsoOfHomeomorph k I I' φ =
      orientationSheafPushforwardIsoOfIsHomeomorph k I I' φ.toContinuousMap φ.isHomeomorph :=
  (rfl)

/-- `orientationSheafPushforwardIsoOfHomeomorph` is `orientationSheafPushforwardIsoOfIsHomeomorph`
for the underlying continuous map, preceded by the identification `TopCat.Sheaf.pushforwardEq` of
the pushforwards along `(TopCat.isoOfHomeo φ).hom` and `TopCat.ofHom φ.toContinuousMap`
(`TopCat.isoOfHomeo_hom`). Unlike `orientationSheafPushforwardIsoOfHomeomorph_def`, both sides
are morphisms between the same sheaves without unfolding `TopCat.isoOfHomeo`. -/
theorem orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp
    (φ : M ≃ₜ N) :
    (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom =
      (TopCat.Sheaf.pushforwardEq (ModuleCat.{w} k)
          (TopCat.isoOfHomeo_hom (X := TopCat.of M) (Y := TopCat.of N) φ)).hom.app
          (orientationSheaf k M I) ≫
        (orientationSheafPushforwardIsoOfIsHomeomorph k I I' φ.toContinuousMap
          φ.isHomeomorph).hom := by
  rw [TopCat.Sheaf.pushforwardEq_hom_app, orientationSheafPushforwardIsoOfHomeomorph_def]
  -- `exact`: the `eqToHom` is between the pushforwards along `(TopCat.isoOfHomeo φ).hom` and
  -- `TopCat.ofHom φ.toContinuousMap`, which are equal by unfolding, so it is an identity; this
  -- lemma states that equality once, so that its uses need no unfolding
  exact (Category.id_comp _).symm

/-- On germs, the inverse of `orientationSheafPushforwardIsoOfHomeomorph` is the inverse of
`orientationSheafPushforwardIsoOfIsHomeomorph` for the underlying continuous map: for an open set
`V` of `N` and a point `x` of `M` with `φ x ∈ V`, both send a section of `𝔬_N` over `V` to the
same germ at `x`, taken over `φ⁻¹ V` written as the preimage under `(TopCat.isoOfHomeo φ).hom` on
the left and under `TopCat.ofHom φ.toContinuousMap` on the right. -/
theorem orientationSheafPushforwardIsoOfHomeomorph_inv_hom_app_comp_germ (φ : M ≃ₜ N)
    (V : Opens N) (x : M) (hx : φ x ∈ V) :
    (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).inv.hom.app (Opposite.op V) ≫
        (orientationSheaf k M I).presheaf.germ
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj V) x
          hx =
      (orientationSheafPushforwardIsoOfIsHomeomorph k I I' φ.toContinuousMap
          φ.isHomeomorph).inv.hom.app (Opposite.op V) ≫
        (orientationSheaf k M I).presheaf.germ
          ((Opens.map (TopCat.ofHom φ.toContinuousMap)).obj V) x hx := by
  rw [orientationSheafPushforwardIsoOfHomeomorph_def]
  -- `rfl`: the germs are taken over the preimages of `V` under `(TopCat.isoOfHomeo φ).hom` and
  -- `TopCat.ofHom φ.toContinuousMap`, which are equal by unfolding `TopCat.isoOfHomeo`; this
  -- lemma states that equality once, so that its uses need no unfolding
  rfl

/-- **The transport commutes with a change of models.** For equal models `I₁ = I₂` of `M` and
`I₁' = I₂'` of `N` and a homeomorphism `φ : M ≃ₜ N`, the transport along `φ` for the models `I₁`,
`I₁'`, followed over `V` by the identification of the orientation sheaves of `N` for `I₁'` and
`I₂'`, is the identification of those of `M` for `I₁` and `I₂` over `φ⁻¹ V`, followed by the
transport for `I₂`, `I₂'`. -/
theorem orientationSheafPushforwardIsoOfHomeomorph_hom_app_comp_eqToHom_hom_app
    {I₁ I₂ : ModelWithCorners ℝ E H} (hI : I₁ = I₂) {I₁' I₂' : ModelWithCorners ℝ E H'}
    (hI' : I₁' = I₂') (φ : M ≃ₜ N) (V : Opens N) :
    (orientationSheafPushforwardIsoOfHomeomorph k I₁ I₁' φ).hom.hom.app (Opposite.op V) ≫
        (eqToHom (congrArg (fun I₀ ↦ orientationSheaf k N I₀) hI')).hom.app (Opposite.op V) =
      (eqToHom (congrArg (fun I₀ ↦ orientationSheaf k M I₀) hI)).hom.app
          (Opposite.op
            ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj V)) ≫
        (orientationSheafPushforwardIsoOfHomeomorph k I₂ I₂' φ).hom.hom.app (Opposite.op V) := by
  subst hI hI'
  simp

/-- `orientationSheafPushforwardIsoOfHomeomorph_hom_app_comp_eqToHom_hom_app`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem orientationSheafPushforwardIsoOfHomeomorph_hom_app_comp_eqToHom_hom_app_assoc
    {I₁ I₂ : ModelWithCorners ℝ E H} (hI : I₁ = I₂) {I₁' I₂' : ModelWithCorners ℝ E H'}
    (hI' : I₁' = I₂') (φ : M ≃ₜ N) (V : Opens N)
    {Z : ModuleCat.{w} k} (h : (orientationSheaf k N I₂').presheaf.obj (Opposite.op V) ⟶ Z) :
    (orientationSheafPushforwardIsoOfHomeomorph k I₁ I₁' φ).hom.hom.app (Opposite.op V) ≫
        (eqToHom (congrArg (fun I₀ ↦ orientationSheaf k N I₀) hI')).hom.app (Opposite.op V) ≫ h =
      (eqToHom (congrArg (fun I₀ ↦ orientationSheaf k M I₀) hI)).hom.app
          (Opposite.op
            ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj V)) ≫
        (orientationSheafPushforwardIsoOfHomeomorph k I₂ I₂' φ).hom.hom.app (Opposite.op V) ≫ h :=
  ((reassoc_of% orientationSheafPushforwardIsoOfHomeomorph_hom_app_comp_eqToHom_hom_app
    k hI hI' φ V) h).trans
    (Category.assoc _ _ _)

/-- **The transport along a homeomorphism respects composition.** For homeomorphisms
`f : M ≃ₜ N` and `g : N ≃ₜ P`, the transport `orientationSheafPushforwardIsoOfHomeomorph` along
`f.trans g` is the identification `TopCat.Sheaf.pushforwardCompIsoOfEq` of the pushforward along
`f.trans g` with the pushforward along `f` followed by the one along `g`
(`TopCat.isoOfHomeo_hom_comp_isoOfHomeo_hom`), then the pushforward along
`(TopCat.isoOfHomeo g).hom` of the transport along `f`, and the transport along `g`. -/
@[reassoc]
theorem orientationSheafPushforwardIsoOfHomeomorph_hom_trans {P : Type w} [TopologicalSpace P]
    [T2Space P] {H'' : Type*} [TopologicalSpace H''] (I'' : ModelWithCorners ℝ E H'')
    [ChartedSpace H'' P] (f : M ≃ₜ N) (g : N ≃ₜ P) :
    (orientationSheafPushforwardIsoOfHomeomorph k I I'' (f.trans g)).hom =
      (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
          (TopCat.isoOfHomeo_hom_comp_isoOfHomeo_hom f g)).inv.app (orientationSheaf k M I) ≫
        (TopCat.Sheaf.pushforward _
            (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) g).hom).map
          (orientationSheafPushforwardIsoOfHomeomorph k I I' f).hom ≫
        (orientationSheafPushforwardIsoOfHomeomorph k I' I'' g).hom := by
  rw [orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp,
    orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp,
    orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp,
    Functor.map_comp, Category.assoc, NatTrans.naturality_assoc]
  -- not `rw`: the proof `(f.trans g).isHomeomorph` in the goal is about `⇑(f.trans g)` and not
  -- `⇑(f.trans g).toContinuousMap`, so the motive of the rewrite is not type correct
  refine (whisker_eq _ (orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp k I I' I''
    f.toContinuousMap f.isHomeomorph g.toContinuousMap g.isHomeomorph
    (f.trans g).toContinuousMap (f.trans g).isHomeomorph
    (by ext; simp))).trans ?_
  rw [TopCat.Sheaf.pushforwardEq_hom_app, TopCat.Sheaf.pushforwardEq_hom_app,
    TopCat.Sheaf.pushforwardEq_hom_app, TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app,
    TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app, eqToHom_map]
  simp only [eqToHom_trans_assoc]

/-- For equal homeomorphisms `ψ = χ : M ≃ₜ N`, the transport along `ψ` over an open `V` of `N` is
the identification `TopCat.Sheaf.pushforwardEq` of the pushforwards along `ψ` and `χ` over `V`,
followed by the transport along `χ` over `V`. -/
theorem orientationSheafPushforwardIsoOfHomeomorph_hom_app_congr {ψ χ : M ≃ₜ N} (h : ψ = χ)
    (V : Opens N) :
    (orientationSheafPushforwardIsoOfHomeomorph k I I' ψ).hom.hom.app (Opposite.op V) =
      ((TopCat.Sheaf.pushforwardEq (ModuleCat.{w} k)
            (congrArg (fun φ : M ≃ₜ N ↦
              (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom) h)).hom.app
          (orientationSheaf k M I)).hom.app (Opposite.op V) ≫
        (orientationSheafPushforwardIsoOfHomeomorph k I I' χ).hom.hom.app (Opposite.op V) := by
  subst h
  simp [TopCat.Sheaf.pushforwardEq_hom_app]

/-- For a homeomorphism `φ : M ≃ₜ N` and a point `x` of `M`, the stalk at `x` of the orientation
sheaf of `M` is isomorphic to the stalk at `φ x` of the orientation sheaf of `N`: this is
`TopCat.Sheaf.stalkIsoOfHomeomorph` for `orientationSheafPushforwardIsoOfHomeomorph`. -/
def orientationSheafStalkIsoOfHomeomorph (φ : M ≃ₜ N) (x : M) :
    (orientationSheaf k M I).presheaf.stalk x ≅ (orientationSheaf k N I').presheaf.stalk (φ x) :=
  TopCat.Sheaf.stalkIsoOfHomeomorph (X := TopCat.of M) (Y := TopCat.of N) φ
    (orientationSheafPushforwardIsoOfHomeomorph k I I' φ) x

theorem orientationSheafStalkIsoOfHomeomorph_def (φ : M ≃ₜ N) (x : M) :
    orientationSheafStalkIsoOfHomeomorph k I I' φ x =
      TopCat.Sheaf.stalkIsoOfHomeomorph (X := TopCat.of M) (Y := TopCat.of N) φ
        (orientationSheafPushforwardIsoOfHomeomorph k I I' φ) x :=
  (rfl)

/-- `orientationSheafStalkIsoOfHomeomorph` is `orientationSheafStalkIsoOfIsHomeomorph` for the
underlying continuous map. -/
theorem orientationSheafStalkIsoOfHomeomorph_eq_orientationSheafStalkIsoOfIsHomeomorph
    (φ : M ≃ₜ N) (x : M) :
    orientationSheafStalkIsoOfHomeomorph k I I' φ x =
      orientationSheafStalkIsoOfIsHomeomorph k I I' φ.toContinuousMap φ.isHomeomorph x :=
  Iso.ext <| by
    rw [orientationSheafStalkIsoOfHomeomorph_def, TopCat.Sheaf.stalkIsoOfHomeomorph_def,
      Iso.trans_hom]
    exact (TopCat.Sheaf.stalkIsoOfPushforwardIso_hom_comp_eqToHom_of_eq _ _
      (TopCat.isoOfHomeo_hom (X := TopCat.of M) (Y := TopCat.of N) φ) _ _
      (orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp k I I' φ)
      x).trans (congrArg Iso.hom
        (orientationSheafStalkIsoOfIsHomeomorph_def k I I' _ φ.isHomeomorph x).symm)

/-- `orientationSheafStalkIsoOfHomeomorph` sends the germ at `x` of a section over the preimage
`φ⁻¹ V` of an open set `V` of `N` to the germ at `φ x` of its image over `V` under
`orientationSheafPushforwardIsoOfHomeomorph`. -/
theorem germ_orientationSheafStalkIsoOfHomeomorph_hom (φ : M ≃ₜ N) (V : Opens N) (x : M)
    (hx : φ x ∈ V) :
    (orientationSheaf k M I).presheaf.germ
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj V) x
          hx ≫
        (orientationSheafStalkIsoOfHomeomorph k I I' φ x).hom =
      (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom.hom.app (Opposite.op V) ≫
        (orientationSheaf k N I').presheaf.germ V (φ x) hx := by
  rw [orientationSheafStalkIsoOfHomeomorph_def]
  exact TopCat.Sheaf.germ_stalkIsoOfHomeomorph_hom (X := TopCat.of M) (Y := TopCat.of N) φ _ V x
    hx

/-- `germ_orientationSheafStalkIsoOfHomeomorph_hom` composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem germ_orientationSheafStalkIsoOfHomeomorph_hom_assoc (φ : M ≃ₜ N) (V : Opens N) (x : M)
    (hx : φ x ∈ V)
    {Z : ModuleCat.{w} k} (h : (orientationSheaf k N I').presheaf.stalk (φ x) ⟶ Z) :
    (orientationSheaf k M I).presheaf.germ
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj V) x
          hx ≫
        (orientationSheafStalkIsoOfHomeomorph k I I' φ x).hom ≫ h =
      (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom.hom.app (Opposite.op V) ≫
        (orientationSheaf k N I').presheaf.germ V (φ x) hx ≫ h := by
  rw [orientationSheafStalkIsoOfHomeomorph_def]
  exact TopCat.Sheaf.germ_stalkIsoOfHomeomorph_hom_assoc (X := TopCat.of M) (Y := TopCat.of N) φ _ V
    x hx h

/-- For a homeomorphism `φ : M ≃ₜ N` and a morphism of sheaves `S : G ⟶ orientationSheaf k M I` on
`M`, the stalk map at `(TopCat.isoOfHomeo φ).hom x` of the pushforward of `S` along
`(TopCat.isoOfHomeo φ).hom` followed by `orientationSheafPushforwardIsoOfHomeomorph` is the
comparison map `TopCat.Presheaf.stalkPushforward` from the stalk of the pushforward of `G` at that
point to that of `G` at `x`, followed by the stalk map of `S` at `x`, the stalk isomorphism
`orientationSheafStalkIsoOfHomeomorph` at `x` and the identification of the stalks at `φ x` and
`(TopCat.isoOfHomeo φ).hom x`. -/
theorem stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom
    (φ : M ≃ₜ N) {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)}
    (S : G ⟶ orientationSheaf k M I) (x : M) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of N)
        ((TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom x)).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).map S ≫
          (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom).hom =
      G.presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom x ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map S.hom ≫
        (orientationSheafStalkIsoOfHomeomorph k I I' φ x).hom ≫
        eqToHom (congrArg (orientationSheaf k N I').presheaf.stalk (by simp)) := by
  rw [orientationSheafStalkIsoOfHomeomorph_def]
  exact TopCat.Sheaf.stalkFunctor_map_pushforward_map_comp_iso_hom_of_homeomorph
    (X := TopCat.of M) (Y := TopCat.of N) φ (orientationSheafPushforwardIsoOfHomeomorph k I I' φ)
    S x

/-- `stalkFunctor_map_pushforward_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom` for a
pushforward along a composite `(TopCat.isoOfHomeo φ).hom ≫ j`, with `φ : M ≃ₜ N` and
`j : N → Z` a continuous map. For a morphism of sheaves `S : G ⟶ orientationSheaf k M I`, write
`y` for the point `(TopCat.isoOfHomeo φ).hom x` of `N`. The stalk map at `j y` of the pushforward
of `S` along `(TopCat.isoOfHomeo φ).hom ≫ j`, followed by the identification
`TopCat.Sheaf.pushforwardComp` of the pushforward along the composite with the composite of the
pushforwards and by the pushforward along `j` of `orientationSheafPushforwardIsoOfHomeomorph`,
then by the comparison map `TopCat.Presheaf.stalkPushforward` of `j` at `y`, is the comparison
map of the composite at `x`, followed by the stalk map of `S` at `x`, the stalk isomorphism
`orientationSheafStalkIsoOfHomeomorph` at `x` and the identification of the stalks at `φ x` and
`y`. -/
theorem stalkFunctor_map_pushforward_comp_map_comp_orientationSheafPushforwardIsoOfHomeomorph_hom
    {Z : TopCat.{w}} (φ : M ≃ₜ N) (j : TopCat.of N ⟶ Z)
    {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)} (S : G ⟶ orientationSheaf k M I) (x : M) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
        (j ((TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom x))).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
            ((TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom ≫ j)).map S ≫
          (TopCat.Sheaf.pushforwardComp (ModuleCat.{w} k)
              (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom j).hom.app
            (orientationSheaf k M I) ≫
          (TopCat.Sheaf.pushforward (ModuleCat.{w} k) j).map
            (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom).hom ≫
        (orientationSheaf k N I').presheaf.stalkPushforward (ModuleCat.{w} k) j
          ((TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom x) =
      G.presheaf.stalkPushforward (ModuleCat.{w} k)
          ((TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom ≫ j) x ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map S.hom ≫
        (orientationSheafStalkIsoOfHomeomorph k I I' φ x).hom ≫
        eqToHom (congrArg (orientationSheaf k N I').presheaf.stalk (by simp)) := by
  rw [orientationSheafStalkIsoOfHomeomorph_def]
  exact TopCat.Sheaf.stalkFunctor_map_pushforward_comp_map_comp_iso_hom_of_homeomorph
    (X := TopCat.of M) (Y := TopCat.of N) φ j (orientationSheafPushforwardIsoOfHomeomorph k I I' φ)
    S x

/-- For a homeomorphism `f : M ≃ₜ N`, the identification
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` of the pullback along `f⁻¹` of the orientation sheaf
of `M` with its pushforward along `f`, followed by the transport
`orientationSheafPushforwardIsoOfHomeomorph`, acts on the stalks at `y`, read through
`TopCat.Sheaf.stalkPullbackIso` along `(TopCat.isoOfHomeo f).inv`, as the stalk isomorphism
`orientationSheafStalkIsoOfHomeomorph` at `(TopCat.isoOfHomeo f).inv y`, followed by the
identification of the stalks at the equal points `f ((TopCat.isoOfHomeo f).inv y)` and `y`. -/
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorph
    (f : M ≃ₜ N) (y : N) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) f).inv
        (orientationSheaf k M I) y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of N) y).map
        ((TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) f)).hom.app
            (orientationSheaf k M I) ≫
          (orientationSheafPushforwardIsoOfHomeomorph k I I' f).hom).hom =
      (orientationSheafStalkIsoOfHomeomorph k I I' f
          ((TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) f).inv y)).hom ≫
        eqToHom (congrArg (orientationSheaf k N I').presheaf.stalk (by simp)) := by
  -- the lemma's name starts at the column of the tactic, since it is 98 characters long
  have h := open TopCat.Sheaf in
  stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackInvIsoPushforwardHom_hom_app_comp_of_homeomorph
      (ModuleCat.{w} k) (X := TopCat.of M) (Y := TopCat.of N) f
      (orientationSheafPushforwardIsoOfHomeomorph k I I' f) (𝟙 _) y
  simp only [CategoryTheory.Functor.map_id, Category.id_comp,
    ObjectProperty.FullSubcategory.id_hom] at h
  rw [orientationSheafStalkIsoOfHomeomorph_def]
  exact h

/-- For a homeomorphism `f : M → M` fixing a point `x`, the endomorphism of the stalk at `x` of
the orientation sheaf of `M`: the stalk isomorphism `orientationSheafStalkIsoOfIsHomeomorph` of
`f` at `x`, followed by the identification of the stalks at `f x = x`. -/
def orientationSheafStalkEndOfIsHomeomorph (f : C(M, M)) (hf : IsHomeomorph f) (x : M)
    (hfx : f x = x) :
    (orientationSheaf k M I).presheaf.stalk x ⟶ (orientationSheaf k M I).presheaf.stalk x :=
  (orientationSheafStalkIsoOfIsHomeomorph k I I f hf x).hom ≫
    eqToHom (congrArg (orientationSheaf k M I).presheaf.stalk hfx)

theorem orientationSheafStalkEndOfIsHomeomorph_def (f : C(M, M)) (hf : IsHomeomorph f) (x : M)
    (hfx : f x = x) :
    orientationSheafStalkEndOfIsHomeomorph k I f hf x hfx =
      (orientationSheafStalkIsoOfIsHomeomorph k I I f hf x).hom ≫
        eqToHom (congrArg (orientationSheaf k M I).presheaf.stalk hfx) :=
  (rfl)

/-- The stalk endomorphism of the identity of `M` is the identity. -/
@[simp]
theorem orientationSheafStalkEndOfIsHomeomorph_id (hid : IsHomeomorph (ContinuousMap.id M))
    (x : M) (hx : ContinuousMap.id M x = x) :
    orientationSheafStalkEndOfIsHomeomorph k I (ContinuousMap.id M) hid x hx = 𝟙 _ := by
  simp [orientationSheafStalkEndOfIsHomeomorph_def, orientationSheafStalkIsoOfIsHomeomorph_hom_id]

/-- For homeomorphisms `f, g : M → M` fixing `x`, the stalk endomorphism of `g ∘ f` at `x` is
that of `f` followed by that of `g`. -/
@[reassoc]
theorem orientationSheafStalkEndOfIsHomeomorph_comp (f : C(M, M)) (hf : IsHomeomorph f)
    (g : C(M, M)) (hg : IsHomeomorph g) (x : M) (hfx : f x = x) (hgx : g x = x)
    (hgfx : g.comp f x = x) :
    orientationSheafStalkEndOfIsHomeomorph k I (g.comp f) (hg.comp hf) x hgfx =
      orientationSheafStalkEndOfIsHomeomorph k I f hf x hfx ≫
        orientationSheafStalkEndOfIsHomeomorph k I g hg x hgx := by
  rw [orientationSheafStalkEndOfIsHomeomorph_def, orientationSheafStalkEndOfIsHomeomorph_def,
    orientationSheafStalkEndOfIsHomeomorph_def,
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp k I I I f hf g hg (g.comp f) (hg.comp hf) rfl
      x, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans]
  -- move the base point of the stalk isomorphism of `g` from `f x` to `x`
  rw [← eqToHom_naturality_assoc
    (fun y ↦ (orientationSheafStalkIsoOfIsHomeomorph k I I g hg y).hom) hfx, eqToHom_trans]

/-- At a point `x` of the interior `M°`, the stalk isomorphism
`orientationSheafStalkIsoOfIsHomeomorph` of a homeomorphism `f : M → N`, read through
`orientationSheafInteriorStalkIso` at `x` and at the image of `x` in `N°`, is the map
`Hₙ(M°, M° ∖ {x}) → Hₙ(N°, N° ∖ {f x})` that the restriction `M° → N°` of `f` induces,
`n = dim E`. -/
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom
    (f : C(M, N)) (hf : IsHomeomorph f) (x : I.interior M) :
    (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom ≫
        (orientationSheafInteriorStalkIso k N I'
          ((hf.homeomorph f).restrictModelWithCornersInterior I I' rfl x)).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          ((hf.homeomorph f).restrictModelWithCornersInterior I I' rfl).toContinuousMap
          (S := {x}) (T := {(hf.homeomorph f).restrictModelWithCornersInterior I I' rfl x})
          (fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h))
          (Module.finrank ℝ E) := by
  refine TopCat.Presheaf.stalk_hom_ext_of_isInducing (f := TopCat.ofHom f) hf.isInducing _
    fun V hx ↦ ?_
  -- the image of `x` in `N°` is the point `f x` of `N` only by unfolding
  -- `Homeomorph.restrictModelWithCornersInterior`, and the sections of the pushforward along `f`
  -- over `V` are those over `f⁻¹ V` only by unfolding, so
  -- the composites below are well typed only up to unfolding, which `rw` does not do: they are
  -- reassociated by hand and rewritten with `erw`
  refine (germ_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc k I I' f hf V x hx _).trans ?_
  erw [germ_orientationSheafInteriorStalkIso_hom_assoc]
  erw [germ_orientationSheafInteriorStalkIso_hom, orientationKSheafKRestrictSingleton_def,
    orientationKSheafKRestrictSingleton_def]
  rw [orientationSheafPushforwardIsoOfIsHomeomorph_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, eqToHom_map, Category.assoc]
  -- `erw`: a composite of morphisms of sheaves is the composite of the morphisms of presheaves
  -- only by unfolding the full subcategory of sheaves
  erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.comp_app]
  simp only [TopCat.Sheaf.eqToHom_hom_app]
  -- the `eqToHom`s between the two descriptions of the sections of the orientation sheaves cancel
  erw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- the component over `V` of the pushforward along `N° → N` is the component over `V ∩ N°`
  erw [orientationSheafPushforwardIso_hom_app_kRestrict_assoc k (E := E) (L := {x})]
  case hL => exact Set.singleton_subset_iff.2 hx
  case hKL => exact fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h)
  erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- the two sides differ only in the proofs of the equalities in `eqToHom`
  rfl

/-- `orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom`
followed by a morphism `h` out of `Hₙ(N°, N° ∖ {f x})`, with both composites associated to the
right. -/
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom_assoc
    (f : C(M, N)) (hf : IsHomeomorph f) (x : I.interior M) {Z : ModuleCat.{w} k}
    (h : TauCeti.localHomology (ModuleCat.of k k)
      ({(hf.homeomorph f).restrictModelWithCornersInterior I I' rfl x} : Set (I'.interior N))
      (Module.finrank ℝ E) ⟶ Z) :
    (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom ≫
        (orientationSheafInteriorStalkIso k N I'
          ((hf.homeomorph f).restrictModelWithCornersInterior I I' rfl x)).hom ≫ h =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          ((hf.homeomorph f).restrictModelWithCornersInterior I I' rfl).toContinuousMap
          (S := {x}) (T := {(hf.homeomorph f).restrictModelWithCornersInterior I I' rfl x})
          (fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h))
          (Module.finrank ℝ E) ≫ h :=
  -- not generated by `@[reassoc]`: the stalk of `N` at the image of `x` in `N°` is that at `f x`
  -- only by unfolding `Homeomorph.restrictModelWithCornersInterior`, so `Category.assoc` does not
  -- match the left side
  (Category.assoc _ _ _).symm.trans <| (eq_whisker
    (orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom
      k I I' f hf x) h).trans (Category.assoc _ _ _)

/-- At a point `x` of the interior `M°`, the stalk isomorphism
`orientationSheafStalkIsoOfHomeomorph` of a homeomorphism `φ : M ≃ₜ N`, read through
`orientationSheafInteriorStalkIso` at `x` and at the image of `x` in `N°`, is the map
`Hₙ(M°, M° ∖ {x}) → Hₙ(N°, N° ∖ {φ x})` that the restriction
`Homeomorph.restrictModelWithCornersInterior` of `φ` induces, `n = dim E`. -/
theorem orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom
    (φ : M ≃ₜ N) (x : I.interior M) :
    (orientationSheafStalkIsoOfHomeomorph k I I' φ x).hom ≫
        (orientationSheafInteriorStalkIso k N I'
          (φ.restrictModelWithCornersInterior I I' rfl x)).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          (φ.restrictModelWithCornersInterior I I' rfl).toContinuousMap
          (S := {x}) (T := {φ.restrictModelWithCornersInterior I I' rfl x})
          (fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h))
          (Module.finrank ℝ E) := by
  have h := orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom
    k I I' φ.toContinuousMap φ.isHomeomorph x
  rw [← orientationSheafStalkIsoOfHomeomorph_eq_orientationSheafStalkIsoOfIsHomeomorph] at h
  -- `exact`: the restriction of the homeomorphism that `IsHomeomorph.homeomorph` bundles from `φ`
  -- is that of `φ` (`Homeomorph.isHomeomorph_homeomorph`), but cannot be rewritten to it, since the
  -- composite on the left is well typed only because the image of `x` in `N°` is `φ x` by
  -- unfolding; both restrictions have the values of `φ` by definition
  exact h

/-- `orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom` followed
by a morphism `h` out of `Hₙ(N°, N° ∖ {φ x})`, with both composites associated to the right. -/
theorem orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom_assoc
    (φ : M ≃ₜ N) (x : I.interior M) {Z : ModuleCat.{w} k}
    (h : TauCeti.localHomology (ModuleCat.of k k)
      ({φ.restrictModelWithCornersInterior I I' rfl x} : Set (I'.interior N))
      (Module.finrank ℝ E) ⟶ Z) :
    (orientationSheafStalkIsoOfHomeomorph k I I' φ x).hom ≫
        (orientationSheafInteriorStalkIso k N I'
          (φ.restrictModelWithCornersInterior I I' rfl x)).hom ≫ h =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          (φ.restrictModelWithCornersInterior I I' rfl).toContinuousMap
          (S := {x}) (T := {φ.restrictModelWithCornersInterior I I' rfl x})
          (fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h))
          (Module.finrank ℝ E) ≫ h :=
  -- not generated by `@[reassoc]`: the stalk of `N` at the image of `x` in `N°` is that at `φ x`
  -- only by unfolding `Homeomorph.restrictModelWithCornersInterior`, so `Category.assoc` does not
  -- match the left side
  (Category.assoc _ _ _).symm.trans <| (eq_whisker
    (orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom k I I' φ x)
    h).trans (Category.assoc _ _ _)

/-- **The germ of a transported section at an interior point.** For a homeomorphism
`φ : M ≃ₜ N`, an open set `V` of `N` and a point `x` of the interior `M°` with `φ x ∈ V`, the germ
at `φ x` of a section over `V`, read in `Hₙ(N°, N° ∖ {φ x})` through
`orientationSheafInteriorStalkIso`, is the germ at `x` of the section transported along `φ` to
`φ⁻¹ V` (the inverse of `orientationSheafPushforwardIsoOfHomeomorph`), read in
`Hₙ(M°, M° ∖ {x})`, followed by the map of local homology of the restriction
`Homeomorph.restrictModelWithCornersInterior` of `φ`, `n = dim E`. -/
theorem germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp (φ : M ≃ₜ N)
    (V : Opens N) (x : I.interior M) (hx : φ x.val ∈ V) :
    (orientationSheaf k N I').presheaf.germ V (φ.restrictModelWithCornersInterior I I' rfl x).val
          hx ≫
        (orientationSheafInteriorStalkIso k N I'
          (φ.restrictModelWithCornersInterior I I' rfl x)).hom =
      (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).inv.hom.app (Opposite.op V) ≫
        (orientationSheaf k M I).presheaf.germ _ x.val hx ≫
        (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          (φ.restrictModelWithCornersInterior I I' rfl).toContinuousMap
          (S := {x}) (T := {φ.restrictModelWithCornersInterior I I' rfl x})
          (fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h))
          (Module.finrank ℝ E) := by
  rw [← orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom]
  have hg := germ_orientationSheafStalkIsoOfHomeomorph_hom_assoc k I I' φ V x hx
    (orientationSheafInteriorStalkIso k N I' (φ.restrictModelWithCornersInterior I I' rfl x)).hom
  -- the transport and its inverse cancel over `V`
  have hinv :
      (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).inv.hom.app (Opposite.op V) ≫
        (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom.hom.app (Opposite.op V) =
      𝟙 _ :=
    Iso.inv_hom_id_app ((sheafToPresheaf _ _).mapIso
      (orientationSheafPushforwardIsoOfHomeomorph k I I' φ)) _
  -- a term: the composites are well typed only up to unfolding, since the image of `x` in `N°`
  -- is `φ x` by definition, so `rw` cannot reassociate them
  exact ((whisker_eq _ hg).trans ((Category.assoc _ _ _).symm.trans
      ((eq_whisker hinv _).trans (Category.id_comp _)))).symm

/-- `germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp_assoc (φ : M ≃ₜ N)
    (V : Opens N) (x : I.interior M) (hx : φ x.val ∈ V)
    {Z : ModuleCat.{w} k} (h : TauCeti.localHomology (ModuleCat.of k k)
      ({φ.restrictModelWithCornersInterior I I' rfl x} : Set (I'.interior N))
      (Module.finrank ℝ E) ⟶ Z) :
    (orientationSheaf k N I').presheaf.germ V (φ.restrictModelWithCornersInterior I I' rfl x).val
          hx ≫
        (orientationSheafInteriorStalkIso k N I'
          (φ.restrictModelWithCornersInterior I I' rfl x)).hom ≫ h =
      (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).inv.hom.app (Opposite.op V) ≫
        (orientationSheaf k M I).presheaf.germ _ x.val hx ≫
        (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          (φ.restrictModelWithCornersInterior I I' rfl).toContinuousMap
          (S := {x}) (T := {φ.restrictModelWithCornersInterior I I' rfl x})
          (fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h))
          (Module.finrank ℝ E) ≫ h := by
  apply reassoc_of% @germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp

/-- At a point `x` of the interior `M°` fixed by a homeomorphism `f : M → M`, the stalk
endomorphism `orientationSheafStalkEndOfIsHomeomorph` of `f` at `x` is read through
`orientationSheafInteriorStalkIso` at `x` as the endomorphism of `Hₙ(M°, M° ∖ {x})` that the
restriction `M° → M°` of `f` induces, `n = dim E`. -/
@[reassoc]
theorem orientationSheafStalkEndOfIsHomeomorph_comp_orientationSheafInteriorStalkIso_hom
    (f : C(M, M)) (hf : IsHomeomorph f) (x : I.interior M) (hfx : f x = x) :
    orientationSheafStalkEndOfIsHomeomorph k I f hf x hfx ≫
        (orientationSheafInteriorStalkIso k M I x).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          ((hf.homeomorph f).restrictModelWithCornersInterior I I rfl).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq (Subtype.ext hfx))
          (Module.finrank ℝ E) := by
  set r := (hf.homeomorph f).restrictModelWithCornersInterior I I rfl
  have hr : r x = x := Subtype.ext hfx
  have hnat := eqToHom_naturality
    (fun y : I.interior M ↦ (orientationSheafInteriorStalkIso k M I y).hom) hr
  -- moving the target point `r x` of the map of local homology to `x`
  rw [orientationSheafStalkEndOfIsHomeomorph_def, Category.assoc,
    ← TauCeti.localHomologyMap_comp_eqToHom _ (f := r.toContinuousMap) (T := {r x})
    (fun _ h ↦ r.injective h) (congrArg ({·}) hr),
    ← orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom_assoc]
  -- `exact`: the stalk at `f x` is the stalk at the point `r x` of `M°` only by unfolding `r`
  exact (congrArg ((orientationSheafStalkIsoOfIsHomeomorph k I I f hf x).hom ≫ ·)
    hnat.symm).trans (Category.assoc _ _ _).symm

/-- At a point `x` of the interior `M°` fixed by a homeomorphism `f : M → M`, the stalk
endomorphism `orientationSheafStalkEndOfIsHomeomorph` of `f` at `x` is multiplication by an
integer `c` exactly when the restriction `M° → M°` of `f` acts on `Hₙ(M°, M° ∖ {x})` as
multiplication by `c`, `n = dim E`. -/
theorem orientationSheafStalkEndOfIsHomeomorph_eq_zsmul_iff (f : C(M, M))
    (hf : IsHomeomorph f) (x : I.interior M) (hfx : f x = x) (c : ℤ) :
    orientationSheafStalkEndOfIsHomeomorph k I f hf x hfx = c • 𝟙 _ ↔
      TauCeti.localHomologyMap (ModuleCat.of k k)
          ((hf.homeomorph f).restrictModelWithCornersInterior I I rfl).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq (Subtype.ext hfx))
          (Module.finrank ℝ E) = c • 𝟙 _ :=
  (orientationSheafInteriorStalkIso k M I x).eq_zsmul_id_iff_of_comp_hom_eq_hom_comp
    (orientationSheafStalkEndOfIsHomeomorph_comp_orientationSheafInteriorStalkIso_hom k I f hf x
      hfx) c

/-- For a homeomorphism `φ : M ≃ₜ M` fixing a point `x`, the endomorphism of the stalk at `x` of
the orientation sheaf of `M`: the stalk isomorphism `orientationSheafStalkIsoOfHomeomorph` of `φ`
at `x`, followed by the identification of the stalks at `φ x = x`. -/
def orientationSheafStalkEndOfHomeomorph (φ : M ≃ₜ M) (x : M) (hφx : φ x = x) :
    (orientationSheaf k M I).presheaf.stalk x ⟶ (orientationSheaf k M I).presheaf.stalk x :=
  (orientationSheafStalkIsoOfHomeomorph k I I φ x).hom ≫
    eqToHom (congrArg (orientationSheaf k M I).presheaf.stalk hφx)

theorem orientationSheafStalkEndOfHomeomorph_def (φ : M ≃ₜ M) (x : M) (hφx : φ x = x) :
    orientationSheafStalkEndOfHomeomorph k I φ x hφx =
      (orientationSheafStalkIsoOfHomeomorph k I I φ x).hom ≫
        eqToHom (congrArg (orientationSheaf k M I).presheaf.stalk hφx) :=
  (rfl)

/-- `orientationSheafStalkEndOfHomeomorph` is `orientationSheafStalkEndOfIsHomeomorph` for the
underlying continuous map. -/
theorem orientationSheafStalkEndOfHomeomorph_eq_orientationSheafStalkEndOfIsHomeomorph
    (φ : M ≃ₜ M) (x : M) (hφx : φ x = x) :
    orientationSheafStalkEndOfHomeomorph k I φ x hφx =
      orientationSheafStalkEndOfIsHomeomorph k I φ.toContinuousMap φ.isHomeomorph x hφx := by
  rw [orientationSheafStalkEndOfHomeomorph_def,
    orientationSheafStalkIsoOfHomeomorph_eq_orientationSheafStalkIsoOfIsHomeomorph]
  exact (orientationSheafStalkEndOfIsHomeomorph_def k I _ _ x hφx).symm

/-- The stalk endomorphism of the identity of `M` is the identity. -/
@[simp]
theorem orientationSheafStalkEndOfHomeomorph_refl (x : M) (hx : Homeomorph.refl M x = x) :
    orientationSheafStalkEndOfHomeomorph k I (Homeomorph.refl M) x hx = 𝟙 _ := by
  simp only [orientationSheafStalkEndOfHomeomorph_eq_orientationSheafStalkEndOfIsHomeomorph,
    Homeomorph.toContinuousMap_refl, orientationSheafStalkEndOfIsHomeomorph_id]

/-- For homeomorphisms `φ, ψ : M ≃ₜ M` fixing `x`, the stalk endomorphism of `φ.trans ψ`
(`ψ ∘ φ`) at `x` is that of `φ` followed by that of `ψ`. -/
@[reassoc]
theorem orientationSheafStalkEndOfHomeomorph_trans (φ ψ : M ≃ₜ M) (x : M) (hφx : φ x = x)
    (hψx : ψ x = x) (hφψx : φ.trans ψ x = x) :
    orientationSheafStalkEndOfHomeomorph k I (φ.trans ψ) x hφψx =
      orientationSheafStalkEndOfHomeomorph k I φ x hφx ≫
        orientationSheafStalkEndOfHomeomorph k I ψ x hψx := by
  simp only [orientationSheafStalkEndOfHomeomorph_eq_orientationSheafStalkEndOfIsHomeomorph]
  rw [← orientationSheafStalkEndOfIsHomeomorph_comp k I φ.toContinuousMap φ.isHomeomorph
    ψ.toContinuousMap ψ.isHomeomorph x hφx hψx hφψx]
  simp only [Homeomorph.toContinuousMap_trans]

/-- At a point `x` of the interior `M°` fixed by a homeomorphism `φ : M ≃ₜ M`, the stalk
endomorphism `orientationSheafStalkEndOfHomeomorph` of `φ` at `x` is read through
`orientationSheafInteriorStalkIso` at `x` as the endomorphism of `Hₙ(M°, M° ∖ {x})` that the
restriction `M° ≃ₜ M°` of `φ` induces, `n = dim E`. -/
@[reassoc]
theorem orientationSheafStalkEndOfHomeomorph_comp_orientationSheafInteriorStalkIso_hom
    (φ : M ≃ₜ M) (x : I.interior M) (hφx : φ x = x) :
    orientationSheafStalkEndOfHomeomorph k I φ x hφx ≫
        (orientationSheafInteriorStalkIso k M I x).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          (φ.restrictModelWithCornersInterior I I rfl).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq (Subtype.ext hφx))
          (Module.finrank ℝ E) := by
  rw [orientationSheafStalkEndOfHomeomorph_eq_orientationSheafStalkEndOfIsHomeomorph]
  refine (orientationSheafStalkEndOfIsHomeomorph_comp_orientationSheafInteriorStalkIso_hom
    k I φ.toContinuousMap φ.isHomeomorph x hφx).trans ?_
  simp only [Homeomorph.isHomeomorph_homeomorph]

/-- At a point `x` of the interior `M°` fixed by a homeomorphism `φ : M ≃ₜ M`, the stalk
endomorphism `orientationSheafStalkEndOfHomeomorph` of `φ` at `x` is multiplication by an integer
`c` exactly when the restriction `M° ≃ₜ M°` of `φ` acts on `Hₙ(M°, M° ∖ {x})` as multiplication by
`c`, `n = dim E`. -/
theorem orientationSheafStalkEndOfHomeomorph_eq_zsmul_iff (φ : M ≃ₜ M) (x : I.interior M)
    (hφx : φ x = x) (c : ℤ) :
    orientationSheafStalkEndOfHomeomorph k I φ x hφx = c • 𝟙 _ ↔
      TauCeti.localHomologyMap (ModuleCat.of k k)
          (φ.restrictModelWithCornersInterior I I rfl).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq (Subtype.ext hφx))
          (Module.finrank ℝ E) = c • 𝟙 _ :=
  (orientationSheafInteriorStalkIso k M I x).eq_zsmul_id_iff_of_comp_hom_eq_hom_comp
    (orientationSheafStalkEndOfHomeomorph_comp_orientationSheafInteriorStalkIso_hom k I φ x hφx) c

/-- At a point `p` of the interior `M°` with `f p = q` in the interior `N°` and in an open set `V`
of `N`, the germ at `q` of the image under `orientationSheafPushforwardIsoOfIsHomeomorph` of a
section over `f⁻¹ V`, read in `Hₙ(N, N ∖ {q})` through `orientationSheafStalkIsoOfMemInterior`, is
the germ of the section at `p`, read in `Hₙ(M, M ∖ {p})` in the same way, followed by the map of
local homology that `f` induces, `n = dim E`. -/
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_germ_comp_localHomologyMap
    (f : C(M, N)) (hf : IsHomeomorph f) (V : Opens N) (p : I.interior M)
    (hpV : p.val ∈ (Opens.map (TopCat.ofHom f)).obj V) (q : N) (hq : f p = q) (hqV : q ∈ V)
    (hqI : q ∈ I'.interior N) :
    (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom.hom.app (Opposite.op V) ≫
        (orientationSheaf k N I').presheaf.germ V q hqV ≫
        (orientationSheafStalkIsoOfMemInterior k N I' ⟨q, hqI⟩).hom =
      (orientationSheaf k M I).presheaf.germ _ _ hpV ≫
        (orientationSheafStalkIsoOfMemInterior k M I p).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := {p.val}) (T := {q})
          (fun _ hx ↦ hf.injective ((Set.mem_singleton_iff.1 hx).trans hq.symm))
          (Module.finrank ℝ E) := by
  subst hq
  rw [orientationSheafStalkIsoOfMemInterior_hom, orientationSheafStalkIsoOfMemInterior_hom,
    Category.assoc]
  -- the restriction `M° ≃ₜ N°` of `f`
  set fI := (hf.homeomorph f).restrictModelWithCornersInterior I I' rfl
  have hcomp : (ContinuousMap.mk Subtype.val continuous_subtypeVal : C(I'.interior N, N)).comp
      fI.toContinuousMap =
      f.comp (ContinuousMap.mk Subtype.val continuous_subtypeVal : C(I.interior M, M)) :=
    ContinuousMap.ext fun x ↦
      (hf.homeomorph f).coe_restrictModelWithCornersInterior_apply I I' rfl x
  have hloc : TauCeti.localHomologyMap (ModuleCat.of k k) fI.toContinuousMap
        (S := {p}) (T := {fI p}) (fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h))
        (Module.finrank ℝ E) ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
        (Subtype.val_injective.preimage_singleton (fI p)).subset (Module.finrank ℝ E) =
      TauCeti.localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
          (Subtype.val_injective.preimage_singleton p).subset (Module.finrank ℝ E) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := {p.val}) (T := {f p})
          (fun _ hx ↦ hf.injective (Set.mem_singleton_iff.1 hx)) (Module.finrank ℝ E) :=
    (TauCeti.localHomologyMap_comp _ _ _ _ _ _).trans
      ((TauCeti.localHomologyMap_congr _ hcomp _ _).trans
        (TauCeti.localHomologyMap_comp _ _ _ _ _ _).symm)
  exact (germ_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc k I I' f hf V _ hpV _).symm.trans
    (whisker_eq _
      ((orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom_assoc
        k I I' f hf p _).trans (whisker_eq _ hloc)))

/-- `orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_germ_comp_localHomologyMap`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_germ_comp_localHomologyMap_assoc
    (f : C(M, N)) (hf : IsHomeomorph f) (V : Opens N) (p : I.interior M)
    (hpV : p.val ∈ (Opens.map (TopCat.ofHom f)).obj V) (q : N) (hq : f p = q) (hqV : q ∈ V)
    (hqI : q ∈ I'.interior N)
    {Z : ModuleCat.{w} k}
    (h : TauCeti.localHomology (ModuleCat.of k k) ({q} : Set N) (Module.finrank ℝ E) ⟶ Z) :
    (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom.hom.app (Opposite.op V) ≫
        (orientationSheaf k N I').presheaf.germ V q hqV ≫
        (orientationSheafStalkIsoOfMemInterior k N I' ⟨q, hqI⟩).hom ≫ h =
      (orientationSheaf k M I).presheaf.germ _ _ hpV ≫
        (orientationSheafStalkIsoOfMemInterior k M I p).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := {p.val}) (T := {q})
          (fun _ hx ↦ hf.injective ((Set.mem_singleton_iff.1 hx).trans hq.symm))
          (Module.finrank ℝ E) ≫ h := by
  apply reassoc_of% @orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_germ_comp_localHomologyMap
  exact hq

/-- At a point `p` of the interior `M°`, and a point `q` of the interior `N°` equal to `f p`, the
stalk isomorphism `orientationSheafStalkIsoOfIsHomeomorph` of a homeomorphism `f : M → N` at `p`,
followed by the identification of the stalks at `f p` and `q`, and read in `Hₙ(M, M ∖ {p})` and
`Hₙ(N, N ∖ {q})` through `orientationSheafStalkIsoOfMemInterior`, is the map of local homology
that `f` induces, `n = dim E`. -/
@[reassoc]
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    (f : C(M, N)) (hf : IsHomeomorph f) (p : I.interior M) (q : N) (hq : f p = q)
    (hqI : q ∈ I'.interior N) :
    (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf p).hom ≫
        eqToHom (congrArg (orientationSheaf k N I').presheaf.stalk hq) ≫
        (orientationSheafStalkIsoOfMemInterior k N I' ⟨q, hqI⟩).hom =
      (orientationSheafStalkIsoOfMemInterior k M I p).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := {p.val}) (T := {q})
          (fun _ hx ↦ hf.injective ((Set.mem_singleton_iff.1 hx).trans hq.symm))
          (Module.finrank ℝ E) := by
  subst hq
  rw [eqToHom_refl, Category.id_comp]
  refine TopCat.Presheaf.stalk_hom_ext_of_isInducing (f := TopCat.ofHom f) hf.isInducing _
    fun V hx ↦ ?_
  rw [germ_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc]
  exact orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_germ_comp_localHomologyMap k I I' f
    hf V p hx (f p) rfl hx hqI

/-- For a homeomorphism `φ : M ≃ₜ N`, a point `p` of the interior `M°` and a point `q` of
the interior `N°` equal to `φ p`: the stalk isomorphism `orientationSheafStalkIsoOfHomeomorph`
at `p`, followed by the identification of the stalks at `φ p` and `q`, and read in
`Hₙ(M, M ∖ {p})` and `Hₙ(N, N ∖ {q})` through `orientationSheafStalkIsoOfMemInterior`, is the
map of local homology that `φ` induces, `n = dim E`. -/
@[reassoc]
theorem orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    (φ : M ≃ₜ N) (p : I.interior M) (q : N) (hq : φ p = q) (hqI : q ∈ I'.interior N) :
    (orientationSheafStalkIsoOfHomeomorph k I I' φ p).hom ≫
        eqToHom (congrArg (orientationSheaf k N I').presheaf.stalk hq) ≫
        (orientationSheafStalkIsoOfMemInterior k N I' ⟨q, hqI⟩).hom =
      (orientationSheafStalkIsoOfMemInterior k M I p).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {p.val}) (T := {q})
          (fun _ hx ↦ φ.injective ((Set.mem_singleton_iff.1 hx).trans hq.symm))
          (Module.finrank ℝ E) := by
  rw [orientationSheafStalkIsoOfHomeomorph_eq_orientationSheafStalkIsoOfIsHomeomorph]
  exact orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom k
    I I' φ.toContinuousMap φ.isHomeomorph p q hq hqI

section Boundaryless

/-! ### Manifolds without boundary

For `M` and `N` without boundary for the models `I` and `I'`, and also charted on `E` itself,
`orientationSheafIsoOfBoundarylessManifold` reads the orientation sheaves through the local
homology `Hₙ(M, M ∖ K; k)`, and the stalk isomorphism of a homeomorphism becomes the map of local
homology that it induces. The charts on `E` need not be related to `I` and `I'`. -/

variable [BoundarylessManifold I M] [BoundarylessManifold I' N] [ChartedSpace E M]
  [ChartedSpace E N]

/-- **The stalk isomorphism of a homeomorphism is the map of local homology.** For manifolds `M`
and `N` without boundary and a homeomorphism `f : M → N`, read the stalks of the orientation
sheaves at `x` and at `f x` as `Hₙ(M, M ∖ {x}; k)` and `Hₙ(N, N ∖ {f x}; k)`, through
`orientationSheafStalkLocalHomologyIso`. Then `orientationSheafStalkIsoOfIsHomeomorph` at `x` is
the map of local homology that `f` induces, `n = dim E`. -/
@[reassoc]
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkLocalHomologyIso_hom
    (f : C(M, N)) (hf : IsHomeomorph f) (x : M) :
    (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom ≫
        (orientationSheafStalkLocalHomologyIso k N I' (f x)).hom =
      (orientationSheafStalkLocalHomologyIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := {x}) (T := {f x})
          (fun _ hy ↦ hf.injective hy) (Module.finrank ℝ E) := by
  -- `x` and `f x` as points of the interiors, which are all of `M` and `N`
  let x' : I.interior M := ⟨x, by simp [ModelWithCorners.interior_eq_univ]⟩
  have hfx : f x ∈ I'.interior N := by simp [ModelWithCorners.interior_eq_univ]
  rw [← orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso k I x',
    ← orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso k I'
      ⟨f x, hfx⟩]
  have h :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom k I I'
      f hf x' (f x) rfl hfx
  rwa [eqToHom_refl, Category.id_comp] at h

/-- For a homeomorphism `φ : M ≃ₜ N` of manifolds without boundary, read the stalks of the
orientation sheaves at `x` and at `φ x` as `Hₙ(M, M ∖ {x}; k)` and `Hₙ(N, N ∖ {φ x}; k)`, through
`orientationSheafStalkLocalHomologyIso`. Then `orientationSheafStalkIsoOfHomeomorph` at `x` is the
map of local homology that `φ` induces, `n = dim E`. -/
@[reassoc]
theorem orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkLocalHomologyIso_hom
    (φ : M ≃ₜ N) (x : M) :
    (orientationSheafStalkIsoOfHomeomorph k I I' φ x).hom ≫
        (orientationSheafStalkLocalHomologyIso k N I' (φ x)).hom =
      (orientationSheafStalkLocalHomologyIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {x}) (T := {φ x})
          (fun _ hy ↦ φ.injective hy) (Module.finrank ℝ E) := by
  rw [orientationSheafStalkIsoOfHomeomorph_eq_orientationSheafStalkIsoOfIsHomeomorph]
  exact orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkLocalHomologyIso_hom k
    I I' φ.toContinuousMap φ.isHomeomorph x

/-- At a point `x` of a manifold `M` without boundary fixed by a homeomorphism `φ : M ≃ₜ M`,
the stalk endomorphism `orientationSheafStalkEndOfHomeomorph` of `φ` at `x` is read through
`orientationSheafStalkLocalHomologyIso` at `x` as the endomorphism of `Hₙ(M, M ∖ {x}; k)` that
`φ` induces, `n = dim E`. -/
@[reassoc]
theorem orientationSheafStalkEndOfHomeomorph_comp_orientationSheafStalkLocalHomologyIso_hom
    (φ : M ≃ₜ M) (x : M) (hφx : φ x = x) :
    orientationSheafStalkEndOfHomeomorph k I φ x hφx ≫
        (orientationSheafStalkLocalHomologyIso k M I x).hom =
      (orientationSheafStalkLocalHomologyIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {x}) (T := {x})
          (Homeomorph.preimage_singleton_subset_of_apply_eq hφx) (Module.finrank ℝ E) := by
  have hnat := eqToHom_naturality
    (fun y : M ↦ (orientationSheafStalkLocalHomologyIso k M I y).hom) hφx
  -- moving the target point `φ x` of the map of local homology to `x`
  rw [orientationSheafStalkEndOfHomeomorph_def, Category.assoc,
    ← TauCeti.localHomologyMap_comp_eqToHom _ (f := φ.toContinuousMap) (T := {φ x})
    (fun _ hy ↦ φ.injective hy) (congrArg ({·}) hφx),
    ← orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkLocalHomologyIso_hom_assoc
      k I I, hnat]


/-- **The transport and `orientationSheafIsoOfBoundarylessManifold` commute.** For a
homeomorphism `f : M → N` of manifolds without boundary, the transport
`orientationSheafPushforwardIsoOfIsHomeomorph` of the orientation sheaves followed by
`orientationSheafIsoOfBoundarylessManifold` for `N` is the pushforward along `f` of
`orientationSheafIsoOfBoundarylessManifold` for `M` followed by the transport
`orientationSheafPushforwardIso` of the sheaves of the orientation K-sheaves. -/
@[reassoc]
theorem orientationSheafIsoOfBoundarylessManifold_naturality (f : C(M, N)) (hf : IsHomeomorph f) :
    (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom ≫
        (orientationSheafIsoOfBoundarylessManifold k N I').hom =
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).map
          (orientationSheafIsoOfBoundarylessManifold k M I).hom ≫
        (orientationSheafPushforwardIso k (E := E) f hf).hom := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  have := ChartedSpace.locallyCompactSpace E (I'.interior N)
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  -- both sides are `orientationSheafPushforwardIso` for `M° → N`, the restriction `M° → N°` of
  -- `f` followed by `N° → N` on the left and `M° → M` followed by `f` on the right, by
  -- `orientationSheafPushforwardIso_hom_comp`
  set f' := (hf.homeomorph f).restrictModelWithCornersInterior I I' rfl
  have hf' : IsHomeomorph f'.toContinuousMap := by
    rw [Homeomorph.coe_toContinuousMap]; exact Homeomorph.isHomeomorph _
  have e₁ : TopCat.ofHom f'.toContinuousMap ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)) =
      TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (I.interior M))) := by
    ext; simp [f']
  have e₂ : TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)) ≫ TopCat.ofHom f =
      TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (I.interior M))) := rfl
  have h₁ := orientationSheafPushforwardIso_hom_comp k (E := E) _ hf' _
    (I'.isHomeomorph_subtypeVal_interior (M := N)) _
    (hf.comp (I.isHomeomorph_subtypeVal_interior (M := M))) e₁
  have h₂ := orientationSheafPushforwardIso_hom_comp k (E := E) _
    (I.isHomeomorph_subtypeVal_interior (M := M)) _ hf _
    (hf.comp (I.isHomeomorph_subtypeVal_interior (M := M))) e₂
  rw [← Iso.app_inv] at h₁ h₂
  have h₁' := ((Iso.eq_inv_comp _).1 h₁).symm
  have h₂' := ((Iso.eq_inv_comp _).1 h₂).symm
  rw [Iso.app_hom, TopCat.Sheaf.pushforwardCompIsoOfEq_hom_app] at h₁' h₂'
  rw [orientationSheafPushforwardIsoOfIsHomeomorph_def,
    orientationSheafIsoOfBoundarylessManifold_def, orientationSheafIsoOfBoundarylessManifold_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc]
  rw [h₂']
  -- `erw`: the `eqToHom`s left are between sheaves that agree only by unfolding
  -- `orientationSheaf` and the pushforwards, so they are identities that `rw` cannot see as such
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, h₁']
  -- the two sides differ only in the proofs of the equalities in `eqToHom`
  rfl

/-- **The transport on components at compact sets.** For a homeomorphism `f : M → N` of
manifolds without boundary, an open `U ⊆ N`, a compact `K ⊆ U` and a compact `L ⊆ f⁻¹(U)` that
contains `f⁻¹(K)`, such as `f⁻¹(K)` itself, read the sections of the orientation sheaves in the
orientation K-sheaves `K ↦ Hₙ(M, M ∖ K; k)` and `K ↦ Hₙ(N, N ∖ K; k)`, `n = dim E`, through
`orientationSheafIsoOfBoundarylessManifold`. Then `orientationSheafPushforwardIsoOfIsHomeomorph`
followed by the component at `K` is the component at `L` followed by the map
`Hₙ(M, M ∖ L; k) → Hₙ(N, N ∖ K; k)` of `f`. -/
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_kRestrict (f : C(M, N))
    (hf : IsHomeomorph f) (U : Opens N) (K : Compacts N) (hK : (K : Set N) ⊆ U) (L : Compacts M)
    (hL : (L : Set M) ⊆ (Opens.map (TopCat.ofHom f)).obj U) (hKL : f ⁻¹' K ⊆ L) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom.hom.app (Opposite.op U) ≫
        (orientationSheafIsoOfBoundarylessManifold k N I').hom.hom.app (Opposite.op U) ≫
        eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) U) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict U K hK =
      (orientationSheafIsoOfBoundarylessManifold k M I).hom.hom.app
          (Opposite.op ((Opens.map (TopCat.ofHom f)).obj U)) ≫
        eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) _) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          ((Opens.map (TopCat.ofHom f)).obj U) L hL ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op L))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f hKL (Module.finrank ℝ E) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E)).symm := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  have h := NatTrans.congr_app (congrArg InducedCategory.Hom.hom
    (orientationSheafIsoOfBoundarylessManifold_naturality k I I' f hf)) (Opposite.op U)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app] at h
  rw [TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  -- the sections over `U` of the pushforward along `f` are those over `f⁻¹ U` only by unfolding,
  -- so `reassoc_of% h` does not match the left side
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker h _).trans ?_)
  exact (Category.assoc _ _ _).trans
    (whisker_eq _ (orientationSheafPushforwardIso_hom_app_kRestrict k f hf U K hK L hL hKL))

/-- For a homeomorphism `φ : M ≃ₜ N` of manifolds without boundary, an open `U ⊆ N`, a compact
`K ⊆ U` and a compact `L ⊆ φ⁻¹(U)` that contains `φ⁻¹(K)`, read the sections of the orientation
sheaves in the orientation K-sheaves through `orientationSheafIsoOfBoundarylessManifold`. Then
`orientationSheafPushforwardIsoOfHomeomorph` followed by the component at `K` is the component at
`L` followed by the map `Hₙ(M, M ∖ L; k) → Hₙ(N, N ∖ K; k)` of `φ`, `n = dim E`. -/
theorem orientationSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict (φ : M ≃ₜ N) (U : Opens N)
    (K : Compacts N) (hK : (K : Set N) ⊆ U) (L : Compacts M)
    (hL : (L : Set M) ⊆
      (Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj U)
    (hKL : φ ⁻¹' K ⊆ L) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom.hom.app (Opposite.op U) ≫
        (orientationSheafIsoOfBoundarylessManifold k N I').hom.hom.app (Opposite.op U) ≫
        eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) U) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict U K hK =
      (orientationSheafIsoOfBoundarylessManifold k M I).hom.hom.app
          (Opposite.op
            ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj U)) ≫
        eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) _) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj U)
          L hL ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op L))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) φ.toContinuousMap hKL (Module.finrank ℝ E) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E)).symm := by
  rw [orientationSheafPushforwardIsoOfHomeomorph_def]
  -- `exact`: the preimages of `U` under `(TopCat.isoOfHomeo φ).hom` and
  -- `TopCat.ofHom φ.toContinuousMap` agree by unfolding `TopCat.isoOfHomeo`, and the proof
  -- `φ.isHomeomorph` has the type `IsHomeomorph φ.toContinuousMap` by unfolding the coercion; this
  -- lemma states the components once, so that its uses need no unfolding
  exact orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_kRestrict k I I' φ.toContinuousMap
    φ.isHomeomorph U K hK L hL hKL
end Boundaryless

end SymplecticGeometry
