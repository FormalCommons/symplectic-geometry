/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.Functors
import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Transport of orientation sheaves along homeomorphisms

Let `M` and `N` be Hausdorff spaces charted with corners on the same finite-dimensional real
normed space `E`, with models `I` and `I'`, and let `f : M → N` be a homeomorphism.
`SymplecticGeometry.orientationSheafPushforwardIsoOfIsHomeomorph` identifies the pushforward
along `f` of `orientationSheaf k M I` with `orientationSheaf k N I'`, with its definition lemma
`orientationSheafPushforwardIsoOfIsHomeomorph_def`.

A homeomorphism between spaces charted with corners on spaces of the same finite dimension maps
the interior onto the interior, even for two different models
(`IsHomeomorph.preimage_modelWithCorners_interior`). So `f` restricts to a homeomorphism
`M° → N°`, Mathlib's `Homeomorph.sets`; for a single model this is Tau Ceti's
`Homeomorph.restrictInterior`. Both orientation sheaves are pushforwards from the interiors
(`SymplecticGeometry.orientationSheaf_eq_pushforward_subtypeVal`, a form of
`orientationSheaf_def`), and the restriction commutes with the inclusions of the interiors. So the
pushforward along `f` of `orientationSheaf k M I` is the pushforward along `N° → N` of the
pushforward along `M° → N°` of the sheaf of the orientation K-sheaf of `M°` (by Tau Ceti's
`TopCat.Sheaf.pushforward_obj_of_eq_comp`), and
`orientationSheafPushforwardIso` for the restriction identifies that with the sheaf of the
orientation K-sheaf of `N°`.

`orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp` and
`orientationSheafPushforwardIsoOfIsHomeomorph_hom_id` say that the transport respects composition
and the identity. They follow from `orientationSheafPushforwardIso_hom_comp` and
`orientationSheafPushforwardIso_hom_id`, through `orientationSheafPushforwardIso_congr`.

At each point `x` of `M`, the transport induces an isomorphism
`SymplecticGeometry.orientationSheafStalkIsoOfIsHomeomorph` from the stalk at `x` of the
orientation sheaf of `M` to the stalk at `f x` of the orientation sheaf of `N`. It is the
library's `TopCat.Presheaf.stalkIsoOfPushforwardIso` for the transport, which reads the stalk
at `x` as the stalk at `f x` of the pushforward along `f` (`f` is inducing) and applies the
transport there. Its germ lemma `germ_orientationSheafStalkIsoOfIsHomeomorph_hom` and its laws
`orientationSheafStalkIsoOfIsHomeomorph_hom_id` and
`orientationSheafStalkIsoOfIsHomeomorph_hom_comp` follow from the general ones for
`TopCat.Presheaf.stalkIsoOfPushforwardIso` and from the identity and composition laws of the
transport.

At a point `x` of the interior `M°`,
`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom` reads the
stalk isomorphism through `orientationSheafInteriorStalkIso` at `x` and at the image of `x` in
`N°`: it is the map `Hₙ(M°, M° ∖ {x}) → Hₙ(N°, N° ∖ {f x})` that the restriction `M° → N°` of `f`
induces, `n = dim E`. On a germ over `f⁻¹ V` both sides are components on `{x}` of sections,
and `orientationSheafPushforwardIso_hom_app_kRestrict` for the restriction `M° → N°` compares
them.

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

/-- The orientation sheaf of `M` is the pushforward along the inclusion `M° → M` of the sheaf of
the orientation K-sheaf of the interior `M°`. This is `orientationSheaf_def`, with the inclusion
written as `ContinuousMap.subtypeVal` from `TopCat.of M°`. -/
theorem orientationSheaf_eq_pushforward_subtypeVal :
    orientationSheaf k M I =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)) := by
  -- `exact`: `Opens.inclusion'` of the interior is `ContinuousMap.subtypeVal` up to unfolding
  exact orientationSheaf_def k M I

/-- For a homeomorphism `f : M → N`, the pushforward along `f` of the orientation sheaf of `M` is
isomorphic to the orientation sheaf of `N`, through `orientationSheafPushforwardIso` for the
homeomorphism `M° → N°` that `f` restricts to. -/
def orientationSheafPushforwardIsoOfIsHomeomorph (f : C(M, N)) (hf : IsHomeomorph f) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom f)).obj (orientationSheaf k M I) ≅
      orientationSheaf k N I' :=
  haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
  haveI := ChartedSpace.locallyCompactSpace E (I'.interior N)
  (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).mapIso
      (eqToIso (orientationSheaf_eq_pushforward_subtypeVal k I)) ≪≫
    eqToIso ((TopCat.Sheaf.pushforward_obj_of_eq_comp rfl _).symm.trans
      (TopCat.Sheaf.pushforward_obj_of_eq_comp (by ext; simp) _
        (f := TopCat.ofHom ((hf.homeomorph f).sets ((hf.homeomorph f).isHomeomorph
          |>.preimage_modelWithCorners_interior I I' rfl).symm).toContinuousMap)
        (g := TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N))))) ≪≫
    (TopCat.Sheaf.pushforward _ (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)))).mapIso
      (orientationSheafPushforwardIso k (E := E)
        ((hf.homeomorph f).sets ((hf.homeomorph f).isHomeomorph
          |>.preimage_modelWithCorners_interior I I' rfl).symm).toContinuousMap
        (by rw [Homeomorph.coe_toContinuousMap]; exact Homeomorph.isHomeomorph _)) ≪≫
    eqToIso (orientationSheaf_eq_pushforward_subtypeVal k I').symm

/-- The isomorphism `orientationSheafPushforwardIsoOfIsHomeomorph` writes both orientation sheaves
as pushforwards from the interiors, and applies the pushforward along `N° → N` of
`orientationSheafPushforwardIso` for the restriction `M° → N°` of `f`. -/
theorem orientationSheafPushforwardIsoOfIsHomeomorph_def (f : C(M, N)) (hf : IsHomeomorph f) :
    orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      haveI := ChartedSpace.locallyCompactSpace E (I'.interior N)
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).mapIso
          (eqToIso (orientationSheaf_eq_pushforward_subtypeVal k I)) ≪≫
        eqToIso ((TopCat.Sheaf.pushforward_obj_of_eq_comp rfl _).symm.trans
          (TopCat.Sheaf.pushforward_obj_of_eq_comp (by ext; simp) _
            (f := TopCat.ofHom ((hf.homeomorph f).sets ((hf.homeomorph f).isHomeomorph
              |>.preimage_modelWithCorners_interior I I' rfl).symm).toContinuousMap)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N))))) ≪≫
        (TopCat.Sheaf.pushforward _
            (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)))).mapIso
          (orientationSheafPushforwardIso k (E := E)
            ((hf.homeomorph f).sets ((hf.homeomorph f).isHomeomorph
              |>.preimage_modelWithCorners_interior I I' rfl).symm).toContinuousMap
            (by rw [Homeomorph.coe_toContinuousMap]; exact Homeomorph.isHomeomorph _)) ≪≫
        eqToIso (orientationSheaf_eq_pushforward_subtypeVal k I').symm :=
  (rfl)

/-- **The transport respects composition.** For homeomorphisms `f : M → N` and `g : N → P`, the
isomorphism for `g ∘ f` is the pushforward along `g` of the isomorphism for `f` followed by the
isomorphism for `g`. -/
@[reassoc]
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp {P : Type w}
    [TopologicalSpace P] [T2Space P] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E H'') [ChartedSpace H'' P] (f : C(M, N)) (hf : IsHomeomorph f)
    (g : C(N, P)) (hg : IsHomeomorph g) :
    (orientationSheafPushforwardIsoOfIsHomeomorph k I I'' (g.comp f) (hg.comp hf)).hom =
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom g)).map
          (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom ≫
        (orientationSheafPushforwardIsoOfIsHomeomorph k I' I'' g hg).hom := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  have := ChartedSpace.locallyCompactSpace E (I'.interior N)
  have := ChartedSpace.locallyCompactSpace E (I''.interior P)
  -- the restrictions of `f` and `g` to the interiors
  let f' : I.interior M ≃ₜ I'.interior N := (hf.homeomorph f).sets
    ((hf.homeomorph f).isHomeomorph.preimage_modelWithCorners_interior I I' rfl).symm
  let g' : I'.interior N ≃ₜ I''.interior P := (hg.homeomorph g).sets
    ((hg.homeomorph g).isHomeomorph.preimage_modelWithCorners_interior I' I'' rfl).symm
  have hf' : IsHomeomorph f'.toContinuousMap := by
    rw [Homeomorph.coe_toContinuousMap]; exact f'.isHomeomorph
  have hg' : IsHomeomorph g'.toContinuousMap := by
    rw [Homeomorph.coe_toContinuousMap]; exact g'.isHomeomorph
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
    Category.assoc, eqToHom_trans_assoc]
  rw [orientationSheafPushforwardIso_hom_comp k _ hf' _ hg', key]
  -- `erw`: the source of the composite is a pushforward along a composite of restrictions, which
  -- is the iterated pushforward only by definition
  erw [Functor.map_comp]
  simp only [TopCat.ofHom_comp, Category.assoc, Functor.comp_obj, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  -- the two sides differ only in the proofs of the equalities in `eqToHom`
  rfl

/-- **The transport respects the identity.** The isomorphism for the identity of `M` is the
identity. -/
@[simp]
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
@[reassoc (attr := simp)]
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

/-- **The stalk isomorphism respects the identity.** The stalk isomorphism of the identity of `M`
is the identity. -/
@[simp]
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_id (hid : IsHomeomorph (ContinuousMap.id M))
    (x : M) :
    (orientationSheafStalkIsoOfIsHomeomorph k I I (ContinuousMap.id M) hid x).hom = 𝟙 _ := by
  rw [orientationSheafStalkIsoOfIsHomeomorph_def]
  refine TopCat.Presheaf.stalkIsoOfPushforwardIso_hom_id (X := TopCat.of M) _ _ _ ?_ x
  rw [Functor.mapIso_hom, orientationSheafPushforwardIsoOfIsHomeomorph_hom_id]
  exact (TopCat.Sheaf.forget _ _).map_id _

/-- **The stalk isomorphism respects composition.** For homeomorphisms `f : M → N` and
`g : N → P`, the stalk isomorphism of `g ∘ f` at `x` is that of `f` at `x` followed by that of
`g` at `f x`. -/
@[reassoc]
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_comp {P : Type w}
    [TopologicalSpace P] [T2Space P] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E H'') [ChartedSpace H'' P] (f : C(M, N)) (hf : IsHomeomorph f)
    (g : C(N, P)) (hg : IsHomeomorph g) (x : M) :
    (orientationSheafStalkIsoOfIsHomeomorph k I I'' (g.comp f) (hg.comp hf) x).hom =
      (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I' I'' g hg (f x)).hom := by
  rw [orientationSheafStalkIsoOfIsHomeomorph_def, orientationSheafStalkIsoOfIsHomeomorph_def,
    orientationSheafStalkIsoOfIsHomeomorph_def]
  refine TopCat.Presheaf.stalkIsoOfPushforwardIso_hom_comp (f := TopCat.ofHom f)
    (g := TopCat.ofHom g) _ _ _ _ _ _ ?_ x
  rw [Functor.mapIso_hom,
    orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp k I I' I'' f hf g hg]
  -- `exact`: the presheaf of the sheaf pushforward of a morphism is the presheaf pushforward of
  -- its presheaf only by unfolding
  exact (TopCat.Sheaf.forget _ _).map_comp _ _

/-- At a point `x` of the interior `M°`, the stalk isomorphism
`orientationSheafStalkIsoOfIsHomeomorph` of a homeomorphism `f : M → N`, read through
`orientationSheafInteriorStalkIso` at `x` and at the image of `x` in `N°`, is the map
`Hₙ(M°, M° ∖ {x}) → Hₙ(N°, N° ∖ {f x})` that the restriction `M° → N°` of `f` induces,
`n = dim E`. -/
@[reassoc]
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom
    (f : C(M, N)) (hf : IsHomeomorph f) (x : I.interior M) :
    (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).hom ≫
        (orientationSheafInteriorStalkIso k N I' ((hf.homeomorph f).sets
          ((hf.homeomorph f).isHomeomorph.preimage_modelWithCorners_interior I I' rfl).symm
            x)).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) ((hf.homeomorph f).sets
            ((hf.homeomorph f).isHomeomorph.preimage_modelWithCorners_interior I I' rfl).symm
              ).toContinuousMap
          (S := {x}) (fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h))
          (Module.finrank ℝ E) := by
  refine TopCat.Presheaf.stalk_hom_ext_of_isInducing (f := TopCat.ofHom f) hf.isInducing _
    fun V hx ↦ ?_
  -- the image of `x` in `N°` is the point `f x` of `N` only by unfolding `Homeomorph.sets`, so
  -- the composites below are well typed only up to unfolding, which `rw` does not do: they are
  -- reassociated by hand and rewritten with `erw`
  refine (germ_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc k I I' f hf V x hx _).trans ?_
  erw [germ_orientationSheafInteriorStalkIso_hom_assoc]
  refine (Category.assoc _ _ _).trans ?_
  erw [germ_orientationSheafInteriorStalkIso_hom]
  rw [orientationSheafPushforwardIsoOfIsHomeomorph_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, eqToHom_map]
  -- `erw`: a composite of morphisms of sheaves is the composite of the morphisms of presheaves
  -- only by unfolding the full subcategory of sheaves
  erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.comp_app]
  simp only [TopCat.Sheaf.eqToHom_hom_app]
  -- the `eqToHom`s between the two descriptions of the sections of the orientation sheaves cancel
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- the component over `V` of the pushforward along `N° → N` is the component over `V ∩ N°`
  erw [orientationSheafPushforwardIso_hom_app_kRestrict_assoc k (E := E) (L := {x})]
  case hL => exact Set.singleton_subset_iff.2 hx
  case hKL => exact fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h)
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  -- the two sides differ only in the proofs of the equalities in `eqToHom`
  rfl

end SymplecticGeometry
