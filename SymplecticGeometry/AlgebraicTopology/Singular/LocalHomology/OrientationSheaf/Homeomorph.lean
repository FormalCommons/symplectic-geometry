/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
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

For manifolds without boundary, charted on `E` with the model `𝓘(ℝ, E)`, both orientation sheaves
are read through `orientationSheafIso` as sheaves of local homology `K ↦ Hₙ(M, M ∖ K; k)`,
`n = dim E`. Then the transport is `orientationSheafPushforwardIso` for `f`
(`orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp_orientationSheafIso_hom`): both are
`orientationSheafPushforwardIso` for the inclusion of the interior of `M` into `N`, by
`orientationSheafPushforwardIso_hom_comp`. On sections, `orientationSheafPushforwardIso` followed
by the component on a compact set `K` is the map `Hₙ(M, M ∖ f⁻¹ K) → Hₙ(N, N ∖ K)` of `f`
(`orientationSheafPushforwardIso_hom_app_kRestrict`, from
`orientationSheafPushforwardIso_hom_app`). For `K = {f x}` this gives the transport on sections
read in `Hₙ(N, N ∖ {f x})`
(`orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_kRestrict_singleton`), and, through the
stalks of the sheaves of K-sheaves (`TopCat.KSheaf.stalkIso`), the stalk isomorphism at `x` as the
map `Hₙ(M, M ∖ {x}) → Hₙ(N, N ∖ {f x})` of `f`
(`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_stalkIso_hom`).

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

section Boundaryless

/-! ### Manifolds without boundary

For `M` and `N` charted on `E` itself, with the model `𝓘(ℝ, E)`, `orientationSheafIso` reads the
orientation sheaves through the local homology `Hₙ(M, M ∖ K; k)`, and the stalk isomorphism of a
homeomorphism becomes the map of local homology that it induces. -/

variable [ChartedSpace E M] [ChartedSpace E N]

/-- On sections over an open set `V ⊆ N`, followed by the component on a compact set `K ⊆ V`,
`orientationSheafPushforwardIso` for a homeomorphism `f : M → N` is the component on `f⁻¹ K` of
the section over `f⁻¹ V`, followed by the map `Hₙ(M, M ∖ f⁻¹ K) → Hₙ(N, N ∖ K)` of `f`,
`n = dim E`, where the values of the orientation K-sheaves are identified with local homology
(`TauCeti.orientationKSheaf_obj`). This is `orientationSheafPushforwardIso_hom_app` read on
sections. -/
theorem orientationSheafPushforwardIso_hom_app_kRestrict (f : C(M, N)) (hf : IsHomeomorph f)
    (V : Opens N) (K : Compacts (TopCat.of N)) (hK : (K : Set N) ⊆ V) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (orientationSheafPushforwardIso k (E := E) f hf).hom.hom.app (Opposite.op V) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict V K hK ≫
          eqToHom (by simp) =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          ((Opens.map (TopCat.ofHom f)).obj V) (Compacts.properPreimage hf.isProperMap K)
          (Set.preimage_mono hK) ≫ eqToHom (by simp) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := f ⁻¹' (K : Set N)) subset_rfl
          (Module.finrank ℝ E) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  -- the component on `K` is the germ along `K` followed by the counit, and the germ along `K`
  -- of the image of a section is the image of its germ; these are composed by terms rather than
  -- `rw`, since the presheaf of the sheaf of a K-sheaf is the presheaf of the K-sheaf only by
  -- unfolding
  have h1 := TopCat.KPresheaf.kGerm_toPresheafCounit_app
    (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj K V hK
  have h2 := TopCat.Presheaf.kGerm_toKPresheafFunctorMapApp
    (orientationSheafPushforwardIso k (E := E) f hf).hom.hom K V hK
  refine (whisker_eq _ ((eq_whisker h1.symm _).trans (Category.assoc _ _ _))).trans
    (((Category.assoc _ _ _).symm.trans ((eq_whisker h2.symm _).trans
      (Category.assoc _ _ _))).trans ?_)
  rw [orientationSheafPushforwardIso_hom_app]
  simp only [TopCat.sheafEquivKSheaf_counitIso_inv_app_hom,
    TopCat.sheafEquivKSheaf_counitIso_hom_app_hom, NatIso.isIso_inv_app]
  -- `erw`: the germ along `K` of a section of the sheaf pushforward is that of the presheaf
  -- pushforward only by unfolding, so these compositions are not seen by `simp`
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    IsIso.inv_hom_id_assoc, TopCat.Presheaf.kGerm_toKPresheafPushforwardIso_hom_app_assoc,
    TopCat.KPresheaf.kGerm_toPresheafCounit_app_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  -- the two sides differ only in the proofs of the equalities in `eqToHom`
  rfl

/-- For manifolds `M` and `N` without boundary and a homeomorphism `f : M → N`, the transport
`orientationSheafPushforwardIsoOfIsHomeomorph` read through `orientationSheafIso` on both sides is
`orientationSheafPushforwardIso` for `f`. -/
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp_orientationSheafIso_hom
    (f : C(M, N)) (hf : IsHomeomorph f) :
    (orientationSheafPushforwardIsoOfIsHomeomorph k 𝓘(ℝ, E) 𝓘(ℝ, E) f hf).hom ≫
        (orientationSheafIso k N (E := E)).hom =
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom f)).map (orientationSheafIso k M (E := E)).hom ≫
        (orientationSheafPushforwardIso k (E := E) f hf).hom := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  have := ChartedSpace.locallyCompactSpace E (𝓘(ℝ, E).interior M)
  have := ChartedSpace.locallyCompactSpace E (𝓘(ℝ, E).interior N)
  -- the restriction of `f` to the interiors
  let f' : 𝓘(ℝ, E).interior M ≃ₜ 𝓘(ℝ, E).interior N := (hf.homeomorph f).sets
    ((hf.homeomorph f).isHomeomorph.preimage_modelWithCorners_interior 𝓘(ℝ, E) 𝓘(ℝ, E) rfl).symm
  have hf' : IsHomeomorph f'.toContinuousMap := by
    rw [Homeomorph.coe_toContinuousMap]; exact f'.isHomeomorph
  rw [orientationSheafPushforwardIsoOfIsHomeomorph_def, orientationSheafIso_def,
    orientationSheafIso_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc]
  -- both sides are `orientationSheafPushforwardIso` for the inclusion `M° → N`, written as
  -- `N° → N` after the restriction of `f` and as `f` after `M° → M`
  have hc := orientationSheafPushforwardIso_hom_comp k (E := E) f'.toContinuousMap hf'
    (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior N))
    (𝓘(ℝ, E).isHomeomorph_subtypeVal_interior (M := N))
  have hc' := orientationSheafPushforwardIso_hom_comp k (E := E)
    (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior M))
    (𝓘(ℝ, E).isHomeomorph_subtypeVal_interior (M := M)) f hf
  -- `erw`: the middle `eqToHom` is an identity between two ways of writing the orientation sheaf
  -- of `N`, and the pushforwards along composites are iterated pushforwards only by unfolding
  erw [eqToHom_refl, Category.id_comp, ← hc, ← hc',
    orientationSheafPushforwardIso_congr k (E := E)
      (g := f.comp (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior M))) (by ext; simp [f']) _
      (hf.comp (𝓘(ℝ, E).isHomeomorph_subtypeVal_interior (M := M)))]
  simp only [Iso.trans_hom, eqToIso.hom]
  -- `erw`: the two pairs of `eqToHom`s compose to the same identification, written differently
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
  -- `rfl`: `erw` leaves the equality of the source of the last `eqToHom` with itself
  rfl

/-- **The transport on sections, read in local homology at a point.** For manifolds `M` and `N`
without boundary, a homeomorphism `f : M → N`, an open set `V ⊆ N` and a point `x` with
`f x ∈ V`: send a section of the orientation sheaf of `M` over `f⁻¹ V` by
`orientationSheafPushforwardIsoOfIsHomeomorph` to a section over `V`, and take its component on
`{f x}` in `Hₙ(N, N ∖ {f x}; k)`, through `orientationSheafIso`. This is the component of the
section on `{x}` in `Hₙ(M, M ∖ {x}; k)`, sent by the map of local homology that `f` induces,
`n = dim E`; the values of the orientation K-sheaves on `{x}` and `{f x}` are identified with
local homology by `TauCeti.orientationKSheaf_obj`. -/
theorem orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_kRestrict_singleton
    (f : C(M, N)) (hf : IsHomeomorph f) (V : Opens N) (x : M) (hx : f x ∈ V) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (orientationSheafPushforwardIsoOfIsHomeomorph k 𝓘(ℝ, E) 𝓘(ℝ, E) f hf).hom.hom.app
          (Opposite.op V) ≫
        (orientationSheafIso k N (E := E)).hom.hom.app (Opposite.op V) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict V {f x}
          (Set.singleton_subset_iff.2 hx) ≫ eqToHom (by simp) =
      (orientationSheafIso k M (E := E)).hom.hom.app
          (Opposite.op ((Opens.map (TopCat.ofHom f)).obj V)) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          ((Opens.map (TopCat.ofHom f)).obj V) {x} (Set.singleton_subset_iff.2 hx) ≫
          eqToHom (by simp) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := {x}) (T := {f x})
          (fun _ hy ↦ hf.injective hy) (Module.finrank ℝ E) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  have hA := congrArg (fun φ ↦ φ.hom.app (Opposite.op V))
    (orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp_orientationSheafIso_hom k (E := E) f hf)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hA
  -- the preimage of `{f x}` is `{x}`, as a compact set
  have key : ∀ (L : Compacts (TopCat.of M))
      (_ : Compacts.properPreimage hf.isProperMap ({f x} : Compacts (TopCat.of N)) = L)
      (h : (L : Set M) ⊆ (Opens.map (TopCat.ofHom f)).obj V) (h' : f ⁻¹' {f x} ⊆ L),
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          ((Opens.map (TopCat.ofHom f)).obj V)
          (Compacts.properPreimage hf.isProperMap ({f x} : Compacts (TopCat.of N)))
          (Set.preimage_mono (Set.singleton_subset_iff.2 hx)) ≫ eqToHom (by simp) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f
          (S := f ⁻¹' (({f x} : Compacts (TopCat.of N)) : Set N)) subset_rfl
          (Module.finrank ℝ E) =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          ((Opens.map (TopCat.ofHom f)).obj V) L h ≫ eqToHom (by simp) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := L) h' (Module.finrank ℝ E) := by
    rintro _ rfl _ _
    rfl
  -- `erw`: the presheaf of the sheaf of a K-sheaf is the presheaf of the K-sheaf only by unfolding
  erw [reassoc_of% hA]
  rw [orientationSheafPushforwardIso_hom_app_kRestrict k f hf V {f x},
    key {x} (Compacts.ext (by ext; simp [hf.injective.eq_iff])) (Set.singleton_subset_iff.2 hx)
      (fun _ hy ↦ hf.injective hy)]
  -- `rfl`: the component on `V` of the pushforward along `f` of a morphism of sheaves is its
  -- component on `f⁻¹ V` by definition
  rfl

/-- **The stalk isomorphism of a homeomorphism is the map of local homology.** For manifolds `M`
and `N` without boundary and a homeomorphism `f : M → N`, read the stalks of the orientation
sheaves at `x` and at `f x` as `Hₙ(M, M ∖ {x}; k)` and `Hₙ(N, N ∖ {f x}; k)`, through
`orientationSheafIso`, `TopCat.KSheaf.stalkIso` and `TauCeti.orientationKSheaf_obj`. Then
`orientationSheafStalkIsoOfIsHomeomorph` at `x` is the map of local homology that `f` induces,
`n = dim E`. -/
theorem orientationSheafStalkIsoOfIsHomeomorph_hom_comp_stalkIso_hom
    (f : C(M, N)) (hf : IsHomeomorph f) (x : M) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (orientationSheafStalkIsoOfIsHomeomorph k 𝓘(ℝ, E) 𝓘(ℝ, E) f hf x).hom ≫
        (TopCat.Presheaf.stalkFunctor _ (f x)).map (orientationSheafIso k N (E := E)).hom.hom ≫
        (TopCat.KSheaf.stalkIso (X := TopCat.of N)
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) (f x)).hom ≫ eqToHom (by simp) =
      (TopCat.Presheaf.stalkFunctor _ x).map (orientationSheafIso k M (E := E)).hom.hom ≫
        (TopCat.KSheaf.stalkIso (X := TopCat.of M)
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) x).hom ≫ eqToHom (by simp) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := {x}) (T := {f x})
          (fun _ hy ↦ hf.injective hy) (Module.finrank ℝ E) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hxU ↦ ?_
  -- every open set of `M` is the preimage of its image
  obtain ⟨V, rfl⟩ : ∃ V : Opens N, (Opens.map (TopCat.ofHom f)).obj V = U :=
    ⟨⟨f '' U, hf.isOpenMap _ U.isOpen⟩, Opens.ext (hf.injective.preimage_image _)⟩
  have e1 := germ_orientationSheafStalkIsoOfIsHomeomorph_hom k 𝓘(ℝ, E) 𝓘(ℝ, E) f hf V x hxU
  have e2 := TopCat.Presheaf.stalkFunctor_map_germ V (f x) hxU
    (orientationSheafIso k N (E := E)).hom.hom
  have e3 := TopCat.KSheaf.germ_stalkIso_hom (X := TopCat.of N)
    (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) (f x) V hxU
  have e4 := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map (TopCat.ofHom f)).obj V) x hxU
    (orientationSheafIso k M (E := E)).hom.hom
  have e5 := TopCat.KSheaf.germ_stalkIso_hom (X := TopCat.of M)
    (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) x ((Opens.map (TopCat.ofHom f)).obj V) hxU
  -- the germ lemmas reduce both sides to sections; they are composed by terms rather than `rw`,
  -- since the presheaf of the sheaf of a K-sheaf is the presheaf of the K-sheaf only by unfolding
  have hL := (Category.assoc _ _ _).symm.trans ((eq_whisker e1 _).trans
    ((Category.assoc _ _ _).trans
    (whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker e2 _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).symm.trans
        (eq_whisker e3 (eqToHom (by simp) : _ ⟶ TauCeti.localHomology (ModuleCat.of k k)
          ({f x} : Set N) (Module.finrank ℝ E)))))))))))
  have hR := (Category.assoc _ _ _).symm.trans ((eq_whisker e4 _).trans
    ((Category.assoc _ _ _).trans
    (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker e5
      (eqToHom (by simp) ≫ TauCeti.localHomologyMap (ModuleCat.of k k) f (S := {x}) (T := {f x})
        (fun _ hy ↦ hf.injective hy) (Module.finrank ℝ E)))))))
  exact hL.trans ((orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_kRestrict_singleton k f hf
    V x hxU).trans hR.symm)

end Boundaryless

end SymplecticGeometry
