/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import SymplecticGeometry.Topology.Category.TopCat.RestrictPreimage
public import SymplecticGeometry.AlgebraicTopology.Singular.Subdivision.Small
public import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Category.TopCat.Opens
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import TauCeti.Topology.Category.TopCat.Subspace

/-!
# Restriction and pullback of twisted cochains between subsets

Tau Ceti's `TauCeti.LocalCoefficientSystem.subsetCochainComplexPullback` restricts singular
cochains with values in a local system `L` from a subset `B` of a space to a subset `A ⊆ B`. This
file names the cochain complex of a subset with values in the restriction of `L`,
`TauCeti.LocalCoefficientSystem.restrictCochainComplex`, and shows that these restrictions form
a functor of the subset: restriction from a subset to itself is the identity, and two
restrictions compose to one. It also shows that these restrictions commute with the coefficient
maps of a morphism of local systems. All three follow from the evaluation lemma
`TauCeti.LocalCoefficientSystem.subsetCochainComplexPullback_eval`. For equal subsets, the
identification `eqToHom` of their cochain complexes commutes with restriction
(`subsetCochainComplexPullback_comp_eqToHom`,
`cochainComplexPullback_subtypeVal_comp_eqToHom`).

More generally, for a continuous map `f : Y ⟶ X` and subsets `A` of `X` and `B` of `Y` with
`B ⊆ f ⁻¹' A`, `TauCeti.LocalCoefficientSystem.restrictCochainComplexPullback` pulls the cochains of
`A` with values in `L` back to cochains of `B` with values in the pullback of `L` along `f`,
along the restriction `TopCat.restrictMapsTo` of `f`. It commutes with the
coefficient maps of a morphism of local systems, with the restrictions between subsets on
both sides and with the identifications `eqToHom` of equal subsets
(`restrictCochainComplexPullback_comp_eqToHom`), is the restriction between subsets for `f = 𝟙 X`,
and is compatible with composition of maps, up to Tau Ceti's identifications
`TauCeti.LocalCoefficientSystem.pullbackIdIso` and `TauCeti.LocalCoefficientSystem.pullbackCompIso`
of pulled back systems. Its definition follows Tau Ceti's `subsetCochainComplexPullback`, and
these lemmas are proved, like those above, from its evaluation lemma
`TauCeti.LocalCoefficientSystem.restrictCochainComplexPullback_eval`.

Pullback of cochains along an isomorphism of spaces is an isomorphism
(`TauCeti.LocalCoefficientSystem.isIso_cochainComplexPullback_of_isIso`): it is a split
monomorphism, by Tau Ceti's `cochainComplexPullback_comp_eqToHom` applied to the inverse, and an
epimorphism, by Tau Ceti's `epi_cochainComplexPullback`. For the inclusion of the open set `⊤`
into `X`, this identifies the cochains of `X` with those of `⊤`,
`TauCeti.LocalCoefficientSystem.restrictCochainComplexTopIso`, naturally in the local system.

Finally, `TauCeti.LocalCoefficientSystem.restrictCochainComplexValue` evaluates a cochain of a
subset `A` on a singular simplex of `X` whose image lies in `A`, through the unique simplex of `A`
that it comes from (`restrictCochainComplexValue_eq`). Unlike `cochainComplexEval`, it compares
cochains of different subsets on the same simplex of `X`: restriction to a smaller subset keeps
these values (`restrictCochainComplexValue_subsetCochainComplexPullback`).
-/

public section

open CategoryTheory
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} R X)

/-- The singular cochains of a subset `A` of `X`, with values in the restriction of `L` to `A`:
the source and target of `subsetCochainComplexPullback`. -/
noncomputable abbrev restrictCochainComplex (A : Set X) :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).cochainComplex

/-- Restricting cochains from `B` to `A ⊆ B` is pulling them back along the inclusion of `A` into
`B`, followed by the coefficient map that identifies the pullback of `L|B` to `A` with `L|A`. -/
lemma subsetCochainComplexPullback_eq {A B : Set X} (h : A ⊆ B) :
    subsetCochainComplexPullback L h =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.inclusion h)) _ ≫
        cochainComplexCoefficientMap
          ((pullbackCompIso (TopCat.ofHom (ContinuousMap.inclusion h)).hom
            (TopCat.ofHom (ContinuousMap.subtypeVal B)).hom).inv.app L) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  -- The composite is applied to `c` one map at a time, as `cochainComplexCoefficientMap_eval`
  -- expects; `rw` cannot split it, since the two restrictions of `L` to `A` only agree up to
  -- unfolding.
  refine (subsetCochainComplexPullback_eval L h n c σ).trans (Eq.symm ?_)
  refine (cochainComplexCoefficientMap_eval _ n _ σ).trans ?_
  rw [pullbackCompIso_inv_app_app]
  exact cochainComplexPullback_eval _ _ n c σ

/-- Restricting cochains from a subset to itself is the identity. -/
@[simp]
lemma subsetCochainComplexPullback_refl (A : Set X) :
    subsetCochainComplexPullback L (subset_refl A) = 𝟙 _ := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [subsetCochainComplexPullback_eval]
  -- The inclusion of `A` into itself sends `σ` to `σ` once `ContinuousMap.inclusion` is unfolded.
  rfl

/-- Restricting cochains from `C` to `B` and then to `A` is restricting them from `C` to `A`. -/
@[reassoc (attr := simp)]
lemma subsetCochainComplexPullback_comp {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    subsetCochainComplexPullback L hBC ≫ subsetCochainComplexPullback L hAB =
      subsetCochainComplexPullback L (hAB.trans hBC) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, subsetCochainComplexPullback_eval,
    subsetCochainComplexPullback_eval, subsetCochainComplexPullback_eval]
  -- The two composed inclusions are the inclusion of `A` into `C` once unfolded.
  rfl

/-- Restriction of cochains commutes with the identifications `eqToHom` of the cochain complexes
of equal subsets. -/
lemma subsetCochainComplexPullback_comp_eqToHom {A A' B B' : Set X} (hA : A = A') (hB : B = B')
    (h : A ⊆ B) (h' : A' ⊆ B') :
    subsetCochainComplexPullback L h ≫ eqToHom (congrArg L.restrictCochainComplex hA) =
      eqToHom (congrArg L.restrictCochainComplex hB) ≫ subsetCochainComplexPullback L h' := by
  subst hA hB
  simp

/-- Restriction of the cochains of `X` to a subset commutes with the identification `eqToHom` of
the cochain complexes of equal subsets. -/
lemma cochainComplexPullback_subtypeVal_comp_eqToHom {A A' : Set X} (hA : A = A') :
    cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal A)) L ≫
        eqToHom (congrArg L.restrictCochainComplex hA) =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal A')) L := by
  subst hA
  simp

variable {L} in
/-- Restriction of cochains from `B` to `A ⊆ B` is natural in the local coefficient system: it
commutes with the coefficient maps of the restrictions of `η` to `B` and to `A`. -/
@[reassoc]
lemma subsetCochainComplexPullback_coefficient_naturality
    {K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) {A B : Set X} (h : A ⊆ B) :
    cochainComplexCoefficientMap
          ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).map η) ≫
        subsetCochainComplexPullback K h =
      subsetCochainComplexPullback L h ≫ cochainComplexCoefficientMap
        ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).map η) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, subsetCochainComplexPullback_eval,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, cochainComplexCoefficientMap_eval,
    cochainComplexCoefficientMap_eval, subsetCochainComplexPullback_eval, pullback_map_app,
    pullback_map_app]
  -- The initial vertex of the image of `σ` in `B` is the image of the initial vertex of `σ`.
  rfl

section Along

variable {L} {Y : TopCat.{v}} (f : Y ⟶ X)

variable (L) in
/-- Pullback of cochains with values in `L` along a continuous map `f : Y ⟶ X`, from a subset `A`
of `X` to a subset `B` of `Y` that `f` maps into `A`: pullback along the restriction
`TopCat.restrictMapsTo` of `f`, read in the restriction to `B` of the pullback of
`L` along `f`.
For `f = 𝟙 X` it is `subsetCochainComplexPullback` up to the identification of `L` with its
pullback along the identity (`restrictCochainComplexPullback_id`). -/
noncomputable def restrictCochainComplexPullback {A : Set X} {B : Set Y} (h : B ⊆ f ⁻¹' A) :
    restrictCochainComplex L A ⟶ restrictCochainComplex ((pullback f.hom).obj L) B :=
  cochainComplexPullback (TopCat.restrictMapsTo f ((Set.mapsTo_preimage f A).mono_left h)) _ ≫
    cochainComplexCoefficientMap
      ((pullbackCompIso (TopCat.restrictMapsTo f ((Set.mapsTo_preimage f A).mono_left h)).hom
        (ContinuousMap.subtypeVal A)).inv.app L) ≫
    cochainComplexCoefficientMap
      ((pullbackCompIso (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B) f.hom).hom.app L)

/-- Pulling a cochain back along `f` from `A` to `B` evaluates it on the image simplex. -/
-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp↓]
lemma restrictCochainComplexPullback_eval {A : Set X} {B : Set Y} (h : B ⊆ f ⁻¹' A) (n : ℕ)
    (c : (restrictCochainComplex L A).X n) (σ : (TopCat.toSSet.obj (TopCat.of ↥B)) _⦋n⦌) :
    @Eq (((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).obj
        (initialVertex
          ((TopCat.toSSet.map (TopCat.restrictMapsTo f ((Set.mapsTo_preimage f A).mono_left h))).app
            (Opposite.op ⦋n⦌) σ)))
      (cochainComplexEval _ n σ ((restrictCochainComplexPullback L f h).f n c))
      (cochainComplexEval _ n
        ((TopCat.toSSet.map (TopCat.restrictMapsTo f ((Set.mapsTo_preimage f A).mono_left h))).app
          _ σ) c) := by
  rw [restrictCochainComplexPullback, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    HomologicalComplex.comp_f, ModuleCat.comp_apply]
  refine (cochainComplexCoefficientMap_eval _ n _ σ).trans ?_
  -- The fibres of the two pulled back systems agree only once unfolded, so `ModuleCat.id_apply`
  -- applies by unification rather than by rewriting.
  rw [pullbackCompIso_hom_app_app]
  refine (ModuleCat.id_apply _ _).trans ((cochainComplexCoefficientMap_eval _ n _ σ).trans ?_)
  rw [pullbackCompIso_inv_app_app]
  refine (ModuleCat.id_apply _ _).trans ?_
  exact cochainComplexPullback_eval _ _ n c σ

/-- Pullback of cochains along `f` from `A` to `B` is natural in the local coefficient system: it
commutes with the coefficient maps of the restriction of `η` to `A` and of the restriction to `B`
of the pullback of `η` along `f`. -/
@[reassoc]
lemma restrictCochainComplexPullback_coefficient_naturality
    {K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) {A : Set X} {B : Set Y}
    (h : B ⊆ f ⁻¹' A) :
    cochainComplexCoefficientMap
          ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).map η) ≫
        restrictCochainComplexPullback K f h =
      restrictCochainComplexPullback L f h ≫ cochainComplexCoefficientMap
        ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).map
          ((pullback f.hom).map η)) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, restrictCochainComplexPullback_eval,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, cochainComplexCoefficientMap_eval,
    cochainComplexCoefficientMap_eval, restrictCochainComplexPullback_eval, pullback_map_app,
    pullback_map_app, pullback_map_app]
  rfl

variable (L)

/-- Restricting cochains of `X` to `A` and then pulling them back along `f` to `B` is pulling
them back along `f` to `Y` and then restricting them to `B`. -/
@[reassoc (attr := simp)]
lemma cochainComplexPullback_comp_restrictCochainComplexPullback {A : Set X} {B : Set Y}
    (h : B ⊆ f ⁻¹' A) :
    cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal A)) L ≫
        restrictCochainComplexPullback L f h =
      cochainComplexPullback f L ≫
        cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal B)) _ := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, restrictCochainComplexPullback_eval,
    HomologicalComplex.comp_f, ModuleCat.comp_apply]
  -- Both simplices of `X` below are the image of `σ` under `f` once unfolded.
  exact (cochainComplexPullback_eval (TopCat.ofHom (ContinuousMap.subtypeVal A)) L n c _).trans
    ((cochainComplexPullback_eval f L n c _).symm.trans
      (cochainComplexPullback_eval (TopCat.ofHom (ContinuousMap.subtypeVal B)) _ n _ σ).symm)

/-- Restricting cochains from `A'` to `A ⊆ A'` and then pulling them back along `f` to `B` is
pulling them back from `A'` to `B`. -/
@[reassoc (attr := simp)]
lemma subsetCochainComplexPullback_comp_restrictCochainComplexPullback {A A' : Set X} {B : Set Y}
    (hA : A ⊆ A') (h : B ⊆ f ⁻¹' A) :
    subsetCochainComplexPullback L hA ≫ restrictCochainComplexPullback L f h =
      restrictCochainComplexPullback L f (h.trans (Set.preimage_mono hA)) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, restrictCochainComplexPullback_eval,
    subsetCochainComplexPullback_eval, restrictCochainComplexPullback_eval]
  -- `rw [← TopCat.restrictMapsTo_comp_ofHom_inclusion]` fails here, since the type of
  -- the value of a cochain depends on the simplex; that lemma holds by `rfl`, and so does this.
  rfl

/-- Pulling cochains back along `f` from `A` to `B` and then restricting them to `B' ⊆ B` is
pulling them back from `A` to `B'`. -/
@[reassoc (attr := simp)]
lemma restrictCochainComplexPullback_comp_subsetCochainComplexPullback {A : Set X}
    {B B' : Set Y} (h : B ⊆ f ⁻¹' A) (hB : B' ⊆ B) :
    restrictCochainComplexPullback L f h ≫ subsetCochainComplexPullback _ hB =
      restrictCochainComplexPullback L f (hB.trans h) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, subsetCochainComplexPullback_eval,
    restrictCochainComplexPullback_eval, restrictCochainComplexPullback_eval]
  -- `rw [← TopCat.ofHom_inclusion_comp_restrictMapsTo]` fails here, since the type of
  -- the value of a cochain depends on the simplex; that lemma holds by `rfl`, and so does this.
  rfl

/-- Pullback of cochains along `f` commutes with the identifications `eqToHom` of the cochain
complexes of equal subsets, on both sides. -/
lemma restrictCochainComplexPullback_comp_eqToHom {A A' : Set X} {B B' : Set Y} (hA : A = A')
    (hB : B = B') (h : B ⊆ f ⁻¹' A) (h' : B' ⊆ f ⁻¹' A') :
    restrictCochainComplexPullback L f h ≫
        eqToHom (congrArg ((pullback f.hom).obj L).restrictCochainComplex hB) =
      eqToHom (congrArg L.restrictCochainComplex hA) ≫ restrictCochainComplexPullback L f h' := by
  subst hA hB
  simp

/-- Pullback along the identity from `A` to `B ⊆ A` is restriction from `A` to `B`, followed by
the identification of `L` with its pullback along the identity. -/
lemma restrictCochainComplexPullback_id {A B : Set X} (h : B ⊆ A) :
    restrictCochainComplexPullback L (𝟙 X) h =
      subsetCochainComplexPullback L h ≫ cochainComplexCoefficientMap
        ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).map
          ((pullbackIdIso (R := R) X).inv.app L)) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, cochainComplexCoefficientMap_eval,
    pullback_map_app, pullbackIdIso_inv_app_app]
  -- `L` and its pullback along the identity agree only once unfolded, so the evaluation lemmas
  -- and `ModuleCat.id_apply` apply by unification rather than by rewriting.
  refine (restrictCochainComplexPullback_eval _ _ n c σ).trans
    (Eq.trans ?_ (ModuleCat.id_apply _ _).symm)
  rw [subsetCochainComplexPullback_eval]
  -- `rw [TopCat.restrictMapsTo_id]` finds the map here, but its motive is not type
  -- correct, since the type of the value of a cochain depends on the simplex; that lemma holds by
  -- `rfl`, and so does this.
  rfl

/-- Pullback along a composite `f ≫ g`, from `A` to `C`, read in the coefficients pulled back
along `g` and then along `f`, is pullback along `g` from `A` to `B` followed by pullback along
`f` from `B` to `C`. -/
@[reassoc]
lemma restrictCochainComplexPullback_comp {Z : TopCat.{v}} (g : X ⟶ Z)
    (L : LocalCoefficientSystem.{u, v, w} R Z) {A : Set Z} {B : Set X} {C : Set Y}
    (hB : B ⊆ g ⁻¹' A) (hC : C ⊆ f ⁻¹' B) :
    restrictCochainComplexPullback L (f ≫ g) (hC.trans (Set.preimage_mono hB)) ≫
        cochainComplexCoefficientMap
          ((pullback (X := TopCat.of ↥C) (ContinuousMap.subtypeVal C)).map
            ((pullbackCompIso f.hom g.hom).hom.app L)) =
      restrictCochainComplexPullback L g hB ≫ restrictCochainComplexPullback _ f hC := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, cochainComplexCoefficientMap_eval,
    pullback_map_app, pullbackCompIso_hom_app_app]
  -- The two pullbacks of `L` agree only once unfolded, so the evaluation lemma and
  -- `ModuleCat.id_apply` apply by unification rather than by rewriting.
  refine (ModuleCat.id_apply _ _).trans ((restrictCochainComplexPullback_eval _ _ n c σ).trans
    (Eq.trans ?_ (restrictCochainComplexPullback_eval (L := (pullback g.hom).obj L) f hC n
      ((restrictCochainComplexPullback L g hB).f n c) σ).symm))
  rw [restrictCochainComplexPullback_eval]
  -- `rw [TopCat.restrictMapsTo_comp]` fails here, since the type of the value of a
  -- cochain depends on the simplex; that lemma holds by `rfl`, and so does this.
  rfl

end Along

/-! ### Pullback along an isomorphism, and the cochains of the whole space -/

section Iso

open TopologicalSpace

variable {Y : TopCat.{v}}

/-- Pullback of cochains along an isomorphism of spaces is an isomorphism of cochain complexes. -/
instance isIso_cochainComplexPullback_of_isIso (f : Y ⟶ X) [IsIso f] :
    IsIso (cochainComplexPullback f L) := by
  have e : (pullback (inv f).hom).obj ((pullback f.hom).obj L) =
      (pullback (TopCat.Hom.hom (𝟙 X))).obj L := by
    rw [← pullback_obj_comp, ← TopCat.hom_comp, IsIso.inv_hom_id]
  have h := cochainComplexPullback_comp_eqToHom (IsIso.inv_hom_id f) L e
  rw [cochainComplexPullback_id] at h
  have : IsSplitMono (cochainComplexPullback f L) :=
    IsSplitMono.mk' ⟨_ ≫ inv (cochainComplexCoefficientMap ((pullbackIdIso (R := R) X).inv.app L)),
      by rw [← Category.assoc, h, IsIso.hom_inv_id]⟩
  exact isIso_of_epi_of_isSplitMono _

/-- The cochain complex of `X` with values in `L` is that of the open set `⊤` with values in the
restriction of `L`: the pullback of cochains along the inclusion of `⊤` into `X`, a
homeomorphism. -/
noncomputable def restrictCochainComplexTopIso :
    L.cochainComplex ≅ L.restrictCochainComplex ((⊤ : Opens X) : Set X) :=
  -- The `hom` of Mathlib's `Opens.inclusionTopIso X` is `Opens.inclusion' ⊤`, which is this
  -- inclusion by definition.
  haveI : IsIso (TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X))) :=
    (Opens.inclusionTopIso X).isIso_hom
  asIso (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal _)) L)

@[simp]
lemma restrictCochainComplexTopIso_hom :
    (restrictCochainComplexTopIso L).hom =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal _)) L :=
  (rfl)

/-- The identification `restrictCochainComplexTopIso` is natural in the local system. -/
@[reassoc]
lemma restrictCochainComplexTopIso_hom_naturality {K : LocalCoefficientSystem.{u, v, w} R X}
    (η : L ⟶ K) :
    cochainComplexCoefficientMap η ≫ (restrictCochainComplexTopIso K).hom =
      (restrictCochainComplexTopIso L).hom ≫ cochainComplexCoefficientMap
        ((pullback (X := TopCat.of ↥((⊤ : Opens X) : Set X)) (ContinuousMap.subtypeVal _)).map
          η) := by
  rw [restrictCochainComplexTopIso_hom, restrictCochainComplexTopIso_hom]
  exact cochainComplexPullback_coefficient_naturality _ _ η

end Iso

section Value

/-! ### Values of the cochains of a subset on simplices of `X` -/

/-- The value of a cochain `c` of a subset `A` of `X` on a singular simplex `σ` of `X` whose image
lies in `A`: the value of `c` on the singular simplex of `A` that `σ` comes from. -/
noncomputable def restrictCochainComplexValue (A : Set X) {q : ℕ} (σ : (TopCat.toSSet.obj X) _⦋q⦌)
    (hσ : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _ τ = σ) :
    (restrictCochainComplex L A).X q →ₗ[R] L.obj (initialVertex σ) :=
  (eqToHom (congrArg (fun σ ↦ L.obj (initialVertex σ)) hσ.choose_spec)).hom ∘ₗ
    cochainComplexEval _ q hσ.choose

/-- The value of a cochain of `A` on two equal simplices of `A`, transported to the same fibre. -/
private lemma eqToHom_cochainComplexEval_congr (A : Set X) {q : ℕ} {σ : (TopCat.toSSet.obj X) _⦋q⦌}
    {τ₁ τ₂ : (TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌} (e : τ₁ = τ₂)
    (h₁ : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _ τ₁ = σ)
    (h₂ : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _ τ₂ = σ)
    (c : (restrictCochainComplex L A).X q) :
    eqToHom (congrArg (fun σ ↦ L.obj (initialVertex σ)) h₁) (cochainComplexEval _ q τ₁ c) =
      eqToHom (congrArg (fun σ ↦ L.obj (initialVertex σ)) h₂) (cochainComplexEval _ q τ₂ c) := by
  subst e
  rfl

/-- The value of a cochain of `A` on a simplex `σ` of `X` is its value on any simplex of `A` that
`σ` comes from. -/
lemma restrictCochainComplexValue_eq (A : Set X) {q : ℕ} (σ : (TopCat.toSSet.obj X) _⦋q⦌)
    (hσ : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _ τ = σ)
    (τ : (TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌)
    (hτ : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _ τ = σ)
    (c : (restrictCochainComplex L A).X q) :
    restrictCochainComplexValue L A σ hσ c =
      eqToHom (congrArg (fun σ ↦ L.obj (initialVertex σ)) hτ) (cochainComplexEval _ q τ c) := by
  have : Mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))) :=
    Functor.map_mono _ _
  have hinj : Function.Injective
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app (Opposite.op ⦋q⦌)) :=
    (mono_iff_injective _).1 inferInstance
  exact eqToHom_cochainComplexEval_congr L A (hinj (hσ.choose_spec.trans hτ.symm)) hσ.choose_spec
    hτ c

/-- The value of a cochain of `A` on the image in `X` of a simplex `τ` of `A` is its value on
`τ`. -/
-- Stated with the equation at the type of its right-hand side, which the type of the left-hand
-- side unfolds to only at default transparency: otherwise `simp` cannot close the equation that
-- the rewrite leaves.
@[simp]
lemma restrictCochainComplexValue_toSSet_map_app (A : Set X) {q : ℕ}
    (τ : (TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌) (c : (restrictCochainComplex L A).X q) :
    @Eq (((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).obj (initialVertex τ))
      (restrictCochainComplexValue L A _ ⟨τ, rfl⟩ c) (cochainComplexEval _ q τ c) :=
  (restrictCochainComplexValue_eq L A _ _ τ rfl c).trans
    (eq_of_heq (TauCeti.eqToHom_apply_heq _ _))

/-- The restriction of a cochain of `B` to `A ⊆ B` has the same values on the simplices of `X`
that lie in `A`. -/
@[simp]
lemma restrictCochainComplexValue_subsetCochainComplexPullback {A B : Set X} (h : A ⊆ B) {q : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋q⦌)
    (hA : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _ τ = σ)
    (c : (restrictCochainComplex L B).X q) :
    restrictCochainComplexValue L A σ hA ((subsetCochainComplexPullback L h).f q c) =
      restrictCochainComplexValue L B σ
        (TopCat.exists_toSSet_map_subtypeVal_app_eq_of_subset h hA) c := by
  obtain ⟨τ, rfl⟩ := hA
  rw [restrictCochainComplexValue_toSSet_map_app, subsetCochainComplexPullback_eval,
    restrictCochainComplexValue_eq L B _ _ _
      (TopCat.toSSet_map_subtypeVal_app_toSSet_map_inclusion_app h τ)]
  -- The two fibres agree only once unfolded, so `eqToHom_refl` does not rewrite here.
  exact (eq_of_heq (TauCeti.eqToHom_apply_heq _ _)).symm

end Value

end TauCeti.LocalCoefficientSystem

end
