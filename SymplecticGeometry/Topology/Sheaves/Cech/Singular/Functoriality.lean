/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.Basic

/-!
# Functoriality of the twisted Čech–singular double complex

This file gives the maps between the double and total complexes of
`SymplecticGeometry.Topology.Sheaves.Cech.Singular.Basic` induced by a morphism of local systems,
by a refinement of the family of opens, and by a continuous map of spaces, with their identity
and composition lemmas and their compatibility with the coaugmentations and augmentations.

## Main definitions

* `SymplecticGeometry.cechSingularBicomplexCoefficientMap U η` and
  `SymplecticGeometry.cechSingularTotalCoefficientMap U η`: for a morphism `η : L ⟶ K` of local
  systems, the maps of double and total complexes that apply, on the factor of each tuple `a`, Tau
  Ceti's `TauCeti.LocalCoefficientSystem.cochainComplexCoefficientMap` of the restriction of `η`
  to `openCoverTupleIntersection U a`. They are functorial in `η`, and the coaugmentation and the
  augmentation are natural in `η`
  (`cochainComplexCoefficientMap_comp_cechSingularCoaugmentation`,
  `cochainComplexCoefficientMap_comp_cechSingularAugmentation`), through Tau Ceti's
  `TauCeti.LocalCoefficientSystem.cochainComplexPullback_coefficient_naturality` on each factor.
* `SymplecticGeometry.cechSingularBicomplexRefinement L U V r h` and
  `SymplecticGeometry.cechSingularTotalRefinement L U V r h`: for a family `V : κ → Opens Y` and
  `r : κ → ι` with `V j ≤ U (r j)`, the maps of double and total complexes from `U` to `V` that
  restrict the factor of `r ∘ b` to the factor of `b`. They commute with the coaugmentations and
  augmentations, are the identity for `r = id`, and compose along `r ∘ s`.
* `SymplecticGeometry.cechSingularBicomplexPullback L U V f r h` and
  `SymplecticGeometry.cechSingularTotalPullback L U V f r h`: for a continuous map `f : X ⟶ Y`, a
  family `V : κ → Opens X` and `r : κ → ι` with `V j` in the preimage of `U (r j)`, the maps of
  double and total complexes from `U` with values in `L` to `V` with values in the pullback of
  `L` along `f`, that pull the factor of `r ∘ b` back to the factor of `b` along the restriction
  of `f` (`TauCeti.LocalCoefficientSystem.restrictCochainComplexPullback`). With Tau Ceti's
  `TauCeti.LocalCoefficientSystem.cochainComplexPullback` on the cochains of `Y`, they commute
  with the coaugmentations and augmentations. Along `𝟙 Y` they are the refinement maps followed by
  the coefficient maps of `TauCeti.LocalCoefficientSystem.pullbackIdIso`, and along a composite
  they compose up to the coefficient maps of `TauCeti.LocalCoefficientSystem.pullbackCompIso`.

## Implementation notes

The refinement maps, their identity and composition lemmas, and the map of total complexes
follow Tau Ceti's `TauCeti.TopCat.openCoverSingularBicomplexMap`,
`TauCeti.TopCat.openCoverSingularTotalMap` and their `_id` and `_comp` lemmas. Tau Ceti obtains its
map from the functoriality of the Čech nerve; here the map is assembled factor by factor with
`cechSingularBicomplexLift`, and it commutes with the Čech differential by
`cechSingularBicomplex_d_π`. The coefficient maps are assembled in the same way, and
`cechSingularBicomplexCoefficientMap_eq` identifies them with the image of
`cechSingularCosimplicialCoefficientMap` under the alternating coface map complex. The
pullback maps along a continuous map are built in the same way, also following
`TauCeti.TopCat.openCoverSingularBicomplexMap` and
`TauCeti.TopCat.openCoverSingularTotalMap`, which allow a map of spaces; their identity and
composition lemmas mirror Tau Ceti's `TauCeti.LocalCoefficientSystem.cochainComplexPullback_id`
and `TauCeti.LocalCoefficientSystem.cochainComplexPullback_comp`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H, for cohomology with
  local coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti TauCeti.TopCat
open scoped Simplicial

universe u v w

namespace TauCeti.TopCat

/-- If every member `V j` of a family of opens of `X` lies in the preimage under `f` of the
member `U (r j)` of a family of opens of `Y`, the intersection of the members of `V` selected by a
tuple `b` lies in the preimage of that of the members of `U` selected by `r ∘ b`. -/
lemma openCoverTupleIntersection_subset_preimage_of_le {X Y : TopCat.{u}} {ι κ : Type u}
    {U : ι → Opens Y} {V : κ → Opens X} {f : X ⟶ Y} {r : κ → ι}
    (h : ∀ j, V j ≤ (Opens.map f).obj (U (r j))) {J : Type} (b : J → κ) :
    openCoverTupleIntersection V b ⊆ f ⁻¹' openCoverTupleIntersection U (r ∘ b) :=
  fun x hx ↦ (mem_openCoverTupleIntersection U (r ∘ b) (f x)).2 fun j ↦
    h (b j) ((mem_openCoverTupleIntersection V b x).1 hx j)

/-- If every member `V j` of a family lies in the member `U (r j)` of another, the intersection
of the members of `V` selected by a tuple `b` lies in that of the members of `U` selected by
`r ∘ b`: the case `f = 𝟙 X` of `openCoverTupleIntersection_subset_preimage_of_le`, stated without
the identity, so that the sets in it are those that the restriction lemmas match. -/
lemma openCoverTupleIntersection_subset_comp_of_le {X : TopCat.{u}} {ι κ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {r : κ → ι} (h : ∀ j, V j ≤ U (r j)) {J : Type}
    (b : J → κ) :
    openCoverTupleIntersection V b ⊆ openCoverTupleIntersection U (r ∘ b) :=
  by simpa using openCoverTupleIntersection_subset_preimage_of_le (f := 𝟙 X) (by simpa using h) b

end TauCeti.TopCat

namespace SymplecticGeometry

open LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} R Y)
variable {ι : Type v} (U : ι → Opens Y)

section CoefficientMap

/-! ### Naturality in the local system -/

variable {L} {K N : LocalCoefficientSystem.{u, v, w} R Y} (η : L ⟶ K) (θ : K ⟶ N)

/-- The map of cosimplicial cochain complexes induced by a morphism `η : L ⟶ K` of local
systems: on the factor of each tuple `a`, the coefficient map of the restriction of `η` to
`openCoverTupleIntersection U a`. -/
def cechSingularCosimplicialCoefficientMap :
    cechSingularCosimplicial L U ⟶ cechSingularCosimplicial K U where
  app n := Limits.Pi.map fun a ↦ cochainComplexCoefficientMap
    ((LocalCoefficientSystem.pullback (X := TopCat.of ↥(openCoverTupleIntersection U a))
      (ContinuousMap.subtypeVal _)).map η)
  naturality m n α := by
    refine Pi.hom_ext _ _ fun b ↦ ?_
    simp [subsetCochainComplexPullback_coefficient_naturality]

/-- In each simplicial degree, the map of cosimplicial cochain complexes induced by `η` is the
product, over the tuples `a`, of the coefficient maps of the restrictions of `η` to
`openCoverTupleIntersection U a`. -/
lemma cechSingularCosimplicialCoefficientMap_app (n : SimplexCategory) :
    (cechSingularCosimplicialCoefficientMap U η).app n =
      Limits.Pi.map fun a : Fin (n.len + 1) → ι ↦ cochainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback (X := TopCat.of ↥(openCoverTupleIntersection U a))
          (ContinuousMap.subtypeVal _)).map η) := (rfl)

/-- On the factor of a tuple `a`, the map of cosimplicial cochain complexes induced by `η` is the
coefficient map of the restriction of `η` to `openCoverTupleIntersection U a`. -/
@[reassoc (attr := simp)]
lemma cechSingularCosimplicialCoefficientMap_app_π (n : SimplexCategory)
    (a : Fin (n.len + 1) → ι) :
    (cechSingularCosimplicialCoefficientMap U η).app n ≫ Pi.π _ a =
      Pi.π (fun a : Fin (n.len + 1) → ι ↦
          restrictCochainComplex L (openCoverTupleIntersection U a)) a ≫
        cochainComplexCoefficientMap
          ((LocalCoefficientSystem.pullback (X := TopCat.of ↥(openCoverTupleIntersection U a))
            (ContinuousMap.subtypeVal _)).map η) := by
  rw [cechSingularCosimplicialCoefficientMap_app, Limits.Pi.map_π]

/-- The map of double complexes induced by a morphism `η : L ⟶ K` of local systems: on the
factor of each tuple `a`, the coefficient map of the restriction of `η` to
`openCoverTupleIntersection U a` (`cechSingularBicomplexCoefficientMap_f_π`). -/
def cechSingularBicomplexCoefficientMap :
    cechSingularBicomplex L U ⟶ cechSingularBicomplex K U where
  f p := cechSingularBicomplexLift K U p fun a ↦ cechSingularBicomplexπ L U p a ≫
    cochainComplexCoefficientMap
      ((LocalCoefficientSystem.pullback (X := TopCat.of ↥(openCoverTupleIntersection U a))
        (ContinuousMap.subtypeVal _)).map η)
  comm' := by
    rintro p _ rfl
    ext b : 1
    simp only [Category.assoc, cechSingularBicomplex_d_π, cechSingularBicomplexLift_π_assoc,
      cechSingularBicomplexLift_π, Preadditive.comp_sum, Preadditive.comp_zsmul,
      cechSingularBicomplex_d_π_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
      subsetCochainComplexPullback_coefficient_naturality]

/-- On the factor of a tuple `a`, the map of double complexes induced by `η` is the coefficient
map of the restriction of `η` to `openCoverTupleIntersection U a`. -/
@[reassoc (attr := simp)]
lemma cechSingularBicomplexCoefficientMap_f_π (p : ℕ) (a : Fin (p + 1) → ι) :
    (cechSingularBicomplexCoefficientMap U η).f p ≫ cechSingularBicomplexπ K U p a =
      cechSingularBicomplexπ L U p a ≫ cochainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback (X := TopCat.of ↥(openCoverTupleIntersection U a))
          (ContinuousMap.subtypeVal _)).map η) :=
  cechSingularBicomplexLift_π K U p _ a

/-- The map of double complexes induced by `η` is the image of the map of cosimplicial cochain
complexes under `AlgebraicTopology.alternatingCofaceMapComplex`, through the identifications
`cechSingularBicomplex_eq` of source and target with the alternating coface map complexes. -/
lemma cechSingularBicomplexCoefficientMap_eq :
    cechSingularBicomplexCoefficientMap U η =
      eqToHom (cechSingularBicomplex_eq L U) ≫
        (AlgebraicTopology.alternatingCofaceMapComplex _).map
          (cechSingularCosimplicialCoefficientMap U η) ≫
        eqToHom (cechSingularBicomplex_eq K U).symm := by
  ext p a : 2
  rw [cechSingularBicomplexCoefficientMap_f_π, cechSingularBicomplexπ_eq, cechSingularBicomplexπ_eq,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
    HomologicalComplex.eqToHom_f, Category.assoc, Category.assoc, Category.assoc,
    eqToHom_trans_assoc]
  -- The remaining `eqToHom` on the right joins the column of the alternating coface map complex
  -- to the product, which are the same object; it is the identity by definition.
  exact congrArg (eqToHom (cechSingularBicomplex_X L U p) ≫ ·)
    (cechSingularCosimplicialCoefficientMap_app_π U η ⦋p⦌ a).symm

variable (L) in
/-- The identity of `L` induces the identity of the double complex. -/
@[simp]
lemma cechSingularBicomplexCoefficientMap_id :
    cechSingularBicomplexCoefficientMap U (𝟙 L) = 𝟙 _ := by
  ext p a : 2
  simp

/-- The map of double complexes induced by a composite is the composite of the maps. -/
@[reassoc]
lemma cechSingularBicomplexCoefficientMap_comp :
    cechSingularBicomplexCoefficientMap U (η ≫ θ) =
      cechSingularBicomplexCoefficientMap U η ≫ cechSingularBicomplexCoefficientMap U θ := by
  ext p a : 2
  simp [cochainComplexCoefficientMap_comp]

/-- The map of total complexes induced by a morphism `η : L ⟶ K` of local systems. -/
def cechSingularTotalCoefficientMap : cechSingularTotal L U ⟶ cechSingularTotal K U :=
  HomologicalComplex₂.total.map (cechSingularBicomplexCoefficientMap U η) (ComplexShape.up ℕ)

/-- The map of total complexes induced by `η` is the total map of the map of double
complexes. -/
lemma cechSingularTotalCoefficientMap_eq :
    cechSingularTotalCoefficientMap U η =
      HomologicalComplex₂.total.map (cechSingularBicomplexCoefficientMap U η)
        (ComplexShape.up ℕ) := (rfl)

/-- On the summand of bidegree `(p, q)`, the map of total complexes induced by `η` is the map of
double complexes in that bidegree. -/
@[reassoc (attr := simp)]
lemma ιTotal_cechSingularTotalCoefficientMap (p q n : ℕ) (h : p + q = n) :
    (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p q n h ≫
        (cechSingularTotalCoefficientMap U η).f n =
      ((cechSingularBicomplexCoefficientMap U η).f p).f q ≫
        (cechSingularBicomplex K U).ιTotal (ComplexShape.up ℕ) p q n h := by
  rw [cechSingularTotalCoefficientMap_eq, HomologicalComplex₂.ιTotal_map]

variable (L) in
/-- The identity of `L` induces the identity of the total complex. -/
@[simp]
lemma cechSingularTotalCoefficientMap_id :
    cechSingularTotalCoefficientMap U (𝟙 L) = 𝟙 _ := by
  rw [cechSingularTotalCoefficientMap_eq, cechSingularBicomplexCoefficientMap_id,
    HomologicalComplex₂.total.map_id]

/-- The map of total complexes induced by a composite is the composite of the maps. -/
@[reassoc]
lemma cechSingularTotalCoefficientMap_comp :
    cechSingularTotalCoefficientMap U (η ≫ θ) =
      cechSingularTotalCoefficientMap U η ≫ cechSingularTotalCoefficientMap U θ := by
  rw [cechSingularTotalCoefficientMap_eq, cechSingularBicomplexCoefficientMap_comp,
    HomologicalComplex₂.total.map_comp, cechSingularTotalCoefficientMap_eq,
    cechSingularTotalCoefficientMap_eq]

/-- The coaugmentation is natural in the local system: the coefficient map of `η` on the cochains
of `Y`, followed by the coaugmentation of `K`, is the coaugmentation of `L` followed by the map
of double complexes in Čech degree zero. -/
@[reassoc]
lemma cochainComplexCoefficientMap_comp_cechSingularCoaugmentation :
    cochainComplexCoefficientMap η ≫ cechSingularCoaugmentation K U =
      cechSingularCoaugmentation L U ≫ (cechSingularBicomplexCoefficientMap U η).f 0 := by
  ext a : 1
  simp [cochainComplexPullback_coefficient_naturality]

/-- The augmentation is natural in the local system: the coefficient map of `η` on the cochains
of `Y`, followed by the augmentation of `K`, is the augmentation of `L` followed by the map of
total complexes. -/
@[reassoc]
lemma cochainComplexCoefficientMap_comp_cechSingularAugmentation :
    cochainComplexCoefficientMap η ≫ cechSingularAugmentation K U =
      cechSingularAugmentation L U ≫ cechSingularTotalCoefficientMap U η := by
  simp only [cechSingularAugmentation_eq, cechSingularTotalCoefficientMap_eq,
    HomologicalComplex₂.comp_totalCoaugmentation,
    HomologicalComplex₂.totalCoaugmentation_total_map,
    cochainComplexCoefficientMap_comp_cechSingularCoaugmentation]

end CoefficientMap

section Refinement

variable {κ : Type v} (V : κ → Opens Y) (r : κ → ι) (h : ∀ j, V j ≤ U (r j))

/-- The refinement map of twisted Čech–singular double complexes, from the family `U` to a
family `V` with `V j ≤ U (r j)` for every `j`: its factor at a tuple `b` of indices of `V` is
restriction from the factor of the tuple `r ∘ b` of indices of `U`
(`cechSingularBicomplexRefinement_π`). -/
def cechSingularBicomplexRefinement : cechSingularBicomplex L U ⟶ cechSingularBicomplex L V where
  f p := cechSingularBicomplexLift L V p fun b ↦ cechSingularBicomplexπ L U p (r ∘ b) ≫
    subsetCochainComplexPullback L (openCoverTupleIntersection_subset_comp_of_le h b)
  comm' := by
    rintro p _ rfl
    ext b : 1
    simp only [Category.assoc, cechSingularBicomplex_d_π, cechSingularBicomplexLift_π_assoc,
      cechSingularBicomplexLift_π, Preadditive.comp_sum, Preadditive.comp_zsmul,
      cechSingularBicomplex_d_π_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
      subsetCochainComplexPullback_comp, Function.comp_assoc]

/-- On the factor of a tuple `b` of indices of `V`, the refinement map is restriction from the
factor of `r ∘ b`. -/
@[reassoc (attr := simp)]
lemma cechSingularBicomplexRefinement_π (p : ℕ) (b : Fin (p + 1) → κ) :
    (cechSingularBicomplexRefinement L U V r h).f p ≫ cechSingularBicomplexπ L V p b =
      cechSingularBicomplexπ L U p (r ∘ b) ≫
        subsetCochainComplexPullback L (openCoverTupleIntersection_subset_comp_of_le h b) :=
  cechSingularBicomplexLift_π L V p _ b

/-- The refinement map of double complexes along the identity of `U` is the identity. -/
@[simp]
lemma cechSingularBicomplexRefinement_id :
    cechSingularBicomplexRefinement L U U id (fun _ ↦ le_rfl) = 𝟙 _ := by
  ext p a : 2
  simp

/-- Refinement maps of double complexes compose: refining `U` to `V` along `r` and then `V` to
`W` along `s` is refining `U` to `W` along `r ∘ s`. -/
lemma cechSingularBicomplexRefinement_comp {τ : Type v} (W : τ → Opens Y) (s : τ → κ)
    (hs : ∀ k, W k ≤ V (s k)) :
    cechSingularBicomplexRefinement L U W (r ∘ s) (fun k ↦ (hs k).trans (h (s k))) =
      cechSingularBicomplexRefinement L U V r h ≫
        cechSingularBicomplexRefinement L V W s hs := by
  ext p a : 2
  simp only [cechSingularBicomplexRefinement_π, HomologicalComplex.comp_f, Category.assoc,
    cechSingularBicomplexRefinement_π_assoc, subsetCochainComplexPullback_comp, Function.comp_assoc]

/-- The refinement map commutes with the coaugmentations: restricting the cochains of `Y` to the
members of `U` and then to those of `V` is restricting them to the members of `V`. -/
@[reassoc (attr := simp)]
lemma cechSingularCoaugmentation_comp_cechSingularBicomplexRefinement :
    cechSingularCoaugmentation L U ≫ (cechSingularBicomplexRefinement L U V r h).f 0 =
      cechSingularCoaugmentation L V := by
  ext a : 1
  simp

/-- The refinement map of twisted Čech–singular total complexes, induced by
`cechSingularBicomplexRefinement`. -/
def cechSingularTotalRefinement : cechSingularTotal L U ⟶ cechSingularTotal L V :=
  HomologicalComplex₂.total.map (cechSingularBicomplexRefinement L U V r h) (ComplexShape.up ℕ)

/-- The refinement map of total complexes is the map of total complexes induced by the refinement
map of double complexes. -/
lemma cechSingularTotalRefinement_def :
    cechSingularTotalRefinement L U V r h =
      HomologicalComplex₂.total.map (cechSingularBicomplexRefinement L U V r h)
        (ComplexShape.up ℕ) := (rfl)

/-- On the summand of bidegree `(p, q)`, the refinement map of total complexes is the refinement
map of double complexes in that bidegree. -/
@[reassoc (attr := simp)]
lemma ιTotal_cechSingularTotalRefinement (p q n : ℕ) (hn : p + q = n) :
    (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p q n hn ≫
        (cechSingularTotalRefinement L U V r h).f n =
      ((cechSingularBicomplexRefinement L U V r h).f p).f q ≫
        (cechSingularBicomplex L V).ιTotal (ComplexShape.up ℕ) p q n hn := by
  rw [cechSingularTotalRefinement_def, HomologicalComplex₂.ιTotal_map]

/-- The refinement map of total complexes along the identity of `U` is the identity. -/
@[simp]
lemma cechSingularTotalRefinement_id :
    cechSingularTotalRefinement L U U id (fun _ ↦ le_rfl) = 𝟙 _ := by
  rw [cechSingularTotalRefinement_def, cechSingularBicomplexRefinement_id,
    HomologicalComplex₂.total.map_id]

/-- Refinement maps of total complexes compose: refining `U` to `V` along `r` and then `V` to `W`
along `s` is refining `U` to `W` along `r ∘ s`. -/
lemma cechSingularTotalRefinement_comp {τ : Type v} (W : τ → Opens Y) (s : τ → κ)
    (hs : ∀ k, W k ≤ V (s k)) :
    cechSingularTotalRefinement L U W (r ∘ s) (fun k ↦ (hs k).trans (h (s k))) =
      cechSingularTotalRefinement L U V r h ≫ cechSingularTotalRefinement L V W s hs := by
  rw [cechSingularTotalRefinement_def, cechSingularBicomplexRefinement_comp,
    HomologicalComplex₂.total.map_comp, cechSingularTotalRefinement_def,
    cechSingularTotalRefinement_def]

/-- The refinement map of total complexes commutes with the augmentations from the cochains of
`Y`. -/
@[reassoc (attr := simp)]
lemma cechSingularAugmentation_comp_cechSingularTotalRefinement :
    cechSingularAugmentation L U ≫ cechSingularTotalRefinement L U V r h =
      cechSingularAugmentation L V := by
  simp only [cechSingularAugmentation_eq, cechSingularTotalRefinement_def,
    HomologicalComplex₂.totalCoaugmentation_total_map,
    cechSingularCoaugmentation_comp_cechSingularBicomplexRefinement]

end Refinement

section Pullback

/-! ### Naturality in the space -/

variable {X : TopCat.{v}} {κ : Type v} (V : κ → Opens X) (f : X ⟶ Y) (r : κ → ι)
  (h : ∀ j, V j ≤ (Opens.map f).obj (U (r j)))

/-- The pullback map of twisted Čech–singular double complexes along a continuous map
`f : X ⟶ Y`, from the family `U` of opens of `Y` with values in `L` to a family `V` of opens of
`X` with values in the pullback of `L` along `f`, where `V j` lies in the preimage of `U (r j)`
for every `j`: its factor at a tuple `b` of indices of `V` is the pullback, along the
restriction of `f`, of the factor of the tuple `r ∘ b` of indices of `U`
(`cechSingularBicomplexPullback_π`). -/
def cechSingularBicomplexPullback :
    cechSingularBicomplex L U ⟶
      cechSingularBicomplex ((LocalCoefficientSystem.pullback f.hom).obj L) V where
  f p := cechSingularBicomplexLift _ V p fun b ↦ cechSingularBicomplexπ L U p (r ∘ b) ≫
    restrictCochainComplexPullback L f (openCoverTupleIntersection_subset_preimage_of_le h b)
  comm' := by
    rintro p _ rfl
    ext b : 1
    simp only [Category.assoc, cechSingularBicomplex_d_π, cechSingularBicomplexLift_π_assoc,
      cechSingularBicomplexLift_π, Preadditive.comp_sum, Preadditive.comp_zsmul,
      cechSingularBicomplex_d_π_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
      subsetCochainComplexPullback_comp_restrictCochainComplexPullback,
      restrictCochainComplexPullback_comp_subsetCochainComplexPullback, Function.comp_assoc]

/-- On the factor of a tuple `b` of indices of `V`, the pullback map is the pullback along the
restriction of `f` of the factor of `r ∘ b`. -/
@[reassoc (attr := simp)]
lemma cechSingularBicomplexPullback_π (p : ℕ) (b : Fin (p + 1) → κ) :
    (cechSingularBicomplexPullback L U V f r h).f p ≫
        cechSingularBicomplexπ ((LocalCoefficientSystem.pullback f.hom).obj L) V p b =
      cechSingularBicomplexπ L U p (r ∘ b) ≫
        restrictCochainComplexPullback L f (openCoverTupleIntersection_subset_preimage_of_le h b) :=
  cechSingularBicomplexLift_π _ V p _ b

/-- The pullback map commutes with the coaugmentations: Tau Ceti's pullback of the cochains of
`Y` along `f`, followed by the coaugmentation of `V`, is the coaugmentation of `U` followed by
the pullback map in Čech degree zero. -/
@[reassoc]
lemma cochainComplexPullback_comp_cechSingularCoaugmentation :
    cochainComplexPullback f L ≫
        cechSingularCoaugmentation ((LocalCoefficientSystem.pullback f.hom).obj L) V =
      cechSingularCoaugmentation L U ≫ (cechSingularBicomplexPullback L U V f r h).f 0 := by
  ext a : 1
  simp

/-- The pullback map of double complexes along the identity of `Y` is the refinement map followed
by the identification of `L` with its pullback along the identity. -/
lemma cechSingularBicomplexPullback_id_eq {V : κ → Opens Y}
    (h : ∀ j, V j ≤ (Opens.map (𝟙 Y)).obj (U (r j))) :
    cechSingularBicomplexPullback L U V (𝟙 Y) r h =
      cechSingularBicomplexRefinement L U V r (fun j ↦ (h j).trans_eq (Opens.map_id_obj _)) ≫
        cechSingularBicomplexCoefficientMap V
          (K := (LocalCoefficientSystem.pullback (𝟙 Y : Y ⟶ Y).hom).obj L)
          ((LocalCoefficientSystem.pullbackIdIso (R := R) Y).inv.app L) := by
  ext p b : 2
  rw [cechSingularBicomplexPullback_π, HomologicalComplex.comp_f, Category.assoc,
    cechSingularBicomplexCoefficientMap_f_π, cechSingularBicomplexRefinement_π_assoc]
  -- The subset hypothesis is about the preimage under the identity, which is the subset itself
  -- only once unfolded, so `restrictCochainComplexPullback_id` applies by unification.
  exact congrArg (_ ≫ ·) (restrictCochainComplexPullback_id L _)

/-- The pullback map of double complexes along the identity of `Y`, from `U` to itself, is the
identification of `L` with its pullback along the identity. -/
lemma cechSingularBicomplexPullback_id :
    cechSingularBicomplexPullback L U U (𝟙 Y) id (fun j ↦ (Opens.map_id_obj (U j)).ge) =
      cechSingularBicomplexCoefficientMap U
        (K := (LocalCoefficientSystem.pullback (𝟙 Y : Y ⟶ Y).hom).obj L)
        ((LocalCoefficientSystem.pullbackIdIso (R := R) Y).inv.app L) := by
  rw [cechSingularBicomplexPullback_id_eq, cechSingularBicomplexRefinement_id, Category.id_comp]

/-- Pullback maps of double complexes compose: pulling back along `e ≫ f`, followed by the
identification of the pullback of `L` along `e ≫ f` with its pullback along `f` and then `e`,
is pulling back along `f` and then along `e`. -/
@[reassoc]
lemma cechSingularBicomplexPullback_comp {T : TopCat.{v}} {τ : Type v} (W : τ → Opens T)
    (e : T ⟶ X) (s : τ → κ) (hs : ∀ k, W k ≤ (Opens.map e).obj (V (s k))) :
    cechSingularBicomplexPullback L U W (e ≫ f) (r ∘ s)
        (fun k ↦ (hs k).trans ((Opens.map e).monotone (h (s k)))) ≫
      cechSingularBicomplexCoefficientMap W
        (L := (LocalCoefficientSystem.pullback (e ≫ f).hom).obj L)
        (K := (LocalCoefficientSystem.pullback e.hom).obj
          ((LocalCoefficientSystem.pullback f.hom).obj L))
        ((LocalCoefficientSystem.pullbackCompIso e.hom f.hom).hom.app L) =
    cechSingularBicomplexPullback L U V f r h ≫
      cechSingularBicomplexPullback ((LocalCoefficientSystem.pullback f.hom).obj L) V W e s hs := by
  ext p b : 2
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    cechSingularBicomplexCoefficientMap_f_π, cechSingularBicomplexPullback_π_assoc,
    cechSingularBicomplexPullback_π, cechSingularBicomplexPullback_π_assoc,
    ← restrictCochainComplexPullback_comp]
  -- The tuples `(r ∘ s) ∘ b` and `r ∘ (s ∘ b)` agree by definition.
  rfl

/-- The pullback map of twisted Čech–singular total complexes along `f`, induced by
`cechSingularBicomplexPullback`. -/
def cechSingularTotalPullback :
    cechSingularTotal L U ⟶ cechSingularTotal ((LocalCoefficientSystem.pullback f.hom).obj L) V :=
  HomologicalComplex₂.total.map (cechSingularBicomplexPullback L U V f r h) (ComplexShape.up ℕ)

/-- The pullback map of total complexes is the map of total complexes induced by the pullback map
of double complexes. -/
lemma cechSingularTotalPullback_def :
    cechSingularTotalPullback L U V f r h =
      HomologicalComplex₂.total.map (cechSingularBicomplexPullback L U V f r h)
        (ComplexShape.up ℕ) := (rfl)

/-- On the summand of bidegree `(p, q)`, the pullback map of total complexes is the pullback map
of double complexes in that bidegree. -/
@[reassoc (attr := simp)]
lemma ιTotal_cechSingularTotalPullback (p q n : ℕ) (hn : p + q = n) :
    (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p q n hn ≫
        (cechSingularTotalPullback L U V f r h).f n =
      ((cechSingularBicomplexPullback L U V f r h).f p).f q ≫
        (cechSingularBicomplex ((LocalCoefficientSystem.pullback f.hom).obj L) V).ιTotal
          (ComplexShape.up ℕ) p q n hn := by
  rw [cechSingularTotalPullback_def, HomologicalComplex₂.ιTotal_map]

/-- The pullback map of total complexes commutes with the augmentations: Tau Ceti's pullback of
the cochains of `Y` along `f`, followed by the augmentation of `V`, is the augmentation of `U`
followed by the pullback map of total complexes. -/
@[reassoc]
lemma cochainComplexPullback_comp_cechSingularAugmentation :
    cochainComplexPullback f L ≫
        cechSingularAugmentation ((LocalCoefficientSystem.pullback f.hom).obj L) V =
      cechSingularAugmentation L U ≫ cechSingularTotalPullback L U V f r h := by
  simp only [cechSingularAugmentation_eq, cechSingularTotalPullback_def,
    HomologicalComplex₂.comp_totalCoaugmentation,
    HomologicalComplex₂.totalCoaugmentation_total_map,
    cochainComplexPullback_comp_cechSingularCoaugmentation L U V f r h]

/-- The pullback map of total complexes along the identity of `Y` is the refinement map followed
by the identification of `L` with its pullback along the identity. -/
lemma cechSingularTotalPullback_id_eq {V : κ → Opens Y}
    (h : ∀ j, V j ≤ (Opens.map (𝟙 Y)).obj (U (r j))) :
    cechSingularTotalPullback L U V (𝟙 Y) r h =
      cechSingularTotalRefinement L U V r (fun j ↦ (h j).trans_eq (Opens.map_id_obj _)) ≫
        cechSingularTotalCoefficientMap V
          (K := (LocalCoefficientSystem.pullback (𝟙 Y : Y ⟶ Y).hom).obj L)
          ((LocalCoefficientSystem.pullbackIdIso (R := R) Y).inv.app L) := by
  rw [cechSingularTotalPullback_def, cechSingularBicomplexPullback_id_eq,
    HomologicalComplex₂.total.map_comp, cechSingularTotalRefinement_def,
    cechSingularTotalCoefficientMap_eq]

/-- The pullback map of total complexes along the identity of `Y`, from `U` to itself, is the
identification of `L` with its pullback along the identity. -/
lemma cechSingularTotalPullback_id :
    cechSingularTotalPullback L U U (𝟙 Y) id (fun j ↦ (Opens.map_id_obj (U j)).ge) =
      cechSingularTotalCoefficientMap U
        (K := (LocalCoefficientSystem.pullback (𝟙 Y : Y ⟶ Y).hom).obj L)
        ((LocalCoefficientSystem.pullbackIdIso (R := R) Y).inv.app L) := by
  rw [cechSingularTotalPullback_id_eq, cechSingularTotalRefinement_id, Category.id_comp]

/-- Pullback maps of total complexes compose: pulling back along `e ≫ f`, followed by the
identification of the pullback of `L` along `e ≫ f` with its pullback along `f` and then `e`,
is pulling back along `f` and then along `e`. -/
@[reassoc]
lemma cechSingularTotalPullback_comp {T : TopCat.{v}} {τ : Type v} (W : τ → Opens T)
    (e : T ⟶ X) (s : τ → κ) (hs : ∀ k, W k ≤ (Opens.map e).obj (V (s k))) :
    cechSingularTotalPullback L U W (e ≫ f) (r ∘ s)
        (fun k ↦ (hs k).trans ((Opens.map e).monotone (h (s k)))) ≫
      cechSingularTotalCoefficientMap W
        (L := (LocalCoefficientSystem.pullback (e ≫ f).hom).obj L)
        (K := (LocalCoefficientSystem.pullback e.hom).obj
          ((LocalCoefficientSystem.pullback f.hom).obj L))
        ((LocalCoefficientSystem.pullbackCompIso e.hom f.hom).hom.app L) =
    cechSingularTotalPullback L U V f r h ≫
      cechSingularTotalPullback ((LocalCoefficientSystem.pullback f.hom).obj L) V W e s hs := by
  rw [cechSingularTotalPullback_def, cechSingularTotalCoefficientMap_eq,
    ← HomologicalComplex₂.total.map_comp, cechSingularBicomplexPullback_comp,
    HomologicalComplex₂.total.map_comp, cechSingularTotalPullback_def,
    cechSingularTotalPullback_def]

end Pullback

end SymplecticGeometry
