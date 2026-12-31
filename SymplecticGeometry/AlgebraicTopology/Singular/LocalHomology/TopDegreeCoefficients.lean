/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.AlgebraicTopology.Singular.Coefficients.Disk
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.MapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.SphereMapCoefficients

/-!
# The top local homology at a point is natural in the coefficients

Let `φ : M ⇀ E` be a chart at a point `x` of a `T₁` space `M`, into a finite-dimensional real
normed space `E` of dimension `d`. Tau Ceti identifies the local homology `H_d(M, M ∖ {x}; R)` with
the coefficient object `R`: by `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq` when
`d = n + 1`, and uniformly in `d` by `TauCeti.singularHomologyComplSingletonFinrankIso`. This file
shows that both identifications are natural in the coefficients: a morphism `ψ : R ⟶ R'` of an
abelian category induces on local homology the map that corresponds to `ψ`. Both also commute
with the changes of coefficients that leave the category: an additive functor `F : C ⥤ D` that
preserves coproducts and homology, through the comparison of
`TopPair.singularHomologyMapCoefficientsIso`, and a change of rings `f : R →+* S` with an
`R`-linear map `g : N₁ ⟶ f^* N₂`, through `SSetPair.restrictScalarsHomologyMap`.

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_hom_coefficient_naturality` and its
  inverse form `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_inv_coefficient_naturality`.
* `TauCeti.singularHomologyComplSingletonFinrankIso_hom_coefficient_naturality` and its inverse
  form `TauCeti.singularHomologyComplSingletonFinrankIso_inv_coefficient_naturality`.
* `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_hom_functor_naturality` and
  `TauCeti.singularHomologyComplSingletonFinrankIso_hom_functor_naturality`: both isomorphisms
  commute with an exact functor of coefficients, with inverse forms
  `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_inv_functor_naturality` and
  `TauCeti.singularHomologyComplSingletonFinrankIso_inv_functor_naturality`; in dimension zero
  this is
  `TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_hom_functor_naturality`, proved
  through its inverse form
  `TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_inv_functor_naturality`.
* `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_hom_restrictScalars_naturality` and
  `TauCeti.singularHomologyComplSingletonFinrankIso_hom_restrictScalars_naturality`: both
  isomorphisms commute with a change of rings, with inverse forms
  `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_inv_restrictScalars_naturality` and
  `TauCeti.singularHomologyComplSingletonFinrankIso_inv_restrictScalars_naturality`.
* `TauCeti.localHomologySingletonIso_inv_eq_localHomologyPointClass`: in dimension zero, the
  inverse of the chart isomorphism `TauCeti.localHomologySingletonIso` is the class of the point.
* `TauCeti.localHomologySingletonIso_inv_comp_eqToHom`: a change of degree of that isomorphism.
* `TauCeti.nontrivial_localHomology_singleton`: with nontrivial coefficients, the local homology
  `H_d(M, M ∖ {x})` in degree `d = finrank ℝ E` is nontrivial.

Each step of `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq` is natural in the coefficients:
the identification with the reduced homology of the unit sphere of `E`
(`TauCeti.singularHomologyComplSingletonIso_hom_coefficient_naturality`), the map induced by the
homeomorphism of that sphere with `TopCat.sphere n`, and the standard generator of the homology of
`TopCat.sphere n` (`TauCeti.reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality`).
The proofs follow Tau Ceti's proofs of
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality` and
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality`, which treat
the identification selected by an orientation in place of the standard generator of
`TopCat.sphere n`.

The functor naturality follows the same steps, with
`TauCeti.singularHomologyComplSingletonIso_hom_functor_naturality` and
`TauCeti.reducedSingularHomologyTopCatSphereIso_hom_functor_naturality`; in dimension zero the
inverse is the class of the point `x`, by Tau Ceti's
`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass`, and
it follows from `TauCeti.localHomologyPointClass_functor_naturality`, as Tau Ceti proves
`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_inv_coefficient_naturality`.
Each inverse form follows from its square by cancelling the isomorphism, as in the proofs of
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_functor_naturality` and
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_restrictScalars_naturality`.
The change of rings is the functor naturality for restriction of scalars combined with the
coefficient naturality, by `SSetPair.restrictScalarsHomologyMap_comp_map_eq_of_naturality`, as in
the proof of
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_restrictScalars_naturality`.

The nontriviality of the local homology transports that of the coefficients along
`TauCeti.singularHomologyComplSingletonFinrankIso`, as in a step of the proof of Tau Ceti's
`TauCeti.IsFundamentalClass.singularHomologyToLocalHomology_ne_zero`, here for any chart.

In dimension zero, the case split reduces the inverse of the chart isomorphism to Tau Ceti's
`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass`.

Tau Ceti neither exposes the definition of `TauCeti.singularHomologyComplSingletonFinrankIso`, a
case split on the dimension, nor states its two cases as lemmas, so this file imports its module
with `import all` to split it.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (homology with
  coefficients), Section 3.3 (local homology at a point of a manifold) and Section 3.A (change of
  coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Module

universe w v v' u u' w'

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasCoproducts.{w} D] (F : C ⥤ D)
  [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology]

variable {R R' : C} (ψ : R ⟶ R')

variable {M : Type w} [TopologicalSpace M] [T1Space M] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **The top local homology isomorphism of a chart is natural in the coefficients.** For a chart
`φ` at `x` into a real normed space of dimension `n + 1`, the identification
`Hₙ₊₁(M, M ∖ {x}; R) ≅ R` carries the map induced by a morphism of coefficients `ψ : R ⟶ R'` to
`ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEq_hom_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (h : finrank ℝ E = n + 1) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ (n + 1) ≫
        (singularHomologyComplSingletonIsoOfFinrankEq R' φ hx h).hom =
      (singularHomologyComplSingletonIsoOfFinrankEq R φ hx h).hom ≫ ψ := by
  rw [singularHomologyComplSingletonIsoOfFinrankEq_hom,
    singularHomologyComplSingletonIsoOfFinrankEq_hom,
    singularHomologyComplSingletonIso_hom_coefficient_naturality_assoc,
    ← NatTrans.naturality_assoc, Category.assoc, Category.assoc,
    reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality]

/-- **The top local generator of a chart is natural in the coefficients**: for a chart into a real
normed space of dimension `n + 1`, the class of `Hₙ₊₁(M, M ∖ {x}; R)` corresponding to an element
of `R` goes, under the map induced by a morphism of coefficients `ψ`, to the class corresponding to
its image under `ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEq_inv_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (h : finrank ℝ E = n + 1) :
    (singularHomologyComplSingletonIsoOfFinrankEq R φ hx h).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ (n + 1) =
      ψ ≫ (singularHomologyComplSingletonIsoOfFinrankEq R' φ hx h).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    singularHomologyComplSingletonIsoOfFinrankEq_hom_coefficient_naturality]

variable (R) in
/-- **The top local homology isomorphism of a chart commutes with an exact functor of
coefficients.** For a chart `φ` at `x` into a real normed space of dimension `n + 1`, the comparison
`F (Hₙ₊₁(M, M ∖ {x}; R)) ≅ Hₙ₊₁(M, M ∖ {x}; F R)` followed by the identification
`Hₙ₊₁(M, M ∖ {x}; F R) ≅ F R` is `F` applied to the identification `Hₙ₊₁(M, M ∖ {x}; R) ≅ R`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEq_hom_functor_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (h : finrank ℝ E = n + 1) :
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          (n + 1)).hom ≫
        (singularHomologyComplSingletonIsoOfFinrankEq (F.obj R) φ hx h).hom =
      F.map (singularHomologyComplSingletonIsoOfFinrankEq R φ hx h).hom := by
  rw [singularHomologyComplSingletonIsoOfFinrankEq_hom,
    singularHomologyComplSingletonIsoOfFinrankEq_hom,
    singularHomologyComplSingletonIso_hom_functor_naturality_assoc,
    ← NatTrans.naturality_assoc, Functor.comp_map,
    reducedSingularHomologyTopCatSphereIso_hom_functor_naturality, F.map_comp, F.map_comp]

variable (R) in
/-- **Inverse form of the functor naturality of the top local homology isomorphism of a chart.**
For a chart `φ` at `x` into a real normed space of dimension `n + 1`, `F` applied to the inverse
of the identification `Hₙ₊₁(M, M ∖ {x}; R) ≅ R`, followed by the comparison
`F (Hₙ₊₁(M, M ∖ {x}; R)) ≅ Hₙ₊₁(M, M ∖ {x}; F R)`, is the inverse of the identification
`Hₙ₊₁(M, M ∖ {x}; F R) ≅ F R`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEq_inv_functor_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (h : finrank ℝ E = n + 1) :
    F.map (singularHomologyComplSingletonIsoOfFinrankEq R φ hx h).inv ≫
        ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          (n + 1)).hom =
      (singularHomologyComplSingletonIsoOfFinrankEq (F.obj R) φ hx h).inv := by
  rw [← cancel_mono (singularHomologyComplSingletonIsoOfFinrankEq (F.obj R) φ hx h).hom,
    Category.assoc, singularHomologyComplSingletonIsoOfFinrankEq_hom_functor_naturality,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, Iso.inv_hom_id]

section RestrictScalars

variable {R : Type v} {S : Type w'} [Ring R] [Ring S] (f : R →+* S) {N₁ : ModuleCat.{w} R}
  {N₂ : ModuleCat.{w} S} (g : N₁ ⟶ (ModuleCat.restrictScalars f).obj N₂)

/-- **The top local homology isomorphism of a chart commutes with a change of rings.** For a ring
homomorphism `f : R →+* S`, an `R`-linear map `g : N₁ ⟶ f^* N₂` and a chart `φ` at `x` into a real
normed space of dimension `n + 1`, the change of coefficients
`Hₙ₊₁(M, M ∖ {x}; N₁) ⟶ f^* Hₙ₊₁(M, M ∖ {x}; N₂)` along `g`, followed by the restriction of
scalars of the identification `Hₙ₊₁(M, M ∖ {x}; N₂) ≅ N₂`, is the identification
`Hₙ₊₁(M, M ∖ {x}; N₁) ≅ N₁` followed by `g`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEq_hom_restrictScalars_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (h : finrank ℝ E = n + 1) :
    SSetPair.restrictScalarsHomologyMap f g
        (TopPair.toSSetPair.obj (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))) (n + 1) ≫
        (ModuleCat.restrictScalars f).map
          (singularHomologyComplSingletonIsoOfFinrankEq N₂ φ hx h).hom =
      (singularHomologyComplSingletonIsoOfFinrankEq N₁ φ hx h).hom ≫ g := by
  refine SSetPair.restrictScalarsHomologyMap_comp_map_eq_of_naturality f g
    (e' := (singularHomologyComplSingletonIsoOfFinrankEq ((ModuleCat.restrictScalars f).obj N₂)
      φ hx h).hom) ?_ ?_
  · rw [← TopPair.singularHomologyMapCoefficientsIso_def]
    exact singularHomologyComplSingletonIsoOfFinrankEq_hom_functor_naturality _ N₂ φ hx h
  · rw [← TopPair.singularHomologyCoefficientMap_def]
    exact singularHomologyComplSingletonIsoOfFinrankEq_hom_coefficient_naturality g φ hx h

/-- **Inverse form of the change-of-rings naturality of the top local homology isomorphism of a
chart.** For a ring homomorphism `f : R →+* S`, an `R`-linear map `g : N₁ ⟶ f^* N₂` and a chart `φ`
at `x` into a real normed space of dimension `n + 1`, the inverse of the identification
`Hₙ₊₁(M, M ∖ {x}; N₁) ≅ N₁`, followed by the change of coefficients
`Hₙ₊₁(M, M ∖ {x}; N₁) ⟶ f^* Hₙ₊₁(M, M ∖ {x}; N₂)` along `g`, is `g` followed by the restriction
of scalars of the inverse of the identification `Hₙ₊₁(M, M ∖ {x}; N₂) ≅ N₂`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEq_inv_restrictScalars_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (h : finrank ℝ E = n + 1) :
    (singularHomologyComplSingletonIsoOfFinrankEq N₁ φ hx h).inv ≫
        SSetPair.restrictScalarsHomologyMap f g
          (TopPair.toSSetPair.obj (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))) (n + 1) =
      g ≫ (ModuleCat.restrictScalars f).map
        (singularHomologyComplSingletonIsoOfFinrankEq N₂ φ hx h).inv := by
  rw [← cancel_mono ((ModuleCat.restrictScalars f).map
      (singularHomologyComplSingletonIsoOfFinrankEq N₂ φ hx h).hom), Category.assoc,
    singularHomologyComplSingletonIsoOfFinrankEq_hom_restrictScalars_naturality,
    Iso.inv_hom_id_assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end RestrictScalars

variable [FiniteDimensional ℝ E]

variable (R) in
/-- **The local homology isomorphism of a zero-dimensional chart commutes with an exact functor of
coefficients**, in the inverse form: for a chart `φ` at `x` into a real normed space of dimension
zero, `F` applied to the inverse of the identification `H₀(M, M ∖ {x}; R) ≅ R`, followed by the
comparison `F (H₀(M, M ∖ {x}; R)) ≅ H₀(M, M ∖ {x}; F R)`, is the inverse of the identification
`H₀(M, M ∖ {x}; F R) ≅ F R`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEqZero_inv_functor_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) (h : finrank ℝ E = 0) :
    F.map (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).inv ≫
        ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          0).hom =
      (singularHomologyComplSingletonIsoOfFinrankEqZero (F.obj R) φ hx h).inv := by
  rw [singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass,
    singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass,
    localHomologyPointClass_functor_naturality]

variable (R) in
/-- **The local homology isomorphism of a zero-dimensional chart commutes with an exact functor of
coefficients.** For a chart `φ` at `x` into a real normed space of dimension zero, the comparison
`F (H₀(M, M ∖ {x}; R)) ≅ H₀(M, M ∖ {x}; F R)` followed by the identification
`H₀(M, M ∖ {x}; F R) ≅ F R` is `F` applied to the identification `H₀(M, M ∖ {x}; R) ≅ R`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfFinrankEqZero_hom_functor_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) (h : finrank ℝ E = 0) :
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          0).hom ≫
        (singularHomologyComplSingletonIsoOfFinrankEqZero (F.obj R) φ hx h).hom =
      F.map (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).hom := by
  rw [← cancel_epi (F.map (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).inv),
    singularHomologyComplSingletonIsoOfFinrankEqZero_inv_functor_naturality_assoc, Iso.inv_hom_id,
    ← F.map_comp, Iso.inv_hom_id, F.map_id]

/-- The case split of `TauCeti.singularHomologyComplSingletonFinrankIso` on the dimension, with
the dimension generalized to `d` so that the two cases can be told apart. -/
private theorem coefficient_naturality_aux (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) (d : ℕ) (hd : finrank ℝ E = d) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ d ≫
        (match (generalizing := false) h : d with
          | 0 => singularHomologyComplSingletonIsoOfFinrankEqZero R' φ hx (hd.trans h)
          | _ + 1 => singularHomologyComplSingletonIsoOfFinrankEq R' φ hx (hd.trans h) :
          (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R' d ≅ R').hom =
      (match (generalizing := false) h : d with
          | 0 => singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx (hd.trans h)
          | _ + 1 => singularHomologyComplSingletonIsoOfFinrankEq R φ hx (hd.trans h) :
          (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R d ≅ R).hom ≫ ψ :=
  match d, hd with
  | 0, hd => singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality ψ φ hx hd
  | _ + 1, hd => singularHomologyComplSingletonIsoOfFinrankEq_hom_coefficient_naturality ψ φ hx hd

/-- **The local homology isomorphism of a chart in the dimension is natural in the coefficients.**
For a chart `φ` at `x` into a finite-dimensional real normed space `E`, the identification
`H_d(M, M ∖ {x}; R) ≅ R` in degree `d = finrank ℝ E` carries the map induced by a morphism of
coefficients `ψ : R ⟶ R'` to `ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonFinrankIso_hom_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ
          (finrank ℝ E) ≫
        (singularHomologyComplSingletonFinrankIso R' φ hx).hom =
      (singularHomologyComplSingletonFinrankIso R φ hx).hom ≫ ψ := by
  -- The definition is a `match` on `finrank ℝ E` whose type depends on it, which `split` cannot
  -- take apart; it is the case split of the auxiliary lemma at `d = finrank ℝ E`.
  unfold singularHomologyComplSingletonFinrankIso
  exact coefficient_naturality_aux ψ φ hx _ rfl

/-- **The local generator of a chart in the dimension is natural in the coefficients**: for a chart
into a finite-dimensional real normed space `E`, the class of `H_d(M, M ∖ {x}; R)`, for
`d = finrank ℝ E`, corresponding to an element of `R` goes, under the map induced by a morphism of
coefficients `ψ`, to the class corresponding to its image under `ψ`. -/
@[reassoc]
theorem singularHomologyComplSingletonFinrankIso_inv_coefficient_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) :
    (singularHomologyComplSingletonFinrankIso R φ hx).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ
          (finrank ℝ E) =
      ψ ≫ (singularHomologyComplSingletonFinrankIso R' φ hx).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    singularHomologyComplSingletonFinrankIso_hom_coefficient_naturality]

variable (R) in
/-- The case split of `TauCeti.singularHomologyComplSingletonFinrankIso` on the dimension, with
the dimension generalized to `d` so that the two cases of the functor naturality can be told
apart. -/
private theorem functor_naturality_aux (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) (d : ℕ) (hd : finrank ℝ E = d) :
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R d).hom ≫
        (match (generalizing := false) h : d with
          | 0 => singularHomologyComplSingletonIsoOfFinrankEqZero (F.obj R) φ hx (hd.trans h)
          | _ + 1 => singularHomologyComplSingletonIsoOfFinrankEq (F.obj R) φ hx (hd.trans h) :
          (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology (F.obj R) d ≅
            F.obj R).hom =
      F.map (match (generalizing := false) h : d with
          | 0 => singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx (hd.trans h)
          | _ + 1 => singularHomologyComplSingletonIsoOfFinrankEq R φ hx (hd.trans h) :
          (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R d ≅ R).hom :=
  match d, hd with
  | 0, hd => singularHomologyComplSingletonIsoOfFinrankEqZero_hom_functor_naturality F R φ hx hd
  | _ + 1, hd => singularHomologyComplSingletonIsoOfFinrankEq_hom_functor_naturality F R φ hx hd

variable (R) in
/-- **The local homology isomorphism of a chart in the dimension commutes with an exact functor of
coefficients.** For a chart `φ` at `x` into a finite-dimensional real normed space `E` and
`d = finrank ℝ E`, the comparison `F (H_d(M, M ∖ {x}; R)) ≅ H_d(M, M ∖ {x}; F R)` followed by the
identification `H_d(M, M ∖ {x}; F R) ≅ F R` is `F` applied to the identification
`H_d(M, M ∖ {x}; R) ≅ R`, in every dimension, zero included. -/
@[reassoc]
theorem singularHomologyComplSingletonFinrankIso_hom_functor_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) :
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          (finrank ℝ E)).hom ≫
        (singularHomologyComplSingletonFinrankIso (F.obj R) φ hx).hom =
      F.map (singularHomologyComplSingletonFinrankIso R φ hx).hom := by
  -- The definition is a `match` on `finrank ℝ E` whose type depends on it; it is the case split
  -- of the auxiliary lemma at `d = finrank ℝ E`.
  unfold singularHomologyComplSingletonFinrankIso
  exact functor_naturality_aux F R φ hx _ rfl

variable (R) in
/-- **Inverse form of the functor naturality of the local homology isomorphism of a chart in the
dimension.** For a chart `φ` at `x` into a finite-dimensional real normed space `E` and
`d = finrank ℝ E`, `F` applied to the inverse of the identification `H_d(M, M ∖ {x}; R) ≅ R`,
followed by the comparison `F (H_d(M, M ∖ {x}; R)) ≅ H_d(M, M ∖ {x}; F R)`, is the inverse of the
identification `H_d(M, M ∖ {x}; F R) ≅ F R`, in every dimension, zero included. -/
@[reassoc]
theorem singularHomologyComplSingletonFinrankIso_inv_functor_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) :
    F.map (singularHomologyComplSingletonFinrankIso R φ hx).inv ≫
        ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          (finrank ℝ E)).hom =
      (singularHomologyComplSingletonFinrankIso (F.obj R) φ hx).inv := by
  rw [← cancel_mono (singularHomologyComplSingletonFinrankIso (F.obj R) φ hx).hom,
    Category.assoc, singularHomologyComplSingletonFinrankIso_hom_functor_naturality,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, Iso.inv_hom_id]

section RestrictScalars

variable {R : Type v} {S : Type w'} [Ring R] [Ring S] (f : R →+* S) {N₁ : ModuleCat.{w} R}
  {N₂ : ModuleCat.{w} S} (g : N₁ ⟶ (ModuleCat.restrictScalars f).obj N₂)

/-- **The local homology isomorphism of a chart in the dimension commutes with a change of
rings.** For a ring homomorphism `f : R →+* S`, an `R`-linear map `g : N₁ ⟶ f^* N₂`, a chart `φ`
at `x` into a finite-dimensional real normed space `E` and `d = finrank ℝ E`, the change of
coefficients `H_d(M, M ∖ {x}; N₁) ⟶ f^* H_d(M, M ∖ {x}; N₂)` along `g`, followed by the
restriction of scalars of the identification `H_d(M, M ∖ {x}; N₂) ≅ N₂`, is the identification
`H_d(M, M ∖ {x}; N₁) ≅ N₁` followed by `g`. -/
@[reassoc]
theorem singularHomologyComplSingletonFinrankIso_hom_restrictScalars_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) :
    SSetPair.restrictScalarsHomologyMap f g
        (TopPair.toSSetPair.obj (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))) (finrank ℝ E) ≫
        (ModuleCat.restrictScalars f).map (singularHomologyComplSingletonFinrankIso N₂ φ hx).hom =
      (singularHomologyComplSingletonFinrankIso N₁ φ hx).hom ≫ g := by
  refine SSetPair.restrictScalarsHomologyMap_comp_map_eq_of_naturality f g
    (e' := (singularHomologyComplSingletonFinrankIso ((ModuleCat.restrictScalars f).obj N₂)
      φ hx).hom) ?_ ?_
  · rw [← TopPair.singularHomologyMapCoefficientsIso_def]
    exact singularHomologyComplSingletonFinrankIso_hom_functor_naturality _ N₂ φ hx
  · rw [← TopPair.singularHomologyCoefficientMap_def]
    exact singularHomologyComplSingletonFinrankIso_hom_coefficient_naturality g φ hx

/-- **Inverse form of the change-of-rings naturality of the local homology isomorphism of a chart
in the dimension.** For a ring homomorphism `f : R →+* S`, an `R`-linear map `g : N₁ ⟶ f^* N₂`, a
chart `φ` at `x` into a finite-dimensional real normed space `E` and `d = finrank ℝ E`, the inverse
of the identification `H_d(M, M ∖ {x}; N₁) ≅ N₁`, followed by the change of coefficients
`H_d(M, M ∖ {x}; N₁) ⟶ f^* H_d(M, M ∖ {x}; N₂)` along `g`, is `g` followed by the restriction of
scalars of the inverse of the identification `H_d(M, M ∖ {x}; N₂) ≅ N₂`. -/
@[reassoc]
theorem singularHomologyComplSingletonFinrankIso_inv_restrictScalars_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) :
    (singularHomologyComplSingletonFinrankIso N₁ φ hx).inv ≫
        SSetPair.restrictScalarsHomologyMap f g
          (TopPair.toSSetPair.obj (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))) (finrank ℝ E) =
      g ≫ (ModuleCat.restrictScalars f).map
        (singularHomologyComplSingletonFinrankIso N₂ φ hx).inv := by
  rw [← cancel_mono ((ModuleCat.restrictScalars f).map
      (singularHomologyComplSingletonFinrankIso N₂ φ hx).hom), Category.assoc,
    singularHomologyComplSingletonFinrankIso_hom_restrictScalars_naturality,
    Iso.inv_hom_id_assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end RestrictScalars

variable (R) in
/-- **A change of degree of the chart isomorphism of local homology.** Carrying the inverse of
`TauCeti.localHomologySingletonIso` in degree `n` to an equal degree `n'` gives its inverse in
degree `n'`. -/
theorem localHomologySingletonIso_inv_comp_eqToHom (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {n n' : ℕ} (hn : finrank ℝ E = n) (h : n = n') :
    (localHomologySingletonIso R φ hx hn).inv ≫
        eqToHom (congrArg (localHomology R ({x} : Set M)) h) =
      (localHomologySingletonIso R φ hx (hn.trans h)).inv := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

variable (R) in
/-- The case split of `TauCeti.singularHomologyComplSingletonFinrankIso` on the dimension, with
the dimension generalized to `d` so that the case `d = 0` can be selected. -/
private theorem localHomologySingletonIso_inv_aux (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) (d : ℕ) (hd : finrank ℝ E = d) (h0 : d = 0) :
    (match (generalizing := false) h : d with
        | 0 => singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx (hd.trans h)
        | _ + 1 => singularHomologyComplSingletonIsoOfFinrankEq R φ hx (hd.trans h) :
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R d ≅ R).inv ≫
      eqToHom (congrArg (localHomology R ({x} : Set M)) h0) =
      localHomologyPointClass R {x} x := by
  subst h0
  exact (Category.comp_id _).trans
    (singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass R φ hx hd)

variable (R) in
/-- **In dimension zero the chart isomorphism of local homology is the class of the point.** For
a chart `φ` at `x` into a real normed space of dimension zero, the inverse of the identification
`H₀(M, M ∖ {x}; R) ≅ R` of `TauCeti.localHomologySingletonIso` is the class of `x`. This is the
companion, for the identification that is uniform in the dimension, of Tau Ceti's
`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass`. -/
theorem localHomologySingletonIso_inv_eq_localHomologyPointClass (φ : OpenPartialHomeomorph M E)
    {x : M} (hx : x ∈ φ.source) (hE : finrank ℝ E = 0) :
    (localHomologySingletonIso R φ hx hE).inv = localHomologyPointClass R {x} x := by
  have h : (singularHomologyComplSingletonFinrankIso R φ hx).inv ≫
      eqToHom (congrArg (localHomology R ({x} : Set M)) hE) =
        localHomologyPointClass R {x} x := by
    -- The definition is a `match` on `finrank ℝ E` whose type depends on it; it is the case split
    -- of the auxiliary lemma at `d = finrank ℝ E`.
    unfold singularHomologyComplSingletonFinrankIso
    exact localHomologySingletonIso_inv_aux R φ hx _ rfl hE
  refine Iso.inv_ext ?_
  rw [localHomologySingletonIso_hom, ← h, Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans,
    eqToHom_refl]

/-- **The local homology at a point with a chart is nontrivial** in the top degree `n`, with
nontrivial coefficients: through the chart, `Hₙ(M, M ∖ {x}; N)` is a copy of `N`. -/
theorem nontrivial_localHomology_singleton {R : Type*} [Ring R] (N : ModuleCat.{w} R)
    [Nontrivial N] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (hn : finrank ℝ E = n) : Nontrivial (localHomology N ({x} : Set M) n : ModuleCat.{w} R) := by
  subst hn
  exact (singularHomologyComplSingletonFinrankIso N φ hx).toLinearEquiv.toEquiv.nontrivial

end TauCeti
