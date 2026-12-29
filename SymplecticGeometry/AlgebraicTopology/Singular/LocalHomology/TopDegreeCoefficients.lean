/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.AlgebraicTopology.Singular.Coefficients.Disk
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients

/-!
# The top local homology at a point is natural in the coefficients

Let `φ : M ⇀ E` be a chart at a point `x` of a `T₁` space `M`, into a finite-dimensional real
normed space `E` of dimension `d`. Tau Ceti identifies the local homology `H_d(M, M ∖ {x}; R)` with
the coefficient object `R`: by `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq` when
`d = n + 1`, and uniformly in `d` by `TauCeti.singularHomologyComplSingletonFinrankIso`. This file
shows that both identifications are natural in the coefficients: a morphism `ψ : R ⟶ R'` of an
abelian category induces on local homology the map that corresponds to `ψ`.

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_hom_coefficient_naturality` and its
  inverse form `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_inv_coefficient_naturality`.
* `TauCeti.singularHomologyComplSingletonFinrankIso_hom_coefficient_naturality` and its inverse
  form `TauCeti.singularHomologyComplSingletonFinrankIso_inv_coefficient_naturality`.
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
  coefficients) and Section 3.3 (local homology at a point of a manifold).
-/

public section

noncomputable section

open CategoryTheory Limits Module

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (ψ : R ⟶ R')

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

variable [FiniteDimensional ℝ E]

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
