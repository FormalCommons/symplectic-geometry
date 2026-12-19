/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Cochain
public import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly

/-!
# The flipped flag bicomplex of an interval diagram of cochain complexes

Let `A` be an interval diagram on a partially ordered set `S` with values in `ℤ`-graded cochain
complexes. Tau Ceti's flag complex `TauCeti.IntervalDiagram.flagComplex A` is a chain complex,
indexed by `ℕ`, of cochain complexes. This file flips it, so that the outer index is the cochain
degree `q`, and extends each inner chain complex along `ComplexShape.embeddingUpIntLE 0`, so that
the flags with `p + 1` vertices sit in the inner degree `-p`. The result,
`TauCeti.IntervalDiagram.flagFlipBicomplex A`, is a bicomplex over `ComplexShape.up ℤ` in both
directions, whose term in bidegree `(q, -p)` is the direct sum of the terms `A[s₀, sₚ]^q` over the
flags `s₀ < ⋯ < sₚ`, and whose other terms vanish. It is the flip of the bicomplex
`TauCeti.IntervalDiagram.flagBicomplex A` of `IntervalDiagram/Cochain.lean`.

For finite `S` only the rows `1 - Nat.card S ≤ j ≤ 0` can be nonzero, so the bicomplex has a total
complex. When every value of `A` is strictly supported in degrees `≤ N`, so is the bicomplex in
the outer index (`TauCeti.IntervalDiagram.isStrictlySupported_flagFlipBicomplex`).

## Main definitions

* `TauCeti.IntervalDiagram.flagFlipBicomplexFunctor`: the flipped and extended flag complex, as a
  functor of the interval diagram, and `TauCeti.IntervalDiagram.flagFlipBicomplex`, its value.
* `TauCeti.IntervalDiagram.flagFlipBicomplexXXIso`: its term in bidegree `(q, -p)` is the degree
  `q` term of the degree `p` term of the flag complex.
* `TauCeti.IntervalDiagram.flagFlipBicomplexι`: the inclusion of the summand of a flag.

## Main results

* `TauCeti.IntervalDiagram.flagFlipBicomplex_hom_ext`: morphisms out of a term agree when they
  agree on the summands.
* `TauCeti.IntervalDiagram.flagFlipBicomplexι_flagFlipBicomplexFunctor_map`: naturality of the
  summand inclusions.
* `TauCeti.IntervalDiagram.isZero_flagFlipBicomplex_X_X`: the vanishing of the rows outside
  `[1 - Nat.card S, 0]`, and the `HasTotal` instance that follows.
* `TauCeti.IntervalDiagram.isZero_flagFlipBicomplex_X`: the vanishing of the outer terms above the
  degrees of the values.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.7][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset

universe w v u

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w} [PartialOrder S] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{w} C]

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts hasZeroObject_of_hasInitial_object

variable (S C) in
/-- The *flipped flag bicomplex*, as a functor of the interval diagram: Tau Ceti's flag complex,
flipped so that the outer index is the cochain degree `q`, with each inner chain complex extended
along `ComplexShape.embeddingUpIntLE 0`, so that the flags with `p + 1` vertices sit in the inner
degree `-p`. -/
-- The body is exposed so that its values and maps are definitionally the extended flips of the
-- flag complexes and of their maps (`flagFlipBicomplexFunctor_map`, `flagFlipBicomplexXXIso`).
@[expose]
def flagFlipBicomplexFunctor :
    IntervalDiagram S (CochainComplex C ℤ) ⥤
      HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  flagComplexFunctor S _ ⋙ HomologicalComplex₂.flipFunctor C _ _ ⋙
    ((ComplexShape.embeddingUpIntLE 0).extendFunctor C).mapHomologicalComplex _

/-- The *flipped flag bicomplex* of an interval diagram `A` of cochain complexes, the value of
`flagFlipBicomplexFunctor` on `A`. -/
abbrev flagFlipBicomplex (A : IntervalDiagram S (CochainComplex C ℤ)) :
    HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (flagFlipBicomplexFunctor S C).obj A

/-- The flipped flag bicomplex of `A` is the extension of the flip of the flag complex of `A`. -/
lemma flagFlipBicomplex_eq (A : IntervalDiagram S (CochainComplex C ℤ)) :
    flagFlipBicomplex A =
      (((ComplexShape.embeddingUpIntLE 0).extendFunctor C).mapHomologicalComplex _).obj
        ((HomologicalComplex₂.flipFunctor C _ _).obj A.flagComplex) :=
  (rfl)

/-- The map of flipped flag bicomplexes induced by a map of interval diagrams is the extension
of the flip of the induced map of flag complexes. -/
lemma flagFlipBicomplexFunctor_map {A B : IntervalDiagram S (CochainComplex C ℤ)} (α : A ⟶ B) :
    (flagFlipBicomplexFunctor S C).map α =
      (((ComplexShape.embeddingUpIntLE 0).extendFunctor C).mapHomologicalComplex _).map
        ((HomologicalComplex₂.flipFunctor C _ _).map (flagComplexMap α)) :=
  (rfl)

/-- The term of the flipped flag bicomplex in bidegree `(q, -p)` is the degree `q` term of the
degree `p` term of the flag complex. -/
def flagFlipBicomplexXXIso (A : IntervalDiagram S (CochainComplex C ℤ)) (p : ℕ) (q : ℤ) :
    ((flagFlipBicomplex A).X q).X (-p) ≅ (A.flagComplex.X p).X q :=
  (((HomologicalComplex₂.flipFunctor C _ _).obj A.flagComplex).X q).extendXIso _ (by simp)

/-- The isomorphisms `flagFlipBicomplexXXIso` are natural in the interval diagram. -/
@[reassoc]
lemma flagFlipBicomplexXXIso_inv_naturality {A B : IntervalDiagram S (CochainComplex C ℤ)}
    (α : A ⟶ B) (p : ℕ) (q : ℤ) :
    (flagFlipBicomplexXXIso A p q).inv ≫ (((flagFlipBicomplexFunctor S C).map α).f q).f (-p) =
      ((flagComplexMap α).f p).f q ≫ (flagFlipBicomplexXXIso B p q).inv := by
  rw [Iso.inv_comp_eq, flagFlipBicomplexFunctor_map, Functor.mapHomologicalComplex_map_f,
    ComplexShape.Embedding.extendFunctor_map, HomologicalComplex.extendMap_f _ _ (i := p) (by simp),
    HomologicalComplex₂.flipFunctor_map_f_f]
  rw [flagFlipBicomplexXXIso, flagFlipBicomplexXXIso]
  -- The two sides differ only in the implicit objects of the composites, which are the terms of
  -- the flipped flag bicomplexes written through `flagFlipBicomplexFunctor` or unfolded.
  rfl

/-- The inclusion of the term `A[s₀, sₚ]^q` of a flag `s` with `p + 1` vertices in the term of the
flipped flag bicomplex in bidegree `(q, -p)`. -/
def flagFlipBicomplexι (A : IntervalDiagram S (CochainComplex C ℤ))
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (q : ℤ) :
    (A.obj (op (flagInterval hs))).X q ⟶ ((flagFlipBicomplex A).X q).X (-p) :=
  (A.flagComplexι hs hp).f q ≫ (flagFlipBicomplexXXIso A p q).inv

lemma flagFlipBicomplexι_def (A : IntervalDiagram S (CochainComplex C ℤ))
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (q : ℤ) :
    A.flagFlipBicomplexι hs hp q =
      (A.flagComplexι hs hp).f q ≫ (flagFlipBicomplexXXIso A p q).inv :=
  (rfl)

@[reassoc (attr := simp)]
lemma flagFlipBicomplexι_flagFlipBicomplexXXIso_hom (A : IntervalDiagram S (CochainComplex C ℤ))
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (q : ℤ) :
    A.flagFlipBicomplexι hs hp q ≫ (flagFlipBicomplexXXIso A p q).hom =
      (A.flagComplexι hs hp).f q := by
  simp [flagFlipBicomplexι_def]

/-- Morphisms out of the term of the flipped flag bicomplex in bidegree `(q, -p)` agree when they
agree on the summand of every flag with `p + 1` vertices. -/
@[ext]
lemma flagFlipBicomplex_hom_ext {A : IntervalDiagram S (CochainComplex C ℤ)} {p : ℕ} {q : ℤ}
    {Y : C} {f g : ((flagFlipBicomplex A).X q).X (-p) ⟶ Y}
    (h : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (hp : #s = p + 1),
      A.flagFlipBicomplexι hs hp q ≫ f = A.flagFlipBicomplexι hs hp q ≫ g) :
    f = g := by
  rw [← cancel_epi (flagFlipBicomplexXXIso A p q).inv]
  refine Cofan.IsColimit.hom_ext (isColimitFlagComplexXCofan A p q) _ _ fun s ↦ ?_
  simpa only [flagFlipBicomplexι_def, Category.assoc, cofan_mk_inj] using
    h s.val s.property.1 s.property.2

/-- The map of flipped flag bicomplexes induced by `α` acts on each summand by the component of
`α`. -/
@[reassoc (attr := simp)]
lemma flagFlipBicomplexι_flagFlipBicomplexFunctor_map
    {A B : IntervalDiagram S (CochainComplex C ℤ)} (α : A ⟶ B) {s : Finset (LinearExtension S)}
    (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (q : ℤ) :
    A.flagFlipBicomplexι hs hp q ≫ (((flagFlipBicomplexFunctor S C).map α).f q).f (-p) =
      (α.app (op (flagInterval hs))).f q ≫ B.flagFlipBicomplexι hs hp q := by
  rw [flagFlipBicomplexι_def, flagFlipBicomplexι_def, Category.assoc,
    flagFlipBicomplexXXIso_inv_naturality, ← HomologicalComplex.comp_f_assoc,
    flagComplexι_flagComplexMap_f, HomologicalComplex.comp_f_assoc]

/-- The rows of the flipped flag bicomplex vanish outside `[1 - Nat.card S, 0]`. -/
lemma isZero_flagFlipBicomplex_X_X [Finite S] (A : IntervalDiagram S (CochainComplex C ℤ))
    (q : ℤ) {j : ℤ} (hj : j < 1 - Nat.card S ∨ 0 < j) :
    IsZero (((flagFlipBicomplex A).X q).X j) := by
  by_cases h : 0 < j
  · exact HomologicalComplex.isZero_extend_X _ _ _ fun i hi ↦ by
      simp only [ComplexShape.embeddingUpIntLE_f, zero_sub] at hi
      omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -k := ⟨(-j).toNat, by omega⟩
    exact ((HomologicalComplex.eval _ _ q).map_isZero
      ((isZero_flagBicomplex_X A hj).of_iso (flagBicomplexXIso A k).symm)).of_iso
        (flagFlipBicomplexXXIso A k q)

instance [Finite S] (A : IntervalDiagram S (CochainComplex C ℤ)) :
    (flagFlipBicomplex A).HasTotal (ComplexShape.up ℤ) :=
  HomologicalComplex₂.hasTotal_of_finite_antidiagonals _ fun n ↦
    (Set.finite_Icc n (n - 1 + Nat.card S)).subset fun q hq ↦ by
      by_contra h
      exact hq (isZero_flagFlipBicomplex_X_X A q
        (by simp only [Set.mem_Icc, not_and_or, not_le] at h; omega))

/-- When every value of `A` is strictly supported in degrees `≤ N`, the outer terms of the flipped
flag bicomplex vanish in the degrees `q > N`: each of their terms is a coproduct of degree `q`
terms of values of `A`. -/
lemma isZero_flagFlipBicomplex_X (A : IntervalDiagram S (CochainComplex C ℤ)) (N : ℤ)
    [∀ I, (A.obj I).IsStrictlyLE N] {q : ℤ} (hq : N < q) :
    IsZero ((flagFlipBicomplex A).X q) := by
  refine ((ComplexShape.embeddingUpIntLE 0).extendFunctor C).map_isZero ?_
  rw [IsZero.iff_id_eq_zero]
  ext p : 1
  rw [HomologicalComplex.id_f, HomologicalComplex.zero_f]
  exact Cofan.IsColimit.hom_ext (isColimitFlagComplexXCofan A p q) _ _ fun s ↦
    ((A.obj _).isZero_of_isStrictlyLE N q hq).eq_of_src _ _

/-- When every value of `A` is strictly supported in degrees `≤ N`, the flipped flag bicomplex is
strictly supported in the outer degrees `≤ N`. -/
instance isStrictlySupported_flagFlipBicomplex (A : IntervalDiagram S (CochainComplex C ℤ))
    (N : ℤ) [∀ I, (A.obj I).IsStrictlyLE N] :
    (flagFlipBicomplex A).IsStrictlySupported (ComplexShape.embeddingUpIntLE N) where
  isZero q hq := isZero_flagFlipBicomplex_X A N <| by
    by_contra h
    exact hq (N - q).toNat (by simp; omega)

end IntervalDiagram

end TauCeti
