/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Cochain
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.FlagComplexComp
public import SymplecticGeometry.Algebra.Homology.Embedding.Restriction
public import SymplecticGeometry.Algebra.Homology.TotalComplex.Extend
public import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
import Mathlib.Tactic.Ring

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
the outer index (`TauCeti.IntervalDiagram.isStrictlySupported_flagFlipBicomplex`). Then the
bicomplex can also be built from chain complexes: restrict every value of `A` along
`ComplexShape.embeddingUpIntLE N`, take the flipped flag complex of the resulting diagram of
chain complexes indexed by `ℕ`, and extend it along `embeddingUpIntLE N` and `embeddingUpIntLE 0`
(`HomologicalComplex₂.extendFunctor`). The result is isomorphic to the flipped flag bicomplex
(`TauCeti.IntervalDiagram.flagFlipBicomplexRestrictionIso`), by an isomorphism that is the
identity on the summand of each flag and is natural in `A`. The flag complex of the restricted
diagram is the restriction of the flag complex of `A` (`flagComplexCompIso`), so the extension is
Mathlib's stupid truncation `HomologicalComplex.stupidTrunc`, and the projection
`HomologicalComplex.πStupidTrunc` is an isomorphism for a complex strictly supported in degrees
`≤ N`. Passing between a cochain complex and its stupid truncation in this way follows Tau Ceti's
`TopCat.KPresheaf.isHomotopyKSheaf_intervalDiagramTotal`.

For finite `S` and values strictly supported in degrees `≤ N`, the flag total of the restricted
diagram, extended back along `embeddingUpIntLE N`, is the total complex of the flipped flag
bicomplex (`TauCeti.IntervalDiagram.flagFlipBicomplexTotalIso`). This removes the truncation from
the flag total that Tau Ceti's `TopCat.KPresheaf.intervalDiagramTotal` forms. The isomorphism
passes to the total of the flipped flag complex (`HomologicalComplex₂.totalFlipIso`, as in Tau
Ceti's `TauCeti.IntervalDiagram.totalFunctorIsoFlip`), commutes the total with the extension
(`HomologicalComplex₂.totalExtendIso`) and then applies
`TauCeti.IntervalDiagram.flagFlipBicomplexRestrictionIso`. On the summand of a flag with `p + 1`
vertices in the restricted degree `k` it is the multiplication by `(p * (k + N)).negOnePow`: the
Koszul sign `(-1) ^ (p * k)` of the flip times the sign `(N * p).negOnePow` by which the tensor
signs of `down ℕ` and `up ℤ` differ.

Composing the isomorphisms for two degrees `N` and `N'` that both bound the values gives
`TauCeti.IntervalDiagram.totalExtendTruncIso`, which identifies the extended flag totals formed
at `N` and at `N'`. The two signs agree, since the cochain degree `q` is `N - k`, so that
`k + N` has the parity of `q` whatever `N` is; so this isomorphism is the identity on the
summands, which `πStupidTrunc_extendMap_vertexι_totalExtendTruncIso_hom` checks for the
one-vertex flags. A cocone `c` over `A` whose point is strictly supported in degrees `≤ N` and
`≤ N'` induces, through Tau Ceti's `TauCeti.IntervalDiagram.totalDesc` of its restriction, a map
from the extended flag total formed at either degree to `c.pt`; the map is the leg of `c` on the
one-vertex flags and zero on the longer ones, so `totalExtendTruncIso` carries one to the other
(`TauCeti.IntervalDiagram.totalExtendTruncIso_hom_extendMap_totalDesc`).

## Main definitions

* `TauCeti.IntervalDiagram.flagFlipBicomplexFunctor`: the flipped and extended flag complex, as a
  functor of the interval diagram, and `TauCeti.IntervalDiagram.flagFlipBicomplex`, its value.
* `TauCeti.IntervalDiagram.flagFlipBicomplexXXIso`: its term in bidegree `(q, -p)` is the degree
  `q` term of the degree `p` term of the flag complex.
* `TauCeti.IntervalDiagram.flagFlipBicomplexι`: the inclusion of the summand of a flag.
* `TauCeti.IntervalDiagram.flagFlipBicomplexRestrictionIso`: for values strictly supported in
  degrees `≤ N`, the flipped flag bicomplex as the extension of the flipped flag complex of the
  restricted diagram.
* `TauCeti.IntervalDiagram.flagFlipBicomplexTotalIso`: for finite `S` and values strictly
  supported in degrees `≤ N`, the extended flag total of the restricted diagram as the total
  complex of the flipped flag bicomplex.
* `TauCeti.IntervalDiagram.totalExtendTruncIso`: for finite `S` and values strictly supported in
  degrees `≤ N` and `≤ N'`, the extended flag totals formed at `N` and at `N'`, identified.

## Main results

* `TauCeti.IntervalDiagram.flagFlipBicomplex_hom_ext`: morphisms out of a term agree when they
  agree on the summands.
* `TauCeti.IntervalDiagram.flagFlipBicomplexι_flagFlipBicomplexFunctor_map`: naturality of the
  summand inclusions.
* `TauCeti.IntervalDiagram.isZero_flagFlipBicomplex_X_X`: the vanishing of the rows outside
  `[1 - Nat.card S, 0]`, and the `HasTotal` instance that follows.
* `TauCeti.IntervalDiagram.isZero_flagFlipBicomplex_X`: the vanishing of the outer terms above the
  degrees of the values.
* `TauCeti.IntervalDiagram.flagComplexι_flagFlipBicomplexRestrictionIso_hom`,
  `TauCeti.IntervalDiagram.flagFlipBicomplexRestrictionIso_hom_naturality`: that isomorphism on
  the summands, and its naturality.
* `TauCeti.IntervalDiagram.flagComplexι_ιTotal_flagFlipBicomplexTotalIso_hom`,
  `TauCeti.IntervalDiagram.flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f`,
  `TauCeti.IntervalDiagram.flagFlipBicomplexTotalIso_hom_naturality`: the isomorphism
  `flagFlipBicomplexTotalIso` and its inverse on the summands, with their sign, and its
  naturality.
* `TauCeti.IntervalDiagram.totalExtendTruncIso_hom_naturality`,
  `TauCeti.IntervalDiagram.πStupidTrunc_extendMap_vertexι_totalExtendTruncIso_hom`: the naturality
  of `totalExtendTruncIso`, and its compatibility with the inclusions of one-vertex flags.
* `TauCeti.IntervalDiagram.totalExtendTruncIso_hom_extendMap_totalDesc`: `totalExtendTruncIso`
  carries the map induced by a cocone at one truncation degree to that at the other.
* `TauCeti.IntervalDiagram.extendMap_totalDesc_comp_inv_πStupidTrunc_naturality`: the maps that
  cocones induce on the extended flag totals at one truncation degree are natural in a map of
  cocones over a map of interval diagrams.
* `TauCeti.IntervalDiagram.extendMap_totalDesc_comp_inv_πStupidTrunc_comp`: a map of cocones
  over a map of interval diagrams makes the maps that they induce on the extended flag totals,
  formed at two truncation degrees, commute with `totalExtendTruncIso`.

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

section Restriction

open ComplexShape

variable (A : IntervalDiagram S (CochainComplex C ℤ)) (N : ℤ) [∀ I, (A.obj I).IsStrictlyLE N]

/-- When every value of `A` is strictly supported in degrees `≤ N`, the flipped flag bicomplex of
`A` is the extension along `embeddingUpIntLE N` and `embeddingUpIntLE 0` of the flipped flag
complex of the diagram of chain complexes obtained by restricting every value of `A` along
`embeddingUpIntLE N`. The flag complex of the restricted diagram is the restriction of the flag
complex of `A` (`flagComplexCompIso`); extending it back gives the stupid truncation of the flipped
flag bicomplex (`HomologicalComplex₂.extendFunctor_obj_flipFunctor_obj_restriction_eq_stupidTrunc`),
which the bicomplex is isomorphic to, since it is strictly supported in the outer degrees `≤ N`
(`isStrictlySupported_flagFlipBicomplex`). -/
def flagFlipBicomplexRestrictionIso :
    (HomologicalComplex₂.extendFunctor C (embeddingUpIntLE N) (embeddingUpIntLE 0)).obj
        ((HomologicalComplex₂.flipFunctor C _ _).obj
          (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C))) ≅
      flagFlipBicomplex A :=
  (HomologicalComplex₂.extendFunctor C _ _).mapIso
      ((HomologicalComplex₂.flipFunctor C _ _).mapIso (flagComplexCompIso _ A)) ≪≫
    eqToIso ((HomologicalComplex₂.extendFunctor_obj_flipFunctor_obj_restriction_eq_stupidTrunc
        _ _ _).trans
      (congrArg (·.stupidTrunc (embeddingUpIntLE N)) (flagFlipBicomplex_eq A).symm)) ≪≫
    (asIso ((flagFlipBicomplex A).πStupidTrunc (embeddingUpIntLE N))).symm

lemma flagFlipBicomplexRestrictionIso_hom :
    (flagFlipBicomplexRestrictionIso A N).hom =
      (HomologicalComplex₂.extendFunctor C _ _).map
          ((HomologicalComplex₂.flipFunctor C _ _).map (flagComplexCompIso _ A).hom) ≫
        eqToHom ((HomologicalComplex₂.extendFunctor_obj_flipFunctor_obj_restriction_eq_stupidTrunc
            _ _ _).trans
          (congrArg (·.stupidTrunc (embeddingUpIntLE N)) (flagFlipBicomplex_eq A).symm)) ≫
        (asIso ((flagFlipBicomplex A).πStupidTrunc (embeddingUpIntLE N))).inv :=
  (rfl)

/-- Followed by the projection to the stupid truncation, the isomorphism
`flagFlipBicomplexRestrictionIso` is the extension of the flip of `flagComplexCompIso`. -/
@[reassoc]
lemma flagFlipBicomplexRestrictionIso_hom_πStupidTrunc :
    (flagFlipBicomplexRestrictionIso A N).hom ≫
        (flagFlipBicomplex A).πStupidTrunc (embeddingUpIntLE N) =
      (HomologicalComplex₂.extendFunctor C _ _).map
          ((HomologicalComplex₂.flipFunctor C _ _).map (flagComplexCompIso _ A).hom) ≫
        eqToHom ((HomologicalComplex₂.extendFunctor_obj_flipFunctor_obj_restriction_eq_stupidTrunc
            _ _ _).trans
          (congrArg (·.stupidTrunc (embeddingUpIntLE N)) (flagFlipBicomplex_eq A).symm)) := by
  rw [flagFlipBicomplexRestrictionIso_hom, Category.assoc, Category.assoc, asIso_inv,
    IsIso.inv_hom_id, Category.comp_id]

/-- The isomorphism `flagFlipBicomplexRestrictionIso` on the summand of a flag `s` with `p + 1`
vertices in the bidegree `(q, -p)`, where `q = N - k`: the inclusion of the term
`A[s₀, sₚ]^q` of the flag, read as the term in degree `k` of the restricted complex, in the flipped
flag complex of the restricted diagram, followed by `HomologicalComplex₂.extendFunctorObjXXIso`
and the isomorphism, is the inclusion `flagFlipBicomplexι` of the summand of `s`. -/
@[reassoc]
lemma flagComplexι_flagFlipBicomplexRestrictionIso_hom
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) {k : ℕ} {q : ℤ}
    (hq : (embeddingUpIntLE N).f k = q) :
    (flagComplexι (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) hs hp).f k ≫
        (HomologicalComplex₂.extendFunctorObjXXIso
          ((HomologicalComplex₂.flipFunctor C _ _).obj
            (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C))) hq
          (e₂ := embeddingUpIntLE 0) (j := p) (j' := -(p : ℤ)) (by simp)).inv ≫
        ((flagFlipBicomplexRestrictionIso A N).hom.f q).f (-p) =
      ((A.obj (op (flagInterval hs))).restrictionXIso _ hq).hom ≫ A.flagFlipBicomplexι hs hp q := by
  subst hq
  rw [flagFlipBicomplexRestrictionIso_hom, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex₂.extendFunctorObjXXIso_inv_naturality_assoc,
    HomologicalComplex₂.flipFunctor_map_f_f, ← HomologicalComplex.comp_f_assoc,
    flagComplexι_flagComplexCompIso_hom_f, asIso_inv, HomologicalComplex.Hom.inv_f_apply,
    HomologicalComplex.Hom.inv_f_apply, HomologicalComplex.eqToHom_f, HomologicalComplex.eqToHom_f]
  simp only [← Category.assoc, IsIso.comp_inv_eq]
  simp only [Category.assoc, HomologicalComplex.πStupidTrunc_f,
    HomologicalComplex.πStupidTruncf_eq, ComplexShape.Embedding.restrictionFunctor_map,
    HomologicalComplex.restrictionMap_f, HomologicalComplex.restrictionXIso, eqToIso_refl,
    Iso.refl_hom, Category.id_comp, flagFlipBicomplexι_def]
  congr 1
  rw [HomologicalComplex₂.extendFunctorObjXXIso_inv]
  -- The term of the extension of the flipped flag complex of the restricted diagram and that of the
  -- stupid truncation of the flipped flag bicomplex are the same object, written in two ways, so
  -- `eqToHom_refl` applies only up to unfolding; then both sides are the same composite.
  erw [eqToHom_refl, Category.comp_id]
  rfl

/-- The isomorphism `flagFlipBicomplexRestrictionIso` is natural in the interval diagram. -/
@[reassoc]
lemma flagFlipBicomplexRestrictionIso_hom_naturality {A B : IntervalDiagram S (CochainComplex C ℤ)}
    (α : A ⟶ B) (N : ℤ) [∀ I, (A.obj I).IsStrictlyLE N] [∀ I, (B.obj I).IsStrictlyLE N] :
    (HomologicalComplex₂.extendFunctor C (embeddingUpIntLE N) (embeddingUpIntLE 0)).map
        ((HomologicalComplex₂.flipFunctor C _ _).map
          (flagComplexMap (Functor.whiskerRight α ((embeddingUpIntLE N).restrictionFunctor C)))) ≫
        (flagFlipBicomplexRestrictionIso B N).hom =
      (flagFlipBicomplexRestrictionIso A N).hom ≫ (flagFlipBicomplexFunctor S C).map α := by
  rw [← cancel_mono ((flagFlipBicomplex B).πStupidTrunc (embeddingUpIntLE N)), Category.assoc,
    Category.assoc, flagFlipBicomplexRestrictionIso_hom_πStupidTrunc,
    ← HomologicalComplex.πStupidTrunc_naturality,
    flagFlipBicomplexRestrictionIso_hom_πStupidTrunc_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp, flagComplexMap_flagComplexCompIso_hom, Functor.map_comp, Functor.map_comp,
    Category.assoc]
  congr 1
  ext i' j'
  simp only [HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f]
  -- As above, both `eqToHom` are identities of one object written in two ways, and the two maps
  -- are the same map, the extension of the restriction of the flip of `flagComplexMap α`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end Restriction

section Total

open ComplexShape

variable [Finite S] (A : IntervalDiagram S (CochainComplex C ℤ)) (N : ℤ)
  [∀ I, (A.obj I).IsStrictlyLE N]

/-- When every value of `A` is strictly supported in degrees `≤ N`, the flag total of the diagram
of chain complexes obtained by restricting every value of `A` along `embeddingUpIntLE N`, extended
back along `embeddingUpIntLE N`, is the total complex of the flipped flag bicomplex of `A`. It is
the composite of three isomorphisms: the extension of `HomologicalComplex₂.totalFlipIso`, which
is the component at the restricted diagram of Tau Ceti's `totalFunctorIsoFlip` (the flag total as
the total of the flipped flag complex); `HomologicalComplex₂.totalExtendIso` with the signs
`ComplexShape.areTotalCompatible_embeddingUpIntLE_zero_right N`; and the total of
`flagFlipBicomplexRestrictionIso`. On the summand of a flag with `p + 1` vertices in the restricted
degree `k` it is the multiplication by `(p * (k + N)).negOnePow`
(`flagComplexι_ιTotal_flagFlipBicomplexTotalIso_hom`). -/
def flagFlipBicomplexTotalIso :
    (total (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)).extend (embeddingUpIntLE N) ≅
      (flagFlipBicomplex A).total (up ℤ) :=
  ((embeddingUpIntLE N).extendFunctor C).mapIso
      (HomologicalComplex₂.totalFlipIso
        (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)) (down ℕ)).symm ≪≫
    HomologicalComplex₂.totalExtendIso (areTotalCompatible_embeddingUpIntLE_zero_right N)
      (HomologicalComplex₂.flip (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C))) ≪≫
    HomologicalComplex₂.total.mapIso (flagFlipBicomplexRestrictionIso A N) (up ℤ)

lemma flagFlipBicomplexTotalIso_hom :
    (flagFlipBicomplexTotalIso A N).hom =
      HomologicalComplex.extendMap
          (HomologicalComplex₂.totalFlipIso
            (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)) (down ℕ)).inv
          (embeddingUpIntLE N) ≫
        (HomologicalComplex₂.totalExtendIso (areTotalCompatible_embeddingUpIntLE_zero_right N)
          (HomologicalComplex₂.flip
            (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)))).hom ≫
        HomologicalComplex₂.total.map (flagFlipBicomplexRestrictionIso A N).hom (up ℤ) :=
  (rfl)

/-- The isomorphism `flagFlipBicomplexTotalIso` on the summand of a flag `s` with `p + 1` vertices
and the restricted degree `k`, that is, the cochain degree `q = N - k`: it is the multiplication by
the sign `(p * (k + N)).negOnePow` followed by the inclusion `flagFlipBicomplexι` of the summand of
`s` in bidegree `(q, -p)`. The sign is the product of the Koszul sign `(-1) ^ (p * k)` of
`HomologicalComplex₂.totalFlipIso` and the sign `(N * p).negOnePow` of
`ComplexShape.areTotalCompatible_embeddingUpIntLE_zero_right`. -/
@[reassoc]
lemma flagComplexι_ιTotal_flagFlipBicomplexTotalIso_hom
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) {k n : ℕ}
    (hkn : ComplexShape.π (down ℕ) (down ℕ) (down ℕ) (p, k) = n) {q n' : ℤ}
    (hq : (embeddingUpIntLE N).f k = q) (hn : (embeddingUpIntLE N).f n = n') :
    (flagComplexι (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) hs hp).f k ≫
        HomologicalComplex₂.ιTotal (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C))
          (down ℕ) p k n hkn ≫
        ((total (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)).extendXIso _ hn).inv ≫
        (flagFlipBicomplexTotalIso A N).hom.f n' =
      ((p : ℤ) * (k + N)).negOnePow •
        (((A.obj (op (flagInterval hs))).restrictionXIso _ hq).hom ≫
          A.flagFlipBicomplexι hs hp q ≫
          (flagFlipBicomplex A).ιTotal (up ℤ) q (-p) n' (by
            simp only [ComplexShape.π_def, embeddingUpIntLE_f] at hkn hq hn ⊢
            omega)) := by
  rw [flagFlipBicomplexTotalIso_hom, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ _ hn, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_inv_assoc, Linear.units_smul_comp,
    Linear.comp_units_smul,
    HomologicalComplex₂.ιTotal_extendXIso_inv_totalExtendIso_hom_f_assoc (hi := rfl)
      (hj := (by simp : (embeddingUpIntLE 0).f p = -(p : ℤ)))]
  subst hq
  have key : ∀ (h) {Z : C}
      (g : ((((HomologicalComplex₂.extendFunctor C (embeddingUpIntLE N) (embeddingUpIntLE 0)).obj
        (HomologicalComplex₂.flip
          (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)))).total (up ℤ)).X n' ⟶ Z)),
      (HomologicalComplex₂.extendFunctorObjXXIso (i := k) (i' := (embeddingUpIntLE N).f k)
          (j := p) (j' := -(p : ℤ)) _ rfl (by simp)).inv ≫
          HomologicalComplex₂.ιTotal _ (up ℤ) _ (-(p : ℤ)) n' h ≫ g =
        (HomologicalComplex₂.extendFunctorObjXXIso (i := k) (j := p) (j' := -(p : ℤ))
          ((HomologicalComplex₂.flipFunctor C _ _).obj
            (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C))) rfl (by simp)).inv ≫
          HomologicalComplex₂.ιTotal
            ((HomologicalComplex₂.extendFunctor C (embeddingUpIntLE N) (embeddingUpIntLE 0)).obj
              ((HomologicalComplex₂.flipFunctor C _ _).obj
                (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C))))
            (up ℤ) _ (-(p : ℤ)) n' h ≫ g := fun _ _ _ =>
    -- The two sides differ only in writing the flipped flag complex as `HomologicalComplex₂.flip`
    -- or through `HomologicalComplex₂.flipFunctor`, as `flagFlipBicomplexRestrictionIso` does.
    rfl
  rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Category.assoc,
    key (by simp only [ComplexShape.π_def, embeddingUpIntLE_f] at hkn hn ⊢; omega),
    HomologicalComplex₂.ιTotal_map,
    flagComplexι_flagFlipBicomplexRestrictionIso_hom_assoc]
  congr 1
  rw [ComplexShape.σ_down_ℕ, Int.units_inv_eq_self, ← zpow_natCast, ← Int.negOnePow_def,
    ← Int.negOnePow_add]
  congr 1
  rw [Nat.cast_mul]
  ring

/-- The inverse of `flagFlipBicomplexTotalIso` on the summand of a flag `s` with `p + 1` vertices
in the bidegree `(q, -p)`, where `q = N - k`: it is the multiplication by the sign
`(p * (k + N)).negOnePow` followed by the inclusion of the summand of `s` in the flag total of the
restricted diagram, in the degree `m = k + p`. This is the inverse form of
`flagComplexι_ιTotal_flagFlipBicomplexTotalIso_hom`. -/
@[reassoc]
lemma flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p k m : ℕ} (hp : #s = p + 1)
    (hkm : ComplexShape.π (down ℕ) (down ℕ) (down ℕ) (p, k) = m) {q n : ℤ}
    (hq : (embeddingUpIntLE N).f k = q) (hn : (embeddingUpIntLE N).f m = n)
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (q, -(p : ℤ)) = n) :
    A.flagFlipBicomplexι hs hp q ≫ (flagFlipBicomplex A).ιTotal (up ℤ) q (-p) n h ≫
        (flagFlipBicomplexTotalIso A N).inv.f n =
      ((p : ℤ) * (k + N)).negOnePow •
        (((A.obj (op (flagInterval hs))).restrictionXIso _ hq).inv ≫
          (flagComplexι (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) hs hp).f k ≫
          HomologicalComplex₂.ιTotal (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C))
            (down ℕ) p k m hkm ≫
          ((total (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)).extendXIso _ hn).inv) := by
  rw [← cancel_mono ((flagFlipBicomplexTotalIso A N).hom.f n)]
  simp only [Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, Category.comp_id, Linear.units_smul_comp,
    flagComplexι_ιTotal_flagFlipBicomplexTotalIso_hom A N hs hp hkm hq hn, Linear.comp_units_smul,
    smul_smul, Int.units_mul_self, one_smul, Iso.inv_hom_id_assoc]

/-- The isomorphism `flagFlipBicomplexTotalIso` is natural in the interval diagram. -/
@[reassoc]
lemma flagFlipBicomplexTotalIso_hom_naturality {A B : IntervalDiagram S (CochainComplex C ℤ)}
    (α : A ⟶ B) (N : ℤ) [∀ I, (A.obj I).IsStrictlyLE N] [∀ I, (B.obj I).IsStrictlyLE N] :
    HomologicalComplex.extendMap
        (totalMap (Functor.whiskerRight α ((embeddingUpIntLE N).restrictionFunctor C)))
        (embeddingUpIntLE N) ≫ (flagFlipBicomplexTotalIso B N).hom =
      (flagFlipBicomplexTotalIso A N).hom ≫
        HomologicalComplex₂.total.map ((flagFlipBicomplexFunctor S C).map α) (up ℤ) := by
  -- The map of totals is stated between the totals of `HomologicalComplex₂.flip`, as the source
  -- of `HomologicalComplex₂.totalExtendIso` in `flagFlipBicomplexTotalIso` is, so that
  -- `totalExtendIso_hom_naturality` applies to it.
  have h : totalMap (Functor.whiskerRight α ((embeddingUpIntLE N).restrictionFunctor C)) ≫
        (HomologicalComplex₂.totalFlipIso
          (flagComplex (B ⋙ (embeddingUpIntLE N).restrictionFunctor C)) (down ℕ)).inv =
      (HomologicalComplex₂.totalFlipIso
          (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)) (down ℕ)).inv ≫
        HomologicalComplex₂.total.map (K := HomologicalComplex₂.flip _)
          (L := HomologicalComplex₂.flip _) ((HomologicalComplex₂.flipFunctor C _ _).map
          (flagComplexMap (Functor.whiskerRight α ((embeddingUpIntLE N).restrictionFunctor C))))
          (down ℕ) := by
    -- This is the naturality square of Tau Ceti's `totalFunctorIsoFlip`.
    have := (totalFunctorIsoFlip S C).hom.naturality
      (Functor.whiskerRight α ((embeddingUpIntLE N).restrictionFunctor C))
    rwa [totalFunctorIsoFlip_hom_app, totalFunctorIsoFlip_hom_app] at this
  rw [flagFlipBicomplexTotalIso_hom, flagFlipBicomplexTotalIso_hom,
    ← HomologicalComplex.extendMap_comp_assoc, h, HomologicalComplex.extendMap_comp_assoc,
    HomologicalComplex₂.totalExtendIso_hom_naturality_assoc, Category.assoc, Category.assoc,
    ← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp,
    flagFlipBicomplexRestrictionIso_hom_naturality]

/-- The inverse of `flagFlipBicomplexTotalIso` is natural in the interval diagram. -/
@[reassoc]
lemma flagFlipBicomplexTotalIso_inv_naturality {A B : IntervalDiagram S (CochainComplex C ℤ)}
    (α : A ⟶ B) (N : ℤ) [∀ I, (A.obj I).IsStrictlyLE N] [∀ I, (B.obj I).IsStrictlyLE N] :
    HomologicalComplex₂.total.map ((flagFlipBicomplexFunctor S C).map α) (up ℤ) ≫
        (flagFlipBicomplexTotalIso B N).inv =
      (flagFlipBicomplexTotalIso A N).inv ≫
        HomologicalComplex.extendMap
          (totalMap (Functor.whiskerRight α ((embeddingUpIntLE N).restrictionFunctor C)))
          (embeddingUpIntLE N) := by
  rw [Iso.comp_inv_eq, Category.assoc, flagFlipBicomplexTotalIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-! ### Changing the truncation degree -/

variable (N' : ℤ) [∀ I, (A.obj I).IsStrictlyLE N']

/-- **The flag total does not depend on the truncation degree.** When every value of `A` is
strictly supported in degrees `≤ N` and in degrees `≤ N'`, the flag totals of the diagrams obtained
by restricting the values of `A` along `embeddingUpIntLE N` and along `embeddingUpIntLE N'`,
extended back to `ℤ`, are isomorphic: both are the total complex of the flipped flag bicomplex of
`A` (`flagFlipBicomplexTotalIso`). The signs `(p * (k + N)).negOnePow` of the two isomorphisms
agree, since `k + N = 2N - q` and `k' + N' = 2N' - q` have the parity of the cochain degree `q`,
so the isomorphism carries the summand of each flag to the summand of the same flag without a
sign; `πStupidTrunc_extendMap_vertexι_totalExtendTruncIso_hom` states this for the one-vertex
flags. -/
def totalExtendTruncIso :
    (total (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)).extend (embeddingUpIntLE N) ≅
      (total (A ⋙ (embeddingUpIntLE N').restrictionFunctor C)).extend (embeddingUpIntLE N') :=
  flagFlipBicomplexTotalIso A N ≪≫ (flagFlipBicomplexTotalIso A N').symm

lemma totalExtendTruncIso_hom :
    (totalExtendTruncIso A N N').hom =
      (flagFlipBicomplexTotalIso A N).hom ≫ (flagFlipBicomplexTotalIso A N').inv :=
  (rfl)

/-- The isomorphism `totalExtendTruncIso` is natural in the interval diagram. -/
@[reassoc]
lemma totalExtendTruncIso_hom_naturality {B : IntervalDiagram S (CochainComplex C ℤ)}
    (α : A ⟶ B) [∀ I, (B.obj I).IsStrictlyLE N] [∀ I, (B.obj I).IsStrictlyLE N'] :
    HomologicalComplex.extendMap
        (totalMap (Functor.whiskerRight α ((embeddingUpIntLE N).restrictionFunctor C)))
        (embeddingUpIntLE N) ≫ (totalExtendTruncIso B N N').hom =
      (totalExtendTruncIso A N N').hom ≫
        HomologicalComplex.extendMap
          (totalMap (Functor.whiskerRight α ((embeddingUpIntLE N').restrictionFunctor C)))
          (embeddingUpIntLE N') := by
  rw [totalExtendTruncIso_hom, totalExtendTruncIso_hom,
    flagFlipBicomplexTotalIso_hom_naturality_assoc, Category.assoc,
    flagFlipBicomplexTotalIso_inv_naturality]

omit [∀ I, (A.obj I).IsStrictlyLE N'] in
/-- In the cochain degree `q = N - k`, the inclusion of `A[m, m]` in the extended flag total,
followed by `flagFlipBicomplexTotalIso`, is the inclusion of the summand of the one-vertex flag
`m` in the total of the flipped flag bicomplex; it does not depend on `N`. -/
private lemma πStupidTrunc_extendMap_vertexι_flagFlipBicomplexTotalIso_hom_f (m : S) {k : ℕ}
    {q : ℤ} (hq : (embeddingUpIntLE N).f k = q) :
    ((A.obj (op (NonemptyInterval.pure m))).πStupidTrunc (embeddingUpIntLE N) ≫
        HomologicalComplex.extendMap (vertexι (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) m)
          (embeddingUpIntLE N) ≫ (flagFlipBicomplexTotalIso A N).hom).f q =
      (A.map (homOfLE (flagInterval_singleton_toLinearExtension m).le).op).f q ≫
        A.flagFlipBicomplexι (IsFlag.singleton (toLinearExtension m)) (card_singleton _) q ≫
        (flagFlipBicomplex A).ιTotal (up ℤ) q (-((0 : ℕ) : ℤ)) q (by simp) := by
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.πStupidTrunc_f,
    HomologicalComplex.πStupidTruncf_eq' _ _ hq, HomologicalComplex.extendMap_f _ _ hq]
  simp only [Category.assoc, Functor.comp_obj, Embedding.restrictionFunctor_obj,
    Iso.inv_hom_id_assoc]
  rw [vertexι_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    flagComplexι_ιTotal_flagFlipBicomplexTotalIso_hom A N (hkn := by simp) (hq := hq) (hn := hq)]
  subst hq
  simp [HomologicalComplex.restrictionXIso]

/-- The isomorphism `totalExtendTruncIso` commutes with the inclusions of the value `A[m, m]` on a
one-point interval in the extended flag totals: in either truncation degree, that inclusion is the
projection onto the stupid truncation followed by the extension of `vertexι`. -/
@[reassoc]
lemma πStupidTrunc_extendMap_vertexι_totalExtendTruncIso_hom (m : S) :
    (A.obj (op (NonemptyInterval.pure m))).πStupidTrunc (embeddingUpIntLE N) ≫
        HomologicalComplex.extendMap (vertexι (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) m)
          (embeddingUpIntLE N) ≫ (totalExtendTruncIso A N N').hom =
      (A.obj (op (NonemptyInterval.pure m))).πStupidTrunc (embeddingUpIntLE N') ≫
        HomologicalComplex.extendMap (vertexι (A ⋙ (embeddingUpIntLE N').restrictionFunctor C) m)
          (embeddingUpIntLE N') := by
  rw [totalExtendTruncIso_hom]
  simp only [← Category.assoc]
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  ext q
  by_cases hq : q ≤ N ∧ q ≤ N'
  · rw [πStupidTrunc_extendMap_vertexι_flagFlipBicomplexTotalIso_hom_f A N m
        (k := (N - q).toNat) (by simp; omega),
      πStupidTrunc_extendMap_vertexι_flagFlipBicomplexTotalIso_hom_f A N' m
        (k := (N' - q).toNat) (by simp; omega)]
  · refine IsZero.eq_of_src ?_ _ _
    rcases not_and_or.1 hq with hq | hq
    · exact CochainComplex.isZero_of_isStrictlyLE _ N q (by omega)
    · exact CochainComplex.isZero_of_isStrictlyLE _ N' q (by omega)

/-! ### The map induced by a cocone, at two truncation degrees -/

section Cocone

variable {A N} (c : Cocone A) [c.pt.IsStrictlyLE N]

/-- On the summand of a flag `s` with `p + 1` vertices in the bidegree `(q, -p)`, the inverse of
`flagFlipBicomplexTotalIso` followed by the extension of a chain map `g` out of the flag total and
the inverse of the projection onto the stupid truncation of `X` is, up to the sign
`(p * (k + N)).negOnePow`, the inclusion of the summand of `s` in the flag total of the restricted
diagram, in the degree `m = k + p` with `q = N - k`, followed by `g`. -/
private lemma flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_extendMap
    (X : CochainComplex C ℤ) [X.IsStrictlyLE N]
    (g : total (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) ⟶ X.restriction (embeddingUpIntLE N))
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p k m : ℕ} (hp : #s = p + 1)
    (hkm : ComplexShape.π (down ℕ) (down ℕ) (down ℕ) (p, k) = m) {q n : ℤ}
    (hq : (embeddingUpIntLE N).f k = q) (hn : (embeddingUpIntLE N).f m = n)
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (q, -(p : ℤ)) = n) :
    A.flagFlipBicomplexι hs hp q ≫ (flagFlipBicomplex A).ιTotal (up ℤ) q (-p) n h ≫
        ((flagFlipBicomplexTotalIso A N).inv ≫ HomologicalComplex.extendMap g (embeddingUpIntLE N) ≫
          inv (X.πStupidTrunc (embeddingUpIntLE N))).f n =
      ((p : ℤ) * (k + N)).negOnePow •
        (((A.obj (op (flagInterval hs))).restrictionXIso _ hq).inv ≫
          (flagComplexι (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) hs hp).f k ≫
          HomologicalComplex₂.ιTotal (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C))
            (down ℕ) p k m hkm ≫ g.f m ≫
          ((X.restriction (embeddingUpIntLE N)).extendXIso _ hn).inv ≫
          (inv (X.πStupidTrunc (embeddingUpIntLE N))).f n) := by
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_assoc A N hs hp hkm hq hn h,
    Linear.units_smul_comp]
  simp only [Category.assoc, HomologicalComplex.extendMap_f _ _ hn, Iso.inv_hom_id_assoc]

/-- On the summand of a one-vertex flag `s`, the inverse of `flagFlipBicomplexTotalIso` followed
by the extension of the map induced by the restriction of `c` and the inverse of the projection
onto the stupid truncation is the leg of `c` at the interval of `s`. -/
private lemma flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_extendMap_totalDesc_zero
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = 0 + 1) {q : ℤ} (hqN : q ≤ N)
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (q, -((0 : ℕ) : ℤ)) = q) :
    A.flagFlipBicomplexι hs hp q ≫ (flagFlipBicomplex A).ιTotal (up ℤ) q (-(0 : ℕ)) q h ≫
        ((flagFlipBicomplexTotalIso A N).inv ≫
          HomologicalComplex.extendMap
            (totalDesc (((embeddingUpIntLE N).restrictionFunctor C).mapCocone c))
            (embeddingUpIntLE N) ≫
          inv (c.pt.πStupidTrunc (embeddingUpIntLE N))).f q =
      (c.ι.app (op (flagInterval hs))).f q := by
  have hq : (embeddingUpIntLE N).f (N - q).toNat = q := by simp; omega
  rw [flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_extendMap c.pt _ hs hp
    (k := (N - q).toNat) (m := (N - q).toNat) (by simp) hq hq h]
  simp only [Nat.cast_zero, zero_mul, Int.negOnePow_zero, one_smul,
    flagComplexι_f_ιTotal_totalDesc_f_assoc, Functor.mapCocone_ι_app,
    Embedding.restrictionFunctor_map, HomologicalComplex.restrictionMap_f' _ _ hq, Category.assoc]
  rw [Iso.inv_hom_id_assoc, ← reassoc_of% (HomologicalComplex.πStupidTruncf_eq' c.pt _ hq),
    ← HomologicalComplex.πStupidTrunc_f, ← HomologicalComplex.comp_f, IsIso.hom_inv_id,
    HomologicalComplex.id_f, Category.comp_id]

/-- On the summand of a flag with at least two vertices, the extension of the map induced by the
restriction of `c`, after the inverse of `flagFlipBicomplexTotalIso`, vanishes. -/
private lemma flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_extendMap_totalDesc_succ
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1 + 1) {q n : ℤ}
    (hqN : q ≤ N) (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (q, -((p + 1 : ℕ) : ℤ)) = n) :
    A.flagFlipBicomplexι hs hp q ≫ (flagFlipBicomplex A).ιTotal (up ℤ) q (-(p + 1 : ℕ)) n h ≫
        ((flagFlipBicomplexTotalIso A N).inv ≫
          HomologicalComplex.extendMap
            (totalDesc (((embeddingUpIntLE N).restrictionFunctor C).mapCocone c))
            (embeddingUpIntLE N) ≫
          inv (c.pt.πStupidTrunc (embeddingUpIntLE N))).f n = 0 := by
  rw [flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_extendMap c.pt _ hs hp
    (k := (N - q).toNat) (m := (N - q).toNat + (p + 1)) (by simp [ComplexShape.π_def]; omega)
    (by simp; omega) (by simp [ComplexShape.π_def] at h ⊢; omega) h]
  simp

omit [Finite S] [∀ I, (A.obj I).IsStrictlyLE N] in
/-- **The map induced by a cocone is natural in the cocone.** Let `c` be a cocone over `A` and `c'`
a cocone over `A'`, with points strictly supported in degrees `≤ N`, and let `ψ : A ⟶ A'` and
`φ : c.pt ⟶ c'.pt` satisfy `c.ι x ≫ φ = ψ x ≫ c'.ι x` for every interval `x`. Then the map from
the extended flag total of `A` formed at `N` to `c.pt` induced by `c`, followed by `φ`, is the map
of extended flag totals induced by `ψ` at `N`, followed by the map from the extended flag total of
`A'` formed at `N` to `c'.pt` induced by `c'`. -/
@[reassoc]
theorem extendMap_totalDesc_comp_inv_πStupidTrunc_naturality
    {A' : IntervalDiagram S (CochainComplex C ℤ)} (ψ : A ⟶ A') (c' : Cocone A')
    [c'.pt.IsStrictlyLE N] (φ : c.pt ⟶ c'.pt) (h : ∀ x, c.ι.app x ≫ φ = ψ.app x ≫ c'.ι.app x) :
    HomologicalComplex.extendMap
          (totalDesc (((embeddingUpIntLE N).restrictionFunctor C).mapCocone c))
          (embeddingUpIntLE N) ≫
        inv (c.pt.πStupidTrunc (embeddingUpIntLE N)) ≫ φ =
      HomologicalComplex.extendMap
          (totalMap (Functor.whiskerRight ψ ((embeddingUpIntLE N).restrictionFunctor C)))
          (embeddingUpIntLE N) ≫
        HomologicalComplex.extendMap
          (totalDesc (((embeddingUpIntLE N).restrictionFunctor C).mapCocone c'))
          (embeddingUpIntLE N) ≫
        inv (c'.pt.πStupidTrunc (embeddingUpIntLE N)) := by
  -- `φ` passes through the projection onto the stupid truncation by its naturality.
  have hφ : inv (c.pt.πStupidTrunc (embeddingUpIntLE N)) ≫ φ =
      HomologicalComplex.extendMap (HomologicalComplex.restrictionMap φ (embeddingUpIntLE N))
        (embeddingUpIntLE N) ≫ inv (c'.pt.πStupidTrunc (embeddingUpIntLE N)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact (HomologicalComplex.πStupidTrunc_naturality φ (embeddingUpIntLE N)).symm
  rw [hφ, ← HomologicalComplex.extendMap_comp_assoc, ← HomologicalComplex.extendMap_comp_assoc,
    totalMap_totalDesc, totalDesc_comp]
  congr 3
  refine congrArg (Cocone.mk _) (NatTrans.ext (funext fun x ↦ ?_))
  simp only [Functor.mapCocone_ι_app, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.const_map_app]
  rw [← Functor.map_comp, ← h, Functor.map_comp, ComplexShape.Embedding.restrictionFunctor_map,
    ComplexShape.Embedding.restrictionFunctor_map]

variable [c.pt.IsStrictlyLE N']

/-- **The map induced by a cocone does not depend on the truncation degree.** Let `c` be a cocone
over `A` whose point, like every value of `A`, is strictly supported in degrees `≤ N` and in
degrees `≤ N'`. Restricting `c` along `embeddingUpIntLE N` gives a map from the flag total of the
restricted diagram to the restriction of `c.pt` (`TauCeti.IntervalDiagram.totalDesc`); extended
back to `ℤ` and read in `c.pt` through its projection onto the stupid truncation, it is a map from
the extended flag total formed at `N` to `c.pt`. The isomorphism `totalExtendTruncIso A N N'`
followed by this map formed at `N'` is the map formed at `N`. -/
@[reassoc]
theorem totalExtendTruncIso_hom_extendMap_totalDesc :
    (totalExtendTruncIso A N N').hom ≫
        HomologicalComplex.extendMap
          (totalDesc (((embeddingUpIntLE N').restrictionFunctor C).mapCocone c))
          (embeddingUpIntLE N') ≫
        inv (c.pt.πStupidTrunc (embeddingUpIntLE N')) =
      HomologicalComplex.extendMap
          (totalDesc (((embeddingUpIntLE N).restrictionFunctor C).mapCocone c))
          (embeddingUpIntLE N) ≫
        inv (c.pt.πStupidTrunc (embeddingUpIntLE N)) := by
  rw [totalExtendTruncIso_hom, Category.assoc, ← Iso.eq_inv_comp]
  ext n : 1
  ext q j h
  -- On each summand, both sides are the leg of `c` on a one-vertex flag and zero otherwise.
  symm
  by_cases hq : q ≤ N ∧ q ≤ N'
  · rcases lt_or_ge 0 j with hj | hj
    · exact (isZero_flagFlipBicomplex_X_X A q (.inr hj)).eq_of_src _ _
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, j = -p := ⟨(-j).toNat, by omega⟩
      refine flagFlipBicomplex_hom_ext fun s hs hp ↦ ?_
      rcases p with _ | p
      · obtain rfl : n = q := by simpa [ComplexShape.π_def] using h.symm
        rw [flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_extendMap_totalDesc_zero
            c hs hp hq.1,
          flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_extendMap_totalDesc_zero
            c hs hp hq.2]
      · rw [flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_extendMap_totalDesc_succ
            c hs hp hq.1,
          flagFlipBicomplexι_ιTotal_flagFlipBicomplexTotalIso_inv_f_extendMap_totalDesc_succ
            c hs hp hq.2]
  · refine IsZero.eq_of_src ?_ _ _
    rcases not_and_or.1 hq with hq | hq
    · exact (HomologicalComplex.eval _ _ j).map_isZero
        (isZero_flagFlipBicomplex_X A N (by omega))
    · exact (HomologicalComplex.eval _ _ j).map_isZero
        (isZero_flagFlipBicomplex_X A N' (by omega))

omit [∀ I, (A.obj I).IsStrictlyLE N] [∀ I, (A.obj I).IsStrictlyLE N'] [c.pt.IsStrictlyLE N'] in
/-- **Changing the diagram, the cocone and the truncation degree.** Let `c` be a cocone over `A`
and `c'` a cocone over `A'`, with maps `ψ : A ⟶ A'` and `φ : c.pt ⟶ c'.pt` such that
`c.ι x ≫ φ = ψ x ≫ c'.ι x` for every interval `x`. Let `c.pt` be strictly supported in degrees
`≤ N`, and the values of `A'` and `c'.pt` in degrees `≤ N` and `≤ N'`. Then the
map from the extended flag total of `A` formed at `N` to `c.pt` induced by `c`, followed by `φ`,
is the map of extended flag totals induced by `ψ` at `N`, followed by `totalExtendTruncIso A' N N'`
and the map from the extended flag total of `A'` formed at `N'` to `c'.pt` induced by `c'`. -/
@[reassoc]
theorem extendMap_totalDesc_comp_inv_πStupidTrunc_comp
    {A' : IntervalDiagram S (CochainComplex C ℤ)} [∀ I, (A'.obj I).IsStrictlyLE N]
    [∀ I, (A'.obj I).IsStrictlyLE N'] (ψ : A ⟶ A') (c' : Cocone A') [c'.pt.IsStrictlyLE N]
    [c'.pt.IsStrictlyLE N'] (φ : c.pt ⟶ c'.pt) (h : ∀ x, c.ι.app x ≫ φ = ψ.app x ≫ c'.ι.app x) :
    HomologicalComplex.extendMap
          (totalDesc (((embeddingUpIntLE N).restrictionFunctor C).mapCocone c))
          (embeddingUpIntLE N) ≫
        inv (c.pt.πStupidTrunc (embeddingUpIntLE N)) ≫ φ =
      HomologicalComplex.extendMap
          (totalMap (Functor.whiskerRight ψ ((embeddingUpIntLE N).restrictionFunctor C)))
          (embeddingUpIntLE N) ≫ (totalExtendTruncIso A' N N').hom ≫
        HomologicalComplex.extendMap
          (totalDesc (((embeddingUpIntLE N').restrictionFunctor C).mapCocone c'))
          (embeddingUpIntLE N') ≫
        inv (c'.pt.πStupidTrunc (embeddingUpIntLE N')) := by
  rw [totalExtendTruncIso_hom_extendMap_totalDesc]
  exact extendMap_totalDesc_comp_inv_πStupidTrunc_naturality c ψ c' φ h

end Cocone

end Total

end IntervalDiagram

end TauCeti
