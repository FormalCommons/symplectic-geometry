/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Cochain

/-!
# The homotopy colimit of an interval diagram of objects in degree zero

Let `S` be a finite partially ordered set and `A` an interval diagram on `S` with values in a
preadditive category `D` with coproducts. Placing each value in degree `0` gives an interval
diagram `A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0` of cochain complexes. Its homotopy
colimit `TauCeti.IntervalDiagram.hocolim` is Tau Ceti's flag complex
`TauCeti.IntervalDiagram.flagComplex A` placed in the degrees `-p`, that is, the extension
`A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0)`
(`TauCeti.IntervalDiagram.hocolimSingleIso`).

In degree `n` the homotopy colimit is the direct sum of the degree `n + p` terms of the values on
the flags with `p + 1` vertices; for a value in degree `0` only the flags with `p = -n` contribute,
and they make up the degree `-n` term of the flag complex. The isomorphism is built on summands,
with `TauCeti.IntervalDiagram.hocolimDesc` and `TauCeti.IntervalDiagram.flagComplexDesc`. It
commutes with the differentials with no extra sign: the sign `(-1)ᵖ` of
`TauCeti.IntervalDiagram.hocolimι_d` multiplies only the differential of the values, which
vanishes here, and the other part of the differential is the alternating sum of the face maps in
both complexes.

## Main definitions

* `TauCeti.IntervalDiagram.hocolimSingleIso`: the homotopy colimit of `A` placed in degree `0` is
  its flag complex placed in nonpositive degrees.

## Main results

* `TauCeti.IntervalDiagram.hocolimι_hocolimSingleIso_hom_f`: on the summand of a flag with
  `p + 1` vertices, in degree `-p`, the isomorphism is the summand inclusion of the flag complex.
* `TauCeti.IntervalDiagram.flagComplexι_extendXIso_inv_hocolimSingleIso_inv_f`: the same for
  its inverse.
* `TauCeti.IntervalDiagram.hocolimSingleIso_hom_naturality`: the isomorphism is natural in `A`.
* `TauCeti.IntervalDiagram.flagComplex_extend_hom_ext`: morphisms out of a term of the flag
  complex placed in nonpositive degrees are determined on the summands of the flags.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset

universe w v u

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w} [PartialOrder S] [Finite S] {D : Type u} [Category.{v} D] [Preadditive D]
  [HasCoproducts.{w} D]

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts hasZeroObject_of_hasInitial_object

section

variable (A : IntervalDiagram S D)

omit [Finite S] in
/-- Morphisms out of a term of the flag complex placed in nonpositive degrees agree when they
agree on the summand of every flag. -/
lemma flagComplex_extend_hom_ext {n : ℤ} {Y : D}
    {f g : (A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0)).X n ⟶ Y}
    (h : ∀ (p : ℕ) (hn : (ComplexShape.embeddingUpIntLE 0).f p = n)
      (s : Finset (LinearExtension S)) (hs : IsFlag s) (hp : #s = p + 1),
      A.flagComplexι hs hp ≫ (A.flagComplex.extendXIso _ hn).inv ≫ f =
        A.flagComplexι hs hp ≫ (A.flagComplex.extendXIso _ hn).inv ≫ g) :
    f = g := by
  by_cases hn : n ≤ 0
  · have hn' : (ComplexShape.embeddingUpIntLE 0).f (-n).toNat = n := by simp; omega
    rw [← cancel_epi (A.flagComplex.extendXIso _ hn').inv]
    exact A.flagComplex_hom_ext fun s hs hp ↦ by
      simpa only [Category.assoc] using h _ hn' s hs hp
  · exact (A.flagComplex.isZero_extend_X _ n fun i hi ↦ by simp at hi; omega).eq_of_src _ _

/-- The degree `n` component of `hocolimSingleIso`. -/
private def hocolimSingleXHom (n : ℤ) :
    (hocolim (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0)).X n ⟶
      (A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0)).X n :=
  hocolimDesc _ fun s hs p hp q h ↦
    if hq : q = 0 then
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 _ q hq).hom ≫
        A.flagComplexι hs hp ≫
          (A.flagComplex.extendXIso _ (show (ComplexShape.embeddingUpIntLE 0).f p = n by
            simp; omega)).inv
    else 0

private lemma hocolimι_hocolimSingleXHom {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ}
    (hp : #s = p + 1) (n : ℤ) (h : n + p = 0) (hn : (ComplexShape.embeddingUpIntLE 0).f p = n) :
    hocolimι (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) hs hp n 0 h ≫
        hocolimSingleXHom A n =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫ A.flagComplexι hs hp ≫
        (A.flagComplex.extendXIso _ hn).inv := by
  rw [hocolimSingleXHom, hocolimι_hocolimDesc, dite_eq_left_of_eq_true (eq_true rfl)]
  -- `singleObjXSelf` is by definition `singleObjXIsoOfEq` at `rfl`, and Mathlib states no lemma
  -- for this.
  rfl

/-- On the homotopy colimit of `A` placed in degree `0`, a morphism out of a term vanishes on the
summand of the degree `q` term of a value for `q ≠ 0`, that term being zero. -/
lemma hocolimι_single_comp_eq_zero {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ}
    (hp : #s = p + 1) (n q : ℤ) (h : n + p = q) (hq : q ≠ 0) {Y : D}
    (f : (hocolim (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0)).X n ⟶ Y) :
    hocolimι (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) hs hp n q h ≫ f = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ _ _ _ hq).eq_of_src _ _

/-- The inverse of `hocolimSingleXHom`. -/
private def hocolimSingleXInv (n : ℤ) :
    (A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0)).X n ⟶
      (hocolim (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0)).X n :=
  if hn : n ≤ 0 then
    (A.flagComplex.extendXIso _ (show (ComplexShape.embeddingUpIntLE 0).f (-n).toNat = n by
        simp; omega)).hom ≫
      A.flagComplexDesc fun s hs hp ↦
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
          hocolimι (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) hs hp n 0
            (by omega)
  else 0

private lemma flagComplexι_hocolimSingleXInv {s : Finset (LinearExtension S)} (hs : IsFlag s)
    {p : ℕ} (hp : #s = p + 1) (n : ℤ) (h : n + p = 0)
    (hn : (ComplexShape.embeddingUpIntLE 0).f p = n) :
    A.flagComplexι hs hp ≫ (A.flagComplex.extendXIso _ hn).inv ≫ hocolimSingleXInv A n =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
        hocolimι (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) hs hp n 0 h := by
  rw [hocolimSingleXInv, dite_eq_left_of_eq_true (eq_true (by omega))]
  -- The degree `n` is reached through `(-n).toNat`, which is `p` only propositionally.
  have key : ∀ (k : ℕ) (hk : k = p) (e : (ComplexShape.embeddingUpIntLE 0).f k = n),
      A.flagComplexι hs hp ≫ (A.flagComplex.extendXIso _ hn).inv ≫
        (A.flagComplex.extendXIso _ e).hom ≫
          A.flagComplexDesc (p := k) (fun t ht hk ↦
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
              hocolimι (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) ht hk n 0
                (by omega)) =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
          hocolimι (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) hs hp n 0 h := by
    rintro k rfl e
    simp
  exact key _ (by omega) _

private lemma hocolimSingleXHom_comm (n : ℤ) :
    hocolimSingleXHom A n ≫ (A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0)).d n (n + 1) =
      (hocolim (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0)).d n (n + 1) ≫
        hocolimSingleXHom A (n + 1) := by
  ext s hs p hp q hq
  by_cases hq0 : q ≠ 0
  · rw [hocolimι_single_comp_eq_zero A hs hp n q hq hq0,
      hocolimι_single_comp_eq_zero A hs hp n q hq hq0]
  obtain rfl : q = 0 := not_not.mp hq0
  rw [reassoc_of% (hocolimι_hocolimSingleXHom A hs hp n hq (by simp; omega))]
  cases p with
  | zero =>
    rw [HomologicalComplex.extend_d_from_eq_zero _ _ _ _ 0 (by simp; omega) (by simp),
      hocolimι_d_of_card_eq_one_assoc]
    simp
  | succ p =>
    rw [HomologicalComplex.extend_d_eq _ _ (show (ComplexShape.embeddingUpIntLE 0).f (p + 1) = n by
        simp; omega) (show (ComplexShape.embeddingUpIntLE 0).f p = n + 1 by simp; omega),
      Iso.inv_hom_id_assoc, flagComplexι_d_assoc, hocolimι_d_assoc]
    simp only [Functor.comp_obj, HomologicalComplex.single_obj_d, zero_comp, smul_zero, add_zero,
      Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.assoc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hocolimι_hocolimSingleXHom A _ _ (n + 1) _
      (show (ComplexShape.embeddingUpIntLE 0).f p = n + 1 by simp; omega),
      Functor.comp_map, HomologicalComplex.single_map_f_self_assoc, Iso.inv_hom_id_assoc]

/-- The degree `n` component of `hocolimSingleIso`, as an isomorphism. -/
private def hocolimSingleXIso (n : ℤ) :
    (hocolim (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0)).X n ≅
      (A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0)).X n where
  hom := hocolimSingleXHom A n
  inv := hocolimSingleXInv A n
  hom_inv_id := by
    ext s hs p hp q hq
    by_cases hq0 : q ≠ 0
    · rw [hocolimι_single_comp_eq_zero A hs hp n q hq hq0,
        hocolimι_single_comp_eq_zero A hs hp n q hq hq0]
    obtain rfl : q = 0 := not_not.mp hq0
    have hn : (ComplexShape.embeddingUpIntLE 0).f p = n := by simp; omega
    simp [reassoc_of% (hocolimι_hocolimSingleXHom A hs hp n hq hn),
      flagComplexι_hocolimSingleXInv A hs hp n hq hn]
  inv_hom_id := by
    refine flagComplex_extend_hom_ext A fun p hn s hs hp ↦ ?_
    have hq : n + p = 0 := by simp at hn; omega
    simp [reassoc_of% (flagComplexι_hocolimSingleXInv A hs hp n hq hn),
      hocolimι_hocolimSingleXHom A hs hp n hq hn]

end

/-- **The homotopy colimit of an interval diagram of objects placed in degree `0`** is its flag
complex placed in the nonpositive degrees: the summand of a flag with `p + 1` vertices, which
sits in degree `-p` of both complexes, is carried to itself
(`IntervalDiagram.hocolimι_hocolimSingleIso_hom_f`). -/
def hocolimSingleIso (A : IntervalDiagram S D) :
    hocolim (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) ≅
      A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0) :=
  HomologicalComplex.Hom.isoOfComponents (hocolimSingleXIso A) <| by
    rintro n _ rfl
    exact hocolimSingleXHom_comm A n

/-- On the summand of a flag `s` with `p + 1` vertices, in degree `n = -p`, the isomorphism
`hocolimSingleIso` is the inclusion of the summand of `s` in the degree `p` term of the flag
complex, up to the identifications of the degree `0` term of `HomologicalComplex.single` and of the
degree `-p` term of the extension. -/
@[reassoc (attr := simp)]
lemma hocolimι_hocolimSingleIso_hom_f (A : IntervalDiagram S D) {s : Finset (LinearExtension S)}
    (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (n : ℤ) (h : n + p = 0) :
    hocolimι (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) hs hp n 0 h ≫
        (hocolimSingleIso A).hom.f n =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫ A.flagComplexι hs hp ≫
        (A.flagComplex.extendXIso _ (show (ComplexShape.embeddingUpIntLE 0).f p = n by
          simp; omega)).inv :=
  hocolimι_hocolimSingleXHom A hs hp n h _

/-- The inverse of `hocolimSingleIso` sends the summand of a flag `s` with `p + 1` vertices of the
degree `p` term of the flag complex, placed in degree `n = -p`, to the summand of `s` of the
homotopy colimit. -/
@[reassoc (attr := simp)]
lemma flagComplexι_extendXIso_inv_hocolimSingleIso_inv_f (A : IntervalDiagram S D)
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (n : ℤ)
    (hn : (ComplexShape.embeddingUpIntLE 0).f p = n) :
    A.flagComplexι hs hp ≫ (A.flagComplex.extendXIso _ hn).inv ≫ (hocolimSingleIso A).inv.f n =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
        hocolimι (A ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) hs hp n 0
          (by simp at hn; omega) :=
  flagComplexι_hocolimSingleXInv A hs hp n _ hn

/-- The isomorphism `hocolimSingleIso` is natural in the interval diagram. -/
@[reassoc]
lemma hocolimSingleIso_hom_naturality {A B : IntervalDiagram S D} (α : A ⟶ B) :
    hocolimMap (Functor.whiskerRight α (HomologicalComplex.single D (ComplexShape.up ℤ) 0)) ≫
        (hocolimSingleIso B).hom =
      (hocolimSingleIso A).hom ≫
        HomologicalComplex.extendMap (flagComplexMap α) (ComplexShape.embeddingUpIntLE 0) := by
  ext n s hs p hp q hq
  by_cases hq0 : q ≠ 0
  · rw [hocolimι_single_comp_eq_zero A hs hp n q hq hq0,
      hocolimι_single_comp_eq_zero A hs hp n q hq hq0]
  obtain rfl : q = 0 := not_not.mp hq0
  simp only [HomologicalComplex.comp_f, hocolimι_hocolimMap_assoc,
    hocolimι_hocolimSingleIso_hom_f_assoc, hocolimι_hocolimSingleIso_hom_f,
    HomologicalComplex.extendMap_f _ _ (show (ComplexShape.embeddingUpIntLE 0).f p = n by
      simp; omega), Iso.inv_hom_id_assoc,
    flagComplexι_flagComplexMap_f_assoc, Functor.whiskerRight_app,
    HomologicalComplex.single_map_f_self_assoc]

end IntervalDiagram

end TauCeti
