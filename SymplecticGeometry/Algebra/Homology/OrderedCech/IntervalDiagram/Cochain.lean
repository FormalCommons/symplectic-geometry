/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import TauCeti.Algebra.Homology.TotalComplex.Functor
import SymplecticGeometry.Algebra.Homology.TotalComplex.Extend
import TauCeti.Algebra.Homology.Embedding.MapExtend
import TauCeti.Algebra.Homology.TotalComplex.MappingCone

/-!
# The homotopy colimit of an interval diagram of cochain complexes

Let `S` be a finite partially ordered set and `A` an interval diagram on `S` with values in
`ℤ`-graded cochain complexes. Its *homotopy colimit* `TauCeti.IntervalDiagram.hocolim A`
(Pardon, Definition A.7.2) is the complex whose degree `n` term is the direct sum of the terms
`A[s₀, sₚ]^(n + p)` over the flags `s₀ < ⋯ < sₚ` of `S`. It is the total complex, in Mathlib's sign
convention for `ComplexShape.up ℤ`, of the bicomplex `TauCeti.IntervalDiagram.flagBicomplex A`,
which is Tau Ceti's flag complex `TauCeti.IntervalDiagram.flagComplex A` placed in the columns
`-p`. On the summand of a flag with `p + 1` vertices the differential is the alternating sum of
the arrows of `A` to the flags with a vertex deleted plus `(-1)ᵖ` times the internal
differential (`TauCeti.IntervalDiagram.hocolimι_d`).

Tau Ceti's `TauCeti.IntervalDiagram.total` is the same construction for `ℕ`-graded chain
complexes; this file allows unbounded cochain complexes. The naturality of the summand
inclusions, the vertex inclusion and the invariance under quasi-isomorphisms are adapted from Tau
Ceti's API for `IntervalDiagram.total`: `hocolimι_hocolimMap`, `hocolimMap_zero` and the
`PreservesZeroMorphisms` instance follow `IntervalDiagram.ιTotal_totalMap`,
`IntervalDiagram.totalMap_zero` and the instance on `IntervalDiagram.totalFunctor`;
`vertexHocolimι` and `vertexHocolimι_hocolimMap` follow `IntervalDiagram.vertexι` and
`IntervalDiagram.vertexι_totalMap`; and `quasiIso_hocolimMap` follows
`IntervalDiagram.quasiIso_totalMap`. The functor `hocolimFunctor` is Tau Ceti's diagram of total
complexes `CategoryTheory.Functor.totalComplex` of the diagram of flag bicomplexes, so its
functoriality comes from there.

In the bounded case the two constructions agree: for an interval diagram `A` of chain complexes
indexed by `ℕ`, read as cochain complexes in degrees `N - •`, the homotopy colimit is Tau Ceti's
total of `A` read in the same degrees (`TauCeti.IntervalDiagram.hocolimExtendIso`). The flag
complex commutes with the extension of the values, which preserves coproducts
(`TauCeti.IntervalDiagram.flagComplexCompIso`), and the library's comparison of totals with
extension, `HomologicalComplex₂.totalExtendIso`, does the rest, with no signs for the embeddings
`ComplexShape.embeddingUpIntLE 0` of the columns and `ComplexShape.embeddingUpIntLE N` of the
rows.

## Main definitions

* `TauCeti.IntervalDiagram.flagBicomplex`: the flag complex as a bicomplex, with its columns in
  nonpositive degrees.
* `TauCeti.IntervalDiagram.hocolim`: the homotopy colimit, with the inclusions of its summands
  `TauCeti.IntervalDiagram.hocolimι` and the morphisms out of a term,
  `TauCeti.IntervalDiagram.hocolimDesc`.
* `TauCeti.IntervalDiagram.hocolimMap`, `TauCeti.IntervalDiagram.hocolimFunctor`: functoriality.
* `TauCeti.IntervalDiagram.vertexHocolimι`: the inclusion of `A[m, m]` in the homotopy colimit.
* `TauCeti.IntervalDiagram.flagComplexCompIso`: the flag complex of `A ⋙ G` is the image under
  `G` of the flag complex of `A`, for an additive functor `G` that preserves coproducts.
* `TauCeti.IntervalDiagram.hocolimExtendIso`: the comparison with Tau Ceti's total.

## Main results

* `TauCeti.IntervalDiagram.hocolimι_d`: the differential on a summand.
* `TauCeti.IntervalDiagram.hocolimExtendIso_hom_naturality`,
  `TauCeti.IntervalDiagram.vertexHocolimι_hocolimExtendIso_hom`: the comparison with Tau Ceti's
  total is natural, and matches `vertexHocolimι` with Tau Ceti's `IntervalDiagram.vertexι`.
* `TauCeti.IntervalDiagram.quasiIso_hocolimMap`: a map of interval diagrams that is a
  quasi-isomorphism on every interval induces a quasi-isomorphism of homotopy colimits (Pardon,
  Lemma A.7.4). Each column of the flag bicomplex is a finite coproduct, so the map is a
  quasi-isomorphism on each column; this step follows the proof of Tau Ceti's
  `TauCeti.IntervalDiagram.quasiIso_flagComplexMap_f`, there for chain complexes indexed by `ℕ`.
  Tau Ceti's `HomologicalComplex₂.quasiIso_total_map_of_finite_antidiagonals` then concludes, the
  flag bicomplex having finitely many nonzero columns.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset

universe w v u v₁ u₁ v₂ u₂

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w} [PartialOrder S] {D : Type u} [Category.{v} D] [Preadditive D]
  [HasCoproducts.{w} D]

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts hasZeroObject_of_hasInitial_object

/-- The embedding of the columns `p : ℕ` of the flag complex as the columns `-p` of `ℤ`. -/
private lemma embeddingUpIntLE_zero_f (p : ℕ) : (ComplexShape.embeddingUpIntLE 0).f p = -p := by
  simp

/-- The *flag bicomplex* of an interval diagram `A` of cochain complexes: Tau Ceti's flag complex
`IntervalDiagram.flagComplex A`, whose term in degree `p` collects the flags with `p + 1`
vertices, placed in the column `-p` and extended by zero to the positive columns. -/
abbrev flagBicomplex (A : IntervalDiagram S (CochainComplex D ℤ)) :
    HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0)

/-- The column `-p` of the flag bicomplex is the degree `p` term of the flag complex. -/
def flagBicomplexXIso (A : IntervalDiagram S (CochainComplex D ℤ)) (p : ℕ) :
    (flagBicomplex A).X (-p) ≅ A.flagComplex.X p :=
  A.flagComplex.extendXIso _ (embeddingUpIntLE_zero_f p)

/-- The columns of the flag bicomplex vanish outside `[1 - Nat.card S, 0]`. -/
lemma isZero_flagBicomplex_X [Finite S] (A : IntervalDiagram S (CochainComplex D ℤ)) {p : ℤ}
    (hp : p < 1 - Nat.card S ∨ 0 < p) : IsZero ((flagBicomplex A).X p) := by
  rcases hp with hp | hp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = -k := ⟨(-p).toNat, by omega⟩
    have := Fintype.ofFinite (LinearExtension S)
    refine (A.flagFunctor.isZero_orderedCechComplex_X ?_).of_iso (flagBicomplexXIso A k)
    rw [Fintype.card_eq_nat_card, Nat.card_congr (linearExtensionEquiv (S := S)).symm]
    omega
  · exact A.flagComplex.isZero_extend_X _ _ fun i h ↦ by
      rw [embeddingUpIntLE_zero_f] at h
      omega

instance [Finite S] (A : IntervalDiagram S (CochainComplex D ℤ)) :
    (flagBicomplex A).HasTotal (ComplexShape.up ℤ) :=
  HomologicalComplex₂.hasTotal_of_isZero_X _ (1 - Nat.card S) 0 fun _ hp ↦
    isZero_flagBicomplex_X A hp

/-- In a fixed degree `q`, the summand inclusions exhibit the degree `q` term of the degree `p`
term of the flag complex of an interval diagram of complexes as the coproduct of the degree `q`
terms of the `A[s₀, sₚ]` over the flags `s₀ < ⋯ < sₚ` with `p + 1` vertices. -/
def isColimitFlagComplexXCofan {ι : Type*} {c : ComplexShape ι}
    (A : IntervalDiagram S (HomologicalComplex D c)) (p : ℕ) (q : ι) :
    IsColimit (Cofan.mk ((A.flagComplex.X p).X q)
      fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
        (A.flagComplexι s.property.1 s.property.2).f q) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval D c q) _ _
    (A.isColimitFlagComplexCofan p)

section FlagComplexComp

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasCoproducts.{w} C] {C' : Type u₂}
  [Category.{v₂} C'] [Preadditive C'] [HasCoproducts.{w} C']
  (G : C ⥤ C') [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G]

/-- The degree `p` term of the flag complex of `A ⋙ G` is the image under `G` of the degree `p`
term of the flag complex of `A`, for a functor `G` that preserves coproducts. -/
def flagComplexCompXIso (A : IntervalDiagram S C) (p : ℕ) :
    (flagComplex (A ⋙ G)).X p ≅ G.obj (A.flagComplex.X p) where
  hom := flagComplexDesc (A ⋙ G) fun _ hs hp ↦ G.map (A.flagComplexι hs hp)
  inv := Cofan.IsColimit.desc
    (isColimitCofanMkObjOfIsColimit G _ _ (A.isColimitFlagComplexCofan p))
    fun s ↦ flagComplexι (A ⋙ G) s.property.1 s.property.2
  hom_inv_id := flagComplex_hom_ext (A ⋙ G) fun s hs hp ↦ by
    rw [flagComplexι_flagComplexDesc_assoc, Category.comp_id]
    exact Cofan.IsColimit.fac
      (isColimitCofanMkObjOfIsColimit G _ _ (A.isColimitFlagComplexCofan p)) _ ⟨s, hs, hp⟩
  inv_hom_id := Cofan.IsColimit.hom_ext
      (isColimitCofanMkObjOfIsColimit G _ _ (A.isColimitFlagComplexCofan p)) _ _ fun s ↦ by
    rw [← Category.assoc, Cofan.IsColimit.fac]
    simp

@[reassoc (attr := simp)]
lemma flagComplexι_flagComplexCompXIso_hom (A : IntervalDiagram S C) {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    flagComplexι (A ⋙ G) hs hp ≫ (flagComplexCompXIso G A p).hom =
      G.map (A.flagComplexι hs hp) :=
  flagComplexι_flagComplexDesc (A ⋙ G) (fun _ hs hp ↦ G.map (A.flagComplexι hs hp)) hs hp

variable [G.Additive]

/-- **The flag complex commutes with functors that preserve coproducts**: for an additive functor
`G` that preserves coproducts, the flag complex of `A ⋙ G` is the image under `G` of the flag
complex of `A`. -/
def flagComplexCompIso (A : IntervalDiagram S C) :
    flagComplex (A ⋙ G) ≅ (G.mapHomologicalComplex _).obj A.flagComplex :=
  HomologicalComplex.Hom.isoOfComponents (flagComplexCompXIso G A) fun i p h ↦ by
    obtain rfl : p + 1 = i := h
    refine flagComplex_hom_ext (A ⋙ G) fun s hs hp ↦ ?_
    rw [flagComplexι_flagComplexCompXIso_hom_assoc, Functor.mapHomologicalComplex_obj_d,
      ← G.map_comp, flagComplexι_d, flagComplexι_d_assoc]
    simp [Functor.map_sum, Preadditive.sum_comp]

@[reassoc (attr := simp)]
lemma flagComplexι_flagComplexCompIso_hom_f (A : IntervalDiagram S C) {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    flagComplexι (A ⋙ G) hs hp ≫ (flagComplexCompIso G A).hom.f p =
      G.map (A.flagComplexι hs hp) :=
  flagComplexι_flagComplexCompXIso_hom G A hs hp

/-- The isomorphism `flagComplexCompIso` is natural in the interval diagram. -/
@[reassoc]
lemma flagComplexCompIso_hom_naturality {A B : IntervalDiagram S C} (α : A ⟶ B) :
    flagComplexMap (Functor.whiskerRight α G) ≫ (flagComplexCompIso G B).hom =
      (flagComplexCompIso G A).hom ≫ (G.mapHomologicalComplex _).map (flagComplexMap α) := by
  ext p : 1
  refine flagComplex_hom_ext (A ⋙ G) fun s hs hp ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, flagComplexι_flagComplexMap_f_assoc,
    Functor.whiskerRight_app,
    flagComplexι_flagComplexCompIso_hom_f, flagComplexι_flagComplexCompIso_hom_f_assoc,
    Functor.mapHomologicalComplex_map_f, ← G.map_comp, ← G.map_comp, flagComplexι_flagComplexMap_f]

end FlagComplexComp

variable [Finite S]

/-- The *homotopy colimit* of an interval diagram `A` of cochain complexes on a finite partially
ordered set (Pardon, Definition A.7.2): in degree `n` it is the direct sum of the terms
`A[s₀, sₚ]^(n + p)` over the flags `s₀ < ⋯ < sₚ` of `S`. It is the total complex of the flag
bicomplex, so on the summand of a flag with `p + 1` vertices its differential is the alternating
sum of the arrows of `A` to the flags with one vertex deleted plus `(-1)ᵖ` times the internal
differential (`IntervalDiagram.hocolimι_d`).

Milestone: *Homotopy colimit over a finite partially ordered set* (`9J86N`, `6DBAK@1`), the
homotopy colimit, without the products. -/
abbrev hocolim (A : IntervalDiagram S (CochainComplex D ℤ)) : CochainComplex D ℤ :=
  (flagBicomplex A).total (ComplexShape.up ℤ)

/-- The inclusion of the term `A[s₀, sₚ]^q` of a flag `s` with `p + 1` vertices in the degree `n`
term of the homotopy colimit, where `n + p = q`. -/
def hocolimι (A : IntervalDiagram S (CochainComplex D ℤ)) {s : Finset (LinearExtension S)}
    (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (n q : ℤ) (h : n + p = q) :
    (A.obj (op (flagInterval hs))).X q ⟶ (hocolim A).X n :=
  (A.flagComplexι hs hp).f q ≫ (flagBicomplexXIso A p).inv.f q ≫
    (flagBicomplex A).ιTotal (ComplexShape.up ℤ) (-p) q n (by simp; omega)

/-- Morphisms out of a term of the homotopy colimit agree when they agree on every summand. -/
@[ext]
lemma hocolim_hom_ext {A : IntervalDiagram S (CochainComplex D ℤ)} {n : ℤ} {Y : D}
    {f g : (hocolim A).X n ⟶ Y}
    (h : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (hp : #s = p + 1) (q : ℤ)
      (hq : n + p = q), A.hocolimι hs hp n q hq ≫ f = A.hocolimι hs hp n q hq ≫ g) :
    f = g := by
  refine HomologicalComplex₂.total.hom_ext _ fun a b hab ↦ ?_
  simp only [ComplexShape.π_def] at hab
  by_cases ha : 0 < a
  · exact ((HomologicalComplex.eval _ _ b).map_isZero
      (isZero_flagBicomplex_X A (Or.inr ha))).eq_of_src _ _
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, a = -p := ⟨(-a).toNat, by omega⟩
    rw [← cancel_epi ((flagBicomplexXIso A p).inv.f b)]
    refine Cofan.IsColimit.hom_ext (isColimitFlagComplexXCofan A p b) _ _ fun s ↦ ?_
    have := h s.val s.property.1 p s.property.2 b (by omega)
    simpa only [hocolimι, Category.assoc, cofan_mk_inj] using this

/-- The morphism out of the degree `n` term of the homotopy colimit given on the term
`A[s₀, sₚ]^q` of every flag `s` with `p + 1` vertices, where `n + p = q`. -/
def hocolimDesc (A : IntervalDiagram S (CochainComplex D ℤ)) {n : ℤ} {Y : D}
    (f : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (_ : #s = p + 1) (q : ℤ),
      n + p = q → ((A.obj (op (flagInterval hs))).X q ⟶ Y)) :
    (hocolim A).X n ⟶ Y :=
  (flagBicomplex A).totalDesc fun a b hab ↦
    if ha : a ≤ 0 then
      (A.flagComplex.extendXIso _ (show (ComplexShape.embeddingUpIntLE 0).f (-a).toNat = a by
          simp; omega)).hom.f b ≫
        Cofan.IsColimit.desc (isColimitFlagComplexXCofan A _ b) fun s ↦
          f s.val s.property.1 _ s.property.2 b (by simp only [ComplexShape.π_def] at hab; omega)
    else 0

@[reassoc (attr := simp)]
lemma hocolimι_hocolimDesc (A : IntervalDiagram S (CochainComplex D ℤ)) {n : ℤ} {Y : D}
    (f : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (_ : #s = p + 1) (q : ℤ),
      n + p = q → ((A.obj (op (flagInterval hs))).X q ⟶ Y))
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (q : ℤ)
    (h : n + p = q) :
    A.hocolimι hs hp n q h ≫ A.hocolimDesc f = f s hs p hp q h := by
  rw [hocolimι, hocolimDesc, Category.assoc, Category.assoc, HomologicalComplex₂.ι_totalDesc,
    dite_eq_left_of_eq_true (eq_true (by omega))]
  -- The column `-p` is reached through `(-(-p)).toNat`, which is `p` only propositionally.
  have key : ∀ (k : ℕ) (hk : k = p) (e : (ComplexShape.embeddingUpIntLE 0).f k = -p),
      (A.flagComplexι hs hp).f q ≫ (flagBicomplexXIso A p).inv.f q ≫
        (A.flagComplex.extendXIso _ e).hom.f q ≫
          Cofan.IsColimit.desc (isColimitFlagComplexXCofan A k q)
            (fun t ↦ f t.val t.property.1 k t.property.2 q (by omega)) = f s hs p hp q h := by
    rintro k rfl e
    have hinv : (flagBicomplexXIso A k).inv.f q ≫ (A.flagComplex.extendXIso _ e).hom.f q = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, flagBicomplexXIso, Iso.inv_hom_id, HomologicalComplex.id_f]
    rw [reassoc_of% hinv]
    exact Cofan.IsColimit.fac (isColimitFlagComplexXCofan A k q) _ ⟨s, hs, hp⟩
  exact key (-(-(p : ℤ))).toNat (by omega) _

/-- The differential of the homotopy colimit on the summand of a flag `s` with `p + 2` vertices:
the alternating sum of the arrows of `A` to the flags `s ∖ {sₖ}`, with sign `(-1)ᵏ`, plus
`(-1)ᵖ⁺¹` times the differential of `A[s₀, sₚ₊₁]`. -/
@[reassoc]
lemma hocolimι_d (A : IntervalDiagram S (CochainComplex D ℤ)) {s : Finset (LinearExtension S)}
    (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1 + 1) (n q : ℤ) (h : n + (p + 1 : ℕ) = q) :
    A.hocolimι hs hp n q h ≫ (hocolim A).d n (n + 1) =
      ∑ i : s, ((-1 : ℤ) ^ #{j ∈ s | j < i.val}) •
        ((A.map (homOfLE (flagInterval_mono hs (hs.erase (by omega) i.val)
          (erase_subset _ _))).op).f q ≫
          A.hocolimι (hs.erase (by omega) i.val) (p := p)
            (by rw [card_erase_of_mem i.property, hp, Nat.add_sub_cancel]) (n + 1) q
            (by omega)) +
      ((-1 : ℤ) ^ (p + 1)) • ((A.obj (op (flagInterval hs))).d q (q + 1) ≫
        A.hocolimι hs hp (n + 1) (q + 1) (by omega)) := by
  simp only [hocolimι, Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq _ _
      (show (ComplexShape.up ℤ).Rel (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) by simp) _ _
      (by simp; omega),
    HomologicalComplex₂.d₂_eq _ _ _ (show (ComplexShape.up ℤ).Rel q (q + 1) by simp) _
      (by simp; omega),
    HomologicalComplex.extend_d_eq _ _ (embeddingUpIntLE_zero_f (p + 1))
      (embeddingUpIntLE_zero_f p),
    ← HomologicalComplex.comp_f_assoc, ← HomologicalComplex.comp_f_assoc]
  simp only [Int.natCast_add, Int.cast_ofNat_Int, flagBicomplexXIso, HomologicalComplex.comp_f,
    Nat.cast_add, Nat.cast_one, neg_add_rev, Int.reduceNeg, ComplexShape.ε₁_def, Category.assoc,
    one_smul, HomologicalComplex.inv_hom_id_f_assoc, ComplexShape.ε₂_def, ComplexShape.ε_up_ℤ,
    Linear.comp_units_smul, HomologicalComplex.Hom.comm_assoc, univ_eq_attach]
  congr 1
  · rw [← HomologicalComplex.comp_f_assoc, flagComplexι_d]
    simp [Preadditive.sum_comp]
  · rw [show (-1 + -(p : ℤ)).negOnePow = ((p + 1 : ℕ) : ℤ).negOnePow by
        rw [← Int.negOnePow_neg]; congr 1; push_cast; ring,
      Units.smul_def, Int.coe_negOnePow_natCast]

/-- The differential of the homotopy colimit on the summand of a one-vertex flag is the
differential of its value. -/
@[reassoc]
lemma hocolimι_d_of_card_eq_one (A : IntervalDiagram S (CochainComplex D ℤ))
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = 0 + 1) (n q : ℤ)
    (h : n + (0 : ℕ) = q) :
    A.hocolimι hs hp n q h ≫ (hocolim A).d n (n + 1) =
      (A.obj (op (flagInterval hs))).d q (q + 1) ≫ A.hocolimι hs hp (n + 1) (q + 1) (by omega) := by
  simp only [hocolimι, Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.up ℤ).Rel (-((0 : ℕ) : ℤ)) 1 by simp) _ _
      (by simp; omega),
    HomologicalComplex₂.d₂_eq _ _ _ (show (ComplexShape.up ℤ).Rel q (q + 1) by simp) _
      (by simp; omega),
    HomologicalComplex.extend_d_from_eq_zero _ _ _ _ 0 (by simp) (by simp)]
  simp

section Map

variable {A B E : IntervalDiagram S (CochainComplex D ℤ)}

variable (S D) in
/-- **The homotopy colimit, as a functor** on interval diagrams of cochain complexes over a finite
partially ordered set: Tau Ceti's diagram of total complexes `Functor.totalComplex` of the diagram
of flag bicomplexes. -/
-- The body is exposed so that its values and maps are definitionally the homotopy colimits and the
-- maps of homotopy colimits (`hocolimFunctor_obj`, `hocolimFunctor_map`), and so that results
-- stated for `Functor.totalComplex` apply to it.
@[expose]
def hocolimFunctor : IntervalDiagram S (CochainComplex D ℤ) ⥤ CochainComplex D ℤ :=
  letI (A : IntervalDiagram S (CochainComplex D ℤ)) : HomologicalComplex₂.HasTotal
      ((flagComplexFunctor S (CochainComplex D ℤ) ⋙
        (ComplexShape.embeddingUpIntLE 0).extendFunctor _).obj A) (ComplexShape.up ℤ) :=
    inferInstanceAs ((flagBicomplex A).HasTotal (ComplexShape.up ℤ))
  (flagComplexFunctor S (CochainComplex D ℤ) ⋙
    (ComplexShape.embeddingUpIntLE 0).extendFunctor _).totalComplex (ComplexShape.up ℤ)

@[simp]
lemma hocolimFunctor_obj (A : IntervalDiagram S (CochainComplex D ℤ)) :
    (hocolimFunctor S D).obj A = hocolim A :=
  (rfl)

/-- The map of homotopy colimits induced by a map of interval diagrams. -/
def hocolimMap (α : A ⟶ B) : hocolim A ⟶ hocolim B :=
  (hocolimFunctor S D).map α

@[simp]
lemma hocolimFunctor_map (α : A ⟶ B) : (hocolimFunctor S D).map α = hocolimMap α :=
  (rfl)

/-- The map of homotopy colimits induced by `α` is the map of total complexes induced by the map
of flag bicomplexes. -/
lemma hocolimMap_def (α : A ⟶ B) :
    hocolimMap α = HomologicalComplex₂.total.map
      (HomologicalComplex.extendMap (flagComplexMap α) (ComplexShape.embeddingUpIntLE 0) :
        flagBicomplex A ⟶ flagBicomplex B) _ :=
  (rfl)

/-- The map of homotopy colimits induced by `α` acts on each summand by the component of `α`. -/
@[reassoc (attr := simp)]
lemma hocolimι_hocolimMap (α : A ⟶ B) {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ}
    (hp : #s = p + 1) (n q : ℤ) (h : n + p = q) :
    A.hocolimι hs hp n q h ≫ (hocolimMap α).f n =
      (α.app (op (flagInterval hs))).f q ≫ B.hocolimι hs hp n q h := by
  rw [hocolimι, hocolimι, hocolimMap_def, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_map, ← HomologicalComplex.comp_f_assoc,
    HomologicalComplex.extendMap_f _ _ (embeddingUpIntLE_zero_f p)]
  rw [← HomologicalComplex.comp_f_assoc]
  simp [flagBicomplexXIso]

@[simp]
lemma hocolimMap_id (A : IntervalDiagram S (CochainComplex D ℤ)) :
    hocolimMap (𝟙 A) = 𝟙 (hocolim A) :=
  (hocolimFunctor S D).map_id A

@[simp]
lemma hocolimMap_comp (α : A ⟶ B) (β : B ⟶ E) :
    hocolimMap (α ≫ β) = hocolimMap α ≫ hocolimMap β :=
  (hocolimFunctor S D).map_comp α β

@[simp]
lemma hocolimMap_zero : hocolimMap (0 : A ⟶ B) = 0 := by
  ext n : 1
  exact hocolim_hom_ext fun s hs p hp q hq ↦ by simp

instance : (hocolimFunctor S D).PreservesZeroMorphisms where
  map_zero _ _ := hocolimMap_zero

end Map

section Vertex

/-- The inclusion of `A[m, m]` in the homotopy colimit of an interval diagram, as the summand of the
one-vertex flag `m`. -/
def vertexHocolimι (A : IntervalDiagram S (CochainComplex D ℤ)) (m : S) :
    A.obj (op (NonemptyInterval.pure m)) ⟶ hocolim A where
  f q := (A.map (homOfLE (flagInterval_singleton_toLinearExtension m).le).op).f q ≫
    A.hocolimι (IsFlag.singleton (toLinearExtension m)) (card_singleton _) q q (by simp)
  comm' := by
    rintro q _ rfl
    rw [Category.assoc, hocolimι_d_of_card_eq_one, HomologicalComplex.Hom.comm_assoc]

lemma vertexHocolimι_f (A : IntervalDiagram S (CochainComplex D ℤ)) (m : S) (q : ℤ) :
    (A.vertexHocolimι m).f q =
      (A.map (homOfLE (flagInterval_singleton_toLinearExtension m).le).op).f q ≫
        A.hocolimι (IsFlag.singleton (toLinearExtension m)) (card_singleton _) q q (by simp) :=
  (rfl)

/-- The inclusion of the value on a one-point interval in the homotopy colimit is natural in the
interval diagram. -/
@[reassoc (attr := simp)]
lemma vertexHocolimι_hocolimMap {A B : IntervalDiagram S (CochainComplex D ℤ)} (α : A ⟶ B)
    (m : S) :
    A.vertexHocolimι m ≫ hocolimMap α =
      α.app (op (NonemptyInterval.pure m)) ≫ B.vertexHocolimι m := by
  ext q : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, vertexHocolimι_f, vertexHocolimι_f,
    Category.assoc, hocolimι_hocolimMap, ← HomologicalComplex.comp_f_assoc, α.naturality,
    HomologicalComplex.comp_f_assoc]

end Vertex

section Extend

/-- The embeddings `embeddingUpIntLE 0` of the flag columns and `embeddingUpIntLE N` of the
degrees are compatible with `embeddingUpIntLE N` on total degrees, without signs. -/
private lemma areTotalCompatible_embeddingUpIntLE_zero (N : ℤ) :
    (ComplexShape.embeddingUpIntLE 0).AreTotalCompatible (ComplexShape.embeddingUpIntLE N)
      (ComplexShape.embeddingUpIntLE N) (fun _ ↦ 1) := by
  simpa using ComplexShape.areTotalCompatible_embeddingUpIntLE 0 N

/-- The flag bicomplex of `A ⋙ (embeddingUpIntLE N).extendFunctor D` is the extension of the flag
complex of `A` along `embeddingUpIntLE 0` and `embeddingUpIntLE N`. -/
private def flagBicomplexExtendIso (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ) :
    flagBicomplex (A ⋙ (ComplexShape.embeddingUpIntLE N).extendFunctor D) ≅
      (HomologicalComplex₂.extendFunctor D (ComplexShape.embeddingUpIntLE 0)
        (ComplexShape.embeddingUpIntLE N)).obj A.flagComplex :=
  ((ComplexShape.embeddingUpIntLE 0).extendFunctor _).mapIso
    (flagComplexCompIso ((ComplexShape.embeddingUpIntLE N).extendFunctor D) A)

omit [Finite S] in
@[reassoc]
private lemma flagBicomplexXIso_inv_flagBicomplexExtendIso_hom
    (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ) (p : ℕ) {q : ℤ} {k : ℕ}
    (hk : (ComplexShape.embeddingUpIntLE N).f k = q) :
    (flagBicomplexXIso (A ⋙ (ComplexShape.embeddingUpIntLE N).extendFunctor D) p).inv.f q ≫
        ((flagBicomplexExtendIso A N).hom.f (-p)).f q ≫
          (HomologicalComplex₂.extendFunctorObjXXIso A.flagComplex
            (embeddingUpIntLE_zero_f p) hk).hom =
      ((flagComplexCompIso ((ComplexShape.embeddingUpIntLE N).extendFunctor D) A).hom.f p).f q ≫
        ((A.flagComplex.X p).extendXIso _ hk).hom := by
  simp only [flagBicomplexExtendIso, Functor.mapIso_hom, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.extendMap_f _ _ (embeddingUpIntLE_zero_f p),
    HomologicalComplex₂.extendFunctorObjXXIso_hom, flagBicomplexXIso,
    HomologicalComplex.extendXIso, HomologicalComplex.extend.XIso, eqToIso.hom, eqToIso.inv,
    HomologicalComplex.eqToHom_f]
  -- The two sides are composites of `eqToHom`s with the component of `flagComplexCompIso`, but the
  -- objects in between are the extensions written through `HomologicalComplex₂.extendFunctor` on
  -- one side and through `HomologicalComplex.extend` on the other, which agree only after
  -- unfolding; so `rw` and `simp` do not see these composites, and `erw` and `rfl` are needed.
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
    HomologicalComplex.eqToHom_f]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, eqToHom_trans]
  rfl

private instance (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ) :
    ((HomologicalComplex₂.extendFunctor D (ComplexShape.embeddingUpIntLE 0)
        (ComplexShape.embeddingUpIntLE N)).obj A.flagComplex).HasTotal (ComplexShape.up ℤ) :=
  HomologicalComplex₂.hasTotal_extendFunctor_obj (areTotalCompatible_embeddingUpIntLE_zero N) _

/-- **The homotopy colimit agrees with Tau Ceti's total in the bounded case.** For an interval
diagram `A` of chain complexes indexed by `ℕ`, read as cochain complexes in degrees `N - •`
through `ComplexShape.embeddingUpIntLE N`, the homotopy colimit is Tau Ceti's total
`IntervalDiagram.total A` read in degrees `N - •`. -/
def hocolimExtendIso (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ) :
    hocolim (A ⋙ (ComplexShape.embeddingUpIntLE N).extendFunctor D) ≅
      ((ComplexShape.embeddingUpIntLE N).extendFunctor D).obj A.total :=
  HomologicalComplex₂.total.mapIso (flagBicomplexExtendIso A N) _ ≪≫
    (HomologicalComplex₂.totalExtendIso (areTotalCompatible_embeddingUpIntLE_zero N)
      A.flagComplex).symm

private lemma hocolimExtendIso_hom (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ) :
    (hocolimExtendIso A N).hom =
      HomologicalComplex₂.total.map (flagBicomplexExtendIso A N).hom _ ≫
        (HomologicalComplex₂.totalExtendIso (areTotalCompatible_embeddingUpIntLE_zero N)
          A.flagComplex).inv :=
  (rfl)

/-- The comparison `hocolimExtendIso` of the homotopy colimit with Tau Ceti's total is natural in
the interval diagram. -/
@[reassoc]
lemma hocolimExtendIso_hom_naturality {A B : IntervalDiagram S (ChainComplex D ℕ)} (α : A ⟶ B)
    (N : ℤ) :
    hocolimMap (Functor.whiskerRight α ((ComplexShape.embeddingUpIntLE N).extendFunctor D)) ≫
        (hocolimExtendIso B N).hom =
      (hocolimExtendIso A N).hom ≫
        ((ComplexShape.embeddingUpIntLE N).extendFunctor D).map (totalMap α) := by
  have h₁ : HomologicalComplex.extendMap
        (flagComplexMap
          (Functor.whiskerRight α ((ComplexShape.embeddingUpIntLE N).extendFunctor D)))
        (ComplexShape.embeddingUpIntLE 0) ≫ (flagBicomplexExtendIso B N).hom =
      (flagBicomplexExtendIso A N).hom ≫
        (HomologicalComplex₂.extendFunctor D (ComplexShape.embeddingUpIntLE 0)
          (ComplexShape.embeddingUpIntLE N)).map (flagComplexMap α) :=
    (Functor.map_comp _ _ _).symm.trans
      ((((ComplexShape.embeddingUpIntLE 0).extendFunctor _).congr_map
        (flagComplexCompIso_hom_naturality _ α)).trans (Functor.map_comp _ _ _))
  have h₂ : HomologicalComplex₂.total.map
        ((HomologicalComplex₂.extendFunctor D (ComplexShape.embeddingUpIntLE 0)
          (ComplexShape.embeddingUpIntLE N)).map (flagComplexMap α)) (ComplexShape.up ℤ) ≫
        (HomologicalComplex₂.totalExtendIso (areTotalCompatible_embeddingUpIntLE_zero N)
          B.flagComplex).inv =
      (HomologicalComplex₂.totalExtendIso (areTotalCompatible_embeddingUpIntLE_zero N)
          A.flagComplex).inv ≫
        HomologicalComplex.extendMap (totalMap α) (ComplexShape.embeddingUpIntLE N) := by
    -- Tau Ceti does not expose the body of `totalMap`, so it is compared summand by summand.
    have h₀ : totalMap α =
        HomologicalComplex₂.total.map (flagComplexMap α) (ComplexShape.down ℕ) := by
      ext n : 1
      exact HomologicalComplex₂.total.hom_ext _ fun p q h ↦ by
        rw [ιTotal_totalMap, HomologicalComplex₂.ιTotal_map]
    rw [Iso.comp_inv_eq, Category.assoc, h₀,
      HomologicalComplex₂.totalExtendIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [hocolimMap_def, hocolimExtendIso_hom, hocolimExtendIso_hom, ←
    HomologicalComplex₂.total.map_comp_assoc, h₁, HomologicalComplex₂.total.map_comp,
    Category.assoc, h₂, Category.assoc, ComplexShape.Embedding.extendFunctor_map]

/-- The comparison `hocolimExtendIso` carries the inclusion of the value on a one-point interval
in the homotopy colimit to the extension of Tau Ceti's inclusion `IntervalDiagram.vertexι` of it
in the total. -/
@[reassoc]
lemma vertexHocolimι_hocolimExtendIso_hom (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ)
    (m : S) :
    vertexHocolimι (A ⋙ (ComplexShape.embeddingUpIntLE N).extendFunctor D) m ≫
        (hocolimExtendIso A N).hom =
      ((ComplexShape.embeddingUpIntLE N).extendFunctor D).map (A.vertexι m) := by
  ext q : 1
  by_cases hq : ∃ k, (ComplexShape.embeddingUpIntLE N).f k = q
  swap
  · exact ((A.obj _).isZero_extend_X _ q fun k hk ↦ hq ⟨k, hk⟩).eq_of_src _ _
  obtain ⟨k, rfl⟩ := hq
  have key : ∀ (i' : ℤ) (hi : (ComplexShape.embeddingUpIntLE 0).f 0 = i') h,
      HomologicalComplex₂.ιTotal ((HomologicalComplex₂.extendFunctor D
          (ComplexShape.embeddingUpIntLE 0) (ComplexShape.embeddingUpIntLE N)).obj A.flagComplex)
          (ComplexShape.up ℤ) i' ((ComplexShape.embeddingUpIntLE N).f k)
          ((ComplexShape.embeddingUpIntLE N).f k) h ≫
        (HomologicalComplex₂.totalExtendIso (areTotalCompatible_embeddingUpIntLE_zero N)
          A.flagComplex).inv.f ((ComplexShape.embeddingUpIntLE N).f k) =
      (HomologicalComplex₂.extendFunctorObjXXIso A.flagComplex hi rfl).hom ≫
        HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) 0 k k (zero_add k) ≫
          (A.total.extendXIso _ rfl).inv := by
    rintro _ rfl h
    simpa using HomologicalComplex₂.ιTotal_totalExtendIso_inv_f
      (areTotalCompatible_embeddingUpIntLE_zero N) A.flagComplex rfl 0 k h
  rw [HomologicalComplex.comp_f, vertexHocolimι_f, hocolimExtendIso_hom, HomologicalComplex.comp_f,
    Category.assoc, hocolimι, Category.assoc, Category.assoc, HomologicalComplex₂.ιTotal_map_assoc,
    key _ (by simp), ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.extendMap_f _ _ rfl,
    vertexι_f, flagBicomplexXIso_inv_flagBicomplexExtendIso_hom_assoc,
    ← HomologicalComplex.comp_f_assoc, ← HomologicalComplex.comp_f_assoc, Category.assoc,
    flagComplexι_flagComplexCompIso_hom_f, Functor.comp_map,
    ComplexShape.Embedding.extendFunctor_map, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.comp_f, HomologicalComplex.extendMap_f _ _ rfl,
    HomologicalComplex.extendMap_f _ _ rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.comp_f]

end Extend

end IntervalDiagram

end TauCeti

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w} [PartialOrder S] [Finite S] {D : Type u} [Category.{v} D] [Abelian D]
  [HasCoproducts.{w} D] {A B : IntervalDiagram S (CochainComplex D ℤ)}

/-- **A map of interval diagrams which is a quasi-isomorphism on every interval induces a
quasi-isomorphism of homotopy colimits** (Pardon, Lemma A.7.4). On a finite partially ordered set,
a map of interval diagrams of cochain complexes in an abelian category which is a
quasi-isomorphism on every interval induces a quasi-isomorphism of their homotopy colimits.

Milestone: *Gluing pure homotopy sheaves* (`R4NBB`, `TX7RC@1`), the first statement. -/
theorem quasiIso_hocolimMap (α : A ⟶ B) [∀ I, QuasiIso (α.app I)] :
    QuasiIso (hocolimMap α) := by
  have : Fintype (LinearExtension S) := Fintype.ofFinite _
  -- Each column of the flag complex is a finite coproduct of values of the diagram.
  have hcol (p : ℕ) : QuasiIso ((flagComplexMap α).f p) :=
    HomologicalComplex.quasiIso_of_isColimit_cofan (A.isColimitFlagComplexCofan p)
      (B.isColimitFlagComplexCofan p) (fun s ↦ α.app (op (flagInterval s.property.1))) _
      fun s ↦ flagComplexι_flagComplexMap_f α s.property.1 s.property.2
  have hfin (E : IntervalDiagram S (CochainComplex D ℤ)) (n : ℤ) :
      {p : ℤ | ¬ IsZero (((flagBicomplex E).X p).X (n - p))}.Finite :=
    (Set.finite_Icc (1 - Nat.card S : ℤ) 0).subset fun p hp ↦ by
      by_contra h
      exact hp ((HomologicalComplex.eval _ _ _).map_isZero
        (isZero_flagBicomplex_X E (by simp only [Set.mem_Icc, not_and_or, not_le] at h; omega)))
  rw [hocolimMap_def]
  refine HomologicalComplex₂.quasiIso_total_map_of_finite_antidiagonals _ (hfin A) (hfin B)
    (Or.inl fun p ↦ ?_)
  by_cases hp : 0 < p
  · have : IsIso ((HomologicalComplex.extendMap (flagComplexMap α)
        (ComplexShape.embeddingUpIntLE 0)).f p) :=
      IsZero.isIso (isZero_flagBicomplex_X A (Or.inr hp)) (isZero_flagBicomplex_X B (Or.inr hp)) _
    infer_instance
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = -k := ⟨(-p).toNat, by omega⟩
    rw [HomologicalComplex.extendMap_f _ _ (embeddingUpIntLE_zero_f k)]
    infer_instance

end IntervalDiagram

end TauCeti
