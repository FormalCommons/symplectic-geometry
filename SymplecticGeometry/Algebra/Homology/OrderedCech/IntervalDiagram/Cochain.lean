/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import TauCeti.Algebra.Homology.TotalComplex.Functor
public import SymplecticGeometry.Order.Extension.Linear
public import SymplecticGeometry.Data.Finset.Card
import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.FlagComplexComp
import SymplecticGeometry.Algebra.Homology.Embedding.TruncLEHomology
import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
import SymplecticGeometry.Algebra.Homology.TotalComplex.Extend
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import TauCeti.Algebra.Homology.Embedding.MapExtend
import TauCeti.Algebra.Homology.Embedding.TruncLE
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
* `TauCeti.IntervalDiagram.hocolimMap`, `TauCeti.IntervalDiagram.hocolimFunctor`: functoriality,
  and `TauCeti.IntervalDiagram.hocolimMapIso`, its form for isomorphisms of diagrams.
* `TauCeti.IntervalDiagram.vertexHocolimι`: the inclusion of `A[m, m]` in the homotopy colimit.
* `TauCeti.IntervalDiagram.homotopyMapVertexHocolimι`: along an edge `s ≤ t`, the restrictions
  of `A[s, t]` to its two vertices, followed by the vertex inclusions, are homotopic. For `s < t`
  the homotopy is minus the inclusion of the summand of the two-vertex flag `{s, t}`
  (`TauCeti.IntervalDiagram.homotopyMapVertexHocolimι_hom_of_lt`): on it the differential is the
  restriction to `t` minus the restriction to `s`, minus the internal differential.
* `TauCeti.IntervalDiagram.hocolimExtendIso`: the comparison with Tau Ceti's total.

## Main results

* `TauCeti.IntervalDiagram.hocolimι_d`: the differential on a summand.
* `TauCeti.IntervalDiagram.homologyMap_map_vertexHocolimι_eq`: along an edge `s ≤ t`, the two
  vertex inclusions, restricted from `A[s, t]`, induce the same maps on cohomology.
* `TauCeti.IntervalDiagram.hocolimExtendIso_hom_naturality`,
  `TauCeti.IntervalDiagram.hocolimι_hocolimExtendIso_hom_f`,
  `TauCeti.IntervalDiagram.vertexHocolimι_hocolimExtendIso_hom`: the comparison with Tau Ceti's
  total is natural, is the identity on the summand of each flag and degree, and matches
  `vertexHocolimι` with Tau Ceti's `IntervalDiagram.vertexι`.
* `TauCeti.IntervalDiagram.quasiIso_hocolimMap`: a map of interval diagrams that is a
  quasi-isomorphism on every interval induces a quasi-isomorphism of homotopy colimits (Pardon,
  Lemma A.7.4). Each column of the flag bicomplex is a finite coproduct, so the map is a
  quasi-isomorphism on each column; this step follows the proof of Tau Ceti's
  `TauCeti.IntervalDiagram.quasiIso_flagComplexMap_f`, there for chain complexes indexed by `ℕ`.
  Tau Ceti's `HomologicalComplex₂.quasiIso_total_map_of_finite_antidiagonals` then concludes, the
  flag bicomplex having finitely many nonzero columns.
* `TauCeti.IntervalDiagram.isIso_hocolimMap_f`: the degree `n` term of the homotopy colimit only
  involves the values in the degrees `n, …, n + Nat.card S - 1`, so a map of interval diagrams
  that is an isomorphism in those degrees induces an isomorphism in degree `n`.
* `TauCeti.IntervalDiagram.isStrictlyGE_hocolim`, `TauCeti.IntervalDiagram.isGE_hocolim`: if
  the values vanish, or have no cohomology, in the degrees below `n`, then so does the homotopy
  colimit in the degrees below `n + 1 - Nat.card S`. The first holds termwise, a flag with
  `p + 1` vertices shifting its value by `p ≤ Nat.card S - 1`. For the second, the truncations
  `πTruncGE` form a map of interval diagrams that is a quasi-isomorphism on every interval, so
  `quasiIso_hocolimMap` reduces it to the first applied to the truncated diagram.
* `TauCeti.IntervalDiagram.acyclic_hocolim`: the homotopy colimit of acyclic values is acyclic,
  the counterpart of Tau Ceti's `TauCeti.IntervalDiagram.exactAt_extend_total`.
* `TauCeti.IntervalDiagram.quasiIso_vertexHocolimι`,
  `TauCeti.IntervalDiagram.quasiIso_vertexHocolimι_top`: the value at a greatest vertex
  computes the homotopy colimit (Pardon, Lemma A.7.3), in the relative form of Tau Ceti's
  `TauCeti.IntervalDiagram.quasiIso_vertexι`, to which the proof reduces rather than repeating
  it. In a given degree `n`, the canonical truncation
  `(ComplexShape.embeddingUpIntLE N).truncLEFunctor` for `N = n + Nat.card S + 1` keeps the
  hypotheses, since it does not change cohomology in the degrees at most `N`, and it turns `A`
  into the extension of a diagram of chain complexes indexed by `ℕ`, to which Tau Ceti's theorem
  applies through `hocolimExtendIso`. The inclusion of the truncation is a quasi-isomorphism in
  degree `n` on the vertex, and by `isIso_hocolimMap_f` an isomorphism of homotopy colimits in
  the degrees `n - 1`, `n` and `n + 1`; it commutes with the vertex maps
  (`vertexHocolimι_hocolimMap`), which concludes.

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

variable [Finite S]

/-- The *homotopy colimit* of an interval diagram `A` of cochain complexes on a finite partially
ordered set (Pardon, Definition A.7.2): in degree `n` it is the direct sum of the terms
`A[s₀, sₚ]^(n + p)` over the flags `s₀ < ⋯ < sₚ` of `S`. It is the total complex of the flag
bicomplex, so on the summand of a flag with `p + 1` vertices its differential is the alternating
sum of the arrows of `A` to the flags with one vertex deleted plus `(-1)ᵖ` times the internal
differential (`IntervalDiagram.hocolimι_d`).

Milestone: *Homotopy colimit over a finite partially ordered set* (`9J86N`, `6DBAK@1`), the
homotopy colimit; the chain map of the products is `IntervalDiagram.hocolimTensor`. -/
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
            (card_erase_of_mem_of_card_eq_add_one i.property hp) (n + 1) q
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

/-- The isomorphism of homotopy colimits induced by an isomorphism of interval diagrams. Unlike
`(hocolimFunctor S D).mapIso e`, its source and target are `hocolim A` and `hocolim B`. -/
def hocolimMapIso (e : A ≅ B) : hocolim A ≅ hocolim B :=
  (hocolimFunctor S D).mapIso e

@[simp]
lemma hocolimMapIso_hom (e : A ≅ B) : (hocolimMapIso e).hom = hocolimMap e.hom :=
  (rfl)

@[simp]
lemma hocolimMapIso_inv (e : A ≅ B) : (hocolimMapIso e).inv = hocolimMap e.inv :=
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

@[reassoc (attr := simp)]
lemma hocolimMap_hom_inv_id (e : A ≅ B) : hocolimMap e.hom ≫ hocolimMap e.inv = 𝟙 _ :=
  e.hom_inv_id_map (hocolimFunctor S D)

@[reassoc (attr := simp)]
lemma hocolimMap_inv_hom_id (e : A ≅ B) : hocolimMap e.inv ≫ hocolimMap e.hom = 𝟙 _ :=
  e.inv_hom_id_map (hocolimFunctor S D)

instance (α : A ⟶ B) [IsIso α] : IsIso (hocolimMap α) :=
  (hocolimFunctor S D).map_isIso α

@[simp]
lemma hocolimMap_inv (α : A ⟶ B) [IsIso α] : hocolimMap (inv α) = inv (hocolimMap α) :=
  (hocolimFunctor S D).map_inv α

@[simp]
lemma hocolimMap_zero : hocolimMap (0 : A ⟶ B) = 0 := by
  ext n : 1
  exact hocolim_hom_ext fun s hs p hp q hq ↦ by simp

instance : (hocolimFunctor S D).PreservesZeroMorphisms where
  map_zero _ _ := hocolimMap_zero

/-- The map of homotopy colimits induced by `α` is an isomorphism in degree `n` when every
component of `α` is an isomorphism in the degrees `q` with `n ≤ q < n + Nat.card S`: these are the
degrees of the values that the degree `n` term of the homotopy colimit sums over. -/
lemma isIso_hocolimMap_f (α : A ⟶ B) (n : ℤ)
    (hα : ∀ I q, n ≤ q → q < n + Nat.card S → IsIso ((α.app I).f q)) :
    IsIso ((hocolimMap α).f n) := by
  have := Fintype.ofFinite (LinearExtension S)
  have h (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (hp : #s = p + 1) (q : ℤ)
      (hq : n + p = q) : IsIso ((α.app (op (flagInterval hs))).f q) := by
    have : #s ≤ Nat.card S := (card_le_univ s).trans_eq Nat.card_eq_fintype_card.symm
    exact hα _ q (by omega) (by omega)
  refine ⟨B.hocolimDesc fun s hs p hp q hq ↦ have := h s hs p hp q hq
    inv ((α.app (op (flagInterval hs))).f q) ≫ A.hocolimι hs hp n q hq, ?_, ?_⟩
  · refine hocolim_hom_ext fun s hs p hp q hq ↦ ?_
    have := h s hs p hp q hq
    simp
  · refine hocolim_hom_ext fun s hs p hp q hq ↦ ?_
    have := h s hs p hp q hq
    simp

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

omit [Finite S] in
/-- Two vertices `s ≤ t` of `S` form a flag. -/
lemma IsFlag.pair {s t : S} (h : s ≤ t) :
    IsFlag ({toLinearExtension s, toLinearExtension t} : Finset (LinearExtension S)) :=
  ⟨insert_nonempty _ _, by simp [h]⟩

omit [Finite S] in
/-- The interval of the flag `{s, t}` with `s ≤ t` is `[s, t]`. -/
lemma flagInterval_pair {s t : S} (h : s ≤ t) : flagInterval (IsFlag.pair h) = ⟨(s, t), h⟩ := by
  ext <;> simp [min_eq_left (toLinearExtension.monotone h),
    max_eq_right (toLinearExtension.monotone h)]

/-- Restricting along `K ≤ J` and then to the summand of a one-vertex flag `u = {a}` with
`flagInterval u ≤ K` is restricting along `[a, a] ≤ J` and then including by `vertexHocolimι`. -/
private lemma map_map_hocolimι_of_eq_singleton (A : IntervalDiagram S (CochainComplex D ℤ))
    {J K : NonemptyInterval S} {u : Finset (LinearExtension S)} (hu : IsFlag u) (hu₁ : #u = 0 + 1)
    {a : S} (ha : u = {toLinearExtension a}) (h₁ : K ≤ J) (h₂ : flagInterval hu ≤ K)
    (h₃ : NonemptyInterval.pure a ≤ J) (q : ℤ) (h : q + (0 : ℕ) = q) :
    (A.map (homOfLE h₁).op).f q ≫ (A.map (homOfLE h₂).op).f q ≫ A.hocolimι hu hu₁ q q h =
      (A.map (homOfLE h₃).op ≫ A.vertexHocolimι a).f q := by
  subst ha
  rw [HomologicalComplex.comp_f, vertexHocolimι_f, ← HomologicalComplex.comp_f_assoc,
    ← HomologicalComplex.comp_f_assoc, ← A.map_comp, ← A.map_comp, ← op_comp, ← op_comp,
    homOfLE_comp, homOfLE_comp]

/-- The homotopy of `homotopyMapVertexHocolimι` along an edge `s < t`: up to sign, the restriction
of `A[s, t]` to the summand of the two-vertex flag `{s, t}`, one degree lower. -/
private def homotopyMapVertexHocolimιOfLT (A : IntervalDiagram S (CochainComplex D ℤ)) {s t : S}
    (h : s < t) :
    Homotopy (A.map (homOfLE (NonemptyInterval.le_def.2 ⟨le_rfl, h.le⟩ :
        NonemptyInterval.pure s ≤ ⟨(s, t), h.le⟩)).op ≫ A.vertexHocolimι s)
      (A.map (homOfLE (NonemptyInterval.le_def.2 ⟨h.le, le_rfl⟩ :
        NonemptyInterval.pure t ≤ ⟨(s, t), h.le⟩)).op ≫ A.vertexHocolimι t) where
  hom i j := if hij : j + 1 = i then
      -((A.map (homOfLE (flagInterval_pair h.le).le).op).f i ≫
        A.hocolimι (IsFlag.pair h.le)
          (card_pair (TauCeti.strictMono_toLinearExtension h).ne) j i (by omega))
    else 0
  zero i j hij := dite_eq_right_iff.2 fun h' ↦ absurd h' (by simpa using hij)
  comm i := by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hst := TauCeti.strictMono_toLinearExtension h
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
      dite_eq_left_of_eq_true (eq_self _), dite_eq_left_of_eq_true (eq_self _)]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, hocolimι_d]
    -- The face of `{s, t}` that drops `s` comes with the sign `+1`, the one that drops `t` with
    -- `-1`, and the internal differential with `(-1)¹`.
    rw [Fintype.sum_eq_add ⟨toLinearExtension s, mem_insert_self _ _⟩
      ⟨toLinearExtension t, mem_insert_of_mem (mem_singleton_self _)⟩
      (by simp [hst.ne]) (fun ⟨x, hx'⟩ hx ↦ by
        simp only [ne_eq, Subtype.mk.injEq] at hx
        simp only [mem_insert, mem_singleton] at hx'
        tauto)]
    simp only [Preadditive.comp_add, Preadditive.comp_zsmul]
    simp only [filter_insert, filter_singleton, hst, hst.not_gt, lt_irrefl, ite_true, ite_false,
      card_singleton, card_empty, insert_empty]
    rw [map_map_hocolimι_of_eq_singleton A _ _ (J := ⟨(s, t), h.le⟩) (a := t)
        (u := ({toLinearExtension s, toLinearExtension t} : Finset _).erase (toLinearExtension s))
        (by simp [hst.ne]) (h₃ := NonemptyInterval.le_def.2 ⟨h.le, le_rfl⟩),
      map_map_hocolimι_of_eq_singleton A _ _ (J := ⟨(s, t), h.le⟩) (a := s)
        (u := ({toLinearExtension s, toLinearExtension t} : Finset _).erase (toLinearExtension t))
        (by simp [erase_insert_of_ne hst.ne]) (h₃ := NonemptyInterval.le_def.2 ⟨le_rfl, h.le⟩),
      ← HomologicalComplex.Hom.comm_assoc]
    simp only [pow_zero, pow_one, zero_add, one_smul, neg_smul]
    abel

/-- Along an edge `s ≤ t` of `S`, the two vertex inclusions of the homotopy colimit agree up to
homotopy after restriction from `A[s, t]`: restricting to `A[s, s]` and including by
`vertexHocolimι s` is homotopic to restricting to `A[t, t]` and including by `vertexHocolimι t`.
For `s < t` the homotopy is minus the restriction of `A[s, t]` to the summand of the flag
`{s, t}`, as `homotopyMapVertexHocolimι_hom_of_lt` states (Pardon, Appendix A.7). -/
def homotopyMapVertexHocolimι (A : IntervalDiagram S (CochainComplex D ℤ)) {s t : S}
    (h : s ≤ t) :
    Homotopy (A.map (homOfLE (NonemptyInterval.le_def.2 ⟨le_rfl, h⟩ :
        NonemptyInterval.pure s ≤ ⟨(s, t), h⟩)).op ≫ A.vertexHocolimι s)
      (A.map (homOfLE (NonemptyInterval.le_def.2 ⟨h, le_rfl⟩ :
        NonemptyInterval.pure t ≤ ⟨(s, t), h⟩)).op ≫ A.vertexHocolimι t) :=
  open Classical in
  if hst : s = t then Homotopy.ofEq (by subst hst; rfl)
  else homotopyMapVertexHocolimιOfLT A (h.lt_of_ne hst)

/-- Along an edge `s < t`, the component `A[s, t]^(q + 1) ⟶ (hocolim A)^q` of
`homotopyMapVertexHocolimι` is minus the restriction of `A[s, t]` to the summand of the two-vertex
flag `{s, t}`. -/
lemma homotopyMapVertexHocolimι_hom_of_lt (A : IntervalDiagram S (CochainComplex D ℤ)) {s t : S}
    (h : s < t) (q : ℤ) :
    (A.homotopyMapVertexHocolimι h.le).hom (q + 1) q =
      -((A.map (homOfLE (flagInterval_pair h.le).le).op).f (q + 1) ≫
        A.hocolimι (IsFlag.pair h.le) (card_pair (TauCeti.strictMono_toLinearExtension h).ne) q
          (q + 1)
          rfl) := by
  rw [homotopyMapVertexHocolimι, dite_eq_right h.ne]
  dsimp only [homotopyMapVertexHocolimιOfLT]
  rw [dite_eq_left rfl]

/-- Along an edge `s ≤ t` of `S`, the two vertex inclusions of the homotopy colimit, restricted
from `A[s, t]`, induce the same maps on cohomology. -/
lemma homologyMap_map_vertexHocolimι_eq (A : IntervalDiagram S (CochainComplex D ℤ)) {s t : S}
    (h : s ≤ t) (n : ℤ) [(A.obj (op ⟨(s, t), h⟩)).HasHomology n] [(hocolim A).HasHomology n] :
    HomologicalComplex.homologyMap (A.map (homOfLE (NonemptyInterval.le_def.2 ⟨le_rfl, h⟩ :
        NonemptyInterval.pure s ≤ ⟨(s, t), h⟩)).op ≫ A.vertexHocolimι s) n =
      HomologicalComplex.homologyMap (A.map (homOfLE (NonemptyInterval.le_def.2 ⟨h, le_rfl⟩ :
        NonemptyInterval.pure t ≤ ⟨(s, t), h⟩)).op ≫ A.vertexHocolimι t) n :=
  (A.homotopyMapVertexHocolimι h).homologyMap_eq n

end Vertex

section Extend

omit [Finite S] in
/-- Tau Ceti's chain map of totals `IntervalDiagram.totalMap α` is the map of total complexes
induced by the map `flagComplexMap α` of flag complexes. -/
lemma totalMap_eq_total_map {A B : IntervalDiagram S (ChainComplex D ℕ)} (α : A ⟶ B) :
    totalMap α = HomologicalComplex₂.total.map (flagComplexMap α) (ComplexShape.down ℕ) := by
  -- Tau Ceti does not expose the body of `totalMap`, so it is compared summand by summand.
  ext n : 1
  exact HomologicalComplex₂.total.hom_ext _ fun p q h ↦ by
    rw [ιTotal_totalMap, HomologicalComplex₂.ιTotal_map]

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
  rw [flagBicomplexXIso]
  -- `flagBicomplexExtendIso` is `extendMap` of `flagComplexCompIso`, but its target is written
  -- through `HomologicalComplex₂.extendFunctor`, which is that of `extendMap` only after
  -- unfolding; so the iso is not rewritten to its body, and `exact` compares the two.
  exact HomologicalComplex₂.extendXIso_inv_f_extendMap_f_f_extendFunctorObjXXIso_hom A.flagComplex
    (flagComplexCompIso ((ComplexShape.embeddingUpIntLE N).extendFunctor D) A).hom _ hk

/-- **The homotopy colimit agrees with Tau Ceti's total in the bounded case.** For an interval
diagram `A` of chain complexes indexed by `ℕ`, read as cochain complexes in degrees `N - •`
through `ComplexShape.embeddingUpIntLE N`, the homotopy colimit is Tau Ceti's total
`IntervalDiagram.total A` read in degrees `N - •`. -/
def hocolimExtendIso (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ) :
    hocolim (A ⋙ (ComplexShape.embeddingUpIntLE N).extendFunctor D) ≅
      ((ComplexShape.embeddingUpIntLE N).extendFunctor D).obj A.total :=
  HomologicalComplex₂.total.mapIso (flagBicomplexExtendIso A N) _ ≪≫
    (HomologicalComplex₂.totalExtendIso (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero N)
      A.flagComplex).symm

private lemma hocolimExtendIso_hom (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ) :
    (hocolimExtendIso A N).hom =
      HomologicalComplex₂.total.map (flagBicomplexExtendIso A N).hom _ ≫
        (HomologicalComplex₂.totalExtendIso
          (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero N) A.flagComplex).inv :=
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
        (flagComplexMap_flagComplexCompIso_hom _ α)).trans (Functor.map_comp _ _ _))
  have h₂ : HomologicalComplex₂.total.map
        ((HomologicalComplex₂.extendFunctor D (ComplexShape.embeddingUpIntLE 0)
          (ComplexShape.embeddingUpIntLE N)).map (flagComplexMap α)) (ComplexShape.up ℤ) ≫
        (HomologicalComplex₂.totalExtendIso
          (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero N) B.flagComplex).inv =
      (HomologicalComplex₂.totalExtendIso
          (ComplexShape.areTotalCompatible_embeddingUpIntLE_zero N) A.flagComplex).inv ≫
        HomologicalComplex.extendMap (totalMap α) (ComplexShape.embeddingUpIntLE N) := by
    rw [Iso.comp_inv_eq, Category.assoc, totalMap_eq_total_map,
      HomologicalComplex₂.totalExtendIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [hocolimMap_def, hocolimExtendIso_hom, hocolimExtendIso_hom, ←
    HomologicalComplex₂.total.map_comp_assoc, h₁, HomologicalComplex₂.total.map_comp,
    Category.assoc, h₂, Category.assoc, ComplexShape.Embedding.extendFunctor_map]

/-- On the summand of a flag `s` with `p + 1` vertices, in degree `N - k` of its value, the
comparison `hocolimExtendIso` is the inclusion of the summand of `s` in degree `k` in Tau Ceti's
total `IntervalDiagram.total A`, read in degree `N - (p + k)`. -/
@[reassoc]
lemma hocolimι_hocolimExtendIso_hom_f (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ)
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) {n q : ℤ}
    (h : n + p = q) {k m : ℕ} (hk : (ComplexShape.embeddingUpIntLE N).f k = q) (hm : p + k = m)
    (hn : (ComplexShape.embeddingUpIntLE N).f m = n) :
    hocolimι (A ⋙ (ComplexShape.embeddingUpIntLE N).extendFunctor D) hs hp n q h ≫
        (hocolimExtendIso A N).hom.f n =
      ((A.obj (op (flagInterval hs))).extendXIso _ hk).hom ≫ (A.flagComplexι hs hp).f k ≫
        HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) p k m hm ≫
          (A.total.extendXIso _ hn).inv := by
  rw [hocolimι, hocolimExtendIso_hom, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_map_assoc,
    HomologicalComplex₂.ιTotal_totalExtendIso_inv_f _ _ hn p k (embeddingUpIntLE_zero_f p)
      hk, one_smul,
    flagBicomplexXIso_inv_flagBicomplexExtendIso_hom_assoc,
    ← HomologicalComplex.comp_f_assoc, flagComplexι_flagComplexCompIso_hom_f,
    ComplexShape.Embedding.extendFunctor_map, HomologicalComplex.extendMap_f _ _ hk,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

/-- The comparison `hocolimExtendIso` carries the inclusion of the value on a one-point interval
in the homotopy colimit to the extension of Tau Ceti's inclusion `IntervalDiagram.vertexι` of it
in the total. -/
@[reassoc (attr := simp)]
lemma vertexHocolimι_hocolimExtendIso_hom (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ)
    (m : S) :
    vertexHocolimι (A ⋙ (ComplexShape.embeddingUpIntLE N).extendFunctor D) m ≫
        (hocolimExtendIso A N).hom =
      ((ComplexShape.embeddingUpIntLE N).extendFunctor D).map (A.vertexι m) := by
  ext q : 1
  by_cases hq : ∃ k, (ComplexShape.embeddingUpIntLE N).f k = q
  swap
  · exact ((A.obj _).isZero_extend_X _ q fun k hk ↦ hq ⟨k, hk⟩).eq_of_src _ _
  obtain ⟨k, hk⟩ := hq
  rw [HomologicalComplex.comp_f, vertexHocolimι_f, Category.assoc,
    hocolimι_hocolimExtendIso_hom_f A N _ _ _ hk (zero_add k) hk, Functor.comp_map,
    ComplexShape.Embedding.extendFunctor_map, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.extendMap_f _ _ hk, HomologicalComplex.extendMap_f _ _ hk, vertexι_f,
    vertexFlagι_def, HomologicalComplex.comp_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Extend

/-- **A lower bound on the values bounds the homotopy colimit termwise.** If the values of an
interval diagram `A` of cochain complexes on a finite partially ordered set vanish in the degrees
below `n`, then its homotopy colimit vanishes in the degrees below `n + 1 - Nat.card S`: the
summand of a flag with `p + 1` vertices sits `p ≤ Nat.card S - 1` degrees below its value. -/
theorem isStrictlyGE_hocolim (A : IntervalDiagram S (CochainComplex D ℤ)) (n : ℤ)
    (hA : ∀ I, (A.obj I).IsStrictlyGE n) : (hocolim A).IsStrictlyGE (n + 1 - Nat.card S) := by
  have := Fintype.ofFinite (LinearExtension S)
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  rw [IsZero.iff_id_eq_zero]
  refine hocolim_hom_ext fun s hs p hp q hq ↦ ?_
  have : #s ≤ Nat.card S := (card_le_univ s).trans_eq Nat.card_eq_fintype_card.symm
  have := hA (op (flagInterval hs))
  exact (CochainComplex.isZero_of_isStrictlyGE _ n q (by omega)).eq_of_src _ _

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
  rw [hocolimMap_def]
  refine HomologicalComplex₂.quasiIso_total_map_of_finite_antidiagonals _
    (HomologicalComplex₂.finite_antidiagonals_of_isZero_X _ _ _
      fun _ hp ↦ isZero_flagBicomplex_X A hp)
    (HomologicalComplex₂.finite_antidiagonals_of_isZero_X _ _ _
      fun _ hp ↦ isZero_flagBicomplex_X B hp)
    (Or.inl fun p ↦ ?_)
  by_cases hp : 0 < p
  · have : IsIso ((HomologicalComplex.extendMap (flagComplexMap α)
        (ComplexShape.embeddingUpIntLE 0)).f p) :=
      IsZero.isIso (isZero_flagBicomplex_X A (Or.inr hp)) (isZero_flagBicomplex_X B (Or.inr hp)) _
    infer_instance
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = -k := ⟨(-p).toNat, by omega⟩
    rw [HomologicalComplex.extendMap_f _ _ (embeddingUpIntLE_zero_f k)]
    infer_instance

/-- **The value at a greatest vertex computes the homotopy colimit** (Pardon, Lemma A.7.3,
relative to an order-connected subset). Let `T ⊆ S` be order-connected with a greatest element
`m`, and let `A` be an interval diagram of cochain complexes on `S` which is acyclic on the
intervals `[s, t]` not contained in `T` and whose arrows `A[s, t] ⟶ A[s, t']` shrinking an interval
in `T` at its upper end are quasi-isomorphisms. Then `vertexHocolimι A m : A[m, m] ⟶ hocolim A`,
the summand of the one-vertex flag `m`, is a quasi-isomorphism. -/
theorem quasiIso_vertexHocolimι (A : IntervalDiagram S (CochainComplex D ℤ)) {T : Set S} {m : S}
    (hT : T.OrdConnected) (hm : IsGreatest T m)
    (hA₀ : ∀ I : NonemptyInterval S, ¬ (I.fst ∈ T ∧ I.snd ∈ T) → (A.obj (op I)).Acyclic)
    (hA : ∀ ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst → J.fst ∈ T → J.snd ∈ T →
      QuasiIso (A.map (homOfLE h).op)) :
    QuasiIso (A.vertexHocolimι m) := by
  rw [quasiIso_iff]
  intro n
  -- Truncate `A` above a degree `N` so large that the truncation does not change the homotopy
  -- colimit in the degrees `n - 1`, `n` and `n + 1`.
  let N := n + Nat.card S + 1
  let e := ComplexShape.embeddingUpIntLE N
  let A' : IntervalDiagram S (ChainComplex D ℕ) := A ⋙ e.truncLE'Functor D
  have hA'₀ (I : NonemptyInterval S) (hI : ¬ (I.fst ∈ T ∧ I.snd ∈ T)) :
      (A'.obj (op I)).Acyclic :=
    (hA₀ I hI).truncLE' e
  have hA' ⦃I J : NonemptyInterval S⦄ (h : I ≤ J) (h₁ : I.fst = J.fst) (h₂ : J.fst ∈ T)
      (h₃ : J.snd ∈ T) : QuasiIso (A'.map (homOfLE h).op) := by
    have := hA h h₁ h₂ h₃
    rw [Functor.comp_map, ComplexShape.Embedding.truncLE'Functor_map]
    exact HomologicalComplex.quasiIso_truncLE'Map e _
  -- The truncated diagram comes from a diagram of chain complexes, where Tau Ceti's theorem
  -- applies.
  have h₁ : QuasiIso (vertexHocolimι (A' ⋙ e.extendFunctor D) m) := by
    rw [← quasiIso_iff_comp_right _ (hocolimExtendIso A' N).hom,
      vertexHocolimι_hocolimExtendIso_hom, ComplexShape.Embedding.extendFunctor_map,
      HomologicalComplex.quasiIso_extendMap_iff]
    exact quasiIso_vertexι A' hT hm hA'₀ hA'
  let ι : A' ⋙ e.extendFunctor D ⟶ A :=
    (Functor.isoWhiskerLeft A (NatIso.ofComponents (fun K ↦ K.truncLEIso e)
      fun φ ↦ HomologicalComplex.truncLEIso_hom_naturality φ :
        e.truncLEFunctor D ≅ e.truncLE'Functor D ⋙ e.extendFunctor D)).inv ≫
        Functor.whiskerLeft A (e.ιTruncLENatTrans D)
  -- `ι` is defined by its components, so this holds by definition.
  have hι (I) :
      ι.app I = ((A.obj I).truncLEIso e).inv ≫ HomologicalComplex.ιTruncLE (A.obj I) e := (rfl)
  have hk : e.f (Nat.card S + 1) = n := by simp [e, N]
  have h₂ : QuasiIsoAt (ι.app (op (NonemptyInterval.pure m))) n := by
    rw [hι, quasiIsoAt_iff_comp_left]
    exact HomologicalComplex.quasiIsoAt_ιTruncLE _ _ hk
  have h₃ : QuasiIsoAt (hocolimMap ι) n := by
    have hiso (j : ℤ) (hj : j ≤ n + 1) : IsIso ((hocolimMap ι).f j) := by
      refine isIso_hocolimMap_f ι j fun I q _ hq ↦ ?_
      have hq'' : e.f (N - q).toNat = q := by simp [e]; omega
      have := HomologicalComplex.isIso_ιTruncLE_f (A.obj I) e hq''
        (by rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff]; omega)
      rw [hι, HomologicalComplex.comp_f]
      infer_instance
    have : IsIso ((hocolimMap ι).f ((ComplexShape.up ℤ).prev n)) := hiso _ (by simp; omega)
    have : IsIso ((hocolimMap ι).f n) := hiso n (by omega)
    have : IsIso ((hocolimMap ι).f ((ComplexShape.up ℤ).next n)) := hiso _ (by simp)
    exact HomologicalComplex.quasiIsoAt_of_epi_of_isIso_of_mono _ n
  have h₄ := quasiIsoAt_comp (vertexHocolimι (A' ⋙ e.extendFunctor D) m) (hocolimMap ι) n
  rw [vertexHocolimι_hocolimMap] at h₄
  exact (quasiIsoAt_iff_comp_left _ _ n).1 h₄

/-- **The top value of an interval diagram computes its homotopy colimit** (Pardon, Lemma A.7.3).
Let `S` be a finite partially ordered set with a greatest element `⊤`, and let `A` be an interval
diagram of cochain complexes on `S` whose arrows `A[s, t] ⟶ A[s, t']` shrinking an interval at
its upper end are quasi-isomorphisms. Then `vertexHocolimι A ⊤ : A[⊤, ⊤] ⟶ hocolim A` is a
quasi-isomorphism.

Milestone: *Gluing pure homotopy sheaves* (`R4NBB`, `TX7RC@1`), the second statement. -/
theorem quasiIso_vertexHocolimι_top [OrderTop S] (A : IntervalDiagram S (CochainComplex D ℤ))
    (hA : ∀ ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst →
      QuasiIso (A.map (homOfLE h).op)) :
    QuasiIso (A.vertexHocolimι ⊤) :=
  quasiIso_vertexHocolimι A Set.ordConnected_univ isGreatest_univ
    (fun _ h ↦ (h ⟨Set.mem_univ _, Set.mem_univ _⟩).elim) fun _ _ h h' _ _ ↦ hA h h'

/-- **A lower bound on the cohomology of the values bounds that of the homotopy colimit.** If the
values of an interval diagram `A` of cochain complexes on a finite partially ordered set have no
cohomology in the degrees below `n`, then its homotopy colimit has none in the degrees below
`n + 1 - Nat.card S`. The truncations `πTruncGE` are quasi-isomorphisms, so by
`quasiIso_hocolimMap` this follows from `isStrictlyGE_hocolim` for the truncated diagram. -/
theorem isGE_hocolim (A : IntervalDiagram S (CochainComplex D ℤ)) (n : ℤ)
    (hA : ∀ I, (A.obj I).IsGE n) : (hocolim A).IsGE (n + 1 - Nat.card S) := by
  let e := ComplexShape.embeddingUpIntGE n
  let α : A ⟶ A ⋙ e.truncGEFunctor D := Functor.whiskerLeft A (e.πTruncGENatTrans D)
  have (I : (NonemptyInterval S)ᵒᵖ) : QuasiIso (α.app I) :=
    have := hA I
    inferInstanceAs (QuasiIso ((A.obj I).πTruncGE n))
  have := quasiIso_hocolimMap α
  -- the value of the truncated diagram is the truncation of the value
  have := isStrictlyGE_hocolim (A ⋙ e.truncGEFunctor D) n fun I ↦
    inferInstanceAs (CochainComplex.IsStrictlyGE ((A.obj I).truncGE n) n)
  exact (HomologicalComplex.isSupported_iff_of_quasiIso (hocolimMap α) _).2 inferInstance

/-- **Acyclic values give an acyclic homotopy colimit.** If every value of an interval
diagram `A` of cochain complexes on a finite partially ordered set is acyclic, so is its homotopy
colimit. This is `isGE_hocolim` with the bound taken above the given degree. -/
theorem acyclic_hocolim (A : IntervalDiagram S (CochainComplex D ℤ))
    (hA : ∀ I, (A.obj I).Acyclic) : (hocolim A).Acyclic := fun i ↦
  have := isGE_hocolim A (i + Nat.card S) fun I ↦
    (CochainComplex.isGE_iff _ _).2 fun j _ ↦ hA I j
  CochainComplex.exactAt_of_isGE _ (i + Nat.card S + 1 - Nat.card S) i (by omega)

end IntervalDiagram

end TauCeti
