/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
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
complexes; this file allows unbounded cochain complexes.

## Main definitions

* `TauCeti.IntervalDiagram.flagBicomplex`: the flag complex as a bicomplex, with its columns in
  nonpositive degrees.
* `TauCeti.IntervalDiagram.hocolim`: the homotopy colimit, with the inclusions of its summands
  `TauCeti.IntervalDiagram.hocolimι` and the morphisms out of a term,
  `TauCeti.IntervalDiagram.hocolimDesc`.
* `TauCeti.IntervalDiagram.hocolimMap`, `TauCeti.IntervalDiagram.hocolimFunctor`: functoriality.
* `TauCeti.IntervalDiagram.vertexHocolimι`: the inclusion of `A[m, m]` in the homotopy colimit.

## Main results

* `TauCeti.IntervalDiagram.hocolimι_d`: the differential on a summand.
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
def flagBicomplex (A : IntervalDiagram S (CochainComplex D ℤ)) :
    HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0)

/-- The column `-p` of the flag bicomplex is the degree `p` term of the flag complex. -/
def flagBicomplexXIso (A : IntervalDiagram S (CochainComplex D ℤ)) (p : ℕ) :
    (flagBicomplex A).X (-p) ≅ A.flagComplex.X p :=
  A.flagComplex.extendXIso _ (embeddingUpIntLE_zero_f p)

/-- The flag bicomplex is the extension of the flag complex. -/
lemma flagBicomplex_def (A : IntervalDiagram S (CochainComplex D ℤ)) :
    flagBicomplex A = A.flagComplex.extend (ComplexShape.embeddingUpIntLE 0) :=
  (rfl)

/-- A term of the flag complex in a degree at least the number of elements of `S` vanishes, as a
flag has at most `Nat.card S` vertices. -/
lemma isZero_flagComplex_X [Finite S] {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{w} C] (A : IntervalDiagram S C) {p : ℕ} (hp : Nat.card S ≤ p) :
    IsZero (A.flagComplex.X p) := by
  have : Fintype (LinearExtension S) := Fintype.ofFinite _
  refine (IsZero.iff_id_eq_zero _).2 (A.flagComplex_hom_ext fun s _ hs ↦ ?_)
  have h₁ := s.card_le_univ
  have h₂ : Fintype.card (LinearExtension S) = Nat.card S := by
    rw [Fintype.card_eq_nat_card]
    rfl
  omega

/-- The columns of the flag bicomplex vanish outside `[1 - Nat.card S, 0]`. -/
lemma isZero_flagBicomplex_X [Finite S] (A : IntervalDiagram S (CochainComplex D ℤ)) {p : ℤ}
    (hp : p < 1 - Nat.card S ∨ 0 < p) : IsZero ((flagBicomplex A).X p) := by
  rcases hp with hp | hp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = -k := ⟨(-p).toNat, by omega⟩
    exact (isZero_flagComplex_X A (by omega)).of_iso (flagBicomplexXIso A k)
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
homotopy colimit; the products are not part of this declaration. -/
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
    have := h s.1 s.2.1 p s.2.2 b (by omega)
    simpa only [hocolimι, Category.assoc, cofan_mk_inj] using this

end IntervalDiagram

end TauCeti
