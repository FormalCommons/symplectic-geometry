/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.HocolimSingle
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.OrderComplex

/-!
# The homotopy colimit of a constant interval diagram

Let `S` be a finite partially ordered set, `R` a commutative ring and `G` an `R`-module. The
homotopy colimit `TauCeti.IntervalDiagram.hocolim` of the constant interval diagram on `S` whose
value is `G`, as a cochain complex concentrated in degree `0`, is isomorphic to the simplicial
chain complex, with coefficients in `G`, of the nerve of `S`, with the `p`-chains in cohomological
degree `-p` (`TauCeti.IntervalDiagram.hocolimConstIso`).

The nerve is the order complex `TauCeti.IntervalDiagram.flagOrderComplex S`, and its chains with
coefficients in `G` are Tau Ceti's ordered simplicial chain complex
`TauCeti.orderedSimplicialChainComplex` with coefficients in `R`, tensored with `G` in each degree.
The isomorphism is the composite of three:

* the constant diagram with value `G` placed in degree `0` is the constant diagram with value `G`
  followed by `HomologicalComplex.single` (`CategoryTheory.Functor.constComp`);
* the homotopy colimit of a diagram placed in degree `0` is its flag complex placed in the degrees
  `-p` (`TauCeti.IntervalDiagram.hocolimSingleIso`);
* the flag complex of the constant diagram with value `G` is the ordered simplicial chain complex
  of `flagOrderComplex S` tensored with `G` (`TauCeti.IntervalDiagram.constFlagComplexIso`).

No sign enters: on the summand of a flag with `p + 1` vertices the differential of the homotopy
colimit is the alternating sum of the deletions of a vertex, plus `(-1) ^ p` times the differential
of the value, which is zero here.

## Main definitions

* `TauCeti.IntervalDiagram.hocolimConstIso`: the homotopy colimit of the constant diagram with
  value `G` is the ordered simplicial chain complex of the order complex of `S` with coefficients
  in `G`, placed in nonpositive degrees.

## Main results

* `TauCeti.IntervalDiagram.hocolimι_hocolimConstIso_hom_f`: on the summand of a flag `s` with
  `p + 1` vertices, the isomorphism sends `g` to the chain `c ⊗ₜ g` on the cell `c` with vertex
  set `s`.
* `TauCeti.IntervalDiagram.flagCell_extendXIso_inv_hocolimConstIso_inv_f`: the inverse sends that
  chain back to `g` on the summand of `s`.
* `TauCeti.IntervalDiagram.hocolimConstIso_hom_naturality`: the isomorphism is natural in `G`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Finset

universe u

namespace TauCeti

namespace IntervalDiagram

variable (S : Type u) [PartialOrder S] [Finite S] (R : Type u) [CommRing R] (G : ModuleCat.{u} R)

/-- **The homotopy colimit of a constant interval diagram.** For a finite partially ordered set
`S` and an `R`-module `G`, the homotopy colimit of the constant interval diagram on `S` whose value
is `G`, placed in degree `0`, is isomorphic to the simplicial chain complex of the nerve of `S`,
with coefficients in `G` and with the `p`-chains in degree `-p`: Tau Ceti's ordered simplicial
chain complex of the order complex `flagOrderComplex S`, tensored with `G` in each degree and
extended along `ComplexShape.embeddingUpIntLE 0`. On the summand of a flag `s` with `p + 1`
vertices it sends `g` to the chain `c ⊗ₜ g` on the cell `c` with vertex set `s`
(`IntervalDiagram.hocolimι_hocolimConstIso_hom_f`), with no sign, and it is natural in `G`
(`IntervalDiagram.hocolimConstIso_hom_naturality`).

Milestone: *Homotopy colimit over a finite partially ordered set* (`9J86N`, `6DBAK@1`), the
homotopy colimit of a constant diagram. -/
def hocolimConstIso :
    hocolim ((Functor.const (NonemptyInterval S)ᵒᵖ).obj
        ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj G)) ≅
      (((tensorRight G).mapHomologicalComplex _).obj
        (orderedSimplicialChainComplex (flagOrderComplex S) R)).extend
          (ComplexShape.embeddingUpIntLE 0) :=
  (hocolimFunctor S _).mapIso (Functor.constComp _ G _).symm ≪≫ hocolimSingleIso _ ≪≫
    ((ComplexShape.embeddingUpIntLE 0).extendFunctor _).mapIso (constFlagComplexIso S R G)

-- `simp` does not rewrite the composite with `Iso.trans_hom`, since the source of
-- `hocolimSingleIso` is `hocolim` and not `(hocolimFunctor S _).obj`; so `rfl` unfolds `Iso.trans`
-- and `Functor.mapIso`, once `hocolimMap` is written as `(hocolimFunctor S _).map`.
lemma hocolimConstIso_hom :
    (hocolimConstIso S R G).hom =
      hocolimMap (Functor.constComp _ G _).inv ≫ (hocolimSingleIso _).hom ≫
        HomologicalComplex.extendMap (constFlagComplexIso S R G).hom
          (ComplexShape.embeddingUpIntLE 0) := by
  rw [← hocolimFunctor_map]
  rfl

lemma hocolimConstIso_inv :
    (hocolimConstIso S R G).inv =
      HomologicalComplex.extendMap (constFlagComplexIso S R G).inv
          (ComplexShape.embeddingUpIntLE 0) ≫ (hocolimSingleIso _).inv ≫
        hocolimMap (Functor.constComp _ G _).hom := by
  rw [← hocolimFunctor_map]
  rfl

variable {S R G}

/-- On the summand of a flag `s` with `p + 1` vertices, in degree `n = -p`, the isomorphism
`hocolimConstIso` sends `g` to the chain `c ⊗ₜ g` on the cell `c` with vertex set `s`, up to the
identifications of the degree `0` term of `HomologicalComplex.single`, of the degree `p` term of
the ordered chains tensored with `G`, and of the degree `n` term of the extension. -/
@[reassoc (attr := simp)]
lemma hocolimι_hocolimConstIso_hom_f {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ}
    (hp : #s = p + 1) (n : ℤ) (h : n + p = 0) :
    hocolimι _ hs hp n 0 h ≫ (hocolimConstIso S R G).hom.f n =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
        ModuleCat.ofHom (TensorProduct.mk R _ G (Finsupp.single (flagCell hs hp) (1 : R))) ≫
          (tensorOrderedChainXIso S R G p).hom ≫
            (HomologicalComplex.extendXIso _ _ (show (ComplexShape.embeddingUpIntLE 0).f p = n by
              simp; omega)).inv := by
  have hn : (ComplexShape.embeddingUpIntLE 0).f p = n := by simp; omega
  simp [hocolimConstIso_hom, hocolimι_hocolimMap_assoc, HomologicalComplex.extendMap_f _ _ hn]

/-- On the summand of a flag `s` with `p + 1` vertices, in degree `n = -p`, the inverse of
`hocolimConstIso` sends the chain `c ⊗ₜ g` on the cell `c` with vertex set `s` to `g`, up to the
same identifications as in `hocolimι_hocolimConstIso_hom_f`. -/
@[reassoc (attr := simp)]
lemma flagCell_extendXIso_inv_hocolimConstIso_inv_f {s : Finset (LinearExtension S)}
    (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (n : ℤ)
    (hn : (ComplexShape.embeddingUpIntLE 0).f p = n) :
    ModuleCat.ofHom (TensorProduct.mk R _ G (Finsupp.single (flagCell hs hp) (1 : R))) ≫
      (tensorOrderedChainXIso S R G p).hom ≫ (HomologicalComplex.extendXIso _ _ hn).inv ≫
        (hocolimConstIso S R G).inv.f n =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫
        hocolimι ((Functor.const (NonemptyInterval S)ᵒᵖ).obj
          ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj G))
          hs hp n 0 (by simp at hn; omega) := by
  rw [← cancel_mono ((hocolimConstIso S R G).hom.f n)]
  simp only [Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, Category.comp_id]
  rw [hocolimι_hocolimConstIso_hom_f _ _ _ (by simp at hn; omega)]
  simp

/-- The isomorphism `hocolimConstIso` is natural in the module of coefficients `G`. -/
@[reassoc]
lemma hocolimConstIso_hom_naturality {G G' : ModuleCat.{u} R} (f : G ⟶ G') :
    hocolimMap ((Functor.const (NonemptyInterval S)ᵒᵖ).map
        ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map f)) ≫
        (hocolimConstIso S R G').hom =
      (hocolimConstIso S R G).hom ≫
        HomologicalComplex.extendMap
          ((NatTrans.mapHomologicalComplex ((tensoringRight _).map f) _).app
            (orderedSimplicialChainComplex (flagOrderComplex S) R))
          (ComplexShape.embeddingUpIntLE 0) := by
  have h : (Functor.const (NonemptyInterval S)ᵒᵖ).map
        ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map f) ≫
        (Functor.constComp _ G' _).inv =
      (Functor.constComp _ G _).inv ≫ Functor.whiskerRight ((Functor.const _).map f) _ := by
    ext
    simp
  rw [hocolimConstIso_hom, hocolimConstIso_hom, reassoc_of% (hocolimMap_comp _ _).symm, h,
    hocolimMap_comp, Category.assoc, Category.assoc, hocolimSingleIso_hom_naturality_assoc,
    ← HomologicalComplex.extendMap_comp, constFlagComplexIso_hom_naturality,
    HomologicalComplex.extendMap_comp, Category.assoc]

end IntervalDiagram

end TauCeti
