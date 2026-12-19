/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram

/-!
# The inclusion of a vertex into the flag total of an interval diagram of K-presheaves

Let `D` be an interval diagram, on a partially ordered set `S`, of K-presheaves of cochain
complexes on `X` (Pardon, Appendix A.7). For a vertex `m : S` and a degree `N`, this file builds
the map of K-presheaves `TopCat.KPresheaf.intervalDiagramTotalVertexι D N m` from the value
`D[m, m]` of `D` on the one-point interval to Tau Ceti's flag total
`TopCat.KPresheaf.intervalDiagramTotal D N`. On a compact set `K`, it projects `D[m, m](K)` onto
the extension of its restriction to the chain degrees `N - •`
(`HomologicalComplex.πStupidTrunc`), and then includes that restriction in the total as the summand
of the one-vertex flag `m` (`TauCeti.IntervalDiagram.vertexι`), read in cochain degrees.

The construction and its proof of naturality are those of Tau Ceti's
`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`, which is the case of the diagram of partial
virtual complexes and its top vertex; here they are stated for any interval diagram and any vertex.

## Main definitions

* `TopCat.KPresheaf.intervalDiagramTotalVertexι`: the inclusion of the value of `D` on the
  one-point interval at `m` into the flag total of `D`.

## Main statements

* `TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap`: the inclusion is
  natural in the diagram, as Tau Ceti's `TauCeti.IntervalDiagram.vertexι_totalMap` is for interval
  diagrams of chain complexes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. **20** (2016), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace ComplexShape TauCeti

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasFiniteCoproducts C] [HasCoproducts.{w'} C] {S : Type w'} [PartialOrder S]
  (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) (N : ℤ) (m : S)

/-- **The inclusion of a vertex into the flag total** of an interval diagram `D` of K-presheaves of
cochain complexes: on a compact set `K`, the projection of `D[m, m](K)` onto the extension of its
restriction to the chain degrees `N - •` (`HomologicalComplex.πStupidTrunc`), followed by the
inclusion of that restriction in the total as the summand of the one-vertex flag `m`
(`TauCeti.IntervalDiagram.vertexι`), extended to cochain degrees. -/
def intervalDiagramTotalVertexι :
    D.obj (op (NonemptyInterval.pure m)) ⟶ intervalDiagramTotal D N where
  app K := ((D.obj (op (NonemptyInterval.pure m))).obj K).πStupidTrunc (embeddingUpIntLE N) ≫
    HomologicalComplex.extendMap (((intervalDiagramRestriction D N).obj K).vertexι m)
      (embeddingUpIntLE N)
  naturality K L h := by
    -- As in Tau Ceti's proof of `TauCeti.ImplicitAtlas.Core.virtualComplexTopι`: `πStupidTrunc` is
    -- natural, `vertexι` is natural in the diagram, and the restriction of `D[m, m]` along `h` is,
    -- definitionally, the component at `[m, m]` of the map of diagrams.
    have hm := congrArg (HomologicalComplex.extendMap · (embeddingUpIntLE N))
      (IntervalDiagram.vertexι_totalMap ((intervalDiagramRestriction D N).map h) m)
    simp only [HomologicalComplex.extendMap_comp] at hm
    -- The goal typechecks only up to unfolding `stupidTrunc` and the diagram, so `rw` and `simp`
    -- cannot rewrite in it; the two naturality squares are pasted by unification instead.
    exact (HomologicalComplex.πStupidTrunc_naturality_assoc _ _ _).symm.trans <|
      (_ ≫= hm.symm).trans (Category.assoc _ _ _).symm

/-- The component at a compact set `K` of the inclusion of the vertex `m` into the flag total. -/
theorem intervalDiagramTotalVertexι_app (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotalVertexι D N m).app K =
      ((D.obj (op (NonemptyInterval.pure m))).obj K).πStupidTrunc (embeddingUpIntLE N) ≫
        HomologicalComplex.extendMap (((intervalDiagramRestriction D N).obj K).vertexι m)
          (embeddingUpIntLE N) :=
  (rfl)

/-- The inclusion of the vertex `m` into the flag total is natural in the diagram: it commutes with
the map of flag totals `TopCat.KPresheaf.intervalDiagramTotalMap` induced by a map of diagrams
`φ : D ⟶ D'` and with the component of `φ` at the one-point interval `[m, m]`. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap
    {D D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (φ : D ⟶ D') :
    intervalDiagramTotalVertexι D N m ≫ intervalDiagramTotalMap N φ =
      φ.app (op (NonemptyInterval.pure m)) ≫ intervalDiagramTotalVertexι D' N m := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, intervalDiagramTotalVertexι_app,
    intervalDiagramTotalVertexι_app, intervalDiagramTotalMap_app]
  have hm := congrArg (HomologicalComplex.extendMap · (embeddingUpIntLE N))
    (IntervalDiagram.vertexι_totalMap ((intervalDiagramRestrictionMap N φ).app K) m)
  simp only [HomologicalComplex.extendMap_comp] at hm
  rw [intervalDiagramRestrictionMap_app_app] at hm
  -- As in the proof of naturality above, the two squares agree with the goal only up to unfolding
  -- `stupidTrunc` and `stupidTruncMap`, so they are pasted by unification.
  exact (Category.assoc _ _ _).trans ((_ ≫= hm).trans
    (HomologicalComplex.πStupidTrunc_naturality_assoc _ _ _))

end TopCat.KPresheaf
