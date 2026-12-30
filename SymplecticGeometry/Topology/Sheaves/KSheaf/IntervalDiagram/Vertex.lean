/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram
import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.ExtendTotal

/-!
# The flag total of an interval diagram of K-presheaves: vertices and maps out of it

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
On a compact set, the maps of Tau Ceti's `intervalDiagramRestrictionMap` and
`intervalDiagramTotalMap` induced by a map of diagrams `f` are those of the interval diagrams of
cochain complexes `I ↦ (f.app I).app K`
(`TopCat.KPresheaf.intervalDiagramRestrictionMap_app`,
`TopCat.KPresheaf.intervalDiagramTotalMap_app_eq_extendMap`).

Conversely, for a compact set `K` and a cochain complex `T` that vanishes above degree `N`, a family
of maps `f x : D[x](K) ⟶ T` compatible with the arrows of `D` induces a map
`TopCat.KPresheaf.intervalDiagramTotalDesc D N K f hf` from the value of the flag total on `K` to
`T`. Read in chain degrees, the family is a cocone over the diagram of `K`
(`TopCat.KPresheaf.intervalDiagramRestrictionCocone`), defined as the image under the restriction to
these degrees (`Functor.mapCocone`) of the cocone with point `T` and legs `f x`
(`TopCat.KPresheaf.intervalDiagramCocone`). The map out of the total
(`TauCeti.IntervalDiagram.totalDesc`) is extended to cochain degrees and read in `T` through the
inverse of the isomorphism `HomologicalComplex.πStupidTrunc`. On the summand of a one-vertex flag
the map is the member of the family there
(`TopCat.KPresheaf.intervalDiagramTotalVertexι_app_intervalDiagramTotalDesc`). The construction and
this proof are those of Tau Ceti's `TauCeti.ImplicitAtlas.Core.partialVirtualTraceCocone`,
`TauCeti.ImplicitAtlas.Core.globalTrace` and
`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_app_globalTrace`, which treat the diagram of partial
virtual complexes, the family of traces and the top vertex; here they are stated for any interval
diagram, any target and any vertex. The map vanishes on the summands of the longer flags, as
Tau Ceti's `TauCeti.IntervalDiagram.ιTotal_totalDesc_f_succ` says for interval diagrams of chain
complexes. Written through the cocone with point `T`
(`TopCat.KPresheaf.intervalDiagramTotalDesc_def`), it is a map of the kind whose
naturality in a map of cocones is
`TauCeti.IntervalDiagram.extendMap_totalDesc_comp_inv_πStupidTrunc_naturality`; over the identity
of the diagram this says that it commutes with maps out of `T`, and with the identity of `T` that
it is natural in the diagram and in the compact set.

## Main definitions

* `TopCat.KPresheaf.intervalDiagramCocone`: the cocone with point `T` given by a compatible
  family of maps `f x : D[x](K) ⟶ T`.
* `TopCat.KPresheaf.intervalDiagramTotalVertexι`: the inclusion of the value of `D` on the
  one-point interval at `m` into the flag total of `D`.
* `TopCat.KPresheaf.intervalDiagramTotalDesc`: the map out of the value of the flag total on a
  compact set induced by a compatible family of maps out of the values of `D`.

## Main statements

* `TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap`: the inclusion is
  natural in the diagram, as Tau Ceti's `TauCeti.IntervalDiagram.vertexι_totalMap` is for interval
  diagrams of chain complexes.
* `TopCat.KPresheaf.intervalDiagramTotalVertexι_app_intervalDiagramTotalDesc`: the map induced by
  a compatible family is that family on the summands of the one-vertex flags.
* `TopCat.KPresheaf.ιTotal_extendXIso_inv_intervalDiagramTotalDesc_f`: it is zero on the summands
  of the flags with at least two vertices.
* `TopCat.KPresheaf.intervalDiagramTotalDesc_comp`,
  `TopCat.KPresheaf.intervalDiagramTotalMap_app_intervalDiagramTotalDesc`,
  `TopCat.KPresheaf.intervalDiagramTotal_map_intervalDiagramTotalDesc`: it commutes with maps
  out of the target, with the maps of flag totals induced by maps of diagrams, and with the
  restrictions of the flag total to smaller compact sets.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. **20** (2016), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace ComplexShape TauCeti

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] {S : Type w'}
  [PartialOrder S] (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) (N : ℤ)

/-! ### The cocone of a compatible family of maps -/

section Cocone

variable {D} (K : (Compacts X)ᵒᵖ) {T : CochainComplex C ℤ} (f : ∀ x, (D.obj x).obj K ⟶ T)
  (hf : ∀ ⦃x y⦄ (g : x ⟶ y), (D.map g).app K ≫ f y = f x)

-- The body is exposed so that the point and the legs of its image
-- `intervalDiagramRestrictionCocone` in chain degrees are definitionally `T` and the maps `f x`,
-- restricted to these degrees. The definition is reducible so that instance search sees `T` as its
-- point, and finds the bound `T.IsStrictlyLE N` that is asked of it in
-- `TauCeti.IntervalDiagram.extendMap_totalDesc_comp_inv_πStupidTrunc_naturality`.
/-- The cocone over the diagram `I ↦ D[I](K)` given by a family of maps `f x : D[x](K) ⟶ T`
compatible with the arrows of `D`: its point is `T` and its legs are the maps `f x`. -/
@[expose, reducible]
def intervalDiagramCocone : Cocone (D ⋙ (evaluation _ _).obj K) where
  pt := T
  ι.app := f
  ι.naturality _ _ g := (hf g).trans (Category.comp_id _).symm

-- The body is exposed so that the point and the legs are definitionally the restricted target and
-- maps: the statements of `intervalDiagramRestrictionCocone_pt` and
-- `intervalDiagramRestrictionCocone_ι_app` typecheck only then.
/-- The cocone over the interval diagram `I ↦ D[I](K)` in the chain degrees `N - •` given by a
family of maps `f x : D[x](K) ⟶ T` compatible with the arrows of `D`: the image, under the
restriction to these degrees, of the cocone `intervalDiagramCocone K f hf` with point `T` and legs
the maps `f x`. -/
@[expose]
def intervalDiagramRestrictionCocone : Cocone ((intervalDiagramRestriction D N).obj K) :=
  ((embeddingUpIntLE N).restrictionFunctor C).mapCocone (intervalDiagramCocone K f hf)

/-- The cocone given by a compatible family of maps `f x : D[x](K) ⟶ T` is the image, under the
restriction to the chain degrees `N - •`, of the cocone `intervalDiagramCocone K f hf` with point
`T` and legs the maps `f x`. -/
theorem intervalDiagramRestrictionCocone_def :
    intervalDiagramRestrictionCocone N K f hf =
      ((embeddingUpIntLE N).restrictionFunctor C).mapCocone
        (intervalDiagramCocone K f hf) :=
  (rfl)

/-- The point of the cocone given by a compatible family of maps to `T` is `T` in chain
degrees. -/
@[simp]
theorem intervalDiagramRestrictionCocone_pt :
    (intervalDiagramRestrictionCocone N K f hf).pt = T.restriction (embeddingUpIntLE N) :=
  (rfl)

/-- The leg at an interval `x` of the cocone given by a compatible family of maps is the member
`f x` of the family in chain degrees. -/
-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x` and on `𝟙 _ ≫ x = x`, for the left side `x`,
-- which it proves while this lemma is untagged.
-- Stated in the type of the right side, which is that of the left side only up to unfolding, so
-- that `simp only` with this lemma proves its statement. A goal stated in the type of the left
-- side is left at `b = b` after the rewrite, since `simp` closes that only in the type of `b`;
-- `rw` closes it.
theorem intervalDiagramRestrictionCocone_ι_app (x : (NonemptyInterval S)ᵒᵖ) :
    Eq (α := ((D.obj x).obj K).restriction (embeddingUpIntLE N) ⟶
        T.restriction (embeddingUpIntLE N))
      ((intervalDiagramRestrictionCocone N K f hf).ι.app x)
      (HomologicalComplex.restrictionMap (f x) (embeddingUpIntLE N)) :=
  (rfl)

end Cocone

/-- On a compact set `K`, a map of interval diagrams of K-presheaves read in the chain degrees
`N - •` is the map `I ↦ (f.app I).app K` of interval diagrams of cochain complexes, followed by
the restriction to these degrees. -/
lemma intervalDiagramRestrictionMap_app
    {D₁ D₂ : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (f : D₁ ⟶ D₂)
    (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramRestrictionMap N f).app K =
      Functor.whiskerRight (Functor.whiskerRight f ((evaluation _ _).obj K))
        ((embeddingUpIntLE N).restrictionFunctor C) := by
  refine NatTrans.ext <| funext fun I ↦ ?_
  -- Both sides are by definition the restriction of `(f.app I).app K` to the chain degrees.
  exact intervalDiagramRestrictionMap_app_app N f K I

variable [HasZeroObject C] [HasFiniteCoproducts C] [HasCoproducts.{w'} C] (m : S)

/-! ### The inclusion of a vertex -/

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

/-- On a compact set `K`, the map of flag totals induced by `f` is the extended map of flag totals
of the map `I ↦ (f.app I).app K` of interval diagrams of cochain complexes. -/
lemma intervalDiagramTotalMap_app_eq_extendMap
    {D₁ D₂ : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (f : D₁ ⟶ D₂)
    (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotalMap N f).app K =
      HomologicalComplex.extendMap (IntervalDiagram.totalMap (Functor.whiskerRight
        (Functor.whiskerRight f ((evaluation _ _).obj K))
          ((embeddingUpIntLE N).restrictionFunctor C))) (embeddingUpIntLE N) := by
  rw [intervalDiagramTotalMap_app, intervalDiagramRestrictionMap_app]
  -- The two sides differ only in the source and target of the map of interval diagrams, written
  -- as `(intervalDiagramRestriction D₁ N).obj K` on the left and as
  -- `(D₁ ⋙ (evaluation _ _).obj K) ⋙ restrictionFunctor` on the right, which it is by definition.
  rfl

/-! ### Maps out of the flag total -/

section Desc

variable {D N} (K : (Compacts X)ᵒᵖ) {T : CochainComplex C ℤ} (f : ∀ x, (D.obj x).obj K ⟶ T)
  (hf : ∀ ⦃x y⦄ (g : x ⟶ y), (D.map g).app K ≫ f y = f x)

variable (D N) [T.IsStrictlyLE N]

/-- **The map out of the flag total** induced by a compatible family of maps: for a compact set `K`
and a cochain complex `T` concentrated in the degrees `≤ N`, the map from the value on `K` of the
flag total of `D` to `T` induced by maps `f x : D[x](K) ⟶ T` that are compatible with the arrows of
`D`. It is the map out of the total (`TauCeti.IntervalDiagram.totalDesc`) of the cocone that the
family gives in chain degrees (`intervalDiagramRestrictionCocone`), extended to cochain degrees and
read in `T` through the inverse of the isomorphism `HomologicalComplex.πStupidTrunc`. It is `f x`
on the summand of a one-vertex flag (`intervalDiagramTotalVertexι_app_intervalDiagramTotalDesc`)
and zero on the summands of the longer flags
(`ιTotal_extendXIso_inv_intervalDiagramTotalDesc_f`). -/
def intervalDiagramTotalDesc : (intervalDiagramTotal D N).obj K ⟶ T :=
  HomologicalComplex.extendMap
      (IntervalDiagram.totalDesc (intervalDiagramRestrictionCocone N K f hf))
      (embeddingUpIntLE N) ≫
    (asIso (T.πStupidTrunc (embeddingUpIntLE N))).inv

/-- The map out of the flag total induced by a compatible family of maps `f x : D[x](K) ⟶ T` is the
map that Tau Ceti's `TauCeti.IntervalDiagram.totalDesc` gives for the image, under the restriction
to the chain degrees `N - •`, of the cocone `intervalDiagramCocone K f hf` with point `T` and legs
`f x`, extended to cochain degrees and read in `T` through the inverse of `πStupidTrunc`. -/
theorem intervalDiagramTotalDesc_def :
    intervalDiagramTotalDesc D N K f hf =
      HomologicalComplex.extendMap
          (IntervalDiagram.totalDesc (((embeddingUpIntLE N).restrictionFunctor C).mapCocone
            (intervalDiagramCocone K f hf)))
          (embeddingUpIntLE N) ≫
        inv (T.πStupidTrunc (embeddingUpIntLE N)) :=
  -- The cocone of the family is by definition this image (`intervalDiagramRestrictionCocone_def`),
  -- and `(asIso f).inv` is `inv f`.
  (rfl)

/-- On the value `D[m, m](K)` of a one-point interval, included in the flag total as the summand
of the one-vertex flag `m`, the map out of the flag total induced by a compatible family of maps
is the member `f [m, m]` of the family. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalVertexι_app_intervalDiagramTotalDesc :
    (intervalDiagramTotalVertexι D N m).app K ≫ intervalDiagramTotalDesc D N K f hf =
      f (op (NonemptyInterval.pure m)) := by
  rw [intervalDiagramTotalVertexι_app, intervalDiagramTotalDesc_def]
  -- On the summand of `m` the map out of the total is the leg of the cocone, the restricted map.
  have h := congrArg (HomologicalComplex.extendMap · (embeddingUpIntLE N))
    (IntervalDiagram.vertexι_totalDesc (intervalDiagramRestrictionCocone N K f hf) m)
  simp only [HomologicalComplex.extendMap_comp] at h
  -- `πStupidTrunc` is natural, so the extended restricted map is the map read in `T`.
  have hN := HomologicalComplex.πStupidTrunc_naturality (f (op (NonemptyInterval.pure m)))
    (embeddingUpIntLE N)
  have hT := (asIso (T.πStupidTrunc (embeddingUpIntLE N))).hom_inv_id
  -- The intermediate complexes agree only up to unfolding the truncations and the diagram, so
  -- `rw` cannot reassociate; the two squares are pasted by unification instead.
  exact (Category.assoc _ _ _).trans ((_ ≫= ((Category.assoc _ _ _).symm.trans (h =≫ _))).trans
    ((Category.assoc _ _ _).symm.trans ((hN =≫ _).trans ((Category.assoc _ _ _).trans
      ((_ ≫= hT).trans (Category.comp_id _))))))

/-- Composing the map out of the flag total induced by a compatible family of maps to `T` with a
map `u : T ⟶ T'` gives the map induced by the family composed with `u`. -/
@[reassoc]
theorem intervalDiagramTotalDesc_comp {T' : CochainComplex C ℤ} [T'.IsStrictlyLE N]
    (u : T ⟶ T') :
    intervalDiagramTotalDesc D N K f hf ≫ u =
      intervalDiagramTotalDesc D N K (fun x ↦ f x ≫ u)
        (fun x y g ↦ by rw [← Category.assoc, hf g]) := by
  -- The naturality of the induced maps in a map of cocones, over the identity of the diagram.
  have key := IntervalDiagram.extendMap_totalDesc_comp_inv_πStupidTrunc_naturality (N := N)
    (intervalDiagramCocone K f hf) (𝟙 _)
    (intervalDiagramCocone K (fun x ↦ f x ≫ u) (fun x y g ↦ by rw [← Category.assoc, hf g])) u
    fun _ ↦ (Category.id_comp _).symm
  rw [Functor.whiskerRight_id', IntervalDiagram.totalMap_id, HomologicalComplex.extendMap_id,
    Category.id_comp] at key
  rw [intervalDiagramTotalDesc_def, intervalDiagramTotalDesc_def]
  -- The source of the induced maps is the flag total only up to unfolding it, so `rw` cannot
  -- reassociate the goal.
  exact (Category.assoc _ _ _).trans key

/-- The map out of the flag total of `D` induced by a compatible family of maps, precomposed with
the map of flag totals induced by a map of diagrams `φ : D' ⟶ D`, is the map out of the flag total
of `D'` induced by the family precomposed with the components of `φ`. -/
@[reassoc]
theorem intervalDiagramTotalMap_app_intervalDiagramTotalDesc
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (φ : D' ⟶ D) :
    (intervalDiagramTotalMap N φ).app K ≫ intervalDiagramTotalDesc D N K f hf =
      intervalDiagramTotalDesc D' N K (fun x ↦ (φ.app x).app K ≫ f x)
        (fun x y g ↦ by
          rw [← Category.assoc, ← NatTrans.comp_app, φ.naturality, NatTrans.comp_app,
            Category.assoc, hf g]) := by
  rw [← Category.comp_id (intervalDiagramTotalDesc D' N K _ _),
    intervalDiagramTotalDesc_def, intervalDiagramTotalDesc_def,
    intervalDiagramTotalMap_app_eq_extendMap]
  -- The naturality of the induced maps in a map of cocones, with the identity of `T`; its source
  -- cocone is read off the goal. As above, `rw` cannot reassociate the goal.
  exact Eq.symm ((Category.assoc _ _ _).trans
    (IntervalDiagram.extendMap_totalDesc_comp_inv_πStupidTrunc_naturality (N := N)
      (intervalDiagramCocone K _ _)
      (Functor.whiskerRight φ ((evaluation _ _).obj K)) (intervalDiagramCocone K f hf) (𝟙 T)
      fun _ ↦ Category.comp_id _))

/-- The map out of the flag total induced by a compatible family of maps out of the values of `D`
on `K` is natural in the compact set: precomposed with the restriction of the flag total along
`h : K' ⟶ K`, it is the map out of the value on `K'` induced by the family precomposed with the
restrictions `(D.obj x).map h`. -/
@[reassoc]
theorem intervalDiagramTotal_map_intervalDiagramTotalDesc {K' : (Compacts X)ᵒᵖ} (h : K' ⟶ K) :
    (intervalDiagramTotal D N).map h ≫ intervalDiagramTotalDesc D N K f hf =
      intervalDiagramTotalDesc D N K' (fun x ↦ (D.obj x).map h ≫ f x)
        (fun x y g ↦ by rw [← Category.assoc, ← (D.map g).naturality, Category.assoc, hf g]) := by
  rw [← Category.comp_id (intervalDiagramTotalDesc D N K' _ _),
    intervalDiagramTotalDesc_def, intervalDiagramTotalDesc_def,
    intervalDiagramTotal_map]
  -- The naturality of the induced maps in a map of cocones, along the restrictions of the values of
  -- `D` and with the identity of `T`. The restriction of the diagram of `K'` to that of `K` is, by
  -- definition, that map of diagrams in chain degrees, and `rw` cannot reassociate the goal, so the
  -- lemma is matched with the goal by unification.
  exact Eq.symm ((Category.assoc _ _ _).trans
    (IntervalDiagram.extendMap_totalDesc_comp_inv_πStupidTrunc_naturality (N := N)
      (intervalDiagramCocone K' _ _) (Functor.whiskerLeft D ((evaluation _ _).map h))
      (intervalDiagramCocone K f hf) (𝟙 T) fun _ ↦ Category.comp_id _))

/-- The map out of the flag total induced by a compatible family of maps vanishes on the summands
of the flags with at least two vertices: on the column `p + 1` of the flag complex of the diagram
of `K`, included in the total in chain degree `n` and read in the cochain degree `i = N - n`. -/
@[simp]
theorem ιTotal_extendXIso_inv_intervalDiagramTotalDesc_f (p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p + 1, q) = n) {i : ℤ} (hi : (embeddingUpIntLE N).f n = i) :
    HomologicalComplex₂.ιTotal ((intervalDiagramRestriction D N).obj K).flagComplex
        (ComplexShape.down ℕ) (p + 1) q n h ≫
      (HomologicalComplex.extendXIso ((intervalDiagramRestriction D N).obj K).total
        (embeddingUpIntLE N) hi).inv ≫
        (intervalDiagramTotalDesc D N K f hf).f i = 0 := by
  -- The definition is unfolded, and not rewritten by `intervalDiagramTotalDesc_def`, so that the
  -- diagram of the total stays `(intervalDiagramRestriction D N).obj K`, as in the statement.
  rw [intervalDiagramTotalDesc]
  -- The target of the extended map out of the total is `T` in chain degrees, extended, which is
  -- the source of the inverse of `πStupidTrunc` only up to unfolding, so `rw` cannot split the
  -- component of the composite.
  refine (congrArg (_ ≫ _ ≫ ·) (HomologicalComplex.comp_f _ _ i)).trans ?_
  rw [HomologicalComplex.extendMap_f _ _ hi]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, IntervalDiagram.ιTotal_totalDesc_f_succ_assoc, zero_comp]

/-- `TopCat.KPresheaf.ιTotal_extendXIso_inv_intervalDiagramTotalDesc_f` followed by a further
morphism `h'`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `_ ≫ (_ ≫ _) ≫ h`.
@[simp]
theorem ιTotal_extendXIso_inv_intervalDiagramTotalDesc_f_assoc (p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p + 1, q) = n) {i : ℤ} (hi : (embeddingUpIntLE N).f n = i) {Z : C} (h' : T.X i ⟶ Z) :
    HomologicalComplex₂.ιTotal ((intervalDiagramRestriction D N).obj K).flagComplex
        (ComplexShape.down ℕ) (p + 1) q n h ≫
      (HomologicalComplex.extendXIso ((intervalDiagramRestriction D N).obj K).total
        (embeddingUpIntLE N) hi).inv ≫
        (intervalDiagramTotalDesc D N K f hf).f i ≫ h' = 0 :=
  (whisker_eq _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (ιTotal_extendXIso_inv_intervalDiagramTotalDesc_f D N K f hf p q n h hi) h').trans
      zero_comp

end Desc

end TopCat.KPresheaf
