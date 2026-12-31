/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Moduli
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.PointToward
public import SymplecticGeometry.Data.Set.Function
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.ComponentMatrix
import SymplecticGeometry.Data.Fin.Tuple.Injective

/-!
# Cross ratios of a tree of spheres

The cross ratio `TreeCurve.crossRatios C q` of a quadruple `q` of distinct labels of a tree of
spheres `C` is the extended cross ratio `OnePoint.crossRatioExtend` of the projections of the
four marks onto the component `TreeCurve.crossRatioComponent C q`, the median
`C.median (Fin.Embedding.init q)` of the first three labels. It is the only component on which
the projections of these three are pairwise distinct (`TreeCurve.eq_crossRatioComponent_iff`). There
`crossRatioExtend` is the cross ratio when the four projections are distinct, and the limit
`OnePoint.crossRatioOfPair` when the fourth falls on one of the others.

The value does not depend on the component, as long as at least three of the projections onto it
are distinct. For two components `v ≠ w`, let `e` be the branch out of `v` towards `w` and `f` the
branch out of `w` towards `v`. Every mark projects onto `v` at the flag point of `e` or onto `w`
at the flag point of `f` (`TreeCurve.pointToward_eq_flagPoint_or`). Where no three projections
coincide on `v` nor on `w`, this gives the equality by
`OnePoint.crossRatioExtend_eq_of_forall_or`
(`TreeCurve.crossRatioExtend_pointToward_eq`). On the curve of a configuration, the cross ratios
are those of the configuration.

A quadruple of labels of one tree of spheres has the same cross ratio as a quadruple of labels of
another as soon as there is a map of components along which the projections of their marks agree
up to an element of `PGL(2, ℂ)` on each component: compute both cross ratios on corresponding
components. The two quadruples need not come from an embedding of labels: forgetting marks,
contracting a tail, isomorphisms and clutching all follow from this one comparison.

An isomorphism of trees of spheres acts on each component by a biholomorphism of the sphere,
which carries the projections of the marks onto the component to their projections onto its image
(`TreeCurve.Iso.pointToward_vertexEquiv`). Every biholomorphism of the sphere is a Möbius
transformation (`Diffeomorph.exists_coe_eq_smul`); `NodalGluing.Iso.componentMatrix f.toIso v`
chooses a matrix for an isomorphism `f` on the component `v`, so isomorphic trees of spheres have
the same cross ratios by the previous paragraph.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioComponent`: the component on which the cross
  ratio of a quadruple is computed.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios`: the cross ratios of a tree of spheres.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eq_crossRatioComponent_iff`: the component on which
  the cross ratio of `q` is computed is the only one onto which the projections of the marks of
  `q 0`, `q 1`, `q 2` are pairwise distinct.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioExtend_pointToward_eq`: the extended cross
  ratios of the projections onto two components on which no three projections coincide agree.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_crossRatioExtend`: the cross ratios
  can be computed on any component on which no three of the four projections coincide.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_zero_of_pointToward_eq`: the cross
  ratio is `0` when, on some component, the marks of `q 1` and `q 2` project to one point and
  those of `q 0` and `q 3` elsewhere.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_ofConfig`: the cross ratios of the curve
  of a configuration are those of the configuration.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_of_pointToward_eq_smul`: a quadruple
  of labels of one tree of spheres and a quadruple of labels of another have the same cross ratio
  when their projections agree up to Möbius transformations along a map of components.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_of_pointToward_eq`: the same when the
  projections agree; each step of forgetting marks keeps the cross ratios by this lemma.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_of_iso`: isomorphic trees of spheres
  have the same cross ratios.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u

variable {L : Type u} (C : TreeCurve L)

/-! ### Cross ratios -/

section CrossRatios

/-- **The component on which the cross ratio of a quadruple is computed**: the median
`C.median` of the first three labels `q 0`, `q 1`, `q 2`, the only component onto which the
projections of their marks are pairwise distinct (`eq_crossRatioComponent_iff`). -/
def crossRatioComponent (q : Fin 4 ↪ L) : C.V :=
  C.median (Fin.Embedding.init q)

/-- The component on which the cross ratio of a quadruple is computed is the median of its first
three labels. -/
theorem crossRatioComponent_def (q : Fin 4 ↪ L) :
    C.crossRatioComponent q = C.median (Fin.Embedding.init q) :=
  (rfl)

/-- **`crossRatioComponent C q` is the only component seen by `q 0`, `q 1`, `q 2`.** A
component is `crossRatioComponent C q` exactly when the projections of the marks of `q 0`,
`q 1`, `q 2` onto it are pairwise distinct. -/
theorem eq_crossRatioComponent_iff {q : Fin 4 ↪ L} {v : C.V} :
    v = C.crossRatioComponent q ↔ C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2) := by
  rw [crossRatioComponent_def, eq_median_iff, Fin.injective_three_iff]
  simp only [Fin.Embedding.init_apply, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc]

/-- The projections of the marks of `q 0`, `q 1`, `q 2` onto `crossRatioComponent C q` are
pairwise distinct. -/
theorem pairwise_ne_pointToward_crossRatioComponent (q : Fin 4 ↪ L) :
    C.pointToward (C.crossRatioComponent q) (q 0) ≠
        C.pointToward (C.crossRatioComponent q) (q 1) ∧
      C.pointToward (C.crossRatioComponent q) (q 0) ≠
        C.pointToward (C.crossRatioComponent q) (q 2) ∧
      C.pointToward (C.crossRatioComponent q) (q 1) ≠
        C.pointToward (C.crossRatioComponent q) (q 2) :=
  C.eq_crossRatioComponent_iff.1 rfl

/-- **The cross ratios of a tree of spheres.** For a quadruple `q` of distinct labels, the
extended cross ratio `OnePoint.crossRatioExtend` of the projections of the marks of `q 0`, …,
`q 3` onto the component `C.crossRatioComponent q` seen by `q 0`, `q 1`, `q 2`, on which
their projections are pairwise distinct. The value is the same on every component on which no
three of the projections coincide (`crossRatios_eq_crossRatioExtend`). -/
def crossRatios (q : Fin 4 ↪ L) : OnePoint ℂ :=
  OnePoint.crossRatioExtend fun k ↦ C.pointToward (C.crossRatioComponent q) (q k)

/-- The definition of the cross ratios of a tree of spheres. -/
theorem crossRatios_def (q : Fin 4 ↪ L) : C.crossRatios q =
    OnePoint.crossRatioExtend fun k ↦ C.pointToward (C.crossRatioComponent q) (q k) :=
  (rfl)

variable {C}

/-- **The cross ratio does not depend on the component.** If no three of the projections of the
marks of a quadruple `q` onto `v` coincide, and no three of those onto `w`, the extended cross
ratios of the two quadruples of projections agree. -/
theorem crossRatioExtend_pointToward_eq {q : Fin 4 → L} {v w : C.V}
    (hv : Function.NoThreeCoincide fun m ↦ C.pointToward v (q m))
    (hw : Function.NoThreeCoincide fun m ↦ C.pointToward w (q m)) :
    OnePoint.crossRatioExtend (fun m ↦ C.pointToward v (q m)) =
      OnePoint.crossRatioExtend (fun m ↦ C.pointToward w (q m)) := by
  obtain rfl | hvw := eq_or_ne v w
  · rfl
  -- The branches out of `v` towards `w` and out of `w` towards `v`.
  obtain ⟨e, hes, he⟩ := exists_crosses_of_ne hvw
  obtain ⟨f, hfs, hf⟩ := exists_crosses_of_ne hvw.symm
  exact OnePoint.crossRatioExtend_eq_of_forall_or
    (fun m ↦ pointToward_eq_flagPoint_or he hes hf hfs (q m)) hv hw

/-- **The cross ratios of a tree of spheres on any component.** On a component `v` onto which no
three of the projections of the marks of `q 0`, …, `q 3` coincide, `C.crossRatios q` is the
extended cross ratio of these projections. The projections may coincide in two pairs; a component
onto which they are injective away from one position is one such (`Set.InjOn.noThreeCoincide`).
-/
theorem crossRatios_eq_crossRatioExtend {q : Fin 4 ↪ L} {v : C.V}
    (hv : Function.NoThreeCoincide fun m ↦ C.pointToward v (q m)) :
    C.crossRatios q = OnePoint.crossRatioExtend fun m ↦ C.pointToward v (q m) := by
  rw [crossRatios_def]
  have hc : InjOn (fun m ↦ C.pointToward (C.crossRatioComponent q) (q m)) {3}ᶜ :=
    Fin.injOn_compl_singleton_three_iff.2 (C.pairwise_ne_pointToward_crossRatioComponent q)
  exact crossRatioExtend_pointToward_eq hc.noThreeCoincide hv

/-- On a component `v` onto which the projections of the marks of `q 0`, `q 1`, `q 2` are
pairwise distinct, `C.crossRatios q` is the cross ratio of the four projections. -/
theorem crossRatios_eq_crossRatio {q : Fin 4 ↪ L} {v : C.V}
    (h01 : C.pointToward v (q 0) ≠ C.pointToward v (q 1))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h12 : C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = OnePoint.crossRatio (C.pointToward v (q 0)) (C.pointToward v (q 1))
      (C.pointToward v (q 2)) (C.pointToward v (q 3)) := by
  have hv : InjOn (fun m ↦ C.pointToward v (q m)) {3}ᶜ :=
    Fin.injOn_compl_singleton_three_iff.2 ⟨h01, h02, h12⟩
  rw [crossRatios_eq_crossRatioExtend hv.noThreeCoincide,
    OnePoint.crossRatioExtend_of_pairwise_ne h01 h02 h12]

/-- Where the cross ratio of the tree at a quadruple `q` is finite, the projections of the marks
of `q 0` and `q 1`, and those of `q 2` and `q 3`, onto `crossRatioComponent C q` are distinct. -/
theorem pointToward_crossRatioComponent_ne_of_crossRatios_ne {q : Fin 4 ↪ L}
    (hq : C.crossRatios q ≠ OnePoint.infty) :
    C.pointToward (C.crossRatioComponent q) (q 0) ≠
        C.pointToward (C.crossRatioComponent q) (q 1) ∧
      C.pointToward (C.crossRatioComponent q) (q 2) ≠
        C.pointToward (C.crossRatioComponent q) (q 3) := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_crossRatioComponent q
  refine ⟨h01, fun h ↦ hq ?_⟩
  rw [crossRatios_eq_crossRatio h01 h02 h12, OnePoint.crossRatio_eq_infty_iff, h]
  exact Or.inr rfl

/-- **The cross ratio is `0` where the middle two marks meet and the outer two do not.** If on
some component `v` the marks of `q 1` and `q 2` project to one point, and those of `q 0` and `q 3`
project elsewhere, then `C.crossRatios q = 0`. -/
theorem crossRatios_eq_zero_of_pointToward_eq {q : Fin 4 ↪ L} {v : C.V}
    (h12 : C.pointToward v (q 1) = C.pointToward v (q 2))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h32 : C.pointToward v (q 3) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = ((0 : ℂ) : OnePoint ℂ) := by
  -- No three of the four projections coincide.
  have h3 : Function.NoThreeCoincide fun m ↦ C.pointToward v (q m) := by
    rw [Function.noThreeCoincide_iff]
    intro a b c hab hac hbc hxab
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [eq_comm]
  rw [crossRatios_eq_crossRatioExtend h3,
    OnePoint.crossRatioExtend_eq_crossRatioOfPair (i := 1) (j := 2) (by decide) h12 h3,
    OnePoint.crossRatioOfPair_one_two]

/-- **The cross ratios of the curve of a configuration** are the cross ratios of the
configuration. -/
@[simp]
theorem crossRatios_ofConfig (p : L ↪ OnePoint ℂ) :
    (ofConfig p).crossRatios = StableCurve.crossRatios p := by
  ext q
  rw [crossRatios_eq_crossRatio (v := default) (by simp) (by simp) (by simp),
    StableCurve.crossRatios_apply]
  simp

end CrossRatios

/-! ### Comparing cross ratios through the projections -/

section CompareCrossRatios

universe v

variable {L' : Type v}

open scoped MatrixGroups

/-- **Cross ratios are unchanged where the projections agree up to Möbius transformations.** Let
`C'` be a tree of spheres with labels `L'`, `q` a quadruple of labels of `C'` and `q'` one of
labels of `C`, `f` a map from the components of `C` to those of `C'`, and `g` an element of
`PGL(2, ℂ)` for each component of `C`, such that for each component `v` of `C` and each position
`k`, the projection of the mark of `q k` onto `f v` in `C'` is the image under `g v` of the
projection of the mark of `q' k` onto `v` in `C`. Then the cross ratio of `q` in `C'` is the cross
ratio of `q'` in `C`.

Typically `q'` is the image of `q` under a map of labels `L' → L`, which then need only be
injective on the labels of `q`. -/
theorem crossRatios_eq_of_pointToward_eq_smul {C' : TreeCurve L'} (f : C.V → C'.V)
    (g : C.V → PGL(2, ℂ)) {q : Fin 4 ↪ L'} {q' : Fin 4 ↪ L}
    (h : ∀ v k, C'.pointToward (f v) (q k) = g v • C.pointToward v (q' k)) :
    C'.crossRatios q = C.crossRatios q' := by
  have hv : InjOn (fun m ↦ C.pointToward (C.crossRatioComponent q') (q' m)) {3}ᶜ :=
    Fin.injOn_compl_singleton_three_iff.2 (C.pairwise_ne_pointToward_crossRatioComponent q')
  have hv' : InjOn (fun m ↦ C'.pointToward (f (C.crossRatioComponent q')) (q m)) {3}ᶜ := by
    simpa only [h, Function.comp_def] using
      (MulAction.injective (g (C.crossRatioComponent q'))).comp_injOn hv
  rw [crossRatios_eq_crossRatioExtend hv'.noThreeCoincide, crossRatios_def]
  simp only [h]
  exact OnePoint.crossRatioExtend_smul _ _

/-- **Cross ratios are unchanged where the projections are.** Let `C'` be a tree of spheres with
labels `L'`, `q` a quadruple of labels of `C'` and `q'` one of labels of `C`, and `f` a map from
the components of `C` to those of `C'` such that for each component `v` of `C` and each position
`k`, the projection of the mark of `q k` onto `f v` in `C'` is the projection of the mark of
`q' k` onto `v` in `C`. Then the cross ratio of `q` in `C'` is the cross ratio of `q'` in `C`. -/
theorem crossRatios_eq_of_pointToward_eq {C' : TreeCurve L'} (f : C.V → C'.V)
    {q : Fin 4 ↪ L'} {q' : Fin 4 ↪ L}
    (h : ∀ v k, C'.pointToward (f v) (q k) = C.pointToward v (q' k)) :
    C'.crossRatios q = C.crossRatios q' :=
  C.crossRatios_eq_of_pointToward_eq_smul f 1 fun v k ↦ by rw [h, Pi.one_apply, one_smul]

end CompareCrossRatios

/-! ### Isomorphisms preserve the cross ratios -/

section Iso

variable {C} {C' : TreeCurve L}

/-- **Isomorphic trees of spheres have the same cross ratios.** -/
theorem crossRatios_eq_of_iso (e : C.Iso C') : C.crossRatios = C'.crossRatios := by
  -- The isomorphism acts on each component by the Möbius transformation of its matrix there.
  ext q
  refine (C.crossRatios_eq_of_pointToward_eq_smul e.toIso.vertexEquiv
    (fun v ↦ Matrix.ProjGenLinGroup.mk (e.toIso.componentMatrix v)) fun v k ↦ ?_).symm
  rw [Iso.pointToward_vertexEquiv, e.toIso.componentDiffeomorph_eq_componentMatrix_smul]
  simp

end Iso

end TreeCurve

end SymplecticGeometry.StableCurve

end
