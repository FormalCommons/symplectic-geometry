/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
public import TauCeti.Topology.Compactification.OnePoint.SecondCountable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Data.Fintype.Card
import SymplecticGeometry.Logic.Embedding.Extend

/-!
# The space of genus-zero stable curves

For a finite type `L` of labels, the space `Moduli L` of genus-zero stable curves with marked
points labelled by `L` is built from cross ratios. A configuration of distinct points
`p : L ↪ OnePoint ℂ` on the Riemann sphere has a cross ratio for each ordered quadruple of
distinct labels `q : Fin 4 ↪ L`, and `crossRatios p` collects them into a point of the finite
product of spheres `(Fin 4 ↪ L) → OnePoint ℂ`. The space `moduliSet L` is the closure of the set
of these points when `L` has at least three elements, and is empty otherwise; `Moduli L` is that
set as a topological space. As a closed subset of a finite product of spheres it is compact,
Hausdorff and metrizable, and the cross ratios of configurations, `smoothLocus L`, are dense in
it.

An embedding of labels `e : L' ↪ L` gives the map `forget e` that forgets the marked points
whose labels are not in the range of `e`: it restricts a vector of cross ratios to the
quadruples of labels in `L'`. It is continuous and surjective, and is functorial in `e`.

The cross ratio is Tau Ceti's `OnePoint.crossRatio`: `crossRatio a b c d` is the image of `d`
under the Möbius map that sends `a`, `b`, `c` to `0`, `1`, `∞`. McDuff and Salamon use another
order of the four points; the two conventions differ by a permutation of the quadruple.

## Main definitions

* `SymplecticGeometry.StableCurve.crossRatios`: the cross ratios of a configuration.
* `SymplecticGeometry.StableCurve.moduliSet`, `SymplecticGeometry.StableCurve.Moduli`: the space
  of stable genus-zero curves with marks labelled by `L`.
* `SymplecticGeometry.StableCurve.smoothLocus`: the points given by configurations.
* `SymplecticGeometry.StableCurve.forget`: the map that forgets marked points.

## Main results

* `SymplecticGeometry.StableCurve.crossRatios_smul`: the cross ratios are invariant under
  Möbius maps.
* `SymplecticGeometry.StableCurve.moduliSet_eq_empty_iff`: the space is empty exactly when there
  are fewer than three labels.
* `SymplecticGeometry.StableCurve.dense_smoothLocus`: the configurations are dense.
* `SymplecticGeometry.StableCurve.surjective_forget`: forgetting marked points is surjective.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set Topology OnePoint
open scoped MatrixGroups

namespace SymplecticGeometry

namespace StableCurve

variable {L L' L'' : Type*}

/-- The cross ratios of a configuration `p` of distinct marked points on the Riemann sphere: the
cross ratio `crossRatio (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3))` of each ordered quadruple `q` of
distinct labels. -/
noncomputable def crossRatios (p : L ↪ OnePoint ℂ) : (Fin 4 ↪ L) → OnePoint ℂ :=
  fun q ↦ crossRatio (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3))

theorem crossRatios_apply (p : L ↪ OnePoint ℂ) (q : Fin 4 ↪ L) :
    crossRatios p q = crossRatio (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3)) :=
  (rfl)

/-- The cross ratios of a configuration are invariant under Möbius maps. -/
@[simp]
theorem crossRatios_smul (g : PSL(2, ℂ)) (p : L ↪ OnePoint ℂ) :
    crossRatios (g • p) = crossRatios p := by
  ext q
  simp [crossRatios_apply, crossRatio_psl_smul]

/-- `crossRatios` of the composite of an embedding of labels with a configuration: the cross
ratios of the configuration restricted to the quadruples in the range of `e`. -/
theorem crossRatios_trans (e : L' ↪ L) (p : L ↪ OnePoint ℂ) (q : Fin 4 ↪ L') :
    crossRatios (e.trans p) q = crossRatios p (q.trans e) := by
  simp [crossRatios_apply]

variable (L) in
/-- The space of stable genus-zero curves with marked points labelled by `L`, as a subset of the
product of spheres indexed by the ordered quadruples of distinct labels: the closure of the set
of cross-ratio vectors of configurations, when `L` has at least three elements, and the empty
set otherwise. -/
def moduliSet [Fintype L] : Set ((Fin 4 ↪ L) → OnePoint ℂ) :=
  {w | 3 ≤ Fintype.card L ∧ w ∈ closure (range (crossRatios (L := L)))}

theorem moduliSet_def [Fintype L] :
    moduliSet L = {w | 3 ≤ Fintype.card L ∧ w ∈ closure (range (crossRatios (L := L)))} :=
  (rfl)

variable (L) in
/-- The space of stable genus-zero curves with marked points labelled by `L`, with the topology
of the product of spheres. -/
abbrev Moduli [Fintype L] : Type _ :=
  ↥(moduliSet L)

variable [Fintype L] [Fintype L'] [Fintype L'']

theorem isClosed_moduliSet : IsClosed (moduliSet L) := by
  by_cases h : 3 ≤ Fintype.card L <;> simp [moduliSet_def, h]

theorem crossRatios_mem_moduliSet (h : 3 ≤ Fintype.card L) (p : L ↪ OnePoint ℂ) :
    crossRatios p ∈ moduliSet L :=
  ⟨h, subset_closure (mem_range_self p)⟩

/-- The space of stable curves with marks labelled by `L` is empty exactly when `L` has fewer
than three elements. -/
theorem moduliSet_eq_empty_iff : moduliSet L = ∅ ↔ Fintype.card L < 3 := by
  refine ⟨fun h ↦ not_le.mp fun hL ↦ ?_, fun h ↦ by simp [moduliSet_def, not_le.mpr h]⟩
  obtain ⟨p, -⟩ := Function.Embedding.exists_trans_eq_of_infinite
    (Function.Embedding.ofIsEmpty : Empty ↪ L) (Function.Embedding.ofIsEmpty : Empty ↪ OnePoint ℂ)
  exact (h ▸ crossRatios_mem_moduliSet hL p : crossRatios p ∈ (∅ : Set _))

instance : CompactSpace (Moduli L) :=
  isCompact_iff_compactSpace.mp isClosed_moduliSet.isCompact

instance : T2Space (Moduli L) :=
  inferInstance

instance : TopologicalSpace.MetrizableSpace (Moduli L) :=
  inferInstance

variable (L) in
/-- The smooth locus of `Moduli L`: the points that are the cross ratios of a configuration of
distinct points. -/
noncomputable def smoothLocus : Set (Moduli L) :=
  Subtype.val ⁻¹' range crossRatios

theorem mem_smoothLocus {w : Moduli L} :
    w ∈ smoothLocus L ↔ ∃ p : L ↪ OnePoint ℂ, crossRatios p = w :=
  Iff.rfl

/-- The configurations of distinct points are dense in the space of stable curves. -/
theorem dense_smoothLocus : Dense (smoothLocus L) := by
  refine Topology.IsInducing.subtypeVal.dense_iff.mpr fun w ↦ ?_
  rw [smoothLocus, Subtype.image_preimage_coe, inter_eq_right.mpr]
  · exact w.property.2
  · rintro _ ⟨p, rfl⟩
    exact crossRatios_mem_moduliSet w.property.1 p

/-- Forgetting the marked points whose labels are not in the range of an embedding `e : L' ↪ L`:
the cross ratio of a quadruple `q` of labels in `L'` is that of the quadruple `q.trans e` in `L`.
The hypothesis that `L'` has at least three elements is needed: otherwise `Moduli L'` is empty. -/
def forget (e : L' ↪ L) (h : 3 ≤ Fintype.card L') : Moduli L → Moduli L' :=
  fun w ↦ ⟨fun q : Fin 4 ↪ L' ↦ w.val (q.trans e), h,
    map_mem_closure (continuous_pi fun q : Fin 4 ↪ L' ↦ continuous_apply (q.trans e)) w.property.2
      (by rintro _ ⟨p, rfl⟩; exact ⟨e.trans p, funext (crossRatios_trans e p)⟩)⟩

@[simp]
theorem forget_apply (e : L' ↪ L) (h : 3 ≤ Fintype.card L') (w : Moduli L) (q : Fin 4 ↪ L') :
    (forget e h w : (Fin 4 ↪ L') → OnePoint ℂ) q = (w : (Fin 4 ↪ L) → OnePoint ℂ) (q.trans e) :=
  (rfl)

@[fun_prop]
theorem continuous_forget (e : L' ↪ L) (h : 3 ≤ Fintype.card L') : Continuous (forget e h) :=
  (continuous_pi fun q ↦ (continuous_apply (q.trans e)).comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem forget_refl (h : 3 ≤ Fintype.card L) : forget (.refl L) h = id := by
  ext w q
  simp

theorem forget_trans (e' : L'' ↪ L') (e : L' ↪ L) (h' : 3 ≤ Fintype.card L')
    (h'' : 3 ≤ Fintype.card L'') : forget (e'.trans e) h'' = forget e' h'' ∘ forget e h' := by
  ext w q
  simp [Function.Embedding.trans_assoc]

/-- Forgetting marked points of the curve given by a configuration `p` gives the curve of the
configuration restricted to the remaining labels. -/
theorem forget_crossRatios (e : L' ↪ L) (h : 3 ≤ Fintype.card L') (p : L ↪ OnePoint ℂ) :
    forget e h ⟨crossRatios p,
        crossRatios_mem_moduliSet (h.trans (Fintype.card_le_of_embedding e)) p⟩ =
      ⟨crossRatios (e.trans p), crossRatios_mem_moduliSet h _⟩ := by
  ext q
  simp [crossRatios_trans]

/-- Forgetting marked points is surjective: its image is compact, hence closed, and contains
the dense smooth locus. -/
theorem surjective_forget (e : L' ↪ L) (h : 3 ≤ Fintype.card L') :
    Function.Surjective (forget e h) := by
  have hL : 3 ≤ Fintype.card L := h.trans (Fintype.card_le_of_embedding e)
  have hsub : smoothLocus L' ⊆ range (forget e h) := by
    rintro w ⟨p', hw⟩
    obtain ⟨p, rfl⟩ := Function.Embedding.exists_trans_eq_of_infinite e p'
    exact ⟨⟨crossRatios p, crossRatios_mem_moduliSet hL p⟩,
      (forget_crossRatios e h p).trans (Subtype.ext hw)⟩
  rw [← range_eq_univ, ← (isCompact_range (continuous_forget e h)).isClosed.closure_eq]
  exact (dense_smoothLocus.mono hsub).closure_eq

end StableCurve

end SymplecticGeometry

end
