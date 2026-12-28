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
public import Mathlib.Data.Fin.Tuple.Embedding
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
public import SymplecticGeometry.Data.Fintype.Option
public import SymplecticGeometry.Logic.Embedding.Option
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Cluster
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Logic.Embedding.Extend
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Logic.Embedding.Set
import TauCeti.Geometry.Manifold.Instances.OnePoint.Quadruple.Basic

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
it. The point `Moduli.mkD w w₀` is the one with cross ratios `w` where `w` lies in
`moduliSet L`, and the default point `w₀` elsewhere; a family of such points is continuous
where its cross ratios are continuous and stay in `moduliSet L` (`Moduli.continuousAt_mkD`).

An embedding of labels `e : L' ↪ L` gives the map `forget e` that forgets the marked points
whose labels are not in the range of `e`: it restricts a vector of cross ratios to the
quadruples of labels in `L'`. It is continuous and surjective, and is functorial in `e`.

The universal curve over `Moduli L` is `Moduli (Option L)`, whose extra label `none` is the point
that moves on the curve, with the projection `proj` that forgets it. Each mark `i` gives a
continuous section `markSection i`, the curve on which `none` has come together with the mark
`i`. On a quadruple that contains `none` and `some i` its cross ratio is the limit
`OnePoint.crossRatioOfPair` of the cross ratio at a coincidence of two points, and it lies in
`moduliSet` because it is the limit of the configurations in which the new point tends to the
mark `i`. The sections of distinct marks are disjoint.

The cross ratio is Tau Ceti's `OnePoint.crossRatio`: `crossRatio a b c d` is the image of `d`
under the Möbius map that sends `a`, `b`, `c` to `0`, `1`, `∞`. McDuff and Salamon use another
order of the four points; the two conventions differ by a permutation of the quadruple.

Three distinct labels `t : Fin 3 ↪ L` turn a vector `w` of cross ratios into coordinates of the
labels, `normalizedCoords w t`: at a label `i` that is none of the `t k` it is `w` at the
quadruple `t 0, t 1, t 2, i`, and at `t 0`, `t 1`, `t 2` it is `0`, `1`, `∞`. For the cross ratios
of a configuration `p`, it is the image of `p` under the Möbius map that sends `p (t 0)`,
`p (t 1)`, `p (t 2)` to `0`, `1`, `∞` (`normalizedCoords_crossRatios`).

## Main definitions

* `SymplecticGeometry.StableCurve.crossRatios`: the cross ratios of a configuration.
* `SymplecticGeometry.StableCurve.normalizedCoords`: the coordinates of the labels given by a
  vector of cross ratios, normalized by three labels.
* `SymplecticGeometry.StableCurve.moduliSet`, `SymplecticGeometry.StableCurve.Moduli`: the space
  of stable genus-zero curves with marks labelled by `L`.
* `SymplecticGeometry.StableCurve.smoothLocus`: the points given by configurations.
* `SymplecticGeometry.StableCurve.Moduli.mkD`: the point with given cross ratios where they lie
  in `moduliSet L`, and a default point elsewhere.
* `SymplecticGeometry.StableCurve.forget`: the map that forgets marked points.
* `SymplecticGeometry.StableCurve.forgetHomeomorph`: forgetting along a bijection of labels, as a
  homeomorphism.
* `SymplecticGeometry.StableCurve.proj`, `SymplecticGeometry.StableCurve.markSection`: the
  projection of the universal curve and the sections given by the marks.

## Main results

* `SymplecticGeometry.StableCurve.tendsto_crossRatios`: the cross ratios depend continuously on
  the configuration.
* `SymplecticGeometry.StableCurve.crossRatios_smul`: the cross ratios are invariant under
  Möbius maps.
* `SymplecticGeometry.StableCurve.moduliSet_eq_empty_iff`: the space is empty exactly when there
  are fewer than three labels.
* `SymplecticGeometry.StableCurve.Moduli.nonempty_iff`: the space is nonempty exactly when there
  are at least three labels.
* `SymplecticGeometry.StableCurve.dense_smoothLocus`: the configurations are dense.
* `SymplecticGeometry.StableCurve.surjective_forget`: forgetting marked points is surjective.
* `SymplecticGeometry.StableCurve.proj_markSection`: the marks give sections of the universal
  curve.
* `SymplecticGeometry.StableCurve.forget_optionMap_markSection`: forgetting marks along
  `e.optionMap` takes the section of the mark `e i` to that of `i`.
* `SymplecticGeometry.StableCurve.disjoint_range_markSection`: the sections of distinct marks
  are disjoint.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Filter Function Set Topology OnePoint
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
@[simp]
theorem crossRatios_trans (e : L' ↪ L) (p : L ↪ OnePoint ℂ) (q : Fin 4 ↪ L') :
    crossRatios (e.trans p) q = crossRatios p (q.trans e) := by
  simp [crossRatios_apply]

/-- The cross ratios of configurations depend continuously on the configuration: if the points
of `p n` tend to those of `p`, the cross ratios of `p n` tend to those of `p`. -/
theorem tendsto_crossRatios {ι : Type*} {l : Filter ι} {p : ι → L ↪ OnePoint ℂ}
    {p₀ : L ↪ OnePoint ℂ} (h : Tendsto (fun n ↦ ⇑(p n)) l (𝓝 ⇑p₀)) :
    Tendsto (fun n ↦ crossRatios (p n)) l (𝓝 (crossRatios p₀)) := by
  refine tendsto_pi_nhds.2 fun q ↦ ?_
  simp only [crossRatios_apply]
  have hq : Tendsto (fun n ↦ ⇑(p n) ∘ q) l (𝓝 (⇑p₀ ∘ q)) :=
    tendsto_pi_nhds.2 fun k ↦ tendsto_pi_nhds.1 h (q k)
  exact ((continuousOn_crossRatio (𝕜 := ℂ)) _ (p₀.injective.comp q.injective)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall fun n ↦
      (p n).injective.comp q.injective⟩)

/-- The cross ratio of a configuration at three labels followed by a fourth one. -/
theorem crossRatios_snoc (p : L ↪ OnePoint ℂ) (t : Fin 3 ↪ L) {i : L} (h : i ∉ range t) :
    crossRatios p (Fin.Embedding.snoc t h) = crossRatio (p (t 0)) (p (t 1)) (p (t 2)) (p i) :=
  (rfl)

/-! ### Normalized coordinates -/

open Classical in
/-- The coordinates of the labels given by a vector `w` of cross ratios, normalized by three
distinct labels `t`: for a label `i` that is none of the `t k`, the value of `w` at the
quadruple `t 0, t 1, t 2, i`, and `0`, `1`, `∞` at `t 0`, `t 1`, `t 2`. -/
noncomputable def normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (t : Fin 3 ↪ L) (i : L) :
    OnePoint ℂ :=
  if h : i ∈ range t then
    ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞] (t.invOfMemRange ⟨i, h⟩)
  else w (Fin.Embedding.snoc t h)

open Classical in
theorem normalizedCoords_def (w : (Fin 4 ↪ L) → OnePoint ℂ) (t : Fin 3 ↪ L) (i : L) :
    normalizedCoords w t i =
      if h : i ∈ range t then
        ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞] (t.invOfMemRange ⟨i, h⟩)
      else w (Fin.Embedding.snoc t h) :=
  (rfl)

/-- The normalized coordinates of the three normalizing labels are `0`, `1`, `∞`. -/
@[simp]
theorem normalizedCoords_apply_self (w : (Fin 4 ↪ L) → OnePoint ℂ) (t : Fin 3 ↪ L) (k : Fin 3) :
    normalizedCoords w t (t k) = ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞] k := by
  rw [normalizedCoords_def, dite_eq_left (mem_range_self k)]
  simp

/-- The normalized coordinates of the three normalizing labels are distinct: they are `0`, `1`,
`∞`. -/
theorem injective_normalizedCoords_apply_self (w : (Fin 4 ↪ L) → OnePoint ℂ) (t : Fin 3 ↪ L) :
    Injective fun k ↦ normalizedCoords w t (t k) :=
  Fin.injective_three_iff.2 (by simp)

/-- The normalized coordinate of a label that is not one of the three normalizing labels is a
value of the vector of cross ratios. -/
theorem normalizedCoords_of_notMem (w : (Fin 4 ↪ L) → OnePoint ℂ) {t : Fin 3 ↪ L} {i : L}
    (h : i ∉ range t) : normalizedCoords w t i = w (Fin.Embedding.snoc t h) := by
  rw [normalizedCoords_def, dite_eq_right h]

/-- With respect to the three labels `some (t 0)`, `some (t 1)`, `some (t 2)` of `Option L`, the
normalized coordinate of the label `none` is the value of `w` at the quadruple `t.snocNone`. -/
theorem normalizedCoords_trans_some_none (w : (Fin 4 ↪ Option L) → OnePoint ℂ)
    (t : Fin 3 ↪ L) : normalizedCoords w (t.trans .some) none = w t.snocNone := by
  rw [normalizedCoords_of_notMem w t.none_notMem_range_trans_some,
    Function.Embedding.snocNone_def]

/-- The normalized coordinate of the last label of a quadruple `q`, with respect to its first
three labels, is the value of `w` at `q`. -/
theorem normalizedCoords_init_last (w : (Fin 4 ↪ L) → OnePoint ℂ) (q : Fin 4 ↪ L) :
    normalizedCoords w (Fin.Embedding.init q) (q 3) = w q :=
  (normalizedCoords_of_notMem w (Fin.Embedding.last_notMem_range_init q)).trans
    (congrArg w (Fin.Embedding.snoc_init_self q))

/-- The normalized coordinates depend continuously on the vector of cross ratios. -/
@[fun_prop]
theorem continuous_normalizedCoords (t : Fin 3 ↪ L) :
    Continuous fun w : (Fin 4 ↪ L) → OnePoint ℂ ↦ normalizedCoords w t := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i ∈ range t
  · simpa only [normalizedCoords_def, dite_eq_left h] using continuous_const
  · simpa only [normalizedCoords_def, dite_eq_right h] using continuous_apply _

/-- **Normalized coordinates as cross ratios.** Let `f` take the three normalizing labels to
distinct points, and let `w` at the quadruple `t 0, t 1, t 2, i` be the cross ratio of
`f (t 0)`, `f (t 1)`, `f (t 2)`, `f i` for every label `i` that is none of the `t k`. Then every
normalized coordinate `normalizedCoords w t i` is that cross ratio. -/
theorem normalizedCoords_eq_crossRatio {w : (Fin 4 ↪ L) → OnePoint ℂ} {t : Fin 3 ↪ L}
    {f : L → OnePoint ℂ} (hf : Injective (f ∘ t))
    (hw : ∀ i (h : i ∉ range t),
      w (Fin.Embedding.snoc t h) = crossRatio (f (t 0)) (f (t 1)) (f (t 2)) (f i)) (i : L) :
    normalizedCoords w t i = crossRatio (f (t 0)) (f (t 1)) (f (t 2)) (f i) := by
  have h01 := hf.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hf.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hf.ne (by decide : (1 : Fin 3) ≠ 2)
  by_cases hi : i ∈ range t
  · obtain ⟨k, rfl⟩ := hi
    rw [normalizedCoords_apply_self]
    fin_cases k
    · exact (crossRatio_fourth_eq_first h01 h02 h12).symm
    · exact (crossRatio_fourth_eq_second h01 h02 h12).symm
    · exact (crossRatio_fourth_eq_third _ _ _).symm
  · rw [normalizedCoords_of_notMem _ hi, hw i hi]

/-- The normalized coordinates of the cross ratios of a configuration `p`: the cross ratio of
`p (t 0)`, `p (t 1)`, `p (t 2)` with `p i`, the image of `p i` under the Möbius map that sends
`p (t 0)`, `p (t 1)`, `p (t 2)` to `0`, `1`, `∞`. -/
theorem normalizedCoords_crossRatios (p : L ↪ OnePoint ℂ) (t : Fin 3 ↪ L) (i : L) :
    normalizedCoords (crossRatios p) t i =
      crossRatio (p (t 0)) (p (t 1)) (p (t 2)) (p i) :=
  normalizedCoords_eq_crossRatio (p.injective.comp t.injective)
    (fun _ h ↦ crossRatios_snoc p t h) i

/-- For a configuration that puts the three normalizing labels at `0`, `1`, `∞`, the normalized
coordinates of its cross ratios are its points. -/
theorem normalizedCoords_crossRatios_of_eq {p : L ↪ OnePoint ℂ} {t : Fin 3 ↪ L}
    (h0 : p (t 0) = (0 : ℂ)) (h1 : p (t 1) = (1 : ℂ)) (h2 : p (t 2) = ∞) :
    normalizedCoords (crossRatios p) t = p := by
  ext i
  rw [normalizedCoords_crossRatios, h0, h1, h2, crossRatio_zero_one_infty]

/-- **Restricting labels keeps the normalized coordinates.** For an embedding of labels
`e : L' ↪ L`, the normalized coordinate of a label `x` with respect to `t`, for the vector of cross
ratios `w` restricted to the quadruples of labels in `L'`, is that of `e x` with respect to
`t.trans e` for `w`. -/
theorem normalizedCoords_comp_trans (e : L' ↪ L) (w : (Fin 4 ↪ L) → OnePoint ℂ)
    (t : Fin 3 ↪ L') (x : L') :
    normalizedCoords (fun q ↦ w (q.trans e)) t x = normalizedCoords w (t.trans e) (e x) := by
  by_cases hx : x ∈ range t
  · obtain ⟨k, rfl⟩ := hx
    rw [normalizedCoords_apply_self, ← Embedding.trans_apply, normalizedCoords_apply_self]
  · have hex : e x ∉ range (t.trans e) := by
      rintro ⟨k, hk⟩
      exact hx ⟨k, e.injective hk⟩
    rw [normalizedCoords_of_notMem _ hx, normalizedCoords_of_notMem _ hex]
    exact congrArg w (DFunLike.ext' (by simp [Fin.Embedding.coe_snoc, Fin.comp_snoc]))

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

/-- A closed condition that holds at the cross ratios of every configuration of distinct points
holds on all of `moduliSet L`. -/
theorem moduliSet_subset_of_isClosed {s : Set ((Fin 4 ↪ L) → OnePoint ℂ)} (hs : IsClosed s)
    (h : ∀ p : L ↪ OnePoint ℂ, crossRatios p ∈ s) : moduliSet L ⊆ s :=
  fun _ hw ↦ hs.closure_subset_iff.2 (range_subset_iff.2 h) hw.2

/-- The space of stable curves with marks labelled by `L` is empty exactly when `L` has fewer
than three elements. -/
theorem moduliSet_eq_empty_iff : moduliSet L = ∅ ↔ Fintype.card L < 3 := by
  refine ⟨fun h ↦ not_le.mp fun hL ↦ ?_, fun h ↦ by simp [moduliSet_def, not_le.mpr h]⟩
  obtain ⟨p, -⟩ := Function.Embedding.exists_trans_eq_of_infinite
    (Function.Embedding.ofIsEmpty : Empty ↪ L) (Function.Embedding.ofIsEmpty : Empty ↪ OnePoint ℂ)
  exact (h ▸ crossRatios_mem_moduliSet hL p : crossRatios p ∈ (∅ : Set _))

/-- The space of stable curves with marks labelled by `L` is nonempty exactly when `L` has at
least three elements. -/
theorem Moduli.nonempty_iff : Nonempty (Moduli L) ↔ 3 ≤ Fintype.card L := by
  rw [Set.nonempty_coe_sort, ← ne_empty_iff_nonempty, Ne, moduliSet_eq_empty_iff, not_lt]

/-- The cross ratio at a fixed quadruple of labels is a continuous function on `Moduli L`. -/
@[fun_prop]
theorem Moduli.continuous_coe_apply (q : Fin 4 ↪ L) :
    Continuous fun w : Moduli L ↦ (w : (Fin 4 ↪ L) → OnePoint ℂ) q :=
  (continuous_apply q).comp continuous_subtypeVal

/-- A normalized coordinate, with respect to three fixed labels `t`, is a continuous function on
`Moduli L`. -/
@[fun_prop]
theorem Moduli.continuous_normalizedCoords_apply (t : Fin 3 ↪ L) (i : L) :
    Continuous fun w : Moduli L ↦ normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) t i :=
  (continuous_apply i).comp ((continuous_normalizedCoords t).comp continuous_subtypeVal)

open Classical in
/-- The point of `Moduli L` with cross ratios `w` when `w` lies in `moduliSet L`, and the default
point `w₀` otherwise. -/
noncomputable def Moduli.mkD (w : (Fin 4 ↪ L) → OnePoint ℂ) (w₀ : Moduli L) : Moduli L :=
  if h : w ∈ moduliSet L then ⟨w, h⟩ else w₀

open Classical in
/-- The definition of `Moduli.mkD`. -/
theorem Moduli.mkD_def (w : (Fin 4 ↪ L) → OnePoint ℂ) (w₀ : Moduli L) :
    Moduli.mkD w w₀ = if h : w ∈ moduliSet L then ⟨w, h⟩ else w₀ :=
  (rfl)

/-- Where `w` lies in `moduliSet L`, `Moduli.mkD w w₀` is the point with cross ratios `w`. -/
theorem Moduli.mkD_of_mem {w : (Fin 4 ↪ L) → OnePoint ℂ} (h : w ∈ moduliSet L) (w₀ : Moduli L) :
    Moduli.mkD w w₀ = ⟨w, h⟩ := by
  simp [Moduli.mkD_def, h]

/-- Where `w` lies in `moduliSet L`, the cross ratios of `Moduli.mkD w w₀` are `w`. -/
theorem Moduli.coe_mkD_of_mem {w : (Fin 4 ↪ L) → OnePoint ℂ} (h : w ∈ moduliSet L)
    (w₀ : Moduli L) : (Moduli.mkD w w₀ : (Fin 4 ↪ L) → OnePoint ℂ) = w := by
  rw [Moduli.mkD_of_mem h]

/-- Where `w` is not in `moduliSet L`, `Moduli.mkD w w₀` is the default point `w₀`. -/
theorem Moduli.mkD_of_notMem {w : (Fin 4 ↪ L) → OnePoint ℂ} (h : w ∉ moduliSet L)
    (w₀ : Moduli L) : Moduli.mkD w w₀ = w₀ := by
  simp [Moduli.mkD_def, h]

/-- The cross ratios of a point of `Moduli L` give back that point. -/
@[simp]
theorem Moduli.mkD_coe (w w₀ : Moduli L) : Moduli.mkD (w : (Fin 4 ↪ L) → OnePoint ℂ) w₀ = w :=
  Moduli.mkD_of_mem w.property w₀

/-- A family of points `Moduli.mkD (c x) w₀` is continuous at `x` when the cross ratios `c` are
continuous at `x` and lie in `moduliSet L` near `x`. -/
theorem Moduli.continuousAt_mkD {X : Type*} [TopologicalSpace X]
    {c : X → (Fin 4 ↪ L) → OnePoint ℂ} {x : X} (hc : ContinuousAt c x)
    (hmem : ∀ᶠ y in 𝓝 x, c y ∈ moduliSet L) (w₀ : Moduli L) :
    ContinuousAt (fun y ↦ Moduli.mkD (c y) w₀) x := by
  refine IsInducing.subtypeVal.continuousAt_iff.2 (hc.congr ?_)
  filter_upwards [hmem] with y hy
  exact (Moduli.coe_mkD_of_mem hy w₀).symm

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

/-- Forgetting the marks whose labels are not in the range of `e : L' ↪ L` keeps the normalized
coordinates of the remaining labels: that of `x` with respect to `t` after forgetting is that of
`e x` with respect to `t.trans e` before. -/
@[simp]
theorem normalizedCoords_forget (e : L' ↪ L) (h : 3 ≤ Fintype.card L') (w : Moduli L)
    (t : Fin 3 ↪ L') (x : L') :
    normalizedCoords (forget e h w) t x = normalizedCoords w.val (t.trans e) (e x) :=
  normalizedCoords_comp_trans e w.val t x

@[fun_prop]
theorem continuous_forget (e : L' ↪ L) (h : 3 ≤ Fintype.card L') : Continuous (forget e h) :=
  (continuous_pi fun q : Fin 4 ↪ L' ↦ Moduli.continuous_coe_apply (q.trans e)).subtype_mk _

@[simp]
theorem forget_refl (h : 3 ≤ Fintype.card L) : forget (.refl L) h = id := by
  ext w q
  simp

theorem forget_trans (e' : L'' ↪ L') (e : L' ↪ L) (h' : 3 ≤ Fintype.card L')
    (h'' : 3 ≤ Fintype.card L'') : forget (e'.trans e) h'' = forget e' h'' ∘ forget e h' := by
  ext w q
  simp [Function.Embedding.trans_assoc]

/-- Forgetting along a bijection of labels `σ : L' ≃ L` relabels the marks: it is a homeomorphism
`Moduli L ≃ₜ Moduli L'`, whose inverse forgets along `σ.symm`. -/
def forgetHomeomorph (σ : L' ≃ L) (h : 3 ≤ Fintype.card L') : Moduli L ≃ₜ Moduli L' where
  toFun := forget σ.toEmbedding h
  invFun := forget σ.symm.toEmbedding (h.trans_eq (Fintype.card_congr σ))
  left_inv w := by
    rw [← Function.comp_apply (f := forget _ _), ← forget_trans]
    simp
  right_inv w := by
    rw [← Function.comp_apply (f := forget _ _), ← forget_trans]
    simp
  continuous_toFun := continuous_forget _ _
  continuous_invFun := continuous_forget _ _

@[simp]
theorem forgetHomeomorph_apply (σ : L' ≃ L) (h : 3 ≤ Fintype.card L') (w : Moduli L) :
    forgetHomeomorph σ h w = forget σ.toEmbedding h w :=
  (rfl)

@[simp]
theorem forgetHomeomorph_symm_apply (σ : L' ≃ L) (h : 3 ≤ Fintype.card L') (w : Moduli L') :
    (forgetHomeomorph σ h).symm w =
      forget σ.symm.toEmbedding (h.trans_eq (Fintype.card_congr σ)) w :=
  (rfl)

/-- Forgetting marked points of the curve given by a configuration `p` gives the curve of the
configuration restricted to the remaining labels. -/
theorem forget_crossRatios (e : L' ↪ L) (h : 3 ≤ Fintype.card L') (p : L ↪ OnePoint ℂ) :
    forget e h ⟨crossRatios p,
        crossRatios_mem_moduliSet (h.trans (Fintype.card_le_of_embedding e)) p⟩ =
      ⟨crossRatios (e.trans p), crossRatios_mem_moduliSet h _⟩ := by
  ext q
  simp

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

/-! ### The universal curve and its sections -/

/-- The universal curve over `Moduli L` is `Moduli (Option L)`, with the new label `none` as the
moving point; `proj` forgets that point. It needs `3 ≤ Fintype.card L`: with two labels
`Moduli (Option L)` is a point and `Moduli L` is empty. -/
def proj (h : 3 ≤ Fintype.card L) : Moduli (Option L) → Moduli L :=
  forget .some h

theorem proj_def (h : 3 ≤ Fintype.card L) : proj h = forget .some h :=
  (rfl)

@[simp]
theorem proj_apply (h : 3 ≤ Fintype.card L) (w : Moduli (Option L)) (q : Fin 4 ↪ L) :
    (proj h w : (Fin 4 ↪ L) → OnePoint ℂ) q =
      (w : (Fin 4 ↪ Option L) → OnePoint ℂ) (q.trans .some) :=
  (rfl)

/-- The normalized coordinates of the base point `proj h w` of a point `w` of the universal
curve, with respect to a triple `t`, are those of `w` at the labels of `L`, with respect to the
marks of `t`. -/
@[simp]
theorem normalizedCoords_proj (h : 3 ≤ Fintype.card L) (w : Moduli (Option L)) (t : Fin 3 ↪ L)
    (x : L) :
    normalizedCoords (proj h w) t x = normalizedCoords w.val (t.trans .some) (Option.some x) :=
  normalizedCoords_forget _ h w t x

@[fun_prop]
theorem continuous_proj (h : 3 ≤ Fintype.card L) : Continuous (proj h) :=
  continuous_forget _ h

/-- **Forgetting marks on universal curves covers forgetting marks.** Forgetting along
`e.optionMap`, which keeps the moving point `none`, and then forgetting the moving point is
forgetting the moving point and then forgetting along `e`. -/
theorem proj_forget_optionMap (e : L' ↪ L) (h : 3 ≤ Fintype.card L')
    (hL : 3 ≤ Fintype.card L) (w : Moduli (Option L)) :
    proj h (forget e.optionMap (Fintype.le_card_option_of_le_card h) w) =
      forget e h (proj hL w) := by
  ext q
  rw [proj_apply, forget_apply, forget_apply, proj_apply, Function.Embedding.trans_assoc,
    Function.Embedding.some_trans_optionMap, Function.Embedding.trans_assoc]

open Classical in
/-- The vector of cross ratios of the section of the mark `i` at `w`: on a quadruple `q` of labels
in `Option L` in which replacing `none` by `i` gives distinct labels, the value of `w` there; on a
quadruple with `none` and `some i` at the positions `a` and `b`, the limit
`crossRatioOfPair ℂ a b`. -/
private noncomputable def markSectionFun (i : L) (w : (Fin 4 ↪ L) → OnePoint ℂ) :
    (Fin 4 ↪ Option L) → OnePoint ℂ := fun q ↦
  if h : Injective fun k ↦ (q k).getD i then w ⟨fun k ↦ (q k).getD i, h⟩
  else crossRatioOfPair ℂ (invFun q none) (invFun q (Option.some i))

omit [Fintype L] in
private theorem continuous_markSectionFun (i : L) : Continuous (markSectionFun i) := by
  refine continuous_pi fun q ↦ ?_
  by_cases h : Injective fun k ↦ (q k).getD i
  · simpa only [markSectionFun, dite_eq_left h] using continuous_apply _
  · simpa only [markSectionFun, dite_eq_right h] using continuous_const

omit [Fintype L] in
private theorem markSectionFun_of_eq_none_of_eq_some {i : L} {w : (Fin 4 ↪ L) → OnePoint ℂ}
    {q : Fin 4 ↪ Option L} {a b : Fin 4} (ha : q a = none) (hb : q b = Option.some i) :
    markSectionFun i w q = crossRatioOfPair ℂ a b := by
  have hab : a ≠ b := fun hab ↦ by simp [hab, hb] at ha
  have h : ¬Injective fun k ↦ (q k).getD i := fun h ↦ hab (h (by simp [ha, hb]))
  rw [markSectionFun, dite_eq_right h, ← ha, ← hb, leftInverse_invFun q.injective a,
    leftInverse_invFun q.injective b]

omit [Fintype L] in
/-- The section of the mark `i` at the curve of a configuration `p` is a limit of configurations:
those in which the new point tends to `p i`. -/
private theorem markSectionFun_crossRatios_mem_closure [Finite L] (i : L) (p : L ↪ OnePoint ℂ) :
    markSectionFun i (crossRatios p) ∈ closure (range (crossRatios (L := Option L))) := by
  -- The configuration with the new point at `z`, as a function of `z`.
  let g : OnePoint ℂ → Option L → OnePoint ℂ := fun z ↦ Option.elim' z p
  have hg : Continuous g := continuous_pi fun o ↦ by
    cases o
    · exact continuous_id
    · exact continuous_const
  have hgi : g (p i) = fun o ↦ p (o.getD i) := by
    funext o
    cases o <;> rfl
  have hev : ∀ᶠ z in 𝓝[≠] (p i), z ∉ range p :=
    nhdsNE_le_codiscrete (p i) (finite_range p).compl_mem_codiscrete
  have hlim : Tendsto (fun z ↦ fun q : Fin 4 ↪ Option L ↦
      crossRatio (g z (q 0)) (g z (q 1)) (g z (q 2)) (g z (q 3))) (𝓝[≠] (p i))
      (𝓝 (markSectionFun i (crossRatios p))) := by
    refine tendsto_pi_nhds.2 fun q ↦ ?_
    have hq : Tendsto (fun z ↦ g z ∘ q) (𝓝[≠] (p i))
        (𝓝[{x | Injective x}] fun k ↦ p ((q k).getD i)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun z ↦ g z ∘ q :=
          continuous_pi fun k ↦ (continuous_apply (q k)).comp hg
        have h0 : (fun k ↦ p ((q k).getD i)) = g (p i) ∘ q := by rw [hgi]; rfl
        exact h0 ▸ (hc.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [hev] with z hz
        exact (p.optionElim z hz).injective.comp q.injective
    by_cases h : Injective fun k ↦ (q k).getD i
    · simp only [markSectionFun, dite_eq_left h, crossRatios_apply]
      have hp : Injective fun k ↦ p ((q k).getD i) := p.injective.comp h
      exact (((continuousOn_crossRatio_of_pairwise_ne (𝕜 := ℂ)).mono
        (t := {x | Injective x}) fun x (hx : Injective x) ↦
          Fin.injOn_compl_singleton_three_iff.1 hx.injOn) _ hp).tendsto.comp hq
    · obtain ⟨a, b, ha, hb⟩ := q.exists_eq_none_eq_some_of_not_injective_getD h
      have hab : a ≠ b := fun hab ↦ by simp [hab, hb] at ha
      have hinj : InjOn (fun k ↦ p ((q k).getD i)) {a}ᶜ :=
        p.injective.comp_injOn (q.injOn_getD_of_eq_none ha)
      rw [markSectionFun_of_eq_none_of_eq_some ha hb]
      have hpab : p ((q a).getD i) = p ((q b).getD i) := by simp [ha, hb]
      exact (tendsto_crossRatio_crossRatioOfPair hab hpab
        fun _ hm₁ hm₂ h ↦ hm₂ (hinj hm₁ (Ne.symm hab) (h.trans hpab))).comp hq
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hev] with z hz
  exact ⟨p.optionElim z hz, funext fun q ↦ by simp [crossRatios_apply, g]⟩

/-- The section of the universal curve given by the mark `i`: the point of the fibre of `proj`
over `w` at which the new point `none` has come together with the mark `i`. On a quadruple of
labels in `Option L` in which replacing `none` by `i` gives distinct labels, its cross ratio is
that of `w` at the new quadruple (`markSection_apply_of_injective`); on a quadruple that contains
`none` and `some i` at the positions `a` and `b`, it is `crossRatioOfPair ℂ a b`
(`markSection_apply_of_eq_none_of_eq_some`). -/
noncomputable def markSection (i : L) : Moduli L → Moduli (Option L) := fun w ↦
  ⟨markSectionFun i w, Fintype.le_card_option_of_le_card w.property.1,
    closure_closure (s := range (crossRatios (L := Option L))) ▸
      map_mem_closure (continuous_markSectionFun i) w.property.2
        (by rintro _ ⟨p, rfl⟩; exact markSectionFun_crossRatios_mem_closure i p)⟩

theorem markSection_apply_of_injective (i : L) (w : Moduli L) {q : Fin 4 ↪ Option L}
    (hq : Injective fun k ↦ (q k).getD i) :
    (markSection i w : (Fin 4 ↪ Option L) → OnePoint ℂ) q =
      (w : (Fin 4 ↪ L) → OnePoint ℂ) ⟨fun k ↦ (q k).getD i, hq⟩ :=
  dite_eq_left hq

theorem markSection_apply_of_eq_none_of_eq_some (i : L) (w : Moduli L) {q : Fin 4 ↪ Option L}
    {a b : Fin 4} (ha : q a = none) (hb : q b = Option.some i) :
    (markSection i w : (Fin 4 ↪ Option L) → OnePoint ℂ) q = crossRatioOfPair ℂ a b :=
  markSectionFun_of_eq_none_of_eq_some ha hb

@[fun_prop]
theorem continuous_markSection (i : L) : Continuous (markSection i) :=
  ((continuous_markSectionFun i).comp continuous_subtypeVal).subtype_mk _

/-- `markSection i` is a section of the universal curve. -/
@[simp]
theorem proj_markSection (h : 3 ≤ Fintype.card L) (i : L) (w : Moduli L) :
    proj h (markSection i w) = w := by
  ext q
  rw [proj_apply, markSection_apply_of_injective i w (by simpa using q.injective)]
  simp

/-- **Forgetting marks takes sections to sections.** Forgetting the marks outside the range of an
embedding `e : L' ↪ L`, while keeping the moving point `none` (`e.optionMap`), takes the section of
the mark `e i` over `w` to the section of the mark `i` over the forgotten curve. -/
theorem forget_optionMap_markSection (e : L' ↪ L) (h : 3 ≤ Fintype.card L') (i : L')
    (w : Moduli L) :
    forget e.optionMap (Fintype.le_card_option_of_le_card h) (markSection (e i) w) =
      markSection i (forget e h w) := by
  ext q
  rw [forget_apply]
  by_cases hq : Injective fun k ↦ (q k).getD i
  · have hq' : Injective fun k ↦ ((q.trans e.optionMap) k).getD (e i) := by
      convert e.injective.comp hq using 2 with k
      simp only [Embedding.trans_apply, comp_apply]
      cases q k <;> simp
    rw [markSection_apply_of_injective _ _ hq', markSection_apply_of_injective _ _ hq,
      forget_apply]
    refine congrArg _ (Embedding.ext fun k ↦ ?_)
    simp only [Embedding.trans_apply, Embedding.coeFn_mk]
    cases q k <;> simp
  · obtain ⟨a, b, ha, hb⟩ := q.exists_eq_none_eq_some_of_not_injective_getD hq
    rw [markSection_apply_of_eq_none_of_eq_some _ _ ha hb,
      markSection_apply_of_eq_none_of_eq_some (a := a) (b := b) _ _ (by simp [ha])
        (by simp [hb])]

omit [Fintype L] in
/-- The quadruple of labels `(none, some b, some a, some a')` of `Option L`, for pairwise distinct
labels `b`, `a`, `a'` of `L`. -/
def optionQuad (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a') : Fin 4 ↪ Option L :=
  ⟨![none, Option.some b, Option.some a, Option.some a'], Fin.cons_injective_iff.2
    ⟨by simp, Fin.injective_three_iff.2 (by simp [hba, hba', haa'])⟩⟩

omit [Fintype L] in
@[simp]
theorem coe_optionQuad (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a') :
    ⇑(optionQuad b a a' hba hba' haa') = ![none, Option.some b, Option.some a, Option.some a'] :=
  Embedding.coeFn_mk _ _

/-- The sections of distinct marks are disjoint: the cross ratio of the quadruple
`(none, some i, some j, some k)` is `∞` on the section of `i` and `1` on the section of `j`. -/
theorem disjoint_range_markSection {i j : L} (hij : i ≠ j) :
    Disjoint (range (markSection i)) (range (markSection j)) := by
  classical
  refine disjoint_left.2 ?_
  rintro _ ⟨w, rfl⟩ ⟨w', hw⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j})
    (t := Finset.univ) ((Finset.card_le_two).trans_lt (w.property.1))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  let q := optionQuad i j k hij (Ne.symm hk.1) (Ne.symm hk.2)
  have h₁ := markSection_apply_of_eq_none_of_eq_some i w (q := q) (a := 0) (b := 1)
    (by simp [q]) (by simp [q])
  have h₂ := markSection_apply_of_eq_none_of_eq_some j w' (q := q) (a := 0) (b := 2)
    (by simp [q]) (by simp [q])
  rw [← hw, h₂] at h₁
  simp at h₁

end StableCurve

end SymplecticGeometry

end
