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
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
import SymplecticGeometry.Logic.Embedding.Extend
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Logic.Embedding.Set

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

## Main definitions

* `SymplecticGeometry.StableCurve.crossRatios`: the cross ratios of a configuration.
* `SymplecticGeometry.StableCurve.moduliSet`, `SymplecticGeometry.StableCurve.Moduli`: the space
  of stable genus-zero curves with marks labelled by `L`.
* `SymplecticGeometry.StableCurve.smoothLocus`: the points given by configurations.
* `SymplecticGeometry.StableCurve.forget`: the map that forgets marked points.
* `SymplecticGeometry.StableCurve.proj`, `SymplecticGeometry.StableCurve.markSection`: the
  projection of the universal curve and the sections given by the marks.

## Main results

* `SymplecticGeometry.StableCurve.crossRatios_smul`: the cross ratios are invariant under
  Möbius maps.
* `SymplecticGeometry.StableCurve.moduliSet_eq_empty_iff`: the space is empty exactly when there
  are fewer than three labels.
* `SymplecticGeometry.StableCurve.dense_smoothLocus`: the configurations are dense.
* `SymplecticGeometry.StableCurve.surjective_forget`: forgetting marked points is surjective.
* `SymplecticGeometry.StableCurve.proj_markSection`: the marks give sections of the universal
  curve.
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

@[fun_prop]
theorem continuous_proj (h : 3 ≤ Fintype.card L) : Continuous (proj h) :=
  continuous_forget _ h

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
/-- If replacing `none` by `i` in a quadruple `q` of distinct labels of `Option L` does not give
distinct labels, then `q` has `none` and `some i` at two distinct positions. -/
private theorem exists_eq_none_eq_some_of_not_injective {i : L} {q : Fin 4 ↪ Option L}
    (h : ¬Injective fun k ↦ (q k).getD i) : ∃ a b, q a = none ∧ q b = Option.some i := by
  simp only [Injective, not_forall] at h
  obtain ⟨k, l, hkl, hne⟩ := h
  have hq := q.injective.ne hne
  cases hk : q k with
  | none =>
    cases hl : q l with
    | none => exact absurd (hk.trans hl.symm) hq
    | some y => exact ⟨k, l, hk, by simp_all⟩
  | some x =>
    cases hl : q l with
    | none => exact ⟨l, k, hl, by simp_all⟩
    | some y => exact absurd (by simp_all) hq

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
  have hev : ∀ᶠ z in 𝓝[≠] (p i), z ∉ range p := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((finite_range p).sdiff.isClosed.compl_mem_nhds fun h ↦ h.2 (mem_singleton _))]
      with z hz hz' hzp
    exact absurd ⟨hzp, hz⟩ hz'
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
      have hc := (continuousOn_crossRatio_of_pairwise_ne (𝕜 := ℂ)).continuousAt
        (((isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)).inter
          ((isOpen_ne_fun (continuous_apply 0) (continuous_apply 2)).inter
            (isOpen_ne_fun (continuous_apply 1) (continuous_apply 2)))).mem_nhds
          (x := fun k ↦ p ((q k).getD i))
          ⟨hp.ne (by decide), hp.ne (by decide), hp.ne (by decide)⟩)
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).comp hq
    · obtain ⟨a, b, ha, hb⟩ := exists_eq_none_eq_some_of_not_injective h
      have hab : a ≠ b := fun hab ↦ by simp [hab, hb] at ha
      have hinj : InjOn (fun k ↦ p ((q k).getD i)) {a}ᶜ := by
        intro k hk l hl hkl
        have hk' : q k ≠ none := fun h' ↦ hk (q.injective (h'.trans ha.symm))
        have hl' : q l ≠ none := fun h' ↦ hl (q.injective (h'.trans ha.symm))
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk'
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hl'
        simp only [hx, hy, Option.getD_some, p.injective.eq_iff] at hkl
        exact q.injective (hx.trans (hkl ▸ hy.symm))
      rw [markSectionFun_of_eq_none_of_eq_some ha hb]
      exact (tendsto_crossRatio_crossRatioOfPair hab (by simp [ha, hb]) hinj).comp hq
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
  ⟨markSectionFun i w, by have := w.property.1; rw [Fintype.card_option]; omega,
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
  rw [proj_def, forget_apply, markSection_apply_of_injective i w (by simpa using q.injective)]
  simp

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
  let q : Fin 4 ↪ Option L := ⟨![none, Option.some i, Option.some j, Option.some k], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have h₁ := markSection_apply_of_eq_none_of_eq_some i w (q := q) (a := 0) (b := 1) rfl rfl
  have h₂ := markSection_apply_of_eq_none_of_eq_some j w' (q := q) (a := 0) (b := 2) rfl rfl
  rw [← hw, h₂] at h₁
  simp at h₁

end StableCurve

end SymplecticGeometry

end
