/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GraphNeighbourhood
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Topology
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Transition
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintHomeomorph
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintSection
import SymplecticGeometry.Topology.Sets.VietorisTopology

/-!
# Pardon's sets are open in the Gromov topology

For a datum `α`, the points of the moduli space of stable maps that the zero set of the thickened
space of `{α}` gives through its footprint map are the classes of the thickened maps of `{α}`
whose vector vanishes. This file shows that the points of this zero set that land in Pardon's set
`SymplecticGeometry.StableMap.graphSet Jfam β c N` of an open set `N` form an open set, when the
chart `c` lies in a family of charts with transitions. Since the Gromov topology of the library
is the final topology of these footprint maps, Pardon's sets of open sets are open in it, and
Pardon's sets around a stable map are neighbourhoods of its class.

## Main results

* `SymplecticGeometry.StableMap.ThickenedMap.exists_graphDatum_transition`: a thickened map whose
  vectors vanish, with a transition from the chart of one of its data to a chart `c'`, gives a
  datum in `c'` of its stable map, whose points in `c'` are those of the thickened map in the
  chart of the datum, read through the map of the transition.
* `SymplecticGeometry.StableMap.isOpen_graphSet`: for a family `𝒰` of charts with transitions
  (`SymplecticGeometry.StableMap.HasTransitions`), a chart `c ∈ 𝒰 ℓ` and an open set `N` of
  graphs in `c`, `graphSet Jfam β c N` is open in the moduli space.
* `SymplecticGeometry.StableMap.graphSet_mem_nhds`: for a datum `d` in `c` of a stable map `x`
  and a neighbourhood `N` of its graph, `graphSet Jfam β c N` is a neighbourhood of the class of
  `x`.

## Proof
Let `x₀` represent a point of the preimage, and let `d₀` be a datum of its stable map in `c` whose
graph lies in `N`. The extra marks of `d₀`, read in the chart of `α`, give a position of new marks
over `(x₀.presentation α).b`; it is continued over a neighbourhood of `(x₀.presentation α).b` in the
base (`CurveChart.exists_contMDiffOn_mem_newMarkPositions`). A transition from the chart of `α`,
with these new marks, to `c` (`HasTransitions.transition`), through the arrow made of the inverse of
`x₀.newMarkingIso` and the arrow of `d₀`, then gives a datum in `c` at every nearby point: the arrow
`x.newMarkingIso` followed by the arrow of the transition
(`ThickenedMap.exists_graphDatum_transition`). Its graph is the image of the image of `x` in the
chart of `α` under the continuous map of the transition (`CurveChart.Transition.fibreMap`,
`CurveChart.Transition.continuous_fibreMap_comp`), so it depends continuously on the point
(`TopologicalSpace.Compacts.continuousAt_of_coe_eq_image_of_continuousWithinAt`), and at `x₀` it is
the graph of `d₀` (`CurveChart.Transition.fibreHomeomorph_iso_center`). The construction of the
arrow at `x₀` is that of `PresentedMap.exists_transition_newMarkingIso`, with a continued position
of new marks in place of the points over a divisor, and the continuity of the graph follows the
proof of `thickened.continuousAt_extend`, with which it shares
`CurveChart.Transition.continuous_fibreMap_comp`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.1.3, and the proof of Theorem 9.2.10 for
  the transitions.
-/

public section

open scoped Manifold ContDiff Topology
open CategoryTheory TauCeti TauCeti.NodalGluing

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M P : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Jfam : P → SmoothAlmostComplexStructure I M} {g n : ℕ}
  {β : secondHomology M}

/-- **A datum of the stable map of a thickened map through a transition.** Let `x` be a thickened
map whose vectors all vanish, `α` one of its data, and `t` a transition from the chart of `α` to a
chart `c'` with `r` extra marks, whose open set contains the position `((x.presentation α).b, ζ)` of
new marks. Then the stable map of `x` has a datum in `c'`, made of the marking of `x` by the points
over the new marks `ζ` and of the arrow `x.newMarkingIso` followed by the arrow of `t` there. Its
parameter is that of `x`, and its graph pairs `x.u w`, for each point `w` of the normalization, with
the image under the map of `t` of the point of `w` in the chart of `α`. -/
theorem ThickenedMap.exists_graphDatum_transition {A : Finset (Datum I M g n)}
    (x : ThickenedMap Jfam β A) (α : A)
    (hz : ∀ a : A, a.val ∉ (∅ : Finset (Datum I M g n)) → x.e a = 0)
    (hfin : Finite (Aut (x.restrict (Finset.empty_subset A) hz))) {r : ℕ}
    {c' : CurveChart g n r} {b₀ : α.val.chart.B} {y₀ : Fin r → α.val.chart.Y}
    {h₀ : (b₀, y₀) ∈ α.val.chart.newMarkPositions r} {b'₀ : c'.B}
    {ψ₀ : α.val.chart.fibreWithMarks b₀ y₀ h₀ ⟶ c'.fibre b'₀}
    (t : α.val.chart.Transition c' b₀ y₀ h₀ b'₀ ψ₀) {ζ : Fin r → α.val.chart.Y}
    (hy : ((x.presentation α).b, ζ) ∈ α.val.chart.newMarkPositions r) (hO : ⟨_, hy⟩ ∈ t.O) :
    ∃ d : GraphDatum ((x.restrict (Finset.empty_subset A) hz).toStableMap hfin) c',
      d.graph.1 = x.p ∧ (d.graph.2 : Set (M × c'.X)) =
        Set.range fun w ↦
          (x.u w, t.fibreMap
              ⟨(⟨_, hO⟩, (x.presentation α).chartPoint w),
                  (x.presentation α).proj_chartPoint w⟩) := by
  refine ⟨⟨x.newMarking α hy, x.newMarking_point_inl α hy, t.base ⟨_, hO⟩,
    (x.newMarkingIso α hy).trans (t.iso ⟨_, hO⟩)⟩, GraphDatum.fst_graph _, ?_⟩
  rw [GraphDatum.coe_snd_graph]
  congr 1
  funext w
  refine Prod.ext rfl ?_
  -- The points of the curve of the stable map of `x` are those of `x` by the exposed definitions
  -- of `ThickenedMap.toStableMap` and `ThickenedMap.restrict`, which `rw` does not unfold, so the
  -- steps are composed as terms.
  exact (congrFun (CurveChart.Presentation.chartPoint_def _) w).trans
    ((c'.pointOf_trans _ _ w).trans ((c'.pointOf_def _ _).trans
      ((t.fibreHomeomorph_iso_eq_fibreMap ⟨_, hO⟩ (x.newMarkingIso α hy w)).trans
        (congrArg t.fibreMap (Subtype.ext (Prod.ext rfl
          (x.fibreHomeomorph_mk_newMarkingIso α hy w)))))))

variable [TopologicalSpace P]

/-- The datum `d₀` of the stable map of a point `x₀` of the zero set of `{α}`, in a chart `c` of
a family with transitions, has a counterpart at every point of an open neighbourhood `O` of the
class of `x₀`, whose graph `H` depends continuously on the point at `x₀` and is that of `d₀`
there. This is the step of `isOpen_preimage_graphSet` that carries `d₀` to the nearby points. -/
private theorem exists_graphDatum_of_mem_nhds {𝒰 : ∀ r, Set (CurveChart g n r)}
    (h𝒰 : HasTransitions 𝒰) {ℓ : ℕ} {c : CurveChart g n ℓ} (hc : c ∈ 𝒰 ℓ) {α : Datum I M g n}
    (x₀ : ThickenedMap Jfam β {α}) (hx₀ : Finite (Aut x₀))
    (hz₀ : ∀ a : ({α} : Finset (Datum I M g n)), a.val ∉ (∅ : Finset (Datum I M g n)) →
      x₀.e a = 0)
    (hfin₀ : Finite (Aut (x₀.restrict (Finset.empty_subset _) hz₀)))
    (d₀ : GraphDatum ((x₀.restrict (Finset.empty_subset _) hz₀).toStableMap hfin₀) c) :
    ∃ O : Set (thickened Jfam g n β {α}), IsOpen O ∧ ObjectProperty.IsoClasses.mk x₀ hx₀ ∈ O ∧
      ∃ H : thickened Jfam g n β {α} → P × TopologicalSpace.Compacts (M × c.X),
        ContinuousAt H (ObjectProperty.IsoClasses.mk x₀ hx₀) ∧
        H (ObjectProperty.IsoClasses.mk x₀ hx₀) = d₀.graph ∧
        ∀ (x : ThickenedMap Jfam β {α}) (hx : Finite (Aut x)),
          ObjectProperty.IsoClasses.mk x hx ∈ O →
          ∀ (hz : ∀ a : ({α} : Finset (Datum I M g n)), a.val ∉ (∅ : Finset (Datum I M g n)) →
            x.e a = 0) (hfin : Finite (Aut (x.restrict (Finset.empty_subset _) hz))),
          ∃ d : GraphDatum ((x.restrict (Finset.empty_subset _) hz).toStableMap hfin) c,
            d.graph = H (ObjectProperty.IsoClasses.mk x hx) := by
  classical
  set α' : ({α} : Finset (Datum I M g n)) := ⟨α, Finset.mem_singleton_self α⟩
  have hA : ({α} : Finset (Datum I M g n)) ≠ ∅ := (Finset.singleton_nonempty α).ne_empty
  -- The extra marks of `d₀`, read in the chart of `α`, form a position of new marks.
  set z₀ : Fin ℓ → Σ i, x₀.curve.X i := fun j ↦ d₀.marking.point (.inr j)
  have hz₀f (j : Fin ℓ) : (x₀.presentation α').φ (z₀ j) ∉ flagPointSet
      (α'.val.chart.fibre (x₀.presentation α').b).data :=
    ((x₀.presentation α').φ.apply_mem_flagPointSet_iff _).not.mpr
        (d₀.marking.point_notMem_flagPointSet _)
  set y₀ : Fin ℓ → α'.val.chart.Y :=
    fun j ↦ α'.val.chart.normalizationLift (x₀.presentation α').b ((x₀.presentation α').φ (z₀ j))
  have hy₀ (j : Fin ℓ) : (x₀.presentation α').chartPoint (z₀ j) =
      α'.val.chart.family.incl (y₀ j) := by
    rw [CurveChart.Presentation.chartPoint_apply, α'.val.chart.incl_normalizationLift _ (hz₀f j)]
  have hinj : Function.Injective y₀ := fun j k h ↦ by
    have h' := (hy₀ j).trans ((congrArg α'.val.chart.family.incl h).trans (hy₀ k).symm)
    exact Sum.inr_injective (d₀.marking.point_injective
      ((x₀.presentation α').eq_of_chartPoint_eq (d₀.marking.point_notMem_flagPointSet _) h'))
  have hzm (j : Fin ℓ) : z₀ j ∉ Set.range x₀.curve.marking.point := by
    rintro ⟨a | e, ha⟩
    · have := d₀.marking.point_injective ((d₀.marking_point_inl a).trans ha)
      exact Sum.inl_ne_inr this
    · exact e.elim
  have h₀ := x₀.mk_mem_newMarkPositions α' hinj (fun j ↦ hy₀ j) hzm
  -- The marking of `d₀` is the marking of `x₀` by the points over these new marks.
  -- The curve of the stable map of `x₀` is that of `x₀` by the exposed definitions of
  -- `ThickenedMap.toStableMap` and `ThickenedMap.restrict`, which `rw` does not unfold, so the
  -- steps on the marking of `d₀` are composed as terms.
  have hm : x₀.newMarking α' h₀ = d₀.marking := Marking.ext fun l ↦ by
    rcases l with a | k
    · exact (x₀.newMarking_point_inl α' h₀ a).trans (d₀.marking_point_inl a).symm
    · rw [PresentedMap.newMarking_point_inr]
      exact ((x₀.eq_newMarkPoint_iff α' h₀).mpr (hy₀ k)).symm
  let ι : AuxiliaryIso 𝓘(ℂ) ∞ (x₀.newMarking α' h₀) d₀.marking :=
    { toIso := Iso.refl 𝓘(ℂ) ∞ _
      perm := Equiv.refl _
      apply_inl' := fun a ↦ by rw [hm]; exact Iso.refl_apply _
      apply_inr' := fun j ↦ by rw [hm, Equiv.refl_apply]; exact Iso.refl_apply _ }
  -- The transition from the chart of `α` to `c` through the arrow of `d₀`.
  set e := (x₀.newMarkingIso α' h₀).symm.trans (ι.trans d₀.φ)
  have he (w : Σ i, x₀.curve.X i) : e.toIso (x₀.newMarkingIso α' h₀ w) = d₀.φ w := by
    rw [AuxiliaryIso.coe_toIso, AuxiliaryIso.trans_apply, AuxiliaryIso.symm_apply_apply,
      AuxiliaryIso.trans_apply]
    exact congrArg d₀.φ (Iso.refl_apply w)
  set t := h𝒰.transition hc e
  -- The continued position of new marks, and the neighbourhood where it lies in `t.O`.
  obtain ⟨V, hV, hb₀V, σ, hσ₀, hσ, hσV⟩ :=
    α'.val.chart.exists_contMDiffOn_mem_newMarkPositions h₀
  have hσc : ContinuousOn σ V := continuousOn_pi.mpr fun k ↦ (hσ k).continuousOn
  set O : Set (thickened Jfam g n β {α}) := (fun c' ↦ ((c'.toPresented _).presentation α').b) ⁻¹'
    {b | ∃ hb : b ∈ V, (⟨(b, σ b), hσV b hb⟩ : α'.val.chart.newMarkPositions ℓ) ∈ t.O}
  have hO : IsOpen O := (t.isOpen_setOf_mem_O hV (continuousOn_id.prodMk hσc) hσV).preimage
    (thickened.continuous_b_toPresented α')
  have hpos (c' : thickened Jfam g n β {α}) (hc' : c' ∈ O) :
      (((c'.toPresented _).presentation α').b, σ ((c'.toPresented _).presentation α').b) ∈
        α'.val.chart.newMarkPositions ℓ :=
    hσV _ hc'.1
  have hsO (c' : thickened Jfam g n β {α}) (hc' : c' ∈ O) : ⟨_, hpos c' hc'⟩ ∈ t.O := hc'.2
  have hc₀O : ObjectProperty.IsoClasses.mk x₀ hx₀ ∈ O := by
    rw [Set.mem_preimage, thickened.b_presentation_toPresented_mk]
    exact t.mem_setOf_mem_O_of_eq hσV hb₀V (by rw [hσ₀])
  -- The map that sends a point of the image in the chart of `α` to the chart `c`.
  set S : Set (thickened Jfam g n β {α} × (M × ((a : ({α} : Finset _)) → a.val.chart.X))) :=
    {p | p.1 ∈ O ∧ α'.val.chart.family.proj (p.2.2 α') = ((p.1.toPresented _).presentation α').b}
  let Ψ : S → M × c.X := fun p ↦ (p.val.2.1,
    t.fibreMap ⟨(⟨⟨_, hpos _ p.property.1⟩, hsO _ p.property.1⟩, p.val.2.2 α'), p.property.2⟩)
  have hΨ : Continuous Ψ :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)).prodMk
      (t.continuous_fibreMap_comp (thickened.continuous_b_toPresented α')
        (ζ := fun c' ↦ σ ((c'.toPresented _).presentation α').b)
        (hσc.comp (thickened.continuous_b_toPresented α').continuousOn
          fun c' (hc' : c' ∈ O) ↦ hc'.1) hpos hsO
          (fun q : M × ((a : ({α} : Finset _)) → a.val.chart.X) ↦ q.2 α')
        ((continuous_apply α').comp continuous_snd))
  obtain ⟨w₀⟩ : Nonempty (Σ i, x₀.curve.X i) := inferInstance
  let Ψ' (c' : thickened Jfam g n β {α}) (q : M × ((a : ({α} : Finset _)) → a.val.chart.X)) :
      M × c.X :=
    if hp : (c', q) ∈ S then Ψ ⟨(c', q), hp⟩ else (q.1, d₀.chartPoint w₀)
  have hΨ' : ContinuousOn (Function.uncurry Ψ') S :=
    continuousOn_iff_continuous_domRestrict.mpr (hΨ.congr fun p ↦
      by simp only [Set.domRestrict_apply, Function.uncurry_def, Ψ', Prod.mk.eta, p.property,
        ↓reduceDIte])
  -- At every point of `O`, a representative has a datum in `c` whose graph is the image of its
  -- image in the chart of `α` under `Ψ'`.
  have hdatum (x : ThickenedMap Jfam β {α}) (hx : Finite (Aut x))
      (hxO : ObjectProperty.IsoClasses.mk x hx ∈ O)
      (hz : ∀ a : ({α} : Finset (Datum I M g n)), a.val ∉ (∅ : Finset (Datum I M g n)) →
        x.e a = 0)
      (hfin : Finite (Aut (x.restrict (Finset.empty_subset _) hz))) :
      ∃ d : GraphDatum ((x.restrict (Finset.empty_subset _) hz).toStableMap hfin) c,
        d.graph.1 = x.p ∧ (d.graph.2 : Set (M × c.X)) =
          Ψ' (ObjectProperty.IsoClasses.mk x hx) ''
            (graph Jfam β {α} (ObjectProperty.IsoClasses.mk x hx)).2.1 := by
    set c' : thickened Jfam g n β {α} := ObjectProperty.IsoClasses.mk x hx
    have hb : ((c'.toPresented _).presentation α').b = (x.presentation α').b :=
        thickened.b_presentation_toPresented_mk x hx α'
    have hy : ((x.presentation α').b, σ (x.presentation α').b) ∈ α'.val.chart.newMarkPositions ℓ :=
        hb ▸ hpos c' hxO
    obtain ⟨d, hd₁, hd₂⟩ := x.exists_graphDatum_transition α' hz hfin t hy
      (by convert hsO c' hxO using 3 <;> rw [hb])
    refine ⟨d, hd₁, ?_⟩
    rw [hd₂, graph_mk, PresentedMap.fst_snd_graph, PresentedMap.coe_chartImage, ← Set.range_comp]
    congr 1
    funext w
    have hS : (c', (x.u w, fun a ↦ (x.presentation a).chartPoint w)) ∈ S :=
      ⟨hxO, by rw [(x.presentation α').proj_chartPoint, hb]⟩
    simp only [Function.comp_apply, Ψ', hS, ↓reduceDIte, Ψ]
    refine Prod.ext rfl (congrArg t.fibreMap (Subtype.ext (Prod.ext ?_ rfl)))
    exact Subtype.ext (Subtype.ext (by simp only [hb]))
  -- The images under `Ψ'` of the images in the chart of `α` are compact on `O`, and depend
  -- continuously on the point at `x₀`.
  set K : thickened Jfam g n β {α} →
      TopologicalSpace.Compacts (M × ((a : ({α} : Finset _)) → a.val.chart.X)) :=
    fun c' ↦ (graph Jfam β {α} c').2.1
  have hKS (c' : thickened Jfam g n β {α}) (hc' : c' ∈ O) : ∀ q ∈ K c', (c', q) ∈ S :=
    fun _ hq ↦ ⟨hc', PresentedMap.proj_eq_b_of_mem _ α'
      ((thickened.chartImage_toPresented c').symm ▸ hq)⟩
  have hcpt (c' : thickened Jfam g n β {α}) (hc' : c' ∈ O) : IsCompact (Ψ' c' '' K c') :=
    (K c').isCompact.image_of_continuousOn (hΨ'.comp (Continuous.prodMk_right c').continuousOn
      (hKS c' hc'))
  let G (c' : thickened Jfam g n β {α}) : TopologicalSpace.Compacts (M × c.X) :=
    if h : IsCompact (Ψ' c' '' K c') then ⟨_, h⟩ else ⊥
  have hGO (c' : thickened Jfam g n β {α}) (hc' : c' ∈ O) :
      (G c' : Set (M × c.X)) = Ψ' c' '' K c' := by
    simp only [G, hcpt c' hc', ↓reduceDIte, TopologicalSpace.Compacts.coe_mk]
  have hOn : O ∈ 𝓝 (ObjectProperty.IsoClasses.mk x₀ hx₀ : thickened Jfam g n β {α}) :=
    hO.mem_nhds hc₀O
  have hGc : ContinuousAt G (ObjectProperty.IsoClasses.mk x₀ hx₀) :=
    TopologicalSpace.Compacts.continuousAt_of_coe_eq_image_of_continuousWithinAt
      ((continuous_fst_snd_graph hA).continuousAt) (Filter.mem_of_superset hOn hKS)
      (fun q hq ↦ hΨ'.continuousWithinAt (hKS _ hc₀O q hq)) (Filter.mem_of_superset hOn hGO)
  set H : thickened Jfam g n β {α} → P × TopologicalSpace.Compacts (M × c.X) :=
    fun c' ↦ (thickened.param _ c', G c')
  have hHc : ContinuousAt H (ObjectProperty.IsoClasses.mk x₀ hx₀) :=
    (thickened.continuous_param_of_ne_empty hA).continuousAt.prodMk hGc
  -- At `x₀`, this is the graph of `d₀`.
  have hH₀ : H (ObjectProperty.IsoClasses.mk x₀ hx₀) = d₀.graph := by
    refine Prod.ext ((thickened.param_mk x₀ hx₀).trans (GraphDatum.fst_graph d₀).symm)
      (TopologicalSpace.Compacts.ext ?_)
    rw [hGO _ hc₀O, GraphDatum.coe_snd_graph]
    simp only [K]
    rw [graph_mk, PresentedMap.fst_snd_graph, PresentedMap.coe_chartImage,
      ← Set.range_comp]
    congr 1
    funext w
    have hS : ((ObjectProperty.IsoClasses.mk x₀ hx₀ : thickened Jfam g n β {α}),
        (x₀.u w, fun a ↦ (x₀.presentation a).chartPoint w)) ∈ S :=
      ⟨hc₀O, by
        rw [(x₀.presentation α').proj_chartPoint, thickened.b_presentation_toPresented_mk]⟩
    simp only [Function.comp_apply, Ψ', hS, ↓reduceDIte, Ψ]
    refine congrArg (Prod.mk _) (Eq.symm ?_)
    refine (d₀.chartPoint_apply w).trans ?_
    rw [← he w, ← t.fibreHomeomorph_iso_center, t.fibreHomeomorph_iso_eq_fibreMap]
    refine congrArg t.fibreMap (Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_))
    · simp only [thickened.b_presentation_toPresented_mk, hσ₀]
    · exact x₀.fibreHomeomorph_mk_newMarkingIso α' h₀ w
  refine ⟨O, hO, hc₀O, H, hHc, hH₀, fun x hx hxO hz hfin ↦ ?_⟩
  obtain ⟨d, hd₁, hd₂⟩ := hdatum x hx hxO hz hfin
  refine ⟨d, Prod.ext ?_ (TopologicalSpace.Compacts.ext ?_)⟩
  · rw [hd₁]
    exact (thickened.param_mk x hx).symm
  · rw [hd₂, hGO _ hxO]

/-- **Pardon's sets pull back to open sets of the zero set of one datum.** Let `𝒰` be a family
of charts of curves with transitions, `c ∈ 𝒰 ℓ` a chart with `ℓ` extra marks, and `N` an open
set of pairs of a parameter and a compact subset of `M × c.X`. For every thickening datum `α`,
the points of the zero set of the thickened space of `{α}` whose image in the moduli space, under
the footprint map of `∅ ⊆ {α}` followed by `thickenedEmptyEquiv`, lies in Pardon's set
`graphSet Jfam β c N` form an open set.

The datum of a point need not be rigid, and the chart of `α` need not lie in `𝒰`. -/
private theorem isOpen_preimage_graphSet {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰)
    {ℓ : ℕ} {c : CurveChart g n ℓ} (hc : c ∈ 𝒰 ℓ) (α : Datum I M g n)
    {N : Set (P × TopologicalSpace.Compacts (M × c.X))} (hN : IsOpen N) :
    IsOpen ((fun z ↦ thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset {α}) z)) ⁻¹'
      graphSet Jfam β c N) := by
  -- The image of a point of the zero set, through a representative.
  have himage (x : ThickenedMap Jfam β {α}) (hx : Finite (Aut x))
      (hz : ObjectProperty.IsoClasses.mk x hx ∈
        kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) ∅ {α}) :
      thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset {α}) ⟨_, hz⟩) =
        Groupoid.IsoClasses.mk
          ((x.restrict (Finset.empty_subset _) (mk_mem_kuranishiZeroSet_iff.mp hz)).toStableMap
          (ThickenedMap.finite_aut_restrict _ _ hx)) := by
    rw [footprintMap_mk, thickenedEmptyEquiv_mk]
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨c₀, hc₀⟩ hmem
  induction c₀ using ObjectProperty.IsoClasses.ind with | h x₀ hx₀ => ?_
  rw [Set.mem_preimage, himage, mk_mem_graphSet_iff] at hmem
  obtain ⟨d₀, hd₀⟩ := hmem
  obtain ⟨O, hO, hc₀O, H, hHc, hH₀, hdatum⟩ := exists_graphDatum_of_mem_nhds h𝒰 hc x₀ hx₀ _ _ d₀
  -- An open neighbourhood of the class of `x₀` in `O` on which `H` lies in `N`.
  obtain ⟨U, hUsub, hU, hc₀U⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hO.mem_nhds hc₀O) (hHc.preimage_mem_nhds (hN.mem_nhds (hH₀ ▸ hd₀))))
  refine ⟨Subtype.val ⁻¹' U, ?_, continuous_subtypeVal.isOpen_preimage U hU, hc₀U⟩
  rintro ⟨c', hz'⟩ hc'U
  induction c' using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [Set.mem_preimage, himage]
  obtain ⟨d, hd⟩ := hdatum x hx (hUsub hc'U).1 _ _
  exact mk_mem_graphSet d (hd ▸ (hUsub hc'U).2)

/-- **Pardon's sets of open sets are open in the Gromov topology.** Let `𝒰` be a family of charts
of curves with transitions, `c ∈ 𝒰 ℓ` a chart with `ℓ` extra marks, and `N` an open set of pairs
of a parameter and a compact subset of `M × c.X`. Then Pardon's set `graphSet Jfam β c N` is
open in the moduli space of stable maps. -/
theorem isOpen_graphSet {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰) {ℓ : ℕ}
    {c : CurveChart g n ℓ} (hc : c ∈ 𝒰 ℓ) {N : Set (P × TopologicalSpace.Compacts (M × c.X))}
    (hN : IsOpen N) : IsOpen (graphSet Jfam β c N) :=
  isOpen_moduli_iff.mpr fun α ↦ isOpen_preimage_graphSet h𝒰 hc α hN

/-- **Pardon's sets are neighbourhoods in the Gromov topology.** Let `𝒰` be a family of charts of
curves with transitions, `c ∈ 𝒰 ℓ` a chart with `ℓ` extra marks, `x` a stable map and `d` a datum
of `x` in `c`. For every neighbourhood `N` of the graph of `d`, Pardon's set
`graphSet Jfam β c N` is a neighbourhood of the class of `x` in the moduli space of stable maps.

This is one inclusion of the agreement of the Gromov topology with the neighbourhood base of
[Pardon2016], Definition 9.1.3. The datum `d` need not be rigid. -/
theorem graphSet_mem_nhds {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰) {ℓ : ℕ}
    {c : CurveChart g n ℓ} (hc : c ∈ 𝒰 ℓ) {x : StableMap Jfam g n β} (d : GraphDatum x c)
    {N : Set (P × TopologicalSpace.Compacts (M × c.X))} (hN : N ∈ 𝓝 d.graph) :
    graphSet Jfam β c N ∈ 𝓝 (Groupoid.IsoClasses.mk x) := by
  obtain ⟨N', hN'N, hN', hdN'⟩ := mem_nhds_iff.mp hN
  exact Filter.mem_of_superset ((isOpen_graphSet h𝒰 hc hN').mem_nhds (mk_mem_graphSet d hdN'))
    (graphSet_mono hN'N)

end StableMap

end SymplecticGeometry

end
