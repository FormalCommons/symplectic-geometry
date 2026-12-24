/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.ChartPresentation
public import Mathlib.Topology.Sets.VietorisTopology
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford

/-!
# Graphs of stable maps in a chart of curves, and Pardon's neighbourhood sets

Pardon describes the Gromov topology of the moduli space of stable maps by a neighbourhood base
at each point ([Pardon2016], Definition 9.1.3): add marks to the domain of a stable map until its
marked curve has no automorphism but the identity, look at the graph of the map in the product of
the target with the universal curve, and take the stable maps whose graph, for some choice of
marks, is close to it in the Hausdorff (Vietoris) topology, with a close parameter. This file
defines these sets, with the universal curve read through a chart of curves
(`SymplecticGeometry.CurveChart`).

## Main definitions

* `SymplecticGeometry.StableMap.GraphDatum x c`: for a stable map `x` and a chart
  `c : CurveChart g n ℓ`, a presentation of the curve of `x` in `c`
  (`SymplecticGeometry.CurveChart.Presentation`, `StableMap/ChartPresentation.lean`): a marking
  of the curve of `x` by `Fin n ⊕ Fin ℓ` that extends the marks of `x`, a point `b` of the base
  of `c`, and an arrow `φ` from the curve so marked to the fibre of `c` over `b`, with its points
  in the chart (`SymplecticGeometry.CurveChart.Presentation.chartPoint`). The arrows of
  `TauCeti.NodalGluing.AuxiliaryIso` may permute the `ℓ` extra marks.
* `SymplecticGeometry.StableMap.GraphDatum.IsRigid`: the curve marked by such a datum has no
  automorphism other than the identity that fixes each of its marks, the extra ones one by one
  (`TauCeti.NodalGluing.AuxiliaryAut.ordered`). This is Pardon's condition on the extra marks.
* `SymplecticGeometry.StableMap.GraphDatum.graph`: the parameter of `x` together with the image of
  the normalization of its curve under `z ↦ (x.u z, point of φ z in c.X)`, a point of
  `P × TopologicalSpace.Compacts (M × c.X)`.
* `SymplecticGeometry.StableMap.graphSet Jfam β c N`: for a chart `c` and a set
  `N ⊆ P × TopologicalSpace.Compacts (M × c.X)`, the points of the moduli space with a
  representative and a datum in `c` whose graph lies in `N`. For `N` a neighbourhood of the graph
  of a rigid datum of `x`, this is Pardon's set around the class of `x`.

## Main results

* `SymplecticGeometry.StableMap.GraphDatum.graph_transport`: carrying a datum along an arrow of
  stable maps (`SymplecticGeometry.StableMap.GraphDatum.transport`) does not change its graph,
  and `SymplecticGeometry.StableMap.GraphDatum.isRigid_transport_iff`: nor whether it is rigid.
  Hence `SymplecticGeometry.StableMap.mk_mem_graphSet_iff`: the class of `x` lies in
  `graphSet Jfam β c N` exactly when `x` itself has a datum in `c` whose graph lies in `N`.
* `SymplecticGeometry.StableMap.mk_mem_graphSet_of_mem_nhds`: the class of `x` lies in each set
  built from a neighbourhood of the graph of a datum of `x`.
* `SymplecticGeometry.StableMap.graphSet_mono`: the sets are monotone in `N`.
* `SymplecticGeometry.StableMap.IsUnfoldingCover.exists_graphDatum_isRigid`: for a cover of the
  stable curves by charts with unfoldings, such as the family of all charts under the
  Deligne–Mumford hypothesis, every stable map has a rigid datum in a chart of the cover that has
  unfoldings.

## Comparison with the source

Pardon's extra marks are ordered, and his graph lies in the universal curve over
$\overline{\mathcal M}_{g,n+\ell}$. A chart `CurveChart g n ℓ` is a chart of the quotient by the
permutations of the extra marks, and an arrow `φ` of a datum may permute them. This does not
change the sets: relabelling the extra marks of a datum along the permutation of `φ`
(`SymplecticGeometry.CurveChart.Presentation.relabel`) gives a datum whose arrow fixes every label,
with the same graph (`SymplecticGeometry.StableMap.GraphDatum.graph_relabel`), and which is rigid
exactly when the first is (`SymplecticGeometry.StableMap.GraphDatum.isRigid_relabel_iff`). So a
rigid datum gives a rigid datum with ordered extra marks, as Pardon asks, and the same graph. The
graph lies in the total space of one chart, not in the universal curve; that these sets, for rigid
data, form a base of neighbourhoods of the Gromov topology is a theorem of its own.

The points in the chart come from `SymplecticGeometry.CurveChart.pointOf`, as for thickened maps.
The compact part of the graph, and the proof that an arrow of stable maps does not change it,
adapt `SymplecticGeometry.StableMap.PresentedMap.chartImage` and
`SymplecticGeometry.StableMap.ThickenedMap.chartImage_eq_of_hom` to one chart.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.1.3.
-/

public section

open scoped Manifold ContDiff Topology
open CategoryTheory TauCeti TauCeti.NodalGluing

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M P : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {Jfam : P → SmoothAlmostComplexStructure I M} {g n ℓ : ℕ} {β : secondHomology M}

/-- **Pardon's data at a stable map in a chart of curves** ([Pardon2016], Definition 9.1.3): for a
stable map `x` and a chart `c` of curves of genus `g` with `n` ordered and `ℓ` extra marks, a
presentation of the curve of `x` in `c` (`SymplecticGeometry.CurveChart.Presentation`): a marking
of the curve of `x` by `Fin n ⊕ Fin ℓ` whose first `n` marks are those of `x`, a point `b` of the
base of `c`, and an arrow `φ` from the curve of `x` with this marking to the fibre of `c` over
`b`. The arrow may permute the `ℓ` extra marks. -/
abbrev GraphDatum (x : StableMap Jfam g n β) (c : CurveChart g n ℓ) : Type :=
  c.Presentation x.curve

namespace GraphDatum

variable {x y : StableMap Jfam g n β} {c : CurveChart g n ℓ}

/-- **Pardon's condition on the extra marks**: the curve of the stable map, marked by the datum,
has no automorphism other than the identity that fixes each of its marks, the extra marks one by
one. -/
def IsRigid (d : GraphDatum x c) : Prop :=
  Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ d.marking)

theorem isRigid_def (d : GraphDatum x c) :
    d.IsRigid ↔ Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ d.marking) :=
  Iff.rfl

variable (d : GraphDatum x c)

/-- **The graph of a stable map with Pardon's data**: its parameter, together with the image of
the normalization of its curve under the map and the point in the chart,
`w ↦ (x.u w, d.chartPoint w)`, a compact subset of `M × c.X` since the normalization is compact. -/
noncomputable def graph : P × TopologicalSpace.Compacts (M × c.X) :=
  (x.p, ⟨Set.range fun w ↦ (x.u w, d.chartPoint w),
    isCompact_range (x.continuous_u.prodMk d.continuous_chartPoint)⟩)

@[simp]
theorem fst_graph : d.graph.1 = x.p :=
  (rfl)

@[simp]
theorem coe_snd_graph :
    (d.graph.2 : Set (M × c.X)) = Set.range fun w ↦ (x.u w, d.chartPoint w) :=
  (rfl)

/-- The points of the compact part of the graph are the pairs `(x.u w, d.chartPoint w)`. -/
theorem mem_snd_graph_iff {q : M × c.X} :
    q ∈ d.graph.2 ↔ ∃ w, (x.u w, d.chartPoint w) = q :=
  Set.mem_range

/-! ### Relabelling the extra marks

Relabelling the extra marks of a datum along the permutation of its arrow
(`SymplecticGeometry.CurveChart.Presentation.relabel`) gives a datum whose arrow fixes every
label. Neither the graph (`graph_relabel`) nor rigidity (`isRigid_relabel_iff`) changes, so data
whose arrows permute the extra marks give no other sets than those whose arrows fix them. -/

/-- **Relabelling a datum does not change its graph.** -/
@[simp]
theorem graph_relabel : graph d.relabel = d.graph := by
  refine Prod.ext ((fst_graph d.relabel).trans d.fst_graph.symm) (TopologicalSpace.Compacts.ext ?_)
  rw [coe_snd_graph, coe_snd_graph, CurveChart.Presentation.chartPoint_relabel]

/-- **Relabelling a datum does not change whether it is rigid**: the relabelling arrow
identifies the automorphisms that fix every mark. -/
@[simp]
theorem isRigid_relabel_iff : IsRigid d.relabel ↔ d.IsRigid := by
  rw [isRigid_def, isRigid_def, CurveChart.Presentation.marking_relabel]
  exact (AuxiliaryIso.reindexPerm 𝓘(ℂ) ∞ d.marking d.φ.perm).subsingleton_ordered_congr.symm

/-! ### Carrying a datum along an arrow of stable maps -/

/-- **A datum carried along an arrow of stable maps** `f : x ⟶ y`: the presentation carried
along the isomorphism of curves of `f` (`SymplecticGeometry.CurveChart.Presentation.map`). -/
noncomputable def transport (f : x ⟶ y) : GraphDatum y c :=
  d.map ((homToElements f).hom : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)

variable (f : x ⟶ y)

theorem transport_def :
    d.transport f =
      d.map ((homToElements f).hom : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) :=
  (rfl)

/-- **Carrying a datum along an arrow of stable maps does not change its graph.** -/
@[simp]
theorem graph_transport : (d.transport f).graph = d.graph := by
  let e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking := (homToElements f).hom
  refine Prod.ext (p_eq_of_hom f).symm (TopologicalSpace.Compacts.ext ?_)
  rw [coe_snd_graph, coe_snd_graph, ← (EquivLike.surjective e).range_comp, transport_def]
  congr 1
  funext w
  simp only [Function.comp_apply, e, SmoothNodalMap.u_map_hom_apply,
    CurveChart.Presentation.chartPoint_map_apply]

/-- **Carrying a datum along an arrow of stable maps does not change whether it is rigid**:
conjugation by the isomorphism of curves identifies the automorphisms that fix every mark. -/
@[simp]
theorem isRigid_transport_iff : (d.transport f).IsRigid ↔ d.IsRigid := by
  rw [isRigid_def, isRigid_def, transport_def, CurveChart.Presentation.marking_map]
  exact (AuxiliaryIso.ofMap _ d.marking).subsingleton_ordered_congr.symm

end GraphDatum

/-! ### Pardon's neighbourhood sets -/

variable (Jfam β) in
/-- **Pardon's sets** ([Pardon2016], Definition 9.1.3): for a chart `c` of curves with `ℓ` extra
marks and a set `N` of pairs of a parameter and a compact subset of `M × c.X`, the points of the
moduli space of stable maps that have a representative with a datum in the chart `c`
(`SymplecticGeometry.StableMap.GraphDatum`) whose graph lies in `N`. Around the class of a stable
map `x`, Pardon's sets are those where `N` is a neighbourhood of the graph of a rigid datum of
`x` (`SymplecticGeometry.StableMap.GraphDatum.IsRigid`). -/
def graphSet (c : CurveChart g n ℓ) (N : Set (P × TopologicalSpace.Compacts (M × c.X))) :
    Set (moduli Jfam g n β) :=
  {y | ∃ (x : StableMap Jfam g n β) (d : GraphDatum x c),
    Groupoid.IsoClasses.mk x = y ∧ d.graph ∈ N}

variable {c : CurveChart g n ℓ} {N N' : Set (P × TopologicalSpace.Compacts (M × c.X))}

theorem mem_graphSet_iff {y : moduli Jfam g n β} :
    y ∈ graphSet Jfam β c N ↔
      ∃ (x : StableMap Jfam g n β) (d : GraphDatum x c),
        Groupoid.IsoClasses.mk x = y ∧ d.graph ∈ N :=
  Iff.rfl

/-- The class of a stable map lies in Pardon's set of `N` as soon as it has a datum whose graph
lies in `N`. -/
theorem mk_mem_graphSet {x : StableMap Jfam g n β} (d : GraphDatum x c) (h : d.graph ∈ N) :
    Groupoid.IsoClasses.mk x ∈ graphSet Jfam β c N :=
  ⟨x, d, rfl, h⟩

/-- **The class of a stable map lies in Pardon's set of every neighbourhood of its graph.** -/
theorem mk_mem_graphSet_of_mem_nhds [TopologicalSpace P] {x : StableMap Jfam g n β}
    (d : GraphDatum x c) (hN : N ∈ 𝓝 d.graph) :
    Groupoid.IsoClasses.mk x ∈ graphSet Jfam β c N :=
  mk_mem_graphSet d (mem_of_mem_nhds hN)

/-- The class of a stable map lies in Pardon's set of `N` exactly when the stable map itself has
a datum whose graph lies in `N`: data can be carried along arrows of stable maps without changing
their graphs (`SymplecticGeometry.StableMap.GraphDatum.graph_transport`). -/
theorem mk_mem_graphSet_iff {x : StableMap Jfam g n β} :
    Groupoid.IsoClasses.mk x ∈ graphSet Jfam β c N ↔ ∃ d : GraphDatum x c, d.graph ∈ N := by
  refine ⟨fun ⟨x', d, hx, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ mk_mem_graphSet d hd⟩
  obtain ⟨f⟩ := Groupoid.IsoClasses.mk_eq_mk_iff.mp hx
  exact ⟨d.transport f, (d.graph_transport f).symm ▸ hd⟩

/-- **Pardon's sets are monotone** in the set of graphs. -/
theorem graphSet_mono (h : N ⊆ N') : graphSet Jfam β c N ⊆ graphSet Jfam β c N' :=
  fun _ ⟨x, d, hx, hd⟩ ↦ ⟨x, d, hx, h hd⟩

/-! ### Existence of rigid data in a chart with unfoldings -/

/-- **Every stable map has rigid data in a chart with unfoldings.** Let `𝒰` be a family of charts
of stable curves that covers them by charts with unfoldings (`StableMap.IsUnfoldingCover`), as
the family of all charts does under `StableMap.DeligneMumfordHypothesis g n`
(`StableMap.DeligneMumfordHypothesis.isUnfoldingCover_univ`). Then a stable map `x` has, for some
number `ℓ` of extra marks, a datum (`SymplecticGeometry.StableMap.GraphDatum`) in a chart of
`unfoldableCharts 𝒰 ℓ`, a chart of `𝒰 ℓ` with unfoldings, and this datum is rigid: the curve of
`x` with its marks and the `ℓ` extra ones has no automorphism other than the identity that fixes
each mark.

The extra marks are, first, points that make the domain stable
(`IsPrestableDomain.exists_marking_point_inl_eq_and_isStableDomainCurve`), then further points
that leave no automorphism (`IsStableDomainCurve.exists_reindex_eq_and_subsingleton_ordered`),
which is possible since the cover leaves finitely many
(`StableMap.IsUnfoldingCover.finite_auxiliaryAut`); the chart and the arrow come from the cover
(`StableMap.IsUnfoldingCover.exists_auxiliaryIso`). These are the data at which [Pardon2016],
Definition 9.1.3, centres its neighbourhoods, with its universal curve read through a chart. -/
theorem IsUnfoldingCover.exists_graphDatum_isRigid {𝒰 : ∀ r, Set (CurveChart g n r)}
    (h𝒰 : IsUnfoldingCover 𝒰) (x : StableMap Jfam g n β) :
    ∃ (ℓ : ℕ) (c : CurveChart g n ℓ), c ∈ unfoldableCharts 𝒰 ℓ ∧
      ∃ d : GraphDatum x c, d.IsRigid := by
  -- Marks that make the domain stable; the stable curve so marked has finitely many
  -- automorphisms.
  obtain ⟨r, m', hm', hC⟩ :=
    x.isPrestableDomain.exists_marking_point_inl_eq_and_isStableDomainCurve
  have := h𝒰.finite_auxiliaryAut hC
  -- More marks that leave no automorphism, and a chart through the curve with all the marks.
  obtain ⟨s, m'', hm'', hC', hrig⟩ := hC.exists_reindex_eq_and_subsingleton_ordered
  obtain ⟨c, hc, b, ⟨φ⟩⟩ := h𝒰.exists_auxiliaryIso hC'
  refine ⟨r + s, c, hc, ⟨m'', fun i ↦ ?_, b, φ⟩, hrig⟩
  rw [← hm' i]
  simpa [Marking.point_reindex] using congrArg (Marking.point · (.inl i)) hm''

end StableMap

end SymplecticGeometry

end
