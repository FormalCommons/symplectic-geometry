/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import Mathlib.Topology.Sets.VietorisTopology
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic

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
  `c : CurveChart g n ℓ`, a marking of the curve of `x` by `Fin n ⊕ Fin ℓ` that extends the marks
  of `x`, a point `b` of the base of `c`, and an arrow `φ` from the curve so marked to the fibre of
  `c` over `b`. The arrows of `TauCeti.NodalGluing.AuxiliaryIso` may permute the `ℓ` extra marks.
* `SymplecticGeometry.StableMap.GraphDatum.IsRigid`: the curve marked by such a datum has no
  automorphism other than the identity that fixes each of its marks, the extra ones one by one
  (`TauCeti.NodalGluing.AuxiliaryAut.ordered`). This is Pardon's condition on the extra marks.
* `SymplecticGeometry.StableMap.GraphDatum.graph`: the parameter of `x` together with the image of
  the normalization of its curve under `z ↦ (x.u z, point of φ z in c.X)`, a point of
  `P × TopologicalSpace.Compacts (M × c.X)`.
* `SymplecticGeometry.StableMap.graphSet c N`: for a chart `c` and a set
  `N ⊆ P × TopologicalSpace.Compacts (M × c.X)`, the points of the moduli space with a
  representative and a datum in `c` whose graph lies in `N`. For `N` a neighbourhood of the graph
  of a rigid datum of `x`, this is Pardon's set around the class of `x`.

## Main results

* `SymplecticGeometry.StableMap.GraphDatum.graph_transport`: carrying a datum along an arrow of
  stable maps (`SymplecticGeometry.StableMap.GraphDatum.transport`) does not change its graph,
  and `SymplecticGeometry.StableMap.GraphDatum.isRigid_transport_iff`: nor whether it is rigid.
  Hence `SymplecticGeometry.StableMap.mk_mem_graphSet_iff`: the class of `x` lies in
  `graphSet c N` exactly when `x` itself has a datum in `c` whose graph lies in `N`.
* `SymplecticGeometry.StableMap.mk_mem_graphSet_of_mem_nhds`: the class of `x` lies in each set
  built from a neighbourhood of the graph of a datum of `x`.
* `SymplecticGeometry.StableMap.graphSet_mono`: the sets are monotone in `N`.

## Comparison with the source

Pardon's extra marks are ordered, and his graph lies in the universal curve over
$\overline{\mathcal M}_{g,n+\ell}$. A chart `CurveChart g n ℓ` is a chart of the quotient by the
permutations of the extra marks, and an arrow `φ` of a datum may permute them. This does not
change the sets: relabelling the extra marks of a datum along the permutation of `φ`
(`SymplecticGeometry.StableMap.GraphDatum.relabel`) gives a datum whose arrow fixes every label,
with the same graph (`SymplecticGeometry.StableMap.GraphDatum.graph_relabel`). The graph lies in
the total space of one chart, not in the universal curve; that these sets, for rigid data, form a
base of neighbourhoods of the Gromov topology is a theorem of its own.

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
marking of the curve of `x` by `Fin n ⊕ Fin ℓ` whose first `n` marks are those of `x`, a point `b`
of the base of `c`, and an arrow `φ` from the curve of `x` with this marking to the fibre of `c`
over `b`. The arrow may permute the `ℓ` extra marks. -/
structure GraphDatum (x : StableMap Jfam g n β) (c : CurveChart g n ℓ) where
  /-- The marking by the marks of `x` and `ℓ` extra points. -/
  marking : Marking x.curve.data (Fin n ⊕ Fin ℓ)
  /-- The marking extends the marks of `x`. -/
  marking_point_inl (i : Fin n) : marking.point (.inl i) = x.curve.marking.point (.inl i)
  /-- The point of the base of the chart. -/
  b : c.B
  /-- The arrow from the curve, marked by `marking`, to the fibre of the chart over `b`. -/
  φ : AuxiliaryIso 𝓘(ℂ) ∞ marking (c.fibre b).marking

namespace GraphDatum

variable {x y z : StableMap Jfam g n β} {c : CurveChart g n ℓ}

/-- **Pardon's condition on the extra marks**: the curve of the stable map, marked by the datum,
has no automorphism other than the identity that fixes each of its marks, the extra marks one by
one. -/
def IsRigid (d : GraphDatum x c) : Prop :=
  Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ d.marking)

theorem isRigid_def (d : GraphDatum x c) :
    d.IsRigid ↔ Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ d.marking) :=
  Iff.rfl

/-- The point of the total space of the chart that a datum assigns to a point `w` of the
normalization of the curve: the image of `φ w` in the fibre over `b`. -/
noncomputable def chartPoint (d : GraphDatum x c) (w : Σ i, x.curve.X i) : c.X :=
  c.fibreHomeomorph d.b (Quotient.mk _ (d.φ w))

theorem chartPoint_def (d : GraphDatum x c) (w : Σ i, x.curve.X i) :
    d.chartPoint w = c.fibreHomeomorph d.b (Quotient.mk _ (d.φ w)) :=
  (rfl)

/-- The point that a datum assigns to a point of the normalization depends continuously on it. -/
theorem continuous_chartPoint (d : GraphDatum x c) : Continuous d.chartPoint :=
  continuous_subtypeVal.comp ((c.fibreHomeomorph d.b).continuous.comp
    (continuous_quot_mk.comp d.φ.continuous))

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

/-! ### Relabelling the extra marks -/

/-- **A datum relabelled along the permutation of its arrow**: the extra mark `j` gets the label
`d.φ.perm j`, the point of the base stays, and the arrow to the fibre is the same isomorphism of
curves, which now fixes every label (`perm_φ_relabel`). The graph does not change
(`graph_relabel`), so data whose arrows permute the extra marks give no other graphs than those
whose arrows fix them. -/
noncomputable def relabel : GraphDatum x c where
  marking := d.marking.reindex (Equiv.sumCongr (Equiv.refl _) d.φ.perm.symm).toEmbedding
  marking_point_inl i := by simp [d.marking_point_inl]
  b := d.b
  φ := (AuxiliaryIso.reindexPerm 𝓘(ℂ) ∞ d.marking d.φ.perm).symm.trans d.φ

/-- The arrow of a relabelled datum fixes every extra mark. -/
@[simp]
theorem perm_φ_relabel : d.relabel.φ.perm = Equiv.refl _ := by
  -- The arrow of `relabel` is the composite of the relabelling arrow and `d.φ`, by definition.
  change ((AuxiliaryIso.reindexPerm 𝓘(ℂ) ∞ d.marking d.φ.perm).symm.trans d.φ).perm = _
  simp

/-- Relabelling a datum does not change its points in the chart. -/
@[simp]
theorem chartPoint_relabel : d.relabel.chartPoint = d.chartPoint := by
  funext w
  rw [chartPoint_def, chartPoint_def]
  -- `relabel` keeps the point `d.b` and precedes `d.φ` by the relabelling arrow.
  change (c.fibreHomeomorph d.b (Quotient.mk _
    (((AuxiliaryIso.reindexPerm 𝓘(ℂ) ∞ d.marking d.φ.perm).symm.trans d.φ) w)) : c.X) = _
  rw [AuxiliaryIso.trans_apply, AuxiliaryIso.reindexPerm_symm_apply]

/-- **Relabelling a datum does not change its graph.** -/
@[simp]
theorem graph_relabel : d.relabel.graph = d.graph := by
  refine Prod.ext (d.relabel.fst_graph.trans d.fst_graph.symm) (TopologicalSpace.Compacts.ext ?_)
  rw [coe_snd_graph, coe_snd_graph, chartPoint_relabel]

/-! ### Carrying a datum along an arrow of stable maps -/

/-- The marking of a datum of `x`, carried to the curve of `y` along an arrow `f : x ⟶ y`. -/
noncomputable def transportMarking (f : x ⟶ y) : Marking y.curve.data (Fin n ⊕ Fin ℓ) :=
  d.marking.map (AuxiliaryIso.toIso (I := 𝓘(ℂ)) (n := ∞) (homToElements f).hom)

/-- The isomorphism of curves of an arrow `f : x ⟶ y`, as an arrow from the curve of `x` marked
by a datum to the curve of `y` marked by the transported marking. It permutes no label. -/
noncomputable def transportIso (f : x ⟶ y) :
    AuxiliaryIso 𝓘(ℂ) ∞ d.marking (d.transportMarking f) where
  toIso := AuxiliaryIso.toIso (I := 𝓘(ℂ)) (n := ∞) (homToElements f).hom
  perm := Equiv.refl _
  apply_inl' _ := (Marking.point_map _ _ _).symm
  apply_inr' _ := (Marking.point_map _ _ _).symm

@[simp]
theorem transportIso_apply (f : x ⟶ y) (w : Σ i, x.curve.X i) :
    d.transportIso f w = DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      (homToElements f).hom w :=
  (rfl)

@[simp]
theorem perm_transportIso (f : x ⟶ y) : (d.transportIso f).perm = Equiv.refl _ :=
  (rfl)

/-- **A datum carried along an arrow of stable maps** `f : x ⟶ y`: the marking carried to the
curve of `y`, the same point of the base, and the arrow to the fibre preceded by the inverse of
the isomorphism of curves of `f`. -/
noncomputable def transport (f : x ⟶ y) : GraphDatum y c where
  marking := d.transportMarking f
  marking_point_inl i := by
    rw [← AuxiliaryIso.apply_inl (d.transportIso f), transportIso_apply, d.marking_point_inl,
      AuxiliaryIso.apply_inl]
  b := d.b
  φ := (d.transportIso f).symm.trans d.φ

@[simp]
theorem b_transport (f : x ⟶ y) : (d.transport f).b = d.b :=
  (rfl)

/-- Carrying a datum along `f : x ⟶ y` moves its points in the chart along the isomorphism of
curves of `f`. -/
@[simp]
theorem chartPoint_transport_apply (f : x ⟶ y) (w : Σ i, x.curve.X i) :
    (d.transport f).chartPoint (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (homToElements f).hom w) =
      d.chartPoint w := by
  rw [chartPoint_def, chartPoint_def, ← d.transportIso_apply f w]
  -- `transport` keeps the point `d.b` and precedes `d.φ` by the inverse of `transportIso`; its
  -- fields are not rewritten by a lemma since the type of `φ` depends on `b`.
  change (c.fibreHomeomorph d.b (Quotient.mk _ (((d.transportIso f).symm.trans d.φ)
    (d.transportIso f w))) : c.X) = _
  rw [AuxiliaryIso.trans_apply, AuxiliaryIso.symm_apply_apply]

/-- **Carrying a datum along an arrow of stable maps does not change its graph.** -/
@[simp]
theorem graph_transport (f : x ⟶ y) : (d.transport f).graph = d.graph := by
  let e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking := (homToElements f).hom
  refine Prod.ext (p_eq_of_hom f).symm (TopologicalSpace.Compacts.ext ?_)
  rw [coe_snd_graph, coe_snd_graph, ← (EquivLike.surjective e).range_comp]
  congr 1
  funext w
  simp only [Function.comp_apply, e, SmoothNodalMap.u_map_hom_apply, chartPoint_transport_apply]

/-- **Carrying a datum along an arrow of stable maps does not change whether it is rigid**:
conjugation by the isomorphism of curves, which permutes no label, identifies the automorphisms
that fix every mark. -/
theorem isRigid_transport_iff (f : x ⟶ y) : (d.transport f).IsRigid ↔ d.IsRigid := by
  let ψ := d.transportIso f
  have hmap : (AuxiliaryAut.ordered 𝓘(ℂ) ∞ d.marking).map ψ.autCongr.toMonoidHom =
      AuxiliaryAut.ordered 𝓘(ℂ) ∞ (d.transportMarking f) := by
    ext a
    rw [Subgroup.mem_map_equiv, AuxiliaryIso.autCongr_symm, AuxiliaryAut.mem_ordered_iff,
      AuxiliaryAut.mem_ordered_iff, AuxiliaryIso.autCongr_apply]
    simp [ψ]
  rw [isRigid_def, isRigid_def]
  exact (hmap ▸ (ψ.autCongr.subgroupMap _).toEquiv.subsingleton_congr).symm

end GraphDatum

/-! ### Pardon's neighbourhood sets -/

variable (Jfam g n β) in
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
    y ∈ graphSet Jfam g n β c N ↔
      ∃ (x : StableMap Jfam g n β) (d : GraphDatum x c),
        Groupoid.IsoClasses.mk x = y ∧ d.graph ∈ N :=
  Iff.rfl

/-- The class of a stable map lies in Pardon's set of `N` as soon as it has a datum whose graph
lies in `N`. -/
theorem mk_mem_graphSet {x : StableMap Jfam g n β} (d : GraphDatum x c) (h : d.graph ∈ N) :
    Groupoid.IsoClasses.mk x ∈ graphSet Jfam g n β c N :=
  ⟨x, d, rfl, h⟩

/-- **The class of a stable map lies in Pardon's set of every neighbourhood of its graph.** -/
theorem mk_mem_graphSet_of_mem_nhds [TopologicalSpace P] {x : StableMap Jfam g n β}
    (d : GraphDatum x c) (hN : N ∈ 𝓝 d.graph) :
    Groupoid.IsoClasses.mk x ∈ graphSet Jfam g n β c N :=
  mk_mem_graphSet d (mem_of_mem_nhds hN)

/-- The class of a stable map lies in Pardon's set of `N` exactly when the stable map itself has
a datum whose graph lies in `N`: data can be carried along arrows of stable maps without changing
their graphs (`SymplecticGeometry.StableMap.GraphDatum.graph_transport`). -/
theorem mk_mem_graphSet_iff {x : StableMap Jfam g n β} :
    Groupoid.IsoClasses.mk x ∈ graphSet Jfam g n β c N ↔ ∃ d : GraphDatum x c, d.graph ∈ N := by
  refine ⟨fun ⟨x', d, hx, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ mk_mem_graphSet d hd⟩
  obtain ⟨f⟩ := Groupoid.IsoClasses.mk_eq_mk_iff.mp hx
  exact ⟨d.transport f, (d.graph_transport f).symm ▸ hd⟩

/-- **Pardon's sets are monotone** in the set of graphs. -/
theorem graphSet_mono (h : N ⊆ N') : graphSet Jfam g n β c N ⊆ graphSet Jfam g n β c N' :=
  fun _ ⟨x, d, hx, hd⟩ ↦ ⟨x, d, hx, h hd⟩

end StableMap

end SymplecticGeometry

end
