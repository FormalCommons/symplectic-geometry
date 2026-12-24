/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Topology
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Topology.Sets.VietorisTopology

/-!
# Presented maps and their graph topology

The presented maps `SymplecticGeometry.StableMap.PresentedMap Jfam β A`, defined in
`StableMap/Thickening.lean` with their points in the charts of the data
(`SymplecticGeometry.StableMap.PresentedMap.chartPoint`) and their compact images in `M` times
the total spaces of the charts (`SymplecticGeometry.StableMap.PresentedMap.chartImage`), are
the thickened maps without the transversality to the divisors of the data and without the
condition that the extra marks of each datum are the points sent into its divisor; a thickened
map extends its presented map. This file gives a presented map its graph
(`SymplecticGeometry.StableMap.PresentedMap.graph`), with values in
`P × TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) × ((α : A) → α.val.E)`, and
gives the presented maps the topology induced by the graph, without a quotient by isomorphisms.
In it, the parameter, the vectors, the image in the charts and the point `b α` of the base of
each chart depend continuously on the map
(`SymplecticGeometry.StableMap.PresentedMap.continuous_p`,
`SymplecticGeometry.StableMap.PresentedMap.continuous_e`,
`SymplecticGeometry.StableMap.PresentedMap.continuous_chartImage`,
`SymplecticGeometry.StableMap.PresentedMap.continuous_b`).

The space of compact subsets of `M × ((α : A) → α.val.chart.X)` is first countable when `M` is
pseudo-metrizable (`SymplecticGeometry.StableMap.firstCountableTopology_compacts_chart`), a case
of `TopologicalSpace.Compacts.firstCountableTopology_prod_pi`. So the presented maps are first
countable when the parameter space is
(`SymplecticGeometry.StableMap.PresentedMap.firstCountableTopology`).

Each point of a thickened space has a chosen presented map,
`SymplecticGeometry.StableMap.thickened.toPresented`, the image of a representative, whose graph
is the graph of the point (`SymplecticGeometry.StableMap.thickened.graph_toPresented`). For a
set of data that is not empty, both topologies are induced by the graph, so `toPresented` is
inducing (`SymplecticGeometry.StableMap.thickened.isInducing_toPresented`), and the first
countability of the thickened spaces
(`SymplecticGeometry.StableMap.firstCountableTopology_thickened`) follows from that of the
presented maps.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.2.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti TauCeti.NodalGluing Topology
open scoped TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type}

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

namespace PresentedMap

/-- **The image in the charts lies over the point of the base**: every point `q` of the image of
`x` in the charts has its `α`-coordinate in the fibre over `x.b α`. -/
theorem proj_eq_b_of_mem (x : PresentedMap Jfam β A) (α : A)
    {q : M × ((γ : A) → γ.val.chart.X)} (hq : q ∈ x.chartImage) :
    α.val.chart.family.proj (q.2 α) = x.b α := by
  obtain ⟨w, rfl⟩ := x.mem_chartImage_iff.mp hq
  exact x.proj_chartPoint α w

/-- **The graph** of a presented map: its parameter, its image in `M` times the total spaces of the
charts of the data (`chartImage`), and its vectors. -/
def graph (x : PresentedMap Jfam β A) :
    P × TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) × ((α : A) → α.val.E) :=
  (x.p, x.chartImage, x.e)

theorem graph_def (x : PresentedMap Jfam β A) : x.graph = (x.p, x.chartImage, x.e) :=
  (rfl)

variable [TopologicalSpace P]

/-- **The topology of the presented maps**: the topology induced by the graph map. No quotient is
taken, so presented maps with the same graph are not separated. -/
instance instTopologicalSpace : TopologicalSpace (PresentedMap Jfam β A) :=
  .induced graph inferInstance

/-- The topology of the presented maps is induced by the graph map. -/
theorem isInducing_graph : IsInducing (graph (Jfam := Jfam) (β := β) (A := A)) :=
  ⟨rfl⟩

@[fun_prop]
theorem continuous_graph : Continuous (graph (Jfam := Jfam) (β := β) (A := A)) :=
  isInducing_graph.continuous

/-- The image in the charts, the second coordinate of the graph, depends continuously on the
presented map. -/
@[fun_prop]
theorem continuous_chartImage : Continuous (chartImage (Jfam := Jfam) (β := β) (A := A)) :=
  (continuous_fst.comp continuous_snd).comp continuous_graph

/-- The parameter, the first coordinate of the graph, depends continuously on the presented
map. -/
@[fun_prop]
theorem continuous_p : Continuous fun x : PresentedMap Jfam β A ↦ x.p :=
  continuous_fst.comp continuous_graph

/-- The vectors, the last coordinate of the graph, depend continuously on the presented map. -/
@[fun_prop]
theorem continuous_e : Continuous fun x : PresentedMap Jfam β A ↦ x.e :=
  (continuous_snd.comp continuous_snd).comp continuous_graph

/-- **The point of the base of the chart depends continuously on the presented map**: the image
of the image in the charts under the projection to the base of `α` is the point `x.b α`. -/
@[fun_prop]
theorem continuous_b (α : A) : Continuous fun x : PresentedMap Jfam β A ↦ x.b α := by
  have hπ : Continuous fun q : M × ((γ : A) → γ.val.chart.X) ↦ α.val.chart.family.proj (q.2 α) :=
    α.val.chart.family.continuous_proj.comp ((continuous_apply α).comp continuous_snd)
  refine TopologicalSpace.Compacts.isEmbedding_singleton.continuous_iff.mpr ?_
  have h : (fun b ↦ ({b} : TopologicalSpace.Compacts _)) ∘ (fun x : PresentedMap Jfam β A ↦ x.b α) =
      TopologicalSpace.Compacts.map _ hπ ∘ chartImage := by
    funext x
    refine TopologicalSpace.Compacts.ext ?_
    rw [Function.comp_apply, Function.comp_apply, TopologicalSpace.Compacts.coe_map,
      TopologicalSpace.Compacts.coe_singleton]
    refine (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨Set.Nonempty.image _ ?_, ?_⟩).symm
    · obtain ⟨w⟩ : Nonempty (Σ i, x.curve.X i) := inferInstance
      exact ⟨_, x.mk_mem_chartImage w⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact x.proj_eq_b_of_mem α hq
  rw [h]
  exact hπ.compacts_map.comp continuous_chartImage

end PresentedMap

/-- **The compact subsets of `M` times the total spaces of the charts form a first countable
space** for a pseudo-metrizable `M`: the total spaces of the charts are locally compact and
Hausdorff, and their points have second countable open neighbourhoods, so
`TopologicalSpace.Compacts.firstCountableTopology_prod_pi` applies. -/
instance firstCountableTopology_compacts_chart [TopologicalSpace.PseudoMetrizableSpace M] :
    FirstCountableTopology (TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X))) :=
  have (α : A) := α.val.chart.family.locallyCompactSpace
  TopologicalSpace.Compacts.firstCountableTopology_prod_pi fun α ↦
    α.val.chart.family.exists_isOpen_mem_secondCountableTopology

/-- **The presented maps form a first countable space** when the space of parameters is first
countable and the manifold is pseudo-metrizable, the graph map being inducing into a product of
first countable spaces (`firstCountableTopology_compacts_chart`). -/
instance PresentedMap.firstCountableTopology [TopologicalSpace P] [FirstCountableTopology P]
    [TopologicalSpace.PseudoMetrizableSpace M] :
    FirstCountableTopology (PresentedMap Jfam β A) :=
  PresentedMap.isInducing_graph.firstCountableTopology

/-! ### The chosen presented map of a point of a thickened space -/

namespace thickened

variable (A) in
/-- **The presented map of a point of a thickened space**: the presented map of a chosen thickened
map of its class. -/
def toPresented (c : thickened Jfam g n β A) : PresentedMap Jfam β A :=
  c.out.toPresentedMap

/-- The parameter of the presented map of a point is the parameter of the point. -/
@[simp]
theorem p_toPresented (c : thickened Jfam g n β A) : (toPresented A c).p = thickened.param A c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx =>
    obtain ⟨f⟩ := ObjectProperty.IsoClasses.nonempty_hom_out_mk
      (P := fun x : ThickenedMap Jfam β A ↦ Finite (Aut x)) hx
    rw [toPresented, ThickenedMap.p_eq_of_hom f, param_mk]

/-- The vectors of the presented map of a point are the values of the Kuranishi maps. -/
@[simp]
theorem e_toPresented (c : thickened Jfam g n β A) (α : A) :
    (toPresented A c).e α = kuranishi A α c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx =>
    obtain ⟨f⟩ := ObjectProperty.IsoClasses.nonempty_hom_out_mk
      (P := fun x : ThickenedMap Jfam β A ↦ Finite (Aut x)) hx
    rw [toPresented, ThickenedMap.e_eq_of_hom f, kuranishi_mk]

/-- The points of the bases of the presented map of the class of `x` are those of `x`. -/
@[simp]
theorem b_toPresented_mk (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    (toPresented A (ObjectProperty.IsoClasses.mk x hx)).b = x.b := by
  obtain ⟨f⟩ := ObjectProperty.IsoClasses.nonempty_hom_out_mk
      (P := fun x : ThickenedMap Jfam β A ↦ Finite (Aut x)) hx
  rw [toPresented]
  exact funext (ThickenedMap.b_eq_of_hom f)

/-- The image in the charts of the presented map of the class of `x` is that of `x`. -/
@[simp]
theorem chartImage_toPresented_mk (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    (toPresented A (ObjectProperty.IsoClasses.mk x hx)).chartImage = x.chartImage := by
  obtain ⟨f⟩ := ObjectProperty.IsoClasses.nonempty_hom_out_mk
      (P := fun x : ThickenedMap Jfam β A ↦ Finite (Aut x)) hx
  rw [toPresented, ThickenedMap.chartImage_eq_of_hom f]

/-- **The graph of the presented map of a point is the graph of the point.** -/
@[simp]
theorem graph_toPresented (c : thickened Jfam g n β A) :
    (toPresented A c).graph = graph Jfam β A c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx => rw [PresentedMap.graph_def, p_toPresented, param_mk, chartImage_toPresented_mk,
      graph_mk, funext (e_toPresented _), funext fun α ↦ kuranishi_mk α x hx]

/-- The image in the charts of the presented map of a point is the image in the charts of the
point, the second coordinate of its graph. -/
theorem chartImage_toPresented (c : thickened Jfam g n β A) :
    (toPresented A c).chartImage = (graph Jfam β A c).2.1 := by
  rw [← graph_toPresented, PresentedMap.graph_def]

variable [TopologicalSpace P]

/-- For a set of data that is not empty, the topology of the thickened space is induced by the
map to the presented maps, both topologies being induced by the same graph. -/
theorem isInducing_toPresented (hA : A ≠ ∅) :
    IsInducing (toPresented (Jfam := Jfam) (g := g) (n := n) (β := β) A) := by
  refine PresentedMap.isInducing_graph.of_comp_iff.mp ?_
  have h : PresentedMap.graph ∘ toPresented (Jfam := Jfam) (g := g) (n := n) (β := β) A =
      graph Jfam β A := funext graph_toPresented
  rw [h]
  exact (isEmbedding_graph hA).isInducing

/-- **The map to the presented maps is continuous** on the thickened space of a set of data that
is not empty. -/
theorem continuous_toPresented (hA : A ≠ ∅) :
    Continuous (toPresented (Jfam := Jfam) (g := g) (n := n) (β := β) A) :=
  (isInducing_toPresented hA).continuous

/-- The point of the base of the chart of a datum `α` of `A` at the presented map of a point of
the thickened space of `A` depends continuously on the point. -/
@[fun_prop]
theorem continuous_b_toPresented (α : A) :
    Continuous fun c : thickened Jfam g n β A ↦ (toPresented A c).b α :=
  (PresentedMap.continuous_b α).comp (continuous_toPresented (Finset.ne_empty_of_mem α.property))

end thickened

/-- **The thickened spaces are first countable** for a set `A` of data that is not empty, when
the space of parameters is first countable and the manifold is pseudo-metrizable, so that
continuity at a point of a thickened space can be checked along sequences: the map to the
presented maps is inducing (`thickened.isInducing_toPresented`), and the presented maps are first
countable (`PresentedMap.firstCountableTopology`). -/
theorem firstCountableTopology_thickened [TopologicalSpace P] [FirstCountableTopology P]
    [TopologicalSpace.PseudoMetrizableSpace M] (hA : A ≠ ∅) :
    FirstCountableTopology (thickened Jfam g n β A) :=
  (thickened.isInducing_toPresented hA).firstCountableTopology

end StableMap

end SymplecticGeometry

end
