/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Topology
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Topology.Metrizable.Urysohn
import SymplecticGeometry.Topology.Sets.VietorisTopology
import TauCeti.Topology.Homeomorph.Pi

/-!
# Presented maps and their graph topology

A presented map for a finite set `A` of thickening data,
`SymplecticGeometry.StableMap.PresentedMap Jfam β A`, has all the fields of a thickened map
(`SymplecticGeometry.StableMap.ThickenedMap`) except the transversality to the divisors of the
data and the condition that the extra marks of each datum are the points sent into its divisor:
the marking at a datum may be any marking extending the ordered marks. A thickened map gives one
by forgetting these two fields (`SymplecticGeometry.StableMap.ThickenedMap.toPresentedMap`).

A presented map has, as a thickened map does, its points in the charts of the data
(`SymplecticGeometry.StableMap.PresentedMap.chartPoint`), its compact image in `M` times the
total spaces of the charts (`SymplecticGeometry.StableMap.PresentedMap.chartImage`), and its
graph (`SymplecticGeometry.StableMap.PresentedMap.graph`), with values in
`P × TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) × ((α : A) → α.val.E)`; for a
thickened map these are those of `ThickenedMap` (`ThickenedMap.chartPoint_toPresentedMap`,
`ThickenedMap.chartImage_toPresentedMap`, `ThickenedMap.graph_toPresentedMap`). The presented
maps carry the topology induced by the graph, without a quotient by isomorphisms. In it, the
image in the charts and the point `b α` of the base of each chart depend continuously on the map
(`SymplecticGeometry.StableMap.PresentedMap.continuous_chartImage`,
`SymplecticGeometry.StableMap.PresentedMap.continuous_b`).

The space of compact subsets of `M × ((α : A) → α.val.chart.X)` is first countable when `M` is
pseudo-metrizable (`SymplecticGeometry.StableMap.firstCountableTopology_compacts_chart`): each
compact set lies in an open box whose factors are metrizable. So the presented maps are first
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

/-- **A presented map** for a finite set `A` of thickening data, for a family `Jfam` of almost
complex structures on `M` over `P`, in the class `β`: a smooth map `u` of class `β` from a
prestable domain with `n` ordered marks (`SymplecticGeometry.StableMap.SmoothNodalMap`, which it
extends), a parameter `p`, and for each datum `α ∈ A` a vector `e α` of its obstruction space, a
marking `marking α` with `n + r α` labels whose first `n` points are the marks of the curve, a
point `b α` of the base of its chart and an isomorphism `φ α` from the curve with `marking α` to
the fibre of the chart over `b α`, such that `u` solves the thickened equation.

These are the fields of `SymplecticGeometry.StableMap.ThickenedMap` except that `u` need not be
transverse to the divisors of the data, and the last `r α` points of `marking α` need not be the
points that `u` sends into the divisor of `α`. -/
structure PresentedMap (Jfam : P → SmoothAlmostComplexStructure I M) (β : secondHomology M)
    (A : Finset (Datum I M g n)) extends SmoothNodalMap I M g n β where
  /-- The parameter of the presented map. -/
  p : P
  /-- The vector of the obstruction space of each datum. -/
  e (α : A) : α.val.E
  /-- The marking of the curve at each datum, extending the ordered marks. -/
  marking (α : A) : Marking curve.data (Fin n ⊕ Fin α.val.r)
  /-- The marking of a datum extends the ordered marks. -/
  marking_point_inl (α : A) (i : Fin n) :
    (marking α).point (.inl i) = curve.marking.point (.inl i)
  /-- The point of the base of the chart of each datum. -/
  b (α : A) : α.val.chart.B
  /-- The isomorphism from the curve, marked by `marking α`, to the fibre of the chart. -/
  φ (α : A) : AuxiliaryIso 𝓘(ℂ) ∞ (marking α) (α.val.chart.fibre (b α)).marking
  /-- **The thickened equation.** -/
  delbar_add_sum_eq_zero (z : Σ i, curve.X i) :
    (delbar (Jfam p) u z : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z)) +
      ∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam p).almostComplexStructureAt (u z)).toLinearMap
        (α.val.chart.pullback (α.val.perturbation (e α)).val (φ α) u z) = 0

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

namespace PresentedMap

/-- **Extensionality of presented maps**: two presented maps are equal when they have the same
smooth nodal map, parameter, vectors and points of the bases, and, at each datum, the same marking
and isomorphism to the fibre, compared as heterogeneous equalities. -/
@[ext]
theorem ext {x y : PresentedMap Jfam β A} (h : x.toSmoothNodalMap = y.toSmoothNodalMap)
    (hp : x.p = y.p) (he : x.e = y.e) (hm : ∀ α, x.marking α ≍ y.marking α) (hb : x.b = y.b)
    (hφ : ∀ α, x.φ α ≍ y.φ α) : x = y := by
  obtain ⟨_, _, _, mx, _, _, φx, _⟩ := x
  obtain ⟨_, _, _, my, _, _, φy, _⟩ := y
  dsimp only at h hp he hm hb hφ
  subst h hp he hb
  obtain rfl : mx = my := funext fun α ↦ eq_of_heq (hm α)
  obtain rfl : φx = φy := funext fun α ↦ eq_of_heq (hφ α)
  rfl

/-- The point of the total space of the chart of a datum `α` that the isomorphism `φ α` assigns
to a point `z` of the normalization: the image of `φ α z` in the fibre over `b α`. -/
def chartPoint (x : PresentedMap Jfam β A) (α : A) (z : Σ i, x.curve.X i) : α.val.chart.X :=
  α.val.chart.pointOf (x.φ α) z

theorem chartPoint_def (x : PresentedMap Jfam β A) (α : A) (z : Σ i, x.curve.X i) :
    x.chartPoint α z = α.val.chart.fibreHomeomorph (x.b α) (Quotient.mk _ (x.φ α z)) :=
  α.val.chart.pointOf_def (x.φ α) z

/-- The point that a presented map assigns to `z` in the chart of `α` lies over `b α`. -/
theorem proj_chartPoint (x : PresentedMap Jfam β A) (α : A) (z : Σ i, x.curve.X i) :
    α.val.chart.family.proj (x.chartPoint α z) = x.b α :=
  α.val.chart.proj_pointOf (x.φ α) z

/-- Every point of the fibre of the chart of `α` over `b α` is the point that the presented map
assigns to some point of the normalization: the converse of `proj_chartPoint`. -/
theorem exists_chartPoint_eq (x : PresentedMap Jfam β A) (α : A) {p : α.val.chart.X}
    (hp : α.val.chart.family.proj p = x.b α) : ∃ w, x.chartPoint α w = p := by
  obtain ⟨w', hw'⟩ := Quotient.exists_rep
    ((α.val.chart.fibreHomeomorph (x.b α)).symm ⟨p, α.val.chart.family.mem_fibre_iff.mpr hp⟩)
  obtain ⟨w, rfl⟩ := EquivLike.surjective (x.φ α).toIso w'
  refine ⟨w, ?_⟩
  rw [chartPoint_def, ← AuxiliaryIso.coe_toIso, hw', Homeomorph.apply_symm_apply]

/-- Two points of the normalization of a presented map have the same point in the chart of a
datum exactly when they have the same image in the glued curve. -/
theorem chartPoint_eq_chartPoint_iff (x : PresentedMap Jfam β A) (α : A)
    {w w' : Σ i, x.curve.X i} :
    x.chartPoint α w = x.chartPoint α w' ↔
      (Quotient.mk _ w : GluedCurve x.curve.data) = Quotient.mk _ w' := by
  rw [chartPoint_def, chartPoint_def, Subtype.val_inj, EquivLike.apply_eq_iff_eq, Quotient.eq,
    Quotient.eq, gluedRelSetoid_r, gluedRelSetoid_r, ← AuxiliaryIso.coe_toIso,
    Iso.gluedRel_apply_iff]

/-- The point that a presented map assigns in the chart of a datum depends continuously on the
point of the normalization. -/
theorem continuous_chartPoint (x : PresentedMap Jfam β A) (α : A) :
    Continuous (x.chartPoint α) :=
  α.val.chart.continuous_pointOf (x.φ α)

/-- The image of the normalization of a presented map under the map and the points in the charts
of the data, a compact subset of `M × ((α : A) → α.val.chart.X)`. -/
def chartImage (x : PresentedMap Jfam β A) :
    TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) :=
  ⟨Set.range fun w ↦ (x.u w, fun α ↦ x.chartPoint α w),
    isCompact_range (x.continuous_u.prodMk (continuous_pi x.continuous_chartPoint))⟩

@[simp]
theorem coe_chartImage (x : PresentedMap Jfam β A) :
    (x.chartImage : Set (M × ((α : A) → α.val.chart.X))) =
      Set.range fun w ↦ (x.u w, fun α ↦ x.chartPoint α w) :=
  (rfl)

theorem mem_chartImage_iff (x : PresentedMap Jfam β A) {q : M × ((α : A) → α.val.chart.X)} :
    q ∈ x.chartImage ↔ ∃ w, (x.u w, fun α ↦ x.chartPoint α w) = q := by
  rw [← SetLike.mem_coe, coe_chartImage, Set.mem_range]

@[simp high]
theorem mk_mem_chartImage (x : PresentedMap Jfam β A) (w : Σ i, x.curve.X i) :
    (x.u w, fun α ↦ x.chartPoint α w) ∈ x.chartImage :=
  x.mem_chartImage_iff.mpr ⟨w, rfl⟩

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
space** for a pseudo-metrizable `M`. The total spaces of the charts need not be metrizable, but
each compact subset of `M × ∀ α : A, α.val.chart.X` lies in an open box `M × ∏ α, U α` with
every `U α` metrizable (`IsCompact.exists_isOpen_superset_metrizableSpace`: the total spaces
are locally compact and Hausdorff, and their points have second countable open neighbourhoods),
and `TopologicalSpace.Compacts.firstCountableTopology_of_forall_isCompact` applies. -/
instance firstCountableTopology_compacts_chart [TopologicalSpace.PseudoMetrizableSpace M] :
    FirstCountableTopology (TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X))) := by
  refine TopologicalSpace.Compacts.firstCountableTopology_of_forall_isCompact fun K hK ↦ ?_
  -- The projection of `K` to the total space of each chart lies in a metrizable open set.
  have hU (α : A) : ∃ U : Set α.val.chart.X, IsOpen U ∧
      (fun p : M × ((α : A) → α.val.chart.X) ↦ p.2 α) '' K ⊆ U ∧
        TopologicalSpace.MetrizableSpace U := by
    have := α.val.chart.family.locallyCompactSpace
    exact (hK.image ((continuous_apply α).comp continuous_snd))
      |>.exists_isOpen_superset_metrizableSpace
        fun x _ ↦ α.val.chart.family.exists_isOpen_mem_secondCountableTopology x
  choose U hUo hKU hUm using hU
  refine ⟨Set.univ ×ˢ Set.univ.pi U, isOpen_univ.prod (isOpen_set_pi Set.finite_univ
    fun α _ ↦ hUo α), fun p hp ↦ ⟨Set.mem_univ _, fun α _ ↦ hKU α ⟨p, hp, rfl⟩⟩, ?_⟩
  -- The box is homeomorphic to the pseudo-metrizable space `M × ∏ α, U α`.
  have := ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ M).prodCongr
    (Homeomorph.Set.univPi U))).isEmbedding.isInducing.pseudoMetrizableSpace
  infer_instance

/-- **The presented maps form a first countable space** when the space of parameters is first
countable and the manifold is pseudo-metrizable, the graph map being inducing into a product of
first countable spaces (`firstCountableTopology_compacts_chart`). -/
instance PresentedMap.firstCountableTopology [TopologicalSpace P] [FirstCountableTopology P]
    [TopologicalSpace.PseudoMetrizableSpace M] :
    FirstCountableTopology (PresentedMap Jfam β A) :=
  PresentedMap.isInducing_graph.firstCountableTopology

/-! ### Thickened maps as presented maps -/

namespace ThickenedMap

/-- The presented map of a thickened map, which forgets the transversality to the divisors of
the data and that the extra marks of each datum are the points sent into its divisor. -/
-- Exposed so that the fields of `x.toPresentedMap` are those of `x` by definition, which the
-- statements of `marking_toPresentedMap` and `chartPoint_toPresentedMap` need to typecheck.
@[expose] def toPresentedMap (x : ThickenedMap Jfam β A) : PresentedMap Jfam β A where
  toSmoothNodalMap := x.toSmoothNodalMap
  p := x.p
  e := x.e
  marking := x.marking
  marking_point_inl := x.marking_point_inl
  b := x.b
  φ := x.φ
  delbar_add_sum_eq_zero := x.delbar_add_sum_eq_zero

@[simp]
theorem toSmoothNodalMap_toPresentedMap (x : ThickenedMap Jfam β A) :
    x.toPresentedMap.toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

@[simp]
theorem p_toPresentedMap (x : ThickenedMap Jfam β A) : x.toPresentedMap.p = x.p :=
  (rfl)

@[simp]
theorem e_toPresentedMap (x : ThickenedMap Jfam β A) : x.toPresentedMap.e = x.e :=
  (rfl)

@[simp]
theorem marking_toPresentedMap (x : ThickenedMap Jfam β A) :
    x.toPresentedMap.marking = x.marking :=
  (rfl)

@[simp]
theorem b_toPresentedMap (x : ThickenedMap Jfam β A) : x.toPresentedMap.b = x.b :=
  (rfl)

theorem φ_toPresentedMap (x : ThickenedMap Jfam β A) (α : A) : x.toPresentedMap.φ α ≍ x.φ α :=
  HEq.rfl

/-- The points in the charts of a thickened map are those of its presented map. -/
@[simp]
theorem chartPoint_toPresentedMap (x : ThickenedMap Jfam β A) :
    x.toPresentedMap.chartPoint = x.chartPoint := by
  funext α z
  -- `z` lies on the curve of `x.toPresentedMap`, which is that of `x` only by definition, so
  -- `chartPoint_def` is applied by `exact` rather than rewritten.
  rw [PresentedMap.chartPoint_def]
  exact (chartPoint_def x α z).symm

/-- The image in the charts of a thickened map is that of its presented map. -/
@[simp]
theorem chartImage_toPresentedMap (x : ThickenedMap Jfam β A) :
    x.toPresentedMap.chartImage = x.chartImage := by
  refine TopologicalSpace.Compacts.ext ?_
  rw [PresentedMap.coe_chartImage, coe_chartImage, chartPoint_toPresentedMap]
  -- The map of `x.toPresentedMap` is that of `x` by definition.
  rfl

/-- The graph of the presented map of a thickened map is its parameter, image in the charts and
vectors. -/
@[simp]
theorem graph_toPresentedMap (x : ThickenedMap Jfam β A) :
    x.toPresentedMap.graph = (x.p, x.chartImage, x.e) := by
  rw [PresentedMap.graph_def, p_toPresentedMap, chartImage_toPresentedMap, e_toPresentedMap]

end ThickenedMap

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
    rw [toPresented, ThickenedMap.p_toPresentedMap, ThickenedMap.p_eq_of_hom f, param_mk]

/-- The vectors of the presented map of a point are the values of the Kuranishi maps. -/
@[simp]
theorem e_toPresented (c : thickened Jfam g n β A) (α : A) :
    (toPresented A c).e α = kuranishi A α c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx =>
    obtain ⟨f⟩ := ObjectProperty.IsoClasses.nonempty_hom_out_mk
      (P := fun x : ThickenedMap Jfam β A ↦ Finite (Aut x)) hx
    rw [toPresented, ThickenedMap.e_toPresentedMap, ThickenedMap.e_eq_of_hom f, kuranishi_mk]

/-- The points of the bases of the presented map of the class of `x` are those of `x`. -/
@[simp]
theorem b_toPresented_mk (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    (toPresented A (ObjectProperty.IsoClasses.mk x hx)).b = x.b := by
  obtain ⟨f⟩ := ObjectProperty.IsoClasses.nonempty_hom_out_mk
      (P := fun x : ThickenedMap Jfam β A ↦ Finite (Aut x)) hx
  rw [toPresented, ThickenedMap.b_toPresentedMap]
  exact funext (ThickenedMap.b_eq_of_hom f)

/-- The image in the charts of the presented map of the class of `x` is that of `x`. -/
@[simp]
theorem chartImage_toPresented_mk (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    (toPresented A (ObjectProperty.IsoClasses.mk x hx)).chartImage = x.chartImage := by
  obtain ⟨f⟩ := ObjectProperty.IsoClasses.nonempty_hom_out_mk
      (P := fun x : ThickenedMap Jfam β A ↦ Finite (Aut x)) hx
  rw [toPresented, ThickenedMap.chartImage_toPresentedMap, ThickenedMap.chartImage_eq_of_hom f]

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
