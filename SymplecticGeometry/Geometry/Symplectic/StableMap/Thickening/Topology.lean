/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap
public import Mathlib.Topology.Sets.VietorisTopology
public import SymplecticGeometry.Topology.Homeomorph.SMul
public import Mathlib.Topology.Metrizable.Basic
import SymplecticGeometry.Topology.Constructions.ISupCoinduced
import SymplecticGeometry.Topology.Sets.VietorisTopology
import SymplecticGeometry.Topology.Metrizable.Urysohn
import TauCeti.Topology.Homeomorph.Pi

/-!
# The topologies of the thickened spaces and the Gromov topology

For a family `Jfam` of almost complex structures on `M` over a topological space `P`, this file
puts topologies on the moduli space of stable maps and on the thickened spaces of the finite sets
of thickening data ([Pardon2016], Definition 9.2.4 and its footnote).

* For a set `A` of data that is not empty, the topology of
  `SymplecticGeometry.StableMap.thickened Jfam g n β A` is the one induced by the injective graph
  map `SymplecticGeometry.StableMap.graph` to
  `P × TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) × ((α : A) → α.val.E)`, the
  space of compact sets carrying Mathlib's Vietoris topology. So the graph map is an embedding
  (`SymplecticGeometry.StableMap.isEmbedding_graph`), and the thickened space is Hausdorff when
  `P` and `M` are (`SymplecticGeometry.StableMap.t2Space_thickened`). It is pseudo-metrizable,
  when `P`, `M` and the total spaces of the charts are pseudo-metrizable
  (`SymplecticGeometry.StableMap.pseudoMetrizableSpace_thickened`), and first countable when `P`
  is first countable and `M` is pseudo-metrizable
  (`SymplecticGeometry.StableMap.firstCountableTopology_thickened`): the total spaces of the
  charts need not be metrizable, but each compact set lies in an open box that is. On a compact
  metric space the Vietoris topology of the compact sets is that of the Hausdorff distance, so
  this is Pardon's topology without a choice of metric, with the parameter as a further
  coordinate.
* The Gromov topology of `SymplecticGeometry.StableMap.moduli Jfam g n β` is the final topology
  of the footprint maps from the zero sets of the thickened spaces of one datum to the thickened
  space of no data, read in the moduli space through
  `SymplecticGeometry.StableMap.thickenedEmptyEquiv`
  (`SymplecticGeometry.StableMap.continuous_moduli_iff`), so a set of the thickened space of no
  data is open exactly when its preimages under these footprint maps are
  (`SymplecticGeometry.StableMap.isOpen_thickened_empty_iff`).
* The thickened space of no data carries the Gromov topology through `thickenedEmptyEquiv`, which
  is then a homeomorphism (`SymplecticGeometry.StableMap.thickenedEmptyHomeomorph`).

The topology of the thickened spaces is defined by cases on `A = ∅`; later files use the lemmas
`SymplecticGeometry.StableMap.isEmbedding_graph`,
`SymplecticGeometry.StableMap.topologicalSpace_thickened_eq_induced_graph` and
`SymplecticGeometry.StableMap.thickenedEmptyHomeomorph` in place of that case split.

The action of the groups of the data is by homeomorphisms (a `ContinuousConstSMul` instance), so
it is a homomorphism `SymplecticGeometry.StableMap.act A` to the homeomorphism group of the
thickened space (given by `Homeomorph.smulHom`), and the Kuranishi maps are continuous
(`SymplecticGeometry.StableMap.continuous_kuranishi`): these are the forms of the data `act` and
`continuous_kuranishi` of `TauCeti.ImplicitAtlas.Core`.

The footprint maps are continuous (`SymplecticGeometry.StableMap.continuous_footprintMap`), the
field `continuous_footprintMap` of `TauCeti.ImplicitAtlas.Core`. When `A` is not empty, this is
read through the graph maps (`SymplecticGeometry.StableMap.graph_footprintMap`), the image in the
charts moving by `Continuous.compacts_map`; the footprint map of `∅ ⊆ B` factors through that of
`{α} ⊆ B` for a datum `α` of `B` by the cocycle condition, and the footprint map of `∅ ⊆ {α}` is
continuous by the definition of the Gromov topology. So are the footprint maps between zero
sets (`SymplecticGeometry.StableMap.continuous_footprintMapZeroSet`).

The parameter of a point of a thickened space, `SymplecticGeometry.StableMap.thickened.param`, is
kept by the action and by the footprint maps, agrees on the thickened space of no data with
`SymplecticGeometry.StableMap.moduli.param` through `thickenedEmptyEquiv`, and is continuous, as
is the parameter of the moduli space with the Gromov topology
(`SymplecticGeometry.StableMap.thickened.continuous_param`,
`SymplecticGeometry.StableMap.moduli.continuous_param`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.4.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti Topology

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} [TopologicalSpace P]
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **The Gromov topology** on the moduli space of stable maps: the finest topology for which,
for every thickening datum `α`, the footprint map from the zero set of the thickened space of
`{α}`, with the topology induced by its graph map, to the thickened space of no data, followed by
`thickenedEmptyEquiv`, is continuous (`continuous_moduli_iff`).

Milestone: *Thickened moduli spaces of stable maps* (`Q40JG`, `KS994@1`), the Gromov topology on
the moduli space of stable maps. -/
instance moduli.instTopologicalSpace : TopologicalSpace (moduli Jfam g n β) :=
  ⨆ α : Datum I M g n, .coinduced
    (fun z ↦ thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset {α}) z))
    (.induced Subtype.val (.induced (graph Jfam β {α}) inferInstance))

open Classical in
/-- **The topology of a thickened space** ([Pardon2016], Definition 9.2.4): for a set `A` of data
that is not empty, the topology induced by the graph map
(`topologicalSpace_thickened_eq_induced_graph`); for no data, the Gromov topology of the moduli
space through `thickenedEmptyEquiv` (`topologicalSpace_thickened_empty`).

Milestone: *Thickened moduli spaces of stable maps* (`Q40JG`, `KS994@1`), the topology of the
thickened spaces. -/
instance thickened.instTopologicalSpace : TopologicalSpace (thickened Jfam g n β A) :=
  if hA : A = ∅ then hA ▸ .induced (thickenedEmptyEquiv Jfam g n β) inferInstance
  else .induced (graph Jfam β A) inferInstance

/-- For a set of data that is not empty, the topology of the thickened space is induced by the
graph map. -/
theorem topologicalSpace_thickened_eq_induced_graph (hA : A ≠ ∅) :
    thickened.instTopologicalSpace (Jfam := Jfam) (β := β) (A := A) =
      .induced (graph Jfam β A) inferInstance := by
  unfold thickened.instTopologicalSpace
  exact dite_eq_right_of_eq_false (eq_false hA)

/-- The topology of the thickened space of no data is induced by `thickenedEmptyEquiv` from the
Gromov topology. -/
theorem topologicalSpace_thickened_empty :
    thickened.instTopologicalSpace (Jfam := Jfam) (β := β) (A := ∅) =
      .induced (thickenedEmptyEquiv Jfam g n β) inferInstance := by
  unfold thickened.instTopologicalSpace
  exact dite_eq_left_of_eq_true (eq_self _)

/-- The Gromov topology is the supremum, over the thickening data `α`, of the topologies
coinduced by the footprint maps from the zero sets of the thickened spaces of `{α}`, with their
own topologies, followed by `thickenedEmptyEquiv`. -/
theorem moduli.topologicalSpace_def :
    moduli.instTopologicalSpace (Jfam := Jfam) (g := g) (n := n) (β := β) =
      ⨆ α : Datum I M g n, .coinduced
        (fun z ↦ thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset {α}) z))
        inferInstance := by
  unfold moduli.instTopologicalSpace
  simp_rw [← topologicalSpace_thickened_eq_induced_graph (Finset.singleton_nonempty _).ne_empty]
  with_reducible_and_instances rfl

/-- **The graph map is an embedding** for a set of data that is not empty. -/
theorem isEmbedding_graph (hA : A ≠ ∅) : IsEmbedding (graph Jfam β A) :=
  ⟨⟨topologicalSpace_thickened_eq_induced_graph hA⟩, graph_injective hA⟩

/-- **The thickened spaces are Hausdorff** for a set of data that is not empty, when the space of
parameters and the manifold are. -/
theorem t2Space_thickened [T2Space P] [T2Space M] (hA : A ≠ ∅) :
    T2Space (thickened Jfam g n β A) :=
  (isEmbedding_graph hA).t2Space

/-- **The thickened spaces are pseudo-metrizable** for a set `A` of data that is not empty, when
the space of parameters, the manifold and the total spaces of the charts of the data are
pseudo-metrizable: the graph map embeds the thickened space into a product of pseudo-metrizable
spaces, the compact subsets of a pseudo-metrizable space with the Vietoris topology being
pseudo-metrizable (`TopologicalSpace.Compacts.pseudoMetrizableSpace`). -/
theorem pseudoMetrizableSpace_thickened [TopologicalSpace.PseudoMetrizableSpace P]
    [TopologicalSpace.PseudoMetrizableSpace M]
    [∀ α : A, TopologicalSpace.PseudoMetrizableSpace α.val.chart.X] (hA : A ≠ ∅) :
    TopologicalSpace.PseudoMetrizableSpace (thickened Jfam g n β A) :=
  (isEmbedding_graph hA).isInducing.pseudoMetrizableSpace

/-- **The thickened spaces are first countable** for a set `A` of data that is not empty, when
the space of parameters is first countable and the manifold is pseudo-metrizable, so that
continuity at a point of a thickened space can be checked along sequences.

The total spaces of the charts need not be metrizable, but each compact subset of
`M × ∀ α : A, 𝒞 α` lies in an open box `M × ∏ α, U α` with every `U α` metrizable
(`IsCompact.exists_isOpen_superset_metrizableSpace`: the total spaces are locally compact and
Hausdorff, and their points have second countable open neighbourhoods), so that the space of
compact sets is first countable
(`TopologicalSpace.Compacts.firstCountableTopology_of_forall_isCompact`). -/
theorem firstCountableTopology_thickened [FirstCountableTopology P]
    [TopologicalSpace.PseudoMetrizableSpace M] (hA : A ≠ ∅) :
    FirstCountableTopology (thickened Jfam g n β A) := by
  suffices FirstCountableTopology (TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X))) from
    (isEmbedding_graph hA).isInducing.firstCountableTopology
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

/-- The image in the charts, the second coordinate of the graph map, depends continuously on the
point of the thickened space of a set of data that is not empty. -/
theorem continuous_fst_snd_graph (hA : A ≠ ∅) :
    Continuous fun c : thickened Jfam g n β A ↦ (graph Jfam β A c).2.1 :=
  (continuous_fst.comp continuous_snd).comp (isEmbedding_graph hA).continuous

/-- The vectors of the data, the third coordinate of the graph map, depend continuously on the
point of the thickened space of a set of data that is not empty. -/
theorem continuous_snd_snd_graph (hA : A ≠ ∅) :
    Continuous fun c : thickened Jfam g n β A ↦ (graph Jfam β A c).2.2 :=
  (continuous_snd.comp continuous_snd).comp (isEmbedding_graph hA).continuous

/-! ### The parameter of a point of a thickened space -/

section

omit [TopologicalSpace P]

variable (A) in
/-- **The parameter** of a point of the thickened space of `A`: the parameter `x.p` of any
thickened map `x` of its class (`thickened.param_mk`), which is well defined since arrows of
thickened maps keep the parameter. -/
def thickened.param : thickened Jfam g n β A → P :=
  ObjectProperty.IsoClasses.lift (fun x _ ↦ x.p) fun _ _ _ _ f ↦
    ThickenedMap.p_eq_of_hom f

@[simp]
theorem thickened.param_mk (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x)) :
    thickened.param A (ObjectProperty.IsoClasses.mk x hx) = x.p :=
  ObjectProperty.IsoClasses.lift_mk _ _ x hx

/-- The first coordinate of the graph map is the parameter. -/
@[simp]
theorem fst_graph (c : thickened Jfam g n β A) : (graph Jfam β A c).1 = thickened.param A c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx => rw [graph_mk, thickened.param_mk]

/-- The third coordinate of the graph map, at a datum `α`, is the Kuranishi map of `α`. -/
@[simp]
theorem snd_snd_graph (c : thickened Jfam g n β A) (α : A) :
    (graph Jfam β A c).2.2 α = kuranishi A α c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx => rw [graph_mk, kuranishi_mk]

/-- The groups of the data keep the parameter. -/
@[simp]
theorem thickened.param_smul (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    thickened.param A (γ • c) = thickened.param A c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx => rw [thickened.smul_mk, thickened.param_mk, thickened.param_mk, ThickenedMap.smul_p]

/-- **The footprint maps keep the parameter**: the parameter of the image of a point under the
footprint map of `A ⊆ B` is the parameter of that point. -/
@[simp]
theorem thickened.param_footprintMap {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    thickened.param A (footprintMap h c) = thickened.param B c.val := by
  obtain ⟨c, hc⟩ := c
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx =>
    rw [footprintMap_mk, thickened.param_mk, thickened.param_mk, ThickenedMap.restrict_p]

/-- Through `thickenedEmptyEquiv`, the parameter of the thickened space of no data is the
parameter of the moduli space. -/
@[simp]
theorem moduli.param_thickenedEmptyEquiv (c : thickened Jfam g n β ∅) :
    (thickenedEmptyEquiv Jfam g n β c).param = thickened.param ∅ c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx => rw [thickenedEmptyEquiv_mk, moduli.param_mk, ThickenedMap.toStableMap_p,
      thickened.param_mk]

end

/-- The parameter is continuous on the thickened space of a set of data that is not empty, as the
first coordinate of the graph map. -/
theorem thickened.continuous_param_of_ne_empty (hA : A ≠ ∅) :
    Continuous (thickened.param (Jfam := Jfam) (β := β) A) := by
  simpa only [Function.comp_def, fst_graph] using
    continuous_fst.comp (isEmbedding_graph (Jfam := Jfam) (β := β) hA).continuous

/-! ### The thickened space of no data, the footprint maps and the action -/

/-- **The thickened space of no data is homeomorphic to the moduli space**, with the Gromov
topology, through `thickenedEmptyEquiv`. -/
def thickenedEmptyHomeomorph (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) : thickened Jfam g n β ∅ ≃ₜ moduli Jfam g n β :=
  (thickenedEmptyEquiv Jfam g n β).toHomeomorphOfIsInducing ⟨topologicalSpace_thickened_empty⟩

@[simp]
theorem toEquiv_thickenedEmptyHomeomorph :
    (thickenedEmptyHomeomorph Jfam g n β).toEquiv = thickenedEmptyEquiv Jfam g n β :=
  (rfl)

@[simp]
theorem coe_thickenedEmptyHomeomorph :
    ⇑(thickenedEmptyHomeomorph Jfam g n β) = thickenedEmptyEquiv Jfam g n β :=
  (rfl)

@[simp]
theorem coe_thickenedEmptyHomeomorph_symm :
    ⇑(thickenedEmptyHomeomorph Jfam g n β).symm = (thickenedEmptyEquiv Jfam g n β).symm :=
  (rfl)

/-- **The universal property of the Gromov topology**: a map from the moduli space is continuous
exactly when, for every datum `α`, its composite with the footprint map from the zero set of the
thickened space of `{α}` to the thickened space of no data, followed by `thickenedEmptyEquiv`,
is. -/
theorem continuous_moduli_iff {Y : Type*} [TopologicalSpace Y] {f : moduli Jfam g n β → Y} :
    Continuous f ↔ ∀ α : Datum I M g n,
      Continuous fun z ↦ f (thickenedEmptyEquiv Jfam g n β (footprintMap
        (Finset.empty_subset {α}) z)) :=
  continuous_iff_of_eq_iSup_coinduced moduli.topologicalSpace_def

/-- The footprint map from the zero set of the thickened space of one datum to the thickened
space of no data is continuous, into the moduli space. -/
theorem continuous_thickenedEmptyEquiv_footprintMap (α : Datum I M g n) :
    Continuous fun z ↦ thickenedEmptyEquiv Jfam g n β (footprintMap
      (Finset.empty_subset {α}) z) :=
  continuous_of_eq_iSup_coinduced moduli.topologicalSpace_def α

/-- **The open sets of the thickened space of no data**: a set is open exactly when, for every
datum `α`, its preimage under the footprint map from the zero set of the thickened space of `{α}`
is open. -/
theorem isOpen_thickened_empty_iff {V : Set (thickened Jfam g n β ∅)} :
    IsOpen V ↔ ∀ α : Datum I M g n, IsOpen (footprintMap (Finset.empty_subset {α}) ⁻¹' V) := by
  rw [← (thickenedEmptyHomeomorph Jfam g n β).symm.isOpen_preimage,
    coe_thickenedEmptyHomeomorph_symm,
    isOpen_iff_of_eq_iSup_coinduced moduli.topologicalSpace_def]
  simp only [← Set.preimage_comp, Function.comp_def, Equiv.symm_apply_apply]

/-- The footprint map of `A ⊆ B` is continuous when `A` is not empty: through the graph maps, it
forgets the charts and the vectors of the data of `B \ A` (`graph_footprintMap`). -/
private theorem continuous_footprintMap_of_ne_empty {B : Finset (Datum I M g n)} (hA : A ≠ ∅)
    (h : A ⊆ B) : Continuous (footprintMap (Jfam := Jfam) (β := β) h) := by
  have hB : B ≠ ∅ := ((Finset.ne_empty_iff_nonempty.mp hA).mono h).ne_empty
  refine (isEmbedding_graph hA).continuous_iff.mpr ?_
  simp only [Function.comp_def, graph_footprintMap, fst_graph]
  exact ((thickened.continuous_param_of_ne_empty hB).comp continuous_subtypeVal).prodMk
    (((continuous_id.prodMap (Finset.continuous_restrict₂ h)).compacts_map.comp
      ((continuous_fst_snd_graph hB).comp continuous_subtypeVal)).prodMk
      ((Finset.continuous_restrict₂ h).comp ((continuous_snd_snd_graph hB).comp
        continuous_subtypeVal)))

/-- The footprint map between zero sets of `A ⊆ C ⊆ B` is continuous when the footprint map of
`C ⊆ B` is. This is a step of `continuous_footprintMap`, which uses it for `C` not empty, and
of `continuous_footprintMapZeroSet`. -/
private theorem continuous_footprintMapZeroSet_of_continuous {B C : Finset (Datum I M g n)}
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hf : Continuous (footprintMap (Jfam := Jfam) (β := β) hCB)) :
    Continuous (footprintMapZeroSet (Jfam := Jfam) (β := β) hAC hCB) := by
  rw [footprintMapZeroSet_def]
  exact (hf.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _

/-- **The footprint maps are continuous**: for finite sets `A ⊆ B` of data, the footprint map from
the zero set of the Kuranishi maps of the data of `B \ A`, with the topology of a subspace of the
thickened space of `B`, to the thickened space of `A`, is continuous. This is the form of the
field `TauCeti.ImplicitAtlas.Core.continuous_footprintMap`. -/
@[fun_prop]
theorem continuous_footprintMap {B : Finset (Datum I M g n)} (h : A ⊆ B) :
    Continuous (footprintMap (Jfam := Jfam) (β := β) h) := by
  by_cases hA : A = ∅
  · subst hA
    by_cases hB : B = ∅
    · subst hB
      refine continuous_subtypeVal.congr fun c ↦ ?_
      exact (footprintMap_self ∅ c.val).symm
    obtain ⟨α, hα⟩ := Finset.ne_empty_iff_nonempty.mp hB
    have hαB : {α} ⊆ B := Finset.singleton_subset_iff.mpr hα
    -- The footprint map of `∅ ⊆ B` factors through that of `{α} ⊆ B`
    -- (`footprintMap_footprintMapZeroSet`).
    have hcont := continuous_footprintMapZeroSet_of_continuous (Jfam := Jfam) (β := β)
      (Finset.empty_subset _) hαB
      (continuous_footprintMap_of_ne_empty (Finset.singleton_nonempty α).ne_empty hαB)
    refine (((thickenedEmptyHomeomorph Jfam g n β).symm.continuous.comp
      (continuous_thickenedEmptyEquiv_footprintMap α)).comp hcont).congr fun c ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, coe_thickenedEmptyHomeomorph_symm,
      Equiv.symm_apply_apply, footprintMap_footprintMapZeroSet]
  · exact continuous_footprintMap_of_ne_empty hA h

/-- **The footprint maps between zero sets are continuous**: for `A ⊆ C ⊆ B`, the map
`footprintMapZeroSet` from the zero set of the data of `B \ A` to that of the data of `C \ A`,
with the topologies of subspaces of the thickened spaces, is continuous. -/
@[fun_prop]
theorem continuous_footprintMapZeroSet {B C : Finset (Datum I M g n)} (hAC : A ⊆ C)
    (hCB : C ⊆ B) : Continuous (footprintMapZeroSet (Jfam := Jfam) (β := β) hAC hCB) :=
  continuous_footprintMapZeroSet_of_continuous hAC hCB (continuous_footprintMap hCB)

/-- **The Kuranishi maps are continuous.** This is the form of the field
`TauCeti.ImplicitAtlas.Core.continuous_kuranishi`. -/
@[fun_prop]
theorem continuous_kuranishi (α : A) : Continuous (kuranishi (Jfam := Jfam) (β := β) A α) := by
  have h : kuranishi A α = (fun q ↦ q.2.2 α) ∘ graph Jfam β A := by
    funext c
    rw [Function.comp_apply, snd_snd_graph]
  rw [h]
  exact (continuous_apply α).comp (continuous_snd_snd_graph (Finset.ne_empty_of_mem α.property))

/-- **The groups of the data act by homeomorphisms** on the thickened spaces. -/
instance thickened.instContinuousConstSMul :
    ContinuousConstSMul ((α : A) → α.val.Γ) (thickened Jfam g n β A) where
  continuous_const_smul γ := by
    by_cases hA : A = ∅
    · subst hA
      refine continuous_id.congr fun c ↦ ?_
      rw [Subsingleton.elim γ 1, one_smul, id]
    have hg := (isEmbedding_graph (Jfam := Jfam) (β := β) hA).continuous
    refine (isEmbedding_graph hA).continuous_iff.mpr ?_
    simp only [Function.comp_def, graph_smul]
    have hρ :=
      ((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ).continuous
    fun_prop

variable (Jfam β A) in
/-- **The action of the groups of the data** on the thickened space of `A`, as a homomorphism to
its group of homeomorphisms: `act A γ c = γ • c`. This is the form of the datum `act` of
`TauCeti.ImplicitAtlas.Core`. -/
def act : ((α : A) → α.val.Γ) →* (thickened Jfam g n β A ≃ₜ thickened Jfam g n β A) :=
  Homeomorph.smulHom _ _

theorem act_def : act Jfam β A = Homeomorph.smulHom _ _ :=
  (rfl)

@[simp]
theorem act_apply (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    act Jfam β A γ c = γ • c := by
  rw [act_def, Homeomorph.smulHom_apply, Homeomorph.smul_apply]

/-- **The action keeps the parameter.** -/
theorem thickened.param_act (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    thickened.param A (act Jfam β A γ c) = thickened.param A c := by
  rw [act_apply, thickened.param_smul]

/-- **The parameter is continuous on the moduli space**, with the Gromov topology. -/
@[fun_prop]
theorem moduli.continuous_param :
    Continuous (moduli.param (Jfam := Jfam) (g := g) (n := n) (β := β)) := by
  refine continuous_moduli_iff.mpr fun α ↦ ?_
  simp only [moduli.param_thickenedEmptyEquiv, thickened.param_footprintMap]
  exact (thickened.continuous_param_of_ne_empty (Finset.singleton_nonempty α).ne_empty).comp
    continuous_subtypeVal

/-- **The parameter is continuous** on every thickened space. -/
@[fun_prop]
theorem thickened.continuous_param :
    Continuous (thickened.param (Jfam := Jfam) (β := β) A) := by
  by_cases hA : A = ∅
  · subst hA
    simpa only [Function.comp_def, coe_thickenedEmptyHomeomorph,
      moduli.param_thickenedEmptyEquiv] using
      moduli.continuous_param.comp (thickenedEmptyHomeomorph Jfam g n β).continuous
  · exact thickened.continuous_param_of_ne_empty hA

end StableMap

end SymplecticGeometry

end
