/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Algebra.ConstMulAction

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
  `P` and `M` are (`SymplecticGeometry.StableMap.t2Space_thickened`). On a compact metric space
  the Vietoris topology of the compact sets is that of the Hausdorff distance, so this is
  Pardon's topology without a choice of metric, with the parameter as a further coordinate.
* The Gromov topology of `SymplecticGeometry.StableMap.moduli Jfam g n β` is the final topology
  of the footprint maps from the zero sets of the thickened spaces of one datum to the thickened
  space of no data, read in the moduli space through
  `SymplecticGeometry.StableMap.thickenedEmptyEquiv`
  (`SymplecticGeometry.StableMap.continuous_moduli_iff`).
* The thickened space of no data carries the Gromov topology through `thickenedEmptyEquiv`, which
  is then a homeomorphism (`SymplecticGeometry.StableMap.thickenedEmptyHomeomorph`).

The topology of the thickened spaces is defined by cases on `A = ∅`; later files use the lemmas
`SymplecticGeometry.StableMap.isEmbedding_graph`,
`SymplecticGeometry.StableMap.topologicalSpace_thickened_eq_induced_graph` and
`SymplecticGeometry.StableMap.thickenedEmptyHomeomorph` in place of that case split.

The action of the groups of the data is by homeomorphisms (a `ContinuousConstSMul` instance), so
it is a homomorphism `SymplecticGeometry.StableMap.act A` to the homeomorphism group of the
thickened space, and the Kuranishi maps are continuous
(`SymplecticGeometry.StableMap.continuous_kuranishi`): these are the forms of the data `act` and
`continuous_kuranishi` of `TauCeti.ImplicitAtlas.Core`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.4.
-/

public noncomputable section

open scoped Manifold ContDiff
open TauCeti Topology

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

/-- **The graph map is an embedding** for a set of data that is not empty. -/
theorem isEmbedding_graph (hA : A ≠ ∅) : IsEmbedding (graph Jfam β A) :=
  ⟨⟨topologicalSpace_thickened_eq_induced_graph hA⟩, graph_injective hA⟩

/-- **The thickened spaces are Hausdorff** for a set of data that is not empty, when the space of
parameters and the manifold are. -/
theorem t2Space_thickened [T2Space P] [T2Space M] (hA : A ≠ ∅) :
    T2Space (thickened Jfam g n β A) :=
  (isEmbedding_graph hA).t2Space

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

/-- The topology of the zero set of the footprint map from the thickened space of one datum is
induced by the graph map. -/
private theorem topologicalSpace_kuranishiZeroSet_singleton (α : Datum I M g n) :
    (inferInstance : TopologicalSpace
        (kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) ∅ {α})) =
      .induced Subtype.val (.induced (graph Jfam β {α}) inferInstance) :=
  congrArg (TopologicalSpace.induced Subtype.val)
    (topologicalSpace_thickened_eq_induced_graph (Finset.singleton_nonempty α).ne_empty)

/-- **The universal property of the Gromov topology**: a map from the moduli space is continuous
exactly when, for every datum `α`, its composite with the footprint map from the zero set of the
thickened space of `{α}` to the thickened space of no data, followed by `thickenedEmptyEquiv`,
is. -/
theorem continuous_moduli_iff {Y : Type*} [TopologicalSpace Y] {f : moduli Jfam g n β → Y} :
    Continuous f ↔ ∀ α : Datum I M g n,
      Continuous fun z ↦ f (thickenedEmptyEquiv Jfam g n β (footprintMap
        (Finset.empty_subset {α}) z)) := by
  refine continuous_iSup_dom.trans (forall_congr' fun α ↦ ?_)
  rw [continuous_coinduced_dom, ← topologicalSpace_kuranishiZeroSet_singleton]
  rfl

/-- The footprint map from the zero set of the thickened space of one datum to the thickened
space of no data is continuous, into the moduli space. -/
theorem continuous_thickenedEmptyEquiv_footprintMap (α : Datum I M g n) :
    Continuous fun z ↦ thickenedEmptyEquiv Jfam g n β (footprintMap
      (Finset.empty_subset {α}) z) :=
  continuous_moduli_iff.mp continuous_id α

/-- **The Kuranishi maps are continuous.** This is the form of the field
`TauCeti.ImplicitAtlas.Core.continuous_kuranishi`. -/
@[fun_prop]
theorem continuous_kuranishi (α : A) : Continuous (kuranishi (Jfam := Jfam) (β := β) A α) := by
  have h : kuranishi A α = (fun q ↦ q.2.2 α) ∘ graph Jfam β A := by
    funext c
    induction c with | h x hx => simp
  rw [h]
  exact ((continuous_apply α).comp (continuous_snd.comp continuous_snd)).comp
    (isEmbedding_graph (Finset.ne_empty_of_mem α.property)).continuous

/-- **The groups of the data act by homeomorphisms** on the thickened spaces. -/
instance thickened.instContinuousConstSMul :
    ContinuousConstSMul ((α : A) → α.val.Γ) (thickened Jfam g n β A) where
  continuous_const_smul γ := by
    by_cases hA : A = ∅
    · subst hA
      refine continuous_id.congr fun c ↦ ?_
      rw [Subsingleton.elim γ 1, one_smul, id]
    refine (isEmbedding_graph hA).continuous_iff.mpr ?_
    have h : graph Jfam β A ∘ (γ • ·) = (fun q ↦ (q.1, q.2.1.map (Prod.map id fun q α ↦ γ α • q α)
        (continuous_id.prodMap (continuous_pi fun α ↦ (continuous_apply α).const_smul (γ α))),
        fun α ↦ α.val.ρ (γ α) (q.2.2 α))) ∘ graph Jfam β A :=
      funext (graph_smul γ)
    rw [h]
    refine Continuous.comp ?_ (isEmbedding_graph hA).continuous
    refine continuous_fst.prodMk (((Continuous.compacts_map _).comp
      (continuous_fst.comp continuous_snd)).prodMk (continuous_pi fun α ↦ ?_))
    exact (LinearMap.continuous_of_finiteDimensional (α.val.ρ (γ α))).comp
      ((continuous_apply α).comp (continuous_snd.comp continuous_snd))

variable (Jfam β A) in
/-- **The action of the groups of the data** on the thickened space of `A`, as a homomorphism to
its group of homeomorphisms: `act A γ c = γ • c`. This is the form of the datum `act` of
`TauCeti.ImplicitAtlas.Core`. -/
def act : ((α : A) → α.val.Γ) →* (thickened Jfam g n β A ≃ₜ thickened Jfam g n β A) where
  toFun γ := Homeomorph.smul γ
  map_one' := Homeomorph.ext fun c ↦ (one_smul ((α : A) → α.val.Γ) c :)
  map_mul' γ δ := Homeomorph.ext fun c ↦ (mul_smul γ δ c :)

@[simp]
theorem act_apply (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    act Jfam β A γ c = γ • c :=
  (rfl)

end StableMap

end SymplecticGeometry

end
