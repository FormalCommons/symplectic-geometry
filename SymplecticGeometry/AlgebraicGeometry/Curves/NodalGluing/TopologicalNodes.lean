/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.Topology.Connected.PuncturedNhds
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Topology.Constructions.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The nodes of a glued curve are determined by its topology

Let the components of a glued curve `GluedCurve d` be Hausdorff, with finitely many flag pairs,
and let every point of every component have arbitrarily small neighbourhoods whose punctures are
connected, as on a complex curve. Then the nodes are the points of the glued curve without that
property (`TauCeti.NodalGluing.notMem_nodeSet_iff`). Away from the nodes the quotient map is an
open embedding, so the property passes from the component to the glued curve; at a node the two
branches give, after the node is removed, two disjoint open sets that every small neighbourhood
meets (`TauCeti.NodalGluing.exists_mem_nhds_forall_not_isConnected_sdiff_singleton`).

Hence a homeomorphism of glued curves maps nodes exactly to nodes
(`TauCeti.NodalGluing.mem_nodeSet_iff_of_homeomorph`), with no assumption on structure sheaves:
this is the hypothesis `hN` of Tau Ceti's `TauCeti.NodalGluing.liftHomeomorph`. For components
charted on a real normed space of dimension at least two, such as complex curves, the hypothesis
on the components holds by `TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton`
(`TauCeti.NodalGluing.mem_nodeSet_iff_of_homeomorph_of_one_lt_rank`,
`TauCeti.NodalGluing.mem_nodeSet_iff_of_homeomorph_complex`).

Tau Ceti's `TauCeti.NodalGluing.mem_nodeSet_iff_of_isIso_stalkMap` gives the same conclusion for
isomorphisms of the structure sheaves, from the stalks.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*][RobbinSalamon2006]
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D
-/

public section

open Set Filter Topology

namespace TauCeti

namespace NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  {d : FlagPairData ι Flag X}

/-- A point of the normalization that is not a flag point, and has arbitrarily small
neighbourhoods with connected punctures, gives a point of the glued curve with the same
property. -/
theorem exists_mem_nhds_subset_isConnected_sdiff_singleton_mk [∀ i, T1Space (X i)] [Finite Flag]
    {x : Σ i, X i} (hx : x ∉ flagPointSet d)
    (hX : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})) :
    ∀ W ∈ 𝓝 (Quotient.mk (gluedRelSetoid d) x), ∃ V ∈ 𝓝 (Quotient.mk (gluedRelSetoid d) x),
      V ⊆ W ∧ IsConnected (V \ {Quotient.mk (gluedRelSetoid d) x}) :=
  exists_mem_nhds_subset_isConnected_sdiff_singleton_of_map_nhds_eq
    ((flagPointSet_finite d).isClosed.isOpen_compl.mem_nhds hx)
    continuous_quotient_mk'.continuousOn
    (fun _ hy _ _ h ↦ eq_of_mk_eq_of_notMem_flagPointSet hy h)
    (map_mk_nhds_of_notMem_flagPointSet hx) hX

/-- **A node cuts its small neighbourhoods.** If no flag point is isolated in its component, a
node `z` of the glued curve has a neighbourhood `W` such that for every neighbourhood `V ⊆ W` of
`z`, the punctured set `V \ {z}` is not connected: near `z` it falls into the two disjoint open
sets given by the two branches of the node. -/
theorem exists_mem_nhds_forall_not_isConnected_sdiff_singleton [∀ i, T2Space (X i)] [Finite Flag]
    (hX : ∀ x ∈ flagPointSet d, (𝓝[≠] x).NeBot) {z : GluedCurve d} (hz : z ∈ nodeSet d) :
    ∃ W ∈ 𝓝 z, ∀ V ∈ 𝓝 z, V ⊆ W → ¬IsConnected (V \ {z}) := by
  set mk := Quotient.mk (gluedRelSetoid d)
  have hmk : Continuous mk := continuous_quotient_mk'
  have hflag (q : Flag × Bool) : flagPoint d q ∈ flagPointSet d := by
    rw [flagPointSet_eq_range]; exact mem_range_self q
  rw [← image_flagPointSet, flagPointSet_eq_range] at hz
  obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hz
  -- The two branches `a` and `b` of the node, separated by disjoint open sets `u` and `v`
  -- that meet no other flag point.
  set a := flagPoint d p
  set b := flagPoint d (p.1, !p.2)
  have hab : a ≠ b := fun h ↦ by simpa using congrArg Prod.snd (flagPoint_injective d h)
  have hfin := flagPointSet_finite d
  obtain ⟨u₀, v₀, hu₀, hv₀, hau₀, hbv₀, huv₀⟩ := t2_separation hab
  set u := u₀ \ (flagPointSet d \ {a})
  set v := v₀ \ (flagPointSet d \ {b})
  have hu : IsOpen u := hu₀.sdiff hfin.sdiff.isClosed
  have hv : IsOpen v := hv₀.sdiff hfin.sdiff.isClosed
  have hau : a ∈ u := ⟨hau₀, fun h ↦ h.2 rfl⟩
  have hbv : b ∈ v := ⟨hbv₀, fun h ↦ h.2 rfl⟩
  have huv : Disjoint u v := huv₀.mono sdiff_subset sdiff_subset
  -- Without the branch points, `u` and `v` contain no flag point.
  have hu' : u \ {a} ⊆ (flagPointSet d)ᶜ := fun y hy hyF ↦ hy.1.2 ⟨hyF, hy.2⟩
  have hv' : v \ {b} ⊆ (flagPointSet d)ᶜ := fun y hy hyF ↦ hy.1.2 ⟨hyF, hy.2⟩
  have hmkab : mk b = mk a := (mk_eq_mk_flagPoint_iff (d := d)).2 (.inr rfl)
  -- The image of `u ∪ v` is an open neighbourhood of the node.
  have hW : IsOpen (mk '' (u ∪ v)) := by
    refine Setoid.isOpen_image_quotient_mk _ (hu.union hv) fun w y hw hwy ↦ ?_
    have hwy : mk w = mk y := Quotient.sound hwy
    by_cases hwF : w ∈ flagPointSet d
    · have hy : mk y = mk a := by
        rcases hw with hw | hw
        · rw [← hwy, by_contra fun h ↦ hw.2 ⟨hwF, h⟩]
        · rw [← hwy, by_contra fun h ↦ hw.2 ⟨hwF, h⟩, hmkab]
      rcases (mk_eq_mk_flagPoint_iff (d := d)).1 hy with rfl | rfl
      exacts [.inl hau, .inr hbv]
    · rwa [← eq_of_mk_eq_of_notMem_flagPointSet hwF hwy]
  refine ⟨mk '' (u ∪ v), hW.mem_nhds ⟨a, .inl hau, rfl⟩, fun V hV hVW hVc ↦ ?_⟩
  -- The punctured neighbourhood lies in the images `A` and `B` of the punctured branches.
  set A := mk '' (u \ {a})
  set B := mk '' (v \ {b})
  have hA : IsOpen A := Setoid.isOpen_image_quotient_mk _ (hu.sdiff isClosed_singleton)
    fun _ _ hw hwy ↦ eq_of_mk_eq_of_notMem_flagPointSet (hu' hw) (Quotient.sound hwy) ▸ hw
  have hB : IsOpen B := Setoid.isOpen_image_quotient_mk _ (hv.sdiff isClosed_singleton)
    fun _ _ hw hwy ↦ eq_of_mk_eq_of_notMem_flagPointSet (hv' hw) (Quotient.sound hwy) ▸ hw
  have hVAB : V \ {mk a} ⊆ A ∪ B := by
    rintro x ⟨hxV, hxa⟩
    obtain ⟨w, hw | hw, rfl⟩ := hVW hxV
    · exact .inl ⟨w, ⟨hw, fun h ↦ hxa (congrArg mk h)⟩, rfl⟩
    · exact .inr ⟨w, ⟨hw, fun h ↦ hxa ((congrArg mk h).trans hmkab)⟩, rfl⟩
  -- Every neighbourhood of the node meets both `A` and `B`, since the branches are not isolated.
  have hmeet {c : Σ i, X i} {t : Set (Σ i, X i)} (hc : c ∈ flagPointSet d) (ht : IsOpen t)
      (hct : c ∈ t) (hmkc : mk c = mk a) (htF : t \ {c} ⊆ (flagPointSet d)ᶜ) :
      (V \ {mk a} ∩ mk '' (t \ {c})).Nonempty := by
    have hVc : mk ⁻¹' V ∩ t ∈ 𝓝 c :=
      inter_mem (hmk.continuousAt.preimage_mem_nhds (hmkc ▸ hV)) (ht.mem_nhds hct)
    obtain ⟨y, hyc, hyV, hyt⟩ := ((hX c hc).nonempty_of_mem
      (inter_mem_nhdsWithin {c}ᶜ hVc))
    have hy : y ∈ t \ {c} := ⟨hyt, hyc⟩
    refine ⟨mk y, ⟨hyV, fun h ↦ htF hy ?_⟩, y, hy, rfl⟩
    have hya : mk y = mk a := mem_singleton_iff.1 h
    rcases (mk_eq_mk_flagPoint_iff (d := d)).1 hya with rfl | rfl
    exacts [hflag _, hflag _]
  have hAne := hmeet (hflag p) hu hau rfl hu'
  have hBne := hmeet (hflag _) hv hbv hmkab hv'
  obtain ⟨x, -, hxA, hxB⟩ := hVc.isPreconnected A B hA hB hVAB hAne hBne
  obtain ⟨y, hy, rfl⟩ := hxA
  obtain ⟨y', hy', hyy'⟩ := hxB
  rw [eq_of_mk_eq_of_notMem_flagPointSet (hv' hy') hyy'] at hy'
  exact huv.ne_of_mem hy.1 hy'.1 rfl

/-- **The nodes are the topologically singular points.** Let every point of the components have
arbitrarily small neighbourhoods with connected punctures. A point `z` of the glued curve is not a
node exactly when it has the same property. -/
theorem notMem_nodeSet_iff [∀ i, T2Space (X i)] [Finite Flag]
    (hX : ∀ x : Σ i, X i, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}))
    (z : GluedCurve d) :
    z ∉ nodeSet d ↔ ∀ W ∈ 𝓝 z, ∃ V ∈ 𝓝 z, V ⊆ W ∧ IsConnected (V \ {z}) := by
  refine ⟨fun hz ↦ ?_, fun hz hzN ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    exact exists_mem_nhds_subset_isConnected_sdiff_singleton_mk
      (mk_mem_nodeSet_iff.not.1 hz) (hX x)
  · obtain ⟨W, hW, hWc⟩ := exists_mem_nhds_forall_not_isConnected_sdiff_singleton
      (fun x _ ↦ nhdsNE_neBot_of_exists_isConnected_sdiff_singleton (hX x)) hzN
    obtain ⟨V, hV, hVW, hVc⟩ := hz W hW
    exact hWc V hV hVW hVc

variable {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  {d' : FlagPairData ι' Flag' X'}

/-- **A homeomorphism of glued curves maps nodes exactly to nodes**, when the components are
Hausdorff, the flag pairs finitely many, and every point of every component has arbitrarily small
neighbourhoods with connected punctures. -/
theorem mem_nodeSet_iff_of_homeomorph [∀ i, T2Space (X i)] [Finite Flag] [∀ i, T2Space (X' i)]
    [Finite Flag'] (h : GluedCurve d ≃ₜ GluedCurve d')
    (hX : ∀ x : Σ i, X i, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}))
    (hX' : ∀ x : Σ i, X' i, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}))
    (z : GluedCurve d) : h z ∈ nodeSet d' ↔ z ∈ nodeSet d := by
  rw [← not_iff_not, notMem_nodeSet_iff hX', notMem_nodeSet_iff hX,
    h.exists_mem_nhds_subset_isConnected_sdiff_singleton_iff]

/-- A homeomorphism of glued curves whose components are Hausdorff and charted on a real normed
space of dimension at least two maps nodes exactly to nodes. -/
theorem mem_nodeSet_iff_of_homeomorph_of_one_lt_rank {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : 1 < Module.rank ℝ E) [∀ i, ChartedSpace E (X i)]
    [∀ i, ChartedSpace E (X' i)] [∀ i, T2Space (X i)] [Finite Flag] [∀ i, T2Space (X' i)]
    [Finite Flag'] (h : GluedCurve d ≃ₜ GluedCurve d') (z : GluedCurve d) :
    h z ∈ nodeSet d' ↔ z ∈ nodeSet d :=
  mem_nodeSet_iff_of_homeomorph h
    (fun x _ ↦ exists_mem_nhds_subset_isConnected_sdiff_singleton (X := Σ i, X i) hE x)
    (fun x _ ↦ exists_mem_nhds_subset_isConnected_sdiff_singleton (X := Σ i, X' i) hE x) z

/-- **A homeomorphism of glued complex curves maps nodes exactly to nodes**: the hypothesis `hN`
of `TauCeti.NodalGluing.liftHomeomorph` holds for every homeomorphism of glued curves whose
components are Hausdorff and charted on `ℂ`, when the flag pairs are finitely many. -/
theorem mem_nodeSet_iff_of_homeomorph_complex [∀ i, ChartedSpace ℂ (X i)]
    [∀ i, ChartedSpace ℂ (X' i)] [∀ i, T2Space (X i)] [Finite Flag] [∀ i, T2Space (X' i)]
    [Finite Flag'] (h : GluedCurve d ≃ₜ GluedCurve d') (z : GluedCurve d) :
    h z ∈ nodeSet d' ↔ z ∈ nodeSet d :=
  mem_nodeSet_iff_of_homeomorph_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) h z

end NodalGluing

end TauCeti

end
