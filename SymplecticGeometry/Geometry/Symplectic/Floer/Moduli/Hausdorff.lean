/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.GromovTopology
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.InjectiveContraction

/-!
# Forgetting some of the extra marks of marked Floer trajectories

For an embedding `e : Fin m ↪ Fin r`, a marked trajectory with `r` extra marks can keep only the
extra marks `e i`, as long as its domain with these marks is still a stable tree of spheres:
`SymplecticGeometry.Floer.MarkedTrajectory.restrictMarks`. This is compatible with isomorphisms,
so it gives a map `SymplecticGeometry.Floer.markedModuli.restrictMarks` from the set
`markedModuli.restrictMarksSet e` of classes whose kept marks are stable to the classes with `m`
extra marks. This file shows that this set is open and that the map is continuous for the Gromov
topologies, and that it commutes with forgetting all extra marks.

The labels of the marks are `Fin 2 ⊕ Fin r`, and `e` acts on them as
`markLabelEmbedding e = Function.Embedding.sumMap (.refl _) e`. On the universal curves, forgetting
the marks outside its range is `StableCurve.forget` along `(markLabelEmbedding e).optionMap`. On
the fibre over a stable tree, forgetting marks is the contraction read through `fiberHomeomorph`
(`StableCurve.TreeCurve.forget_fiberHomeomorph`), and the contraction is the identity when the
tree with the kept marks is already stable
(`StableCurve.TreeCurve.forget_fiberHomeomorph_of_isStable_reindex`). So the forgetful
map of universal curves, times the identity of the target, carries the graph of a marked
trajectory onto the graph of the one with fewer marks (`MarkedTrajectory.graph_restrictMarks`);
since graphs are compact, the image of the closure is the closure of the image. Images of compact
sets under a continuous map depend continuously on them for the Vietoris topology
(`Continuous.nonemptyCompacts_map`), which gives the continuity.

The condition that the kept marks are stable depends only on the point of the marked domain in
the space of stable curves (`StableCurve.TreeCurve.isStable_reindex_iff_of_toModuli_eq`), and it
is an open condition on that point (`StableCurve.isOpen_setOfPred_isStable_reindex`). That point
is the projection of the graph to the base of the universal curve, so the condition is open on
graphs.

The same projection gives the point of the marked domain of a class in the space of stable
curves, `SymplecticGeometry.Floer.markedModuli.markedDomain`: the graph lies over this single
point, so the point lies in an open set exactly when the graph lies in its preimage, and the map
is continuous.

## Main definitions

* `SymplecticGeometry.Floer.MarkedTrajectory.restrictMarks`: the marked trajectory with only the
  extra marks `e i` kept, when its domain with them is stable.
* `SymplecticGeometry.Floer.markedModuli.restrictMarksSet`: the classes of marked trajectories
  whose kept marks are stable.
* `SymplecticGeometry.Floer.markedModuli.restrictMarks`: the class with only the kept marks.
* `SymplecticGeometry.Floer.markedModuli.markedDomain`: the point of the marked domain of a class
  in the space of stable curves.

## Main results

* `SymplecticGeometry.Floer.MarkedTrajectory.graph_restrictMarks`: forgetting marks on the
  universal curves, times the identity of the target, carries the graph onto the graph of the
  marked trajectory with fewer marks.
* `SymplecticGeometry.Floer.markedModuli.isOpen_restrictMarksSet`: the set of classes whose kept
  marks are stable is open.
* `SymplecticGeometry.Floer.markedModuli.continuous_restrictMarks`: keeping only some extra marks
  is continuous on it.
* `SymplecticGeometry.Floer.markedModuli.forgetMarks_restrictMarks`: it commutes with forgetting
  all extra marks.
* `SymplecticGeometry.Floer.markedModuli.continuous_markedDomain`: the point of the marked domain
  depends continuously on the class.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the step
  of its proof where forgetting some of the added marks is continuous on the open set where the
  remaining ones keep the domain stable, and the convergence of the domains that the proof starts
  from.
-/

public noncomputable section

open CategoryTheory Set Topology TauCeti NodalGluing

namespace SymplecticGeometry

namespace Floer

open StableCurve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- The embedding of the labels of the marks of a marked trajectory with `m` extra marks into
those of one with `r` extra marks given by `e : Fin m ↪ Fin r`: it keeps the marks `x⁻` and `x⁺`
and sends the `i`-th extra mark to the `e i`-th. -/
abbrev markLabelEmbedding {m r : ℕ} (e : Fin m ↪ Fin r) : Fin 2 ⊕ Fin m ↪ Fin 2 ⊕ Fin r :=
  Function.Embedding.sumMap (.refl _) e

namespace MarkedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {m r : ℕ} (x : MarkedTrajectory σ p q r)
  (e : Fin m ↪ Fin r)

/-- **Keeping only some of the extra marks.** For `e : Fin m ↪ Fin r` such that the domain with
only the marks `x⁻`, `x⁺` and the extra marks `e i` is stable, the marked trajectory with the
same trajectory and only these marks, the `i`-th extra mark being the `e i`-th of `x`. -/
@[expose] def restrictMarks (h : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    MarkedTrajectory σ p q m where
  toTrajectory := x.toTrajectory
  isStable := x.isStable
  marking := x.marking.reindex (markLabelEmbedding e)
  marking_point_inl l := by
    rw [Marking.point_reindex]
    exact x.marking_point_inl l
  isStable_markedDomain := h

variable {x e} (h : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable)

/-- The marked trajectory with fewer marks has the trajectory of `x`. -/
@[simp]
theorem toTrajectory_restrictMarks : (x.restrictMarks e h).toTrajectory = x.toTrajectory :=
  (rfl)

/-- The marks of the marked trajectory with fewer marks are those of `x` with the labels in the
range of `markLabelEmbedding e`. -/
@[simp]
theorem marking_restrictMarks :
    (x.restrictMarks e h).marking = x.marking.reindex (markLabelEmbedding e) :=
  (rfl)

/-- The marked domain of the marked trajectory with fewer marks is the marked domain with the
other marks forgotten, without contracting. -/
theorem markedDomain_restrictMarks :
    (x.restrictMarks e h).markedDomain = x.markedDomain.reindex (markLabelEmbedding e) :=
  (rfl)

/-- **Forgetting marks on the universal curve sends `toCurve` to `toCurve`.** Forgetting along
`(markLabelEmbedding e).optionMap` sends the point of the universal curve of a point `z` of the
domain to the point of `z` for the marked trajectory with only the marks `e i` kept. -/
theorem forget_toCurve (h' : 3 ≤ Fintype.card (Option (Fin 2 ⊕ Fin m)))
    (z : GluedCurve x.domain.data) :
    StableCurve.forget (markLabelEmbedding e).optionMap h' (x.toCurve z) =
      (x.restrictMarks e h).toCurve z := by
  rw [toCurve_def, TreeCurve.forget_fiberHomeomorph_of_isStable_reindex _ _ h,
    (x.restrictMarks e h).toCurve_def z]
  -- The marked domain of `x.restrictMarks e h` is `x.markedDomain.reindex (markLabelEmbedding e)`
  -- by definition (`markedDomain_restrictMarks`), and the proofs of stability are equal.
  rfl

variable [CompactSpace M] [T2Space M]

/-- **The graph of the marked trajectory with fewer marks.** Forgetting marks on the universal
curves along `(markLabelEmbedding e).optionMap`, times the identity of `M × S¹ × Δⁿ`, carries
the graph of a marked trajectory onto the graph of the marked trajectory with only the extra
marks `e i` kept. -/
theorem graph_restrictMarks (h' : 3 ≤ Fintype.card (Option (Fin 2 ⊕ Fin m))) :
    (x.restrictMarks e h).graph = x.graph.map
      (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap h') id)
      ((continuous_forget _ h').prodMap continuous_id) := by
  refine TopologicalSpace.NonemptyCompacts.ext ?_
  rw [TopologicalSpace.NonemptyCompacts.coe_map, coe_graph, coe_graph,
    image_closure_of_isCompact x.isCompact_graph
      ((continuous_forget _ h').prodMap continuous_id).continuousOn, ← range_comp]
  congr 2
  funext z
  -- The second components agree since `x.restrictMarks e h` has the trajectory of `x`, so the
  -- same map `w`, by definition (`toTrajectory_restrictMarks`).
  exact Prod.ext (forget_toCurve h h' z.val).symm rfl

end MarkedTrajectory

namespace MarkedTrajectory.Iso

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {m r : ℕ} {x y : MarkedTrajectory σ p q r}
  {e : Fin m ↪ Fin r}

/-- An isomorphism of marked trajectories is an isomorphism of the marked trajectories with only
the extra marks `e i` kept. -/
def restrictMarks (f : x ⟶ y) (hx : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable)
    (hy : (y.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    x.restrictMarks e hx ⟶ y.restrictMarks e hy :=
  ⟨(f : x.Iso y).toHom, fun i ↦ by
    rw [marking_restrictMarks, marking_restrictMarks, Marking.point_reindex, Marking.point_reindex]
    exact f.apply_marking_point_inr (e i)⟩

end MarkedTrajectory.Iso

namespace markedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {m r : ℕ} (e : Fin m ↪ Fin r)

/-- **The classes whose kept marks are stable**: the classes of marked trajectories with `r`
extra marks that have a representative whose domain, with only the marks `x⁻`, `x⁺` and the
extra marks `e i`, is stable. -/
def restrictMarksSet : Set (markedModuli σ p q r) :=
  {c | ∃ x : MarkedTrajectory σ p q r, mk x = c ∧
    (x.markedDomain.reindex (markLabelEmbedding e)).IsStable}

variable {e}

theorem mk_mem_restrictMarksSet {x : MarkedTrajectory σ p q r}
    (hx : (x.markedDomain.reindex (markLabelEmbedding e)).IsStable) :
    mk x ∈ restrictMarksSet e :=
  ⟨x, rfl, hx⟩

/-- A class lies in `restrictMarksSet e` exactly when the domain of each of its marked
trajectories, with only the marks `x⁻`, `x⁺` and the extra marks `e i`, is stable. -/
theorem mk_mem_restrictMarksSet_iff {x : MarkedTrajectory σ p q r} :
    mk x ∈ restrictMarksSet e ↔ (x.markedDomain.reindex (markLabelEmbedding e)).IsStable := by
  refine ⟨fun ⟨y, hyx, hy⟩ ↦ ?_, mk_mem_restrictMarksSet⟩
  obtain ⟨f⟩ := mk_eq_mk_iff.1 hyx
  exact ((MarkedTrajectory.Iso.markedDomainIso f).reindex _).isStable_iff.1 hy

/-- **Keeping only some of the extra marks on classes**: on the classes whose kept marks are
stable, the class of the marked trajectory with only the extra marks `e i` kept, for any
representative (`restrictMarks_mk`). -/
def restrictMarks (c : restrictMarksSet (σ := σ) (p := p) (q := q) e) : markedModuli σ p q m :=
  mk (c.property.choose.restrictMarks e c.property.choose_spec.2)

/-- Keeping only some extra marks of a class is keeping them on any of its marked trajectories. -/
@[simp]
theorem restrictMarks_mk {x : MarkedTrajectory σ p q r} (hc : mk x ∈ restrictMarksSet e) :
    restrictMarks ⟨mk x, hc⟩ = mk (x.restrictMarks e (mk_mem_restrictMarksSet_iff.1 hc)) := by
  obtain ⟨f⟩ := mk_eq_mk_iff.1 hc.choose_spec.1
  exact mk_eq_mk_of_iso (MarkedTrajectory.Iso.restrictMarks f _ _)

/-- **Keeping some extra marks commutes with forgetting all of them.** -/
@[simp]
theorem forgetMarks_restrictMarks (c : restrictMarksSet (σ := σ) (p := p) (q := q) e) :
    forgetMarks m (restrictMarks c) = forgetMarks r c := by
  obtain ⟨c, hc⟩ := c
  induction c with | h x => ?_
  simp

variable [CompactSpace M] [T2Space M]

/-- **The graph of a class with fewer marks.** On the classes whose kept marks are stable,
forgetting marks on the universal curves along `(markLabelEmbedding e).optionMap`, times the
identity of `M × S¹ × Δⁿ`, carries the graph of a class onto the graph of the class with only the
extra marks `e i` kept. -/
theorem graph_restrictMarks (h' : 3 ≤ Fintype.card (Option (Fin 2 ⊕ Fin m)))
    (c : restrictMarksSet (σ := σ) (p := p) (q := q) e) :
    graph (restrictMarks c) = (graph (c : markedModuli σ p q r)).map
      (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap h') id)
      ((continuous_forget _ h').prodMap continuous_id) := by
  obtain ⟨c, hc⟩ := c
  induction c with | h x => ?_
  rw [restrictMarks_mk, graph_mk, graph_mk, MarkedTrajectory.graph_restrictMarks]

/-- **The classes whose kept marks are stable form an open set.** On the graph of a class, the
projection to the base of the universal curve is the point of the marked domain, and the
stability of the kept marks is an open condition on that point
(`StableCurve.isOpen_setOfPred_isStable_reindex`). -/
theorem isOpen_restrictMarksSet :
    IsOpen (restrictMarksSet (σ := σ) (p := p) (q := q) e) := by
  rcases Nat.lt_or_ge m 1 with hm | hm
  · -- Without extra marks, no domain with only the marks `x⁻` and `x⁺` is stable.
    convert isOpen_empty
    refine eq_empty_of_forall_notMem fun c ⟨x, _, hx⟩ ↦ ?_
    have := (x.restrictMarks e hx).one_le
    omega
  have h₃ : 3 ≤ Fintype.card (Fin 2 ⊕ Fin m) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h₃' : 3 ≤ Fintype.card (Fin 2 ⊕ Fin r) := by
    simpa using h₃.trans (Fintype.card_le_of_embedding (markLabelEmbedding e))
  have hV : IsOpen (Prod.fst ⁻¹' (proj h₃' ⁻¹' {w | ∀ (C : TreeCurve (Fin 2 ⊕ Fin r))
      (hC : C.IsStable), C.toModuli hC = w → (C.reindex (markLabelEmbedding e)).IsStable}) :
      Set (Moduli (Option (Fin 2 ⊕ Fin r)) × (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)))) :=
    ((isOpen_setOfPred_isStable_reindex _).preimage (continuous_proj h₃')).preimage
      continuous_fst
  convert (TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen hV).preimage
    continuous_graph using 1
  ext c
  induction c with | h x => ?_
  rw [mk_mem_restrictMarksSet_iff, mem_preimage, graph_mk, mem_ofPred_eq, ← image_subset_iff,
    x.image_fst_graph, range_subset_iff]
  simp only [mem_preimage, x.proj_toCurve]
  constructor
  · rintro hx - C hC hCx
    exact (TreeCurve.isStable_reindex_iff_of_toModuli_eq _ hC x.isStable_markedDomain hCx).2 hx
  · intro hx
    exact hx (x.markPoint ⟨0, x.one_le⟩) _ x.isStable_markedDomain rfl

/-- **Keeping only some of the extra marks is continuous** on the open set of classes whose kept
marks are stable, for the Gromov topologies: on graphs, it is the image under a continuous map
(`graph_restrictMarks`), which is continuous for the Vietoris topology. -/
theorem continuous_restrictMarks :
    Continuous (restrictMarks : restrictMarksSet (σ := σ) (p := p) (q := q) e → _) := by
  have h' : 3 ≤ Fintype.card (Option (Fin 2 ⊕ Fin m)) := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; omega
  rw [isInducing_graph.continuous_iff]
  have : (graph ∘ restrictMarks : restrictMarksSet (σ := σ) (p := p) (q := q) e → _) =
      (TopologicalSpace.NonemptyCompacts.map
        (Prod.map (StableCurve.forget (markLabelEmbedding e).optionMap h') id)
        ((continuous_forget _ h').prodMap continuous_id)) ∘ graph ∘ Subtype.val :=
    funext fun c ↦ graph_restrictMarks h' c
  rw [this]
  exact ((continuous_forget _ h').prodMap continuous_id).nonemptyCompacts_map.comp
    (continuous_graph.comp continuous_subtypeVal)

end markedModuli

/-! ### The point of the marked domain -/

namespace markedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {r : ℕ}

/-- **The point of the marked domain** of a class of marked trajectories with `r` extra marks: the
point in the space of stable curves of the marked domain of any of its marked trajectories
(`markedDomain_mk`), which does not depend on the choice
(`MarkedTrajectory.Iso.toModuli_markedDomain_eq`). -/
def markedDomain : markedModuli σ p q r → Moduli (Fin 2 ⊕ Fin r) :=
  lift (fun x ↦ x.markedDomain.toModuli x.isStable_markedDomain) fun _ _ f ↦
    MarkedTrajectory.Iso.toModuli_markedDomain_eq f

/-- The point of the marked domain of the class of a marked trajectory is the point of its
marked domain in the space of stable curves. -/
@[simp]
theorem markedDomain_mk (x : MarkedTrajectory σ p q r) :
    markedDomain (mk x) = x.markedDomain.toModuli x.isStable_markedDomain :=
  lift_mk ..

variable [CompactSpace M] [T2Space M]

/-- **The point of the marked domain is continuous** for the Gromov topology, for compact
Hausdorff `M`. The projection of the graph of a class to the base of the universal curve is the
single point of its marked domain (`MarkedTrajectory.image_fst_graph`,
`MarkedTrajectory.proj_toCurve`), so this point lies in an open set `U` exactly when the graph
lies in the preimage of `U`, an open condition for the Vietoris topology. -/
@[fun_prop]
theorem continuous_markedDomain :
    Continuous (markedDomain : markedModuli σ p q r → Moduli (Fin 2 ⊕ Fin r)) := by
  refine continuous_def.2 fun U hU ↦ ?_
  rcases Nat.lt_or_ge r 1 with hr | hr
  · -- Without extra marks there are no marked trajectories.
    convert isOpen_empty
    refine eq_empty_of_forall_notMem fun c _ ↦ ?_
    induction c with | h x => ?_
    have := x.one_le
    omega
  have h₃ : 3 ≤ Fintype.card (Fin 2 ⊕ Fin r) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hV : IsOpen (Prod.fst ⁻¹' (proj h₃ ⁻¹' U) :
      Set (Moduli (Option (Fin 2 ⊕ Fin r)) × (M × AddCircle (1 : ℝ) × orderPolytope (Fin n)))) :=
    (hU.preimage (continuous_proj h₃)).preimage continuous_fst
  convert (TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen hV).preimage
    continuous_graph using 1
  ext c
  induction c with | h x => ?_
  rw [mem_preimage, markedDomain_mk, mem_preimage, graph_mk, mem_ofPred_eq (x := x.graph),
    ← image_subset_iff, x.image_fst_graph, range_subset_iff]
  simp only [mem_preimage, x.proj_toCurve]
  exact ⟨fun hx _ ↦ hx, fun hx ↦ hx (x.markPoint ⟨0, x.one_le⟩)⟩

end markedModuli

end Floer

end SymplecticGeometry

end
