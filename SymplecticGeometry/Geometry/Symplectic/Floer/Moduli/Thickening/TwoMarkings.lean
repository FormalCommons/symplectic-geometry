/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.RestrictMarks
import Mathlib.Topology.Sequences
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Stability
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.TwoMarkings

/-!
# Two markings of one sequence of marked thickened trajectories

Two classes of marked thickened trajectories with the same image in `thickenedModuli`, one with
`r'` and one with `s` extra marks, both come from one class with `k` extra marks by keeping some
of its marks, along embeddings `e : Fin r' ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover
`Fin k` (`SymplecticGeometry.Floer.markedThickenedModuli.exists_restrictMarks_eq_and_eq`). For two
sequences `c ν` and `c' ν` of such classes, the covering condition bounds `k` by `r' + s`, so only
finitely many triples `(k, e, e')` occur, and one of them occurs for infinitely many `ν`. Along
those `ν`, the merged classes have one `k`, `e` and `e'`
(`markedThickenedModuli.exists_strictMono_restrictMarks_eq_and_eq`).

If moreover the classes kept along `e` and along `e'` converge for the Gromov topology, to `c₁`
and `c₂`, then the points of the marked domains of the merged classes have a convergent
subsequence in the compact metrizable space of stable curves, whose limit is the point of a
stable tree `C`. Forgetting marks is continuous there and agrees with keeping marks on classes
(`markedThickenedModuli.markedDomain_restrictMarks`), and the space is Hausdorff, so `C` with the
marks outside the range of `markLabelEmbedding e` forgotten has the point of the marked domain of
`c₁` (`markedThickenedModuli.toModuli_forget_eq_markedDomain`), and is isomorphic to the marked
domain of each of its representatives (`markedThickenedModuli.nonempty_iso_forget_markedDomain`);
likewise for `e'` and `c₂` (`markedThickenedModuli.exists_strictMono_tendsto_markedDomain`).

Then the two limits have the same image in `thickenedModuli`
(`markedThickenedModuli.forgetMarks_eq_forgetMarks_of_tendsto`). Convergence of classes gives
convergence of the graphs (`MarkedThickenedTrajectory.tendsto_graph_of_tendsto_mk`), hence of
the graphs of the marked pre-trajectories, which are their images with the factor of the
obstruction spaces dropped (`MarkedThickenedTrajectory.graph_map_fst_snd_fst`). So the
comparison of the two limits for pre-trajectories applies, with the special points on trivial
components given by stability (`ThickenedTrajectory.IsStable.two_lt_encard_specialPoints`): it
gives an arrow of their pre-trajectories that carries two marks coming from the same mark of the
common limit curve to each other
(`MarkedPreTrajectory.exists_hom_toPreTrajectory_apply_marking_point_inr`). The labels `pos` are
locally constant, so those of the two limits are eventually those of the classes with fewer
marks, and through `e` and `e'` both are the labels of the merged classes: the arrow carries each
extra mark of a datum on the first limit to the same mark on the second. The vectors `e` of both
limits are limits of the vectors of the merged classes
(`MarkedThickenedTrajectory.coe_graph_map_snd_snd`), so they agree, and the arrow is one of
thickened trajectories (`MarkedThickenedTrajectory.toThickenedTrajectoryHom`).

These statements and proofs are those of
`Floer.markedModuli.exists_strictMono_restrictMarks_eq_and_eq`,
`Floer.markedModuli.forget_eq_markedDomain`, `Floer.markedModuli.toModuli_forget_eq_markedDomain`,
`Floer.markedModuli.nonempty_iso_forget_markedDomain` and
`Floer.markedModuli.exists_strictMono_tendsto_markedDomain` in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.TwoMarkings`, for classes of marked
thickened trajectories in place of classes of marked trajectories. The proof of
`markedThickenedModuli.forgetMarks_eq_forgetMarks_of_tendsto` adapts that of
`Floer.MarkedTrajectory.forgetMarks_mk_eq_forgetMarks_mk` in the same file, and
`MarkedThickenedTrajectory.tendsto_graph_of_tendsto_mk` is
`Floer.MarkedTrajectory.tendsto_graph_of_tendsto_mk` for marked thickened trajectories.

## Main results

* `SymplecticGeometry.Floer.markedThickenedModuli.exists_strictMono_restrictMarks_eq_and_eq`: two
  sequences of classes with the same images in `thickenedModuli` merge, along a subsequence, into
  one sequence of classes with fixed embeddings of the kept marks.
* `SymplecticGeometry.Floer.markedThickenedModuli.forget_eq_markedDomain`,
  `SymplecticGeometry.Floer.markedThickenedModuli.toModuli_forget_eq_markedDomain`,
  `SymplecticGeometry.Floer.markedThickenedModuli.nonempty_iso_forget_markedDomain`: a limit of
  the marked domains, with the marks outside the range of `markLabelEmbedding e` forgotten, is
  the marked domain of the limit of the classes with the marks along `e` kept.
* `SymplecticGeometry.Floer.markedThickenedModuli.exists_strictMono_tendsto_markedDomain`: the
  common limit curve of two marked limits, along a subsequence.
* `SymplecticGeometry.Floer.markedThickenedModuli.forgetMarks_eq_forgetMarks_of_tendsto`: two
  marked limits of one sequence of merged classes have the same image in `thickenedModuli`.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.tendsto_graph_of_tendsto_mk`,
  `MarkedThickenedTrajectory.tendsto_graph_toMarkedPreTrajectory_of_tendsto_mk`:
  converging classes have converging graphs, and converging graphs of marked pre-trajectories.

## References

* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26: the
  idea of its proof of putting the added marks of two markings of one domain together, here for
  a sequence of domains, after passing to a subsequence along which the embeddings are fixed;
  and the end of that proof, which compares the two limits and finds them isomorphic.
-/

public section

open AlgebraicTopology CategoryTheory Filter HomotopyGroup TauCeti Topology

namespace SymplecticGeometry.Floer

open StableCurve SemiSSet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace markedThickenedModuli

open Groupoid.IsoClasses

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' s : ℕ}

/-- **Two markings of one sequence of thickened trajectories merge along a subsequence.** Let
`c ν` and `c' ν` be classes of marked thickened trajectories with `r'` and `s` extra marks and
the same image in `thickenedModuli` for every `ν`. There are a strictly monotone `φ : ℕ → ℕ`, a
number `k ≤ r' + s`, embeddings `e : Fin r' ↪ Fin k` and `e' : Fin s ↪ Fin k` whose ranges cover
`Fin k`, and classes `d ν` with `k` extra marks, such that keeping the marks of `d ν` along `e`
gives `c (φ ν)` and keeping them along `e'` gives `c' (φ ν)`, for every `ν`. -/
theorem exists_strictMono_restrictMarks_eq_and_eq (c : ℕ → markedThickenedModuli σ p q β h 𝔰 A r')
    (c' : ℕ → markedThickenedModuli σ p q β h 𝔰 A s)
    (hcc' : ∀ ν, thickenedModuli.forgetMarks r' (c ν) = thickenedModuli.forgetMarks s (c' ν)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (e : Fin r' ↪ Fin k) (e' : Fin s ↪ Fin k)
      (d : ℕ → markedThickenedModuli σ p q β h 𝔰 A k) (hd : ∀ ν, d ν ∈ restrictMarksSet e)
      (hd' : ∀ ν, d ν ∈ restrictMarksSet e'),
      StrictMono φ ∧ k ≤ r' + s ∧ (∀ t, (∃ i, e i = t) ∨ ∃ j, e' j = t) ∧
        ∀ ν, restrictMarks ⟨d ν, hd ν⟩ = c (φ ν) ∧ restrictMarks ⟨d ν, hd' ν⟩ = c' (φ ν) := by
  -- The triples: a number `k ≤ r' + s` and two embeddings into `Fin k`.
  let T := Σ k : Fin (r' + s + 1), (Fin r' ↪ Fin k) × (Fin s ↪ Fin k)
  -- The triple `t` merges `c ν` and `c' ν`.
  let P : ℕ → T → Prop := fun ν t ↦ ∃ (d : markedThickenedModuli σ p q β h 𝔰 A t.1)
    (hd : d ∈ restrictMarksSet t.2.1) (hd' : d ∈ restrictMarksSet t.2.2),
    restrictMarks ⟨d, hd⟩ = c ν ∧ restrictMarks ⟨d, hd'⟩ = c' ν
  have hP : ∀ ν, ∃ t : T, P ν t ∧ ∀ u, (∃ i, t.2.1 i = u) ∨ ∃ j, t.2.2 j = u := by
    intro ν
    obtain ⟨k, e, e', d, hd, hd', hdc, hdc', he⟩ := exists_restrictMarks_eq_and_eq _ _ (hcc' ν)
    have hk : k ≤ r' + s := by
      have hsurj : Function.Surjective (Sum.elim e e') := fun u ↦ by
        rcases he u with ⟨i, hi⟩ | ⟨j, hj⟩
        exacts [⟨.inl i, hi⟩, ⟨.inr j, hj⟩]
      simpa using Fintype.card_le_of_surjective _ hsurj
    exact ⟨⟨⟨k, by omega⟩, e, e'⟩, ⟨d, hd, hd', hdc, hdc'⟩, he⟩
  choose F hF hFcov using hP
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber F
  obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop (P := fun ν ↦ F ν = t)
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ht))
  have hPt : ∀ ν, P (φ ν) t := fun ν ↦ hφt ν ▸ hF (φ ν)
  choose d hd hd' hdc hdc' using hPt
  refine ⟨φ, t.1, t.2.1, t.2.2, d, hd, hd', hφ, Nat.lt_succ_iff.1 t.1.isLt,
    hφt 0 ▸ hFcov (φ 0), fun ν ↦ ⟨hdc ν, hdc' ν⟩⟩

variable {m k : ℕ} {e : Fin m ↪ Fin k}

/-- **The forgotten limit of the marked domains.** Let `d i` be classes of marked thickened
trajectories with `k` extra marks in `restrictMarksSet e`, whose marked domains tend to a point
`w` of the space of stable curves, and such that keeping their marks along `e` gives classes that
tend to `c` for the Gromov topology. Then forgetting the marks of `w` outside the range of
`markLabelEmbedding e` gives the point of the marked domain of `c`. -/
theorem forget_eq_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedThickenedModuli σ p q β h 𝔰 A k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {w : Moduli (Fin 2 ⊕ Fin k)} (hdw : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 w))
    {c : markedThickenedModuli σ p q β h 𝔰 A m}
    (hdc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 c)) :
    StableCurve.forget (markLabelEmbedding e) c.three_le_card w = markedDomain c := by
  refine tendsto_nhds_unique ?_ ((continuous_markedDomain.tendsto c).comp hdc)
  refine (((continuous_forget _ c.three_le_card).tendsto _).comp hdw).congr fun i ↦ ?_
  exact (markedDomain_restrictMarks ⟨d i, hd i⟩).symm

/-- **The forgotten limit of the marked domains, for a tree.** Under the hypotheses of
`forget_eq_markedDomain`, with the limit `w` the point of a stable tree `C`: the tree `C`, with
the marks outside the range of `markLabelEmbedding e` forgotten and the unstable components
contracted, has the point of the marked domain of `c`. -/
theorem toModuli_forget_eq_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedThickenedModuli σ p q β h 𝔰 A k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} (hC : C.IsStable)
    (hdC : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 (C.toModuli hC)))
    {c : markedThickenedModuli σ p q β h 𝔰 A m}
    (hdc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 c)) :
    (C.forget (markLabelEmbedding e)).toModuli (C.isStable_forget _ c.three_le_card) =
      markedDomain c := by
  rw [← C.toModuli_forget _ hC c.three_le_card, forget_eq_markedDomain hd hdC hdc]

/-- **The forgotten limit is isomorphic to the marked domain of the limit.** Under the
hypotheses of `toModuli_forget_eq_markedDomain`, for the class `mk x` of a marked thickened
trajectory `x`, the tree `C` with the marks outside the range of `markLabelEmbedding e` forgotten
is isomorphic to the marked domain of `x`. -/
theorem nonempty_iso_forget_markedDomain {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → markedThickenedModuli σ p q β h 𝔰 A k} (hd : ∀ i, d i ∈ restrictMarksSet e)
    {C : TreeCurve (Fin 2 ⊕ Fin k)} (hC : C.IsStable)
    (hdC : Tendsto (fun i ↦ markedDomain (d i)) l (𝓝 (C.toModuli hC)))
    {x : MarkedThickenedTrajectory σ p q β h 𝔰 A m}
    (hdc : Tendsto (fun i ↦ restrictMarks ⟨d i, hd i⟩) l (𝓝 (mk x))) :
    Nonempty ((C.forget (markLabelEmbedding e)).Iso x.toMarkedPreTrajectory.markedDomain) := by
  rw [TreeCurve.nonempty_iso_iff_toModuli_eq
    (C.isStable_forget _ x.toMarkedPreTrajectory.three_le_card) x.isStable_markedDomain,
    toModuli_forget_eq_markedDomain hd hC hdC hdc, markedDomain_mk]

/-- **The common limit curve of two marked limits.** Let `d ν` be classes of marked thickened
trajectories with `k` extra marks in `restrictMarksSet e` and `restrictMarksSet e'`, for
`e : Fin r' ↪ Fin k` and `e' : Fin s ↪ Fin k`, such that keeping their marks along `e` gives
classes that tend to `c₁` and keeping them along `e'` gives classes that tend to `c₂`. Then along
a strictly monotone `ψ` the marked domains of the `d (ψ ν)` tend to the point of a stable tree
`C`, and `C` with the marks outside the range of `markLabelEmbedding e` (resp.
`markLabelEmbedding e'`) forgotten has the point of the marked domain of `c₁` (resp. `c₂`). -/
theorem exists_strictMono_tendsto_markedDomain {e : Fin r' ↪ Fin k} {e' : Fin s ↪ Fin k}
    (d : ℕ → markedThickenedModuli σ p q β h 𝔰 A k) (hd : ∀ ν, d ν ∈ restrictMarksSet e)
    (hd' : ∀ ν, d ν ∈ restrictMarksSet e') {c₁ : markedThickenedModuli σ p q β h 𝔰 A r'}
    {c₂ : markedThickenedModuli σ p q β h 𝔰 A s}
    (h₁ : Tendsto (fun ν ↦ restrictMarks ⟨d ν, hd ν⟩) atTop (𝓝 c₁))
    (h₂ : Tendsto (fun ν ↦ restrictMarks ⟨d ν, hd' ν⟩) atTop (𝓝 c₂)) :
    ∃ (ψ : ℕ → ℕ) (C : TreeCurve (Fin 2 ⊕ Fin k)) (hC : C.IsStable), StrictMono ψ ∧
      Tendsto (fun ν ↦ markedDomain (d (ψ ν))) atTop (𝓝 (C.toModuli hC)) ∧
      (C.forget (markLabelEmbedding e)).toModuli (C.isStable_forget _ c₁.three_le_card) =
        markedDomain c₁ ∧
      (C.forget (markLabelEmbedding e')).toModuli (C.isStable_forget _ c₂.three_le_card) =
        markedDomain c₂ := by
  -- The space of stable curves is compact and metrizable, so the marked domains have a
  -- convergent subsequence, and its limit is the point of a stable tree.
  obtain ⟨w, ψ, hψ, hw⟩ := CompactSpace.tendsto_subseq fun ν ↦ markedDomain (d ν)
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  exact ⟨ψ, C, hC, hψ, hw,
    toModuli_forget_eq_markedDomain (fun ν ↦ hd (ψ ν)) hC hw (h₁.comp hψ.tendsto_atTop),
    toModuli_forget_eq_markedDomain (fun ν ↦ hd' (ψ ν)) hC hw (h₂.comp hψ.tendsto_atTop)⟩

end markedThickenedModuli

namespace MarkedThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' : ℕ}

/-- Dropping the factor of the obstruction spaces carries the graph of a marked thickened
trajectory onto the graph of its marked pre-trajectory. -/
theorem graph_map_fst_snd_fst (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') :
    x.graph.map (fun c ↦ (c.1, c.2.1)) (by fun_prop) = x.toMarkedPreTrajectory.graph := by
  ext c
  rw [TopologicalSpace.NonemptyCompacts.coe_map, coe_graph, Set.image_image, Set.image_id']

/-- Keeping only the factor of the obstruction spaces carries the graph of a marked thickened
trajectory onto the point `e`. -/
theorem coe_graph_map_snd_snd (x : MarkedThickenedTrajectory σ p q β h 𝔰 A r') :
    (x.graph.map (fun c ↦ c.2.2) (by fun_prop) : Set ((α : A) → α.val.2.E)) = {x.e} := by
  rw [TopologicalSpace.NonemptyCompacts.coe_map, coe_graph, Set.image_image]
  exact x.toMarkedPreTrajectory.graph.nonempty.image_const _

variable {ι : Type*} {l : Filter ι}

/-- **Converging classes have converging graphs.** If the classes of the marked thickened
trajectories `xs i` tend to the class of `x` in `markedThickenedModuli`, then the graphs of the
`xs i` tend to the graph of `x`. -/
theorem tendsto_graph_of_tendsto_mk {xs : ι → MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    {x : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    (hx : Tendsto (fun i ↦ Groupoid.IsoClasses.mk (xs i)) l (𝓝 (Groupoid.IsoClasses.mk x))) :
    Tendsto (fun i ↦ (xs i).graph) l (𝓝 x.graph) := by
  simpa only [Function.comp_def, markedThickenedModuli.graph_mk] using
    (continuous_snd.tendsto _).comp ((markedThickenedModuli.continuous_graph.tendsto _).comp hx)

/-- **Converging classes have converging graphs of marked pre-trajectories.** If the classes of
the marked thickened trajectories `xs i` tend to the class of `x` in `markedThickenedModuli`, then
the graphs of the marked pre-trajectories of the `xs i` tend to that of `x`
(`graph_map_fst_snd_fst`). -/
theorem tendsto_graph_toMarkedPreTrajectory_of_tendsto_mk
    {xs : ι → MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    {x : MarkedThickenedTrajectory σ p q β h 𝔰 A r'}
    (hx : Tendsto (fun i ↦ Groupoid.IsoClasses.mk (xs i)) l (𝓝 (Groupoid.IsoClasses.mk x))) :
    Tendsto (fun i ↦ (xs i).toMarkedPreTrajectory.graph) l (𝓝 x.toMarkedPreTrajectory.graph) := by
  simpa only [Function.comp_def, graph_map_fst_snd_fst] using
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).nonemptyCompacts_map.tendsto
      _).comp (tendsto_graph_of_tendsto_mk hx)

end MarkedThickenedTrajectory

namespace markedThickenedModuli

open Groupoid.IsoClasses

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' s k : ℕ}

/-- **Two marked thickened limits of one sequence have the same thickened class.** Let `d ν` be
classes of marked thickened trajectories with `k` extra marks in `restrictMarksSet e` and
`restrictMarksSet e'`, for `e : Fin r' ↪ Fin k` and `e' : Fin s ↪ Fin k`, such that keeping their
marks along `e` gives classes that tend to `c₁` and keeping them along `e'` gives classes that tend
to `c₂`. Then forgetting the extra marks of `c₁` and of `c₂` gives the same point of
`thickenedModuli`. -/
theorem forgetMarks_eq_forgetMarks_of_tendsto {e : Fin r' ↪ Fin k} {e' : Fin s ↪ Fin k}
    {d : ℕ → markedThickenedModuli σ p q β h 𝔰 A k} (hd : ∀ ν, d ν ∈ restrictMarksSet e)
    (hd' : ∀ ν, d ν ∈ restrictMarksSet e') {c₁ : markedThickenedModuli σ p q β h 𝔰 A r'}
    {c₂ : markedThickenedModuli σ p q β h 𝔰 A s}
    (h₁ : Tendsto (fun ν ↦ restrictMarks ⟨d ν, hd ν⟩) atTop (𝓝 c₁))
    (h₂ : Tendsto (fun ν ↦ restrictMarks ⟨d ν, hd' ν⟩) atTop (𝓝 c₂)) :
    thickenedModuli.forgetMarks r' c₁ = thickenedModuli.forgetMarks s c₂ := by
  -- The common limit curve `C` of the marked domains, along a subsequence `ψ`.
  obtain ⟨ψ, C, hC, hψ, hdC, -, -⟩ := exists_strictMono_tendsto_markedDomain d hd hd' h₁ h₂
  induction c₁ using ind with | h x₁ => ?_
  induction c₂ using ind with | h x₂ => ?_
  obtain ⟨f₁⟩ := nonempty_iso_forget_markedDomain (fun ν ↦ hd (ψ ν)) hC hdC
    (h₁.comp hψ.tendsto_atTop)
  obtain ⟨f₂⟩ := nonempty_iso_forget_markedDomain (fun ν ↦ hd' (ψ ν)) hC hdC
    (h₂.comp hψ.tendsto_atTop)
  -- Representatives `ys ν` of the classes `d ν`.
  obtain ⟨ys, rfl⟩ : ∃ ys : ℕ → MarkedThickenedTrajectory σ p q β h 𝔰 A k,
      (fun ν ↦ mk (ys ν)) = d :=
    ⟨fun ν ↦ (mk_surjective (d ν)).choose, funext fun ν ↦ (mk_surjective (d ν)).choose_spec⟩
  have hk₁ := fun ν ↦ mk_mem_restrictMarksSet_iff.1 (hd ν)
  have hk₂ := fun ν ↦ mk_mem_restrictMarksSet_iff.1 (hd' ν)
  simp only [restrictMarks_mk] at h₁ h₂
  replace h₁ := h₁.comp hψ.tendsto_atTop
  replace h₂ := h₂.comp hψ.tendsto_atTop
  simp only [Function.comp_def, markedDomain_mk] at h₁ h₂ hdC
  -- The arrow of pre-trajectories, which carries the marks of `x₁` and `x₂` that come from the
  -- same mark of `C` to each other.
  obtain ⟨F, hF⟩ := MarkedPreTrajectory.exists_hom_toPreTrajectory_apply_marking_point_inr
    (ys := fun ν ↦ (ys (ψ ν)).toMarkedPreTrajectory) (fun ν ↦ (hk₁ (ψ ν)).2)
    (fun ν ↦ (hk₂ (ψ ν)).2)
    (MarkedThickenedTrajectory.tendsto_graph_toMarkedPreTrajectory_of_tendsto_mk h₁)
    (MarkedThickenedTrajectory.tendsto_graph_toMarkedPreTrajectory_of_tendsto_mk h₂) hdC f₁ f₂
    (fun _ ↦ x₁.isStable.two_lt_encard_specialPoints)
    (fun _ ↦ x₂.isStable.two_lt_encard_specialPoints)
  -- The labels: they are locally constant, so eventually those of `x₁` and `x₂`, and both are
  -- those of the `ys ν` through `e` and `e'`.
  obtain ⟨ν, hν₁, hν₂⟩ := ((h₁.eventually (isLocallyConstant_graph_fst.eventually_eq _)).and
    (h₂.eventually (isLocallyConstant_graph_fst.eventually_eq _))).exists
  simp only [graph_mk] at hν₁ hν₂
  have hpos : e ∘ x₁.pos = e' ∘ x₂.pos := by
    rw [← hν₁, ← hν₂, MarkedThickenedTrajectory.comp_pos_restrictMarks,
      MarkedThickenedTrajectory.comp_pos_restrictMarks]
  -- The vectors `e`: both are limits of the vectors of the `ys ν`.
  have he : x₁.e = x₂.e := by
    have hlim {m : ℕ} {e₀ : Fin m ↪ Fin k} {x : MarkedThickenedTrajectory σ p q β h 𝔰 A m}
        (hk : ∀ ν, Set.range (ys ν).pos ⊆ Set.range e₀ ∧
          ((ys ν).toMarkedPreTrajectory.markedDomain.reindex (markLabelEmbedding e₀)).IsStable)
        (hx : Tendsto (fun ν ↦ mk ((ys (ψ ν)).restrictMarks e₀ (hk (ψ ν)).1 (hk (ψ ν)).2))
          atTop (𝓝 (mk x))) :
        Tendsto (fun ν ↦ (ys (ψ ν)).graph.map (fun c ↦ c.2.2) (by fun_prop)) atTop
          (𝓝 (x.graph.map (fun c ↦ c.2.2) (by fun_prop))) := by
      refine ((continuous_snd.comp continuous_snd).nonemptyCompacts_map.tendsto _).comp
        (MarkedThickenedTrajectory.tendsto_graph_of_tendsto_mk hx) |>.congr fun ν ↦ ?_
      refine SetLike.coe_injective ?_
      exact (MarkedThickenedTrajectory.coe_graph_map_snd_snd _).trans <|
        (congrArg (fun y : ThickenedTrajectory σ p q β h 𝔰 A ↦ ({y.e} : Set ((α : A) → α.val.2.E)))
          (MarkedThickenedTrajectory.toThickenedTrajectory_restrictMarks _ _)).trans
        (MarkedThickenedTrajectory.coe_graph_map_snd_snd _).symm
    have := congrArg SetLike.coe (tendsto_nhds_unique (hlim hk₁ h₁) (hlim hk₂ h₂))
    simpa only [MarkedThickenedTrajectory.coe_graph_map_snd_snd, Set.singleton_eq_singleton_iff]
      using this
  rw [thickenedModuli.forgetMarks_mk, thickenedModuli.forgetMarks_mk]
  exact ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _
    (MarkedThickenedTrajectory.toThickenedTrajectoryHom F
      (fun α k ↦ hF _ _ (congrFun hpos ⟨α, k⟩)) he)

end markedThickenedModuli

end SymplecticGeometry.Floer

end
