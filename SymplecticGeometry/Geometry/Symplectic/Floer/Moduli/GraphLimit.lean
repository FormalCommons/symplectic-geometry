/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.GromovTopology
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic

/-!
# Limits of points on converging graphs of marked pre-trajectories

Let the graphs of marked pre-trajectories `xs ν` converge to the graph of `x` in the Vietoris
topology on the nonempty compact subsets of the product of the universal curve with
`M × S¹ × Δⁿ`, for compact Hausdorff `M`, and let `(u ν, y ν)` be points of the graphs of `xs ν`
whose first coordinates `u ν` tend to the point `x.toCurve z` of the universal curve. This file
says what the second coordinates `y ν` do:

* `SymplecticGeometry.Floer.MarkedPreTrajectory.mem_graph_of_mapClusterPt`: every cluster point
  `y₀` of `y ν` gives a point `(x.toCurve z, y₀)` of the graph of `x`, since membership in a
  compact set is a closed condition for the Vietoris topology (Mathlib's
  `TopologicalSpace.Compacts.isClosed_setOfPred_mem`).
* `SymplecticGeometry.Floer.MarkedPreTrajectory.tendsto_map_of_tendsto_toCurve`: if `z` lies in
  the punctured domain of `x`, then `y ν` tends to `w z`. The only point of the graph of `x` over
  `x.toCurve z` is `(x.toCurve z, w z)` (`MarkedPreTrajectory.mem_graph_iff`), and `M × S¹ × Δⁿ` is
  compact, so a family whose only cluster point is `w z` tends to it.
* `SymplecticGeometry.Floer.MarkedPreTrajectory.mem_range_punctureLoop_of_mapClusterPt`: if `z` is
  the puncture `j` of `x`, then every cluster point of `y ν` lies on the loop
  `PreTrajectory.punctureLoop j` of `x`
  (`MarkedPreTrajectory.mem_range_punctureLoop_of_mem_closure`).

Neither the Floer equation nor stability enters, so these rules apply to marked trajectories and
to marked thickened trajectories alike. For marked trajectories, the convergence of the graphs
follows from that of their classes in `markedModuli`, whose topology is induced by the graph
(`SymplecticGeometry.Floer.MarkedTrajectory.tendsto_graph_of_tendsto_mk`).

The results hold along any filter, not only for sequences. They are steps of the proof that the
space of Floer trajectories is Hausdorff.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.2.3, for the Gromov topology on spaces
  of Floer trajectories.
* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019], Lemma 2.26, for
  the Hausdorff property of the analogous spaces, whose proof uses these limits.
-/

public section

open CategoryTheory Filter Set Topology TauCeti

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {r : ℕ} {ι : Type*} {l : Filter ι}

namespace MarkedPreTrajectory

variable {xs : ι → MarkedPreTrajectory σ γx γy β r} {x : MarkedPreTrajectory σ γx γy β r}
  {u : ι → StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))}
  {y : ι → M × AddCircle (1 : ℝ) × orderPolytope (Fin n)}

/-- **Cluster points of points on converging graphs lie on the limit graph.** Let the graphs of
marked pre-trajectories `xs ν` tend to the graph of `x` along `l`, for compact Hausdorff `M`, and
let `(u ν, y ν)` lie in the graph of `xs ν` eventually along `l`. If `u ν` tends to `g` and `y₀`
is a cluster point of `y ν`, then `(g, y₀)` lies in the graph of `x`. -/
theorem mem_graph_of_mapClusterPt (hc : Tendsto (fun ν ↦ (xs ν).graph) l (𝓝 x.graph))
    (hmem : ∀ᶠ ν in l, (u ν, y ν) ∈ (xs ν).graph)
    {g : StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))} (hu : Tendsto u l (𝓝 g))
    {y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)} (hy : MapClusterPt y₀ l y) :
    (g, y₀) ∈ x.graph := by
  obtain ⟨U, hUl, hyU⟩ := mapClusterPt_iff_ultrafilter.1 hy
  have hK : Tendsto (fun ν ↦ (xs ν).graph.toCompacts) l (𝓝 x.graph.toCompacts) :=
    (TopologicalSpace.NonemptyCompacts.continuous_toCompacts.tendsto _).comp hc
  -- Membership in a compact set is a closed condition in the Vietoris topology.
  exact TopologicalSpace.Compacts.isClosed_setOfPred_mem.mem_of_tendsto
    (((hu.mono_left hUl).prodMk_nhds hyU).prodMk_nhds (hK.mono_left hUl))
    (hmem.filter_mono hUl)

/-- **The limit rule off the punctures.** Let the graphs of marked pre-trajectories `xs ν` tend to
the graph of `x` along `l`, for compact Hausdorff `M`, and let `(u ν, y ν)` lie in the graph of
`xs ν` eventually along `l`. If `u ν` tends to `x.toCurve z` for a point `z` of the punctured
domain of `x`, then `y ν` tends to `w z`. -/
theorem tendsto_map_of_tendsto_toCurve (hc : Tendsto (fun ν ↦ (xs ν).graph) l (𝓝 x.graph))
    (hmem : ∀ᶠ ν in l, (u ν, y ν) ∈ (xs ν).graph) {z : x.domain.punctured}
    (hu : Tendsto u l (𝓝 (x.toCurve z))) : Tendsto y l (𝓝 (x.map z)) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun y₀ hy ↦ ?_
  rcases x.mem_graph_iff.1 (mem_graph_of_mapClusterPt hc hmem hu hy) with
    ⟨z', hz', rfl⟩ | ⟨j, hj, -⟩
  · rw [Subtype.ext (x.toCurve_injective hz')]
  · exact absurd (x.toCurve_injective hj ▸ z.property) (x.domain.puncture_notMem_punctured j)

/-- **The limit rule at a puncture.** Let the graphs of marked pre-trajectories `xs ν` tend to the
graph of `x` along `l`, for compact Hausdorff `M`, and let `(u ν, y ν)` lie in the graph of `xs ν`
eventually along `l`. If `u ν` tends to `x.toCurve` of the puncture `j` of `x`, then every
cluster point of `y ν` lies on the loop `PreTrajectory.punctureLoop j` of `x`. -/
theorem mem_range_punctureLoop_of_mapClusterPt
    (hc : Tendsto (fun ν ↦ (xs ν).graph) l (𝓝 x.graph))
    (hmem : ∀ᶠ ν in l, (u ν, y ν) ∈ (xs ν).graph) {j : Fin (x.domain.length + 2)}
    (hu : Tendsto u l (𝓝 (x.toCurve (x.domain.puncture j))))
    {y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)} (hy : MapClusterPt y₀ l y) :
    y₀ ∈ range (x.punctureLoop j) :=
  x.mem_range_punctureLoop_of_mem_closure (x.coe_graph ▸ mem_graph_of_mapClusterPt hc hmem hu hy)

end MarkedPreTrajectory

namespace MarkedTrajectory

omit [T2Space M] in
/-- **Converging classes have converging graphs.** If the classes of marked trajectories `xs ν`
tend to the class of `x` along `l` in `markedModuli`, for compact `M`, then the graphs of the
`xs ν` tend to the graph of `x` in the Vietoris topology. -/
theorem tendsto_graph_of_tendsto_mk {xs : ι → MarkedTrajectory σ γx γy β r}
    {x : MarkedTrajectory σ γx γy β r}
    (hc : Tendsto (fun ν ↦ Groupoid.IsoClasses.mk (xs ν)) l (𝓝 (Groupoid.IsoClasses.mk x))) :
    Tendsto (fun ν ↦ (xs ν).graph) l (𝓝 x.graph) := by
  simpa only [Function.comp_def, markedModuli.graph_mk] using
    (markedModuli.continuous_graph.tendsto _).comp hc

end MarkedTrajectory

end SymplecticGeometry.Floer

end
