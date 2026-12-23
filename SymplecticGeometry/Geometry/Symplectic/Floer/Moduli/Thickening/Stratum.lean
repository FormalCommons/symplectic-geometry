/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.AtlasIndex
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Generators
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory

/-!
# Pre-trajectories broken at least as a stratum

Let `p` and `q` be capped orbits of the vertex Hamiltonians at the vertices `0` and `n` of `σ`. A
stratum `𝔰` of their triple `Floer.trajectoryTriple hω harea hc σ p q h` keeps some vertices of
`σ`, `Stratum.vertices`, and cuts the triple at pairs of a vertex `v` and a generator over `v`,
its cut pairs `Stratum.cuts`. Through `Floer.orbitGeneratorsSigmaEquiv`, such a pair is a pair
of a vertex `v` and a capped orbit of `σ.vertexH v`; forgetting the capping
(`Floer.sigmaSolution`, through `Floer.DiscCappedOrbit.solution`) gives a vertex with a periodic
solution, the type of the orbits `PreTrajectory.orbit j` at the punctures of a pre-trajectory.
The pre-trajectories here are those of type `(σ, x, y, β)` with `x` and `y` the solutions of `p`
and `q`, for any class `β` of cylinders from `y` to `x`: the generators of the triple are still
capped by disc classes, so the condition below does not relate `β` to the cappings of `p` and
`q`. A pre-trajectory `x` is broken at least as `𝔰` when

* every flow line `x.flowLine i` lies in the face of the simplex spanned by `𝔰.vertices`: the
  barycentric coordinates (`simplexCoordsToBary`) of its points vanish at the other vertices;
* each cut pair of `𝔰`, read as above, is the orbit of `x` at some puncture.

The two conditions follow the two halves of the order on strata, `Stratum.le_iff`, which
compares the vertices and the cut pairs: a trajectory is stratified by the faces that contain its
flow lines and by its breaking, and the trajectories whose stratum lies below `𝔰` are those over
which the thickened trajectories of `𝔰` are cut out [Pardon2016, §10.3]. The face half matters
for strata with the same cut pairs and different vertices. For `n ≥ 2`, the stratum with
vertices `{0, n}` and a single factor has the cut pairs of the top stratum, but a pre-trajectory
broken at least as it has all its flow lines on the edge from the vertex `n` to the vertex `0`,
and so all its orbits at these two vertices
(`Floer.PreTrajectory.IsBrokenAtLeast.fst_orbit_mem_vertices`): a pre-trajectory with an orbit
at a vertex `0 < v < n`, or with a flow line through the interior of the simplex, is not broken
at least as this stratum.

The condition does not ask for the cut pairs at punctures in their order. The cut pairs of a
stratum increase strictly in the lexicographic order of vertex and action
(`Stratum.strictMono_toLex_cut`), while the orbits of a pre-trajectory run from the solution of
`q` at the vertex `n` (`PreTrajectory.orbit_zero`) to that of `p` at the vertex `0`
(`PreTrajectory.orbit_last`), and their vertices decrease (`PreTrajectory.antitone_fst_orbit`).
So two cut pairs at different vertices can only be orbits at punctures in the reverse order of
the pairs. Two cut pairs at the same vertex differ in action, and a pre-trajectory, which solves
no equation, has no monotone action that would order the punctures where they occur; an order of
punctures, such as the fields `start α < stop α` of a thickened trajectory, has to be asked for
separately.

## Main definitions and results

* `Floer.sigmaSolution σ c`: a pair of a vertex `v` of `σ` and a capped orbit of `σ.vertexH v`,
  read as `v` with the solution of the capped orbit.
* `Floer.PreTrajectory.IsBrokenAtLeast x 𝔰`: the pre-trajectory `x` is broken at least as `𝔰`,
  with `Floer.PreTrajectory.isBrokenAtLeast_iff` in terms of the cut points `Stratum.cut i`.
* `Floer.PreTrajectory.isBrokenAtLeast_top`: every pre-trajectory is broken at least as the top
  stratum, which keeps every vertex and whose cut pairs are the two ends.
* `Floer.PreTrajectory.IsBrokenAtLeast.mono`: going up in the order on strata, which adds
  vertices and removes cut pairs (`Stratum.le_iff`), keeps the condition.
* `Floer.PreTrajectory.IsBrokenAtLeast.fst_orbit_mem_vertices`: the orbits of a pre-trajectory
  broken at least as `𝔰` lie over vertices of `𝔰`.
* `Floer.PreTrajectory.IsBrokenAtLeast.exists_orbit_eq_place_start` and
  `Floer.PreTrajectory.IsBrokenAtLeast.exists_orbit_eq_place_stop`: for an index
  `a : Stratum.atlasIndex Abar 𝔰`, the two ends of its place `Stratum.atlasIndex.place a`, read as
  pairs of a vertex and the solution of a capped orbit, are orbits of a pre-trajectory broken at
  least as `𝔰`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open AlgebraicTopology HomotopyGroup TauCeti

namespace SymplecticGeometry.Floer

open SemiSSet

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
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
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}

variable (σ) in
/-- The pair of a vertex `v` of `σ` and the solution (`DiscCappedOrbit.solution`) of a capped
orbit of `σ.vertexH v`. It reads a cut pair of a stratum, through `orbitGeneratorsSigmaEquiv`, as
a vertex with a periodic solution, the type of the orbits of a pre-trajectory. -/
noncomputable def sigmaSolution (c : Σ v : Fin (n + 1), DiscCappedOrbit ω (σ.vertexH v)) :
    Σ v : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH v t)) 1 :=
  ⟨c.1, c.2.solution⟩

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- `sigmaSolution` keeps the vertex and takes the solution of the capped orbit. -/
@[simp]
theorem sigmaSolution_mk (v : Fin (n + 1)) (c : DiscCappedOrbit ω (σ.vertexH v)) :
    sigmaSolution σ ⟨v, c⟩ = ⟨v, c.solution⟩ :=
  (rfl)


namespace PreTrajectory

/-- A pre-trajectory `x` of type `(σ, p.solution, q.solution, β)` is **broken at least as** a
stratum `𝔰` of the triple of `p` and `q` when its flow lines lie in the face of the simplex
spanned by the vertices of `𝔰`, and every cut pair of `𝔰`, read through
`orbitGeneratorsSigmaEquiv` as a vertex `v` of `σ` with a capped orbit of `σ.vertexH v` and then
by `sigmaSolution` as `v` with a periodic solution, is the orbit `x.orbit j` at some puncture `j`.

It does not ask for the cut pairs at punctures in their order: on different vertices the order
is forced by `antitone_fst_orbit`, on one vertex it is not. -/
structure IsBrokenAtLeast {h} (x : PreTrajectory σ p.solution q.solution β)
    (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)) : Prop where
  /-- Every point of every flow line has barycentric coordinate `0` at each vertex that `𝔰` does
  not keep. -/
  simplexCoordsToBary_flowLine_eq_zero :
    ∀ i s v, v ∉ 𝔰.vertices → simplexCoordsToBary n (x.flowLine i s) v = 0
  /-- Every cut pair of `𝔰`, read as a vertex with the solution of a capped orbit, is an orbit of
  `x`. -/
  image_cuts_subset :
    (fun c ↦ sigmaSolution σ (orbitGeneratorsSigmaEquiv hω harea hc σ p q h c)) '' 𝔰.cuts ⊆
      Set.range x.orbit

variable {x : PreTrajectory σ p.solution q.solution β} {h}
  {𝔰 𝔰' : Stratum (trajectoryTriple hω harea hc σ p q h)}

/-- A pre-trajectory is broken at least as `𝔰` when its flow lines lie in the face spanned by the
vertices of `𝔰` and the cut pair at each cut point of `𝔰` is an orbit of it. -/
lemma isBrokenAtLeast_iff :
    x.IsBrokenAtLeast 𝔰 ↔
      (∀ i s v, v ∉ 𝔰.vertices → simplexCoordsToBary n (x.flowLine i s) v = 0) ∧
        ∀ i, ∃ j, x.orbit j =
          sigmaSolution σ (orbitGeneratorsSigmaEquiv hω harea hc σ p q h (𝔰.cut i)) := by
  have : (fun c ↦ sigmaSolution σ (orbitGeneratorsSigmaEquiv hω harea hc σ p q h c)) '' 𝔰.cuts ⊆
        Set.range x.orbit ↔
      ∀ i, ∃ j, x.orbit j =
          sigmaSolution σ (orbitGeneratorsSigmaEquiv hω harea hc σ p q h (𝔰.cut i)) := by
    simp only [Stratum.cuts_def, ← Set.range_comp, Set.range_subset_iff, Set.mem_range,
      Function.comp_apply]
  rw [← this]
  exact ⟨fun hx ↦ ⟨hx.simplexCoordsToBary_flowLine_eq_zero, hx.image_cuts_subset⟩,
    fun hx ↦ ⟨hx.1, hx.2⟩⟩

/-- A pre-trajectory broken at least as `𝔰` has each cut pair of `𝔰` as an orbit. -/
lemma IsBrokenAtLeast.exists_orbit_eq (hx : x.IsBrokenAtLeast 𝔰)
    {c : Σ v : Fin ((trajectoryTriple hω harea hc σ p q h).n + 1),
      (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v)}
    (hmem : c ∈ 𝔰.cuts) :
    ∃ j, x.orbit j = sigmaSolution σ (orbitGeneratorsSigmaEquiv hω harea hc σ p q h c) :=
  hx.image_cuts_subset ⟨c, hmem, rfl⟩

/-- The orbits of a pre-trajectory broken at least as `𝔰` lie over vertices that `𝔰` keeps: each
of them is at the start vertex of a flow line, which lies in the face spanned by these vertices,
or is the solution of `p` at the vertex `0`. -/
theorem IsBrokenAtLeast.fst_orbit_mem_vertices (hx : x.IsBrokenAtLeast 𝔰)
    (j : Fin (x.domain.length + 2)) : (x.orbit j).1 ∈ 𝔰.vertices := by
  obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
  · rw [x.fst_orbit_castSucc]
    exact (x.flowLine i).startVertex_mem_of_simplexCoordsToBary_eq_zero 0
      (hx.simplexCoordsToBary_flowLine_eq_zero i 0)
  · rw [x.orbit_last]
    exact 𝔰.zero_mem_vertices

variable (x) in
/-- Every pre-trajectory is broken at least as the top stratum: it keeps every vertex, and its cut
pairs are `p` at the first vertex, whose solution is the orbit of `x` at the last puncture, and
`q` at the last vertex, whose solution is its orbit at the puncture `0`. -/
theorem isBrokenAtLeast_top :
    x.IsBrokenAtLeast (Stratum.top (trajectoryTriple hω harea hc σ p q h)) where
  simplexCoordsToBary_flowLine_eq_zero _ _ _ hv := (hv (by rw [Stratum.vertices_top]; trivial)).elim
  image_cuts_subset := by
    rw [Stratum.cuts_top, Set.image_pair, Set.pair_subset_iff]
    exact
      ⟨⟨Fin.last _, x.orbit_last.trans (by rw [orbitGeneratorsSigmaEquiv_mk_p, sigmaSolution_mk])⟩,
        ⟨0, x.orbit_zero.trans (by rw [orbitGeneratorsSigmaEquiv_mk_q, sigmaSolution_mk])⟩⟩

/-- Going up in the order on strata keeps a pre-trajectory broken at least as the stratum: a
larger stratum keeps more vertices and has fewer cut pairs. -/
theorem IsBrokenAtLeast.mono (hx : x.IsBrokenAtLeast 𝔰) (h𝔰 : 𝔰 ≤ 𝔰') : x.IsBrokenAtLeast 𝔰' where
  simplexCoordsToBary_flowLine_eq_zero i s v hv :=
    hx.simplexCoordsToBary_flowLine_eq_zero i s v fun h ↦ hv (Stratum.vertices_subset_of_le h𝔰 h)
  image_cuts_subset := (Set.image_mono (Stratum.cuts_subset_of_le h𝔰)).trans hx.image_cuts_subset
/-- A pre-trajectory broken at least as `𝔰` has as an orbit the first end of the place of each
index of `Stratum.atlasIndex Abar 𝔰`, its first vertex with the generator there, read as a vertex
with the solution of a capped orbit. -/
theorem IsBrokenAtLeast.exists_orbit_eq_place_start
    {Abar : Triple (orbitGenerators hω harea hc) → Type*}
    (hx : x.IsBrokenAtLeast 𝔰) (a : Stratum.atlasIndex Abar 𝔰) :
    ∃ j, x.orbit j =
      sigmaSolution σ (orbitGeneratorsSigmaEquiv hω harea hc σ p q h ⟨a.place.e 0, a.place.p⟩) :=
  hx.exists_orbit_eq (Stratum.sigma_mk_mem_cuts_of_mem_placesAbove a.place_mem_placesAbove)

/-- A pre-trajectory broken at least as `𝔰` has as an orbit the last end of the place of each
index of `Stratum.atlasIndex Abar 𝔰`, its last vertex with the generator there, read as a vertex
with the solution of a capped orbit. -/
theorem IsBrokenAtLeast.exists_orbit_eq_place_stop
    {Abar : Triple (orbitGenerators hω harea hc) → Type*}
    (hx : x.IsBrokenAtLeast 𝔰) (a : Stratum.atlasIndex Abar 𝔰) :
    ∃ j, x.orbit j =
      sigmaSolution σ
        (orbitGeneratorsSigmaEquiv hω harea hc σ p q h ⟨a.place.e (Fin.last _), a.place.q⟩) :=
  hx.exists_orbit_eq (Stratum.sigma_mk_last_mem_cuts_of_mem_placesAbove a.place_mem_placesAbove)

end PreTrajectory

end SymplecticGeometry.Floer

end
