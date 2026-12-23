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
of a vertex `v` and a capped orbit of `σ.vertexH v`. The orbits `PreTrajectory.orbit j` at the
punctures of a pre-trajectory of type `(σ, p.solution, q.solution, β)` are periodic solutions
without cappings; `Floer.sigmaSolution` forgets the capping of a capped orbit, through
`Floer.DiscCappedOrbit.solution`.

The generators of the triple are capped by disc classes, so the cut pairs are compared with the
punctures through a capping of the pre-trajectory by disc classes, `Floer.PreTrajectory.Capping`:
capped orbits at the punctures over its orbits, `q` at the first and `p` at the last, each disc
class carried to the next along the cylinder between them (`Floer.DiscClass.transportCylinder`),
with the spheres attached to the cylinder added. A pre-trajectory has at most one capping
(`Floer.PreTrajectory.Capping.instSubsingleton`). A pre-trajectory `x` is broken at least as `𝔰`
when

* every flow line `x.flowLine i` lies in the face of the simplex spanned by `𝔰.vertices`: the
  barycentric coordinates (`simplexCoordsToBary`) of its points vanish at the other vertices;
* `x` has a capping, and each cut pair of `𝔰`, read as above, is its capped orbit at some
  puncture.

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
* `Floer.PreTrajectory.Capping x`: the cappings of a pre-trajectory by disc classes, at most one
  (`Floer.PreTrajectory.Capping.instSubsingleton`).
* `Floer.PreTrajectory.IsBrokenAtLeast x 𝔰`: the pre-trajectory `x` is broken at least as `𝔰`,
  with `Floer.PreTrajectory.isBrokenAtLeast_iff` in terms of the cut points `Stratum.cut i`, and
  `Floer.PreTrajectory.IsBrokenAtLeast.capping`, its capping.
* `Floer.PreTrajectory.isBrokenAtLeast_top_iff`: a pre-trajectory is broken at least as the top
  stratum, which keeps every vertex and whose cut pairs are the two ends, exactly when it has a
  capping.
* `Floer.PreTrajectory.IsBrokenAtLeast.mono`: going up in the order on strata, which adds
  vertices and removes cut pairs (`Stratum.le_iff`), keeps the condition.
* `Floer.PreTrajectory.IsBrokenAtLeast.fst_orbit_mem_vertices`: the orbits of a pre-trajectory
  broken at least as `𝔰` lie over vertices of `𝔰`.
* `Floer.PreTrajectory.IsBrokenAtLeast.exists_orbit_eq_place_start` and
  `Floer.PreTrajectory.IsBrokenAtLeast.exists_orbit_eq_place_stop`: for an index
  `a : Stratum.atlasIndex Abar 𝔰`, the two ends of its place `Stratum.atlasIndex.place a`, read as
  pairs of a vertex and a capped orbit, are capped orbits of the capping of a pre-trajectory broken
  at least as `𝔰`.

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

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The loop at the puncture `j` of a pre-trajectory, read on the unit interval, is the loop
`orbitLoop` of the orbit of every capped orbit `c` whose solution, with its vertex, is the orbit
`x.orbit j` there. -/
theorem toLoop_loop_eq_orbitLoop
    {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β' : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    (x : PreTrajectory σ γx γy β') {j : Fin (x.domain.length + 2)}
    {c : Σ v : Fin (n + 1), DiscCappedOrbit ω (σ.vertexH v)} (hc : sigmaSolution σ c = x.orbit j)
    (t : unitInterval) : (x.loop j).toLoop t = orbitLoop c.2.1 t := by
  obtain ⟨v, c⟩ := c
  have hsol : c.solution = ⟨c.1.val, contractiblePeriodicSolutions_subset c.1.property⟩ :=
    Subtype.ext (DiscCappedOrbit.coe_solution c)
  rw [loop_def, ← hc, sigmaSolution_mk, hsol]
  exact toLoop_periodicSolutionLoop_apply_eq_orbitLoop c.1 t

variable (x : PreTrajectory σ p.solution q.solution β)

/-- **A capping of a pre-trajectory by disc classes**, for a pre-trajectory `x` of type
`(σ, p.solution, q.solution, β)`: capped orbits `orbit j` at its punctures, each with the vertex
of its Hamiltonian, such that

* the solution of `orbit j`, with its vertex, is the orbit `x.orbit j` (`sigmaSolution`);
* `orbit 0` is `q` at the vertex `n` and the last one is `p` at the vertex `0`;
* the disc class at the end of the cylinder `i` is the one at its start carried along the
  cylinder (`DiscClass.transportCylinder`), with the spheres attached to the cylinder added: a
  disc class `⟦(D, h)⟧` stands for `D - h`, so adding spheres of total class `A` is the action of
  `-A`.

A pre-trajectory has at most one capping (`Capping.instSubsingleton`): its disc classes are
carried along the cylinders from `q`. -/
structure Capping where
  /-- The capped orbits at the punctures, each with the vertex of its Hamiltonian. -/
  orbit : Fin (x.domain.length + 2) → Σ v : Fin (n + 1), DiscCappedOrbit ω (σ.vertexH v)
  sigmaSolution_orbit : ∀ j, sigmaSolution σ (orbit j) = x.orbit j
  orbit_zero : orbit 0 = ⟨Fin.last n, q⟩
  orbit_last : orbit (Fin.last _) = ⟨0, p⟩
  discClass_succ : ∀ i, (orbit i.succ).2.2 = -x.attachedSphereClass i +ᵥ
    DiscClass.transportCylinder (x.continuous_cylinderMap i) (fun s ↦ (x.cylinderMap_one i s).symm)
      (fun t ↦ x.toLoop_loop_eq_orbitLoop (sigmaSolution_orbit i.castSucc) t ▸
        x.tendsto_cylinderMap_atBot i t)
      (fun t ↦ x.toLoop_loop_eq_orbitLoop (sigmaSolution_orbit i.succ) t ▸
        x.tendsto_cylinderMap_atTop i t)
      (orbit i.castSucc).2.2

namespace Capping

variable {x}

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Two capped orbits with the same solution and the same vertex, whose disc classes are carried
from equal capped orbits along the same cylinder `w`, with the same spherical class added, are
equal. -/
private theorem eq_of_sigmaSolution_eq {w : ℝ × ℝ → M} (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1))
    {a a' b b' : Σ v : Fin (n + 1), DiscCappedOrbit ω (σ.vertexH v)} (ha : a = a')
    (hb : sigmaSolution σ b = sigmaSolution σ b') {h₀ h₁ h₀' h₁'} (k : sphericalClasses M 1)
    (e : b.2.2 = k +ᵥ DiscClass.transportCylinder hw hloop h₀ h₁ a.2.2)
    (e' : b'.2.2 = k +ᵥ DiscClass.transportCylinder hw hloop h₀' h₁' a'.2.2) : b = b' := by
  subst ha
  obtain ⟨v, γ, d⟩ := b
  obtain ⟨v', γ', d'⟩ := b'
  rw [sigmaSolution_mk, sigmaSolution_mk, Sigma.mk.inj_iff] at hb
  obtain ⟨rfl, hγ⟩ := hb
  obtain rfl : γ = γ' := Subtype.ext (by
    simpa only [DiscCappedOrbit.coe_solution] using congrArg Subtype.val (eq_of_heq hγ))
  obtain rfl : d = d' := e.trans e'.symm
  rfl

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The capped orbits of two cappings of the same pre-trajectory agree: both start at `q`, and
the disc class at each puncture is carried from the one before. -/
theorem orbit_eq (c c' : x.Capping) : c.orbit = c'.orbit := by
  funext j
  induction j using Fin.induction with
  | zero => rw [c.orbit_zero, c'.orbit_zero]
  | succ i ih =>
    exact eq_of_sigmaSolution_eq _ _ ih
      ((c.sigmaSolution_orbit _).trans (c'.sigmaSolution_orbit _).symm) _ (c.discClass_succ i)
      (c'.discClass_succ i)

/-- **A pre-trajectory has at most one capping.** -/
instance instSubsingleton : Subsingleton x.Capping where
  allEq c c' := by
    obtain ⟨o, _, _, _, _⟩ := c
    obtain ⟨o', _, _, _, _⟩ := c'
    obtain rfl : o = o' := orbit_eq ⟨o, ‹_›, ‹_›, ‹_›, ‹_›⟩ ⟨o', ‹_›, ‹_›, ‹_›, ‹_›⟩
    rfl

end Capping

/-- A pre-trajectory `x` of type `(σ, p.solution, q.solution, β)` is **broken at least as** a
stratum `𝔰` of the triple of `p` and `q` when its flow lines lie in the face of the simplex
spanned by the vertices of `𝔰`, it has a capping `x.Capping` by disc classes, which carries the
cappings from `q` to `p`, and every cut pair of `𝔰`, read through `orbitGeneratorsSigmaEquiv` as a
vertex `v` of `σ` with a capped orbit of `σ.vertexH v`, is the capped orbit of the capping at some
puncture. The capping is unique (`Capping.instSubsingleton`), so the last condition is asked of
every capping.

It does not ask for the cut pairs at punctures in their order: on different vertices the order
is forced by `antitone_fst_orbit`, on one vertex it is not. -/
structure IsBrokenAtLeast {h} (x : PreTrajectory σ p.solution q.solution β)
    (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)) : Prop where
  /-- Every point of every flow line has barycentric coordinate `0` at each vertex that `𝔰` does
  not keep. -/
  simplexCoordsToBary_flowLine_eq_zero :
    ∀ i s v, v ∉ 𝔰.vertices → simplexCoordsToBary n (x.flowLine i s) v = 0
  /-- The pre-trajectory has a capping by disc classes from `q` to `p`. -/
  nonempty_capping : Nonempty x.Capping
  /-- Every cut pair of `𝔰`, read as a vertex with a capped orbit, is a capped orbit of the
  capping of `x`. -/
  image_cuts_subset : ∀ c : x.Capping,
    orbitGeneratorsSigmaEquiv hω harea hc σ p q h '' 𝔰.cuts ⊆ Set.range c.orbit

variable {x} {h} {𝔰 𝔰' : Stratum (trajectoryTriple hω harea hc σ p q h)}

/-- The capping by disc classes of a pre-trajectory broken at least as a stratum; it is the only
one (`Capping.instSubsingleton`). -/
noncomputable def IsBrokenAtLeast.capping (hx : x.IsBrokenAtLeast 𝔰) : x.Capping :=
  Classical.choice hx.nonempty_capping

/-- A pre-trajectory is broken at least as `𝔰` when its flow lines lie in the face spanned by the
vertices of `𝔰`, and it has a capping by disc classes at which the cut pair at each cut point of
`𝔰` is a capped orbit. -/
lemma isBrokenAtLeast_iff :
    x.IsBrokenAtLeast 𝔰 ↔
      (∀ i s v, v ∉ 𝔰.vertices → simplexCoordsToBary n (x.flowLine i s) v = 0) ∧
        ∃ c : x.Capping, ∀ i, ∃ j,
          c.orbit j = orbitGeneratorsSigmaEquiv hω harea hc σ p q h (𝔰.cut i) := by
  have (c : x.Capping) : orbitGeneratorsSigmaEquiv hω harea hc σ p q h '' 𝔰.cuts ⊆
        Set.range c.orbit ↔
      ∀ i, ∃ j, c.orbit j = orbitGeneratorsSigmaEquiv hω harea hc σ p q h (𝔰.cut i) := by
    simp only [Stratum.cuts_def, ← Set.range_comp, Set.range_subset_iff, Set.mem_range,
      Function.comp_apply]
  refine ⟨fun hx ↦ ⟨hx.simplexCoordsToBary_flowLine_eq_zero, hx.capping,
    (this _).1 (hx.image_cuts_subset _)⟩, fun ⟨hf, c, hc⟩ ↦ ⟨hf, ⟨c⟩, fun c' ↦ ?_⟩⟩
  rw [Subsingleton.elim c' c]
  exact (this c).2 hc

/-- A pre-trajectory broken at least as `𝔰` has each cut pair of `𝔰` as a capped orbit of its
capping. -/
lemma IsBrokenAtLeast.exists_orbit_eq (hx : x.IsBrokenAtLeast 𝔰) (c : x.Capping)
    {a : Σ v : Fin ((trajectoryTriple hω harea hc σ p q h).n + 1),
      (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v)}
    (hmem : a ∈ 𝔰.cuts) :
    ∃ j, c.orbit j = orbitGeneratorsSigmaEquiv hω harea hc σ p q h a :=
  hx.image_cuts_subset c ⟨a, hmem, rfl⟩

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

/-- A pre-trajectory is broken at least as the top stratum exactly when it has a capping by disc
classes: the top stratum keeps every vertex, and its cut pairs are `p` at the first vertex, the
capped orbit of a capping at the last puncture, and `q` at the last vertex, its capped orbit at the
puncture `0`. -/
theorem isBrokenAtLeast_top_iff :
    x.IsBrokenAtLeast (Stratum.top (trajectoryTriple hω harea hc σ p q h)) ↔ Nonempty x.Capping :=
  ⟨IsBrokenAtLeast.nonempty_capping, fun hc ↦
    { simplexCoordsToBary_flowLine_eq_zero _ _ _ hv :=
        (hv (by rw [Stratum.vertices_top]; trivial)).elim
      nonempty_capping := hc
      image_cuts_subset c := by
        rw [Stratum.cuts_top, Set.image_pair, Set.pair_subset_iff, orbitGeneratorsSigmaEquiv_mk_p,
          orbitGeneratorsSigmaEquiv_mk_q]
        exact ⟨⟨Fin.last _, c.orbit_last⟩, ⟨0, c.orbit_zero⟩⟩ }⟩

/-- Going up in the order on strata keeps a pre-trajectory broken at least as the stratum: a
larger stratum keeps more vertices and has fewer cut pairs. -/
theorem IsBrokenAtLeast.mono (hx : x.IsBrokenAtLeast 𝔰) (h𝔰 : 𝔰 ≤ 𝔰') : x.IsBrokenAtLeast 𝔰' where
  simplexCoordsToBary_flowLine_eq_zero i s v hv :=
    hx.simplexCoordsToBary_flowLine_eq_zero i s v fun h ↦ hv (Stratum.vertices_subset_of_le h𝔰 h)
  nonempty_capping := hx.nonempty_capping
  image_cuts_subset c :=
    (Set.image_mono (Stratum.cuts_subset_of_le h𝔰)).trans (hx.image_cuts_subset c)

/-- A pre-trajectory broken at least as `𝔰` has as a capped orbit of its capping the first end of
the place of each index of `Stratum.atlasIndex Abar 𝔰`, its first vertex with the generator there,
read as a vertex with a capped orbit. -/
theorem IsBrokenAtLeast.exists_orbit_eq_place_start
    {Abar : Triple (orbitGenerators hω harea hc) → Type*}
    (hx : x.IsBrokenAtLeast 𝔰) (c : x.Capping) (a : Stratum.atlasIndex Abar 𝔰) :
    ∃ j, c.orbit j = orbitGeneratorsSigmaEquiv hω harea hc σ p q h ⟨a.place.e 0, a.place.p⟩ :=
  hx.exists_orbit_eq c (Stratum.sigma_mk_mem_cuts_of_mem_placesAbove a.place_mem_placesAbove)

/-- A pre-trajectory broken at least as `𝔰` has as a capped orbit of its capping the last end of
the place of each index of `Stratum.atlasIndex Abar 𝔰`, its last vertex with the generator there,
read as a vertex with a capped orbit. -/
theorem IsBrokenAtLeast.exists_orbit_eq_place_stop
    {Abar : Triple (orbitGenerators hω harea hc) → Type*}
    (hx : x.IsBrokenAtLeast 𝔰) (c : x.Capping) (a : Stratum.atlasIndex Abar 𝔰) :
    ∃ j, c.orbit j =
      orbitGeneratorsSigmaEquiv hω harea hc σ p q h ⟨a.place.e (Fin.last _), a.place.q⟩ :=
  hx.exists_orbit_eq c
    (Stratum.sigma_mk_last_mem_cuts_of_mem_placesAbove a.place_mem_placesAbove)

end PreTrajectory

end SymplecticGeometry.Floer

end
