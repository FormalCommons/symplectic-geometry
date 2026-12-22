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

A stratum `𝔰` of the triple `Floer.trajectoryTriple hω harea hc σ p q h` of a trajectory of type
`(σ, p, q)` cuts it at pairs of a vertex `v` of `σ` and a generator over `v`, its cut pairs
`Stratum.cuts`. Through `Floer.orbitGeneratorsSigmaEquiv`, such a pair is a pair of a vertex `v`
and a capped orbit of `σ.vertexH v`, the type of the orbits `PreTrajectory.orbit j` at the
punctures of a pre-trajectory. A pre-trajectory `x` is broken at least as `𝔰` when each cut pair
of `𝔰`, read in this way, is the orbit of `x` at some puncture.

This is only the breaking half of the condition that the stratum of `x` lies below `𝔰`, which
cuts out the thickened trajectories over a stratum [Pardon2016, §10.3]. A stratum is given by its
kept vertices and its cut pairs (`Stratum.ext_of_vertices_cuts`), and `IsBrokenAtLeast` looks only
at the cut pairs: it ignores `𝔰.vertices`, so it does not ask the flow line to lie in the faces
of `σ` that `𝔰` keeps. Two strata with the same cut pairs and different vertices, such as the top
stratum and, for `n ≥ 2`, the stratum with vertices `{0, n}` and one factor, give the same
condition.

The condition also does not ask for the cut pairs in order. The cut pairs of a stratum run from
`p` at the first vertex to `q` at the last one, while the orbits of a pre-trajectory run from `q`
(`PreTrajectory.orbit_zero`) to `p` (`PreTrajectory.orbit_last`); the condition asks only that
each cut pair be an orbit, at any puncture.

## Main definitions and results

* `Floer.PreTrajectory.IsBrokenAtLeast x 𝔰`: the pre-trajectory `x` is broken at least as `𝔰`,
  with `Floer.PreTrajectory.isBrokenAtLeast_iff` in terms of the cut points `Stratum.cut i`.
* `Floer.PreTrajectory.isBrokenAtLeast_top`: every pre-trajectory is broken at least as the top
  stratum, whose cut pairs are the two ends.
* `Floer.PreTrajectory.IsBrokenAtLeast.mono`: going up in the order on strata, which removes cut
  pairs (`Stratum.cuts_subset_of_le`), keeps the condition.
* `Floer.PreTrajectory.IsBrokenAtLeast.exists_orbit_eq_place_start` and
  `Floer.PreTrajectory.IsBrokenAtLeast.exists_orbit_eq_place_stop`: for an index
  `a : Stratum.atlasIndex Abar 𝔰`, the two ends of its place `Stratum.atlasIndex.place a`, read as
  pairs of a vertex and a capped orbit, are orbits of a pre-trajectory broken at least as `𝔰`.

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
    sphereIntegralHom y ((SmoothForm.isSmoothForm ω).of_le (by simp))
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h : n = 0 →
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p <
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea q}

namespace PreTrajectory

/-- A pre-trajectory `x` of type `(σ, p, q)` is **broken at least as** a stratum `𝔰` of the triple
of the trajectory when every cut pair of `𝔰`, read through `orbitGeneratorsSigmaEquiv` as a vertex
`v` of `σ` with a capped orbit of `σ.vertexH v`, is the orbit `x.orbit j` at some puncture `j`.

This looks only at the cut pairs `𝔰.cuts`, not at the kept vertices `𝔰.vertices`, so it is only
the breaking half of lying below `𝔰`: it does not ask `x` to lie in the faces of `σ` that `𝔰`
keeps. Nor does it ask for the cut pairs at punctures in their order. -/
def IsBrokenAtLeast (x : PreTrajectory σ p q)
    (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)) : Prop :=
  orbitGeneratorsSigmaEquiv hω harea hc σ p q h '' 𝔰.cuts ⊆ Set.range x.orbit

variable {x : PreTrajectory σ p q} {𝔰 𝔰' : Stratum (trajectoryTriple hω harea hc σ p q h)}

lemma isBrokenAtLeast_def :
    x.IsBrokenAtLeast 𝔰 ↔
      orbitGeneratorsSigmaEquiv hω harea hc σ p q h '' 𝔰.cuts ⊆ Set.range x.orbit :=
  Iff.rfl

/-- A pre-trajectory is broken at least as `𝔰` when the cut pair at each cut point of `𝔰` is an
orbit of it. -/
lemma isBrokenAtLeast_iff :
    x.IsBrokenAtLeast 𝔰 ↔
      ∀ i, ∃ j, x.orbit j = orbitGeneratorsSigmaEquiv hω harea hc σ p q h (𝔰.cut i) := by
  simp only [isBrokenAtLeast_def, Stratum.cuts_def, ← Set.range_comp, Set.range_subset_iff,
    Set.mem_range, Function.comp_apply]

/-- A pre-trajectory broken at least as `𝔰` has each cut pair of `𝔰` as an orbit. -/
lemma IsBrokenAtLeast.exists_orbit_eq (hx : x.IsBrokenAtLeast 𝔰)
    {c : Σ v : Fin ((trajectoryTriple hω harea hc σ p q h).n + 1),
      (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v)}
    (hmem : c ∈ 𝔰.cuts) :
    ∃ j, x.orbit j = orbitGeneratorsSigmaEquiv hω harea hc σ p q h c :=
  hx ⟨c, hmem, rfl⟩

variable (x) in
/-- Every pre-trajectory is broken at least as the top stratum: its cut pairs are `p` at the first
vertex, the orbit of `x` at the last puncture, and `q` at the last vertex, its orbit at the
puncture `0`. -/
theorem isBrokenAtLeast_top :
    x.IsBrokenAtLeast (Stratum.top (trajectoryTriple hω harea hc σ p q h)) := by
  rw [isBrokenAtLeast_def, Stratum.cuts_top, Set.image_pair, Set.pair_subset_iff]
  exact ⟨⟨Fin.last _, x.orbit_last.trans (orbitGeneratorsSigmaEquiv_mk_p σ p q h).symm⟩,
    ⟨0, x.orbit_zero.trans (orbitGeneratorsSigmaEquiv_mk_q σ p q h).symm⟩⟩

/-- Going up in the order on strata keeps a pre-trajectory broken at least as the stratum: a
larger stratum has fewer cut pairs. -/
theorem IsBrokenAtLeast.mono (hx : x.IsBrokenAtLeast 𝔰) (h𝔰 : 𝔰 ≤ 𝔰') : x.IsBrokenAtLeast 𝔰' :=
  (Set.image_mono (Stratum.cuts_subset_of_le h𝔰)).trans hx

/-- A pre-trajectory broken at least as `𝔰` has as an orbit the first end of the place of each
index of `Stratum.atlasIndex Abar 𝔰`, its first vertex with the generator there, read as a capped
orbit. -/
theorem IsBrokenAtLeast.exists_orbit_eq_place_start
    {Abar : Triple (orbitGenerators hω harea hc) → Type*}
    (hx : x.IsBrokenAtLeast 𝔰) (a : Stratum.atlasIndex Abar 𝔰) :
    ∃ j, x.orbit j = orbitGeneratorsSigmaEquiv hω harea hc σ p q h ⟨a.place.e 0, a.place.p⟩ :=
  hx.exists_orbit_eq (Stratum.sigma_mk_mem_cuts_of_mem_placesAbove a.place_mem_placesAbove)

/-- A pre-trajectory broken at least as `𝔰` has as an orbit the last end of the place of each
index of `Stratum.atlasIndex Abar 𝔰`, its last vertex with the generator there, read as a capped
orbit. -/
theorem IsBrokenAtLeast.exists_orbit_eq_place_stop
    {Abar : Triple (orbitGenerators hω harea hc) → Type*}
    (hx : x.IsBrokenAtLeast 𝔰) (a : Stratum.atlasIndex Abar 𝔰) :
    ∃ j, x.orbit j =
      orbitGeneratorsSigmaEquiv hω harea hc σ p q h ⟨a.place.e (Fin.last _), a.place.q⟩ :=
  hx.exists_orbit_eq (Stratum.sigma_mk_last_mem_cuts_of_mem_placesAbove a.place_mem_placesAbove)

end PreTrajectory

end SymplecticGeometry.Floer

end
