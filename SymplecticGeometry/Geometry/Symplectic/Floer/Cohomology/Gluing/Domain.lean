/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Zero
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.MoveSpecialPoints
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Deform

/-!
# The gluing parameters of a thickened trajectory

Let `x : Floer.ThickenedTrajectory σ p q β h 𝔰 A` be a thickened trajectory over the stratum `𝔰`.
The trajectories glued from `x` have the same type, and so are broken at least as `𝔰`. Their
parameters, after Pardon's Appendix C [Pardon2016], form the structure
`Floer.ThickenedTrajectory.GluingParam x`:

* a parameter `a j ∈ [0, 1)` at each break `j` of `x` whose capped solution, in the capping of
  `x`, is not a cut pair of `𝔰` (`Floer.ThickenedTrajectory.IsCutBreak`): the breaks at the cut
  pairs are never glued. The value `a j = 0` keeps the break, and `a j = e^{-2R}` joins the two
  cylinders with the neck of length `R` of Tau Ceti's `TauCeti.Floer.preglue`
  (`Trajectory/Glue/Param.lean`);
* a complex parameter `τ f` at each node `f` that is not a break, the plumbing parameter of a
  bubble node;
* positions `y` of the special points of the domain, in the slice
  `Floer.TrajectoryDomain.stratumSlice` of the parameters along the stratum, which keeps in place
  the special points at `0` and `∞` of each cylinder and `min 3 k` of the `k` special points of
  each sphere component, among them its special point at `∞` if it has one
  (`Trajectory/MoveSpecialPoints.lean`); the translations of the cylinders
  and the reparametrizations of the spheres with fewer than three special points remain;
* for each flow line `x.flowLine i`, nonnegative weights `c i v` at the vertices `v` of `𝔰`
  strictly between its end vertex and its start vertex at which its barycentric coordinates
  vanish (`Floer.ThickenedTrajectory.faceVertices`): the coordinates of the faces of the simplex
  that the line can be moved into (`Floer.SimplexFlowLine.moveOff`).

Smallness of the parameters is not part of the structure; the results that need it ask for it.
The structure carries no topology: "small" is measured by the filter
`Floer.ThickenedTrajectory.GluingParam.nearZero`, pulled back from the neighbourhoods of `0`
along the break parameters, the node parameters and the positions `y`, with the face coordinates
left free; `Floer.ThickenedTrajectory.GluingParam.eventually_nearZero_iff` reads it as an
explicit bound `δ`.
The parameter `0` is the base point `x` itself.

A gluing parameter `g` gives the parameters of `Floer.TrajectoryDomain.glue`: the break
parameters `g.breakParam`, which are `0` at the cut pairs, and the node parameters
`g.nodeParam`, which are `0` at the breaks. The glued domain `g.glueDomain hr` first moves the
special points of `x.domain` to the positions `y` (`Floer.TrajectoryDomain.stratumDeform`), then
glues it at these parameters, for radii `hr` that fit the necks. The moved domain has the break
nodes of `x.domain` (`Floer.ThickenedTrajectory.GluingParam.breakNode_deformDomain`), so these
parameters are `x.domain.glueParam g.breakParam g.nodeParam`
(`Floer.ThickenedTrajectory.GluingParam.glueParam_deformDomain`). At the parameter `0` it is
isomorphic to `x.domain` (`Floer.ThickenedTrajectory.GluingParam.glueDomainZeroIso`), by the
isomorphism `Floer.TrajectoryDomain.glueZeroIso` carried along `deformDomain_zero`
(`Floer.TrajectoryDomain.glueIsoOfEqZero`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.IsCutBreak`: a break at a cut pair of the stratum.
* `SymplecticGeometry.Floer.ThickenedTrajectory.faceVertices`: the vertices at which a flow line
  has a face coordinate.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam`: the gluing parameters.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.breakParam`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.nodeParam` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.faceCoord`: the parameters at all
  breaks, all nodes and all vertices, extended by `0`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.nearZero`: the filter of small gluing
  parameters.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueDomain`: the glued domain.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueDomainZeroIso`: at `0`, the
  glued domain is isomorphic to the domain of `x`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
-/

public noncomputable section

open Set Filter Topology TauCeti

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-- **A break at a cut pair.** The break `j` of `x`, between the cylinders `j` and `j + 1`, is at
a cut pair of the stratum `𝔰` when the capped solution of the capping of `x` there is a cut pair
of `𝔰`, read through `orbitGeneratorsSigmaEquiv`. Such a break is never glued. -/
def IsCutBreak (j : Fin x.domain.length) : Prop :=
  x.isBrokenAtLeast.capping.orbit j.castSucc.succ ∈ orbitGeneratorsSigmaEquiv hω σ p q h '' 𝔰.cuts

variable {x} in
theorem isCutBreak_iff {j : Fin x.domain.length} :
    x.IsCutBreak j ↔ x.isBrokenAtLeast.capping.orbit j.castSucc.succ ∈
      orbitGeneratorsSigmaEquiv hω σ p q h '' 𝔰.cuts :=
  Iff.rfl

/-- **The vertices of the face coordinates of a flow line**: the vertices `v` of `𝔰` strictly
between the end vertex and the start vertex of the flow line `x.flowLine i` at which its
barycentric coordinates vanish. The flow line does not depend on the time at which they are
read; they are read at time `0`. -/
def faceVertices (i : Fin (x.domain.length + 1)) : Set (Fin (n + 1)) :=
  {v | v ∈ 𝔰.vertices ∧ (x.flowLine i).endVertex < v ∧ v < (x.flowLine i).startVertex ∧
    simplexCoordsToBary n (x.flowLine i 0) v = 0}

variable {x} in
theorem mem_faceVertices_iff {i : Fin (x.domain.length + 1)} {v : Fin (n + 1)} :
    v ∈ x.faceVertices i ↔ v ∈ 𝔰.vertices ∧ (x.flowLine i).endVertex < v ∧
      v < (x.flowLine i).startVertex ∧ simplexCoordsToBary n (x.flowLine i 0) v = 0 :=
  Iff.rfl

/-- **The gluing parameters of a thickened trajectory** `x` ([Pardon2016], §C.1 and §C.3):

* a parameter `a j ∈ [0, 1)` at each break `j` that is not at a cut pair of the stratum; the value
  `0` keeps the break, and `e^{-2R}` glues it with a neck of length `R`;
* a complex plumbing parameter `τ f` at each node `f` that is not a break;
* positions `y` of the special points of the domain, in the slice
  `TrajectoryDomain.stratumSlice` of the parameters along the stratum;
* a nonnegative weight `c i v` for each flow line `i` at each vertex `v` of `faceVertices x i`.

Smallness is not asked for here. -/
@[ext]
structure GluingParam where
  /-- The parameter at each break that is not at a cut pair. -/
  a : {j : Fin x.domain.length // ¬x.IsCutBreak j} → ℝ
  a_mem_Ico (j) : a j ∈ Ico (0 : ℝ) 1
  /-- The plumbing parameter at each node that is not a break. -/
  τ : {f : x.domain.Flag // f ∉ range x.domain.breakNode} → ℂ
  /-- The positions of the special points, as parameters along the stratum. -/
  y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ
  y_mem_stratumSlice : y ∈ x.domain.stratumSlice
  /-- The face coordinates of each flow line. -/
  c (i : Fin (x.domain.length + 1)) : x.faceVertices i → ℝ
  c_nonneg (i) (v) : 0 ≤ c i v

namespace GluingParam

variable {x}

/-- The parameter `0`: every break is kept, no node is smoothed, no special point moves, and no
flow line leaves its face. It stands for `x` itself. -/
instance : Zero x.GluingParam where
  zero :=
    { a := 0
      a_mem_Ico := fun _ ↦ ⟨le_rfl, zero_lt_one⟩
      τ := 0
      y := 0
      y_mem_stratumSlice := x.domain.zero_mem_stratumSlice
      c := fun _ _ ↦ 0
      c_nonneg := fun _ _ ↦ le_rfl }

@[simp]
theorem a_zero : (0 : x.GluingParam).a = 0 :=
  rfl

@[simp]
theorem τ_zero : (0 : x.GluingParam).τ = 0 :=
  rfl

@[simp]
theorem y_zero : (0 : x.GluingParam).y = 0 :=
  rfl

@[simp]
theorem c_zero (i : Fin (x.domain.length + 1)) : (0 : x.GluingParam).c i = 0 :=
  rfl

variable (g : x.GluingParam)

/-! ### The parameters at all breaks, nodes and vertices -/

open scoped Classical in
/-- **The parameters of all breaks**: `a j` at a break that is not at a cut pair, and `0`, which
keeps the break, at a cut pair. -/
def breakParam (j : Fin x.domain.length) : ℝ :=
  if hj : x.IsCutBreak j then 0 else g.a ⟨j, hj⟩

theorem breakParam_of_isCutBreak {j : Fin x.domain.length} (hj : x.IsCutBreak j) :
    g.breakParam j = 0 := by
  classical
  simp [breakParam, hj]

theorem breakParam_of_not_isCutBreak {j : Fin x.domain.length} (hj : ¬x.IsCutBreak j) :
    g.breakParam j = g.a ⟨j, hj⟩ := by
  classical
  simp [breakParam, hj]

theorem breakParam_nonneg : 0 ≤ g.breakParam := fun j ↦ by
  by_cases hj : x.IsCutBreak j
  · rw [g.breakParam_of_isCutBreak hj]
    exact le_rfl
  · rw [g.breakParam_of_not_isCutBreak hj]
    exact (g.a_mem_Ico _).1

theorem breakParam_lt_one (j : Fin x.domain.length) : g.breakParam j < 1 := by
  by_cases hj : x.IsCutBreak j
  · rw [g.breakParam_of_isCutBreak hj]
    exact zero_lt_one
  · rw [g.breakParam_of_not_isCutBreak hj]
    exact (g.a_mem_Ico _).2

@[simp]
theorem breakParam_zero : (0 : x.GluingParam).breakParam = 0 := by
  ext j
  by_cases hj : x.IsCutBreak j
  · rw [breakParam_of_isCutBreak _ hj, Pi.zero_apply]
  · rw [breakParam_of_not_isCutBreak _ hj, a_zero, Pi.zero_apply, Pi.zero_apply]

open scoped Classical in
/-- **The parameters of all nodes**: `τ f` at a node that is not a break, and `0` at a break,
where `TrajectoryDomain.glueParam` reads the break parameter instead. -/
def nodeParam (f : x.domain.Flag) : ℂ :=
  if hf : f ∈ range x.domain.breakNode then 0 else g.τ ⟨f, hf⟩

@[simp]
theorem nodeParam_breakNode (j : Fin x.domain.length) : g.nodeParam (x.domain.breakNode j) = 0 := by
  classical
  simp [nodeParam]

theorem nodeParam_of_notMem_range {f : x.domain.Flag} (hf : f ∉ range x.domain.breakNode) :
    g.nodeParam f = g.τ ⟨f, hf⟩ := by
  classical
  simp [nodeParam, hf]

@[simp]
theorem nodeParam_zero : (0 : x.GluingParam).nodeParam = 0 := by
  ext f
  by_cases hf : f ∈ range x.domain.breakNode
  · obtain ⟨j, rfl⟩ := hf
    rw [nodeParam_breakNode, Pi.zero_apply]
  · rw [nodeParam_of_notMem_range _ hf, τ_zero, Pi.zero_apply, Pi.zero_apply]

/-! ### Small gluing parameters -/

section NearZero

variable (x)

/-- **The small gluing parameters**: the filter on gluing parameters pulled back from the
neighbourhoods of `0` along `g ↦ ((g.breakParam, g.nodeParam), g.y)`. A property holds eventually
along it when it holds for every gluing parameter whose break parameters, node parameters and
special point positions are close enough to `0` (`GluingParam.eventually_nearZero_iff`); the face
coordinates `g.c` are left free, since they do not enter the gluing of the domain or the
regluing parameter of a datum. Being a filter, it lets the later steps of the gluing intersect
finitely many conditions on small gluing parameters, such as one for each datum, with
`Filter.Eventually.and`, and read off a common bound by `eventually_nearZero_iff`. -/
def nearZero : Filter x.GluingParam :=
  comap (fun g ↦ ((g.breakParam, g.nodeParam), g.y)) (𝓝 0)

theorem nearZero_def :
    nearZero x = comap (fun g ↦ ((g.breakParam, g.nodeParam), g.y)) (𝓝 0) :=
  (rfl)

/-- A property holds for small gluing parameters if and only if there is a `δ > 0` such that it
holds at each gluing parameter whose break parameters, node parameters and special point
positions all have norm less than `δ`. -/
theorem eventually_nearZero_iff {P : x.GluingParam → Prop} :
    (∀ᶠ g in nearZero x, P g) ↔ ∃ δ > 0, ∀ g : x.GluingParam,
      ‖g.breakParam‖ < δ → ‖g.nodeParam‖ < δ → ‖g.y‖ < δ → P g := by
  rw [nearZero_def, eventually_comap, Metric.eventually_nhds_iff]
  simp only [dist_zero_right, Prod.norm_def, max_lt_iff]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun g ha ht hy ↦
      @h ((g.breakParam, g.nodeParam), g.y) ⟨⟨ha, ht⟩, hy⟩ g rfl⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun p hp g hg ↦ by subst hg; exact h g hp.1.1 hp.1.2 hp.2⟩⟩

/-- The gluing parameter `0` is small. -/
theorem pure_le_nearZero : pure 0 ≤ nearZero x := by
  rw [nearZero_def, ← tendsto_iff_comap, tendsto_pure_left]
  intro s hs
  rw [breakParam_zero, nodeParam_zero, y_zero]
  exact mem_of_mem_nhds hs

instance : (nearZero x).NeBot :=
  neBot_of_le (pure_le_nearZero x)

/-- Along small gluing parameters, the break parameters, node parameters and special point
positions tend to `0`. -/
theorem tendsto_nearZero :
    Tendsto (fun g : x.GluingParam ↦ ((g.breakParam, g.nodeParam), g.y)) (nearZero x) (𝓝 0) :=
  tendsto_comap

/-- Along small gluing parameters, the break parameters tend to `0`. -/
theorem tendsto_breakParam_nearZero :
    Tendsto (fun g : x.GluingParam ↦ g.breakParam) (nearZero x) (𝓝 0) :=
  (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp (tendsto_nearZero x)

/-- Along small gluing parameters, the node parameters tend to `0`. -/
theorem tendsto_nodeParam_nearZero :
    Tendsto (fun g : x.GluingParam ↦ g.nodeParam) (nearZero x) (𝓝 0) :=
  (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp (tendsto_nearZero x)

/-- Along small gluing parameters, the positions of the special points tend to `0`. -/
theorem tendsto_y_nearZero :
    Tendsto (fun g : x.GluingParam ↦ g.y) (nearZero x) (𝓝 0) :=
  continuous_snd.continuousAt.tendsto.comp (tendsto_nearZero x)

end NearZero

open scoped Classical in
/-- **The face coordinates of a flow line at all vertices**: `c i v` at a vertex of
`faceVertices x i`, and `0` elsewhere. These are the barycentric weights by which
`SimplexFlowLine.moveOff` moves the flow line. -/
def faceCoord (i : Fin (x.domain.length + 1)) (v : Fin (n + 1)) : ℝ :=
  if hv : v ∈ x.faceVertices i then g.c i ⟨v, hv⟩ else 0

theorem faceCoord_of_mem {i : Fin (x.domain.length + 1)} {v : Fin (n + 1)}
    (hv : v ∈ x.faceVertices i) : g.faceCoord i v = g.c i ⟨v, hv⟩ := by
  classical
  simp [faceCoord, hv]

theorem faceCoord_of_notMem {i : Fin (x.domain.length + 1)} {v : Fin (n + 1)}
    (hv : v ∉ x.faceVertices i) : g.faceCoord i v = 0 := by
  classical
  simp [faceCoord, hv]

theorem faceCoord_nonneg (i : Fin (x.domain.length + 1)) : 0 ≤ g.faceCoord i := fun v ↦ by
  by_cases hv : v ∈ x.faceVertices i
  · rw [g.faceCoord_of_mem hv]
    exact g.c_nonneg i _
  · rw [g.faceCoord_of_notMem hv]
    exact le_rfl

/-- The face coordinates vanish at the vertices that the stratum does not keep, so the moved
flow lines stay in the face of the simplex spanned by `𝔰.vertices`. -/
theorem faceCoord_of_notMem_vertices {i : Fin (x.domain.length + 1)} {v : Fin (n + 1)}
    (hv : v ∉ 𝔰.vertices) : g.faceCoord i v = 0 :=
  g.faceCoord_of_notMem fun h ↦ hv (mem_faceVertices_iff.1 h).1

@[simp]
theorem faceCoord_zero (i : Fin (x.domain.length + 1)) : (0 : x.GluingParam).faceCoord i = 0 := by
  ext v
  by_cases hv : v ∈ x.faceVertices i
  · rw [faceCoord_of_mem _ hv, c_zero, Pi.zero_apply, Pi.zero_apply]
  · rw [faceCoord_of_notMem _ hv, Pi.zero_apply]

/-! ### The glued domain -/

/-- **The domain with its special points moved** to the positions `y` of the gluing parameter:
the deformation `TrajectoryDomain.stratumDeform` of `x.domain` along its stratum.

Its body is exposed, so that other files see that it has the nodes of `x.domain`. -/
@[expose]
def deformDomain : TrajectoryDomain :=
  x.domain.stratumDeform g.y
    (TrajectoryDomain.mem_stratumParams_of_mem_stratumSlice g.y_mem_stratumSlice)
    (TrajectoryDomain.eq_zero_of_mem_stratumSlice g.y_mem_stratumSlice)

theorem deformDomain_def : g.deformDomain =
    x.domain.stratumDeform g.y
      (TrajectoryDomain.mem_stratumParams_of_mem_stratumSlice g.y_mem_stratumSlice)
      (TrajectoryDomain.eq_zero_of_mem_stratumSlice g.y_mem_stratumSlice) :=
  (rfl)

/-- The moved domain has as many cylinders as `x.domain`. -/
theorem length_deformDomain : g.deformDomain.length = x.domain.length :=
  TrajectoryDomain.length_stratumDeform _ _

/-- **The moved domain has the cylinders of `x.domain`**: its `i`-th cylinder is the `i`-th
cylinder of `x.domain`. -/
@[simp]
theorem cylinders_deformDomain (i : Fin (g.deformDomain.length + 1)) :
    g.deformDomain.cylinders i =
      x.domain.cylinders (Fin.cast (congrArg (· + 1) g.length_deformDomain) i) :=
  TrajectoryDomain.cylinders_stratumDeform _ _ i

/-- The point `0` of each cylinder of `x.domain` is a special point of the moved domain. -/
theorem coe_zero_mem_specialPoints_deformDomain_cylinders (i : Fin (x.domain.length + 1)) :
    ((0 : ℂ) : OnePoint ℂ) ∈ g.deformDomain.marking.specialPoints (x.domain.cylinders i) := by
  have h := g.deformDomain.zero_mem_specialPoints_cylinders
    (Fin.cast (congrArg (· + 1) g.length_deformDomain.symm) i)
  rwa [cylinders_deformDomain, Fin.cast_cast, Fin.cast_eq_self] at h

open scoped OnePoint in
/-- The point `∞` of each cylinder of `x.domain` is a special point of the moved domain. -/
theorem infty_mem_specialPoints_deformDomain_cylinders (i : Fin (x.domain.length + 1)) :
    ∞ ∈ g.deformDomain.marking.specialPoints (x.domain.cylinders i) := by
  have h := g.deformDomain.infty_mem_specialPoints_cylinders
    (Fin.cast (congrArg (· + 1) g.length_deformDomain.symm) i)
  rwa [cylinders_deformDomain, Fin.cast_cast, Fin.cast_eq_self] at h

/-- **The break parameters of the moved domain**, `breakParam` read on its breaks. -/
def glueBreakParam (j : Fin g.deformDomain.length) : ℝ :=
  g.breakParam (Fin.cast g.length_deformDomain j)

theorem glueBreakParam_def (j : Fin g.deformDomain.length) :
    g.glueBreakParam j = g.breakParam (Fin.cast g.length_deformDomain j) :=
  (rfl)

theorem glueBreakParam_nonneg : 0 ≤ g.glueBreakParam := fun _ ↦ g.breakParam_nonneg _

/-- **The moved domain has the break nodes of `x.domain`**: its node between the cylinders `j`
and `j + 1` is the node of `x.domain` between the cylinders of the same indices. -/
@[simp]
theorem breakNode_deformDomain (j : Fin g.deformDomain.length) :
    g.deformDomain.breakNode j = x.domain.breakNode (Fin.cast g.length_deformDomain j) :=
  TrajectoryDomain.breakNode_stratumDeform _ _ j

/-- **The gluing parameters of the moved domain are those of `x.domain`**: the parameter
`TrajectoryDomain.glueParam` of the moved domain at the break parameters `glueBreakParam` is that
of `x.domain` at the break parameters `breakParam`, for any node parameters `t`. In particular,
with `t = nodeParam`, the glued domain `glueDomain` is glued at the parameters
`x.domain.glueParam g.breakParam g.nodeParam`. -/
theorem glueParam_deformDomain (t : x.domain.Flag → ℂ) :
    g.deformDomain.glueParam g.glueBreakParam t = x.domain.glueParam g.breakParam t := by
  have h := x.domain.glueParam_stratumDeform
    (TrajectoryDomain.mem_stratumParams_of_mem_stratumSlice g.y_mem_stratumSlice)
    (TrajectoryDomain.eq_zero_of_mem_stratumSlice g.y_mem_stratumSlice) g.breakParam t
  simp only [Function.comp_def, TrajectoryDomain.stratumDeformFlagEquiv_apply] at h
  rw [show g.glueBreakParam = fun j ↦ g.breakParam (Fin.cast g.length_deformDomain j) from
    funext g.glueBreakParam_def]
  exact h

/-- **The glued domain of a gluing parameter**: the domain of `x` with its special points moved
to the positions `y` (`deformDomain`), glued by `TrajectoryDomain.glue` at the break parameters
`breakParam`, which keep the breaks at the cut pairs, and the node parameters `nodeParam`, for
radii `hr` that fit the necks.

Its body is exposed, so that other files see its components and nodes as those of the glued
domain `TrajectoryDomain.glue`. -/
@[expose]
def glueDomain (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r) :
    TrajectoryDomain :=
  g.deformDomain.glue g.glueBreakParam g.nodeParam hr g.glueBreakParam_nonneg

theorem glueDomain_def (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r) :
    g.glueDomain hr =
      g.deformDomain.glue g.glueBreakParam g.nodeParam hr g.glueBreakParam_nonneg :=
  (rfl)

/-- At the parameter `0` no special point moves. -/
@[simp]
theorem deformDomain_zero : (0 : x.GluingParam).deformDomain = x.domain :=
  x.domain.stratumDeform_zero

/-- **The special points of a component of the moved domain** are the moved positions
`TreeCurve.stratumPoint x.domain g.y p` of the special points `p` of that component of
`x.domain`. -/
theorem specialPoints_deformDomain (v : x.domain.V) :
    g.deformDomain.marking.specialPoints v =
      x.domain.stratumPoint g.y '' {p | (x.domain.marking.specialPoint p).1 = v} :=
  StableCurve.TreeCurve.specialPoints_stratumDeform _
    (TrajectoryDomain.mem_stratumParams_of_mem_stratumSlice g.y_mem_stratumSlice) v

/-- At the parameter `0`, each component of the moved domain has the special points that it has
in `x.domain`. Unlike `deformDomain_zero`, this is stated for a component of `x.domain`. -/
@[simp]
theorem specialPoints_deformDomain_zero (v : x.domain.V) :
    (0 : x.GluingParam).deformDomain.marking.specialPoints v =
      x.domain.marking.specialPoints v := by
  rw [specialPoints_deformDomain, y_zero, NodalGluing.Marking.specialPoints_eq_image]
  simp only [StableCurve.TreeCurve.stratumPoint_zero]

@[simp]
theorem glueBreakParam_zero : (0 : x.GluingParam).glueBreakParam = 0 := by
  ext j
  rw [glueBreakParam_def, breakParam_zero, Pi.zero_apply, Pi.zero_apply]

variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
  (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
  ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
    (0 : x.GluingParam).nodeParam) r)

/-- **At the parameter `0` the glued domain is the domain of `x`**: the isomorphism of trees of
spheres `TrajectoryDomain.glueIsoOfEqZero`, which sends the class of each component to that
component, by the identity of the sphere. -/
def glueDomainZeroIso : ((0 : x.GluingParam).glueDomain hr).toTreeCurve.Iso x.domain.toTreeCurve :=
  TrajectoryDomain.glueIsoOfEqZero deformDomain_zero glueBreakParam_zero nodeParam_zero hr _

/-- The isomorphism `glueDomainZeroIso` is the identity on each sphere. -/
@[simp]
theorem snd_glueDomainZeroIso (p : Σ _ : ((0 : x.GluingParam).glueDomain hr).V, OnePoint ℂ) :
    (glueDomainZeroIso hr p).2 = p.2 :=
  TrajectoryDomain.snd_glueIsoOfEqZero _ _ _ _ _ p

/-- The isomorphism `glueDomainZeroIso` sends the point `z` of the class of a component `u` of the
moved domain to the point `z` of the component of `x.domain` that `u` is. -/
theorem glueDomainZeroIso_mk (u : (0 : x.GluingParam).deformDomain.V) (z : OnePoint ℂ) :
    glueDomainZeroIso hr ⟨TrajectoryDomain.glueComponentEquiv hr
      (0 : x.GluingParam).glueBreakParam_nonneg
      ((0 : x.GluingParam).deformDomain.data.contractClass _ u), z⟩ =
      (⟨cast (congrArg (fun D : TrajectoryDomain ↦ D.V) deformDomain_zero) u, z⟩ :
        Σ _ : x.domain.V, OnePoint ℂ) :=
  TrajectoryDomain.glueIsoOfEqZero_mk _ _ _ _ _ u z

/-- The isomorphism `glueDomainZeroIso` sends each branch of a node of the glued domain to the
same branch of the node of `x.domain` that it names. -/
theorem branchEquiv_glueDomainZeroIso (fb : ((0 : x.GluingParam).glueDomain hr).Flag × Bool) :
    (glueDomainZeroIso hr).toIso.branchEquiv fb =
      cast (congrArg (fun D : TrajectoryDomain ↦ D.Flag × Bool) deformDomain_zero)
        ((TrajectoryDomain.glueNodeEquiv hr _ fb.1 : (0 : x.GluingParam).deformDomain.Flag),
          fb.2) :=
  TrajectoryDomain.branchEquiv_glueIsoOfEqZero _ _ _ _ _ fb

/-- The glued domain at the parameter `0` has as many cylinders as `x.domain`. -/
theorem length_glueDomain_zero : ((0 : x.GluingParam).glueDomain hr).length = x.domain.length :=
  TrajectoryDomain.length_eq_of_iso (glueDomainZeroIso hr)

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
