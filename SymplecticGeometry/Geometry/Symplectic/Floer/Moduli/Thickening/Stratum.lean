/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.AtlasIndex
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Generators
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.AttachedSphere

/-!
# Pre-trajectories broken at least as a stratum

Fix reference loops `R` and a class `c` of loops, and let `p` and `q` be capped solutions in
`c` (`Floer.LoopCappedOrbit`) of the vertex Hamiltonians at the vertices `0` and `n` of `σ`. A
stratum `𝔰` of their triple `Floer.trajectoryTriple hω σ p q h` keeps some vertices of
`σ`, `Stratum.vertices`, and cuts the triple at pairs of a vertex `v` and a generator over `v`,
its cut pairs `Stratum.cuts`. Through `Floer.orbitGeneratorsSigmaEquiv`, such a pair is a pair
of a vertex `v` and a capped solution of `σ.vertexH v`. The orbits `PreTrajectory.orbit j` at the
punctures of a pre-trajectory of type `(σ, p.solution, q.solution, β)` are periodic solutions
without cappings; `Floer.sigmaSolution` forgets the capping of a capped solution.

The generators of the triple are capped by classes of cylinders from the reference loop of `c`, so
the cut pairs are compared with the punctures through a capping of the pre-trajectory,
`Floer.PreTrajectory.Capping`: capped solutions at the punctures over its orbits, `q` at the first
and `p` at the last, the capping at the end of each cylinder being the one at its start followed by
the class `Floer.PreTrajectory.cylinderClass` of the cylinder, translated by minus the spherical
classes of the spheres attached to the cylinder
(`Floer.PreTrajectory.Capping.val_vsub_trans_cylinderClass`). A pre-trajectory has at most one
capping (`Floer.PreTrajectory.Capping.instSubsingleton`). A pre-trajectory `x` is broken at least
as `𝔰` when

* every flow line `x.flowLine i` lies in the face of the simplex spanned by `𝔰.vertices`: the
  barycentric coordinates (`simplexCoordsToBary`) of its points vanish at the other vertices;
* `x` has a capping, and each cut pair of `𝔰`, read as above, is its capped solution at some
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

* `Floer.sigmaSolution σ o`: a pair of a vertex `v` of `σ` and a capped solution of
  `σ.vertexH v`, read as `v` with its periodic solution.
* `Floer.PreTrajectory.Capping x`: the cappings of a pre-trajectory by classes of cylinders, at
  most one
  (`Floer.PreTrajectory.Capping.instSubsingleton`).
* `Floer.PreTrajectory.Capping.trans_eq`: a pre-trajectory of class `β` that has a capping
  satisfies `q.snd.trans β = p.snd`. Its cappings telescope along the cylinders
  (`CylinderClass.vsub_trans_chain`) to the class condition of `β`
  (`Floer.PreTrajectory.val_vsub_chain_cylinderClass`).
* `Floer.PreTrajectory.Capping.ofTransEq` and `Floer.PreTrajectory.nonempty_capping_iff`:
  conversely, if `q.snd.trans β = p.snd`, the classes carried from `q` along the cylinders, each
  translated by minus the class of the spheres attached to it, a torus class of the loop at the
  start of the cylinder (`Floer.PreTrajectory.coe_attachedSphereClass_mem_torusClasses`) and so
  of the reference loop, form a capping; so a
  pre-trajectory has a capping exactly when `q.snd.trans β = p.snd`.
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
  pairs of a vertex and a capped solution, are capped solutions of the capping of a
  pre-trajectory broken at least as `𝔰`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open AlgebraicTopology HomotopyGroup TauCeti

namespace SymplecticGeometry.Floer

open SemiSSet

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}

variable (σ) in
/-- The pair of a vertex `v` of `σ` and the periodic solution of a capped solution of
`σ.vertexH v`. It reads a cut pair of a stratum, through `orbitGeneratorsSigmaEquiv`, as a vertex
with a periodic solution, the type of the orbits of a pre-trajectory. -/
noncomputable def sigmaSolution (o : Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c) :
    Σ v : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH v t)) 1 :=
  ⟨o.1, o.2.solution⟩

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- `sigmaSolution` keeps the vertex and takes the periodic solution of the capped solution. -/
@[simp]
theorem sigmaSolution_mk (v : Fin (n + 1)) (o : LoopCappedOrbit R (σ.vertexH v) c) :
    sigmaSolution σ ⟨v, o⟩ = ⟨v, o.solution⟩ :=
  (rfl)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A capped solution whose solution, with its vertex, is `o` is the pair of the vertex `o.1`, the
solution `o.2` and a capping of the loop of `o.2`. -/
theorem exists_eq_mk_of_sigmaSolution_eq
    {o : Σ v : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH v t)) 1}
    {a : Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c} (ha : sigmaSolution σ a = o) :
    ∃ (hc : ZerothHomotopy.mk (periodicSolutionLoop o.2) = c)
      (β₀ : CylinderClass (R.point c) (periodicSolutionLoop o.2)),
      a = ⟨o.1, ⟨⟨o.2, hc⟩, β₀⟩⟩ := by
  obtain ⟨v, ⟨⟨s, hs⟩, β₀⟩⟩ := a
  rw [sigmaSolution_mk] at ha
  subst ha
  exact ⟨hs, β₀, rfl⟩

namespace PreTrajectory

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The loop at the puncture `j` of a pre-trajectory is the loop of the periodic solution of every
capped solution `o` whose solution, with its vertex, is the orbit `x.orbit j` there. -/
theorem loop_eq_periodicSolutionLoop
    {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β' : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    (x : PreTrajectory σ γx γy β') {j : Fin (x.domain.length + 2)}
    {o : Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c}
    (ho : sigmaSolution σ o = x.orbit j) :
    x.loop j = periodicSolutionLoop o.2.solution := by
  obtain ⟨v, o⟩ := o
  rw [loop_def, ← ho, sigmaSolution_mk]

variable (x : PreTrajectory σ p.solution q.solution β)

/-- **A capping of a pre-trajectory by classes of cylinders**, for a pre-trajectory `x` of type
`(σ, p.solution, q.solution, β)`: capped solutions `orbit j` of the class `c` at its punctures,
each with the vertex of its Hamiltonian, such that

* the solution of `orbit j`, with its vertex, is the orbit `x.orbit j` (`sigmaSolution`);
* `orbit 0` is `q` at the vertex `n` and the last one is `p` at the vertex `0`;
* the capping at the end of the cylinder `i` is the one at its start followed by the class
  `x.cylinderClass i` of the cylinder, translated by minus the spherical classes of the spheres
  attached to the cylinder: in `H₂(M; ℤ)` it differs from that concatenation by minus their
  classes, the sign of `PreTrajectory.val_vsub_chain_cylinderClass`.

A pre-trajectory has at most one capping (`Capping.instSubsingleton`): its cappings are carried
along the cylinders from `q`. -/
structure Capping where
  /-- The capped solutions at the punctures, each with the vertex of its Hamiltonian. -/
  orbit : Fin (x.domain.length + 2) → Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c
  sigmaSolution_orbit : ∀ j, sigmaSolution σ (orbit j) = x.orbit j
  orbit_zero : orbit 0 = ⟨Fin.last n, q⟩
  orbit_last : orbit (Fin.last _) = ⟨0, p⟩
  val_vsub_trans_cylinderClass : ∀ i, ((orbit i.succ).2.snd -ᵥ (orbit i.castSucc).2.snd.trans
    ((x.cylinderClass i).cast (x.loop_eq_periodicSolutionLoop (sigmaSolution_orbit i.castSucc))
      (x.loop_eq_periodicSolutionLoop (sigmaSolution_orbit i.succ)))).val =
    -(x.attachedSphereClass i).val

namespace Capping

variable {x}

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Two capped solutions with the same solution and the same vertex, whose cappings differ by the
same class from the concatenation of the cappings of equal capped solutions with the same class
of cylinders `C`, are equal. -/
private theorem eq_of_sigmaSolution_eq {y z : C(AddCircle (1 : ℝ), M)} (C : CylinderClass z y)
    {a a' b b' : Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c} (ha : a = a')
    (hb : sigmaSolution σ b = sigmaSolution σ b') {hz hy hz' hy'}
    {k : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)}
    (e : (b.2.snd -ᵥ a.2.snd.trans (C.cast hz hy)).val = k)
    (e' : (b'.2.snd -ᵥ a'.2.snd.trans (C.cast hz' hy')).val = k) : b = b' := by
  subst ha
  obtain ⟨v, γ, d⟩ := b
  obtain ⟨v', γ', d'⟩ := b'
  rw [sigmaSolution_mk, sigmaSolution_mk, Sigma.mk.inj_iff] at hb
  obtain ⟨rfl, hγ⟩ := hb
  obtain rfl : γ = γ' := Subtype.ext (eq_of_heq hγ)
  obtain rfl : d = d' := CylinderClass.vsub_left_cancel_iff.1 (Subtype.ext (e.trans e'.symm))
  rfl

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The capped solutions of two cappings of the same pre-trajectory agree: both start at `q`, and
the capping at each puncture is carried from the one before. -/
theorem orbit_eq (o o' : x.Capping) : o.orbit = o'.orbit := by
  funext j
  induction j using Fin.induction with
  | zero => rw [o.orbit_zero, o'.orbit_zero]
  | succ i ih =>
    exact eq_of_sigmaSolution_eq _ ih
      ((o.sigmaSolution_orbit _).trans (o'.sigmaSolution_orbit _).symm)
      (o.val_vsub_trans_cylinderClass i) (o'.val_vsub_trans_cylinderClass i)

/-- **A pre-trajectory has at most one capping.** -/
instance instSubsingleton : Subsingleton x.Capping where
  allEq o o' := by
    obtain ⟨f, _, _, _, _⟩ := o
    obtain ⟨f', _, _, _, _⟩ := o'
    obtain rfl : f = f' := orbit_eq ⟨f, ‹_›, ‹_›, ‹_›, ‹_›⟩ ⟨f', ‹_›, ‹_›, ‹_›, ‹_›⟩
    rfl

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The capping of a capped solution equal to `⟨v, o⟩`, read as a class of cylinders to the loop
of the solution of `o`, is the capping of `o`. -/
private theorem cast_snd_eq {v : Fin (n + 1)} {o : LoopCappedOrbit R (σ.vertexH v) c}
    {a : Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c} (ha : a = ⟨v, o⟩)
    (h : periodicSolutionLoop a.2.solution = periodicSolutionLoop o.solution) :
    a.2.snd.cast rfl h = o.snd := by
  subst ha
  exact CylinderClass.cast_rfl _

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- If a family `d` of classes of cylinders from the reference loop of `c` to the loops at the
punctures changes along each cylinder `i` by its class `x.cylinderClass i` and then by minus the
class of the spheres attached to it, then the class at the last puncture is the class at the
puncture `0` followed by `β`: both differ from the latter followed by the classes of the
cylinders by minus the classes of all the attached spheres
(`PreTrajectory.val_vsub_chain_cylinderClass`). -/
private theorem cast_last_eq_trans
    {d : ∀ j : Fin (x.domain.length + 2), CylinderClass (R.point c) (x.loop j)}
    (hstep : ∀ i : Fin (x.domain.length + 1),
      (d i.succ -ᵥ (d i.castSucc).trans (x.cylinderClass i)).val =
        -(x.attachedSphereClass i).val) :
    (d (Fin.last _)).cast rfl x.loop_last = ((d 0).cast rfl x.loop_zero).trans β := by
  refine (CylinderClass.vsub_left_cancel_iff (β := ((d 0).cast rfl x.loop_zero).trans
    ((CylinderClass.chain x.loop x.cylinderClass).cast x.loop_zero x.loop_last))).1
    (Subtype.ext ?_)
  rw [CylinderClass.coe_trans_vsub_trans, x.val_vsub_chain_cylinderClass,
    ← CylinderClass.cast_trans, CylinderClass.coe_cast_vsub_cast, CylinderClass.vsub_trans_chain,
    AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hstep i

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- **A capping of a pre-trajectory forces its class**: if a pre-trajectory `x` of type
`(σ, p.solution, q.solution, β)` has a capping, then the capping of `q` followed by `β` is the
capping of `p`. Along the cylinders, the cappings of the capping differ from `q.snd` followed by
the classes of the cylinders by minus the classes of the attached spheres, and so does `β` from
the concatenation of these classes (`PreTrajectory.val_vsub_chain_cylinderClass`). -/
theorem trans_eq (o : x.Capping) : q.snd.trans β = p.snd := by
  -- the cappings of `o`, read as classes of cylinders to the loops `x.loop j`
  let d (j : Fin (x.domain.length + 2)) : CylinderClass (R.point c) (x.loop j) :=
    (o.orbit j).2.snd.cast rfl (x.loop_eq_periodicSolutionLoop (o.sigmaSolution_orbit j)).symm
  have hstep (i : Fin (x.domain.length + 1)) :
      (d i.succ -ᵥ (d i.castSucc).trans (x.cylinderClass i)).val =
        -(x.attachedSphereClass i).val := by
    rw [← o.val_vsub_trans_cylinderClass i, ← CylinderClass.coe_cast_vsub_cast rfl
      (x.loop_eq_periodicSolutionLoop (o.sigmaSolution_orbit i.succ)).symm]
    simp only [d, CylinderClass.cast_cast, CylinderClass.cast_rfl, CylinderClass.cast_trans rfl
      (x.loop_eq_periodicSolutionLoop (o.sigmaSolution_orbit i.castSucc)).symm]
  have hp : (d (Fin.last _)).cast rfl x.loop_last = p.snd := by
    simp only [d, CylinderClass.cast_cast]
    exact cast_snd_eq o.orbit_last _
  have hq : (d 0).cast rfl x.loop_zero = q.snd := by
    simp only [d, CylinderClass.cast_cast]
    exact cast_snd_eq o.orbit_zero _
  rw [← hp, ← hq]
  exact (cast_last_eq_trans hstep).symm

/-! ### Building the capping from the class condition -/

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Minus the class of the spheres attached to the cylinder `i` is a torus class of every loop `r`
from which there is a class of cylinders to the loop at the start of that cylinder. -/
private theorem neg_coe_attachedSphereClass_mem_torusClasses (i : Fin (x.domain.length + 1))
    {r : C(AddCircle (1 : ℝ), M)} (d : CylinderClass r (x.loop i.castSucc)) :
    -↑(x.attachedSphereClass i) ∈ torusClasses (ZerothHomotopy.mk r) := by
  rw [torusClasses_congr (CylinderClass.nonempty_iff.1 ⟨d⟩)]
  exact neg_mem (x.coe_attachedSphereClass_mem_torusClasses i)

variable (x) in
/-- The classes of cylinders from the reference loop of `c` to the loops at the punctures that
are carried from `q` along the cylinders: `q.snd` at the puncture `0`, and at the end of the
cylinder `i` the class at its start followed by `x.cylinderClass i`, translated by minus the
class of the spheres attached to the cylinder. -/
private noncomputable def caps :
    ∀ j : Fin (x.domain.length + 2), CylinderClass (R.point c) (x.loop j) :=
  Fin.induction (q.snd.cast rfl x.loop_zero.symm) fun i d ↦
    (⟨_, neg_coe_attachedSphereClass_mem_torusClasses i d⟩ :
      torusClasses (ZerothHomotopy.mk (R.point c))) +ᵥ d.trans (x.cylinderClass i)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem caps_zero : caps x 0 = q.snd.cast rfl x.loop_zero.symm :=
  Fin.induction_zero _ _

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem caps_succ (i : Fin (x.domain.length + 1)) :
    caps x i.succ = (⟨_, neg_coe_attachedSphereClass_mem_torusClasses i (caps x i.castSucc)⟩ :
      torusClasses (ZerothHomotopy.mk (R.point c))) +ᵥ
        (caps x i.castSucc).trans (x.cylinderClass i) :=
  Fin.induction_succ _ _ _

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem cast_caps_zero : (caps x 0).cast rfl x.loop_zero = q.snd := by
  rw [caps_zero, CylinderClass.cast_cast]
  exact CylinderClass.cast_rfl _

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem coe_caps_succ_vsub (i : Fin (x.domain.length + 1)) :
    (caps x i.succ -ᵥ (caps x i.castSucc).trans (x.cylinderClass i) :
      torusClasses (ZerothHomotopy.mk (R.point c))).val = -(x.attachedSphereClass i).val := by
  rw [caps_succ, CylinderClass.vadd_vsub]

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- If `q.snd.trans β = p.snd`, the class carried to the last puncture is the capping of `p`
(`cast_last_eq_trans`). -/
private theorem cast_caps_last (h : q.snd.trans β = p.snd) :
    (caps x (Fin.last _)).cast rfl x.loop_last = p.snd := by
  rw [cast_last_eq_trans coe_caps_succ_vsub, cast_caps_zero, h]

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The loop at each puncture lies in `c`: the carried class joins it to the reference loop. -/
private theorem mk_periodicSolutionLoop_orbit (j : Fin (x.domain.length + 2)) :
    ZerothHomotopy.mk (periodicSolutionLoop (x.orbit j).2) = c := by
  rw [← x.loop_def]
  exact (CylinderClass.nonempty_iff.1 ⟨caps x j⟩).symm.trans (R.mk_point c)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A vertex with a periodic solution equal to `⟨v, o.solution⟩`, capped by a class that is the
capping of `o` up to transport, is `⟨v, o⟩`. -/
private theorem sigma_mk_eq_of_cast_eq
    {a : Σ v : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH v t)) 1}
    (ha : ZerothHomotopy.mk (periodicSolutionLoop a.2) = c)
    {d : CylinderClass (R.point c) (periodicSolutionLoop a.2)} {v : Fin (n + 1)}
    {o : LoopCappedOrbit R (σ.vertexH v) c} (hao : a = ⟨v, o.solution⟩) {h}
    (hd : d.cast rfl h = o.snd) :
    (⟨a.1, ⟨a.2, ha⟩, d⟩ : Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c) = ⟨v, o⟩ := by
  subst hao
  rw [CylinderClass.cast_rfl] at hd
  subst hd
  rfl

variable (x) in
/-- **The capping of a pre-trajectory whose class is right**: if the capping of `q` followed by
`β` is the capping of `p`, the pre-trajectory `x` has a capping. At the puncture `j` it caps the
orbit `x.orbit j` by `q.snd` followed by the classes of the first `j` cylinders, translated by
minus the classes of the spheres attached to them. -/
noncomputable def ofTransEq (h : q.snd.trans β = p.snd) : x.Capping where
  orbit j := ⟨(x.orbit j).1, ⟨(x.orbit j).2, mk_periodicSolutionLoop_orbit j⟩,
    (caps x j).cast rfl (x.loop_def j)⟩
  sigmaSolution_orbit j := sigmaSolution_mk _ _
  orbit_zero := sigma_mk_eq_of_cast_eq _ x.orbit_zero (h := (x.loop_def 0).symm.trans x.loop_zero)
    (by rw [CylinderClass.cast_cast]; exact cast_caps_zero)
  orbit_last := sigma_mk_eq_of_cast_eq _ x.orbit_last (h := (x.loop_def _).symm.trans x.loop_last)
    (by rw [CylinderClass.cast_cast]; exact cast_caps_last h)
  val_vsub_trans_cylinderClass i := by
    rw [← coe_caps_succ_vsub i, ← CylinderClass.coe_cast_vsub_cast rfl (x.loop_def i.succ),
      CylinderClass.cast_trans rfl (x.loop_def i.castSucc) (x.loop_def i.succ)]

end Capping

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- **A pre-trajectory has a capping exactly when its class is right**: a pre-trajectory `x` of
type `(σ, p.solution, q.solution, β)` has a capping by classes of cylinders, carrying the capping
of `q` along its cylinders to that of `p`, exactly when the capping of `q` followed by `β` is the
capping of `p`. So the capping condition of `IsBrokenAtLeast` is the condition on the class of
the trajectories of the triple, and with `isBrokenAtLeast_top_iff`, a pre-trajectory is broken
at least as the top stratum exactly when `q.snd.trans β = p.snd`. -/
theorem nonempty_capping_iff : Nonempty x.Capping ↔ q.snd.trans β = p.snd :=
  ⟨fun ⟨o⟩ ↦ o.trans_eq, fun h ↦ ⟨Capping.ofTransEq x h⟩⟩

/-- A pre-trajectory `x` of type `(σ, p.solution, q.solution, β)` is **broken at least as** a
stratum `𝔰` of the triple of `p` and `q` when its flow lines lie in the face of the simplex
spanned by the vertices of `𝔰`, it has a capping `x.Capping` by classes of cylinders, which
carries the cappings from `q` to `p`, and every cut pair of `𝔰`, read through
`orbitGeneratorsSigmaEquiv` as a vertex `v` of `σ` with a capped solution of `σ.vertexH v`, is the
capped solution of the capping at some puncture. The capping is unique
(`Capping.instSubsingleton`), so the last condition is asked of every capping.

It does not ask for the cut pairs at punctures in their order: on different vertices the order
is forced by `antitone_fst_orbit`, on one vertex it is not. -/
structure IsBrokenAtLeast {h} (x : PreTrajectory σ p.solution q.solution β)
    (𝔰 : Stratum (trajectoryTriple hω σ p q h)) : Prop where
  /-- Every point of every flow line has barycentric coordinate `0` at each vertex that `𝔰` does
  not keep. -/
  simplexCoordsToBary_flowLine_eq_zero :
    ∀ i s v, v ∉ 𝔰.vertices → simplexCoordsToBary n (x.flowLine i s) v = 0
  /-- The pre-trajectory has a capping by classes of cylinders from `q` to `p`. -/
  nonempty_capping : Nonempty x.Capping
  /-- Every cut pair of `𝔰`, read as a vertex with a capped solution, is a capped solution of the
  capping of `x`. -/
  image_cuts_subset : ∀ o : x.Capping,
    orbitGeneratorsSigmaEquiv hω σ p q h '' 𝔰.cuts ⊆ Set.range o.orbit

variable {x} {h} {𝔰 𝔰' : Stratum (trajectoryTriple hω σ p q h)}

/-- The capping by classes of cylinders of a pre-trajectory broken at least as a stratum; it is the
only one (`Capping.instSubsingleton`). -/
noncomputable def IsBrokenAtLeast.capping (hx : x.IsBrokenAtLeast 𝔰) : x.Capping :=
  Classical.choice hx.nonempty_capping

/-- A pre-trajectory is broken at least as `𝔰` when its flow lines lie in the face spanned by the
vertices of `𝔰`, and it has a capping by classes of cylinders at which the cut pair at each cut
point of `𝔰` is a capped solution. -/
lemma isBrokenAtLeast_iff :
    x.IsBrokenAtLeast 𝔰 ↔
      (∀ i s v, v ∉ 𝔰.vertices → simplexCoordsToBary n (x.flowLine i s) v = 0) ∧
        ∃ o : x.Capping, ∀ i, ∃ j,
          o.orbit j = orbitGeneratorsSigmaEquiv hω σ p q h (𝔰.cut i) := by
  have (o : x.Capping) : orbitGeneratorsSigmaEquiv hω σ p q h '' 𝔰.cuts ⊆
        Set.range o.orbit ↔
      ∀ i, ∃ j, o.orbit j = orbitGeneratorsSigmaEquiv hω σ p q h (𝔰.cut i) := by
    simp only [Stratum.cuts_def, ← Set.range_comp, Set.range_subset_iff, Set.mem_range,
      Function.comp_apply]
  refine ⟨fun hx ↦ ⟨hx.simplexCoordsToBary_flowLine_eq_zero, hx.capping,
    (this _).1 (hx.image_cuts_subset _)⟩, fun ⟨hf, o, hc⟩ ↦ ⟨hf, ⟨o⟩, fun o' ↦ ?_⟩⟩
  rw [Subsingleton.elim o' o]
  exact (this o).2 hc

/-- A pre-trajectory broken at least as `𝔰` has each cut pair of `𝔰` as a capped solution of its
capping. -/
lemma IsBrokenAtLeast.exists_orbit_eq (hx : x.IsBrokenAtLeast 𝔰) (o : x.Capping)
    {a : Σ v : Fin ((trajectoryTriple hω σ p q h).n + 1),
      (orbitGenerators hω R c).P (vertex (trajectoryTriple hω σ p q h).σ v)}
    (hmem : a ∈ 𝔰.cuts) :
    ∃ j, o.orbit j = orbitGeneratorsSigmaEquiv hω σ p q h a :=
  hx.image_cuts_subset o ⟨a, hmem, rfl⟩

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

/-- A pre-trajectory is broken at least as the top stratum exactly when it has a capping: the
top stratum keeps every vertex, and its cut pairs are `p` at the first vertex, the capped solution
of a capping at the last puncture, and `q` at the last vertex, its capped solution at the
puncture `0`. -/
theorem isBrokenAtLeast_top_iff :
    x.IsBrokenAtLeast (Stratum.top (trajectoryTriple hω σ p q h)) ↔ Nonempty x.Capping :=
  ⟨IsBrokenAtLeast.nonempty_capping, fun hc ↦
    { simplexCoordsToBary_flowLine_eq_zero _ _ _ hv :=
        (hv (by rw [Stratum.vertices_top]; trivial)).elim
      nonempty_capping := hc
      image_cuts_subset o := by
        rw [Stratum.cuts_top, Set.image_pair, Set.pair_subset_iff, orbitGeneratorsSigmaEquiv_mk_p,
          orbitGeneratorsSigmaEquiv_mk_q]
        exact ⟨⟨Fin.last _, o.orbit_last⟩, ⟨0, o.orbit_zero⟩⟩ }⟩

/-- Going up in the order on strata keeps a pre-trajectory broken at least as the stratum: a
larger stratum keeps more vertices and has fewer cut pairs. -/
theorem IsBrokenAtLeast.mono (hx : x.IsBrokenAtLeast 𝔰) (h𝔰 : 𝔰 ≤ 𝔰') : x.IsBrokenAtLeast 𝔰' where
  simplexCoordsToBary_flowLine_eq_zero i s v hv :=
    hx.simplexCoordsToBary_flowLine_eq_zero i s v fun h ↦ hv (Stratum.vertices_subset_of_le h𝔰 h)
  nonempty_capping := hx.nonempty_capping
  image_cuts_subset o :=
    (Set.image_mono (Stratum.cuts_subset_of_le h𝔰)).trans (hx.image_cuts_subset o)

/-- A pre-trajectory broken at least as `𝔰` has as a capped solution of its capping the first end of
the place of each index of `Stratum.atlasIndex Abar 𝔰`, its first vertex with the generator there,
read as a vertex with a capped solution. -/
theorem IsBrokenAtLeast.exists_orbit_eq_place_start
    {Abar : Triple (orbitGenerators hω R c) → Type*}
    (hx : x.IsBrokenAtLeast 𝔰) (o : x.Capping) (a : Stratum.atlasIndex Abar 𝔰) :
    ∃ j, o.orbit j = orbitGeneratorsSigmaEquiv hω σ p q h ⟨a.place.e 0, a.place.p⟩ :=
  hx.exists_orbit_eq o (Stratum.sigma_mk_mem_cuts_of_mem_placesAbove a.place_mem_placesAbove)

/-- A pre-trajectory broken at least as `𝔰` has as a capped solution of its capping the last end of
the place of each index of `Stratum.atlasIndex Abar 𝔰`, its last vertex with the generator there,
read as a vertex with a capped solution. -/
theorem IsBrokenAtLeast.exists_orbit_eq_place_stop
    {Abar : Triple (orbitGenerators hω R c) → Type*}
    (hx : x.IsBrokenAtLeast 𝔰) (o : x.Capping) (a : Stratum.atlasIndex Abar 𝔰) :
    ∃ j, o.orbit j =
      orbitGeneratorsSigmaEquiv hω σ p q h ⟨a.place.e (Fin.last _), a.place.q⟩ :=
  hx.exists_orbit_eq o
    (Stratum.sigma_mk_last_mem_cuts_of_mem_placesAbove a.place_mem_placesAbove)

end PreTrajectory

end SymplecticGeometry.Floer

end
