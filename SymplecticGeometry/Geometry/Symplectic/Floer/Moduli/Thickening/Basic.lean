/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Basic
public import SymplecticGeometry.Analysis.Convex.OrderedSimplex
public import SymplecticGeometry.CategoryTheory.Groupoid.InducedWide
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Operator
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Perturbation
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Stratum
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Transverse
public import TauCeti.CategoryTheory.Functor.LiftFaithful
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.CategoryTheory.Conj
import SymplecticGeometry.CategoryTheory.Endomorphism
import SymplecticGeometry.CategoryTheory.InducedCategory
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreIso

/-!
# Thickened Floer trajectories

Let `p` and `q` be capped solutions in a class `c` of loops (`Floer.LoopCappedOrbit`) of the
vertex Hamiltonians at the vertices `0` and `n` of `σ`, and `β` a class of cylinders from the
periodic solution of `q` to that of `p`. A thickened trajectory of type `(σ, p, q, β)`
([Pardon2016], Definition 10.3.2) over a stratum `𝔰` of the triple
`Floer.trajectoryTriple hω σ p q h`, for a finite set `A` of indices `α` of
`Stratum.atlasIndex Abar 𝔰` with `Abar t = Floer.ThickeningDatum ω t.n`, is a pre-trajectory
(`Floer.PreTrajectory`) of type `(σ, p.solution, q.solution, β)` broken at least as `𝔰`
(`Floer.PreTrajectory.IsBrokenAtLeast`), with its capping by classes of
cylinders (`Floer.PreTrajectory.Capping`), together with, for each `α ∈ A`:

* punctures `start α < stop α` at which the capped solutions of the capping are the two ends of the
  place of `α`; the part of the domain between them is the segment of `α`
  (`Floer.TrajectoryDomain.segment`);
* a marking `marking α` of the segment by `Fin 2 ⊕ Fin r`, `r` the number of extra marks of the
  datum of `α`, whose labels `inl` are the two marks of the segment;
* transversality of the map `(u, t, ℓ)` on the segment, read through the face of `σ` of the place
  of `α` (`Floer.PreTrajectory.faceMap`, by `simplexFaceRetract`), to the divisor of the datum,
  which it meets exactly at the marks `inr k`, and the closure of whose image misses the
  essential boundary of the datum;
* a vector `e α` of the obstruction space, a point `b α` of the base of the chart of the datum and
  an isomorphism `φ α` of the marked segment onto the fibre over `b α` that keeps the label of
  every mark (`perm_φ_eq_one`);

such that the map solves, on each cylinder, the Floer equation and, on each sphere, the
pseudoholomorphic equation, each perturbed by the sum over `α` of the terms
`Floer.ThickeningDatum.cylinderPerturbation` and `Floer.ThickeningDatum.spherePerturbation`, which
vanish off the segment of `α`.

## Main definitions and results

* `Floer.TrajectoryDomain.faceMap D u s e`: the triple of a map `u`, the circle coordinate of
  the domain and a simplex coordinate `s` read in the face `e` by `simplexFaceRetract e`.
* `Floer.PreTrajectory.faceMap x e`: the map `(u, t, ℓ)` of a pre-trajectory, its simplex
  coordinate read in the face `e`, the value of `Floer.TrajectoryDomain.faceMap` at its map and
  simplex coordinate (`Floer.PreTrajectory.domain_faceMap`); an isomorphism of pre-trajectories
  intertwines it (`Floer.PreTrajectory.Iso.faceMap_puncturedHomeomorph`).
* `Floer.ThickenedTrajectory σ p q β h 𝔰 I`: the thickened trajectories, equal when their
  pre-trajectories, punctures, markings and vectors are (`Floer.ThickenedTrajectory.ext`).
* `Floer.ThickenedTrajectory.markedSegment x α`: the segment of `α` with the marks of
  `marking α`, a tree curve with marks `Fin 2 ⊕ Fin r`; forgetting the extra marks gives the
  segment back (`Floer.ThickenedTrajectory.reindex_inl_markedSegment`).
* `Floer.ThickenedTrajectory.eventually_forall_cylinderPerturbation_eq_zero_atTop` and `_atBot`:
  near each end of a cylinder, the perturbation terms of all data vanish.
* `Floer.ThickenedTrajectory.equivTrajectoryOfEqEmpty`: for no data, the thickened trajectories
  are the Floer trajectories (`Floer.Trajectory`) broken at least as `𝔰`.
* `Floer.ThickenedTrajectory.Iso x y`: the isomorphisms of thickened trajectories, the arrows of
  a groupoid (`CategoryTheory.InducedWideGroupoid.groupoid`): the wide subgroupoid
  `Floer.ThickenedTrajectory.isoSubgroupoid` of the groupoid of pre-trajectories of the
  isomorphisms that keep the thickening data (`Floer.ThickenedTrajectory.KeepsThickening`): those
  that keep `start`, `stop` and `e`, and carry each extra mark to the extra mark of the same label.
* `Floer.ThickenedTrajectory.keepPreTrajectoryFunctor hG`: the functor, from a category `C` with
  a functor `Φ` to thickened trajectories, of a map `G` from `C` to thickened trajectories that
  keeps the pre-trajectory of `Φ` (`Floer.ThickenedTrajectory.KeepsPreTrajectory`): it sends an
  arrow `f` to the arrow with the isomorphism of pre-trajectories of `Φ.map f`, and its functor
  laws are those of `Φ`. When `G` also reflects arrows
  (`Floer.ThickenedTrajectory.KeepsPreTrajectory.ReflectsArrows`) and `Φ` is fully faithful, so is
  this functor (`Floer.ThickenedTrajectory.KeepsPreTrajectory.ReflectsArrows.fullyFaithful`). As
  `SymplecticGeometry.StableMap.ThickenedMap.keepCurveFunctor`, it is Tau Ceti's
  `CategoryTheory.Functor.liftOfFaithful` along the faithful functor to pre-trajectories.
* `Floer.ThickenedTrajectory.toPreTrajectoryAut x`: the injective homomorphism from the
  automorphisms of a thickened trajectory to those of its pre-trajectory.
* `Floer.ThickenedTrajectory.Iso.markingIso e α` and `Floer.ThickenedTrajectory.Iso.markedSegmentIso
  e α`: the restriction of an isomorphism to the segment of `α`, as an isomorphism of the curves
  marked by `marking α` and as an isomorphism of the marked segments; forgetting the extra marks
  gives the restriction of the isomorphism of domains
  (`Floer.ThickenedTrajectory.Iso.toIso_reindex_inl_markedSegmentIso`). On a component of the
  segment it acts as the isomorphism of domains (`Floer.ThickenedTrajectory.Iso.markingIso_mk`),
  and its real differential there is that of the isomorphism of domains
  (`Floer.ThickenedTrajectory.Iso.mfderiv_markingIso_mk`, by
  `TauCeti.NodalGluing.Iso.realMFDeriv_mk`); the isomorphism of domains carries the segment of
  `α` to the segment of `α`
  (`Floer.ThickenedTrajectory.Iso.vertexEquiv_mem_segmentSet_iff`).
* `Floer.ThickenedTrajectory.Iso.sigma_mk_b_trans_φ` and `Floer.ThickenedTrajectory.Iso.b_eq`: an
  isomorphism keeps `b α` and `φ α`, which it therefore does not record.
* `Floer.ThickenedTrajectory.IsStable x`: stability, the finiteness of the group of automorphisms;
  it is invariant under isomorphism (`Floer.ThickenedTrajectory.isStable_iff_of_hom`), and for no
  data it is the stability of the Floer trajectory
  (`Floer.ThickenedTrajectory.isStable_iff_of_eq_empty`), since the isomorphisms are then those of
  the Floer trajectories (`Floer.ThickenedTrajectory.homEquivOfEqEmpty`).
* `Floer.thickenedModuli σ p q β h 𝔰 A`: the thickened space, the isomorphism classes of stable
  thickened trajectories, an abbreviation for `CategoryTheory.ObjectProperty.IsoClasses`, whose
  API (`mk`, `ind`, `lift`, `mk_eq_mk_iff`) it uses.
* `Floer.thickenedModuli.equivOfEqEmpty`: for no data, the thickened space is in bijection, by
  `Floer.thickenedModuli.toTrajectoryModuli`, with the classes in `Floer.trajectoryModuli` of the
  stable trajectories broken at least as `𝔰`.

## Implementation notes

Each datum keeps its own marks, label by label: two data have two markings, whose extra marks may
coincide, as in [Pardon2016], Definition 10.3.2, and as for `StableMap.ThickenedMap`. A single
marking by the labels of all data together would force the marks of different data apart, and
the footprint of `{α, β}` would then not be the intersection of those of `α` and `β`. Unlike
`StableMap.ThickenedMap`, whose isomorphisms `φ α` may permute the extra marks, here `φ α` keeps
every label (`perm_φ_eq_one`): then `b α` and `φ α` are determined by the marked segment, and the
group `Γ_I = ∏ α, Equiv.Perm (Fin r)` acts on thickened trajectories only by relabelling the
marks, not through their isomorphisms.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

open SemiSSet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-! ### The map of a pre-trajectory read through a face -/

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-- The triple of a map `u` and a simplex coordinate `s` on the punctured domain of `D`, read
through the face `e` of the `n`-simplex: at `z` it is `u z`, the circle coordinate `t` of
`TrajectoryDomain.cylinderCoord` at `z`, and `s z` read in the coordinates of the face by
`simplexFaceRetract e`, a map from the punctured domain to `X × S¹ × ℝᵏ`. For the map and the
simplex coordinate of a pre-trajectory it is `PreTrajectory.faceMap`
(`PreTrajectory.domain_faceMap`). -/
def faceMap {X : Type*} {k : ℕ} (u : D.punctured → X) (s : D.punctured → Fin n → ℝ)
    (e : Fin (k + 1) → Fin (n + 1)) (z : D.punctured) : X × AddCircle (1 : ℝ) × (Fin k → ℝ) :=
  (u z, (D.cylinderCoord z).2, simplexFaceRetract e (s z))

theorem faceMap_def {X : Type*} {k : ℕ} (u : D.punctured → X) (s : D.punctured → Fin n → ℝ)
    (e : Fin (k + 1) → Fin (n + 1)) (z : D.punctured) :
    D.faceMap u s e z = (u z, (D.cylinderCoord z).2, simplexFaceRetract e (s z)) :=
  (rfl)

@[simp]
theorem fst_faceMap {X : Type*} {k : ℕ} (u : D.punctured → X) (s : D.punctured → Fin n → ℝ)
    (e : Fin (k + 1) → Fin (n + 1)) (z : D.punctured) : (D.faceMap u s e z).1 = u z :=
  (rfl)

@[simp]
theorem fst_snd_faceMap {X : Type*} {k : ℕ} (u : D.punctured → X) (s : D.punctured → Fin n → ℝ)
    (e : Fin (k + 1) → Fin (n + 1)) (z : D.punctured) :
    (D.faceMap u s e z).2.1 = (D.cylinderCoord z).2 :=
  (rfl)

@[simp]
theorem snd_snd_faceMap {X : Type*} {k : ℕ} (u : D.punctured → X) (s : D.punctured → Fin n → ℝ)
    (e : Fin (k + 1) → Fin (n + 1)) (z : D.punctured) :
    (D.faceMap u s e z).2.2 = simplexFaceRetract e (s z) :=
  (rfl)

/-- The value of `TrajectoryDomain.faceMap` at the point of the cylinder `i` with coordinates
`y`: its circle coordinate there is `y.2` (`TrajectoryDomain.cylinderCoord_cylinderPoint`). -/
theorem faceMap_cylinderPoint {X : Type*} {k : ℕ} (u : D.punctured → X)
    (s : D.punctured → Fin n → ℝ) (e : Fin (k + 1) → Fin (n + 1)) (i : Fin (D.length + 1))
    (y : ℝ × ℝ) :
    D.faceMap u s e (D.cylinderPoint i y) =
      (u (D.cylinderPoint i y), (y.2 : AddCircle (1 : ℝ)),
        simplexFaceRetract e (s (D.cylinderPoint i y))) := by
  rw [faceMap_def, cylinderCoord_cylinderPoint]

/-- The value of `TrajectoryDomain.faceMap` at the point `z` of a component `v` that is not a
cylinder: its circle coordinate there is that of the point of attachment of `v`
(`TrajectoryDomain.cylinderCoord_spherePoint`). -/
theorem faceMap_spherePoint {X : Type*} {k : ℕ} (u : D.punctured → X)
    (s : D.punctured → Fin n → ℝ) (e : Fin (k + 1) → Fin (n + 1)) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.faceMap u s e (D.spherePoint hv z) =
      (u (D.spherePoint hv z), (OnePoint.cylinderCoord (D.attachmentPoint v)).2,
        simplexFaceRetract e (s (D.spherePoint hv z))) := by
  rw [faceMap_def, cylinderCoord_spherePoint]

end TrajectoryDomain

namespace PreTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : PreTrajectory σ γx γy β)

/-- The map `(u, t, ℓ)` of a pre-trajectory (`PreTrajectory.map`), with its simplex coordinate
read in the coordinates of the face `e` of the `n`-simplex by `simplexFaceRetract e`, a map from
the punctured domain to `M × S¹ × ℝᵏ`: the map `TrajectoryDomain.faceMap` of the map `u` and the
simplex coordinate of the pre-trajectory. On the points whose simplex coordinate lies in the
face, this is the inverse of the face map (`simplexFaceRetract_simplexCoordsRestrict`). -/
@[expose] def faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    M × AddCircle (1 : ℝ) × (Fin k → ℝ) :=
  x.domain.faceMap x.u (x.domain.simplexCoord x.flowLine) e z

/-- The map `TrajectoryDomain.faceMap` of the map `u` and the simplex coordinate of a
pre-trajectory is its map read through a face. -/
@[simp]
theorem domain_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) :
    x.domain.faceMap x.u (x.domain.simplexCoord x.flowLine) e = x.faceMap e :=
  (rfl)

theorem faceMap_def {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    x.faceMap e z =
      (x.u z, (x.domain.cylinderCoord z).2,
        simplexFaceRetract e (x.domain.simplexCoord x.flowLine z)) := by
  rw [← domain_faceMap, TrajectoryDomain.faceMap_def]

/-- The map read through a face is the map `w` of the pre-trajectory (`PreTrajectory.map`) with
its simplex coordinate read in the face `e` by `simplexFaceRetract e`. -/
theorem faceMap_eq_map {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    x.faceMap e z = ((x.map z).1, (x.map z).2.1, simplexFaceRetract e (x.map z).2.2) := by
  simp [faceMap_def]

/-- **The map read through a face is smooth on a sphere**: on a component `v` of the domain that
is not a cylinder, the map of a pre-trajectory read through a face `e` is smooth, since there it
is the map of the sphere together with constant coordinates
(`TrajectoryDomain.faceMap_spherePoint`, `TrajectoryDomain.simplexCoord_spherePoint`). -/
theorem contMDiff_faceMap_spherePoint {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders) :
    ContMDiff 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin k → ℝ))) (⊤ : ℕ∞)
      (fun z ↦ x.faceMap e (x.domain.spherePoint hv z)) := by
  simp only [← domain_faceMap, TrajectoryDomain.faceMap_spherePoint,
    TrajectoryDomain.simplexCoord_spherePoint, ← sphereMap_apply]
  exact (x.contMDiff_sphereMap hv).prodMk contMDiff_const

/-- The map of a pre-trajectory read through a face takes the same value at two points where the
map `w` does: it is `w` with its simplex coordinate read in the face. -/
theorem faceMap_eq_of_map_eq {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {z z' : x.domain.punctured}
    (h : x.map z = x.map z') : x.faceMap e z = x.faceMap e z' := by
  rw [faceMap_eq_map, faceMap_eq_map, h]

variable {x} in
/-- An isomorphism of pre-trajectories intertwines their maps read through a face. -/
@[simp]
theorem Iso.faceMap_puncturedHomeomorph {y : PreTrajectory σ γx γy β} (e : x.Iso y) {k : ℕ}
    (e' : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    y.faceMap e' (TrajectoryDomain.puncturedHomeomorph e.domainIso z) = x.faceMap e' z := by
  rw [faceMap_eq_map, faceMap_eq_map, e.map_puncturedHomeomorph]

@[simp]
theorem fst_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    (x.faceMap e z).1 = x.u z :=
  TrajectoryDomain.fst_faceMap _ _ _ _ _

@[simp]
theorem fst_snd_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    (x.faceMap e z).2.1 = (x.domain.cylinderCoord z).2 :=
  TrajectoryDomain.fst_snd_faceMap _ _ _ _ _

@[simp]
theorem snd_snd_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    (x.faceMap e z).2.2 = simplexFaceRetract e (x.domain.simplexCoord x.flowLine z) :=
  TrajectoryDomain.snd_snd_faceMap _ _ _ _ _

/-- The map read through a face is continuous. -/
theorem continuous_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) : Continuous (x.faceMap e) :=
  x.continuous_u.prodMk ((continuous_snd.comp x.domain.continuous_cylinderCoord).prodMk
    ((contDiff_simplexFaceRetract e (k := 0)).continuous.comp
      (x.domain.continuous_simplexCoord x.flowLine)))

end PreTrajectory

/-! ### Thickened trajectories -/

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

/-- **A thickened Floer trajectory** ([Pardon2016], Definition 10.3.2) of type `(σ, p, q, β)` over
a stratum `𝔰` of the triple `trajectoryTriple hω σ p q h`, for a finite set `A` of
indices `α` of `Stratum.atlasIndex Abar 𝔰`, `Abar t = ThickeningDatum ω t.n`, each with its datum
`α.val.2` over the face `α.val.fst.val.e` of `σ`: a pre-trajectory of type
`(σ, p.solution, q.solution, β)` with domain `D`, map `u` and flow lines `ℓ i`, broken at least
as `𝔰`, so that it has a capping by classes of cylinders (`PreTrajectory.Capping`) that carries
`q` at the puncture `0` level by level to `p` at the last one, with, for each `α ∈ A`,

* punctures `start α < stop α` at which the capped solutions of the capping are the last and the
  first end of the place of `α`, read through `orbitGeneratorsSigmaEquiv`; the segment of `α` is
  `D.segment (start α) (stop α) _`;
* a marking `marking α` of the segment by `Fin 2 ⊕ Fin r`, `r` the number of extra marks of the
  datum, whose marks `inl` are the two marks of the segment;
* transversality to the divisor of the datum of the map `(u, t, ℓ)` on each component of the
  segment, read through the face of the place (`PreTrajectory.faceMap`); the points of the
  segment in the punctured domain that it sends into the divisor are exactly the marks `inr k`;
  and the closure of the image of the segment misses the essential boundary of the datum;
* a vector `e α` of the obstruction space, a point `b α` of the base of the chart and an
  isomorphism `φ α` of the segment marked by `marking α` onto the fibre over `b α`, which keeps
  the label of every mark;

such that, for the sums over `α ∈ A` of the perturbation terms of the data on the segments
(`ThickeningDatum.cylinderPerturbation`, `ThickeningDatum.spherePerturbation`), which vanish off
the segment of `α`,

* on the cylinder `i`, at the point `z = (s, t)`, with `η` the sum of the terms there,
  `∂ₛu + J (∂ₜu - X_H(u)) + η(∂ₛ) + J η(∂ₜ) = 0` for `J = J_{ℓ i s}` at `u z`: twice the
  antilinear part of `du - X_H ⊗ dt + η` at `∂ₛ` vanishes;
* on a component `v` that is not a cylinder, the Cauchy–Riemann section of `u` for the structure
  of the equation of `Trajectory.isPseudoholomorphic_sphere`, plus the antilinear parts of the
  terms there, vanishes.

The marks of each datum are kept label by label: two data have their own markings, whose extra
marks may coincide, and `φ α` permutes no label.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the thickened
trajectories. -/
structure ThickenedTrajectory (σ : JHSimplex ω n) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c)
    (β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution))
    (h : TrajectoryActionLT σ p q)
    (𝔰 : Stratum (trajectoryTriple hω σ p q h))
    (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)) : Type 1
    extends PreTrajectory σ p.solution q.solution β where
  /-- The pre-trajectory is broken at least as the stratum. -/
  isBrokenAtLeast : toPreTrajectory.IsBrokenAtLeast 𝔰
  /-- The puncture at which the segment of a datum starts. -/
  start (α : A) : Fin (domain.length + 2)
  /-- The puncture at which the segment of a datum stops. -/
  stop (α : A) : Fin (domain.length + 2)
  start_lt_stop (α : A) : start α < stop α
  /-- The capped solution of the capping at the start of the segment of a datum is the last end of
  its place, the generator over its last vertex: the capped solutions run from `q` to `p`. -/
  orbit_start (α : A) : isBrokenAtLeast.capping.orbit (start α) =
    orbitGeneratorsSigmaEquiv hω σ p q h ⟨α.val.place.e (Fin.last _), α.val.place.q⟩
  /-- The capped solution of the capping at the stop of the segment of a datum is the first end of
  its place, the generator over its first vertex. -/
  orbit_stop (α : A) : isBrokenAtLeast.capping.orbit (stop α) =
    orbitGeneratorsSigmaEquiv hω σ p q h ⟨α.val.place.e 0, α.val.place.p⟩
  /-- The marking of the segment of a datum by its two marks and its extra marks. -/
  marking (α : A) :
    Marking (domain.segment (start α) (stop α) (start_lt_stop α)).data (Fin 2 ⊕ Fin α.val.2.r)
  /-- The marks `inl` of the marking of a datum are the marks of its segment. -/
  marking_point_inl (α : A) (l : Fin 2) : (marking α).point (.inl l) =
    (domain.segment (start α) (stop α) (start_lt_stop α)).marking.point l
  /-- On a cylinder of the segment of a datum, the map read through the face of its place is
  transverse to its divisor. -/
  isTransverse_cylinder (α : A) (i : Fin (domain.length + 1))
    (hi : domain.cylinders i ∈ domain.segmentSet (start α) (stop α)) :
    IsTransverse 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor
      fun z ↦ toPreTrajectory.faceMap α.val.fst.val.e (domain.cylinderPoint i z)
  /-- On a sphere of the segment of a datum, the map read through the face of its place is
  transverse to its divisor. -/
  isTransverse_sphere (α : A) (v : domain.V) (hv : v ∉ range domain.cylinders)
    (hvs : v ∈ domain.segmentSet (start α) (stop α)) :
    IsTransverse 𝓘(ℝ, ℂ) I α.val.2.divisor
      fun z ↦ toPreTrajectory.faceMap α.val.fst.val.e (domain.spherePoint hv z)
  /-- The points of the segment of a datum in the punctured domain that the map, read through
  the face of its place, sends into its divisor are exactly its extra marks. -/
  mem_divisor_iff (α : A) (z : domain.punctured)
    (hz : (z : GluedCurve domain.data) ∈ Quotient.mk (gluedRelSetoid domain.data) ''
      range (domain.segmentIncl (start α) (stop α) (start_lt_stop α))) :
    toPreTrajectory.faceMap α.val.fst.val.e z ∈ simplexIncl M _ '' α.val.2.divisor ↔
      ∃ k, (z : GluedCurve domain.data) = Quotient.mk (gluedRelSetoid domain.data)
        (domain.segmentIncl (start α) (stop α) (start_lt_stop α) ((marking α).point (.inr k)))
  /-- The closure of the image of the segment of a datum, read through the face of its place,
  misses its essential boundary. -/
  disjoint_closure_essBoundary (α : A) :
    Disjoint (closure (toPreTrajectory.faceMap α.val.fst.val.e ''
        {z | (z : GluedCurve domain.data) ∈ Quotient.mk (gluedRelSetoid domain.data) ''
          range (domain.segmentIncl (start α) (stop α) (start_lt_stop α))}))
      (simplexIncl M _ '' α.val.2.essBoundary)
  /-- The vector of the obstruction space of each datum. -/
  e (α : A) : α.val.2.E
  /-- The point of the base of the chart of each datum. -/
  b (α : A) : α.val.2.chart.B
  /-- The isomorphism from the segment of a datum, marked by its marking, to the fibre of its
  chart. -/
  φ (α : A) : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (marking α) (α.val.2.chart.fibre (b α)).marking
  /-- The isomorphism of each datum keeps the label of every extra mark. -/
  perm_φ_eq_one (α : A) : (φ α).perm = 1
  /-- **The perturbed Floer equation on the cylinders**: the thickened operator
  `TrajectoryDomain.cylinderOperatorOfTerms` for the perturbation terms of the data vanishes. -/
  cylinderOperatorOfTerms_eq_zero (i : Fin (domain.length + 1)) (z : ℝ × ℝ) :
    domain.cylinderOperatorOfTerms σ u flowLine i z
      (fun α : A ↦ α.val.2.cylinderPerturbation (start_lt_stop α) (marking α) (e α) (φ α) u i z) =
      0
  /-- **The perturbed pseudoholomorphic equation on the spheres**: the thickened operator
  `TrajectoryDomain.sphereOperatorOfTerms` for the perturbation terms of the data vanishes. -/
  sphereOperatorOfTerms_eq_zero (v : domain.V) (hv : v ∉ range domain.cylinders)
    (z : OnePoint ℂ) :
    domain.sphereOperatorOfTerms σ u flowLine hv z
      (fun α : A ↦ α.val.2.spherePerturbation (start_lt_stop α) (marking α) (e α) (φ α) u hv z) =
      0

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-- **Equality of thickened trajectories**: two thickened trajectories are equal when they have
the same pre-trajectory, punctures, markings and vectors. The punctures and the markings have
types that depend on the other fields, so these are heterogeneous equalities. The points `b α`
and the isomorphisms `φ α` need no hypothesis: since `φ α` keeps every label (`perm_φ_eq_one`),
the marking fixes them (`CurveChart.sigma_mk_eq_of_perm_eq`). -/
@[ext]
theorem ext {x y : ThickenedTrajectory σ p q β h 𝔰 A}
    (hpre : x.toPreTrajectory = y.toPreTrajectory) (hstart : x.start ≍ y.start)
    (hstop : x.stop ≍ y.stop) (hmarking : x.marking ≍ y.marking) (he : x.e = y.e) : x = y := by
  have hx := x.perm_φ_eq_one
  have hy := y.perm_φ_eq_one
  revert hx hy
  obtain ⟨⟩ := x
  obtain ⟨⟩ := y
  cases hpre; cases hstart; cases hstop; cases hmarking; cases he
  intro hx hy
  have hs := fun α ↦ CurveChart.sigma_mk_eq_of_perm_eq α.val.2.permEquiv.toMonoidHom
    α.val.2.permEquiv.injective α.val.2.perm_fibreIso ((hx α).trans (hy α).symm)
  congr
  · exact funext fun α ↦ congrArg Sigma.fst (hs α)
  · exact Function.hfunext rfl fun α _ hα ↦ by cases hα; exact (Sigma.mk.inj_iff.mp (hs α)).2
  all_goals exact proof_irrel_heq _ _

/-! #### The marked segments -/

/-- **The marked segment** of a datum `α`: the segment of `α` with the marks of `marking α`,
its two marks and the extra marks of `α`, a tree curve with marks `Fin 2 ⊕ Fin r`. It is reducible
so that its components and its glued curve are seen to be those of the segment. -/
abbrev markedSegment (α : A) : StableCurve.TreeCurve (Fin 2 ⊕ Fin α.val.2.r) :=
  (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).toTreeCurve.withMarking
    (x.marking α)

/-- The marks of the marked segment of a datum are the marks of its marking. -/
theorem marking_markedSegment (α : A) : (x.markedSegment α).marking = x.marking α :=
  (rfl)

/-- **The marked segment of a datum has the flag points of the domain**: the flag point on a
component `u` of the segment toward another component `v` is the flag point on `u` toward `v` in
the domain (`StableCurve.TreeCurve.flagPointToward_restrict`). -/
theorem flagPointToward_markedSegment (α : A)
    (u v : x.domain.segmentSet (x.start α) (x.stop α)) :
    (x.markedSegment α).flagPointToward u v = x.domain.flagPointToward u v :=
  StableCurve.TreeCurve.flagPointToward_restrict (C := x.domain.toTreeCurve)
    (x.domain.isConvex_segmentSet (x.start_lt_stop α))
    ⟨_, x.domain.cylinders_castPred_mem_segmentSet (x.start_lt_stop α)⟩ (x.marking α) u v

/-- Forgetting the extra marks of the marking of a datum gives the marking of its segment. -/
@[simp]
theorem marking_reindex_inl (α : A) :
    (x.marking α).reindex .inl =
      (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).marking :=
  Marking.reindex_eq_iff.2 (x.marking_point_inl α)

/-- **Forgetting the extra marks** of the marked segment of a datum, without contracting, gives
back its segment. -/
@[simp]
theorem reindex_inl_markedSegment (α : A) :
    (x.markedSegment α).reindex .inl =
      (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).toTreeCurve :=
  StableCurve.TreeCurve.reindex_withMarking_of_point_eq _ (x.marking_point_inl α)

/-! #### The perturbation terms near the ends of a cylinder -/

/-- **The perturbation terms of all data vanish near the end `s → +∞` of a cylinder**: for `s`
large, the term of every datum `α` on the cylinder `i` is zero at `(s, t)`, for every `t`, every
vector and every map (`ThickeningDatum.eventually_cylinderPerturbation_eq_zero_atTop`), since
there are finitely many data. -/
theorem eventually_forall_cylinderPerturbation_eq_zero_atTop (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in Filter.atTop, ∀ (α : A) t (e : α.val.2.E) (u : x.domain.punctured → M),
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i (s, t) = 0 :=
  Filter.eventually_all.2 fun α ↦ α.val.2.eventually_cylinderPerturbation_eq_zero_atTop
    (x.start_lt_stop α) (x.marking_point_inl α) (x.φ α) i

/-- **The perturbation terms of all data vanish near the end `s → -∞` of a cylinder**: for `s`
small enough, the term of every datum `α` on the cylinder `i` is zero at `(s, t)`, for every `t`,
every vector and every map (`ThickeningDatum.eventually_cylinderPerturbation_eq_zero_atBot`),
since there are finitely many data. -/
theorem eventually_forall_cylinderPerturbation_eq_zero_atBot (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in Filter.atBot, ∀ (α : A) t (e : α.val.2.E) (u : x.domain.punctured → M),
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i (s, t) = 0 :=
  Filter.eventually_all.2 fun α ↦ α.val.2.eventually_cylinderPerturbation_eq_zero_atBot
    (x.start_lt_stop α) (x.marking_point_inl α) (x.φ α) i

/-! #### No data -/

/-- For no data, the perturbed Floer equation on a cylinder is the Floer equation. -/
theorem floerOperator_cylinder_of_eq_empty (hA : A = ∅) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    ω.floerOperator
        (fun z y ↦ (σ.J ((x.flowLine i).curve z.1)).toEndomorphism y)
        (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (x.flowLine i))
        (x.cylinderMap i) z = 0 := by
  subst hA
  exact (TrajectoryDomain.cylinderOperatorOfTerms_of_isEmpty _ _ _ _ _ _ _).symm.trans
    (x.cylinderOperatorOfTerms_eq_zero i z)

/-- **Off the segments of the data, the map is pseudoholomorphic on a sphere**: on a sphere that
lies in the segment of no datum, every perturbation term vanishes
(`ThickeningDatum.spherePerturbation_of_notMem`), so the perturbed equation is the unperturbed
one. -/
theorem isPseudoholomorphic_sphere_of_forall_notMem {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders)
    (hvs : ∀ α : A, v ∉ x.domain.segmentSet (x.start α) (x.stop α)) :
    IsPseudoholomorphic OnePoint.almostComplexStructure
      (σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1))
      fun z ↦ x.u (x.domain.spherePoint hv z) := by
  refine (isPseudoholomorphic_iff_forall_cauchyRiemannSection_eq_zero
    ((x.contMDiff_sphere v hv).mdifferentiable (by simp))).2 fun z ↦ ?_
  have h0 := x.sphereOperatorOfTerms_eq_zero v hv z
  rwa [TrajectoryDomain.sphereOperatorOfTerms_of_forall_eq_zero _ _ _ _ _ _ fun α ↦
    ThickeningDatum.spherePerturbation_of_notMem _ _ _ _ _ hv (hvs α) z] at h0

/-- For no data, the map is pseudoholomorphic on every sphere. -/
theorem isPseudoholomorphic_sphere_of_eq_empty (hA : A = ∅) (v : x.domain.V)
    (hv : v ∉ range x.domain.cylinders) :
    IsPseudoholomorphic OnePoint.almostComplexStructure
      (σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1))
      fun z ↦ x.u (x.domain.spherePoint hv z) :=
  x.isPseudoholomorphic_sphere_of_forall_notMem hv fun α ↦ absurd α.property (by simp [hA])

/-- **For no data, a thickened trajectory is a Floer trajectory**: the Floer trajectory with the
same pre-trajectory, which solves the unperturbed equations. -/
def toTrajectoryOfEqEmpty (hA : A = ∅) : Trajectory σ p.solution q.solution β where
  toPreTrajectory := x.toPreTrajectory
  floerOperator_cylinder := x.floerOperator_cylinder_of_eq_empty hA
  isPseudoholomorphic_sphere := x.isPseudoholomorphic_sphere_of_eq_empty hA

@[simp]
theorem toPreTrajectory_toTrajectoryOfEqEmpty (hA : A = ∅) :
    (x.toTrajectoryOfEqEmpty hA).toPreTrajectory = x.toPreTrajectory :=
  (rfl)

end ThickenedTrajectory

namespace Trajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}

/-- A Floer trajectory broken at least as `𝔰` is a thickened trajectory for no data: the
equations lose their perturbation terms, and every condition on the data is empty. -/
def toThickenedTrajectory (y : Trajectory σ p.solution q.solution β)
    (hy : y.toPreTrajectory.IsBrokenAtLeast 𝔰) :
    ThickenedTrajectory σ p q β h 𝔰 ∅ where
  toPreTrajectory := y.toPreTrajectory
  isBrokenAtLeast := hy
  start := isEmptyElim
  stop := isEmptyElim
  start_lt_stop := isEmptyElim
  orbit_start := isEmptyElim
  orbit_stop := isEmptyElim
  marking := isEmptyElim
  marking_point_inl := isEmptyElim
  isTransverse_cylinder := isEmptyElim
  isTransverse_sphere := isEmptyElim
  mem_divisor_iff := isEmptyElim
  disjoint_closure_essBoundary := isEmptyElim
  e := isEmptyElim
  b := isEmptyElim
  φ := isEmptyElim
  perm_φ_eq_one := isEmptyElim
  cylinderOperatorOfTerms_eq_zero i z := by
    simpa using y.floerOperator_cylinder i z
  sphereOperatorOfTerms_eq_zero v hv z := by
    rw [TrajectoryDomain.sphereOperatorOfTerms_of_isEmpty]
    exact (isPseudoholomorphic_iff_forall_cauchyRiemannSection_eq_zero
      ((y.contMDiff_sphere v hv).mdifferentiable (by simp))).1
        (y.isPseudoholomorphic_sphere v hv) z

@[simp]
theorem toPreTrajectory_toThickenedTrajectory (y : Trajectory σ p.solution q.solution β)
    (hy : y.toPreTrajectory.IsBrokenAtLeast 𝔰) :
    (y.toThickenedTrajectory hy).toPreTrajectory = y.toPreTrajectory :=
  (rfl)

end Trajectory

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}

/-- Two thickened trajectories for no data with the same pre-trajectory are equal: all their
other data are indexed by the empty set. -/
theorem ext_of_eq_empty {x y : ThickenedTrajectory σ p q β h 𝔰 ∅}
    (hxy : x.toPreTrajectory = y.toPreTrajectory) : x = y := by
  cases x; cases y; cases hxy
  congr <;> first
    | exact proof_irrel_heq _ _
    | (funext α; exact isEmptyElim α)
    | (apply Function.hfunext rfl; intro α; exact isEmptyElim α)

/-- **For no data, the thickened trajectories are the Floer trajectories broken at least as
`𝔰`**: a thickened trajectory has its pre-trajectory, which solves the unperturbed equations,
and a Floer trajectory broken at least as `𝔰` is a thickened trajectory with no data. -/
def equivTrajectoryOfEqEmpty :
    ThickenedTrajectory σ p q β h 𝔰 ∅ ≃
      {y : Trajectory σ p.solution q.solution β // y.toPreTrajectory.IsBrokenAtLeast 𝔰} where
  toFun x := ⟨x.toTrajectoryOfEqEmpty rfl, x.isBrokenAtLeast⟩
  invFun y := y.val.toThickenedTrajectory y.property
  left_inv _ := ext_of_eq_empty rfl
  right_inv _ := rfl

@[simp]
theorem toPreTrajectory_equivTrajectoryOfEqEmpty (x : ThickenedTrajectory σ p q β h 𝔰 ∅) :
    (equivTrajectoryOfEqEmpty x).val.toPreTrajectory = x.toPreTrajectory :=
  (rfl)

@[simp]
theorem toPreTrajectory_equivTrajectoryOfEqEmpty_symm
    (y : {y : Trajectory σ p.solution q.solution β // y.toPreTrajectory.IsBrokenAtLeast 𝔰}) :
    (equivTrajectoryOfEqEmpty.symm y).toPreTrajectory = y.val.toPreTrajectory :=
  (rfl)

/-! #### Isomorphisms -/

variable {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- An isomorphism `f : x.toPreTrajectory ⟶ y.toPreTrajectory` of the underlying pre-trajectories
**keeps the thickening data** when it keeps the punctures `start α` and `stop α` of each datum,
so that it restricts to an isomorphism of the segments (`TrajectoryDomain.segmentIso`), keeps the
vector `e α`, and carries the extra mark of each label `k` of `marking α` of `x` to the extra mark
of the same label of `y`; it carries the two marks of the segment to those of `y` by itself. -/
structure KeepsThickening (x y : ThickenedTrajectory σ p q β h 𝔰 A)
    (f : x.toPreTrajectory ⟶ y.toPreTrajectory) : Prop where
  /-- The isomorphism keeps the puncture at which the segment of each datum starts. -/
  val_start (α : A) : (y.start α : ℕ) = x.start α
  /-- The isomorphism keeps the puncture at which the segment of each datum stops. -/
  val_stop (α : A) : (y.stop α : ℕ) = x.stop α
  /-- The isomorphism keeps the vector of the obstruction space of each datum. -/
  e_eq (α : A) : y.e α = x.e α
  /-- The isomorphism carries each extra mark of each datum to the extra mark of `y` of the same
  label. -/
  domainIso_segmentIncl_marking_point_inr (α : A) (k : Fin α.val.2.r) :
    PreTrajectory.Iso.domainIso f
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))) =
      y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
        ((y.marking α).point (.inr k))

/-- **The subgroupoid of the isomorphisms of thickened trajectories**: the subgroupoid of the
groupoid of pre-trajectories, induced on thickened trajectories by `toPreTrajectory`, of the
isomorphisms that keep the thickening data (`KeepsThickening`). It is closed under composites and
inverses by `PreTrajectory.domainIso_comp` and `PreTrajectory.domainIso_inv`, and it is wide
(`isWide_isoSubgroupoid`). -/
def isoSubgroupoid : Subgroupoid
    (InducedCategory (PreTrajectory σ p.solution q.solution β)
      (toPreTrajectory (h := h) (𝔰 := 𝔰) (A := A))) where
  arrows x y := {f | KeepsThickening x y f.hom}
  inv {_ _ f} hf := ⟨fun α ↦ (hf.val_start α).symm, fun α ↦ (hf.val_stop α).symm,
    fun α ↦ (hf.e_eq α).symm, fun α k ↦ by
      rw [Groupoid.inv_eq_inv, InducedCategory.hom_inv, PreTrajectory.domainIso_inv,
        ← hf.domainIso_segmentIncl_marking_point_inr, AuxiliaryIso.symm_apply_apply]⟩
  mul {_ _ _ f} hf g hg := ⟨fun α ↦ (hg.val_start α).trans (hf.val_start α),
    fun α ↦ (hg.val_stop α).trans (hf.val_stop α), fun α ↦ (hg.e_eq α).trans (hf.e_eq α),
    fun α k ↦ by
      rw [InducedCategory.comp_hom, PreTrajectory.domainIso_comp, AuxiliaryIso.trans_apply,
        hf.domainIso_segmentIncl_marking_point_inr, hg.domainIso_segmentIncl_marking_point_inr]⟩

/-- An isomorphism of pre-trajectories lies in `isoSubgroupoid` when it keeps the thickening
data. -/
@[simp]
theorem mem_isoSubgroupoid_arrows_iff
    {x y : InducedCategory (PreTrajectory σ p.solution q.solution β)
      (toPreTrajectory (h := h) (𝔰 := 𝔰) (A := A))}
    {f : x ⟶ y} : f ∈ isoSubgroupoid.arrows x y ↔ KeepsThickening x y f.hom :=
  Iff.rfl

/-- The identities keep the thickening data, so `isoSubgroupoid` is wide. -/
theorem isWide_isoSubgroupoid :
    (isoSubgroupoid (σ := σ) (p := p) (q := q) (β := β) (h := h) (𝔰 := 𝔰) (A := A)).IsWide :=
  ⟨fun _ ↦ mem_isoSubgroupoid_arrows_iff.2
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by simp⟩⟩

/-- **An isomorphism of thickened trajectories** `x ⟶ y`, an arrow of the groupoid of thickened
trajectories: an isomorphism of the underlying pre-trajectories (`PreTrajectory.Iso`) that keeps
the thickening data (`KeepsThickening`), an element of `isoSubgroupoid.arrows x y`.

It permutes no label ([Pardon2016], Definition 10.3.2): the arrows of `StableMap.ThickenedMap`
may permute the extra marks, through the isomorphisms `φ α` of that structure, but here each
`φ α` keeps every label (`perm_φ_eq_one`), and the group `Γ_I` acts on thickened trajectories by
relabelling the marks, not through their isomorphisms. An isomorphism does not record `b α` and
`φ α`: it keeps them (`Iso.sigma_mk_b_trans_φ`, `Iso.b_eq`). Pardon asks for `φ α = φ' α ∘ ι`
instead of the condition on the extra marks, which that equation implies and here gives back; and
his segments are fixed by the breaking, where here `start α` and `stop α` are data, which the
isomorphism keeps.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the
isomorphisms of thickened trajectories. -/
abbrev Iso (x y : ThickenedTrajectory σ p q β h 𝔰 A) : Type :=
  isoSubgroupoid.arrows x y

/-- An isomorphism of thickened trajectories keeps the thickening data. -/
theorem Iso.keepsThickening {x y : ThickenedTrajectory σ p q β h 𝔰 A} (e : x.Iso y) :
    KeepsThickening x y e.val.hom :=
  mem_isoSubgroupoid_arrows_iff.1 e.property

section Groupoid

variable {x y : ThickenedTrajectory σ p q β h 𝔰 A}

/-- **The groupoid of thickened trajectories**: its arrows `x ⟶ y` are the isomorphisms
`ThickenedTrajectory.Iso x y`, with the identities, composites and inverses of the isomorphisms
of the underlying pre-trajectories (`CategoryTheory.InducedWideGroupoid.val_hom_id`,
`CategoryTheory.InducedWideGroupoid.val_hom_comp`,
`CategoryTheory.InducedWideGroupoid.val_hom_inv`), which act on the domains by the identities,
composites and inverses of the isomorphisms of domains (`PreTrajectory.domainIso_id`,
`PreTrajectory.domainIso_comp`, `PreTrajectory.domainIso_inv`). -/
instance : Groupoid.{0} (ThickenedTrajectory σ p q β h 𝔰 A) :=
  InducedWideGroupoid.groupoid isoSubgroupoid isWide_isoSubgroupoid

/-- An arrow of thickened trajectories preserves the vectors of the obstruction spaces. -/
theorem e_eq_of_hom (f : x ⟶ y) : x.e = y.e :=
  funext fun α ↦ ((Iso.keepsThickening f).e_eq α).symm

end Groupoid

/-! #### Functors that keep the pre-trajectory -/

section KeepPreTrajectory

variable {A' : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {C : Type*}
  [Category C] {Φ : C ⥤ ThickenedTrajectory σ p q β h 𝔰 A}
  {G : C → ThickenedTrajectory σ p q β h 𝔰 A'} {c c' : C}

/-- The isomorphism of pre-trajectories of `Φ.map f`, for `f : c ⟶ c'`, as an isomorphism between
the pre-trajectories of `G c` and `G c'`, when `G` keeps the pre-trajectory of `Φ` (`hG`):
`(Φ.map f).val.hom` transported along `hG`. -/
def keepPreTrajectoryHom
    (hG : ∀ c, (G c).toPreTrajectory = (Φ.obj c).toPreTrajectory) (f : c ⟶ c') :
    (G c).toPreTrajectory ⟶ (G c').toPreTrajectory :=
  eqToHom (hG c) ≫ (Φ.map f).val.hom ≫ eqToHom (hG c').symm

theorem keepPreTrajectoryHom_def
    (hG : ∀ c, (G c).toPreTrajectory = (Φ.obj c).toPreTrajectory) (f : c ⟶ c') :
    keepPreTrajectoryHom hG f = eqToHom (hG c) ≫ (Φ.map f).val.hom ≫ eqToHom (hG c').symm :=
  (rfl)

/-- `keepPreTrajectoryHom hG` keeps identities. -/
@[simp]
theorem keepPreTrajectoryHom_id
    (hG : ∀ c, (G c).toPreTrajectory = (Φ.obj c).toPreTrajectory) (c : C) :
    keepPreTrajectoryHom hG (𝟙 c) = 𝟙 _ := by
  simp [keepPreTrajectoryHom_def]

/-- `keepPreTrajectoryHom hG` keeps composites. -/
@[simp]
theorem keepPreTrajectoryHom_comp
    (hG : ∀ c, (G c).toPreTrajectory = (Φ.obj c).toPreTrajectory) {c'' : C} (f : c ⟶ c')
    (f' : c' ⟶ c'') :
    keepPreTrajectoryHom hG (f ≫ f') = keepPreTrajectoryHom hG f ≫ keepPreTrajectoryHom hG f' := by
  simp [keepPreTrajectoryHom_def]

variable (Φ G) in
/-- A map `G` from the objects of a category `C` to thickened trajectories, possibly for another
set `A'` of data, **keeps the pre-trajectory** of a functor `Φ` from `C` to thickened trajectories
when `G c` has the pre-trajectory of `Φ.obj c` and, for each arrow `f : c ⟶ c'`, the isomorphism
of pre-trajectories of `Φ.map f` keeps the thickening data of `G c` and `G c'`. For `Φ` the
identity, `G` is a map of thickened trajectories. -/
structure KeepsPreTrajectory : Prop where
  toPreTrajectory_eq (c : C) : (G c).toPreTrajectory = (Φ.obj c).toPreTrajectory
  keepsThickening {c c' : C} (f : c ⟶ c') :
    KeepsThickening (G c) (G c') (keepPreTrajectoryHom toPreTrajectory_eq f)

/-- **The functor of a map that keeps the pre-trajectory**: it sends `c` to `G c` and an arrow `f`
to the arrow with the isomorphism of pre-trajectories of `Φ.map f`; the lift of the functor from
`C` to pre-trajectories through `Φ` along the faithful functor from thickened trajectories to
pre-trajectories (`CategoryTheory.Functor.liftOfFaithful`). -/
@[expose] def keepPreTrajectoryFunctor (hG : KeepsPreTrajectory Φ G) :
    C ⥤ ThickenedTrajectory σ p q β h 𝔰 A' :=
  Functor.liftOfFaithful (Φ ⋙ InducedWideGroupoid.inclusion isoSubgroupoid isWide_isoSubgroupoid ⋙
    inducedFunctor toPreTrajectory)
    (InducedWideGroupoid.inclusion isoSubgroupoid isWide_isoSubgroupoid ⋙
      inducedFunctor toPreTrajectory) G (fun c ↦ eqToIso (hG.toPreTrajectory_eq c)) fun _ _ f ↦
    ⟨⟨InducedCategory.homMk (keepPreTrajectoryHom hG.toPreTrajectory_eq f),
      mem_isoSubgroupoid_arrows_iff.2 (hG.keepsThickening f)⟩, by
      rw [InducedWideGroupoid.inclusion_comp_inducedFunctor_map, Functor.comp_map,
        InducedWideGroupoid.inclusion_comp_inducedFunctor_map, InducedCategory.homMk_hom]
      -- The two sides are `keepPreTrajectoryHom_def`, but the objects of `eqToIso` are typed as
      -- images under `inclusion ⋙ inducedFunctor _`, which are the pre-trajectories only once the
      -- groupoid of thickened trajectories is unfolded to `InducedWideGroupoid.groupoid`; so
      -- `eqToIso.hom` and `eqToIso.inv` do not rewrite them, and `exact` unfolds them.
      exact keepPreTrajectoryHom_def _ f⟩

@[simp]
theorem keepPreTrajectoryFunctor_obj (hG : KeepsPreTrajectory Φ G) (c : C) :
    (keepPreTrajectoryFunctor hG).obj c = G c :=
  (rfl)

/-- The functor of a map that keeps the pre-trajectory sends an arrow `f` to the arrow with the
isomorphism of pre-trajectories of `Φ.map f`. -/
@[simp]
theorem val_hom_keepPreTrajectoryFunctor_map (hG : KeepsPreTrajectory Φ G) (f : c ⟶ c') :
    ((keepPreTrajectoryFunctor hG).map f).val.hom =
      keepPreTrajectoryHom hG.toPreTrajectory_eq f := by
  rw [← InducedWideGroupoid.inclusion_comp_inducedFunctor_map]
  unfold keepPreTrajectoryFunctor
  rw [Functor.map_liftOfFaithful_map, Functor.comp_map,
    InducedWideGroupoid.inclusion_comp_inducedFunctor_map]
  -- As in `keepPreTrajectoryFunctor`.
  exact (keepPreTrajectoryHom_def _ f).symm

/-- A map that keeps the pre-trajectory of `Φ` **reflects arrows** when, conversely, the
isomorphism of pre-trajectories of each arrow `G c ⟶ G c'`, read between the pre-trajectories of
`Φ.obj c` and `Φ.obj c'`, keeps their thickening data. -/
structure KeepsPreTrajectory.ReflectsArrows (hG : KeepsPreTrajectory Φ G) : Prop where
  keepsThickening {c c' : C} (f : G c ⟶ G c') :
    KeepsThickening (Φ.obj c) (Φ.obj c')
      (eqToHom (hG.toPreTrajectory_eq c).symm ≫ (f : (G c).Iso (G c')).val.hom ≫
        eqToHom (hG.toPreTrajectory_eq c'))

/-- **The functor of a map that keeps the pre-trajectory and reflects arrows is fully faithful**
when `Φ` is: the preimage of an arrow `G c ⟶ G c'` is the preimage under `Φ` of the arrow
`Φ.obj c ⟶ Φ.obj c'` with the same isomorphism of pre-trajectories. -/
@[expose, simps preimage]
def KeepsPreTrajectory.ReflectsArrows.fullyFaithful {hG : KeepsPreTrajectory Φ G}
    (h : hG.ReflectsArrows) (hΦ : Φ.FullyFaithful) :
    (keepPreTrajectoryFunctor hG).FullyFaithful where
  -- The arrow is read as an arrow `G X ⟶ G Y`, and not `(keepPreTrajectoryFunctor hG).obj X ⟶ _`,
  -- so that the objects of its pre-trajectory isomorphism are those of the `eqToHom`s.
  preimage {X Y} (f : G X ⟶ G Y) := hΦ.preimage ⟨InducedCategory.homMk
    (eqToHom (hG.toPreTrajectory_eq _).symm ≫ (f : (G _).Iso (G _)).val.hom ≫
      eqToHom (hG.toPreTrajectory_eq _)),
    mem_isoSubgroupoid_arrows_iff.2 (h.keepsThickening f)⟩
  map_preimage {X Y} f := by
    -- As in the preimage.
    change G X ⟶ G Y at f
    refine Functor.liftOfFaithful_map_eq _ _ _ _ _ ?_
    rw [InducedWideGroupoid.inclusion_comp_inducedFunctor_map, Functor.comp_map, hΦ.map_preimage,
      InducedWideGroupoid.inclusion_comp_inducedFunctor_map, InducedCategory.homMk_hom]
    -- As in `keepPreTrajectoryFunctor`, `exact` unfolds `eqToIso`.
    exact (by simp : (f : (G X).Iso (G Y)).val.hom = eqToHom (hG.toPreTrajectory_eq X) ≫
      (eqToHom (hG.toPreTrajectory_eq X).symm ≫ (f : (G X).Iso (G Y)).val.hom ≫
        eqToHom (hG.toPreTrajectory_eq Y)) ≫ eqToHom (hG.toPreTrajectory_eq Y).symm)
  preimage_map {X Y} f := hΦ.map_injective <| InducedWideGroupoid.hom_ext (by
    rw [hΦ.map_preimage, InducedCategory.homMk_hom]
    -- `val_hom_keepPreTrajectoryFunctor_map`, with the objects of the arrow written `G X` and
    -- `G Y`, as in the preimage.
    have hf : ((keepPreTrajectoryFunctor hG).map f : (G X).Iso (G Y)).val.hom =
        keepPreTrajectoryHom hG.toPreTrajectory_eq f :=
      val_hom_keepPreTrajectoryFunctor_map hG f
    rw [hf, keepPreTrajectoryHom_def]
    simp)

end KeepPreTrajectory

/-! #### The automorphisms of the underlying pre-trajectory -/

section ToPreTrajectoryAut

variable (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-- **The automorphism of the underlying pre-trajectory** of an automorphism of a thickened
trajectory, as a group homomorphism: the action on automorphisms of the inclusion of the groupoid
of thickened trajectories in that of pre-trajectories. It is injective
(`toPreTrajectoryAut_injective`), since an isomorphism of thickened trajectories is an isomorphism
of pre-trajectories with a property. -/
def toPreTrajectoryAut : Aut x →* Aut x.toPreTrajectory :=
  (InducedWideGroupoid.inclusion isoSubgroupoid isWide_isoSubgroupoid ⋙
    inducedFunctor toPreTrajectory).mapAut x

/-- The automorphism of the underlying pre-trajectory of an automorphism of a thickened trajectory
is its isomorphism of pre-trajectories. -/
@[simp]
theorem toPreTrajectoryAut_apply_asIso_hom (g : Aut x) :
    (x.toPreTrajectoryAut g).asIso.hom = (g.asIso.hom : x.Iso x).val.hom :=
  (rfl)

/-- Distinct automorphisms of a thickened trajectory have distinct automorphisms of the underlying
pre-trajectory. -/
theorem toPreTrajectoryAut_injective : Function.Injective x.toPreTrajectoryAut :=
  Functor.mapAut_injective _ x

end ToPreTrajectoryAut

/-! #### The restriction of an isomorphism to the marked segments -/

namespace Iso

variable {x y z : ThickenedTrajectory σ p q β h 𝔰 A}

/-- **The restriction of an isomorphism of thickened trajectories to the segment of a datum**,
as an isomorphism from the segment marked by `marking α` of `x` to the segment marked by
`marking α` of `y`, which keeps the label of every mark: the restriction of the isomorphism of
domains (`TrajectoryDomain.segmentIso`), with the identity permutation. -/
def markingIso (e : x.Iso y) (α : A) :
    AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (y.marking α) where
  toIso := (TrajectoryDomain.segmentIso (x.start α) (x.stop α)
    (PreTrajectory.Iso.domainIso e.val.hom) (x.start_lt_stop α) (y.start α) (y.stop α)
    (y.start_lt_stop α) (e.keepsThickening.val_start α) (e.keepsThickening.val_stop α)).toIso
  perm := Equiv.refl _
  apply_inl' l := by
    rw [x.marking_point_inl, y.marking_point_inl, AuxiliaryIso.coe_toIso]
    exact StableCurve.TreeCurve.Iso.apply_point _ l
  apply_inr' k := y.domain.injective_segmentIncl (y.start_lt_stop α) <| by
    rw [AuxiliaryIso.coe_toIso, TrajectoryDomain.segmentIncl_segmentIso_apply,
      e.keepsThickening.domainIso_segmentIncl_marking_point_inr, Equiv.refl_apply]

/-- The isomorphism of nodal curves of the restriction of an isomorphism to the segment of a datum
is that of the restriction of the isomorphism of domains. -/
theorem toIso_markingIso (e : x.Iso y) (α : A) :
    (e.markingIso α).toIso = (TrajectoryDomain.segmentIso (x.start α) (x.stop α)
      (PreTrajectory.Iso.domainIso e.val.hom) (x.start_lt_stop α) (y.start α) (y.stop α)
      (y.start_lt_stop α) (e.keepsThickening.val_start α) (e.keepsThickening.val_stop α)).toIso :=
  (rfl)

/-- The restriction of an isomorphism to the segment of a datum acts as the restriction of the
isomorphism of domains. -/
theorem coe_markingIso (e : x.Iso y) (α : A) :
    ⇑(e.markingIso α) = TrajectoryDomain.segmentIso (x.start α) (x.stop α)
      (PreTrajectory.Iso.domainIso e.val.hom) (x.start_lt_stop α) (y.start α) (y.stop α)
      (y.start_lt_stop α) (e.keepsThickening.val_start α) (e.keepsThickening.val_stop α) :=
  (rfl)

/-- The restriction of an isomorphism to the segment of a datum keeps the label of every mark. -/
@[simp]
theorem perm_markingIso (e : x.Iso y) (α : A) : (e.markingIso α).perm = 1 :=
  (rfl)

/-- The restriction of an isomorphism to the segment of a datum carries the mark of each label
of `marking α` of `x` to the mark of the same label of `y`. -/
@[simp]
theorem markingIso_apply_point (e : x.Iso y) (α : A) (l : Fin 2 ⊕ Fin α.val.2.r) :
    e.markingIso α ((x.marking α).point l) = (y.marking α).point l := by
  rw [AuxiliaryIso.apply_point, perm_markingIso, Equiv.Perm.coe_one, Sum.map_id_id, id]

/-- **The restriction of an isomorphism to the segment of a datum agrees with the isomorphism of
domains**, through the maps of normalizations of the two segments. -/
@[simp]
theorem segmentIncl_markingIso_apply (e : x.Iso y) (α : A)
    (w : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) (e.markingIso α w) =
      PreTrajectory.Iso.domainIso e.val.hom
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) w) := by
  rw [coe_markingIso, TrajectoryDomain.segmentIncl_segmentIso_apply]

/-- **An isomorphism carries the segment of a datum to the segment of that datum**: the
isomorphism of domains of `e` sends a component `v` of the domain of `x` into the segment of `α`
in `y` if and only if `v` lies in the segment of `α` in `x`. -/
theorem vertexEquiv_mem_segmentSet_iff (e : x.Iso y) (α : A) {v : x.domain.V} :
    (PreTrajectory.Iso.domainIso e.val.hom).toIso.vertexEquiv v ∈
        y.domain.segmentSet (y.start α) (y.stop α) ↔
      v ∈ x.domain.segmentSet (x.start α) (x.stop α) := by
  rw [TrajectoryDomain.vertexEquiv_mem_segmentSet_iff, e.keepsThickening.val_start α,
    e.keepsThickening.val_stop α, TrajectoryDomain.mem_segmentSet_iff]

/-- **An isomorphism carries a cylinder in the segment of a datum to a cylinder in it**: the
cylinder of `y` of the same index `i` as a cylinder of `x` lies in the segment of `α` in `y` if
and only if the cylinder `i` of `x` lies in the segment of `α` in `x`. -/
theorem cylinders_mem_segmentSet_iff (e : x.Iso y) (α : A) (i : Fin (x.domain.length + 1)) :
    y.domain.cylinders
        (TrajectoryDomain.cylinderIndexEquiv (PreTrajectory.Iso.domainIso e.val.hom) i) ∈
        y.domain.segmentSet (y.start α) (y.stop α) ↔
      x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α) := by
  rw [← TrajectoryDomain.vertexEquiv_cylinders (PreTrajectory.Iso.domainIso e.val.hom) i]
  exact e.vertexEquiv_mem_segmentSet_iff α

/-- **The restriction to a segment on a component.** The restriction `e.markingIso α` of an
isomorphism of thickened trajectories to the segment of `α` carries the point `z` of a component
`v` of the segment of `x` to the point `componentDiffeomorph v z` of the component
`vertexEquiv v` of the segment of `y`, for the isomorphism of domains of `e`. -/
theorem markingIso_mk (e : x.Iso y) (α : A) (v : x.domain.segmentSet (x.start α) (x.stop α))
    (z : OnePoint ℂ) :
    e.markingIso α ⟨v, z⟩ =
      ⟨(⟨_, (e.vertexEquiv_mem_segmentSet_iff α).2 v.property⟩ :
          y.domain.segmentSet (y.start α) (y.stop α)),
        (PreTrajectory.Iso.domainIso e.val.hom).toIso.componentDiffeomorph v.val z⟩ :=
  y.domain.injective_segmentIncl (y.start_lt_stop α) <| by
    rw [segmentIncl_markingIso_apply, TrajectoryDomain.segmentIncl_mk,
      TrajectoryDomain.segmentIncl_mk, ← AuxiliaryIso.coe_toIso,
      ← NodalGluing.Iso.mk_componentDiffeomorph_apply]

/-- **The differential of the restriction to a segment on a component** at the point `z` of a
component `v` of the segment of `x` is the real differential at `z` of the restriction
`componentDiffeomorph v` of the isomorphism of domains of `e` to that component. -/
theorem mfderiv_markingIso_mk (e : x.Iso y) (α : A)
    (v : x.domain.segmentSet (x.start α) (x.stop α)) (z : OnePoint ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) ⟨v, z⟩ =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        ((PreTrajectory.Iso.domainIso e.val.hom).toIso.componentDiffeomorph v.val) z := by
  -- The restriction of `e.markingIso α` to the component `v` is that of the isomorphism of
  -- domains, by `Iso.markingIso_mk`.
  have hc : ⇑((e.markingIso α).toIso.componentDiffeomorph v) =
      (PreTrajectory.Iso.domainIso e.val.hom).toIso.componentDiffeomorph v.val :=
    funext fun z' ↦ ((e.markingIso α).toIso.snd_apply_mk v z').symm.trans
      (congrArg Sigma.snd (e.markingIso_mk α v z'))
  rw [← AuxiliaryIso.coe_toIso, ← NodalGluing.Iso.realMFDeriv_def]
  refine (NodalGluing.Iso.realMFDeriv_mk (e.markingIso α).toIso v z).trans ?_
  rw [hc]

variable (x) in
/-- The restriction of the identity to the segment of a datum is the identity. -/
@[simp]
theorem markingIso_id (α : A) :
    Iso.markingIso (𝟙 x) α = AuxiliaryIso.refl _ _ _ :=
  AuxiliaryIso.ext fun w ↦ x.domain.injective_segmentIncl (x.start_lt_stop α) (by simp)

/-- The restriction of a composite to the segment of a datum is the composite of the
restrictions. -/
@[simp]
theorem markingIso_comp (e : x ⟶ y) (e' : y ⟶ z) (α : A) :
    Iso.markingIso (e ≫ e') α = (Iso.markingIso e α).trans (Iso.markingIso e' α) :=
  AuxiliaryIso.ext fun w ↦ z.domain.injective_segmentIncl (z.start_lt_stop α) (by simp)

/-- The restriction of an inverse to the segment of a datum is the inverse of the
restriction. -/
@[simp]
theorem markingIso_inv (e : x ⟶ y) (α : A) :
    Iso.markingIso (inv e) α = (Iso.markingIso e α).symm :=
  AuxiliaryIso.ext fun w ↦ EquivLike.injective (Iso.markingIso e α) <|
    y.domain.injective_segmentIncl (y.start_lt_stop α) (by simp)

/-- **The restriction of an isomorphism to the marked segment of a datum**, as an isomorphism of
tree curves `x.markedSegment α ≅ y.markedSegment α`: it carries the mark of each label of
`marking α` to the mark of the same label. Forgetting the extra marks gives the restriction of
the isomorphism of domains (`toIso_reindex_inl_markedSegmentIso`). -/
def markedSegmentIso (e : x.Iso y) (α : A) : (x.markedSegment α).Iso (y.markedSegment α) :=
  StableCurve.TreeCurve.Iso.mk' (e.markingIso α).toIso (e.markingIso_apply_point α)

-- Not `@[simp]`: the key of the left side keeps projections of structure-valued terms
-- (`#discr_tree_simp_key` shows them) that `simp` reduces in the goal, so `simp` does not find
-- the lemma, not even on its own statement.
/-- The restriction of an isomorphism to the marked segment of a datum acts as its restriction
to the segment. -/
theorem coe_markedSegmentIso (e : x.Iso y) (α : A) :
    ⇑(e.markedSegmentIso α) = ⇑(e.markingIso α) :=
  StableCurve.TreeCurve.Iso.coe_mk' ..

/-- The isomorphism of nodal curves of the restriction to the marked segment of a datum is that
of the restriction to the segment. -/
@[simp]
theorem toIso_markedSegmentIso (e : x.Iso y) (α : A) :
    (e.markedSegmentIso α).toIso = (e.markingIso α).toIso :=
  StableCurve.TreeCurve.Iso.toIso_mk' ..

/-- **Forgetting the extra marks of the restriction to the marked segment** of a datum gives the
restriction of the isomorphism of domains to the segment (`TrajectoryDomain.segmentIso`), as an
isomorphism of nodal curves; the two tree curves agree by `reindex_inl_markedSegment`. -/
theorem toIso_reindex_inl_markedSegmentIso (e : x.Iso y) (α : A) :
    ((e.markedSegmentIso α).reindex .inl).toIso =
      (TrajectoryDomain.segmentIso (x.start α) (x.stop α)
        (PreTrajectory.Iso.domainIso e.val.hom) (x.start_lt_stop α) (y.start α) (y.stop α)
        (y.start_lt_stop α) (e.keepsThickening.val_start α)
        (e.keepsThickening.val_stop α)).toIso := by
  rw [StableCurve.TreeCurve.Iso.toIso_reindex, toIso_markedSegmentIso, toIso_markingIso]

variable (x) in
/-- The restriction of the identity to the marked segment of a datum is the identity. -/
@[simp]
theorem markedSegmentIso_id (α : A) :
    Iso.markedSegmentIso (𝟙 x) α = AuxiliaryIso.refl _ _ _ :=
  AuxiliaryIso.toIso_injective <| by
    rw [toIso_markedSegmentIso, markingIso_id, AuxiliaryIso.toIso_refl, AuxiliaryIso.toIso_refl]

/-- The restriction of a composite to the marked segment of a datum is the composite of the
restrictions. -/
@[simp]
theorem markedSegmentIso_comp (e : x ⟶ y) (e' : y ⟶ z) (α : A) :
    Iso.markedSegmentIso (e ≫ e') α =
      (Iso.markedSegmentIso e α).trans (Iso.markedSegmentIso e' α) :=
  AuxiliaryIso.toIso_injective <| by
    rw [toIso_markedSegmentIso, markingIso_comp, AuxiliaryIso.toIso_trans,
      AuxiliaryIso.toIso_trans, toIso_markedSegmentIso, toIso_markedSegmentIso]

/-- The restriction of an inverse to the marked segment of a datum is the inverse of the
restriction. -/
@[simp]
theorem markedSegmentIso_inv (e : x ⟶ y) (α : A) :
    Iso.markedSegmentIso (inv e) α = (Iso.markedSegmentIso e α).symm :=
  AuxiliaryIso.toIso_injective <| by
    rw [toIso_markedSegmentIso, markingIso_inv, AuxiliaryIso.toIso_symm, AuxiliaryIso.toIso_symm,
      toIso_markedSegmentIso]

/-! #### An isomorphism keeps the points of the charts and the identifications -/

/-- **An isomorphism keeps the point of the chart and the identification with its fibre** of each
datum: the identification `φ α` of `y`, after the restriction of the isomorphism to the segment
of `α`, is `φ α` of `x`, over the same point `b α`. Both keep the label of every mark, and a marked
segment has only one such identification with a fibre of the chart
(`CurveChart.sigma_mk_eq_of_perm_eq`). -/
theorem sigma_mk_b_trans_φ (e : x.Iso y) (α : A) :
    (⟨y.b α, (e.markingIso α).trans (y.φ α)⟩ :
        Σ b, AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (α.val.2.chart.fibre b).marking) =
      ⟨x.b α, x.φ α⟩ :=
  CurveChart.sigma_mk_eq_of_perm_eq α.val.2.permEquiv.toMonoidHom α.val.2.permEquiv.injective
    α.val.2.perm_fibreIso (by
      rw [AuxiliaryIso.perm_trans, perm_markingIso, y.perm_φ_eq_one, x.perm_φ_eq_one,
        Equiv.Perm.one_def, Equiv.refl_trans])

/-- **An isomorphism keeps the point of the chart** of each datum. -/
theorem b_eq (e : x.Iso y) (α : A) : y.b α = x.b α :=
  congrArg Sigma.fst (e.sigma_mk_b_trans_φ α)

/-- **The identification `φ α` through an isomorphism**, as arrows: for an isomorphism
`e : x.Iso y`, the restriction `e.markingIso α` followed by `y.φ α` is `x.φ α` followed by the
arrow `eqToHom` between the fibres over `x.b α` and `y.b α`, which are equal (`Iso.b_eq`). -/
theorem markingIso_trans_φ (e : x.Iso y) (α : A) :
    (e.markingIso α).trans (y.φ α) =
      (x.φ α).trans (eqToHom (congrArg α.val.2.chart.fibre (e.b_eq α).symm)) :=
  AuxiliaryMarkedCurve.eq_trans_eqToHom_of_sigma_mk_eq (e.sigma_mk_b_trans_φ α)

/-- **The identification `φ α` through an isomorphism.** For an isomorphism `e : x.Iso y`, the
point `y.φ α (e.markingIso α z)` of the fibre over `y.b α` is the image of `x.φ α z` under the
arrow `eqToHom` between the fibres over `x.b α` and `y.b α`, which are equal (`Iso.b_eq`). -/
theorem φ_markingIso_apply (e : x.Iso y) (α : A)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    y.φ α (e.markingIso α z) =
      DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (α.val.2.chart.fibre (x.b α)).marking
        (α.val.2.chart.fibre (y.b α)).marking)
        (eqToHom (congrArg α.val.2.chart.fibre (e.b_eq α).symm)) (x.φ α z) := by
  rw [← AuxiliaryIso.trans_apply, markingIso_trans_φ, AuxiliaryIso.trans_apply]

end Iso

/-! #### Stability -/

section Stability

variable (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-- **A stable thickened trajectory**: its group of automorphisms, the arrows `x ⟶ x` of the
groupoid of thickened trajectories (`ThickenedTrajectory.Iso x x`), is finite, as a trajectory is
stable when it has finitely many automorphisms (`Trajectory.isStable_iff_finite_aut`). -/
def IsStable : Prop :=
  Finite (Aut x)

theorem isStable_def : x.IsStable ↔ Finite (Aut x) :=
  .rfl

/-- A thickened trajectory is stable exactly when it has finitely many isomorphisms to itself. -/
theorem isStable_iff_finite_iso : x.IsStable ↔ Finite (x.Iso x) :=
  Groupoid.finite_aut_iff_finite_hom x

/-- **Stability is invariant under isomorphism.** -/
theorem isStable_iff_of_hom {y : ThickenedTrajectory σ p q β h 𝔰 A} (e : x ⟶ y) :
    x.IsStable ↔ y.IsStable :=
  (asIso e).finite_aut_iff

/-- A thickened trajectory isomorphic to a stable one is stable. -/
theorem IsStable.of_iso {y : ThickenedTrajectory σ p q β h 𝔰 A} (hx : x.IsStable) (e : x ⟶ y) :
    y.IsStable :=
  (x.isStable_iff_of_hom e).1 hx

end Stability

/-! #### Isomorphisms for no data -/

/-- **For no data, the isomorphisms of thickened trajectories are those of the Floer
trajectories**: an isomorphism of thickened trajectories is an isomorphism of the underlying
pre-trajectories, and every condition on the data is empty. -/
def homEquivOfEqEmpty (x y : ThickenedTrajectory σ p q β h 𝔰 ∅) :
    (x ⟶ y) ≃ (x.toTrajectoryOfEqEmpty rfl ⟶ y.toTrajectoryOfEqEmpty rfl) where
  toFun e := InducedCategory.homMk e.val.hom
  invFun f := (⟨⟨f.hom⟩, mem_isoSubgroupoid_arrows_iff.2
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩⟩ : x.Iso y)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Floer trajectory of the thickened trajectory for no data of a Floer trajectory is that
trajectory. -/
@[simp]
theorem toTrajectoryOfEqEmpty_toThickenedTrajectory (y : Trajectory σ p.solution q.solution β)
    (hy : y.toPreTrajectory.IsBrokenAtLeast 𝔰) :
    (y.toThickenedTrajectory (h := h) hy).toTrajectoryOfEqEmpty rfl = y :=
  (rfl)

/-- For no data, a thickened trajectory is stable exactly when its Floer trajectory is. -/
theorem isStable_iff_of_eq_empty (x : ThickenedTrajectory σ p q β h 𝔰 ∅) :
    x.IsStable ↔ (x.toTrajectoryOfEqEmpty rfl).IsStable := by
  rw [isStable_iff_finite_iso, Trajectory.isStable_iff_finite_aut,
    Groupoid.finite_aut_iff_finite_hom]
  exact (homEquivOfEqEmpty x x).finite_iff

end ThickenedTrajectory

/-! ### The thickened spaces -/

/-- **The thickened space of Floer trajectories** of type `(σ, p, q, β)` over the stratum `𝔰`, for a
finite set `A` of data: the isomorphism classes of stable thickened trajectories, the quotient of
the stable thickened trajectories by isomorphism in the groupoid of thickened trajectories
(`CategoryTheory.ObjectProperty.IsoClasses` of `ThickenedTrajectory.IsStable`), as
`trajectoryModuli` is for trajectories. It lives in `Type 1`, since a thickened trajectory carries
the types of components and nodes of its domain. For no data, it is the set of classes of stable
trajectories broken at least as `𝔰` (`thickenedModuli.equivOfEqEmpty`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the thickened
spaces, as sets without their topology. -/
abbrev thickenedModuli (σ : JHSimplex ω n) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c)
    (β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution))
    (h : TrajectoryActionLT σ p q)
    (𝔰 : Stratum (trajectoryTriple hω σ p q h))
    (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)) : Type 1 :=
  ObjectProperty.IsoClasses
    (ThickenedTrajectory.IsStable : ObjectProperty (ThickenedTrajectory σ p q β h 𝔰 A))

namespace thickenedModuli

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

open ObjectProperty.IsoClasses

/-! #### No data -/

/-- **For no data, the thickened space maps to the moduli space of trajectories**: the class of
a stable thickened trajectory goes to the class of its Floer trajectory, which is stable
(`ThickenedTrajectory.isStable_iff_of_eq_empty`). The map is injective
(`toTrajectoryModuli_injective`), with image the classes of the stable trajectories broken at
least as `𝔰` (`range_toTrajectoryModuli`). -/
def toTrajectoryModuli :
    thickenedModuli σ p q β h 𝔰 ∅ → trajectoryModuli σ p.solution q.solution β :=
  lift (fun x hx ↦ mk (x.toTrajectoryOfEqEmpty rfl)
      ((x.isStable_iff_of_eq_empty).1 hx))
    fun x y _ _ e ↦ mk_eq_mk_of_hom _ _ (x.homEquivOfEqEmpty y e)

@[simp]
theorem toTrajectoryModuli_mk (x : ThickenedTrajectory σ p q β h 𝔰 ∅) (hx : x.IsStable) :
    toTrajectoryModuli (mk x hx) =
      mk (x.toTrajectoryOfEqEmpty rfl) ((x.isStable_iff_of_eq_empty).1 hx) :=
  lift_mk _ _ x hx

/-- For no data, two stable thickened trajectories whose Floer trajectories are isomorphic are
isomorphic, so the map to the moduli space of trajectories is injective. -/
theorem toTrajectoryModuli_injective :
    Function.Injective (toTrajectoryModuli : thickenedModuli σ p q β h 𝔰 ∅ → _) := by
  intro c c'
  induction c using ind with | h x hx => ?_
  induction c' using ind with | h y hy => ?_
  rw [toTrajectoryModuli_mk, toTrajectoryModuli_mk, mk_eq_mk_iff,
    mk_eq_mk_iff]
  exact fun ⟨e⟩ ↦ ⟨(x.homEquivOfEqEmpty y).symm e⟩

/-- For no data, the image of the thickened space in the moduli space of trajectories is the set
of classes of the stable trajectories broken at least as `𝔰`. -/
theorem range_toTrajectoryModuli :
    range (toTrajectoryModuli : thickenedModuli σ p q β h 𝔰 ∅ → _) =
      {c | ∃ y hy, y.toPreTrajectory.IsBrokenAtLeast 𝔰 ∧ mk y hy = c} := by
  ext c
  constructor
  · rintro ⟨c, rfl⟩
    induction c using ind with
    | h x hx => exact ⟨_, _, x.isBrokenAtLeast, (toTrajectoryModuli_mk x hx).symm⟩
  · rintro ⟨y, hy, hb, rfl⟩
    let x := y.toThickenedTrajectory (h := h) hb
    refine ⟨mk x ((x.isStable_iff_of_eq_empty).2 ?_), ?_⟩
    · rwa [ThickenedTrajectory.toTrajectoryOfEqEmpty_toThickenedTrajectory]
    · simp only [x, toTrajectoryModuli_mk,
        ThickenedTrajectory.toTrajectoryOfEqEmpty_toThickenedTrajectory]

/-- **For no data, the thickened space is the space of classes of stable trajectories broken at
least as `𝔰`**: the map to the moduli space of trajectories is a bijection onto these classes. -/
def equivOfEqEmpty : thickenedModuli σ p q β h 𝔰 ∅ ≃
    {χ : trajectoryModuli σ p.solution q.solution β //
      ∃ y hy, y.toPreTrajectory.IsBrokenAtLeast 𝔰 ∧ mk y hy = χ} :=
  (Equiv.ofInjective _ toTrajectoryModuli_injective).trans
    (Equiv.subtypeEquivRight fun χ ↦ by rw [range_toTrajectoryModuli, mem_ofPred_eq])

@[simp]
theorem coe_equivOfEqEmpty (χ : thickenedModuli σ p q β h 𝔰 ∅) :
    (equivOfEqEmpty χ : trajectoryModuli σ p.solution q.solution β) = toTrajectoryModuli χ := by
  rw [equivOfEqEmpty, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, Equiv.ofInjective_apply]

end thickenedModuli

end Floer

end SymplecticGeometry

end
