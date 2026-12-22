/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Basic
public import SymplecticGeometry.Analysis.Convex.OrderedSimplex
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Perturbation
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Stratum
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Transverse
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.CategoryTheory.Conj
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreIso

/-!
# Thickened Floer trajectories

A thickened trajectory ([Pardon2016], Definition 10.3.2) over a stratum `𝔰` of the triple
`Floer.trajectoryTriple hω harea hc σ p q h` of a trajectory of type `(σ, p, q)`, for a finite set
`A` of indices `α` of `Stratum.atlasIndex Abar 𝔰` with `Abar t = Floer.ThickeningDatum ω t.n`, is
a pre-trajectory (`Floer.PreTrajectory`) broken at least as `𝔰`
(`Floer.PreTrajectory.IsBrokenAtLeast`) together with, for each `α ∈ A`:

* punctures `start α < stop α` at which the orbits are the two ends of the place of `α`; the part
  of the domain between them is the segment of `α`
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

* `Floer.PreTrajectory.faceMap x e`: the map `(u, t, ℓ)` of a pre-trajectory, its simplex
  coordinate read in the face `e` by `simplexFaceRetract e`.
* `Floer.ThickenedTrajectory σ p q h 𝔰 I`: the thickened trajectories.
* `Floer.ThickenedTrajectory.markedSegment x α`: the segment of `α` with the marks of
  `marking α`, a tree curve with marks `Fin 2 ⊕ Fin r`; forgetting the extra marks gives the
  segment back (`Floer.ThickenedTrajectory.reindex_inl_markedSegment`).
* `Floer.ThickenedTrajectory.equivTrajectoryOfEqEmpty`: for no data, the thickened trajectories
  are the Floer trajectories (`Floer.Trajectory`) broken at least as `𝔰`.
* `Floer.ThickenedTrajectory.Iso x y`: the isomorphisms of thickened trajectories, the arrows of
  a groupoid (`Floer.ThickenedTrajectory.toHom_id`, `Floer.ThickenedTrajectory.toHom_comp`,
  `Floer.ThickenedTrajectory.toHom_inv`): isomorphisms of the pre-trajectories that keep
  `start`, `stop` and `e`, and carry each extra mark to the extra mark of the same label.
* `Floer.ThickenedTrajectory.Iso.markingIso e α` and `Floer.ThickenedTrajectory.Iso.markedSegmentIso
  e α`: the restriction of an isomorphism to the segment of `α`, as an isomorphism of the curves
  marked by `marking α` and as an isomorphism of the marked segments; forgetting the extra marks
  gives the restriction of the isomorphism of domains
  (`Floer.ThickenedTrajectory.Iso.toIso_reindex_inl_markedSegmentIso`).
* `Floer.ThickenedTrajectory.Iso.sigma_mk_b_trans_φ` and `Floer.ThickenedTrajectory.Iso.b_eq`: an
  isomorphism keeps `b α` and `φ α`, which it therefore does not record.
* `Floer.ThickenedTrajectory.IsStable x`: stability, the finiteness of the group of automorphisms;
  it is invariant under isomorphism (`Floer.ThickenedTrajectory.isStable_iff_of_hom`), and for no
  data it is the stability of the Floer trajectory
  (`Floer.ThickenedTrajectory.isStable_iff_of_eq_empty`), since the isomorphisms are then those of
  the Floer trajectories (`Floer.ThickenedTrajectory.homEquivOfEqEmpty`).
* `Floer.thickenedModuli σ p q h 𝔰 A`: the thickened space, the isomorphism classes of stable
  thickened trajectories, with `Floer.thickenedModuli.mk`, `Floer.thickenedModuli.mk_eq_mk_iff`,
  `Floer.thickenedModuli.ind` and `Floer.thickenedModuli.lift`.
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

namespace PreTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : PreTrajectory σ p q)

/-- The map `(u, t, ℓ)` of a pre-trajectory (`PreTrajectory.map`), with its simplex coordinate
read in the coordinates of the face `e` of the `n`-simplex by `simplexFaceRetract e`, a map from
the punctured domain to `M × S¹ × ℝᵏ`. On the points whose simplex coordinate lies in the face,
this is the inverse of the face map (`simplexFaceRetract_simplexCoordsRestrict`). -/
def faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    M × AddCircle (1 : ℝ) × (Fin k → ℝ) :=
  (x.u z, (x.map z).2.1, simplexFaceRetract e ((x.map z).2.2 : Fin n → ℝ))

theorem faceMap_def {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    x.faceMap e z = (x.u z, (x.map z).2.1, simplexFaceRetract e ((x.map z).2.2 : Fin n → ℝ)) :=
  (rfl)

@[simp]
theorem fst_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    (x.faceMap e z).1 = x.u z :=
  (rfl)

@[simp]
theorem fst_snd_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    (x.faceMap e z).2.1 = (x.map z).2.1 :=
  (rfl)

@[simp]
theorem snd_snd_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (z : x.domain.punctured) :
    (x.faceMap e z).2.2 = simplexFaceRetract e ((x.map z).2.2 : Fin n → ℝ) :=
  (rfl)

/-- The map read through a face is continuous. -/
theorem continuous_faceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) : Continuous (x.faceMap e) :=
  x.continuous_u.prodMk (((continuous_snd.comp x.continuous_map).fst).prodMk
    ((contDiff_simplexFaceRetract e (k := 0)).continuous.comp
      (continuous_subtypeVal.comp (continuous_snd.comp x.continuous_map).snd)))

end PreTrajectory

/-! ### Thickened trajectories -/

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y ((SmoothForm.isSmoothForm ω).of_le (by simp))
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

/-- **A thickened Floer trajectory** ([Pardon2016], Definition 10.3.2) of type `(σ, p, q)` over a
stratum `𝔰` of the triple `trajectoryTriple hω harea hc σ p q h`, for a finite set `A` of indices
`α` of `Stratum.atlasIndex Abar 𝔰`, `Abar t = ThickeningDatum ω t.n`, each with its datum
`α.val.2` over the face `α.val.fst.val.e` of `σ`: a pre-trajectory with domain `D`, map `u` and
flow lines `ℓ i`, broken at least as `𝔰`, with, for each `α ∈ A`,

* punctures `start α < stop α` at which the orbits are the last and the first end of the place of
  `α`, read through `orbitGeneratorsSigmaEquiv`, since the orbits run from `q` at the puncture
  `0` to `p` at the last one; the segment of `α` is `D.segment (start α) (stop α) _`;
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

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the thickened
trajectories. -/
structure ThickenedTrajectory (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
    (h : n = 0 →
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
        ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea p <
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
        ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea q)
    (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h))
    (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)) : Type 1
    extends PreTrajectory σ p q where
  /-- The pre-trajectory is broken at least as the stratum. -/
  isBrokenAtLeast : toPreTrajectory.IsBrokenAtLeast 𝔰
  /-- The puncture at which the segment of a datum starts. -/
  start (α : A) : Fin (domain.length + 2)
  /-- The puncture at which the segment of a datum stops. -/
  stop (α : A) : Fin (domain.length + 2)
  start_lt_stop (α : A) : start α < stop α
  /-- The orbit at the start of the segment of a datum is the last end of its place, the generator
  over its last vertex: the orbits run from `q` to `p`. -/
  orbit_start (α : A) : orbit (start α) =
    orbitGeneratorsSigmaEquiv hω harea hc σ p q h ⟨α.val.place.e (Fin.last _), α.val.place.q⟩
  /-- The orbit at the stop of the segment of a datum is the first end of its place, the generator
  over its first vertex. -/
  orbit_stop (α : A) : orbit (stop α) =
    orbitGeneratorsSigmaEquiv hω harea hc σ p q h ⟨α.val.place.e 0, α.val.place.p⟩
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
  /-- **The perturbed Floer equation on the cylinders.** -/
  floerOperator_add_cylinder (i : Fin (domain.length + 1)) (z : ℝ × ℝ) :
    ω.floerOperator
        (fun z x ↦ (σ.J ((flowLine i).curve z.1)).toEndomorphism x)
        (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (flowLine i))
        (fun z ↦ u (domain.cylinderPoint i z)) z +
      ((∑ α : A, α.val.2.cylinderPerturbation (start_lt_stop α) (marking α) (e α) (φ α) u i z)
          (1, 0) +
        (σ.J ((flowLine i).curve z.1)).toEndomorphism (u (domain.cylinderPoint i z))
          ((∑ α : A, α.val.2.cylinderPerturbation (start_lt_stop α) (marking α) (e α) (φ α) u i z)
            (0, 1))) = 0
  /-- **The perturbed pseudoholomorphic equation on the spheres.** -/
  cauchyRiemannSection_add_sphere (v : domain.V) (hv : v ∉ range domain.cylinders)
    (z : OnePoint ℂ) :
    (cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J ((flowLine (domain.attachedIndex v)).curve
          (OnePoint.cylinderCoord (domain.attachmentPoint v)).1))
        (fun z ↦ u (domain.spherePoint hv z)) z :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (domain.spherePoint hv z))) +
      ∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z).toLinearMap
        ((σ.J ((flowLine (domain.attachedIndex v)).curve
          (OnePoint.cylinderCoord (domain.attachmentPoint v)).1)).almostComplexStructureAt
            (u (domain.spherePoint hv z))).toLinearMap
        (α.val.2.spherePerturbation (start_lt_stop α) (marking α) (e α) (φ α) u hv z) = 0

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h : n = 0 →
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p <
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q h 𝔰 A)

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

/-! #### No data -/

/-- For no data, the perturbed Floer equation on a cylinder is the Floer equation. -/
theorem floerOperator_cylinder_of_eq_empty (hA : A = ∅) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    ω.floerOperator
        (fun z y ↦ (σ.J ((x.flowLine i).curve z.1)).toEndomorphism y)
        (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (x.flowLine i))
        (fun z ↦ x.u (x.domain.cylinderPoint i z)) z = 0 := by
  subst hA
  simpa using x.floerOperator_add_cylinder i z

/-- For no data, the map is pseudoholomorphic on every sphere. -/
theorem isPseudoholomorphic_sphere_of_eq_empty (hA : A = ∅) (v : x.domain.V)
    (hv : v ∉ range x.domain.cylinders) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1))
      fun z ↦ x.u (x.domain.spherePoint hv z) := by
  subst hA
  refine (isPseudoholomorphic_iff_forall_cauchyRiemannSection_eq_zero
    ((x.contMDiff_sphere v hv).mdifferentiable (by simp))).2 fun z ↦ ?_
  have h0 := x.cauchyRiemannSection_add_sphere v hv z
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
  exact ContinuousLinearMap.coe_injective h0

/-- **For no data, a thickened trajectory is a Floer trajectory**: the Floer trajectory with the
same pre-trajectory, which solves the unperturbed equations. -/
def toTrajectoryOfEqEmpty (hA : A = ∅) : Trajectory σ p q where
  toPreTrajectory := x.toPreTrajectory
  floerOperator_cylinder := x.floerOperator_cylinder_of_eq_empty hA
  isPseudoholomorphic_sphere := x.isPseudoholomorphic_sphere_of_eq_empty hA

@[simp]
theorem toPreTrajectory_toTrajectoryOfEqEmpty (hA : A = ∅) :
    (x.toTrajectoryOfEqEmpty hA).toPreTrajectory = x.toPreTrajectory :=
  (rfl)

end ThickenedTrajectory

namespace Trajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h : n = 0 →
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p <
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}

/-- A Floer trajectory broken at least as `𝔰` is a thickened trajectory for no data: the
equations lose their perturbation terms, and every condition on the data is empty. -/
def toThickenedTrajectory (y : Trajectory σ p q) (hy : y.toPreTrajectory.IsBrokenAtLeast 𝔰) :
    ThickenedTrajectory σ p q h 𝔰 ∅ where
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
  floerOperator_add_cylinder i z := by
    simpa using y.floerOperator_cylinder i z
  cauchyRiemannSection_add_sphere v hv z := by
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have h0 := (isPseudoholomorphic_iff_forall_cauchyRiemannSection_eq_zero
      ((y.contMDiff_sphere v hv).mdifferentiable (by simp))).1 (y.isPseudoholomorphic_sphere v hv) z
    rw [h0]
    rfl

@[simp]
theorem toPreTrajectory_toThickenedTrajectory (y : Trajectory σ p q)
    (hy : y.toPreTrajectory.IsBrokenAtLeast 𝔰) :
    (y.toThickenedTrajectory hy).toPreTrajectory = y.toPreTrajectory :=
  (rfl)

end Trajectory

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h : n = 0 →
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p <
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}

/-- Two thickened trajectories for no data with the same pre-trajectory are equal: all their
other data are indexed by the empty set. -/
theorem ext_of_eq_empty {x y : ThickenedTrajectory σ p q h 𝔰 ∅}
    (hxy : x.toPreTrajectory = y.toPreTrajectory) : x = y := by
  cases x; cases y; cases hxy
  congr <;> first
    | (funext α; exact isEmptyElim α)
    | (apply Function.hfunext rfl; intro α; exact isEmptyElim α)

/-- **For no data, the thickened trajectories are the Floer trajectories broken at least as
`𝔰`**: a thickened trajectory has its pre-trajectory, which solves the unperturbed equations,
and a Floer trajectory broken at least as `𝔰` is a thickened trajectory with no data. -/
def equivTrajectoryOfEqEmpty :
    ThickenedTrajectory σ p q h 𝔰 ∅ ≃ {y : Trajectory σ p q // y.toPreTrajectory.IsBrokenAtLeast 𝔰}
    where
  toFun x := ⟨x.toTrajectoryOfEqEmpty rfl, x.isBrokenAtLeast⟩
  invFun y := y.val.toThickenedTrajectory y.property
  left_inv _ := ext_of_eq_empty rfl
  right_inv _ := rfl

@[simp]
theorem toPreTrajectory_equivTrajectoryOfEqEmpty (x : ThickenedTrajectory σ p q h 𝔰 ∅) :
    (equivTrajectoryOfEqEmpty x).val.toPreTrajectory = x.toPreTrajectory :=
  (rfl)

@[simp]
theorem toPreTrajectory_equivTrajectoryOfEqEmpty_symm
    (y : {y : Trajectory σ p q // y.toPreTrajectory.IsBrokenAtLeast 𝔰}) :
    (equivTrajectoryOfEqEmpty.symm y).toPreTrajectory = y.val.toPreTrajectory :=
  (rfl)

/-! #### Isomorphisms -/

variable {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- **An isomorphism of thickened trajectories** `x ⟶ y`, an arrow of the groupoid of thickened
trajectories: an isomorphism `toHom` of the underlying pre-trajectories (`PreTrajectory.Iso`)
that keeps the punctures `start α` and `stop α` of each datum, so that it restricts to an
isomorphism of the segments (`TrajectoryDomain.segmentIso`), keeps the vector `e α`, and carries
the extra mark of each label `k` of `marking α` of `x` to the extra mark of the same label of
`y`; it carries the two marks of the segment to those of `y` by itself.

It permutes no label ([Pardon2016], Definition 10.3.2): the arrows of `StableMap.ThickenedMap`
may permute the extra marks, through the isomorphisms `φ α` of that structure, but here each
`φ α` keeps every label (`perm_φ_eq_one`), and the group `Γ_I` acts on thickened trajectories by
relabelling the marks, not through their isomorphisms. An isomorphism does not record `b α` and
`φ α`: it keeps them (`Iso.sigma_mk_b_trans_φ`, `Iso.b_eq`). Pardon asks for `φ α = φ' α ∘ ι`
instead of the condition on the extra marks, which that equation implies and here gives back; and
his segments are fixed by the breaking, where here `start α` and `stop α` are data, which the
isomorphism keeps.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the
isomorphisms of thickened trajectories. -/
@[ext]
structure Iso (x y : ThickenedTrajectory σ p q h 𝔰 A) : Type where
  /-- The isomorphism of the underlying pre-trajectories. -/
  toHom : x.toPreTrajectory ⟶ y.toPreTrajectory
  /-- The isomorphism keeps the puncture at which the segment of each datum starts. -/
  val_start (α : A) : (y.start α : ℕ) = x.start α
  /-- The isomorphism keeps the puncture at which the segment of each datum stops. -/
  val_stop (α : A) : (y.stop α : ℕ) = x.stop α
  /-- The isomorphism keeps the vector of the obstruction space of each datum. -/
  e_eq (α : A) : y.e α = x.e α
  /-- The isomorphism carries each extra mark of each datum to the extra mark of `y` of the same
  label. -/
  domainIso_segmentIncl_marking_point_inr (α : A) (k : Fin α.val.2.r) :
    PreTrajectory.Iso.domainIso toHom
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))) =
      y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
        ((y.marking α).point (.inr k))

section Groupoid

variable {x y z : ThickenedTrajectory σ p q h 𝔰 A}

/-- **The groupoid of thickened trajectories**: its arrows `x ⟶ y` are the isomorphisms
`ThickenedTrajectory.Iso x y`, with the identities, composites and inverses of the isomorphisms
of the underlying pre-trajectories (`toHom_id`, `toHom_comp`, `toHom_inv`), which act on the
domains by the identities, composites and inverses of the isomorphisms of domains
(`PreTrajectory.domainIso_id`, `PreTrajectory.domainIso_comp`,
`PreTrajectory.domainIso_inv`). -/
instance : Groupoid.{0} (ThickenedTrajectory σ p q h 𝔰 A) where
  Hom := Iso
  id x := ⟨𝟙 x.toPreTrajectory, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by simp⟩
  comp e e' := ⟨e.toHom ≫ e'.toHom, fun α ↦ (e'.val_start α).trans (e.val_start α),
    fun α ↦ (e'.val_stop α).trans (e.val_stop α), fun α ↦ (e'.e_eq α).trans (e.e_eq α),
    fun α k ↦ by
      rw [PreTrajectory.domainIso_comp, AuxiliaryIso.trans_apply,
        e.domainIso_segmentIncl_marking_point_inr, e'.domainIso_segmentIncl_marking_point_inr]⟩
  inv e := ⟨inv e.toHom, fun α ↦ (e.val_start α).symm, fun α ↦ (e.val_stop α).symm,
    fun α ↦ (e.e_eq α).symm, fun α k ↦ by
      rw [PreTrajectory.domainIso_inv, ← e.domainIso_segmentIncl_marking_point_inr,
        AuxiliaryIso.symm_apply_apply]⟩
  id_comp e := Iso.ext (Category.id_comp e.toHom)
  comp_id e := Iso.ext (Category.comp_id e.toHom)
  assoc e e' e'' := Iso.ext (Category.assoc e.toHom e'.toHom e''.toHom)
  inv_comp e := Iso.ext (IsIso.inv_hom_id e.toHom)
  comp_inv e := Iso.ext (IsIso.hom_inv_id e.toHom)

/-- Two arrows of thickened trajectories are equal when they act in the same way on the domains:
an arrow is determined by its isomorphism of pre-trajectories. -/
@[ext]
theorem hom_ext {e e' : x ⟶ y}
    (h : PreTrajectory.Iso.domainIso (Iso.toHom e) = PreTrajectory.Iso.domainIso (Iso.toHom e')) :
    e = e' :=
  Iso.ext (PreTrajectory.hom_ext h)

variable (x) in
/-- The identity of a thickened trajectory is that of its pre-trajectory. -/
@[simp]
theorem toHom_id : Iso.toHom (𝟙 x) = 𝟙 x.toPreTrajectory :=
  (rfl)

/-- A composite of arrows of thickened trajectories is the composite of their isomorphisms of
pre-trajectories. -/
@[simp]
theorem toHom_comp (e : x ⟶ y) (e' : y ⟶ z) :
    Iso.toHom (e ≫ e') = Iso.toHom e ≫ Iso.toHom e' :=
  (rfl)

/-- The inverse of an arrow of thickened trajectories is the inverse of its isomorphism of
pre-trajectories. -/
@[simp]
theorem toHom_inv (e : x ⟶ y) : Iso.toHom (inv e) = inv (Iso.toHom e) := by
  rw [← Groupoid.inv_eq_inv]
  -- `Groupoid.inv e` is the field `inv` of the instance above, whose `toHom` is the inverse.
  rfl

end Groupoid

/-! #### The restriction of an isomorphism to the marked segments -/

namespace Iso

variable {x y z : ThickenedTrajectory σ p q h 𝔰 A}

/-- **The restriction of an isomorphism of thickened trajectories to the segment of a datum**,
as an isomorphism from the segment marked by `marking α` of `x` to the segment marked by
`marking α` of `y`, which keeps the label of every mark: the restriction of the isomorphism of
domains (`TrajectoryDomain.segmentIso`), with the identity permutation. -/
def markingIso (e : x.Iso y) (α : A) :
    AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (y.marking α) where
  toIso := (TrajectoryDomain.segmentIso (x.start α) (x.stop α)
    (PreTrajectory.Iso.domainIso e.toHom) (x.start_lt_stop α) (y.start α) (y.stop α)
    (y.start_lt_stop α) (e.val_start α) (e.val_stop α)).toIso
  perm := Equiv.refl _
  apply_inl' l := by
    rw [x.marking_point_inl, y.marking_point_inl, AuxiliaryIso.coe_toIso]
    exact StableCurve.TreeCurve.Iso.apply_point _ l
  apply_inr' k := y.domain.injective_segmentIncl (y.start_lt_stop α) <| by
    rw [AuxiliaryIso.coe_toIso, TrajectoryDomain.segmentIncl_segmentIso_apply,
      e.domainIso_segmentIncl_marking_point_inr, Equiv.refl_apply]

/-- The isomorphism of nodal curves of the restriction of an isomorphism to the segment of a datum
is that of the restriction of the isomorphism of domains. -/
theorem toIso_markingIso (e : x.Iso y) (α : A) :
    (e.markingIso α).toIso = (TrajectoryDomain.segmentIso (x.start α) (x.stop α)
      (PreTrajectory.Iso.domainIso e.toHom) (x.start_lt_stop α) (y.start α) (y.stop α)
      (y.start_lt_stop α) (e.val_start α) (e.val_stop α)).toIso :=
  (rfl)

/-- The restriction of an isomorphism to the segment of a datum acts as the restriction of the
isomorphism of domains. -/
theorem coe_markingIso (e : x.Iso y) (α : A) :
    ⇑(e.markingIso α) = TrajectoryDomain.segmentIso (x.start α) (x.stop α)
      (PreTrajectory.Iso.domainIso e.toHom) (x.start_lt_stop α) (y.start α) (y.stop α)
      (y.start_lt_stop α) (e.val_start α) (e.val_stop α) :=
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
      PreTrajectory.Iso.domainIso e.toHom
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) w) := by
  rw [coe_markingIso, TrajectoryDomain.segmentIncl_segmentIso_apply]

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

/-- The restriction of an isomorphism to the marked segment of a datum acts as its restriction
to the segment. -/
@[simp]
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
        (PreTrajectory.Iso.domainIso e.toHom) (x.start_lt_stop α) (y.start α) (y.stop α)
        (y.start_lt_stop α) (e.val_start α) (e.val_stop α)).toIso := by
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

end Iso

/-! #### Stability -/

section Stability

variable (x : ThickenedTrajectory σ p q h 𝔰 A)

/-- **A stable thickened trajectory**: its group of automorphisms, the arrows `x ⟶ x` of the
groupoid of thickened trajectories (`ThickenedTrajectory.Iso x x`), is finite, as a trajectory is
stable when it has finitely many automorphisms (`Trajectory.isStable_iff_finite_aut`). -/
def IsStable : Prop :=
  Finite (Aut x)

theorem isStable_def : x.IsStable ↔ Finite (Aut x) :=
  .rfl

/-- A thickened trajectory is stable exactly when it has finitely many isomorphisms to itself. -/
theorem isStable_iff_finite_iso : x.IsStable ↔ Finite (x.Iso x) :=
  (Aut.isoEquiv.trans (Groupoid.isoEquivHom x x)).finite_iff

/-- **Stability is invariant under isomorphism.** -/
theorem isStable_iff_of_hom {y : ThickenedTrajectory σ p q h 𝔰 A} (e : x ⟶ y) :
    x.IsStable ↔ y.IsStable :=
  (asIso e).finite_aut_iff

/-- A thickened trajectory isomorphic to a stable one is stable. -/
theorem IsStable.of_iso {y : ThickenedTrajectory σ p q h 𝔰 A} (hx : x.IsStable) (e : x ⟶ y) :
    y.IsStable :=
  (x.isStable_iff_of_hom e).1 hx

end Stability

/-! #### Isomorphisms for no data -/

/-- **For no data, the isomorphisms of thickened trajectories are those of the Floer
trajectories**: an isomorphism of thickened trajectories is an isomorphism of the underlying
pre-trajectories, and every condition on the data is empty. -/
def homEquivOfEqEmpty (x y : ThickenedTrajectory σ p q h 𝔰 ∅) :
    (x ⟶ y) ≃ (x.toTrajectoryOfEqEmpty rfl ⟶ y.toTrajectoryOfEqEmpty rfl) where
  toFun e := Iso.toHom e
  invFun f := (⟨f, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩ : x.Iso y)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Floer trajectory of the thickened trajectory for no data of a Floer trajectory is that
trajectory. -/
@[simp]
theorem toTrajectoryOfEqEmpty_toThickenedTrajectory (y : Trajectory σ p q)
    (hy : y.toPreTrajectory.IsBrokenAtLeast 𝔰) :
    (y.toThickenedTrajectory (h := h) hy).toTrajectoryOfEqEmpty rfl = y :=
  (rfl)

/-- For no data, a thickened trajectory is stable exactly when its Floer trajectory is. -/
theorem isStable_iff_of_eq_empty (x : ThickenedTrajectory σ p q h 𝔰 ∅) :
    x.IsStable ↔ (x.toTrajectoryOfEqEmpty rfl).IsStable := by
  rw [isStable_iff_finite_iso, Trajectory.isStable_iff_finite_aut,
    (Aut.isoEquiv.trans (Groupoid.isoEquivHom _ _)).finite_iff]
  exact (homEquivOfEqEmpty x x).finite_iff

end ThickenedTrajectory

/-! ### The thickened spaces -/

/-- **The thickened space of Floer trajectories** of type `(σ, p, q)` over the stratum `𝔰`, for a
finite set `A` of data: the isomorphism classes of stable thickened trajectories, the quotient of
the stable thickened trajectories by isomorphism in the groupoid of thickened trajectories
(`CategoryTheory.isIsomorphicSetoid`), as `trajectoryModuli` is for trajectories. It lives in
`Type 1`, since a thickened trajectory carries the types of components and nodes of its domain.
For no data, it is the set of classes of stable trajectories broken at least as `𝔰`
(`thickenedModuli.equivOfEqEmpty`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the thickened
spaces, as sets without their topology. -/
def thickenedModuli (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
    (h : n = 0 →
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
        ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea p <
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
        ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea q)
    (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h))
    (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)) : Type 1 :=
  Quotient ((isIsomorphicSetoid (ThickenedTrajectory σ p q h 𝔰 A)).comap
    (Subtype.val : {x : ThickenedTrajectory σ p q h 𝔰 A // x.IsStable} → _))

namespace thickenedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h : n = 0 →
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p <
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- The class of a stable thickened trajectory in the thickened space. -/
def mk (x : ThickenedTrajectory σ p q h 𝔰 A) (hx : x.IsStable) : thickenedModuli σ p q h 𝔰 A :=
  Quotient.mk _ ⟨x, hx⟩

/-- **Equality of classes.** Two stable thickened trajectories have the same class exactly when
they are isomorphic. -/
theorem mk_eq_mk_iff {x y : ThickenedTrajectory σ p q h 𝔰 A} (hx : x.IsStable)
    (hy : y.IsStable) : mk x hx = mk y hy ↔ Nonempty (x ⟶ y) :=
  Quotient.eq.trans ((Setoid.comap_rel _ _ _ _).trans Groupoid.isIsomorphic_iff_nonempty_hom)

/-- Isomorphic stable thickened trajectories have the same class. -/
theorem mk_eq_mk_of_iso {x y : ThickenedTrajectory σ p q h 𝔰 A} (hx : x.IsStable)
    (hy : y.IsStable) (e : x ⟶ y) : mk x hx = mk y hy :=
  (mk_eq_mk_iff hx hy).2 ⟨e⟩

/-- **Induction on classes**: a property of all points of the thickened space holds once it
holds for the class of each stable thickened trajectory. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : thickenedModuli σ p q h 𝔰 A → Prop} (hmk : ∀ x hx, motive (mk x hx))
    (c : thickenedModuli σ p q h 𝔰 A) : motive c :=
  Quotient.ind (fun x ↦ hmk x.val x.property) c

/-- Every point of the thickened space is the class of a stable thickened trajectory. -/
theorem exists_mk_eq (c : thickenedModuli σ p q h 𝔰 A) : ∃ x hx, mk x hx = c :=
  ind (fun x hx ↦ ⟨x, hx, rfl⟩) c

/-- **Functions on the thickened space**, from functions on stable thickened trajectories that
take the same value at isomorphic ones. -/
def lift {β : Sort*} (f : ∀ x : ThickenedTrajectory σ p q h 𝔰 A, x.IsStable → β)
    (hf : ∀ x y hx hy, (x ⟶ y) → f x hx = f y hy) : thickenedModuli σ p q h 𝔰 A → β :=
  Quotient.lift (fun x ↦ f x.val x.property) fun x y ⟨e⟩ ↦
    hf x.val y.val x.property y.property e.hom

/-- The function `lift f hf` takes the value `f x hx` at the class of `x`. -/
@[simp]
theorem lift_mk {β : Sort*} (f : ∀ x : ThickenedTrajectory σ p q h 𝔰 A, x.IsStable → β)
    (hf : ∀ x y hx hy, (x ⟶ y) → f x hx = f y hy) (x : ThickenedTrajectory σ p q h 𝔰 A)
    (hx : x.IsStable) : lift f hf (mk x hx) = f x hx :=
  (rfl)

/-! #### No data -/

/-- **For no data, the thickened space maps to the moduli space of trajectories**: the class of
a stable thickened trajectory goes to the class of its Floer trajectory, which is stable
(`ThickenedTrajectory.isStable_iff_of_eq_empty`). The map is injective
(`toTrajectoryModuli_injective`), with image the classes of the stable trajectories broken at
least as `𝔰` (`range_toTrajectoryModuli`). -/
def toTrajectoryModuli : thickenedModuli σ p q h 𝔰 ∅ → trajectoryModuli σ p q :=
  lift (fun x hx ↦ trajectoryModuli.mk (x.toTrajectoryOfEqEmpty rfl)
      ((x.isStable_iff_of_eq_empty).1 hx))
    fun x y _ _ e ↦ trajectoryModuli.mk_eq_mk_of_iso _ _ (x.homEquivOfEqEmpty y e)

@[simp]
theorem toTrajectoryModuli_mk (x : ThickenedTrajectory σ p q h 𝔰 ∅) (hx : x.IsStable) :
    toTrajectoryModuli (mk x hx) =
      trajectoryModuli.mk (x.toTrajectoryOfEqEmpty rfl) ((x.isStable_iff_of_eq_empty).1 hx) :=
  lift_mk _ _ x hx

/-- For no data, two stable thickened trajectories whose Floer trajectories are isomorphic are
isomorphic, so the map to the moduli space of trajectories is injective. -/
theorem toTrajectoryModuli_injective :
    Function.Injective (toTrajectoryModuli : thickenedModuli σ p q h 𝔰 ∅ → _) := by
  intro c c'
  induction c with | hmk x hx => ?_
  induction c' with | hmk y hy => ?_
  rw [toTrajectoryModuli_mk, toTrajectoryModuli_mk, trajectoryModuli.mk_eq_mk_iff,
    mk_eq_mk_iff]
  exact fun ⟨e⟩ ↦ ⟨(x.homEquivOfEqEmpty y).symm e⟩

/-- For no data, the image of the thickened space in the moduli space of trajectories is the set
of classes of the stable trajectories broken at least as `𝔰`. -/
theorem range_toTrajectoryModuli :
    range (toTrajectoryModuli : thickenedModuli σ p q h 𝔰 ∅ → _) =
      {c | ∃ y hy, y.toPreTrajectory.IsBrokenAtLeast 𝔰 ∧ trajectoryModuli.mk y hy = c} := by
  ext c
  constructor
  · rintro ⟨c, rfl⟩
    induction c with
    | hmk x hx => exact ⟨_, _, x.isBrokenAtLeast, (toTrajectoryModuli_mk x hx).symm⟩
  · rintro ⟨y, hy, hb, rfl⟩
    let x := y.toThickenedTrajectory (h := h) hb
    refine ⟨mk x ((x.isStable_iff_of_eq_empty).2 ?_), ?_⟩
    · rwa [ThickenedTrajectory.toTrajectoryOfEqEmpty_toThickenedTrajectory]
    · simp only [x, toTrajectoryModuli_mk,
        ThickenedTrajectory.toTrajectoryOfEqEmpty_toThickenedTrajectory]

/-- **For no data, the thickened space is the space of classes of stable trajectories broken at
least as `𝔰`**: the map to the moduli space of trajectories is a bijection onto these classes. -/
def equivOfEqEmpty : thickenedModuli σ p q h 𝔰 ∅ ≃
    {c : trajectoryModuli σ p q //
      ∃ y hy, y.toPreTrajectory.IsBrokenAtLeast 𝔰 ∧ trajectoryModuli.mk y hy = c} :=
  (Equiv.ofInjective _ toTrajectoryModuli_injective).trans
    (Equiv.subtypeEquivRight fun c ↦ by rw [range_toTrajectoryModuli, mem_ofPred_eq])

@[simp]
theorem coe_equivOfEqEmpty (c : thickenedModuli σ p q h 𝔰 ∅) :
    (equivOfEqEmpty c : trajectoryModuli σ p q) = toTrajectoryModuli c := by
  rw [equivOfEqEmpty, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, Equiv.ofInjective_apply]

end thickenedModuli

end Floer

end SymplecticGeometry

end
