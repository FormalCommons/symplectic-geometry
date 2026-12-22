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

open AlgebraicTopology HomotopyGroup TauCeti TauCeti.NodalGluing Set
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

/-! ### The face of the place of an index -/

namespace Stratum.atlasIndex

variable {Z : SemiSSet} {P : Generators Z} {t : Triple P} {Abar : Triple P → Type*}
  {s : Stratum t}

/-- The face of the simplex of `t` at the place of an index `a`, as a map from the vertices of
the simplex of the triple of the place: the embedding `e` of the place, read on `Fin (k + 1)`
for `k` the dimension of that triple. -/
def faceEmb (a : atlasIndex Abar s) : Fin (a.fst.val.triple.n + 1) → Fin (t.n + 1) :=
  fun j ↦ a.fst.val.e (Fin.cast (congrArg (· + 1) a.fst.val.n_triple) j)

theorem faceEmb_apply (a : atlasIndex Abar s) (j : Fin (a.fst.val.triple.n + 1)) :
    a.faceEmb j = a.fst.val.e (Fin.cast (congrArg (· + 1) a.fst.val.n_triple) j) :=
  (rfl)

end Stratum.atlasIndex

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
`α.val.2` over the face `α.val.faceEmb` of `σ`: a pre-trajectory with domain `D`, map `u` and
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
      fun z ↦ toPreTrajectory.faceMap α.val.faceEmb (domain.cylinderPoint i z)
  /-- On a sphere of the segment of a datum, the map read through the face of its place is
  transverse to its divisor. -/
  isTransverse_sphere (α : A) (v : domain.V) (hv : v ∉ range domain.cylinders)
    (hvs : v ∈ domain.segmentSet (start α) (stop α)) :
    IsTransverse 𝓘(ℝ, ℂ) I α.val.2.divisor
      fun z ↦ toPreTrajectory.faceMap α.val.faceEmb (domain.spherePoint hv z)
  /-- The points of the segment of a datum in the punctured domain that the map, read through
  the face of its place, sends into its divisor are exactly its extra marks. -/
  mem_divisor_iff (α : A) (z : domain.punctured)
    (hz : (z : GluedCurve domain.data) ∈ Quotient.mk (gluedRelSetoid domain.data) ''
      range (domain.segmentIncl (start α) (stop α) (start_lt_stop α))) :
    toPreTrajectory.faceMap α.val.faceEmb z ∈ simplexIncl M _ '' α.val.2.divisor ↔
      ∃ k, (z : GluedCurve domain.data) = Quotient.mk (gluedRelSetoid domain.data)
        (domain.segmentIncl (start α) (stop α) (start_lt_stop α) ((marking α).point (.inr k)))
  /-- The closure of the image of the segment of a datum, read through the face of its place,
  misses its essential boundary. -/
  disjoint_closure_essBoundary (α : A) :
    Disjoint (closure (toPreTrajectory.faceMap α.val.faceEmb ''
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
its two marks and the extra marks of `α`, a tree curve with marks `Fin 2 ⊕ Fin r`. -/
def markedSegment (α : A) : StableCurve.TreeCurve (Fin 2 ⊕ Fin α.val.2.r) :=
  (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).toTreeCurve.withMarking
    (x.marking α)

theorem markedSegment_def (α : A) :
    x.markedSegment α =
      (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).toTreeCurve.withMarking
        (x.marking α) :=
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
  start α := absurd α.property (Finset.notMem_empty _)
  stop α := absurd α.property (Finset.notMem_empty _)
  start_lt_stop α := absurd α.property (Finset.notMem_empty _)
  orbit_start α := absurd α.property (Finset.notMem_empty _)
  orbit_stop α := absurd α.property (Finset.notMem_empty _)
  marking α := absurd α.property (Finset.notMem_empty _)
  marking_point_inl α := absurd α.property (Finset.notMem_empty _)
  isTransverse_cylinder α := absurd α.property (Finset.notMem_empty _)
  isTransverse_sphere α := absurd α.property (Finset.notMem_empty _)
  mem_divisor_iff α := absurd α.property (Finset.notMem_empty _)
  disjoint_closure_essBoundary α := absurd α.property (Finset.notMem_empty _)
  e α := absurd α.property (Finset.notMem_empty _)
  b α := absurd α.property (Finset.notMem_empty _)
  φ α := absurd α.property (Finset.notMem_empty _)
  perm_φ_eq_one α := absurd α.property (Finset.notMem_empty _)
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
  revert hxy
  obtain ⟨P, _, s, t, _, _, _, m, _, _, _, _, _, e, b, φ, _, _, _⟩ := x
  obtain ⟨P', _, s', t', _, _, _, m', _, _, _, _, _, e', b', φ', _, _, _⟩ := y
  rintro rfl
  obtain rfl : s = s' := funext fun α ↦ absurd α.property (Finset.notMem_empty _)
  obtain rfl : t = t' := funext fun α ↦ absurd α.property (Finset.notMem_empty _)
  obtain rfl : m = m' := funext fun α ↦ absurd α.property (Finset.notMem_empty _)
  obtain rfl : e = e' := funext fun α ↦ absurd α.property (Finset.notMem_empty _)
  obtain rfl : b = b' := funext fun α ↦ absurd α.property (Finset.notMem_empty _)
  obtain rfl : φ = φ' := funext fun α ↦ absurd α.property (Finset.notMem_empty _)
  rfl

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

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
