/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.MarkVelocity
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Trivialization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Deriv.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.LinearAlgebra.Pi

/-!
# The derivative of the mark terms on a cylinder along a variation

On the cylinder `i` of a thickened Floer trajectory `x`, at the point of coordinates `z`, the
regular terms of the data are the frozen terms plus the mark terms
`Floer.ThickenedTrajectory.markTerm`, read on the cylinder
(`Floer.TrajectoryDomain.segmentCylinderTerm`). In the thickened operator the sum `T` of these
terms enters as `T (1, 0) + J (T (0, 1))`, with `J` the structure of the flow line of the cylinder
at `z.1`. Along a variation `v` of `x`, this file computes the derivative at `τ = 0` of this
expression for the mark terms of the vectors `v.e τ α`, for the map `v.u τ`, at the target point
`γ τ = v.u τ (cylinderPoint i z)`, with the structure frozen at that of `x.flowLine i`: it is the
same expression for the mark terms of the vectors `x.e α` in the direction of the velocity of the
motion of the extra marks (`Floer.ThickenedTrajectory.Variation.hasMFDerivAt_markDirection`), the
mark term in a direction `Floer.ThickenedTrajectory.markTermIn`. This is the piece of the
comparison of the cylinder linearization with Tau Ceti's covariant Floer linearization that the
motion of the marks gives ([Pardon2016], §10 and Appendix C). It is the counterpart on the
cylinders of `Sobolev/SphereMarkDeriv.lean`.

## Main definitions

* `Floer.ThickenedTrajectory.cylinderMarkLinearMap`: the expression above as a linear map of the
  tangent vectors at the extra marks and of the directions of the starting points of the flow
  lines, composed from `Floer.TrajectoryDomain.segmentCylinderTermLinearMap` and
  `Floer.ThickenedTrajectory.markVelocity`.
* `Floer.ThickenedTrajectory.cylinderMarkL`: the same map as a continuous linear map, with its
  values read in `E`, so that it has an operator norm.

## Main results

* `Floer.ThickenedTrajectory.contMDiff_cylinderMarkL_tangentBundle`: for fixed `P`, the vector
  `cylinderMarkL w i z P` at the point `x.u (cylinderPoint i z)` is smooth in `z` as a map into
  the tangent bundle of `M`. Each reading of a mark term on a fixed vector is smooth jointly in
  `z` and the target point
  (`Floer.ThickenedTrajectory.contMDiff_uncurry_segmentCylinderTerm_markTermIn_tangentBundle`),
  so the combination with the structure along the flow line is too
  (`Floer.JHSimplex.contMDiff_sum_add_toEndomorphism_J_flowLine`), and the target point is the
  smooth map of the cylinder (`Floer.PreTrajectory.contMDiff_cylinderMap`).
* `Floer.ThickenedTrajectory.eventually_cylinderMarkL_eq_zero_atTop`,
  `Floer.ThickenedTrajectory.eventually_cylinderMarkL_eq_zero_atBot`: `cylinderMarkL w i (s, t)`
  is the zero map for `s` large and for `s` small enough, for every `t`. The points `∞` and `0` of
  a cylinder are nodes or marks of each segment that contains it, and the mark terms vanish near
  those (`Floer.ThickenedTrajectory.eventually_markTermIn_eq_zero_of_notMem_punctured`), so
  `Floer.TrajectoryDomain.eventually_segmentCylinderTerm_eq_zero` applies
  (`Floer.ThickenedTrajectory.eventually_cylinderMarkL_eq_zero`, for any filter of coordinates
  converging to such a point).
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_trivializationAt_segmentCylinderTerm`: the
  mark term of one datum, read on the cylinder in the trivialization at `γ 0`, as a continuous
  linear map on `ℝ × ℝ`, vanishes at `0` and has there the derivative given by its mark term in
  the direction of the motion of the marks.
* `Floer.ThickenedTrajectory.Variation.hasDerivAt_trivializationAt_cylinderMarkTerms`: the fibre
  coordinate of the family in the trivialization of the tangent bundle of `M` at `γ 0` has at `0`
  the derivative described above, read at `γ 0`; in particular it is differentiable at `0`, which
  `TauCeti.sectionLinearization_add` asks for to split the linearization of a sum.
* `Floer.ThickenedTrajectory.Variation.sectionLinearization_cylinderMarkTerms`: the linearization
  `TauCeti.sectionLinearization` of the family along `γ`, on the unit tangent vector of `ℝ` at
  `0`, is `cylinderMarkL` on the variation of `v.u` at the extra marks and on `deriv v.χ 0`
  (`Floer.ThickenedTrajectory.Variation.markVelocity_eq`).

## Proof

The family of mark terms vanishes at `τ = 0`, since the marks do not move at `x`
(`markTerm_self`), so its derivative needs no connection. Read in the trivialization at `γ 0`,
the mark terms of a datum on a cylinder of its segment are the mark terms at the point
`Complex.cylinderExp z` of the segment, composed with `OnePoint.cylinderExpDeriv z`, and their
derivative is that of `Floer.ThickenedTrajectory.Variation.hasDerivAt_markTerm_e`; off the
segment they vanish. The structure read in tangent coordinates at `γ 0` is continuous in `τ`
(`Floer.JHSimplex.continuousAt_inCoordinates_toEndomorphism_J`), so
`SymplecticGeometry.hasDerivAt_trivializationAt_sum_apply_add_apply` applies with `Φ τ` that
structure at `γ τ`: since the terms vanish at `0`, the motion of the structure does not enter.
This follows the proofs of
`Floer.ThickenedTrajectory.Variation.sectionLinearization_movingCylinderOperator` and of
`Floer.ThickenedTrajectory.Variation.hasDerivAt_sectionInChart_sphereMarkTerms`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup TauCeti Filter
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

variable (x) in
/-- **The mark terms in the direction of the velocity of the marks, as a linear map.** On the
cylinder `i` at the point of coordinates `z`, with `y = x.u (cylinderPoint i z)` and `J_y` the
structure of `x.flowLine i` at `z.1` there: the real linear map of the tangent vectors `vs` of `M`
at the values of `x.u` at the extra marks, read in `E`, and of the directions `ċ` of the starting
points of the flow lines, to the tangent space of `M` at `y`, whose value is
`T (1, 0) + J_y (T (0, 1))`, where `T` is the sum over the data `α` of the readings on the
cylinder (`TrajectoryDomain.segmentCylinderTermLinearMap`) of the mark terms of `x.e α` in the
directions `markVelocity x α (vs, ċ)`. -/
def cylinderMarkLinearMap (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    ((x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) →ₗ[ℝ]
      TangentSpace I (x.u (x.domain.cylinderPoint i z)) :=
  (LinearMap.applyₗ ((1, 0) : ℝ × ℝ) +
      ((σ.J ((x.flowLine i).curve z.1)).toEndomorphism
        (x.u (x.domain.cylinderPoint i z))).toLinearMap ∘ₗ LinearMap.applyₗ ((0, 1) : ℝ × ℝ)) ∘ₗ
    ∑ α : A, x.domain.segmentCylinderTermLinearMap (x.start_lt_stop α) i z ∘ₗ
      (LinearMap.pi fun z' ↦ ContinuousLinearMap.coeLM ℝ ∘ₗ
        (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))).toLinearMap) ∘ₗ
      x.markVelocity α

variable (x) in
@[simp]
theorem cylinderMarkLinearMap_apply (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)
    (P : (x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) :
    x.cylinderMarkLinearMap w i z P =
      (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
            (x.markVelocity α P)).toLinearMap) i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
          ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
              (x.markVelocity α P)).toLinearMap) i z) (0, 1)) := by
  simp [cylinderMarkLinearMap, LinearMap.coe_pi]

variable (x) in
/-- **The mark terms in the direction of the velocity of the marks, as a continuous linear map**
(`cylinderMarkLinearMap`). On the cylinder `i` at the point of coordinates `z`, with
`y = x.u (cylinderPoint i z)` and `J_y` the structure of `x.flowLine i` at `z.1` there: the
continuous linear map of the tangent vectors `vs` of `M` at the values of `x.u` at the extra marks
and of the directions `ċ` of the starting points of the flow lines whose value is
`T (1, 0) + J_y (T (0, 1))`, where `T` is the sum over the data `α` of the readings on the
cylinder of the mark terms of `x.e α` in the directions `markVelocity x α (vs, ċ)`. The vectors
`vs` and the value are read in `E`, which is each tangent space of `M` by definition, so that the
map has an operator norm. -/
def cylinderMarkL (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) : ((x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) →L[ℝ] E :=
  -- The mark terms act on the tangent spaces, which are `E` only by definition, so the map is
  -- built into the tangent space at `y` and its type is then given.
  show _ →L[ℝ] E from LinearMap.toContinuousLinearMap (x.cylinderMarkLinearMap w i z)

variable (x) in
/-- The value of the mark terms in the direction of the velocity of the marks on a cylinder. -/
@[simp]
theorem cylinderMarkL_apply (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)
    (P : (x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) :
    x.cylinderMarkL w i z P =
      (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
            (x.markVelocity α P)).toLinearMap) i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
          ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
              (x.markVelocity α P)).toLinearMap) i z) (0, 1)) := by
  rw [cylinderMarkL]
  -- The map is typed into `E` and `cylinderMarkLinearMap` into the tangent space, which `rw`
  -- does not identify, so the coercion is removed by unification in `trans`.
  exact (congrFun (LinearMap.coe_toContinuousLinearMap' _) P).trans
    (x.cylinderMarkLinearMap_apply w i z P)

variable (x) in
/-- **The mark terms on a cylinder are smooth along the cylinder.** For fixed `P = (vs, ċ)`, the
map that sends coordinates `z` on the cylinder `i` to the vector `x.cylinderMarkL w i z P` at the
point `x.u (cylinderPoint i z)` is smooth from `ℝ × ℝ` to the tangent bundle of `M`; in
particular it is continuous. -/
theorem contMDiff_cylinderMarkL_tangentBundle (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1))
    (P : (x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z), x.cylinderMarkL w i z P⟩ : TangentBundle I M) := by
  refine ((σ.contMDiff_sum_add_toEndomorphism_J_flowLine (x.flowLine i)
    (fun (α : A) z y ↦ x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
      (x.markTermIn w α (x.e α) z' y (x.markVelocity α P)).toLinearMap) i z)
    fun α v ↦ x.contMDiff_uncurry_segmentCylinderTerm_markTermIn_tangentBundle w α (x.e α)
      (x.markVelocity α P) i v).comp
      (contMDiff_id.prodMk (x.contMDiff_cylinderMap i))).congr fun z ↦ ?_
  simp only [Function.comp_apply, id_eq, PreTrajectory.cylinderMap_apply, cylinderMarkL_apply]

variable (x) in
/-- **The mark terms on a cylinder have period one in `t`**: so do the point of the cylinder and
the readings of the mark terms on it (`TrajectoryDomain.segmentCylinderTerm_add_one`), while the
structure of the flow line depends only on `s`. -/
@[simp]
theorem cylinderMarkL_add_one (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    x.cylinderMarkL w i (s, t + 1) = x.cylinderMarkL w i (s, t) := by
  refine ContinuousLinearMap.ext fun P ↦ ?_
  have hy : x.u (x.domain.cylinderPoint i (s, t + 1)) = x.u (x.domain.cylinderPoint i (s, t)) :=
    congrArg x.u (x.domain.cylinderPoint_add_one i s t)
  rw [cylinderMarkL_apply, cylinderMarkL_apply]
  simp only [TrajectoryDomain.segmentCylinderTerm_add_one]
  generalize x.u (x.domain.cylinderPoint i (s, t + 1)) = y at hy ⊢
  subst hy
  rfl

variable (x) in
/-- **The mark terms on a cylinder vanish along a filter of coordinates converging to a node or a
mark.** Let `l` be a filter on `ℝ` such that `Complex.cylinderExp (s, t)` tends to the point `z₀`
of the Riemann sphere along `l ×ˢ ⊤`, and suppose that the point `z₀` of the cylinder `i` is not
in the punctured domain. Then for `s` eventually along `l`, `x.cylinderMarkL w i (s, t)` is the
zero map for every `t`: the mark term of each datum, in every direction and at every target
point, vanishes near `z₀` (`eventually_markTermIn_eq_zero_of_notMem_punctured`), and there are
finitely many data. -/
theorem eventually_cylinderMarkL_eq_zero (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) {l : Filter ℝ} {z₀ : OnePoint ℂ}
    (hl : Tendsto (fun p : ℝ × ℝ ↦
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) (l ×ˢ ⊤) (𝓝 z₀))
    (hz₀ : Quotient.mk _ ⟨x.domain.cylinders i, z₀⟩ ∉ x.domain.punctured) :
    ∀ᶠ s in l, ∀ t, x.cylinderMarkL w i (s, t) = 0 := by
  filter_upwards [eventually_all.2 fun α : A ↦
    x.domain.eventually_segmentCylinderTerm_eq_zero (h := x.start_lt_stop α) (i := i)
      (W := fun j : M × (Fin α.val.2.r → ℂ) ↦ TangentSpace I j.1)
      (fun j z' ↦ (x.markTermIn w α (x.e α) z' j.1 j.2).toLinearMap) hl fun hi ↦
        ((continuous_sigmaMk.tendsto _).eventually
          (x.eventually_markTermIn_eq_zero_of_notMem_punctured w α (x.e α)
            (z₀ := ⟨⟨x.domain.cylinders i, hi⟩, z₀⟩) fun hp ↦ hz₀ (by
              simpa only [TrajectoryDomain.segmentIncl_mk] using
                TrajectoryDomain.mk_segmentIncl_mem_punctured _ hp))).mono
          fun _ hz j ↦ by simp [hz j.1]] with s hs t
  have hs' (α : A) (y : M) (d : Fin α.val.2.r → ℂ) :
      x.domain.segmentCylinderTerm (x.start_lt_stop α)
        (fun z' ↦ (x.markTermIn w α (x.e α) z' y d).toLinearMap) i (s, t) = 0 :=
    hs α t (y, d)
  refine ContinuousLinearMap.ext fun P ↦ ?_
  simp only [cylinderMarkL_apply, hs', Finset.sum_const_zero, LinearMap.zero_apply, map_zero,
    add_zero, zero_apply]
  -- The zero on the left is that of the tangent space of `M` at the point, which is `E` by
  -- definition; the zero on the right is that of `E`.
  rfl

variable (x) in
/-- **The mark terms on a cylinder vanish near the end `s → +∞`**: for `s` large,
`x.cylinderMarkL w i (s, t)` is the zero map for every `t`. This is the case of the point `∞` of
`eventually_cylinderMarkL_eq_zero`. -/
theorem eventually_cylinderMarkL_eq_zero_atTop (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atTop, ∀ t, x.cylinderMarkL w i (s, t) = 0 :=
  x.eventually_cylinderMarkL_eq_zero w i
    (OnePoint.map_cylinderExp_atTop_prod_top.trans_le nhdsWithin_le_nhds)
    (x.domain.mk_cylinders_infty_notMem_punctured i)

variable (x) in
/-- **The mark terms on a cylinder vanish near the end `s → -∞`**: for `s` small enough,
`x.cylinderMarkL w i (s, t)` is the zero map for every `t`. This is the case of the point `0` of
`eventually_cylinderMarkL_eq_zero`. -/
theorem eventually_cylinderMarkL_eq_zero_atBot (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atBot, ∀ t, x.cylinderMarkL w i (s, t) = 0 :=
  x.eventually_cylinderMarkL_eq_zero w i
    (OnePoint.map_cylinderExp_atBot_prod_top.trans_le nhdsWithin_le_nhds)
    (x.domain.mk_cylinders_zero_notMem_punctured i)

namespace Variation

variable (v : x.Variation) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)

/-- **The derivative of the mark term of one datum on a cylinder, read in a trivialization.** Let
`v` be a variation of `x`, `α` a datum, `i` a cylinder of the domain and `z` a point of it, and
`γ τ` the value of `v.u τ` at that point. Read on the cylinder for the target point `γ τ`, and
composed with the trivialization of the tangent bundle of `M` at `γ 0`, the mark term of
`v.e τ α` along `v` has at `τ = 0` the derivative given by the mark term of `x.e α` at `γ 0`,
read on the cylinder, in the direction of the velocity at `0` of the motion of the extra marks of
`α`; and it vanishes at `τ = 0`. -/
theorem hasDerivAt_trivializationAt_segmentCylinderTerm (α : A) :
    HasDerivAt (fun τ ↦ (trivializationAt E (TangentSpace I)
        (v.u 0 (x.domain.cylinderPoint i z))).continuousLinearMapAt ℝ
          (v.u τ (x.domain.cylinderPoint i z)) ∘L LinearMap.toContinuousLinearMap
        (x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦ (x.markTerm w α (v.e τ α)
          (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
            (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z))
      (LinearMap.toContinuousLinearMap (x.domain.segmentCylinderTerm (x.start_lt_stop α)
        (fun z' ↦ (x.markTermIn w α (x.e α) z' (v.u 0 (x.domain.cylinderPoint i z))
          (v.markVelocity α)).toLinearMap) i z) :
        (ℝ × ℝ) →L[ℝ] TangentSpace I (v.u 0 (x.domain.cylinderPoint i z))) 0 ∧
    (trivializationAt E (TangentSpace I)
        (v.u 0 (x.domain.cylinderPoint i z))).continuousLinearMapAt ℝ
          (v.u 0 (x.domain.cylinderPoint i z)) ∘L LinearMap.toContinuousLinearMap
        (x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦ (x.markTerm w α (v.e 0 α)
          (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z'
            (v.u 0 (x.domain.cylinderPoint i z))).toLinearMap) i z) = 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp)
  by_cases hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · obtain ⟨hd, h0⟩ := v.hasDerivAt_markTerm_e w α hγ
      ⟨(⟨x.domain.cylinders i, hi⟩ : x.domain.segmentSet (x.start α) (x.stop α)),
        ((Complex.cylinderExp (z.1, (z.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
    -- `OnePoint.cylinderExpDeriv z` lands in the tangent space of `OnePoint ℂ` at the point,
    -- which is `ℂ`; the `show` gives it the type that the composition asks for.
    have hd' := hd.clm_comp (hasDerivAt_const (0 : ℝ)
      (show (ℝ × ℝ) →L[ℝ] ℂ from OnePoint.cylinderExpDeriv z))
    simp only [TrajectoryDomain.segmentCylinderTerm_of_mem _ hi]
    refine ⟨(hd'.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_), ?_⟩
    · refine ContinuousLinearMap.ext fun Y ↦ ?_
      simp only [ContinuousLinearMap.comp_zero, add_zero]
      -- The composite of continuous linear maps applied to `Y` is that of the linear maps,
      -- which `simp` does not see through the tangent spaces.
      rfl
    · refine ContinuousLinearMap.ext fun Y ↦ ?_
      -- The composite of continuous linear maps applied to `Y` is that of the linear maps,
      -- which `simp` does not see through the tangent spaces.
      rfl
    · refine ContinuousLinearMap.ext fun Y ↦ ?_
      exact congrArg (fun L : ℂ →L[ℝ] E ↦ L (OnePoint.cylinderExpDeriv z Y)) h0
  · simp only [TrajectoryDomain.segmentCylinderTerm_of_notMem _ hi, map_zero,
      ContinuousLinearMap.comp_zero, and_true]
    exact hasDerivAt_const _ _

/-- **The derivative of the mark terms on a cylinder, read in a trivialization.** Let `v` be a
variation of `x`, `i` a cylinder of its domain and `z` a point of it, `γ τ` the value of `v.u τ` at
that point, and `J` the structure of the flow line `x.flowLine i` at `z.1`. Let `T τ` be the sum
over the data `α` of the mark terms of `v.e τ α` along `v`, read on the cylinder, for the target
point `γ τ`. Then the fibre coordinate, in the trivialization of the tangent bundle of `M` at
`γ 0`, of `T τ (1, 0) + J (T τ (0, 1))` has at `τ = 0` the derivative `Ṫ (1, 0) + J (Ṫ (0, 1))`
at `γ 0`, where `Ṫ` is the sum over `α` of the mark terms of `x.e α`, read on the cylinder, in the
direction of the velocity at `0` of the motion of the extra marks of `α`. -/
theorem hasDerivAt_trivializationAt_cylinderMarkTerms :
    HasDerivAt (fun τ ↦ (trivializationAt E (TangentSpace I) (v.u 0 (x.domain.cylinderPoint i z))
        ⟨v.u τ (x.domain.cylinderPoint i z),
          (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
              (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (1, 0) +
          (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))
            ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
              (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
                (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (0, 1))⟩).2)
      ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (v.u 0 (x.domain.cylinderPoint i z))
            (v.markVelocity α)).toLinearMap) i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u 0 (x.domain.cylinderPoint i z))
          ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTermIn w α (x.e α) z' (v.u 0 (x.domain.cylinderPoint i z))
              (v.markVelocity α)).toLinearMap) i z)
            (0, 1)) : E) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp)
  set J := σ.J ((x.flowLine i).curve z.1)
  -- The structure at `γ τ`, read in the tangent coordinates at `γ 0`, is continuous at `0`.
  have hJc : ContinuousAt (fun τ ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
      (TangentSpace I) (γ 0) (γ τ) (γ 0) (γ τ) (J.toEndomorphism (γ τ))) 0 :=
    σ.continuousAt_inCoordinates_toEndomorphism_J (γ := γ) continuousAt_const hγ.continuousAt
  -- The mark terms of each datum read on the cylinder, in the trivialization at `γ 0`: they
  -- vanish at `0`, with the derivative given by the mark terms at `γ 0` in the direction
  -- `v.markVelocity α`.
  set D'α : A → (ℝ × ℝ) →L[ℝ] TangentSpace I (γ 0) := fun α ↦ LinearMap.toContinuousLinearMap
    (x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
      (x.markTermIn w α (x.e α) z' (γ 0) (v.markVelocity α)).toLinearMap) i z)
  have hDα := v.hasDerivAt_trivializationAt_segmentCylinderTerm w i z
  refine (hasDerivAt_trivializationAt_sum_apply_add_apply hγ.continuousAt
    (fun τ ↦ J.toEndomorphism (γ τ)) hJc _ D'α (fun α ↦ (hDα α).1)
    (fun α ↦ (hDα α).2)).congr_deriv ?_
  simp only [D'α, ← map_sum, LinearMap.coe_toContinuousLinearMap']
  -- The two sides differ only by the local definition of `γ`.
  rfl

/-- **The linearization of the mark terms on a cylinder.** Let `v` be a variation of `x`, `i` a
cylinder of its domain and `z` a point of it, and `J` the structure of the flow line `x.flowLine i`
at `z.1`. Let `T τ` be the sum over the data `α` of the mark terms of `v.e τ α` along `v`, read on
the cylinder, for the target point `v.u τ (cylinderPoint i z)`. Then the linearization at `τ = 0`
(`TauCeti.sectionLinearization` along `τ ↦ v.u τ (cylinderPoint i z)`, on the unit tangent vector
of `ℝ`) of `τ ↦ T τ (1, 0) + J (T τ (0, 1))` is `x.cylinderMarkL w i z` on the variation of `v.u`
at the extra marks and on `deriv v.χ 0`: that is, `Ṫ (1, 0) + J (Ṫ (0, 1))` at the point of `x.u`,
where `Ṫ` is the sum over `α` of the mark terms of `x.e α`, read on the cylinder, in the direction
of the velocity at `0` of the motion of the extra marks of `α`. -/
theorem sectionLinearization_cylinderMarkTerms :
    sectionLinearization 𝓘(ℝ) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
        (fun τ ↦ (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
              (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (1, 0) +
          (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))
            ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
              (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
                (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (0, 1))) 0 (1 : ℝ) =
      x.cylinderMarkL w i z (fun z ↦ v.mapVariation z, deriv v.χ 0) := by
  simp only [cylinderMarkL_apply, ← markVelocity_eq]
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγ : ContinuousAt γ 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).continuous.continuousAt
  set e := trivializationAt E (TangentSpace I) (γ 0)
  have he : γ 0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ 0)
  have hd := v.hasDerivAt_trivializationAt_cylinderMarkTerms w i z
  -- The marks do not move at `x`, so the family vanishes at `τ = 0`.
  have hm0 (α : A) z' (y : M) :
      x.markTerm w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z' y = 0 := by
    rw [v.u_zero, v.flowLine_zero, markTerm_self]
  have h := snd_trivialization_sectionLinearization_apply hγ he
    hd.differentiableAt.mdifferentiableAt (by
      simp only [hm0, ContinuousLinearMap.toLinearMap_zero,
        TrajectoryDomain.segmentCylinderTerm_zero,
        Finset.sum_const_zero, LinearMap.zero_apply, map_zero, add_zero]) (1 : ℝ)
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv] at h
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ he,
    Manifold.continuousLinearMapAt_trivializationAt_self] at h
  rw [h]
  -- The value of `v.u 0` at the point is that of `x.u`; it also occurs in the types of the
  -- tangent spaces, so it is generalized before the substitution.
  have h0 : v.u 0 (x.domain.cylinderPoint i z) = x.u (x.domain.cylinderPoint i z) :=
    congrFun v.u_zero _
  generalize v.u 0 (x.domain.cylinderPoint i z) = y₀ at h0 ⊢
  subst h0
  -- The derivative of a function of `ℝ` on `1` is its derivative as a vector; the tangent spaces
  -- hide this from `simp`.
  exact (ContinuousLinearMap.toSpanSingleton_apply ℝ (_ : E) 1).trans (one_smul ℝ _)

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
