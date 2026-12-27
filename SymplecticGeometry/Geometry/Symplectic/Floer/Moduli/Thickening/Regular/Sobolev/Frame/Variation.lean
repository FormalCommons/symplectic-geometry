/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Continuous
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Exists
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Coeff

/-!
# A variation of a thickened trajectory read in a frame along a cylinder

For a variation `v` of a thickened Floer trajectory `x` and a frame `Φ` along the cylinder `i`
of `x`, the vector field `v.cylinderVariation i` along the cylinder has coordinates
`ζ z = (Φ z)⁻¹ (v.cylinderVariation i z)` in the frame, a map `ℝ × ℝ → F`. This file gives the
three properties of `ζ` that the decay estimates on the strip ask for: it is smooth, it has
period one in `t`, and it tends to `0` as `|s| → ∞`. It also reads the cylinder linearization of
`v` in the frame: on the jet of `ζ`, the coefficient field of `Φ` gives the coordinates of the
cylinder linearization with its term of finite rank taken off.

## Main results

* `Floer.ThickenedTrajectory.CylinderFrame.contDiff_toEquiv_symm_cylinderVariation`: the
  coordinates of the variation in a frame are smooth.
* `Floer.ThickenedTrajectory.CylinderFrame.toEquiv_symm_cylinderVariation_add_one`: they have
  period one in `t`.
* `Floer.ThickenedTrajectory.CylinderFrame.tendsto_toEquiv_symm_cylinderVariation`: they tend
  to `0` as `|s| → ∞`.
* `Floer.ThickenedTrajectory.CylinderFrame.exp_smul_inverse_cylinderVariation_add_one`: for any
  `κ`, the coordinates multiplied by `e^{κ(s)}` have period one in `t`. For a smooth `κ` they
  are also smooth, by `CylinderFrame.contDiff_exp_smul_inverse` and
  `Variation.contMDiff_cylinderVariation`.
* `Floer.ThickenedTrajectory.CylinderFrame.frameCoeff_jet_toEquiv_symm_cylinderVariation`: on
  the jet of the coordinates, the coefficient field `CylinderFrame.frameCoeff Φ` is the reading
  in the frame of `x.cylinderLinearization w v i z` minus that of `x.cylinderFiniteTerm w i z`.
* `Floer.ThickenedTrajectory.cylinderLinearization_add_one` and
  `Floer.ThickenedTrajectory.continuous_cylinderLinearization_tangentBundle`: the cylinder
  linearization itself, without a frame, has period one in `t` and is continuous into the
  tangent bundle.
* `Floer.ThickenedTrajectory.CylinderFrame.continuous_toEquiv_symm_cylinderLinearization` and
  `Floer.ThickenedTrajectory.CylinderFrame.toEquiv_symm_cylinderLinearization_add_one`: so its
  reading in any frame is continuous and has period one in `t`.

## Proof

The variation of the map on the cylinder is smooth into the tangent bundle
(`Variation.contMDiff_cylinderVariation`), and a frame reads it smoothly
(`CylinderFrame.contDiff_toEquiv_symm_apply`). Periodicity comes from that of the frame
(`CylinderFrame.apply_add_one`) and of the point of the cylinder
(`TrajectoryDomain.cylinderPoint_add_one`). The variation tends to the zero section at the ends
(`Variation.tendsto_cylinderVariation`), so its periodic coordinates tend to `0`
(`CylinderFrame.tendsto_toEquiv_symm_apply_zero`). The reading of the linearization combines
the defining property of the coefficient field (`CylinderFrame.apply_frameCoeff_jet`) with the
splitting of the cylinder linearization for the torsion-free connection that the field is built
on (`cylinderLinearization_eq_floerLinearization_add`). The reading of the linearization is so
the coefficient field on the jet of the coordinates of the variation plus the reading of the term
of finite rank, which are continuous and periodic. Read in one frame, from
`nonempty_cylinderFrame_euclideanSpace`, this gives the two properties of the
cylinder linearization without a frame, and every other frame reads them back
(`CylinderFrame.continuous_toEquiv_symm_apply`, `CylinderFrame.toEquiv_add_one`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open TauCeti TauCeti.Manifold Filter
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] (Φ : x.CylinderFrame i F) (v : x.Variation)

/-- **A frame reads a variation smoothly**: the coordinates `(Φ z)⁻¹ (v.cylinderVariation i z)`
of the variation of the map on the cylinder in a frame are smooth in `z`. -/
theorem contDiff_toEquiv_symm_cylinderVariation :
    ContDiff ℝ (⊤ : ℕ∞) fun z ↦ (Φ.toEquiv z).symm (v.cylinderVariation i z) :=
  Φ.contDiff_toEquiv_symm_apply le_rfl (v.contMDiff_cylinderVariation i)

/-- **The reading of a variation in a frame has period one in `t`.** -/
theorem toEquiv_symm_cylinderVariation_add_one (s t : ℝ) :
    (Φ.toEquiv (s, t + 1)).symm (v.cylinderVariation i (s, t + 1)) =
      (Φ.toEquiv (s, t)).symm (v.cylinderVariation i (s, t)) := by
  rw [Φ.toEquiv_add_one, v.cylinderVariation_def, v.cylinderVariation_def,
    x.domain.cylinderPoint_add_one]

/-- **The reading of a variation in a frame decays**: the coordinates
`(Φ z)⁻¹ (v.cylinderVariation i z)` of the variation of the map on the cylinder in a frame tend
to `0` as `|s| → ∞`, uniformly in `t`. -/
theorem tendsto_toEquiv_symm_cylinderVariation :
    Tendsto (fun z ↦ (Φ.toEquiv z).symm (v.cylinderVariation i z))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (nhds 0) :=
  Φ.tendsto_toEquiv_symm_apply_zero (v.tendsto_cylinderVariation i)
    fun z ↦ Φ.toEquiv_symm_cylinderVariation_add_one v z.1 z.2

/-- **The coefficient field of a frame on the reading of a variation.** With
`ζ z = (Φ z)⁻¹ (v.cylinderVariation i z)`, the coefficient field `Φ.frameCoeff` at `z` on the jet
of `ζ` is `(Φ z)⁻¹` of the cylinder linearization `x.cylinderLinearization w v i z` minus
`(Φ z)⁻¹` of its term of finite rank `x.cylinderFiniteTerm w i z`, taken on the variation at the
extra marks, `deriv v.χ 0` and `deriv v.e 0`. -/
theorem frameCoeff_jet_toEquiv_symm_cylinderVariation
    (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (z : ℝ × ℝ) :
    Φ.frameCoeff z
        (StripSobolev.jet (fun z' ↦ (Φ.toEquiv z').symm (v.cylinderVariation i z')) z) =
      (Φ.toEquiv z).symm (x.cylinderLinearization w v i z) -
        (Φ.toEquiv z).symm
          (x.cylinderFiniteTerm w i z ((fun p ↦ v.mapVariation p, deriv v.χ 0), deriv v.e 0)) := by
  apply (Φ.toEquiv z).injective
  simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  rw [toEquiv_apply, Φ.apply_frameCoeff_jet
      ((Φ.contDiff_toEquiv_symm_cylinderVariation v).differentiable (by simp) z),
    cylinderLinearization_eq_floerLinearization_add w v _
      CovariantDerivative.isTorsionFree_torsionFreeConnection i z]
  have hζ : (fun z' ↦ Φ z' ((Φ.toEquiv z').symm (v.cylinderVariation i z'))) =
      v.cylinderVariation i :=
    funext fun z' ↦ Φ.apply_toEquiv_symm_apply z' _
  rw [hζ, Φ.apply_toEquiv_symm_apply z (v.cylinderVariation i z),
    ContinuousLinearEquiv.apply_symm_apply]
  exact (add_sub_cancel_right (G := E) _ _).symm

/-- The reading of the cylinder linearization in a frame is the coefficient field on the jet of
the reading of the variation plus the reading of the term of finite rank
(`frameCoeff_jet_toEquiv_symm_cylinderVariation`). -/
private theorem toEquiv_symm_cylinderLinearization_eq
    (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (z : ℝ × ℝ) :
    (Φ.toEquiv z).symm (x.cylinderLinearization w v i z) =
      Φ.frameCoeff z
          (StripSobolev.jet (fun z' ↦ (Φ.toEquiv z').symm (v.cylinderVariation i z')) z) +
        (Φ.toEquiv z).symm
          (x.cylinderFiniteTerm w i z ((fun p ↦ v.mapVariation p, deriv v.χ 0), deriv v.e 0)) :=
  sub_eq_iff_eq_add.1 (Φ.frameCoeff_jet_toEquiv_symm_cylinderVariation v w z).symm

/-- The coordinates of a variation in a frame, written with `(Φ z).inverse`, are those written
with the inverse of `Φ.toEquiv z`. -/
theorem inverse_cylinderVariation_eq_toEquiv_symm :
    (fun z ↦ (Φ z).inverse (v.cylinderVariation i z)) =
      fun z ↦ (Φ.toEquiv z).symm (v.cylinderVariation i z) :=
  funext fun z ↦ Φ.inverse_apply z _

/-- The weighted reading of a variation on the cylinder has period one in `t`. -/
theorem exp_smul_inverse_cylinderVariation_add_one (κ : ℝ → ℝ) (s t : ℝ) :
    Real.exp (κ s) • (Φ (s, t + 1)).inverse (v.cylinderVariation i (s, t + 1)) =
      Real.exp (κ s) • (Φ (s, t)).inverse (v.cylinderVariation i (s, t)) := by
  rw [Φ.inverse_apply (s, t + 1) (v.cylinderVariation i (s, t + 1)),
    Φ.inverse_apply (s, t) (v.cylinderVariation i (s, t)),
    Φ.toEquiv_symm_cylinderVariation_add_one]

end CylinderFrame

/-! ### The cylinder linearization without a frame -/

variable (x) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (v : x.Variation)
  (i : Fin (x.domain.length + 1))

/-- **The cylinder linearization has period one in `t`.** -/
@[simp]
theorem cylinderLinearization_add_one (s t : ℝ) :
    x.cylinderLinearization w v i (s, t + 1) = x.cylinderLinearization w v i (s, t) := by
  obtain ⟨Φ⟩ := x.nonempty_cylinderFrame_euclideanSpace i
  -- Read in the frame, both sides are the coefficient field on the jet of the periodic reading
  -- of the variation plus the reading of the periodic term of finite rank.
  have h := Φ.toEquiv_symm_cylinderLinearization_eq v w (s, t + 1)
  rw [Φ.frameCoeff_add_one, CylinderSobolev.jet_add_one_of_periodic
      (Φ.toEquiv_symm_cylinderVariation_add_one v), Φ.toEquiv_add_one,
    x.cylinderFiniteTerm_add_one, ← Φ.toEquiv_symm_cylinderLinearization_eq v w] at h
  exact (Φ.toEquiv (s, t)).symm.injective h

/-- **The cylinder linearization is continuous along the cylinder**: the map that sends
coordinates `z` on the cylinder `i` to the vector `x.cylinderLinearization w v i z` at the point
`x.u (cylinderPoint i z)` is continuous from `ℝ × ℝ` to the tangent bundle of `M`. -/
theorem continuous_cylinderLinearization_tangentBundle :
    Continuous fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z), x.cylinderLinearization w v i z⟩ :
        TangentBundle I M) := by
  obtain ⟨Φ⟩ := x.nonempty_cylinderFrame_euclideanSpace i
  -- The reading in the frame is the coefficient field on the jet of the smooth reading of the
  -- variation plus the reading of the smooth term of finite rank, so it is continuous.
  have h : Continuous fun z ↦ (Φ.toEquiv z).symm (x.cylinderLinearization w v i z) := by
    simp only [Φ.toEquiv_symm_cylinderLinearization_eq v w]
    exact (Φ.continuous_frameCoeff.clm_apply (StripSobolev.continuous_jet
      ((Φ.contDiff_toEquiv_symm_cylinderVariation v).of_le (by simp)))).add
        (Φ.continuous_toEquiv_symm_apply
          (x.contMDiff_cylinderFiniteTerm_tangentBundle w i _).continuous)
  refine (Φ.contMDiff_totalSpace_mk_toEquiv_apply.continuous.comp
    (continuous_id.prodMk h)).congr fun z ↦ ?_
  -- The base points `x.cylinderMap i z` and `x.u (x.domain.cylinderPoint i z)` agree by
  -- definition, and so do the fibres `E` and `TangentSpace I _`.
  exact congrArg (Bundle.TotalSpace.mk _) ((Φ.toEquiv z).apply_symm_apply _)

namespace CylinderFrame

variable {x i} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (Φ : x.CylinderFrame i F)

/-- **The cylinder linearization read in a frame is continuous**: the coordinates
`(Φ z)⁻¹ (x.cylinderLinearization w v i z)` of the cylinder linearization of a variation in a
frame are continuous in `z`, since the cylinder linearization is continuous into the tangent
bundle (`continuous_cylinderLinearization_tangentBundle`). -/
theorem continuous_toEquiv_symm_cylinderLinearization :
    Continuous fun z ↦ (Φ.toEquiv z).symm (x.cylinderLinearization w v i z) :=
  Φ.continuous_toEquiv_symm_apply (x.continuous_cylinderLinearization_tangentBundle w v i)

/-- **The cylinder linearization read in a frame has period one in `t`**, as the frame and the
cylinder linearization do (`cylinderLinearization_add_one`). -/
theorem toEquiv_symm_cylinderLinearization_add_one (s t : ℝ) :
    (Φ.toEquiv (s, t + 1)).symm (x.cylinderLinearization w v i (s, t + 1)) =
      (Φ.toEquiv (s, t)).symm (x.cylinderLinearization w v i (s, t)) := by
  rw [Φ.toEquiv_add_one, x.cylinderLinearization_add_one]

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry
