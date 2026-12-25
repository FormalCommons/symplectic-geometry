/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.Geometry.Manifold.MFDeriv.FamilyVariation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Coeff

/-!
# A variation of a thickened trajectory read in a frame along a cylinder

For a variation `v` of a thickened Floer trajectory `x` and a frame `Φ` along the cylinder `i`
of `x`, the vector field `v.cylinderVariation i` along the cylinder has coordinates
`ζ z = (Φ z)⁻¹ (v.cylinderVariation i z)` in the frame, a map `ℝ × ℝ → F`. This file gives the
three properties of `ζ` that the decay estimates on the strip ask for: it is smooth, it has
period one in `t`, and it tends to `0` as `|s| → ∞`.

## Main results

* `Floer.ThickenedTrajectory.Variation.contMDiff_cylinderVariation`: the variation of the map on
  a cylinder is smooth as a map into the tangent bundle of `M`.
* `Floer.ThickenedTrajectory.Variation.mk_cylinderVariation_eq_mk_cylinderMap`: the same map
  with its base points written through `x.cylinderMap i`, as the lemmas on frames take it.
* `Floer.ThickenedTrajectory.CylinderFrame.contDiff_toEquiv_symm_cylinderVariation`: the
  coordinates of the variation in a frame are smooth.
* `Floer.ThickenedTrajectory.CylinderFrame.toEquiv_symm_cylinderVariation_add_one`: they have
  period one in `t`.
* `Floer.ThickenedTrajectory.CylinderFrame.tendsto_toEquiv_symm_cylinderVariation`: they tend
  to `0` as `|s| → ∞`.

## Proof

The family `(τ, z) ↦ v.u τ (x.domain.cylinderPoint i z)` is jointly smooth
(`Variation.contMDiff_cylinder`), so its variation field at `τ = 0`, which is the variation of
the map on the cylinder, is smooth into the tangent bundle
(`TauCeti.contMDiff_familyVariationField`); a frame reads it smoothly
(`CylinderFrame.contDiff_toEquiv_symm_apply`). Periodicity comes from that of the frame
(`CylinderFrame.apply_add_one`) and of the point of the cylinder
(`TrajectoryDomain.cylinderPoint_add_one`). The variation tends to the zero section at the ends
(`Variation.tendsto_cylinderVariation`), so its periodic coordinates tend to `0`
(`CylinderFrame.tendsto_toEquiv_symm_apply_zero`).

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

/-- **The variation of the map on a cylinder is smooth** as a map into the tangent bundle
of `M`. -/
theorem Variation.contMDiff_cylinderVariation (v : x.Variation) (i : Fin (x.domain.length + 1)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z ↦
      (⟨x.u (x.domain.cylinderPoint i z), v.cylinderVariation i z⟩ : TangentBundle I M) := by
  have h := contMDiff_familyVariationField (I := 𝓘(ℝ, ℝ × ℝ)) (J := I)
    (Φ := fun τ z ↦ v.u τ (x.domain.cylinderPoint i z)) (m := (⊤ : ℕ∞))
    (v.contMDiff_cylinder i) le_rfl 0
  simp only [familyVariationField_apply, ← v.cylinderVariation_apply] at h
  -- the base points of the variation field at `τ = 0` are those of `x.u`
  rwa [v.u_zero] at h

/-- The variation of the map on a cylinder, as a map into the tangent bundle, has its base points
at the map of the cylinder `x.cylinderMap i`, the form in which the lemmas on frames take a
vector field along the cylinder. -/
theorem Variation.mk_cylinderVariation_eq_mk_cylinderMap (v : x.Variation)
    (i : Fin (x.domain.length + 1)) :
    (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), v.cylinderVariation i z⟩ : TangentBundle I M)) =
      fun z ↦ ⟨x.cylinderMap i z, v.cylinderVariation i z⟩ :=
  funext fun z ↦ congrArg (fun y ↦ (⟨y, _⟩ : TangentBundle I M)) (x.cylinderMap_apply i z).symm

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] (Φ : x.CylinderFrame i F) (v : x.Variation)

/-- **A frame reads a variation smoothly**: the coordinates `(Φ z)⁻¹ (v.cylinderVariation i z)`
of the variation of the map on the cylinder in a frame are smooth in `z`. -/
theorem contDiff_toEquiv_symm_cylinderVariation :
    ContDiff ℝ (⊤ : ℕ∞) fun z ↦ (Φ.toEquiv z).symm (v.cylinderVariation i z) := by
  have hV := v.contMDiff_cylinderVariation i
  rw [v.mk_cylinderVariation_eq_mk_cylinderMap i] at hV
  exact Φ.contDiff_toEquiv_symm_apply le_rfl hV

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
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (nhds 0) := by
  have hV := v.tendsto_cylinderVariation i
  rw [v.mk_cylinderVariation_eq_mk_cylinderMap i] at hV
  exact Φ.tendsto_toEquiv_symm_apply_zero hV
    fun z ↦ Φ.toEquiv_symm_cylinderVariation_add_one v z.1 z.2

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry
