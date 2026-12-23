/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.Following

/-!
# The moving term does not depend on the unfoldings near a thickened trajectory

The moving term `SymplecticGeometry.Floer.ThickenedTrajectory.movingPullback x w α` of a datum
`α` of a thickened Floer trajectory `x` is built from a family `w` of unfoldings of the charts at
the points `x.b α`. This file shows that, along a variation of `x`, the choice of `w` does not
matter near `x`:

* `SymplecticGeometry.Floer.ThickenedTrajectory.Variation.eventually_movingPullback_eq`: for two
  families `w` and `w'` of unfoldings and a variation `v` of `x`, for `τ` near `0` the moving
  terms of every datum and every vector at the map `v.u τ` and the simplex coordinate of the flow
  lines `v.flowLine τ` are the same for `w` and for `w'`.

For `τ` near `0` the pair follows the extra marks for both families
(`ThickenedTrajectory.Variation.eventually_followsMarks`), and the followed marks are the same
points for both: those for `w` tend to the extra marks
(`ThickenedTrajectory.Variation.exists_continuousAt_followedMarks_eq`), so they lie in the
neighbourhoods of the marks for `w'`, where each is the only point sent into the divisor
(`ThickenedTrajectory.eq_followedMarks`). Carried to the fibre by `x.φ α`, they tend to the present
position of the auxiliary marks, near which the two unfoldings have the same base point and the
same arrow up to an `eqToHom` (`SymplecticGeometry.CurveChart.unfolding_eventuallyEq`), which does
not change the pullback (`SymplecticGeometry.CurveChart.pullback_comp_eqToHom`).

The proof adapts that of `SymplecticGeometry.StableMap.ThickenedMap.eventually_movingPullback_eq`
from a smooth family of maps on the normalization of a stable map to a variation of a thickened
trajectory, read on the normalization of the segment of a datum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup Set TauCeti TauCeti.NodalGluing Filter
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q h 𝔰 A}

namespace Variation

variable (v : x.Variation) (w w' : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The moving terms of two families of unfoldings agree near a thickened trajectory.** For a
variation `v` of `x` and two families `w` and `w'` of unfoldings of the charts at the points
`x.b α`, for `τ` near `0`, the moving terms (`ThickenedTrajectory.movingPullback`) of every datum
and every vector at the map `v.u τ` and the simplex coordinate of the flow lines `v.flowLine τ`
are the same for `w` and for `w'`. -/
theorem eventually_movingPullback_eq :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ (α : A) (e : α.val.2.E),
      x.movingPullback w α e (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) =
        x.movingPullback w' α e (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) := by
  refine eventually_all.2 fun α ↦ ?_
  obtain ⟨ζ, hζ0, hζc, hζ⟩ := v.exists_continuousAt_followedMarks_eq w α
  -- The neighbourhoods of the extra marks for `w'` form a neighbourhood of the tuple of marks.
  have hN : univ.pi (x.markNbhd w' α) ∈ 𝓝 (ζ 0) := by
    rw [hζ0]
    exact set_pi_mem_nhds finite_univ fun k _ ↦
      (x.isOpen_markNbhd w' α k).mem_nhds (x.point_inr_mem_markNbhd w' α k)
  -- Carried to the fibre, the tuple `ζ 0` is the present position of the auxiliary marks.
  have hcen : (x.φ α).mapPosition (ζ 0) =
      (α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr := by
    rw [hζ0]
    exact AuxiliaryIso.mapPosition_point_comp_inr _
  have hpos : ContinuousAt (fun τ ↦ (x.φ α).mapPosition (ζ τ)) 0 :=
    (x.φ α).continuous_mapPosition.continuousAt.comp hζc
  have hU := hpos.preimage_mem_nhds (hcen ▸ α.val.2.chart.unfolding_eventuallyEq (w α) (w' α))
  filter_upwards [hζ, v.eventually_followsMarks w' α, hζc.preimage_mem_nhds hN, hU]
    with τ ⟨hf, hζτ⟩ hf' hN' hτU e
  obtain ⟨hy, hy', hb, hiso⟩ := hτU
  -- The followed marks for `w'` are those for `w`: the only points of the neighbourhoods for `w'`
  -- that the pair sends into the divisor.
  have hζ' : followedMarks hf' = ζ τ := funext fun k ↦
    (eq_followedMarks hf' (hN' k trivial) (hζτ ▸ followedMarks_mem_divisorPoints hf k)).symm
  funext z y
  ext ξ
  rw [movingPullback_apply_of_followsMarks e hf, movingPullback_apply_of_followsMarks e hf']
  -- Move both positions to `(x.φ α).mapPosition (ζ τ)`, where the arrows agree up to the
  -- `eqToHom` of the equality `hb` of base points, which does not change the pullback.
  have key : ∀ (y₁ : (w α).U) (y₂ : (w' α).U), y₁ = ⟨_, hy⟩ → y₂ = ⟨_, hy'⟩ →
      α.val.2.chart.pullback (α.val.2.perturbation e).val ((w α).iso y₁) (fun _ ↦ y)
          (x.φ α z) =
        α.val.2.chart.pullback (α.val.2.perturbation e).val ((w' α).iso y₂) (fun _ ↦ y)
          (x.φ α z) := by
    rintro _ _ rfl rfl
    rw [← hiso]
    exact (CurveChart.pullback_comp_eqToHom _ _ hb _ _ _).symm
  have h₁ : (⟨_, mapPosition_followedMarks_mem hf⟩ : (w α).U) = ⟨_, hy⟩ :=
    Subtype.ext (congrArg (x.φ α).mapPosition hζτ)
  have h₂ : (⟨_, mapPosition_followedMarks_mem hf'⟩ : (w' α).U) = ⟨_, hy'⟩ :=
    Subtype.ext (congrArg (x.φ α).mapPosition hζ')
  exact LinearMap.congr_fun (key _ _ h₁ h₂) _

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
