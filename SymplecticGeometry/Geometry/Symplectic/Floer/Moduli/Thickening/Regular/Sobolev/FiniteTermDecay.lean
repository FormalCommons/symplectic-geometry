/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Comparison
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuity of the term of finite rank of the cylinder linearization, read in a frame

On a cylinder `i` of a thickened Floer trajectory `x`, the term of finite rank
`x.cylinderFiniteTerm w i z` of `Sobolev/Comparison.lean` takes values in the tangent space of `M`
at `x.u (cylinderPoint i z)`, read in `E`. Its operator norm depends on the charts of `M`, so it is
read in a frame `Φ : x.CylinderFrame i F` (`Sobolev/Frame/Basic.lean`): the composite
`(Φ z).inverse ∘L x.cylinderFiniteTerm w i z` takes values in `F` and does not depend on the
charts at the points of the cylinder.

## Main results

* `Floer.ThickenedTrajectory.CylinderFrame.continuous_inverse_comp_cylinderFiniteTerm`: the term
  of finite rank read in a frame is continuous in the point of the cylinder.

The term itself is the zero map for `|s|` large
(`Floer.ThickenedTrajectory.exists_cylinderFiniteTerm_eq_zero`); with the continuity proved here,
this is all that the weighted spaces of `Sobolev/Weighted.lean` need of it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open TauCeti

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
  {x : ThickenedTrajectory σ p q β h 𝔰 A} {i : Fin (x.domain.length + 1)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The term of finite rank read in a frame is continuous** in the point of the cylinder, as a
map into the continuous linear maps to `F`: on each vector it is the reading in the frame of a
vector field along the cylinder that is continuous into the tangent bundle
(`contMDiff_cylinderFiniteTerm_tangentBundle`, `CylinderFrame.continuous_toEquiv_symm_apply`),
and its domain is finite-dimensional. -/
theorem continuous_inverse_comp_cylinderFiniteTerm :
    Continuous fun z ↦ (Φ z).inverse ∘L x.cylinderFiniteTerm w i z := by
  refine continuous_clm_apply.2 fun Q ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ← Φ.coe_toEquiv, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe]
  exact Φ.continuous_toEquiv_symm_apply (V := fun z ↦ x.cylinderFiniteTerm w i z Q)
    ((x.contMDiff_cylinderFiniteTerm_tangentBundle w i Q).continuous.congr fun z ↦
      by rw [PreTrajectory.cylinderMap_def])

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
