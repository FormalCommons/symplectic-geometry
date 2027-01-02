/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder
import SymplecticGeometry.Analysis.Calculus.ContDiff.BoundedDerivatives

/-!
# Cylinder frames whose coefficient fields have bounded derivatives of every order

The estimates of order `k` on a cylinder of a thickened Floer trajectory need bounds on `k`
derivatives of the coefficient field of a frame `Φ`, uniformly on the cylinder. The condition is
that `Φ.frameCoeff` lies in Tau Ceti's `TauCeti.smoothBoundedDerivatives ℝ (ℝ × ℝ) _`; no new
predicate is introduced. This file shows that the condition passes to the weighted coefficient
field `Φ.weightedCoeff κ = Φ.frameCoeff - κ' ∘ fst • fst` for an admissible weight `κ`.

## Main results

* `ThickenedTrajectory.IsAdmissibleWeight.deriv_mem_smoothBoundedDerivatives`: the derivative of
  an admissible weight has bounded derivatives of every order, since it is smooth and constant
  near each end (`TauCeti.mem_smoothBoundedDerivatives_of_eventually_eq`).
* `CylinderFrame.weightedCoeff_mem_smoothBoundedDerivatives`: if the coefficient field of a frame
  has bounded derivatives of every order, so has its weighted coefficient field, for a weight whose
  derivative has them. The correction term `z ↦ κ'(s) • fst` is a scalar function with bounded
  derivatives times a fixed operator (`TauCeti.smul_const_mem_smoothBoundedDerivatives`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open Filter TauCeti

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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The derivative of an admissible weight has bounded derivatives of every order**: it is
smooth, and equal to `-δ` near `-∞` and to `δ` near `+∞`. -/
theorem IsAdmissibleWeight.deriv_mem_smoothBoundedDerivatives {Φ : ∀ i, x.CylinderFrame i F}
    {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) :
    deriv κ ∈ smoothBoundedDerivatives ℝ ℝ ℝ := by
  obtain ⟨R, hR⟩ := h.exists_deriv_eq
  exact mem_smoothBoundedDerivatives_of_eventually_eq (contDiff_infty_iff_deriv.1 h.contDiff).2
    (eventually_atBot.2 ⟨-R, fun s hs ↦ (hR s).1 hs⟩)
    (eventually_atTop.2 ⟨R, fun s hs ↦ (hR s).2 hs⟩)

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- **The weighted coefficient field has bounded derivatives of every order** when the
coefficient field of the frame has them and the derivative of the weight has them, as it does for
an admissible weight (`IsAdmissibleWeight.deriv_mem_smoothBoundedDerivatives`). -/
theorem weightedCoeff_mem_smoothBoundedDerivatives {κ : ℝ → ℝ}
    (hΦ : Φ.frameCoeff ∈ smoothBoundedDerivatives ℝ (ℝ × ℝ) (F × F × F →L[ℝ] F))
    (hκ : deriv κ ∈ smoothBoundedDerivatives ℝ ℝ ℝ) :
    Φ.weightedCoeff κ ∈ smoothBoundedDerivatives ℝ (ℝ × ℝ) (F × F × F →L[ℝ] F) := by
  rw [show Φ.weightedCoeff κ = Φ.frameCoeff - fun z ↦ deriv κ z.1 • ContinuousLinearMap.fst ℝ F
    (F × F) from funext (Φ.weightedCoeff_apply κ)]
  exact sub_mem hΦ <| smul_const_mem_smoothBoundedDerivatives
    (comp_continuousLinearMap_mem_smoothBoundedDerivatives hκ (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (ContinuousLinearMap.fst ℝ F (F × F))

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
