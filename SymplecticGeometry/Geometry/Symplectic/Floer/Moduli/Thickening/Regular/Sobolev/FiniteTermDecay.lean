/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Comparison
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Order
import SymplecticGeometry.Analysis.SpecialFunctions.Exp
import SymplecticGeometry.Topology.Compactness.Periodic

/-!
# Decay of the term of finite rank of the cylinder linearization, read in a frame

On a cylinder `i` of a thickened Floer trajectory `x`, the term of finite rank
`x.cylinderFiniteTerm w i z` of `Sobolev/Comparison.lean` takes values in the tangent space of `M`
at `x.u (cylinderPoint i z)`, read in `E`. Its operator norm depends on the charts of `M`, so it is
read in a frame `Φ : x.CylinderFrame i F` (`Sobolev/Frame/Basic.lean`): the composite
`(Φ z).inverse ∘L x.cylinderFiniteTerm w i z` takes values in `F` and does not depend on the
charts at the points of the cylinder.

## Main results

* `Floer.ThickenedTrajectory.CylinderFrame.continuous_inverse_comp_cylinderFiniteTerm`: the term
  of finite rank read in a frame is continuous in the point of the cylinder.
* `Floer.ThickenedTrajectory.CylinderFrame.exists_norm_inverse_comp_cylinderFiniteTerm_le_exp`:
  for every rate `μ` there is `C` with
  `‖(Φ z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-μ * |z.1|)` for all `z`.
* `Floer.ThickenedTrajectory.exists_norm_inverse_comp_cylinderFiniteTerm_le_exp`: the same bound
  for a frame on each cylinder, with one constant for the finitely many cylinders.

The perturbation forms of the data, the derivatives of the structure and the Hamiltonian of the
flow lines in their starting points, and the mark terms all vanish near the ends of the cylinder,
so the term of finite rank is the zero map for `|s|` large
(`Floer.ThickenedTrajectory.exists_cylinderFiniteTerm_eq_zero`): it does not merely decay. On the
rest of the cylinder the term read in the frame is continuous and has period one in `t`, so it is
bounded; hence the bound holds for every rate.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open Set Filter TauCeti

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

/-- **Decay of the term of finite rank read in a frame.** For every rate `μ` there is `C` such that
`‖(Φ z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-μ * |z.1|)` for every point `z` of
the cylinder. The term vanishes for `|z.1|` large (`exists_cylinderFiniteTerm_eq_zero`), since
the perturbation forms, the motion of the structure and the Hamiltonian of the flow line, and the
mark terms vanish near the ends; on the rest of the cylinder the composite is continuous and has
period one in `t`, hence bounded. -/
theorem exists_norm_inverse_comp_cylinderFiniteTerm_le_exp (μ : ℝ) :
    ∃ C : ℝ, ∀ z : ℝ × ℝ,
      ‖(Φ z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-μ * |z.1|) := by
  obtain ⟨R, hR⟩ := x.exists_cylinderFiniteTerm_eq_zero w i
  -- On the band `[-R, R] × ℝ` the composite is bounded, by periodicity in `t` and compactness.
  obtain ⟨B, hB0, hB⟩ := isCompact_Icc.exists_forall_norm_le_of_continuousOn_of_periodic_snd
    (f := fun z ↦ (Φ z).inverse ∘L x.cylinderFiniteTerm w i z) (K := Icc (-R) R) one_ne_zero
    (Φ.continuous_inverse_comp_cylinderFiniteTerm w).continuousOn
    fun s t ↦ by simp only [apply_add_one, cylinderFiniteTerm_add_one]
  refine ⟨B * Real.exp (|-μ| * R), fun ⟨s, t⟩ ↦ ?_⟩
  by_cases hs : R ≤ |s|
  · rw [hR _ hs, ContinuousLinearMap.comp_zero, norm_zero]
    positivity
  have hsR : |s| ≤ R := (not_le.1 hs).le
  rw [mul_assoc]
  exact (hB s (abs_le.1 hsR) t).trans (le_mul_of_one_le_right hB0
    (Real.one_le_exp_mul_exp_of_abs_le (by rwa [abs_abs])))

end CylinderFrame

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The finite term decays in the frames at every rate**, uniformly over the finitely many
cylinders: for frames `Φ i` on all cylinders and every rate `ν` there is one `C` with
`‖(Φ i z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-ν * |z.1|)` for all `i`, `z`. -/
theorem exists_norm_inverse_comp_cylinderFiniteTerm_le_exp (Φ : ∀ i, x.CylinderFrame i F)
    (ν : ℝ) : ∃ C : ℝ, ∀ i, ∀ z : ℝ × ℝ,
      ‖(Φ i z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-ν * |z.1|) := by
  choose C hC using fun i ↦ (Φ i).exists_norm_inverse_comp_cylinderFiniteTerm_le_exp w ν
  obtain ⟨C', hC'⟩ := Finite.exists_le C
  exact ⟨C', fun i z ↦ (hC i z).trans
    (mul_le_mul_of_nonneg_right (hC' i) (Real.exp_pos _).le)⟩

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
