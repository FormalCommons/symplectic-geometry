/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.Wkp.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder

/-!
# The term of finite rank of a cylinder, read in a frame, has every order of regularity

Let `Φ` be a frame along the cylinder `i` of a thickened Floer trajectory `x`. The term of finite
rank `x.cylinderFiniteTerm w i z` of the cylinder linearization (`Sobolev/Comparison.lean`),
read in the frame, is the operator-valued map `z ↦ (Φ z)⁻¹ ∘ x.cylinderFiniteTerm w i z`, which
is smooth by `CylinderFrame.contDiff_inverse_comp_cylinderFiniteTerm` of `Weighted/Cylinder.lean`.
The realizations of every order need more than that smoothness: this file shows that for a smooth
weight `κ` its weighted value at each direction is a smooth test section of the cylinder. Its
iterated jets therefore lie in every `Wkp F p k`, by `CylinderSobolev.iteratedJetLp_mem_Wkp`.

## Main results

* `CylinderFrame.exp_smul_inverse_comp_cylinderFiniteTerm_mem_smoothTestSection`: for a smooth
  weight `κ` and a direction `Q`, the section `z ↦ e^{κ(s)} (Φ z)⁻¹ (x.cylinderFiniteTerm w i z Q)`
  is a smooth test section: it is smooth, has period one in `t`, as the frame and the term do,
  and vanishes for `|s|` large (`exists_cylinderFiniteTerm_eq_zero`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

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
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- **The weighted term of finite rank is a smooth test section.** For a smooth weight `κ` and a
direction `Q`, the section `z ↦ e^{κ(s)} (Φ z)⁻¹ (x.cylinderFiniteTerm w i z Q)` of the cylinder
is smooth (`contDiff_inverse_comp_cylinderFiniteTerm`), has period one in `t`, and vanishes for
`|s|` large (`exists_cylinderFiniteTerm_eq_zero`). Its iterated jets therefore lie in every
`Wkp F p k`: apply `CylinderSobolev.iteratedJetLp_mem_Wkp` to the section with this membership. -/
theorem exp_smul_inverse_comp_cylinderFiniteTerm_mem_smoothTestSection {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (Q : x.FiniteDirections) :
    (fun z ↦ Real.exp (κ z.1) • ((Φ z).inverse ∘L x.cylinderFiniteTerm w i z) Q) ∈
      CylinderSobolev.smoothTestSection F := by
  obtain ⟨R, hR⟩ := x.exists_cylinderFiniteTerm_eq_zero w i
  refine CylinderSobolev.mem_smoothTestSection_iff.2
    ⟨(Real.contDiff_exp.comp (hκ.comp contDiff_fst)).smul
      ((Φ.contDiff_inverse_comp_cylinderFiniteTerm w).clm_apply contDiff_const),
    fun s t ↦ ?_, R, fun s t hs ↦ ?_⟩
  · simp only [Φ.apply_add_one, x.cylinderFiniteTerm_add_one]
  · simp [hR (s, t) hs]

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
