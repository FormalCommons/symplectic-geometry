/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.Wkp.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Comparison
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The term of finite rank of a cylinder, read in a frame, has every order of regularity

Let `Φ` be a frame along the cylinder `i` of a thickened Floer trajectory `x`. The term of finite
rank `x.cylinderFiniteTerm w i z` of the cylinder linearization (`Sobolev/Comparison.lean`),
read in the frame, is the operator-valued map `z ↦ (Φ z)⁻¹ ∘ x.cylinderFiniteTerm w i z`. At order
one, `Weighted/Cylinder.lean` uses that it is continuous. The realizations of every order need
more: this file shows that it is smooth, and that for a smooth weight `κ` its weighted value at
each direction is a smooth test section of the cylinder, so that it lies in every `W^{k,p}`.

## Main results

* `CylinderFrame.contDiff_inverse_comp_cylinderFiniteTerm`: the term of finite rank read in the
  frame is smooth in `z`, as a map into the continuous linear maps to `F`. On each direction it is
  the reading in the frame (`CylinderFrame.contDiff_toEquiv_symm_apply`) of a vector field along
  the cylinder that is smooth into the tangent bundle
  (`contMDiff_cylinderFiniteTerm_tangentBundle`, which rests on the smoothness of the almost
  complex structures, the Hamiltonians and the marks), and its domain is finite-dimensional.
* `CylinderFrame.exp_smul_inverse_comp_cylinderFiniteTerm_mem_smoothTestSection`: for a smooth
  weight `κ` and a direction `Q`, the section `z ↦ e^{κ(s)} (Φ z)⁻¹ (x.cylinderFiniteTerm w i z Q)`
  is a smooth test section: it is smooth, has period one in `t`, as the frame and the term do,
  and vanishes for `|s|` large (`exists_cylinderFiniteTerm_eq_zero`).
* `CylinderFrame.toLp_iteratedJet_exp_smul_inverse_comp_cylinderFiniteTerm_mem_Wkp`: hence, for
  every `k` and every `p ≥ 1`, the class of its iterated jet of order `k` lies in `Wkp F p k`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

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

/-- **The term of finite rank read in a frame is smooth** in the point of the cylinder, as a map
into the continuous linear maps to `F`: on each direction `Q` it is the reading in the frame of
the vector field `z ↦ x.cylinderFiniteTerm w i z Q` along the cylinder, which is smooth into the
tangent bundle (`contMDiff_cylinderFiniteTerm_tangentBundle`), and its domain is
finite-dimensional. -/
theorem contDiff_inverse_comp_cylinderFiniteTerm :
    ContDiff ℝ (⊤ : ℕ∞) fun z ↦ (Φ z).inverse ∘L x.cylinderFiniteTerm w i z := by
  refine contDiff_clm_apply_iff.2 fun Q ↦ ?_
  -- `simp only [inverse_apply]` fails here: the fibre of the value is `TangentSpace I _`, not `E`.
  have h : (fun z ↦ ((Φ z).inverse ∘L x.cylinderFiniteTerm w i z) Q) =
      fun z ↦ (Φ.toEquiv z).symm (x.cylinderFiniteTerm w i z Q) :=
    funext fun z ↦ Φ.inverse_apply z _
  exact h ▸ Φ.contDiff_toEquiv_symm_apply le_rfl
    (x.contMDiff_cylinderFiniteTerm_tangentBundle w i Q)

/-- **The weighted term of finite rank is a smooth test section.** For a smooth weight `κ` and a
direction `Q`, the section `z ↦ e^{κ(s)} (Φ z)⁻¹ (x.cylinderFiniteTerm w i z Q)` of the cylinder
is smooth (`contDiff_inverse_comp_cylinderFiniteTerm`), has period one in `t`, and vanishes for
`|s|` large (`exists_cylinderFiniteTerm_eq_zero`). -/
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

/-- **The weighted term of finite rank lies in every `W^{k,p}`.** For a smooth weight `κ`, a
direction `Q`, every order `k` and every `p ≥ 1`, the class in `Lᵖ` of the iterated jet of order
`k` of `z ↦ e^{κ(s)} (Φ z)⁻¹ (x.cylinderFiniteTerm w i z Q)` lies in `Wkp F p k`, since the
section is a smooth test section
(`exp_smul_inverse_comp_cylinderFiniteTerm_mem_smoothTestSection`). -/
theorem toLp_iteratedJet_exp_smul_inverse_comp_cylinderFiniteTerm_mem_Wkp {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (Q : x.FiniteDirections) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    (CylinderSobolev.memLp_iteratedJet
        (Φ.exp_smul_inverse_comp_cylinderFiniteTerm_mem_smoothTestSection w hκ Q) k p).toLp
        (CylinderSobolev.iteratedJet k
          fun z ↦ Real.exp (κ z.1) • ((Φ z).inverse ∘L x.cylinderFiniteTerm w i z) Q) ∈
      CylinderSobolev.Wkp F p k := by
  rw [← CylinderSobolev.iteratedJetLp_apply
    ⟨_, Φ.exp_smul_inverse_comp_cylinderFiniteTerm_mem_smoothTestSection w hκ Q⟩]
  exact CylinderSobolev.iteratedJetLp_mem_Wkp _

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
