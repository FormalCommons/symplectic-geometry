/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Convex.OrderPolytope.FaceDirections
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Comparison
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Basic
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Deriv
import SymplecticGeometry.Analysis.Sobolev.Strip.WindowDecay
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Decay
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.ContDiff
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Variation
import TauCeti.Analysis.Sobolev.Cylinder.Regularity

/-!
# The cylinder components of the weighted realization of a thickened Floer trajectory

For an admissible weight `κ` (`Weighted/Basic.lean`) and frames `Φ i` along the cylinders of a
thickened trajectory `x`, this file defines the two pieces of the weighted realization of the
linearization on each cylinder, the weighted reading of a variation on each cylinder, the weighted
value at a point, and the directions of the starting points of the flow lines. They are assembled
into the weighted realization in `Weighted/Realization.lean`.

## Main definitions

* `ThickenedTrajectory.flowLineDirections`: the directions of the starting points of the flow
  lines that keep their coordinates equal to `0` or `1` fixed and their equal coordinates equal:
  the product over the lines `i` of the spaces `faceDirections (x.flowLine i 0)`.
* `CylinderFrame.weightedEvalL Φ κ p z`: the value `Φ z (e^{-κ(s)} ζ(z))` at the point `z = (s, t)`
  of the section that an element `ζ` of `W1p F p` represents in the weighted space.
* `CylinderFrame.weightedCoeff Φ κ`: the coefficient field `z ↦ Φ.frameCoeff z - κ'(s) • fst`,
  that of the operator of `frameCoeff Φ` conjugated by `e^{κ}`.
* `CylinderFrame.weightedOperatorL Φ κ p`: the elliptic part of the weighted realization on the
  cylinder, Tau Ceti's `TauCeti.jetOperator` of `Φ.weightedCoeff κ` on `W1p F p`.
* `CylinderFrame.weightedFiniteTermL w Φ κ p`: the term of finite rank of the weighted
  realization on the cylinder, sending `Q` to the class in `Lᵖ` of
  `z ↦ e^{κ(s)} (Φ z)⁻¹ (x.cylinderFiniteTerm w i z Q)`, for a continuous weight `κ`.
* `ThickenedTrajectory.Variation.weightedCylinderVariation`: for an admissible weight, the
  element of `W1p F p` that `Variation.cylinderVariation_mem_W1p` gives, the class of the jet of
  `z ↦ e^{κ(s)} (Φ i z)⁻¹ (v.cylinderVariation i z)` (`Variation.coeFn_weightedCylinderVariation`).

## Main results

* `ThickenedTrajectory.Variation.cylinderVariation_mem_W1p`: for an admissible weight, a variation
  whose cylinder linearization vanishes near the ends has, on each cylinder, its reading in the
  frame times `e^{κ}` in `W1p F p`, for `1 ≤ p < ∞`. Near the ends the operator of
  `Φ.frameCoeff` on the reading vanishes
  (`CylinderFrame.frameCoeff_jet_toEquiv_symm_cylinderVariation` and
  `exists_cylinderFiniteTerm_eq_zero`), so the window bounds of `Sobolev/Decay.lean` hold at
  a rate `μ > δ` at which the shifted loops stay nondegenerate
  (`IsAdmissibleWeight.exists_mem_Ioo_isNondegenerateDysonSeriesLeft_shiftedLimitLoop`); they sum
  against the weight (`TauCeti.StripSobolev.memLp_jet_exp_smul_of_eLpNorm_le`), and Tau Ceti's
  `TauCeti.CylinderSobolev.toLp_jet_mem_W1p` gives the class in `W1p F p`.
* `ThickenedTrajectory.Variation.coe_continuousValue_weightedCylinderVariation`: for `2 < p`, the
  continuous representative of the weighted cylinder variation is the weighted reading itself, by
  Tau Ceti's `TauCeti.CylinderSobolev.coe_continuousValue_eq_of_ae_eq_jet`.
* `ThickenedTrajectory.Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL`: on the weighted
  cylinder variation and the variation at the extra marks, the cylinder component
  `weightedOperatorL + weightedFiniteTermL` of the weighted realization is a.e.
  `z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderLinearization w v i z)`. The jet of `e^{κ} η` is `e^{κ}`
  times the jet of `η` plus `κ' e^{κ} η` in the `∂ₛ` slot (`TauCeti.StripSobolev.jet_smul_fst`),
  which `weightedCoeff` cancels, and
  `CylinderFrame.frameCoeff_jet_toEquiv_symm_cylinderVariation` reads the rest.
* `CylinderFrame.continuous_inverse_comp_cylinderFiniteTerm`: the term of finite rank read in a
  frame, `z ↦ (Φ z).inverse ∘L x.cylinderFiniteTerm w i z`, is continuous; unlike the operator
  norm of the term itself, it does not depend on the charts of `M`.
* `CylinderFrame.memLp_exp_smul_inverse_comp_cylinderFiniteTerm`,
  `CylinderFrame.coeFn_weightedFiniteTermL`:
  for a continuous weight the weighted finite term, as an operator-valued section, lies in every
  `Lᵖ`, since it vanishes for `|s|` large, and `weightedFiniteTermL` sends `Q` to the class of its
  value at `Q`.
* `ThickenedTrajectory.Variation.deriv_χ_zero_mem_flowLineDirections`: the velocity of the
  starting points of the flow lines of a variation lies in `flowLineDirections`, since these
  points stay in the order polytope.

## Implementation notes

`CylinderFrame.weightedCoeff` and `CylinderFrame.weightedOperatorL` adapt Tau Ceti's
`TauCeti.SymplecticForm.floerWeightedSobolevOperator`; the proof of
`CylinderFrame.memLp_weightedCoeff` adapts that of
`TauCeti.SymplecticForm.memLp_floerJetCoeff_sub_smul_fst`; and
`CylinderFrame.coeFn_weightedOperatorL` adapts
`TauCeti.SymplecticForm.coeFn_floerWeightedSobolevOperator`; all three are in Tau Ceti's
`TauCeti/Geometry/Symplectic/Floer/Sobolev/Realization.lean`. Tau Ceti works on `H1` at `p = 2`
with the coefficient field `floerJetCoeff`; here the domain is `W1p F p` and the field is
`CylinderFrame.frameCoeff`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open Set Filter Topology TauCeti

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

open MeasureTheory NodalGluing
open scoped ContDiff ENNReal Manifold NNReal

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- **The weighted coefficient field.** For a weight `κ`, the coefficient field on jets
`z ↦ Φ.frameCoeff z - κ'(s) • fst` at `z = (s, t)`: conjugating the operator of `frameCoeff Φ`
by `e^{κ}`, so that it acts on `ζ = e^{κ} η` in place of `η`, subtracts `κ'(s) ζ`. -/
def weightedCoeff (κ : ℝ → ℝ) : ℝ × ℝ → F × F × F →L[ℝ] F :=
  fun z ↦ Φ.frameCoeff z - deriv κ z.1 • ContinuousLinearMap.fst ℝ F (F × F)

theorem weightedCoeff_apply (κ : ℝ → ℝ) (z : ℝ × ℝ) :
    Φ.weightedCoeff κ z = Φ.frameCoeff z - deriv κ z.1 • ContinuousLinearMap.fst ℝ F (F × F) :=
  (rfl)

/-- The weighted coefficient field on a jet `(a, b, c)` subtracts `κ'(s) a` from the coefficient
field of the frame. -/
@[simp]
theorem weightedCoeff_apply_apply (κ : ℝ → ℝ) (z : ℝ × ℝ) (v : F × F × F) :
    Φ.weightedCoeff κ z v = Φ.frameCoeff z v - deriv κ z.1 • v.1 :=
  (rfl)

/-- The weighted coefficient field has period one in `t`. -/
@[simp]
theorem weightedCoeff_add_one (κ : ℝ → ℝ) (s t : ℝ) :
    Φ.weightedCoeff κ (s, t + 1) = Φ.weightedCoeff κ (s, t) := by
  simp only [weightedCoeff_apply, frameCoeff_add_one]

/-- The principal part of the weighted coefficient field is that of the frame's field: the weight
only acts on the value component of a jet. -/
theorem weightedCoeff_apply_zero_fst (κ : ℝ → ℝ) (z : ℝ × ℝ) (b c : F) :
    Φ.weightedCoeff κ z (0, b, c) = b + Complex.I • c := by
  simp [frameCoeff_apply_zero_fst]

/-- **The weighted coefficient field is `C^k`** for a weight whose derivative is `C^k`, `k ≤ ∞`:
the coefficient field of the frame is smooth (`contDiff_frameCoeff`), and the weight enters the
field only through `κ'`. -/
theorem contDiff_weightedCoeff {k : WithTop ℕ∞} [ENat.LEInfty k] {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ k (deriv κ)) : ContDiff ℝ k (Φ.weightedCoeff κ) := by
  have hk : k ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := ENat.LEInfty.out
  have := Φ.finiteDimensional
  -- Pointwise on jets: the scalar action of `ℝ` on the operators, which comes through `ℂ`, is not
  -- the one that `ContDiff.smul` finds on a normed space of operators.
  refine contDiff_clm_apply_iff.2 fun v ↦ ?_
  simp only [weightedCoeff_apply_apply]
  exact (contDiff_clm_apply_iff.1 (Φ.contDiff_frameCoeff.of_le hk) v).sub
    ((hκ.comp contDiff_fst).smul contDiff_const)

/-- **The weighted coefficient field is essentially bounded** on the strip when the weight has
bounded derivative: `frameCoeff Φ` is (`memLp_frameCoeff`), and so is `κ'(s) • fst`. -/
theorem memLp_weightedCoeff {κ : ℝ → ℝ} {C : ℝ}
    (hκ : ∀ s, ‖deriv κ s‖ ≤ C) : MemLp (Φ.weightedCoeff κ) ∞ StripSobolev.stripMeasure := by
  have := Φ.finiteDimensional
  -- The type is given so that `MemLp.sub` takes the normed structure of the operators.
  refine MemLp.sub (E := F × F × F →L[ℝ] F) Φ.memLp_frameCoeff
    (memLp_top_of_bound ?_ C (Eventually.of_forall fun z ↦ ?_))
  · exact (((measurable_deriv κ).comp measurable_fst).smul_const _).aestronglyMeasurable
  · refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans (hκ z.1)
    rw [smul_apply, ContinuousLinearMap.coe_fst', norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)

/-- **The weighted coefficient field is bounded** at every point of the plane when the weight has
bounded derivative: `frameCoeff Φ` is (`exists_norm_frameCoeff_le`), and so is `κ'(s) • fst`. -/
theorem exists_norm_weightedCoeff_le {κ : ℝ → ℝ} {C : ℝ} (hκ : ∀ s, ‖deriv κ s‖ ≤ C) :
    ∃ K : ℝ≥0, ∀ z, ‖Φ.weightedCoeff κ z‖ ≤ K := by
  have := Φ.finiteDimensional
  obtain ⟨D, hD⟩ := Φ.exists_norm_frameCoeff_le
  refine ⟨(D + C).toNNReal, fun z ↦ ?_⟩
  have hDC : 0 ≤ D + C :=
    add_nonneg ((hD z).trans' (by positivity)) ((norm_nonneg _).trans (hκ z.1))
  refine (ContinuousLinearMap.opNorm_le_bound _ hDC fun v ↦ ?_).trans (Real.le_coe_toNNReal _)
  rw [weightedCoeff_apply_apply, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (((Φ.frameCoeff z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hD z) (norm_nonneg _))) ?_)
  rw [norm_smul]
  exact mul_le_mul (hκ z.1) (norm_fst_le v) (norm_nonneg _) ((norm_nonneg _).trans (hκ z.1))

/-- **The elliptic part of the weighted realization on a cylinder.** For a weight `κ`, the
first-order operator `TauCeti.jetOperator` of the field `Φ.weightedCoeff κ` on `W1p F p`. It is
the operator of `frameCoeff Φ` conjugated by `e^{κ}`, acting on the jets of `ζ = e^{κ} η`. It is
`0` by convention when the field is not essentially bounded; it is not when `κ'` is bounded
(`memLp_weightedCoeff`). -/
def weightedOperatorL (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CylinderSobolev.W1p F p →L[ℝ] Lp F p StripSobolev.stripMeasure :=
  (jetOperator p StripSobolev.stripMeasure (Φ.weightedCoeff κ)).comp
    (CylinderSobolev.W1p F p).subtypeL

theorem weightedOperatorL_def (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Φ.weightedOperatorL κ p =
      (jetOperator p StripSobolev.stripMeasure (Φ.weightedCoeff κ)).comp
        (CylinderSobolev.W1p F p).subtypeL :=
  (rfl)

theorem weightedOperatorL_apply (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ζ : CylinderSobolev.W1p F p) :
    Φ.weightedOperatorL κ p ζ = jetOperator p StripSobolev.stripMeasure (Φ.weightedCoeff κ) ζ :=
  (rfl)

/-- For a weight with bounded derivative, the elliptic part acts pointwise on the jet of `ζ`. -/
theorem coeFn_weightedOperatorL {κ : ℝ → ℝ} {C : ℝ}
    (hκ : ∀ s, ‖deriv κ s‖ ≤ C) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ζ : CylinderSobolev.W1p F p) :
    Φ.weightedOperatorL κ p ζ =ᵐ[StripSobolev.stripMeasure]
      fun z ↦ Φ.weightedCoeff κ z ((ζ : Lp (F × F × F) p StripSobolev.stripMeasure) z) := by
  rw [weightedOperatorL_apply]
  exact coeFn_jetOperator (Φ.memLp_weightedCoeff hκ) _

/-- **The term of finite rank read in a frame is continuous** in the point of the cylinder, as a
map into the continuous linear maps to `F`: on each vector it is the reading in the frame of a
vector field along the cylinder that is continuous into the tangent bundle
(`contMDiff_cylinderFiniteTerm_tangentBundle`, `CylinderFrame.continuous_toEquiv_symm_apply`),
and its domain is finite-dimensional. Both `Φ z` and the value of the term are read in the chart
at `x.u (cylinderPoint i z)`, so the composite does not depend on the charts of `M`. -/
theorem continuous_inverse_comp_cylinderFiniteTerm :
    Continuous fun z ↦ (Φ z).inverse ∘L x.cylinderFiniteTerm w i z := by
  refine continuous_clm_apply.2 fun Q ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ← Φ.coe_toEquiv, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe]
  exact Φ.continuous_toEquiv_symm_apply
    (x.contMDiff_cylinderFiniteTerm_tangentBundle w i Q).continuous

/-- For a continuous weight `κ`, the weighted term of finite rank as an operator-valued section,
`z ↦ e^{κ(s)} (Φ z)⁻¹ ∘ x.cylinderFiniteTerm w i z`, lies in every `Lᵖ` of the strip: it is
continuous (`continuous_inverse_comp_cylinderFiniteTerm`), and zero for `|s|` large
(`exists_cylinderFiniteTerm_eq_zero`). -/
theorem memLp_exp_smul_inverse_comp_cylinderFiniteTerm {κ : ℝ → ℝ} (hκ : Continuous κ)
    (p : ℝ≥0∞) :
    MemLp (fun z ↦ Real.exp (κ z.1) • ((Φ z).inverse ∘L x.cylinderFiniteTerm w i z)) p
      StripSobolev.stripMeasure := by
  obtain ⟨R, hR⟩ := x.exists_cylinderFiniteTerm_eq_zero w i
  refine StripSobolev.memLp_stripMeasure_of_continuous (R := R) ?_
    (fun z hz ↦ by simp [hR z hz.le]) p
  exact (Real.continuous_exp.comp (hκ.comp continuous_fst)).smul
    (Φ.continuous_inverse_comp_cylinderFiniteTerm w)

open scoped Classical in
/-- **The term of finite rank of the weighted realization on a cylinder.** For a continuous
weight `κ`, the map sending a vector `Q` of the domain of `x.cylinderFiniteTerm w i` to the class
in `Lᵖ` of the section `z ↦ e^{κ(s)} (Φ z)⁻¹ (x.cylinderFiniteTerm w i z Q)`
(`coeFn_weightedFiniteTermL`): the term of finite rank read in the frame, on the weighted section
`ζ = e^{κ} η`. It evaluates at `Q`, through `ContinuousLinearMap.compLpL₂`, the class in `Lᵖ` of
the operator-valued section (`memLp_exp_smul_inverse_comp_cylinderFiniteTerm`). It is `0` by
convention when `κ` is not continuous. -/
def weightedFiniteTermL (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    x.FiniteDirections →L[ℝ] Lp F p StripSobolev.stripMeasure :=
  if hκ : Continuous κ then
    ContinuousLinearMap.flip
      ((ContinuousLinearMap.apply ℝ F).compLpL₂ p StripSobolev.stripMeasure)
        ((Φ.memLp_exp_smul_inverse_comp_cylinderFiniteTerm w hκ p).toLp _)
  else 0

open scoped Classical in
theorem weightedFiniteTermL_def (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Φ.weightedFiniteTermL w κ p =
      if hκ : Continuous κ then
        ContinuousLinearMap.flip
          ((ContinuousLinearMap.apply ℝ F (E' := x.FiniteDirections)).compLpL₂ p
            StripSobolev.stripMeasure)
            ((Φ.memLp_exp_smul_inverse_comp_cylinderFiniteTerm w hκ p).toLp _)
      else 0 :=
  (rfl)

theorem weightedFiniteTermL_apply_of_continuous {κ : ℝ → ℝ} (hκ : Continuous κ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (Q : x.FiniteDirections) :
    Φ.weightedFiniteTermL w κ p Q = (ContinuousLinearMap.apply ℝ F Q).compLp
      ((Φ.memLp_exp_smul_inverse_comp_cylinderFiniteTerm w hκ p).toLp _) := by
  rw [weightedFiniteTermL_def, dite_eq_left hκ, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply]

theorem weightedFiniteTermL_of_not_continuous {κ : ℝ → ℝ} (hκ : ¬ Continuous κ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Φ.weightedFiniteTermL w κ p = 0 := by
  rw [weightedFiniteTermL_def, dite_eq_right hκ]

/-- For a continuous weight, the weighted term of finite rank on `Q` is almost everywhere the
section `z ↦ e^{κ(s)} (Φ z)⁻¹ (x.cylinderFiniteTerm w i z Q)`. -/
theorem coeFn_weightedFiniteTermL {κ : ℝ → ℝ} (hκ : Continuous κ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Q : x.FiniteDirections) :
    Φ.weightedFiniteTermL w κ p Q =ᵐ[StripSobolev.stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ z).inverse (x.cylinderFiniteTerm w i z Q) := by
  rw [Φ.weightedFiniteTermL_apply_of_continuous w hκ]
  filter_upwards [ContinuousLinearMap.coeFn_compLp' (ContinuousLinearMap.apply ℝ F Q) _,
    (Φ.memLp_exp_smul_inverse_comp_cylinderFiniteTerm w hκ p).coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂]
  simp

end CylinderFrame

/-- **For an admissible weight, the weighted coefficient field is smooth**, on each cylinder:
the weight is smooth, hence so is its derivative. -/
theorem IsAdmissibleWeight.contDiff_weightedCoeff {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) (i : Fin (x.domain.length + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) ((Φ i).weightedCoeff κ) :=
  (Φ i).contDiff_weightedCoeff (contDiff_infty_iff_deriv.1 h.contDiff).2

open StripSobolev (jet stripMeasure) in
/-- **Cylinder variations lie in the weighted space.** Let `κ` be an admissible weight of rate
`δ` for frames `Φ i` along the cylinders, and `1 ≤ p < ∞`. If the cylinder linearization
`x.cylinderLinearization w v i z` of a variation `v` vanishes for `|z.1|` large, then the
variation on the cylinder `i`, read in the frame and multiplied by the weight, the map
`z ↦ e^{κ(z.1)} (Φ i z)⁻¹ (v.cylinderVariation i z)`, has its jet in `Lᵖ` of the strip, and
the class of that jet lies in `TauCeti.CylinderSobolev.W1p F p`. -/
theorem Variation.cylinderVariation_mem_W1p {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (v : x.Variation) (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0) :
    ∃ hj : MemLp (jet fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z)) p
        stripMeasure,
      hj.toLp _ ∈ CylinderSobolev.W1p F p := by
  set ζ : ℝ × ℝ → F := fun z ↦ (Φ i z).inverse (v.cylinderVariation i z)
  have hζeq : ζ = fun z ↦ ((Φ i).toEquiv z).symm (v.cylinderVariation i z) :=
    (Φ i).inverse_cylinderVariation_eq_toEquiv_symm v
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := hζeq ▸ (Φ i).contDiff_toEquiv_symm_cylinderVariation v
  have hper : ∀ s t, ζ (s, t + 1) = ζ (s, t) :=
    hζeq ▸ (Φ i).toEquiv_symm_cylinderVariation_add_one v
  -- The reading is bounded near the ends, since it tends to `0` there.
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, ∀ z : ℝ × ℝ, R₁ ≤ |z.1| → ‖ζ z‖ ≤ 1 := by
    have hev := (hζeq ▸ (Φ i).tendsto_toEquiv_symm_cylinderVariation v).norm.eventually
      (ge_mem_nhds (by simp : ‖(0 : F)‖ < 1))
    obtain ⟨S, hS, hsub⟩ := mem_comap.1 hev
    obtain ⟨R₁, hR₁⟩ := mem_atTop_sets.1 hS
    exact ⟨R₁, fun z hz ↦ hsub (hR₁ _ hz)⟩
  -- Near the ends the operator of the coefficient field vanishes on the reading.
  obtain ⟨R₂, hR₂⟩ := hv
  obtain ⟨R₃, hR₃⟩ := x.exists_cylinderFiniteTerm_eq_zero w i
  set R := max (max R₁ R₂) R₃
  have hop (z : ℝ × ℝ) (hz : R ≤ |z.1|) : (Φ i).frameCoeff z (jet ζ z) = 0 := by
    rw [hζeq, (Φ i).frameCoeff_jet_toEquiv_symm_cylinderVariation v w z,
      hR₂ z ((le_max_right _ _).trans ((le_max_left _ _).trans hz)),
      hR₃ z ((le_max_right _ _).trans hz)]
    simp only [zero_apply, map_zero, sub_zero]
    -- The `0` is a vector of `TangentSpace I _`, which `map_zero` above does not match.
    exact map_zero ((Φ i).toEquiv z).symm
  have hM (z : ℝ × ℝ) (hz : R ≤ |z.1|) : ‖ζ z‖ ≤ 1 :=
    hR₁ z ((le_max_left _ _).trans ((le_max_left _ _).trans hz))
  -- Window bounds at a rate `μ > δ` at which the shifted loops are still nondegenerate.
  obtain ⟨μ, ⟨hδμ, -⟩, hdbot, hdtop⟩ :=
    h.exists_mem_Ioo_isNondegenerateDysonSeriesLeft_shiftedLimitLoop (lt_add_one δ)
  have hμ : 0 ≤ μ := h.pos.le.trans hδμ.le
  obtain ⟨C₀, hC₀⟩ := (Φ i).exists_eLpNorm_jet_le_mul_exp_atTop_of_ne_top hμ le_rfl
    (fun δ' hδ' ↦ by
      simpa [(Φ i).coe_shiftedLimitLoopAtTop] using hdtop i δ' hδ')
    (hζ.of_le (by norm_cast)) hper (s₀ := R) (K := 1) (C := 0)
    (fun z hz ↦ hM z (hz.trans (le_abs_self _)))
    (fun z hz ↦ by rw [hop z (hz.trans (le_abs_self _))]; simp) hp
  obtain ⟨C₁, hC₁⟩ := (Φ i).exists_eLpNorm_jet_le_mul_exp_atBot_of_ne_top hμ le_rfl
    (fun δ' hδ' ↦ by
      simpa [(Φ i).coe_shiftedLimitLoopAtBot] using hdbot i δ' hδ')
    (hζ.of_le (by norm_cast)) hper (s₀ := -R) (K := 1) (C := 0)
    (fun z hz ↦ hM z (le_neg.1 hz |>.trans (neg_le_abs _)))
    (fun z hz ↦ by rw [hop z (le_neg.1 hz |>.trans (neg_le_abs _))]; simp) hp
  -- The weight grows at most at rate `δ` and has bounded derivative.
  obtain ⟨R₀, hR₀⟩ := h.exists_deriv_eq
  obtain ⟨c, hc⟩ := exists_le_mul_abs_add_of_deriv_le (h.contDiff.differentiable (by simp))
    h.pos.le (fun s hs ↦ ((hR₀ s).1 hs).ge) (fun s hs ↦ ((hR₀ s).2 hs).le)
  obtain ⟨L, hL⟩ := h.exists_norm_deriv_le
  have hj := StripSobolev.memLp_jet_exp_smul_of_eLpNorm_le
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp (hζ.of_le (by norm_cast))
    (h.contDiff.of_le (by norm_cast))
    (fun s ↦ (Real.norm_eq_abs _).symm.le.trans (hL s)) hδμ hc hC₀ hC₁
  exact ⟨hj, CylinderSobolev.toLp_jet_mem_W1p hp
    (((Φ i).contDiff_exp_smul_inverse h.contDiff (v.contMDiff_cylinderVariation i)).of_le
      (by norm_cast)) ((Φ i).exp_smul_inverse_cylinderVariation_add_one v κ) hj⟩

open StripSobolev (jet stripMeasure)

/-- **The weighted cylinder variation.** For an admissible weight `κ` of rate `δ`, `1 ≤ p < ∞`,
and a variation `v` whose cylinder linearization on the cylinder `i` vanishes for `|z.1|` large,
the element of `TauCeti.CylinderSobolev.W1p F p` given by
`Variation.cylinderVariation_mem_W1p`: the class of the jet of the weighted reading
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (v.cylinderVariation i z)` (`coe_weightedCylinderVariation`). -/
def Variation.weightedCylinderVariation {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ}
    (h : IsAdmissibleWeight Φ κ δ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (v : x.Variation)
    (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0) :
    CylinderSobolev.W1p F p :=
  ⟨_, (v.cylinderVariation_mem_W1p w h hp i hv).choose_spec⟩

/-- The weighted cylinder variation is the class in `Lᵖ` of the jet of the weighted reading. -/
theorem Variation.coe_weightedCylinderVariation {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (v : x.Variation) (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0)
    (hj : MemLp (jet fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z)) p
      stripMeasure) :
    (v.weightedCylinderVariation w h hp i hv : Lp (F × F × F) p stripMeasure) = hj.toLp _ :=
  (rfl)

/-- The weighted cylinder variation is almost everywhere the jet of the weighted reading. -/
theorem Variation.coeFn_weightedCylinderVariation {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (v : x.Variation) (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0) :
    (v.weightedCylinderVariation w h hp i hv : Lp (F × F × F) p stripMeasure) =ᵐ[stripMeasure]
      jet fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z) := by
  obtain ⟨hj, -⟩ := v.cylinderVariation_mem_W1p w h hp i hv
  rw [v.coe_weightedCylinderVariation w h hp i hv hj]
  exact hj.coeFn_toLp

/-- For `2 < p < ∞`, the continuous representative of the weighted cylinder variation is the
weighted reading `z ↦ e^{κ(s)} (Φ i z)⁻¹ (v.cylinderVariation i z)` itself. -/
theorem Variation.coe_continuousValue_weightedCylinderVariation [CompleteSpace F]
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp : p ≠ ⊤) (v : x.Variation)
    (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0) :
    ⇑(CylinderSobolev.continuousValue p (v.weightedCylinderVariation w h hp i hv)) =
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z) :=
  CylinderSobolev.coe_continuousValue_eq_of_ae_eq_jet hp2 hp
    ((Φ i).contDiff_exp_smul_inverse h.contDiff (v.contMDiff_cylinderVariation i)).continuous
    ((Φ i).exp_smul_inverse_cylinderVariation_add_one v κ) _
    (v.coeFn_weightedCylinderVariation w h hp i hv)

/-- **The cylinder component of the weighted realization on a variation.** For an admissible
weight `κ`, `1 ≤ p < ∞` and a variation `v` whose cylinder linearization on the cylinder `i`
vanishes for `|z.1|` large, the elliptic part `weightedOperatorL` on the weighted cylinder
variation plus the term of finite rank `weightedFiniteTermL` on the variation at the extra marks,
`deriv v.χ 0` and `deriv v.e 0`, is almost everywhere the weighted reading
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderLinearization w v i z)` of the cylinder linearization. -/
theorem Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (v : x.Variation) (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0) :
    ⇑((Φ i).weightedOperatorL κ p (v.weightedCylinderVariation w h hp i hv) +
        (Φ i).weightedFiniteTermL w κ p
          ((fun z ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0)) =ᵐ[stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (x.cylinderLinearization w v i z) := by
  obtain ⟨C, hC⟩ := h.exists_norm_deriv_le
  filter_upwards [Lp.coeFn_add
      ((Φ i).weightedOperatorL κ p (v.weightedCylinderVariation w h hp i hv))
      ((Φ i).weightedFiniteTermL w κ p ((fun z ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0)),
    (Φ i).coeFn_weightedOperatorL hC p (v.weightedCylinderVariation w h hp i hv),
    (Φ i).coeFn_weightedFiniteTermL w h.contDiff.continuous p
      ((fun z ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0),
    v.coeFn_weightedCylinderVariation w h hp i hv] with z h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, h₃, h₄]
  have he := (Φ i).inverse_cylinderVariation_eq_toEquiv_symm v
  -- The jet of `e^{κ} η` is `e^{κ}` times the jet of `η`, plus `κ' e^{κ} η` in the `∂ₛ` slot.
  have hjet := StripSobolev.jet_smul_fst (β := fun s ↦ Real.exp (κ s))
    (ξ := fun z ↦ (Φ i z).inverse (v.cylinderVariation i z))
    ((Real.hasDerivAt_exp _).comp _ (h.contDiff.differentiable (by simp) z.1).hasDerivAt)
    (he ▸ ((Φ i).contDiff_toEquiv_symm_cylinderVariation v).differentiable (by simp) z)
  beta_reduce at hjet
  rw [hjet, CylinderFrame.weightedCoeff_apply_apply, map_add, map_smul,
    CylinderFrame.frameCoeff_apply_zero_fst, he,
    (Φ i).frameCoeff_jet_toEquiv_symm_cylinderVariation v w,
    (Φ i).inverse_apply z (x.cylinderLinearization w v i z),
    (Φ i).inverse_apply z (v.cylinderVariation i z),
    (Φ i).inverse_apply z (x.cylinderFiniteTerm w i z _)]
  simp only [Prod.fst_add, Prod.smul_fst, StripSobolev.jet_apply, smul_zero, add_zero]
  module

variable [CompleteSpace F]

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- **The weighted value at a point.** For a weight `κ` and an element `ζ` of `W1p F p`, the
tangent vector `Φ z (e^{-κ(s)} ζ(z))` at the point `z = (s, t)` of the cylinder, where `ζ(z)` is
the value of the continuous representative of `ζ` (`TauCeti.CylinderSobolev.continuousValue`).
It is the value at `z` of the section `Φ η` with `ζ = e^{κ} η`. -/
def weightedEvalL (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : ℝ × ℝ) :
    CylinderSobolev.W1p F p →L[ℝ] E :=
  (Φ z).comp (Real.exp (-κ z.1) •
    (BoundedContinuousFunction.evalCLM ℝ z).comp (CylinderSobolev.continuousValue p))

@[simp]
theorem weightedEvalL_apply (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : ℝ × ℝ)
    (ζ : CylinderSobolev.W1p F p) :
    Φ.weightedEvalL κ p z ζ = Φ z (Real.exp (-κ z.1) • CylinderSobolev.continuousValue p ζ z) := by
  simp [weightedEvalL]

end CylinderFrame

variable (x) in
/-- **The directions of the starting points of the flow lines**: the vectors
`c : Fin (x.domain.length + 1) → Fin n → ℝ` such that, for each flow line `i`, `c i` lies in
`faceDirections (x.flowLine i 0)`: it vanishes on every coordinate where the starting point
`x.flowLine i 0` is `0` or `1`, and takes equal values on any two coordinates where
`x.flowLine i 0` takes equal values. These are the directions of the smallest face of the order
polytope that contains `x.flowLine i 0`: a smooth curve in the order polytope through this point
keeps such coordinates equal to `0`, to `1` and to each other to first order, since their
differences have a fixed sign along it. -/
def flowLineDirections : Submodule ℝ (Fin (x.domain.length + 1) → Fin n → ℝ) :=
  Submodule.pi Set.univ fun i ↦ faceDirections (x.flowLine i 0)

theorem flowLineDirections_def :
    x.flowLineDirections = Submodule.pi Set.univ fun i ↦ faceDirections (x.flowLine i 0) :=
  (rfl)

theorem mem_flowLineDirections_iff {c : Fin (x.domain.length + 1) → Fin n → ℝ} :
    c ∈ x.flowLineDirections ↔
      ∀ i, (∀ j, x.flowLine i 0 j = 0 ∨ x.flowLine i 0 j = 1 → c i j = 0) ∧
        ∀ j k, x.flowLine i 0 j = x.flowLine i 0 k → c i j = c i k := by
  simp only [flowLineDirections_def, Submodule.mem_pi, Set.mem_univ, true_implies,
    mem_faceDirections_iff]

/-- **The flow-line directions of a variation.** For a variation `v`, the velocity
`deriv v.χ 0` of the starting points of the flow lines lies in `x.flowLineDirections`: each
`v.χ τ i` stays in the order polytope, so a coordinate equal to `0` or `1` at `τ = 0`, and the
difference of two coordinates equal at `τ = 0`, have a local extremum at `τ = 0`, where their
derivative vanishes. -/
theorem Variation.deriv_χ_zero_mem_flowLineDirections (v : x.Variation) :
    deriv v.χ 0 ∈ x.flowLineDirections := by
  have hχ := v.hasDerivAt_χ_apply 0
  have h₀ (i) : v.χ 0 i = x.flowLine i 0 := by simp
  refine x.mem_flowLineDirections_iff.2 fun i ↦ ⟨fun j hj ↦ ?_, fun j k hjk ↦ ?_⟩
  · exact (hχ i).apply_eq_zero_of_mem_orderPolytope (v.mem_orderPolytope · i) (h₀ i ▸ hj)
  rcases le_total j k with hle | hle
  · exact (hχ i).apply_eq_apply_of_mem_orderPolytope (v.mem_orderPolytope · i) hle (h₀ i ▸ hjk)
  · exact ((hχ i).apply_eq_apply_of_mem_orderPolytope (v.mem_orderPolytope · i) hle
      (h₀ i ▸ hjk.symm)).symm

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
