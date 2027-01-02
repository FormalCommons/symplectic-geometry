/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetOfContDiff
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Variation

/-!
# The cylinder component of the weighted realization on a variation, for any weighted class

Let `x` be a thickened Floer trajectory, `Φ i` frames along its cylinders, `κ` an admissible weight
and `v` a variation of `x`. On the cylinder `i`, the cylinder component
`weightedOperatorL + weightedFiniteTermL` of the weighted realization `sobolevL` sends an element
`ζ` of `W1p F r` that represents the weighted reading `z ↦ e^{κ(s)} (Φ i z)⁻¹ (v.cylinderVariation
i z)`, together with the variation of `v` at the extra marks, to the weighted reading
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderLinearization w v i z)` of the cylinder linearization.

The first statement takes `ζ` as given, so that it applies where the vanishing of the cylinder
linearization of `v` near the ends is what one wants to prove, as when `v` is built from a
preimage under `sobolevL`. When that vanishing is known, the class
`Variation.weightedCylinderVariation` of `Weighted/Cylinder.lean` exists and is such a `ζ`.

## Main results

* `ThickenedTrajectory.Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL_of_ae_eq_jet`:
  the identity for any `ζ` that is almost everywhere the jet of the weighted reading of `v`, for
  `1 ≤ r ≤ ∞`.
* `ThickenedTrajectory.Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL`: the identity
  for `ζ = v.weightedCylinderVariation`, for `1 ≤ r < ∞`, when the cylinder linearization of `v`
  vanishes near the ends (`Variation.coeFn_weightedCylinderVariation`).
* `ThickenedTrajectory.Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL_of_continuousValue`
  gives the identity for any `ζ` whose continuous representative is the weighted reading of `v`, for
  `2 < r < ∞`. Since that reading is smooth, `ζ` is then almost everywhere its jet, by
  `TauCeti.CylinderSobolev.ae_eq_jet_continuousValue_of_contDiffOn`.

## Proof

The jet of `e^{κ} η` is `e^{κ}` times the jet of `η` plus `κ' e^{κ} η` in the `∂ₛ` slot
(`TauCeti.StripSobolev.jet_smul_fst`), which the weighted coefficient field cancels, and
`CylinderFrame.frameCoeff_jet_toEquiv_symm_cylinderVariation`, which holds for every variation,
reads the rest.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open Set Filter Topology TauCeti MeasureTheory
open StripSobolev (jet stripMeasure)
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
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The cylinder component of the weighted realization on a variation, for a class given by
its jet.** For an admissible weight `κ`, `1 ≤ r ≤ ∞`, a variation `v`, a cylinder `i` and an
element `ζ` of `W1p F r` that is almost everywhere on the strip the jet of the weighted reading
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (v.cylinderVariation i z)`, the elliptic part `weightedOperatorL` at `ζ`
plus the term of finite rank `weightedFiniteTermL` at the variation at the extra marks,
`deriv v.χ 0` and `deriv v.e 0`, is almost everywhere the weighted reading
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderLinearization w v i z)` of the cylinder linearization. -/
theorem Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL_of_ae_eq_jet
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (v : x.Variation) (i : Fin (x.domain.length + 1))
    (ζ : CylinderSobolev.W1p F r)
    (hζ : (ζ : Lp (F × F × F) r stripMeasure) =ᵐ[stripMeasure]
      jet fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z)) :
    ⇑((Φ i).weightedOperatorL κ r ζ +
        (Φ i).weightedFiniteTermL w κ r
          ((fun z ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0)) =ᵐ[stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (x.cylinderLinearization w v i z) := by
  obtain ⟨C, hC⟩ := h.exists_norm_deriv_le
  filter_upwards [Lp.coeFn_add ((Φ i).weightedOperatorL κ r ζ)
      ((Φ i).weightedFiniteTermL w κ r ((fun z ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0)),
    (Φ i).coeFn_weightedOperatorL hC r ζ,
    (Φ i).coeFn_weightedFiniteTermL w h.contDiff.continuous r
      ((fun z ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0), hζ] with z h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, h₃, h₄]
  have he := (Φ i).inverse_cylinderVariation_eq_toEquiv_symm v
  -- The jet of `e^{κ} η` is `e^{κ}` times the jet of `η`, plus `κ' e^{κ} η` in the `∂ₛ` slot.
  have hjet := StripSobolev.jet_smul_fst (β := fun s ↦ Real.exp (κ s))
    (ξ := fun z ↦ (Φ i z).inverse (v.cylinderVariation i z))
    ((Real.hasDerivAt_exp _).comp _ (h.contDiff.differentiable (by simp) z.1).hasDerivAt)
    (((Φ i).contDiff_inverse_apply le_rfl (v.contMDiff_cylinderVariation i)).differentiable
      (by simp) z)
  beta_reduce at hjet
  rw [hjet, CylinderFrame.weightedCoeff_apply_apply, map_add, map_smul,
    CylinderFrame.frameCoeff_apply_zero_fst, he,
    (Φ i).frameCoeff_jet_toEquiv_symm_cylinderVariation v w,
    (Φ i).inverse_apply z (x.cylinderLinearization w v i z),
    (Φ i).inverse_apply z (v.cylinderVariation i z),
    (Φ i).inverse_apply z (x.cylinderFiniteTerm w i z _)]
  simp only [Prod.fst_add, Prod.smul_fst, StripSobolev.jet_apply, smul_zero, add_zero]
  module

/-- **The cylinder component of the weighted realization on a variation.** For an admissible
weight `κ`, `1 ≤ r < ∞` and a variation `v` whose cylinder linearization on the cylinder `i`
vanishes for `|z.1|` large, the elliptic part `weightedOperatorL` on the weighted cylinder
variation plus the term of finite rank `weightedFiniteTermL` on the variation at the extra marks,
`deriv v.χ 0` and `deriv v.e 0`, is almost everywhere the weighted reading
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderLinearization w v i z)` of the cylinder linearization. -/
theorem Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ⊤) (v : x.Variation) (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0) :
    ⇑((Φ i).weightedOperatorL κ r (v.weightedCylinderVariation w h hr i hv) +
        (Φ i).weightedFiniteTermL w κ r
          ((fun z ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0)) =ᵐ[stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (x.cylinderLinearization w v i z) :=
  v.coeFn_weightedOperatorL_add_weightedFiniteTermL_of_ae_eq_jet w h i _
    (v.coeFn_weightedCylinderVariation w h hr i hv)

/-- **The cylinder component of the weighted realization on a variation, for a class given by
its continuous representative.** For an admissible weight `κ`, `2 < r < ∞`, a variation `v`, a
cylinder `i` and an element `ζ` of `W1p F r` whose continuous representative is the weighted
reading `z ↦ e^{κ(s)} (Φ i z)⁻¹ (v.cylinderVariation i z)`, the elliptic part `weightedOperatorL`
at `ζ` plus the term of finite rank `weightedFiniteTermL` at the variation at the extra marks,
`deriv v.χ 0` and `deriv v.e 0`, is almost everywhere the weighted reading
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderLinearization w v i z)` of the cylinder linearization. No
decay of the cylinder linearization is assumed. -/
theorem Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL_of_continuousValue
    [CompleteSpace F] {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ}
    (h : IsAdmissibleWeight Φ κ δ) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr2 : 2 < r) (hr : r ≠ ⊤)
    (v : x.Variation) (i : Fin (x.domain.length + 1)) (ζ : CylinderSobolev.W1p F r)
    (hζ : ⇑(CylinderSobolev.continuousValue r ζ) =
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z)) :
    ⇑((Φ i).weightedOperatorL κ r ζ +
        (Φ i).weightedFiniteTermL w κ r
          ((fun z ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0)) =ᵐ[stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (x.cylinderLinearization w v i z) := by
  refine v.coeFn_weightedOperatorL_add_weightedFiniteTermL_of_ae_eq_jet w h i ζ ?_
  rw [← hζ]
  refine CylinderSobolev.ae_eq_jet_continuousValue_of_contDiffOn hr2 hr ζ ?_
  rw [hζ]
  exact (((Φ i).contDiff_exp_smul_inverse h.contDiff
    (v.contMDiff_cylinderVariation i)).of_le (by norm_cast)).contDiffOn

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
