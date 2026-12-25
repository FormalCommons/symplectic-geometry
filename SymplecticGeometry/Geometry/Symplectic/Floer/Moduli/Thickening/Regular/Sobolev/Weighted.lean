/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Comparison
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Loop
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereComparison
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.PullbackFiber
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Sobolev.Strip.WindowDecay
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Decay
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FiniteTermDecay
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Variation
import SymplecticGeometry.Geometry.Symplectic.StableMap.Sobolev.NodeSubspace
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedAbs
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator

/-!
# Admissible weights and the weighted realization of a thickened Floer trajectory

The linearized operator of a thickened Floer trajectory `x` is made Fredholm on weighted Sobolev
spaces: on the cylinder `i`, read in a frame `Φ i : x.CylinderFrame i F`, a section `η` lies in
the weighted space when `e^{κ} η` lies in `W^{1,p}`, for a smooth weight `κ : ℝ → ℝ` whose
derivative is `-δ` near `-∞` and `δ` near `+∞`. Conjugating by `e^{κ}` shifts the limit loops of
the frame: near `-∞` the stationary operator becomes that of `Φ.limitLoopAtBot + δ i`, near `+∞`
that of `Φ.limitLoopAtTop - δ i`. This file fixes which rates `δ` are allowed, and defines the
domain of the weighted realization of the linearization, and the realization itself, with its
two pieces on each cylinder and on each sphere.

## Main definitions

* `CylinderFrame.shiftedLimitLoopAtBot`, `CylinderFrame.shiftedLimitLoopAtTop`: the limit loops
  shifted by `δ' i` at `-∞` and by `-δ' i` at `+∞`, where `i` acts as the operator
  `Complex.I • ContinuousLinearMap.id ℝ F`.
* `ThickenedTrajectory.IsAdmissibleWeight w Φ κ δ`: `δ > 0`; `κ` is smooth with derivative `∓δ`
  outside a compact interval; for every `δ' ∈ [0, δ]` the shifted limit loops of every frame
  `Φ i` have return maps without eigenvalue one; and the term of finite rank of the cylinder
  linearization, read in the frames, decays at some rate above `δ`.
* `ThickenedTrajectory.flowLineDirections`: the directions of the starting points of the flow
  lines that keep their coordinates equal to `0` or `1` fixed and their equal coordinates equal.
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
* `ThickenedTrajectory.sobolevEvalL` and `ThickenedTrajectory.sobolevNodeDiffL`: the value, read in
  `E`, at a point of the normalization of the domain, of an element of the product of `W1p F p`
  over the cylinders, of `SobolevSection (𝒜 a) volume p 1` over the spheres `a`, of the
  directions of the flow lines and of the directions of the obstruction spaces; and the
  differences of these values at the two points of each node that is not between two consecutive
  cylinders.
* `ThickenedTrajectory.sobolevDomain Φ 𝒜 κ p`: the subspace of that product of the elements whose
  directions of the flow lines lie in `flowLineDirections` and whose node differences vanish
  (`mem_sobolevDomain_iff`). It follows the stable-map version `StableMap.sobolevDomain`, with a
  structure `J_a` on each sphere, that of the flow line at the point of attachment of `a`, and
  with the weighted cylinders; on the spheres, the values are those of the stable-map evaluation
  `StableMap.sobolevEvalL`, with the structure `J_a` on the sphere `a`. The exponent satisfies
  `2 < p`, so that the sections have continuous representatives.
* `ThickenedTrajectory.sphereSobolevSuccL hf 𝒜 p k` and
  `ThickenedTrajectory.sphereSobolevK hf 𝒜 p w`:
  the two parts of the sphere component of the weighted realization, on a sphere `a`, for a smooth
  map `f` that agrees with `x.u` on `a` (`hf`) and a finite bundle atlas `𝒜` of
  `J_a.pullbackComplexStructure f`. The first is the realization
  `TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL` of the Cauchy–Riemann operator of
  `sphereLinearization_eq_add`; it agrees with that operator on smooth sections
  (`coe_sphereSobolevSuccL_ofContMDiffSection`). The second is its term of finite rank
  `sphereSplittingForm`, read as Sobolev `(0,1)`-forms of order `0` through
  `TauCeti.smoothZeroOneSectionsToSobolev` (`coe_sphereSobolevK`), as
  `StableMap.LinearizationSplitting.sobolevK` reads the term of finite rank of a splitting at a
  stable map.
* `ThickenedTrajectory.sobolevPointEvalL Φ 𝒜 κ p`: the argument of the terms of finite rank, the
  values at the extra marks (`sobolevEvalL` at a point over each mark), the directions of the
  flow lines and the directions of the obstruction spaces, as
  `StableMap.LinearizationSplitting.pointEvalL` for a splitting at a stable map.
* `ThickenedTrajectory.sobolevL w Φ hf 𝒜 κ p`: the weighted realization of the linearization,
  from `sobolevDomain Φ 𝒜 κ p` to the product of `Lp F p stripMeasure` over the cylinders and of
  `zeroOneSobolevSections (𝒜 a) volume p 0` over the spheres: on each cylinder
  `weightedOperatorL` plus `weightedFiniteTermL`, on each sphere `sphereSobolevSuccL` plus
  `sphereSobolevK`, the terms of finite rank taken at `sobolevPointEvalL` (`sobolevL_apply`). It
  follows `StableMap.LinearizationSplitting.sobolevL`.

## Main results

* `CylinderFrame.coe_shiftedLimitLoopAtBot`, `CylinderFrame.coe_shiftedLimitLoopAtTop`: the
  shifted loops in the form of the hypotheses of `Sobolev/Decay.lean`.
* `CylinderFrame.im_inner_shiftedLimitLoopAtBot_add_eq_zero` and its version at `+∞`: the shifted
  loops stay infinitesimally symplectic, by
  `ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero`: adding a real multiple of
  `Complex.I • ContinuousLinearMap.id ℝ F` keeps a map infinitesimally symplectic.
* `CylinderFrame.eventually_det_one_sub_dysonSeriesLeft_shiftedLimitLoopAtTop_ne_zero` and its
  version at `-∞`: the shifts whose loops have return maps without eigenvalue one form an open
  set, by Tau Ceti's `TauCeti.Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero`
  applied to the loop already shifted. Over the finitely many cylinders at once:
  `ThickenedTrajectory.eventually_forall_det_shiftedLimitLoop_ne_zero`.
* `ThickenedTrajectory.exists_isAdmissibleWeight`: every small enough `δ > 0` is the rate of an
  admissible weight. The shifted loops are nondegenerate near shift `0`, by the openness above,
  and the term of finite rank decays at every rate
  (`CylinderFrame.exists_norm_inverse_comp_cylinderFiniteTerm_le_exp`). The weight is
  `δ * smoothedAbs 1`.
* `ThickenedTrajectory.IsAdmissibleWeight.exists_mem_Ioo_det_shiftedLimitLoop_ne_zero`: the
  nondegeneracy condition of an admissible weight of rate `δ` still holds for all shifts in
  `[0, μ]`, for some `μ` in any given interval `(δ, ν)`.
* `ThickenedTrajectory.IsAdmissibleWeight.exists_norm_deriv_le`: an admissible weight has
  bounded derivative, so that `CylinderFrame.memLp_weightedCoeff` applies to it: the weighted
  coefficient field is essentially bounded, and `weightedOperatorL` acts pointwise
  (`CylinderFrame.coeFn_weightedOperatorL`).
* `ThickenedTrajectory.Variation.cylinderVariation_mem_W1p`: for an admissible weight, a variation
  whose cylinder linearization vanishes near the ends has, on each cylinder, its reading in the
  frame times `e^{κ}` in `W1p F p`, for `1 ≤ p < ∞`. Near the ends the operator of
  `Φ.frameCoeff` on the reading vanishes
  (`CylinderFrame.frameCoeff_jet_toEquiv_symm_cylinderVariation` and
  `exists_cylinderFiniteTerm_eq_zero`), so the window bounds of `Sobolev/Decay.lean` hold at
  a rate `μ > δ` at which the shifted loops stay nondegenerate
  (`IsAdmissibleWeight.exists_mem_Ioo_det_shiftedLimitLoop_ne_zero`); they sum against the weight
  (`TauCeti.StripSobolev.memLp_jet_exp_smul_of_eLpNorm_le`), and Tau Ceti's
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
* `CylinderFrame.memLp_exp_smul_inverse_comp_cylinderFiniteTerm`,
  `CylinderFrame.coeFn_weightedFiniteTermL`:
  for a continuous weight the weighted finite term, as an operator-valued section, lies in every
  `Lᵖ`, since it vanishes for `|s|` large, and `weightedFiniteTermL` sends `Q` to the class of its
  value at `Q`.
* `ThickenedTrajectory.isClosed_sobolevDomain`, `ThickenedTrajectory.coFG_sobolevDomain`: the
  domain is closed and has finite codimension.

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

The sphere component is not obtained from `StableMap.LinearizationSplitting.sobolevL`: a
`StableMap.LinearizationSplitting` has one structure `J` on all components, while each sphere `a`
here carries the structure `J_a` of its own flow line, its term of finite rank also takes the
directions of the starting points of the flow lines, and its identity `linearization_eq` is
stated for the linearization `StableMap.linearization` of a perturbation term along families of
stable maps, which is not the sphere linearization of a thickened trajectory.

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

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- **The shifted limit loop at `-∞`**: `Φ.limitLoopAtBot + δ' i`, where `i` acts on `F` as the
real-linear operator `Complex.I • ContinuousLinearMap.id ℝ F`. It is the loop of the stationary
operator at `-∞` after conjugation by a weight of slope `-δ'` there. -/
def shiftedLimitLoopAtBot (δ' : ℝ) : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
  Φ.limitLoopAtBot + ContinuousMap.const _ (δ' • Complex.I • ContinuousLinearMap.id ℝ F)

/-- **The shifted limit loop at `+∞`**: `Φ.limitLoopAtTop - δ' i`, where `i` acts on `F` as the
real-linear operator `Complex.I • ContinuousLinearMap.id ℝ F`. It is the loop of the stationary
operator at `+∞` after conjugation by a weight of slope `δ'` there. -/
def shiftedLimitLoopAtTop (δ' : ℝ) : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
  Φ.limitLoopAtTop - ContinuousMap.const _ (δ' • Complex.I • ContinuousLinearMap.id ℝ F)

theorem shiftedLimitLoopAtBot_apply (δ' : ℝ) (θ : AddCircle (1 : ℝ)) :
    Φ.shiftedLimitLoopAtBot δ' θ =
      Φ.limitLoopAtBot θ + δ' • Complex.I • ContinuousLinearMap.id ℝ F :=
  (rfl)

theorem shiftedLimitLoopAtTop_apply (δ' : ℝ) (θ : AddCircle (1 : ℝ)) :
    Φ.shiftedLimitLoopAtTop δ' θ =
      Φ.limitLoopAtTop θ - δ' • Complex.I • ContinuousLinearMap.id ℝ F :=
  (rfl)

/-- The shifted limit loop at `-∞`, read on `ℝ`, is the loop that the hypothesis `hdet` of
`CylinderFrame.exists_norm_le_mul_exp_atBot` shifts. -/
theorem coe_shiftedLimitLoopAtBot (δ' : ℝ) :
    (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) =
      fun t : ℝ ↦ Φ.limitLoopAtBot t + δ' • Complex.I • ContinuousLinearMap.id ℝ F :=
  funext fun t ↦ Φ.shiftedLimitLoopAtBot_apply δ' t

/-- The shifted limit loop at `+∞`, read on `ℝ`, is the loop that the hypothesis `hdet` of
`CylinderFrame.exists_norm_le_mul_exp_atTop` shifts. -/
theorem coe_shiftedLimitLoopAtTop (δ' : ℝ) :
    (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) =
      fun t : ℝ ↦ Φ.limitLoopAtTop t - δ' • Complex.I • ContinuousLinearMap.id ℝ F :=
  funext fun t ↦ Φ.shiftedLimitLoopAtTop_apply δ' t

@[simp]
theorem shiftedLimitLoopAtBot_zero : Φ.shiftedLimitLoopAtBot 0 = Φ.limitLoopAtBot := by
  ext θ v
  simp [shiftedLimitLoopAtBot_apply]

@[simp]
theorem shiftedLimitLoopAtTop_zero : Φ.shiftedLimitLoopAtTop 0 = Φ.limitLoopAtTop := by
  ext θ v
  simp [shiftedLimitLoopAtTop_apply]

/-- The shifted limit loop at `-∞` stays infinitesimally symplectic for `Im ⟪·, ·⟫`, since
multiplication by `i` is skew for the Hermitian product. -/
theorem im_inner_shiftedLimitLoopAtBot_add_eq_zero (δ' : ℝ) (θ : AddCircle (1 : ℝ)) (v w : F) :
    (inner ℂ (Φ.shiftedLimitLoopAtBot δ' θ v) w).im +
      (inner ℂ v (Φ.shiftedLimitLoopAtBot δ' θ w)).im = 0 := by
  rw [shiftedLimitLoopAtBot_apply]
  exact ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero
    (Φ.im_inner_limitLoopAtBot_add_eq_zero θ) δ' v w

/-- The shifted limit loop at `+∞` stays infinitesimally symplectic for `Im ⟪·, ·⟫`, since
multiplication by `i` is skew for the Hermitian product. -/
theorem im_inner_shiftedLimitLoopAtTop_add_eq_zero (δ' : ℝ) (θ : AddCircle (1 : ℝ)) (v w : F) :
    (inner ℂ (Φ.shiftedLimitLoopAtTop δ' θ v) w).im +
      (inner ℂ v (Φ.shiftedLimitLoopAtTop δ' θ w)).im = 0 := by
  rw [shiftedLimitLoopAtTop_apply, sub_eq_add_neg, ← neg_smul]
  exact ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero
    (Φ.im_inner_limitLoopAtTop_add_eq_zero θ) (-δ') v w

/-- Shifting the shifted limit loop at `+∞` once more by `-δ i` gives the shifted limit loop of
the sum of the shifts. -/
theorem shiftedLimitLoopAtTop_apply_sub_smul (δ₁ δ : ℝ) (θ : AddCircle (1 : ℝ)) :
    Φ.shiftedLimitLoopAtTop δ₁ θ - δ • Complex.I • ContinuousLinearMap.id ℝ F =
      Φ.shiftedLimitLoopAtTop (δ₁ + δ) θ := by
  rw [shiftedLimitLoopAtTop_apply, shiftedLimitLoopAtTop_apply, add_smul, sub_sub]

/-- Shifting the shifted limit loop at `-∞` once more by `-δ i` gives the shifted limit loop of
the difference of the shifts. -/
theorem shiftedLimitLoopAtBot_apply_sub_smul (δ₁ δ : ℝ) (θ : AddCircle (1 : ℝ)) :
    Φ.shiftedLimitLoopAtBot δ₁ θ - δ • Complex.I • ContinuousLinearMap.id ℝ F =
      Φ.shiftedLimitLoopAtBot (δ₁ - δ) θ := by
  rw [shiftedLimitLoopAtBot_apply, shiftedLimitLoopAtBot_apply, sub_smul, add_sub_assoc]

/-- **Nondegeneracy is open in the shift at `+∞`.** If the limit loop at `+∞` shifted by `δ₁`
has a return map without eigenvalue one, then so has the loop shifted by every `δ'` close enough
to `δ₁`, since the return map depends continuously on the shift. -/
theorem eventually_det_one_sub_dysonSeriesLeft_shiftedLimitLoopAtTop_ne_zero {δ₁ : ℝ}
    (h : LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ₁ t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) :
    ∀ᶠ δ' in 𝓝 δ₁, LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have := Φ.finiteDimensional
  have h₀ := TauCeti.Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero
    ((Φ.shiftedLimitLoopAtTop δ₁).continuous.comp (AddCircle.continuous_mk' 1))
    (continuous_const (y := AlmostComplexStructure.ofComplexModule F)) h
  have ht : Tendsto (fun δ' : ℝ ↦ δ' - δ₁) (𝓝 δ₁) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right δ₁).tendsto δ₁
  filter_upwards [ht.eventually h₀] with δ' hδ'
  simpa only [Function.comp_apply, QuotientAddGroup.mk'_apply,
    Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id,
    shiftedLimitLoopAtTop_apply_sub_smul, add_sub_cancel] using hδ'

/-- **Nondegeneracy is open in the shift at `-∞`.** If the limit loop at `-∞` shifted by `δ₁`
has a return map without eigenvalue one, then so has the loop shifted by every `δ'` close enough
to `δ₁`, since the return map depends continuously on the shift. -/
theorem eventually_det_one_sub_dysonSeriesLeft_shiftedLimitLoopAtBot_ne_zero {δ₁ : ℝ}
    (h : LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ₁ t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) :
    ∀ᶠ δ' in 𝓝 δ₁, LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have := Φ.finiteDimensional
  have h₀ := TauCeti.Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero
    ((Φ.shiftedLimitLoopAtBot δ₁).continuous.comp (AddCircle.continuous_mk' 1))
    (continuous_const (y := AlmostComplexStructure.ofComplexModule F)) h
  have ht : Tendsto (fun δ' : ℝ ↦ δ₁ - δ') (𝓝 δ₁) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_left δ₁).tendsto δ₁
  filter_upwards [ht.eventually h₀] with δ' hδ'
  simpa only [Function.comp_apply, QuotientAddGroup.mk'_apply,
    Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id,
    shiftedLimitLoopAtBot_apply_sub_smul, sub_sub_cancel] using hδ'

end CylinderFrame

/-- **Nondegeneracy is open in the shift, on all cylinders at once.** If for every cylinder `i`
the limit loops of `Φ i` shifted by `δ₁` have return maps without eigenvalue one, at `-∞` and at
`+∞`, then so have the loops shifted by every `δ'` close enough to `δ₁`, there being finitely many
cylinders. -/
theorem eventually_forall_det_shiftedLimitLoop_ne_zero (Φ : ∀ i, x.CylinderFrame i F) {δ₁ : ℝ}
    (hbot : ∀ i, LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ₁ t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    (htop : ∀ i, LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ₁ t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) :
    ∀ᶠ δ' in 𝓝 δ₁, ∀ i,
      LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 ∧
      LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 :=
  eventually_all.2 fun i ↦
    ((Φ i).eventually_det_one_sub_dysonSeriesLeft_shiftedLimitLoopAtBot_ne_zero (hbot i)).and
      ((Φ i).eventually_det_one_sub_dysonSeriesLeft_shiftedLimitLoopAtTop_ne_zero (htop i))

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **Admissible weights.** For frames `Φ i` along the cylinders of a thickened trajectory `x`, a
weight `κ : ℝ → ℝ` of rate `δ` is admissible when

* `0 < δ`;
* `κ` is smooth, with `deriv κ s = -δ` for `s ≤ -R` and `deriv κ s = δ` for `R ≤ s`, for some `R`;
* for every `δ' ∈ [0, δ]` and every cylinder `i`, the shifted limit loops
  `(Φ i).limitLoopAtBot + δ' i` and `(Φ i).limitLoopAtTop - δ' i` have return maps without
  eigenvalue one;
* the term of finite rank of the cylinder linearization, read in the frames, decays at some rate
  `ν > δ`: `‖(Φ i z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-ν * |z.1|)` for every
  cylinder `i` and every point `z`. -/
structure IsAdmissibleWeight (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (δ : ℝ) : Prop where
  /-- The rate is positive. -/
  pos : 0 < δ
  /-- The weight is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) κ
  /-- The weight has slope `-δ` near `-∞` and `δ` near `+∞`. -/
  exists_deriv_eq : ∃ R : ℝ, ∀ s : ℝ, (s ≤ -R → deriv κ s = -δ) ∧ (R ≤ s → deriv κ s = δ)
  /-- The shifted limit loops at `-∞` have return maps without eigenvalue one. -/
  det_shiftedLimitLoopAtBot_ne_zero : ∀ i, ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
    (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0
  /-- The shifted limit loops at `+∞` have return maps without eigenvalue one. -/
  det_shiftedLimitLoopAtTop_ne_zero : ∀ i, ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
    (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0
  /-- The term of finite rank, read in the frames, decays at a rate above `δ`. -/
  exists_norm_inverse_comp_cylinderFiniteTerm_le_exp : ∃ ν > δ, ∃ C : ℝ, ∀ i, ∀ z : ℝ × ℝ,
    ‖(Φ i z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-ν * |z.1|)

theorem isAdmissibleWeight_iff (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (δ : ℝ) :
    IsAdmissibleWeight w Φ κ δ ↔ 0 < δ ∧ ContDiff ℝ (⊤ : ℕ∞) κ ∧
      (∃ R : ℝ, ∀ s : ℝ, (s ≤ -R → deriv κ s = -δ) ∧ (R ≤ s → deriv κ s = δ)) ∧
      (∀ i, ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) ∧
      (∀ i, ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) ∧
      ∃ ν > δ, ∃ C : ℝ, ∀ i, ∀ z : ℝ × ℝ,
        ‖(Φ i z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-ν * |z.1|) :=
  ⟨fun h ↦ ⟨h.pos, h.contDiff, h.exists_deriv_eq, h.det_shiftedLimitLoopAtBot_ne_zero,
    h.det_shiftedLimitLoopAtTop_ne_zero, h.exists_norm_inverse_comp_cylinderFiniteTerm_le_exp⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- **Small rates are admissible.** For frames `Φ i` along the cylinders, there is `δ₀ > 0` such
that every `δ ∈ (0, δ₀)` is the rate of an admissible weight `κ`. -/
theorem exists_isAdmissibleWeight (Φ : ∀ i, x.CylinderFrame i F) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ κ : ℝ → ℝ, IsAdmissibleWeight w Φ κ δ := by
  have hev := eventually_forall_det_shiftedLimitLoop_ne_zero Φ (δ₁ := 0)
    (fun i ↦ by simpa only [CylinderFrame.shiftedLimitLoopAtBot_zero] using
      (Φ i).det_one_sub_dysonSeriesLeft_limitLoopAtBot_ne_zero)
    (fun i ↦ by simpa only [CylinderFrame.shiftedLimitLoopAtTop_zero] using
      (Φ i).det_one_sub_dysonSeriesLeft_limitLoopAtTop_ne_zero)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨fun s ↦ δ * smoothedAbs 1 s, ?_⟩⟩
  have hsmall : ∀ δ' ∈ Icc 0 δ, dist δ' 0 < δ₀ := fun δ' hδ' ↦ by
    rw [Real.dist_0_eq_abs, abs_of_nonneg hδ'.1]
    exact hδ'.2.trans_lt hδ.2
  have hderiv : ∀ s, deriv (fun s ↦ δ * smoothedAbs 1 s) s = δ * smoothedSign 1 s := fun s ↦
    ((hasDerivAt_smoothedAbs 1 s).const_mul δ).deriv
  obtain ⟨ν, hν⟩ := exists_gt δ
  refine ⟨hδ.1, contDiff_const.mul (contDiff_smoothedAbs (n := ⊤) 1), ⟨1, fun s ↦ ⟨fun hs ↦ ?_,
    fun hs ↦ ?_⟩⟩, fun i δ' hδ' ↦ (hball (hsmall δ' hδ') i).1,
    fun i δ' hδ' ↦ (hball (hsmall δ' hδ') i).2,
    ⟨ν, hν, exists_norm_inverse_comp_cylinderFiniteTerm_le_exp w Φ ν⟩⟩
  · rw [hderiv, smoothedSign_of_le_neg one_pos hs, mul_neg_one]
  · rw [hderiv, smoothedSign_of_le one_pos hs, mul_one]

/-- **Admissible weights leave a margin.** If `κ` is an admissible weight of rate `δ` and
`δ < ν`, then the shifted limit loops of every frame `Φ i` have return maps without eigenvalue one
for every shift `δ' ∈ [0, μ]`, for some `μ ∈ (δ, ν)`: nondegeneracy is open in the shift. -/
theorem IsAdmissibleWeight.exists_mem_Ioo_det_shiftedLimitLoop_ne_zero
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ ν : ℝ} (h : IsAdmissibleWeight w Φ κ δ)
    (hν : δ < ν) : ∃ μ ∈ Ioo δ ν,
      (∀ i, ∀ δ' ∈ Icc 0 μ, LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) ∧
      (∀ i, ∀ δ' ∈ Icc 0 μ, LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) := by
  have hδ : δ ∈ Icc 0 δ := ⟨h.pos.le, le_rfl⟩
  have hev := eventually_forall_det_shiftedLimitLoop_ne_zero Φ
    (fun i ↦ h.det_shiftedLimitLoopAtBot_ne_zero i δ hδ)
    (fun i ↦ h.det_shiftedLimitLoopAtTop_ne_zero i δ hδ)
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  obtain ⟨μ, hδμ, hμ⟩ := exists_between (lt_min hu hν)
  have hgood : ∀ i, ∀ δ' ∈ Icc 0 μ,
      LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 ∧
      LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
    intro i δ' hδ'
    rcases le_or_gt δ' δ with hle | hlt
    · exact ⟨h.det_shiftedLimitLoopAtBot_ne_zero i δ' ⟨hδ'.1, hle⟩,
        h.det_shiftedLimitLoopAtTop_ne_zero i δ' ⟨hδ'.1, hle⟩⟩
    · exact hsub ⟨hl.trans hlt, hδ'.2.trans_lt (hμ.trans_le (min_le_left _ _))⟩ i
  exact ⟨μ, ⟨hδμ, hμ.trans_le (min_le_right _ _)⟩, fun i δ' hδ' ↦ (hgood i δ' hδ').1,
    fun i δ' hδ' ↦ (hgood i δ' hδ').2⟩

variable {w} in
/-- **An admissible weight has bounded derivative**: `κ'` is continuous, and equal to `∓δ`
outside a compact interval. -/
theorem IsAdmissibleWeight.exists_norm_deriv_le {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight w Φ κ δ) : ∃ C, ∀ s, ‖deriv κ s‖ ≤ C := by
  obtain ⟨R, hR⟩ := h.exists_deriv_eq
  exact exists_forall_norm_le_of_eventually_eq (h.contDiff.continuous_deriv (by simp))
    (eventually_atBot.2 ⟨-R, fun s hs ↦ (hR s).1 hs⟩)
    (eventually_atTop.2 ⟨R, fun s hs ↦ (hR s).2 hs⟩)

open MeasureTheory NodalGluing
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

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

/-- **The weighted coefficient field is essentially bounded** on the strip when the weight has
bounded derivative: `frameCoeff Φ` is (`memLp_frameCoeff`), and so is `κ'(s) • fst`. -/
theorem memLp_weightedCoeff [FiniteDimensional ℝ F] {κ : ℝ → ℝ} {C : ℝ}
    (hκ : ∀ s, ‖deriv κ s‖ ≤ C) : MemLp (Φ.weightedCoeff κ) ∞ StripSobolev.stripMeasure := by
  -- The type is given so that `MemLp.sub` takes the normed structure of the operators.
  refine MemLp.sub (E := F × F × F →L[ℝ] F) Φ.memLp_frameCoeff
    (memLp_top_of_bound ?_ C (Eventually.of_forall fun z ↦ ?_))
  · exact (((measurable_deriv κ).comp measurable_fst).smul_const _).aestronglyMeasurable
  · refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans (hκ z.1)
    rw [smul_apply, ContinuousLinearMap.coe_fst', norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)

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
theorem coeFn_weightedOperatorL [FiniteDimensional ℝ F] {κ : ℝ → ℝ} {C : ℝ}
    (hκ : ∀ s, ‖deriv κ s‖ ≤ C) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ζ : CylinderSobolev.W1p F p) :
    Φ.weightedOperatorL κ p ζ =ᵐ[StripSobolev.stripMeasure]
      fun z ↦ Φ.weightedCoeff κ z ((ζ : Lp (F × F × F) p StripSobolev.stripMeasure) z) := by
  rw [weightedOperatorL_apply]
  exact coeFn_jetOperator (Φ.memLp_weightedCoeff hκ) _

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

open StripSobolev (jet stripMeasure) in
/-- **Cylinder variations lie in the weighted space.** Let `κ` be an admissible weight of rate
`δ` for frames `Φ i` along the cylinders, and `1 ≤ p < ∞`. If the cylinder linearization
`x.cylinderLinearization w v i z` of a variation `v` vanishes for `|z.1|` large, then the
variation on the cylinder `i`, read in the frame and multiplied by the weight, the map
`z ↦ e^{κ(z.1)} (Φ i z)⁻¹ (v.cylinderVariation i z)`, has its jet in `Lᵖ` of the strip, and
the class of that jet lies in `TauCeti.CylinderSobolev.W1p F p`. -/
theorem Variation.cylinderVariation_mem_W1p {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight w Φ κ δ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (v : x.Variation) (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0) :
    ∃ hj : MemLp (jet fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z)) p
        stripMeasure,
      hj.toLp _ ∈ CylinderSobolev.W1p F p := by
  set ζ : ℝ × ℝ → F := fun z ↦ (Φ i z).inverse (v.cylinderVariation i z)
  have hζeq : ζ = fun z ↦ ((Φ i).toEquiv z).symm (v.cylinderVariation i z) := by
    funext z
    exact (Φ i).inverse_apply z _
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
    IsAdmissibleWeight.exists_mem_Ioo_det_shiftedLimitLoop_ne_zero w h (lt_add_one δ)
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
  have hd : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ Real.exp (κ z.1) • ζ z :=
    ((Real.contDiff_exp.comp (h.contDiff.comp contDiff_fst)).smul hζ).of_le (by norm_cast)
  have hj := StripSobolev.memLp_jet_exp_smul_of_eLpNorm_le
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp (hζ.of_le (by norm_cast))
    (h.contDiff.of_le (by norm_cast))
    (fun s ↦ (Real.norm_eq_abs _).symm.le.trans (hL s)) hδμ hc hC₀ hC₁
  exact ⟨hj, CylinderSobolev.toLp_jet_mem_W1p hp hd
    (fun s t ↦ by simp only [hper]) hj⟩

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- For a smooth weight `κ`, the weighted reading `z ↦ e^{κ(s)} (Φ z)⁻¹ (v.cylinderVariation i z)`
of a variation on the cylinder is smooth. -/
theorem contDiff_exp_smul_inverse_cylinderVariation {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (v : x.Variation) :
    ContDiff ℝ (⊤ : ℕ∞) fun z ↦ Real.exp (κ z.1) • (Φ z).inverse (v.cylinderVariation i z) := by
  have he : (fun z ↦ Real.exp (κ z.1) • (Φ z).inverse (v.cylinderVariation i z)) =
      fun z ↦ Real.exp (κ z.1) • (Φ.toEquiv z).symm (v.cylinderVariation i z) :=
    funext fun z ↦ congrArg _ (Φ.inverse_apply z _)
  rw [he]
  exact (Real.contDiff_exp.comp (hκ.comp contDiff_fst)).smul
    (Φ.contDiff_toEquiv_symm_cylinderVariation v)

/-- The weighted reading of a variation on the cylinder has period one in `t`. -/
theorem exp_smul_inverse_cylinderVariation_add_one (κ : ℝ → ℝ) (v : x.Variation) (s t : ℝ) :
    Real.exp (κ s) • (Φ (s, t + 1)).inverse (v.cylinderVariation i (s, t + 1)) =
      Real.exp (κ s) • (Φ (s, t)).inverse (v.cylinderVariation i (s, t)) := by
  rw [Φ.inverse_apply (s, t + 1) (v.cylinderVariation i (s, t + 1)),
    Φ.inverse_apply (s, t) (v.cylinderVariation i (s, t)),
    Φ.toEquiv_symm_cylinderVariation_add_one]

end CylinderFrame

open StripSobolev (jet stripMeasure)

/-- **The weighted cylinder variation.** For an admissible weight `κ` of rate `δ`, `1 ≤ p < ∞`,
and a variation `v` whose cylinder linearization on the cylinder `i` vanishes for `|z.1|` large,
the element of `TauCeti.CylinderSobolev.W1p F p` given by
`Variation.cylinderVariation_mem_W1p`: the class of the jet of the weighted reading
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (v.cylinderVariation i z)` (`coe_weightedCylinderVariation`). -/
def Variation.weightedCylinderVariation {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ}
    (h : IsAdmissibleWeight w Φ κ δ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (v : x.Variation)
    (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0) :
    CylinderSobolev.W1p F p :=
  ⟨_, (v.cylinderVariation_mem_W1p w h hp i hv).choose_spec⟩

/-- The weighted cylinder variation is the class in `Lᵖ` of the jet of the weighted reading. -/
theorem Variation.coe_weightedCylinderVariation {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight w Φ κ δ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (v : x.Variation) (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0)
    (hj : MemLp (jet fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z)) p
      stripMeasure) :
    (v.weightedCylinderVariation w h hp i hv : Lp (F × F × F) p stripMeasure) = hj.toLp _ :=
  (rfl)

/-- The weighted cylinder variation is almost everywhere the jet of the weighted reading. -/
theorem Variation.coeFn_weightedCylinderVariation {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight w Φ κ δ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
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
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight w Φ κ δ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp : p ≠ ⊤) (v : x.Variation)
    (i : Fin (x.domain.length + 1))
    (hv : ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0) :
    ⇑(CylinderSobolev.continuousValue p (v.weightedCylinderVariation w h hp i hv)) =
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z) :=
  CylinderSobolev.coe_continuousValue_eq_of_ae_eq_jet hp2 hp
    ((Φ i).contDiff_exp_smul_inverse_cylinderVariation h.contDiff v).continuous
    ((Φ i).exp_smul_inverse_cylinderVariation_add_one κ v) _
    (v.coeFn_weightedCylinderVariation w h hp i hv)

/-- **The cylinder component of the weighted realization on a variation.** For an admissible
weight `κ`, `1 ≤ p < ∞` and a variation `v` whose cylinder linearization on the cylinder `i`
vanishes for `|z.1|` large, the elliptic part `weightedOperatorL` on the weighted cylinder
variation plus the term of finite rank `weightedFiniteTermL` on the variation at the extra marks,
`deriv v.χ 0` and `deriv v.e 0`, is almost everywhere the weighted reading
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderLinearization w v i z)` of the cylinder linearization. -/
theorem Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL [FiniteDimensional ℝ F]
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight w Φ κ δ)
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
  have he : (fun z ↦ (Φ i z).inverse (v.cylinderVariation i z)) =
      fun z ↦ ((Φ i).toEquiv z).symm (v.cylinderVariation i z) :=
    funext fun z ↦ (Φ i).inverse_apply z _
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
`c : Fin (x.domain.length + 1) → Fin n → ℝ` such that, for each flow line `i`, `c i` vanishes on
every coordinate where the starting point `x.flowLine i 0` is `0` or `1`, and takes equal values
on any two coordinates where `x.flowLine i 0` takes equal values. These are the directions of
the smallest face of the order polytope that contains `x.flowLine i 0`: a smooth curve in the
order polytope through this point keeps such coordinates equal to `0`, to `1` and to each other
to first order, since their differences have a fixed sign along it. -/
def flowLineDirections : Submodule ℝ (Fin (x.domain.length + 1) → Fin n → ℝ) where
  carrier := {c | ∀ i, (∀ j, x.flowLine i 0 j = 0 ∨ x.flowLine i 0 j = 1 → c i j = 0) ∧
    ∀ j k, x.flowLine i 0 j = x.flowLine i 0 k → c i j = c i k}
  add_mem' ha hb i :=
    ⟨fun j hj ↦ by simp [(ha i).1 j hj, (hb i).1 j hj],
      fun j k hjk ↦ by simp [(ha i).2 j k hjk, (hb i).2 j k hjk]⟩
  zero_mem' _ := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  smul_mem' r _ ha i :=
    ⟨fun j hj ↦ by simp [(ha i).1 j hj], fun j k hjk ↦ by simp [(ha i).2 j k hjk]⟩

theorem mem_flowLineDirections_iff {c : Fin (x.domain.length + 1) → Fin n → ℝ} :
    c ∈ x.flowLineDirections ↔
      ∀ i, (∀ j, x.flowLine i 0 j = 0 ∨ x.flowLine i 0 j = 1 → c i j = 0) ∧
        ∀ j k, x.flowLine i 0 j = x.flowLine i 0 k → c i j = c i k :=
  Iff.rfl

section SobolevDomain

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (Φ : ∀ i, x.CylinderFrame i F)
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (2 < p)]

/-- The value at a point `z` of the normalization of the domain, read in the model space `E` of
`M`, of an element `(ζ, ξ, c, ė)` of the product of the weighted spaces: on a cylinder `i`, the
weighted value `Φ i z₀ (e^{-κ(s₀)} ζ_i(z₀))` at the cylinder coordinates `z₀ = (s₀, t₀)` of
`z.2`, with `t₀ ∈ [0, 1)` (`CylinderFrame.weightedEvalL`); on a sphere `a`, the value at `z.2` of
the continuous representative of `ξ a`, which exists since `2 < p`, as the stable-map evaluation
`StableMap.sobolevEvalL` with the structure `J_a` on the sphere `a`. The coordinates carry meaning
only where `z.2` is neither `0` nor `∞`. -/
def sobolevEvalL (z : Σ _ : x.domain.V, OnePoint ℂ) :
    ((∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
      (∀ a, SobolevSection (𝒜 a) volume p 1) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)) →L[ℝ] E :=
  if hz : z.1 ∈ range x.domain.cylinders then
    ((Φ (x.domain.attachedIndex z.1)).weightedEvalL κ p
      ((OnePoint.cylinderCoord z.2).1,
        (AddCircle.equivIco 1 0 (OnePoint.cylinderCoord z.2).2 : ℝ))).comp
      ((ContinuousLinearMap.proj (x.domain.attachedIndex z.1)).comp (ContinuousLinearMap.fst ℝ _ _))
  else
    (StableMap.sobolevEvalL 𝒜 p 0 (by simpa using (Fact.out : 2 < p))
      (⟨⟨z.1, hz⟩, z.2⟩ : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- On a cylinder, the value at a point is the weighted value at its cylinder coordinates. -/
theorem sobolevEvalL_of_mem_range {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : z.1 ∈ range x.domain.cylinders) :
    sobolevEvalL Φ 𝒜 κ p z =
      ((Φ (x.domain.attachedIndex z.1)).weightedEvalL κ p
        ((OnePoint.cylinderCoord z.2).1,
          (AddCircle.equivIco 1 0 (OnePoint.cylinderCoord z.2).2 : ℝ))).comp
        ((ContinuousLinearMap.proj (x.domain.attachedIndex z.1)).comp
          (ContinuousLinearMap.fst ℝ _ _)) :=
  dite_eq_left hz

/-- On a cylinder, the value at a point of an element `u` is the weighted value
`Φ i z₀ (e^{-κ(s₀)} ζ_i(z₀))` of its section `ζ_i = u.1 i` on the cylinder `i` of the point,
at the cylinder coordinates `z₀ = (s₀, t₀)` of `z.2`, with `t₀ ∈ [0, 1)`. -/
theorem sobolevEvalL_apply_of_mem_range {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : z.1 ∈ range x.domain.cylinders)
    (u : (∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
      (∀ a, SobolevSection (𝒜 a) volume p 1) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)) :
    sobolevEvalL Φ 𝒜 κ p z u =
      Φ (x.domain.attachedIndex z.1)
        ((OnePoint.cylinderCoord z.2).1,
          (AddCircle.equivIco 1 0 (OnePoint.cylinderCoord z.2).2 : ℝ))
        (Real.exp (-κ (OnePoint.cylinderCoord z.2).1) •
          CylinderSobolev.continuousValue p (u.1 (x.domain.attachedIndex z.1))
            ((OnePoint.cylinderCoord z.2).1,
              (AddCircle.equivIco 1 0 (OnePoint.cylinderCoord z.2).2 : ℝ))) := by
  rw [sobolevEvalL_of_mem_range Φ 𝒜 κ p hz]
  simp

/-- On a sphere, the value at a point is the value of the continuous representative of the
section on that sphere, read in `E`. -/
theorem sobolevEvalL_of_notMem_range {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : z.1 ∉ range x.domain.cylinders)
    (u : (∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
      (∀ a, SobolevSection (𝒜 a) volume p 1) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)) :
    sobolevEvalL Φ 𝒜 κ p z u =
      (σ.J ((x.flowLine (x.domain.attachedIndex z.1)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint z.1)).1)).pullbackFiberEquivModel
          (f ⟨z.1, hz⟩) z.2 (SobolevSection.toSection (u.2.1 ⟨z.1, hz⟩) z.2) := by
  rw [show sobolevEvalL Φ 𝒜 κ p z = _ from dite_eq_right hz]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', StableMap.sobolevEvalL_apply]

/-- The differences of the values at the two points of each node of the domain that lies in the
punctured domain, that is, each node that is not between two consecutive cylinders: at such a
flag `f`, the value at `flagPoint (f, false)` minus the value at `flagPoint (f, true)`, both read
in `E` (`ThickenedTrajectory.sobolevEvalL`). -/
def sobolevNodeDiffL :
    ((∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
      (∀ a, SobolevSection (𝒜 a) volume p 1) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)) →L[ℝ]
      ({f : x.domain.Flag // Quotient.mk (gluedRelSetoid x.domain.data)
        (flagPoint x.domain.data (f, false)) ∈ x.domain.punctured} → E) :=
  ContinuousLinearMap.pi fun f ↦ sobolevEvalL Φ 𝒜 κ p (flagPoint x.domain.data (f.val, false)) -
    sobolevEvalL Φ 𝒜 κ p (flagPoint x.domain.data (f.val, true))

@[simp]
theorem sobolevNodeDiffL_apply
    (u : (∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
      (∀ a, SobolevSection (𝒜 a) volume p 1) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E))
    (f : {f : x.domain.Flag // Quotient.mk (gluedRelSetoid x.domain.data)
        (flagPoint x.domain.data (f, false)) ∈ x.domain.punctured}) :
    sobolevNodeDiffL Φ 𝒜 κ p u f =
      sobolevEvalL Φ 𝒜 κ p (flagPoint x.domain.data (f.val, false)) u -
        sobolevEvalL Φ 𝒜 κ p (flagPoint x.domain.data (f.val, true)) u :=
  (rfl)

/-- **The domain of the weighted realization** of the linearization of a thickened trajectory
`x`: the elements `(ζ, ξ, c, ė)` of the product of `W1p F p` over the cylinders, of the Sobolev
sections `SobolevSection (𝒜 a) volume p 1` over the spheres `a`, of the directions
`c : Fin (x.domain.length + 1) → Fin n → ℝ` of the starting points of the flow lines and of the
directions `ė : ∀ α : A, α.val.2.E`, such that `c` lies in `x.flowLineDirections` (each `c i`
vanishes where `x.flowLine i 0` is `0` or `1` and is equal on coordinates where it is equal) and the
sections take equal values, in `E`, at the two points of each node outside the nodes between
consecutive cylinders. On a cylinder `i` the value at the point `z₀` is
`Φ i z₀ (e^{-κ(z₀.1)} ζ_i(z₀))`, the value of the section `Φ i η` with `ζ_i = e^{κ} η`
(`ThickenedTrajectory.sobolevEvalL`). It is closed (`isClosed_sobolevDomain`). -/
def sobolevDomain :
    Submodule ℝ ((∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
      (∀ a, SobolevSection (𝒜 a) volume p 1) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)) :=
  (sobolevNodeDiffL Φ 𝒜 κ p).ker ⊓ x.flowLineDirections.comap
    ((LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)))

theorem sobolevDomain_def :
    sobolevDomain Φ 𝒜 κ p = (sobolevNodeDiffL Φ 𝒜 κ p).ker ⊓ x.flowLineDirections.comap
      ((LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))) :=
  (rfl)

variable {Φ 𝒜 κ p} in
/-- An element is in the domain exactly when its sections take equal values at the two points of
each node in the punctured domain, and its directions of the flow lines lie in
`x.flowLineDirections`. -/
theorem mem_sobolevDomain_iff
    {u : (∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
      (∀ a, SobolevSection (𝒜 a) volume p 1) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)} :
    u ∈ sobolevDomain Φ 𝒜 κ p ↔
      (∀ f : x.domain.Flag, Quotient.mk (gluedRelSetoid x.domain.data)
          (flagPoint x.domain.data (f, false)) ∈ x.domain.punctured →
        sobolevEvalL Φ 𝒜 κ p (flagPoint x.domain.data (f, false)) u =
          sobolevEvalL Φ 𝒜 κ p (flagPoint x.domain.data (f, true)) u) ∧
      u.2.2.1 ∈ x.flowLineDirections := by
  simp only [sobolevDomain_def, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe, funext_iff, sobolevNodeDiffL_apply, Pi.zero_apply, sub_eq_zero,
    Subtype.forall, LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply]

/-- **The domain of the weighted realization is closed**, as the intersection of the kernel of
the node differences with the preimage of a subspace of a finite-dimensional space. -/
theorem isClosed_sobolevDomain :
    IsClosed (sobolevDomain Φ 𝒜 κ p :
      Set ((∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
        (∀ a, SobolevSection (𝒜 a) volume p 1) ×
        (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E))) := by
  rw [sobolevDomain_def, Submodule.coe_inf]
  exact (sobolevNodeDiffL Φ 𝒜 κ p).isClosed_ker.inter
    ((Submodule.isClosed_of_finiteDimensional _).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))

/-- **The domain of the weighted realization has finite codimension**: it is the intersection of
the kernel of the node differences, which take values in a finite-dimensional space, with the
preimage of a subspace of the finite-dimensional space of directions of the flow lines. -/
instance coFG_sobolevDomain : (sobolevDomain Φ 𝒜 κ p).CoFG := by
  rw [sobolevDomain_def]
  refine (Submodule.CoFG.ker _).inf ?_
  rw [← Submodule.ker_mkQ x.flowLineDirections, ← LinearMap.ker_comp]
  exact Submodule.CoFG.ker _

end SobolevDomain

/-! ### The sphere component of the weighted realization -/

section SphereComponent

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {a : x.domain.V} {ha : a ∉ range x.domain.cylinders}
  {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
  (𝒜 : FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure f).Fiber)
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **The elliptic part of the sphere component.** For a sphere `a` of the domain of `x`, a smooth
map `f` that agrees with `x.u` on `a` and a finite bundle atlas `𝒜` of
`J_a.pullbackComplexStructure f`, where `J_a` is the structure of the flow line at the point of
attachment of `a`: the realization `W^{k+1,p} → W^{k,p}`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`) of the linearized operator at `f` of the
inhomogeneous equation of the frozen term `x.sphereFrozenTerm ha x.e`, which is a smooth real
Cauchy–Riemann operator (`isRealCauchyRiemannOperator_sphereFrozenTerm`,
`contMDiffCovariantDerivativeOn_sphereFrozenTerm`). -/
def sphereSobolevSuccL :
    SobolevSection 𝒜 volume p (k + 1) →L[ℝ] zeroOneSobolevSections 𝒜 volume p k :=
  (isRealCauchyRiemannOperator_sphereFrozenTerm G hf).sobolevSuccL 𝒜
    (contMDiffCovariantDerivativeOn_sphereFrozenTerm G hf) volume p k

/-- The elliptic part of the sphere component is the realization of the linearized operator of
the frozen term. -/
theorem sphereSobolevSuccL_def :
    sphereSobolevSuccL hf 𝒜 p k =
      (isRealCauchyRiemannOperator_sphereFrozenTerm G hf).sobolevSuccL 𝒜
        (contMDiffCovariantDerivativeOn_sphereFrozenTerm G hf) volume p k :=
  (rfl)

/-- **The elliptic part of the sphere component on smooth sections.** If the linearized operator
at `f` of the inhomogeneous equation of the frozen term sends a `C^{k+1}` section `ξ` of
`J_a.pullbackComplexStructure f` to a `Cᵏ` one-form `η`, then `sphereSobolevSuccL` sends the
Sobolev section of `ξ` to the Sobolev section of `η`. -/
theorem coe_sphereSobolevSuccL_ofContMDiffSection
    {ξ : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
          f).Fiber⟯}
    {η : Cₛ^((k : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : OnePoint ℂ ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ]
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
            f).Fiber y⟯}
    (h : ∀ y, inhomogeneousLinearizedCauchyRiemannOperator f
      (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
      (x.sphereFrozenTerm ha x.e) ξ y = η y) :
    (sphereSobolevSuccL hf 𝒜 p k (SobolevSection.ofContMDiffSection 𝒜 volume p (k + 1) ξ) :
        SobolevSection 𝒜.tangentHom volume p k) =
      SobolevSection.ofContMDiffSection 𝒜.tangentHom volume p k η :=
  IsRealCauchyRiemannOperator.coe_sobolevSuccL_ofContMDiffSection 𝒜
    (isRealCauchyRiemannOperator_sphereFrozenTerm G hf)
    (contMDiffCovariantDerivativeOn_sphereFrozenTerm G hf) volume p k h

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The term of finite rank of the sphere component.** For a sphere `a` of the domain of `x`, a
smooth map `f` that agrees with `x.u` on `a` and a finite bundle atlas `𝒜` of
`J_a.pullbackComplexStructure f`: the map that sends `Q = ((vs, ċ), ė)` to the smooth
`(0,1)`-form `x.sphereSplittingForm w G hf Q` (`isZeroOneForm_sphereSplittingForm`), read as a
Sobolev `(0,1)`-form of order `0` (`TauCeti.smoothZeroOneSectionsToSobolev`). It is continuous
since its domain is finite-dimensional. -/
def sphereSobolevK :
    x.FiniteDirections →L[ℝ] zeroOneSobolevSections 𝒜 volume p 0 :=
  LinearMap.toContinuousLinearMap <| smoothZeroOneSectionsToSobolev 𝒜 p ∘ₗ
    (x.sphereSplittingForm w G hf).codRestrict _ fun Q ↦
      mem_smoothZeroOneSections_iff.2 (isZeroOneForm_sphereSplittingForm G hf Q)

/-- The term of finite rank of the sphere component at `Q` is the Sobolev section of order `0` of
the smooth form `x.sphereSplittingForm w G hf Q`. -/
theorem coe_sphereSobolevK
    (Q : x.FiniteDirections) :
    (sphereSobolevK hf 𝒜 p w Q : SobolevSection 𝒜.tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection 𝒜.tangentHom volume p 0
        (ContMDiffSection.ofLE (by simp) (x.sphereSplittingForm w G hf Q)) :=
  (coe_smoothZeroOneSectionsToSobolev 𝒜 _).trans
    (congrArg _ (ContMDiffSection.ofLE_eq_mk _ _).symm)

end SphereComponent

/-! ### The weighted realization -/

section Realization

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  (Φ : ∀ i, x.CylinderFrame i F)
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (hf : ∀ a y, f a y = x.u (x.domain.spherePoint a.property y))
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (2 < p)]

/-- **The argument of the terms of finite rank** of the weighted realization: from an element
`(ζ, ξ, c, ė)` of the product of the weighted spaces, the triple `((vs, c), ė)` where `vs` gives,
at each extra mark `z`, the value `ThickenedTrajectory.sobolevEvalL` at the point `Quotient.out z`
of the normalization of the domain over `z`, as `StableMap.LinearizationSplitting.pointEvalL`
reads the values at the points of a splitting. On `sobolevDomain` this value does not depend on
the point chosen over `z`, since the values at the two points of each node of the punctured domain
agree there. -/
def sobolevPointEvalL :
    ((∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
      (∀ a, SobolevSection (𝒜 a) volume p 1) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)) →L[ℝ]
      ((x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E) :=
  ((ContinuousLinearMap.pi fun z : x.extraMarks ↦
      sobolevEvalL Φ 𝒜 κ p (z.val.val.out : Σ _ : x.domain.V, OnePoint ℂ)).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The argument of the terms of finite rank: the values at the extra marks, the directions of
the flow lines and the directions `ė`. -/
@[simp]
theorem sobolevPointEvalL_apply
    (u : (∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F p) ×
      (∀ a, SobolevSection (𝒜 a) volume p 1) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)) :
    sobolevPointEvalL Φ 𝒜 κ p u =
      ((fun z : x.extraMarks ↦
        sobolevEvalL Φ 𝒜 κ p (z.val.val.out : Σ _ : x.domain.V, OnePoint ℂ) u, u.2.2.1),
        u.2.2.2) :=
  (rfl)

/-- **The weighted realization of the linearization** of a thickened trajectory `x`, for frames
`Φ i` along the cylinders, smooth maps `f a` that agree with `x.u` on the spheres `a` (`hf`),
finite bundle atlases `𝒜 a` and a weight `κ`: the continuous linear map from
`sobolevDomain Φ 𝒜 κ p` to the product of `Lp F p stripMeasure` over the cylinders and of the
Sobolev `(0,1)`-forms `zeroOneSobolevSections (𝒜 a) volume p 0` over the spheres, that sends
`u = (ζ, ξ, c, ė)`

* on the cylinder `i`, to `CylinderFrame.weightedOperatorL (Φ i) κ p (ζ i)` plus
  `CylinderFrame.weightedFiniteTermL w (Φ i) κ p Q`: the operator of
  `frameCoeff (Φ i) - κ' • fst` on `ζ i`, plus, for a continuous weight, the class of
  `z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderFiniteTerm w i z Q)`;
* on the sphere `a`, to `sphereSobolevSuccL (hf a) (𝒜 a) p 0 (ξ a)` plus
  `sphereSobolevK (hf a) (𝒜 a) p w Q`,

where `Q = sobolevPointEvalL Φ 𝒜 κ p u` gathers the values of `u` at the extra marks, the
directions `c` of the flow lines and the directions `ė` (`sobolevL_apply`). -/
def sobolevL :
    sobolevDomain Φ 𝒜 κ p →L[ℝ]
      (∀ _ : Fin (x.domain.length + 1), Lp F p StripSobolev.stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume p 0) :=
  ((ContinuousLinearMap.pi fun i ↦
      (Φ i).weightedOperatorL κ p ∘L
          (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ _ _) +
        (Φ i).weightedFiniteTermL w κ p ∘L sobolevPointEvalL Φ 𝒜 κ p).prod
    (ContinuousLinearMap.pi fun a ↦
      sphereSobolevSuccL (hf a) (𝒜 a) p 0 ∘L (ContinuousLinearMap.proj a ∘L
        (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        sphereSobolevK (hf a) (𝒜 a) p w ∘L sobolevPointEvalL Φ 𝒜 κ p)) ∘L
    (sobolevDomain Φ 𝒜 κ p).subtypeL

/-- On the cylinder `i`, the weighted realization sends `u = (ζ, ξ, c, ė)` to the elliptic part
`weightedOperatorL` on `ζ i` plus the term of finite rank `weightedFiniteTermL` of the values at
the extra marks, `c` and `ė`; on the sphere `a`, to the elliptic part `sphereSobolevSuccL` on
`ξ a` plus the term of finite rank `sphereSobolevK` of the same argument. -/
@[simp]
theorem sobolevL_apply (u : sobolevDomain Φ 𝒜 κ p) :
    sobolevL w Φ hf 𝒜 κ p u =
      (fun i ↦ (Φ i).weightedOperatorL κ p (u.val.1 i) +
        (Φ i).weightedFiniteTermL w κ p (sobolevPointEvalL Φ 𝒜 κ p u),
      fun a ↦ sphereSobolevSuccL (hf a) (𝒜 a) p 0 (u.val.2.1 a) +
        sphereSobolevK (hf a) (𝒜 a) p w (sobolevPointEvalL Φ 𝒜 κ p u)) :=
  (rfl)

end Realization

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
