/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
import SymplecticGeometry.Analysis.Normed.Operator.Fredholm
import SymplecticGeometry.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Basic
import TauCeti.Analysis.Fredholm.Pi
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Sobolev.Cylinder.Parametrix
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm

/-!
# The weighted realization of a thickened Floer trajectory is Fredholm

For an admissible weight `κ` of rate `δ` and `2 < p < ∞`, the weighted realization
`ThickenedTrajectory.sobolevL w Φ hf 𝒜 κ p` of the linearization of a thickened Floer trajectory
is a Fredholm operator.

On each cylinder `i` the elliptic part `CylinderFrame.weightedOperatorL (Φ i) κ p` is the operator
of the field `frameCoeff (Φ i) - κ' • fst`. Near `-∞` the slope of `κ` is `-δ`, so this field
tends to Tau Ceti's stationary field `∂ₛ + i (∂ₜ - S_t)` of the shifted loop
`S = (Φ i).limitLoopAtBot + δ i`, and near `+∞` to that of `(Φ i).limitLoopAtTop - δ i`
(`CylinderFrame.stationaryJetCoeff_shiftedLimitLoopAtBot` and its version at `+∞`). The shifted
loops stay infinitesimally symplectic and, the weight being admissible, have return maps
without eigenvalue one, so the stationary operators are invertible on `W1p F p`
(`TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`), and the cylinder
parametrix makes the elliptic part Fredholm
(`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`). On each sphere
the elliptic part is the realization of a smooth real Cauchy–Riemann operator, Fredholm by Tau
Ceti's `TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevSuccL`. The product of these
elliptic parts, after the projection that forgets the finite-dimensional directions and the
inclusion of the domain, closed and of finite codimension, is Fredholm, and the terms of finite
rank factor through the finite-dimensional space `x.FiniteDirections`.

## Main results

* `CylinderFrame.stationaryJetCoeff_shiftedLimitLoopAtBot`,
  `CylinderFrame.stationaryJetCoeff_shiftedLimitLoopAtTop`: shifting the limit loop at `-∞` by
  `δ' i` adds `δ' • fst` to the stationary field, and shifting the one at `+∞` by `-δ' i`
  subtracts it.
* `ThickenedTrajectory.isFredholm_sphereSobolevSuccL`: for `1 < p < ∞`, the elliptic part on
  each sphere is Fredholm.
* `ThickenedTrajectory.IsAdmissibleWeight.isFredholm_weightedOperatorL`: for an admissible
  weight and `2 ≤ p < ∞`, the elliptic part on each cylinder is Fredholm.
* `ThickenedTrajectory.isFredholm_sobolevL`: for an admissible weight and `2 < p < ∞`, the
  weighted realization is Fredholm.
* `ThickenedTrajectory.finrank_quotient_sobolevDomain`: the codimension of the domain is the rank
  of the node differences plus the codimension of `x.flowLineDirections`.
* `ThickenedTrajectory.IsAdmissibleWeight.index_sobolevL_eq_sum`: the index of the weighted
  realization adds up the indices of the elliptic parts, plus the dimensions of
  `x.flowLineDirections` and of the obstruction spaces, minus the rank of the node differences.

## Implementation notes

The two identities for the shifted loops are read from Tau Ceti's
`TauCeti.Floer.stationaryJetCoeff_sub_smul_fst_apply`, which Tau Ceti keeps `private` and the
library copies in `SymplecticGeometry/Geometry/Symplectic/Floer/Sobolev/PathOfLoops.lean`.

The assembly follows `StableMap.LinearizationSplitting.isFredholm_sobolevL` and the proof of the
library's `ContinuousLinearMap.isFredholm_of_apply_eq_piMap_fst_add`, with two families of
elliptic parts, on the cylinders and on the spheres, in place of one. The index is counted along
the same decomposition, by the library's
`ContinuousLinearMap.index_of_apply_eq_piMap_prodMap_piMap_add`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2.
-/

public section

open Set Filter MeasureTheory TauCeti Module
open scoped ENNReal Manifold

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

/-- Shifting the limit loop at `-∞` by `δ' i` adds `δ' • fst` to the stationary field
`∂ₛ + i (∂ₜ - S_t)`, since `i (-(δ' i) a) = δ' a`. -/
theorem stationaryJetCoeff_shiftedLimitLoopAtBot [FiniteDimensional ℝ F] (δ' : ℝ)
    (z : ℝ × ℝ) :
    Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) z =
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ Φ.limitLoopAtBot t) z + δ' • ContinuousLinearMap.fst ℝ F (F × F) := by
  have := Φ.finiteDimensional_complex
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h := Floer.stationaryJetCoeff_sub_smul_fst_apply (S := Φ.limitLoopAtBot)
    (lam := fun _ ↦ -δ') z v
  rw [show Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun t : ℝ ↦ Φ.limitLoopAtBot t) z + δ' • ContinuousLinearMap.fst ℝ F (F × F) =
    Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun t : ℝ ↦ Φ.limitLoopAtBot t) z -
        (fun _ : ℝ ↦ -δ') z.1 • ContinuousLinearMap.fst ℝ F (F × F) by module, h,
    Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply]
  simp [shiftedLimitLoopAtBot_apply]

/-- Shifting the limit loop at `+∞` by `-δ' i` subtracts `δ' • fst` from the stationary field
`∂ₛ + i (∂ₜ - S_t)`. -/
theorem stationaryJetCoeff_shiftedLimitLoopAtTop [FiniteDimensional ℝ F] (δ' : ℝ)
    (z : ℝ × ℝ) :
    Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) z =
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ Φ.limitLoopAtTop t) z - δ' • ContinuousLinearMap.fst ℝ F (F × F) := by
  have := Φ.finiteDimensional_complex
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [Floer.stationaryJetCoeff_sub_smul_fst_apply (S := Φ.limitLoopAtTop) (lam := fun _ ↦ δ'),
    Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply]
  simp [shiftedLimitLoopAtTop_apply]

end CylinderFrame

open StripSobolev (stripMeasure) in
/-- **The elliptic part on a cylinder is Fredholm.** For an admissible weight `κ` of rate `δ` and
`2 ≤ p < ∞`, the operator `CylinderFrame.weightedOperatorL (Φ i) κ p` of the field
`frameCoeff (Φ i) - κ' • fst`, from `W1p F p` to `Lᵖ` of the strip, is Fredholm. -/
theorem IsAdmissibleWeight.isFredholm_weightedOperatorL {Φ : ∀ i, x.CylinderFrame i F}
    {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) (i : Fin (x.domain.length + 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ((Φ i).weightedOperatorL κ p).IsFredholm := by
  have := (Φ i).finiteDimensional_complex
  have hδ : δ ∈ Icc 0 δ := ⟨h.pos.le, le_rfl⟩
  obtain ⟨C, hC⟩ := h.exists_norm_deriv_le
  obtain ⟨R₀, hR₀⟩ := h.exists_deriv_eq
  have hJ : Continuous fun _ : ℝ ↦
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap :=
    continuous_const
  have hbot : ContDiff ℝ 1 fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ t := by
    rw [CylinderFrame.coe_shiftedLimitLoopAtBot]
    exact (Φ i).contDiff_limitLoopAtBot.add contDiff_const
  have htop : ContDiff ℝ 1 fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ t := by
    rw [CylinderFrame.coe_shiftedLimitLoopAtTop]
    exact (Φ i).contDiff_limitLoopAtTop.sub contDiff_const
  rw [CylinderFrame.weightedOperatorL_def]
  refine CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible hpt
    ((Φ i).memLp_weightedCoeff hC) (Floer.memLp_stationaryJetCoeff hJ hbot.continuous)
    (Floer.memLp_stationaryJetCoeff hJ htop.continuous)
    (Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL hbot
      ((Φ i).im_inner_shiftedLimitLoopAtBot_add_eq_zero δ ·)
      (isNondegenerateDysonSeriesLeft_iff_det_ne_zero.1
        (h.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot i δ hδ)) hp hpt)
    (Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL htop
      ((Φ i).im_inner_shiftedLimitLoopAtTop_add_eq_zero δ ·)
      (isNondegenerateDysonSeriesLeft_iff_det_ne_zero.1
        (h.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop i δ hδ)) hp hpt)
    (Eventually.of_forall fun z a b ↦ ?_) (Eventually.of_forall fun z a b ↦ ?_)
    (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · simp [Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply]
  · simp [Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply]
  · obtain ⟨R₁, hR₁⟩ := (Φ i).exists_ae_norm_frameCoeff_sub_le_atBot ε hε
    refine ⟨max R₀ R₁, ?_⟩
    filter_upwards [hR₁] with z hz hlt
    rw [CylinderFrame.stationaryJetCoeff_shiftedLimitLoopAtBot, CylinderFrame.weightedCoeff_apply,
      (hR₀ z.1).1 (by linarith [le_max_left R₀ R₁])]
    convert hz (by linarith [le_max_right R₀ R₁]) using 2
    module
  · obtain ⟨R₁, hR₁⟩ := (Φ i).exists_ae_norm_frameCoeff_sub_le_atTop ε hε
    refine ⟨max R₀ R₁, ?_⟩
    filter_upwards [hR₁] with z hz hlt
    rw [CylinderFrame.stationaryJetCoeff_shiftedLimitLoopAtTop, CylinderFrame.weightedCoeff_apply,
      (hR₀ z.1).2 (by linarith [le_max_left R₀ R₁])]
    convert hz (by linarith [le_max_right R₀ R₁]) using 2
    abel

open NodalGluing
open scoped ContDiff TauCeti.ComplexManifold VectorBundle.ComplexToReal

section SphereComponent

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {a : x.domain.V} {ha : a ∉ range x.domain.cylinders}
  {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
  (𝒜 : FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure f).Fiber)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The elliptic part on a sphere is Fredholm**: for `1 < p < ∞`, the realization
`sphereSobolevSuccL hf 𝒜 p k` of the Cauchy–Riemann operator of a sphere, from `W^{k+1,p}` to
`W^{k,p}`, is Fredholm. -/
theorem isFredholm_sphereSobolevSuccL (hp : 1 < p) (hpt : p ≠ ⊤) (k : ℕ) :
    (sphereSobolevSuccL hf 𝒜 p k).IsFredholm := by
  rw [sphereSobolevSuccL_def]
  exact IsRealCauchyRiemannOperator.isFredholm_sobolevSuccL 𝒜 _ _ hp hpt k

end SphereComponent

section Domain

variable [CompleteSpace F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (Φ : ∀ i, x.CylinderFrame i F)
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (2 < p)]

/-- The value at a point of an element of `SobolevProduct F 𝒜 p` depends only on its sections on
the cylinders and on the spheres, not on its directions of the flow lines and of the obstruction
spaces. -/
theorem sobolevEvalL_eq_of_eq (z : Σ _ : x.domain.V, OnePoint ℂ) {u v : SobolevProduct F 𝒜 p}
    (h₁ : u.1 = v.1) (h₂ : u.2.1 = v.2.1) :
    sobolevEvalL Φ 𝒜 κ p z u = sobolevEvalL Φ 𝒜 κ p z v := by
  by_cases hz : z.1 ∈ range x.domain.cylinders
  · simp only [sobolevEvalL_apply_of_mem_range Φ 𝒜 κ p hz, h₁]
  · simp only [sobolevEvalL_of_notMem_range Φ 𝒜 κ p hz, h₂]

/-- **The codimension of the domain of the weighted realization** is the rank of the node
differences plus the codimension of `x.flowLineDirections`: the node differences only see the
sections, and the condition on the directions of the flow lines only sees those directions. -/
theorem finrank_quotient_sobolevDomain :
    finrank ℝ (SobolevProduct F 𝒜 p ⧸ sobolevDomain Φ 𝒜 κ p) =
      finrank ℝ ((sobolevNodeDiffL Φ 𝒜 κ p).range) +
        finrank ℝ ((Fin (x.domain.length + 1) → Fin n → ℝ) ⧸ x.flowLineDirections) := by
  let π : SobolevProduct F 𝒜 p →ₗ[ℝ] Fin (x.domain.length + 1) → Fin n → ℝ :=
    (LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
  let Ψ := (sobolevNodeDiffL Φ 𝒜 κ p).toLinearMap.rangeRestrict.prod
    (x.flowLineDirections.mkQ ∘ₗ π)
  have hker : LinearMap.ker Ψ = sobolevDomain Φ 𝒜 κ p := by
    rw [LinearMap.ker_prod, LinearMap.ker_rangeRestrict, LinearMap.ker_comp,
      Submodule.ker_mkQ, sobolevDomain_def]
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨⟨_, u, rfl⟩, d⟩
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ d
    refine ⟨(u.1, u.2.1, c, u.2.2.2), Prod.ext (Subtype.ext ?_) rfl⟩
    ext e
    simp only [Ψ, LinearMap.prod_apply, Function.prod_apply, LinearMap.codRestrict_apply,
      ContinuousLinearMap.coe_coe, sobolevNodeDiffL_apply]
    congr 1 <;> exact sobolevEvalL_eq_of_eq Φ 𝒜 κ p _ rfl rfl
  have : FiniteDimensional ℝ (sobolevNodeDiffL Φ 𝒜 κ p).range :=
    FiniteDimensional.finiteDimensional_submodule _
  rw [← hker, (Ψ.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_prod]

end Domain

variable [CompleteSpace F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℂ G] [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  {Φ : ∀ i, x.CylinderFrame i F}
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (hf : ∀ a y, f a y = x.u (x.domain.spherePoint a.property y))
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  {κ : ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (2 < p)]

omit [CompleteSpace F] in
/-- The elliptic parts of the weighted realization, on all cylinders and spheres at once, are
Fredholm. -/
private theorem isFredholm_piMap_prodMap_piMap {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    (hp : p ≠ ⊤) :
    ((ContinuousLinearMap.piMap fun i ↦ (Φ i).weightedOperatorL κ p).prodMap
      (ContinuousLinearMap.piMap fun a ↦ sphereSobolevSuccL (hf a) (𝒜 a) p 0)).IsFredholm := by
  have h2p : (2 : ℝ≥0∞) < p := Fact.out
  exact (ContinuousLinearMap.IsFredholm.piMap fun i ↦
    h.isFredholm_weightedOperatorL i h2p.le hp).prodMap
      (ContinuousLinearMap.IsFredholm.piMap fun a ↦
        isFredholm_sphereSobolevSuccL (hf a) (𝒜 a) (ENNReal.one_lt_two.trans h2p) hp 0)

omit [CompleteSpace F] [Fact (2 < p)] in
/-- Forgetting the finite-dimensional directions is Fredholm. -/
private theorem isFredholm_id_prodMap_fst :
    ((ContinuousLinearMap.id ℝ (∀ _ : Fin (x.domain.length + 1),
      CylinderSobolev.W1p F p)).prodMap (ContinuousLinearMap.fst ℝ
        (∀ a, SobolevSection (𝒜 a) volume p 1)
        ((Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)))).IsFredholm :=
  ContinuousLinearMap.IsFredholm.id.prodMap ContinuousLinearMap.isFredholm_fst

/-- The weighted realization is the product of its elliptic parts, after forgetting the
finite-dimensional directions, plus its terms of finite rank. -/
private theorem sobolevL_eq_add :
    sobolevL w Φ hf 𝒜 κ p =
      ((ContinuousLinearMap.piMap fun i ↦ (Φ i).weightedOperatorL κ p).prodMap
        (ContinuousLinearMap.piMap fun a ↦ sphereSobolevSuccL (hf a) (𝒜 a) p 0)) ∘L
        ((ContinuousLinearMap.id ℝ (∀ _ : Fin (x.domain.length + 1),
          CylinderSobolev.W1p F p)).prodMap (ContinuousLinearMap.fst ℝ
            (∀ a, SobolevSection (𝒜 a) volume p 1)
            ((Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)))) ∘L
          (sobolevDomain Φ 𝒜 κ p).subtypeL +
      ((ContinuousLinearMap.pi fun i ↦ (Φ i).weightedFiniteTermL w κ p).prod
        (ContinuousLinearMap.pi fun a ↦ sphereSobolevK (hf a) (𝒜 a) p w)) ∘L
          (sobolevPointEvalL Φ 𝒜 κ p ∘L (sobolevDomain Φ 𝒜 κ p).subtypeL) := by
  ext u : 1
  rw [sobolevL_apply]
  rfl

/-- **The weighted realization is Fredholm.** For frames `Φ i` along the cylinders of a thickened
Floer trajectory `x`, an admissible weight `κ` of rate `δ` and `2 < p < ∞`, the weighted
realization `sobolevL w Φ hf 𝒜 κ p` of the linearization, from `sobolevDomain Φ 𝒜 κ p` to the
product of `Lp F p stripMeasure` over the cylinders and of
`zeroOneSobolevSections (𝒜 a) volume p 0` over the spheres, is a Fredholm operator. -/
theorem isFredholm_sobolevL {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) (hp : p ≠ ⊤) :
    -- The spaces are given so that their additive groups are found before their instances are
    -- unified with those in the type of `sobolevL`.
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := sobolevDomain Φ 𝒜 κ p)
      (F := (∀ _ : Fin (x.domain.length + 1), Lp F p StripSobolev.stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume p 0)) (sobolevL w Φ hf 𝒜 κ p) := by
  have hsub : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := sobolevDomain Φ 𝒜 κ p)
      (F := SobolevProduct F 𝒜 p) (sobolevDomain Φ 𝒜 κ p).subtypeL :=
    Submodule.isFredholm_subtypeL (isClosed_sobolevDomain Φ 𝒜 κ p)
  have hK := LinearMap.HasFiniteRange.comp_right (V := sobolevDomain Φ 𝒜 κ p)
    (LinearMap.HasFiniteRange.of_finite_dom (f :=
      ((ContinuousLinearMap.pi fun i ↦ (Φ i).weightedFiniteTermL w κ p).prod
        (ContinuousLinearMap.pi fun a ↦ sphereSobolevK (hf a) (𝒜 a) p w)).toLinearMap))
    (sobolevPointEvalL Φ 𝒜 κ p ∘L (sobolevDomain Φ 𝒜 κ p).subtypeL).toLinearMap
  rw [sobolevL_eq_add]
  exact (((isFredholm_piMap_prodMap_piMap hf 𝒜 h hp).comp
    (isFredholm_id_prodMap_fst 𝒜)).comp hsub).add_hasFiniteRange hK

/-- **The index of the weighted realization as a sum over its pieces.** For frames `Φ i` along
the cylinders of a thickened Floer trajectory `x`, an admissible weight `κ` of rate `δ` and
`2 < p < ∞`, the index of the weighted realization `sobolevL w Φ hf 𝒜 κ p` adds up the indices
of the elliptic parts `(Φ i).weightedOperatorL κ p` on the cylinders and
`sphereSobolevSuccL (hf a) (𝒜 a) p 0` on the spheres, plus the dimensions of
`x.flowLineDirections` and of the obstruction spaces `α.val.2.E`, minus the rank of the node
differences `sobolevNodeDiffL Φ 𝒜 κ p`. -/
theorem IsAdmissibleWeight.index_sobolevL_eq_sum {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    (hp : p ≠ ⊤) :
    -- The spaces are given as in `isFredholm_sobolevL`.
    ContinuousLinearMap.index (𝕜 := ℝ) (E := sobolevDomain Φ 𝒜 κ p)
      (F := (∀ _ : Fin (x.domain.length + 1), Lp F p StripSobolev.stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume p 0)) (sobolevL w Φ hf 𝒜 κ p) =
      ∑ i, ((Φ i).weightedOperatorL κ p).index +
        ∑ a, (sphereSobolevSuccL (hf a) (𝒜 a) p 0).index +
        finrank ℝ x.flowLineDirections + ∑ α : A, finrank ℝ α.val.2.E -
        finrank ℝ ((sobolevNodeDiffL Φ 𝒜 κ p).range) := by
  have h2p : (2 : ℝ≥0∞) < p := Fact.out
  have hK := LinearMap.HasFiniteRange.comp_right (V := sobolevDomain Φ 𝒜 κ p)
    (LinearMap.HasFiniteRange.of_finite_dom (f :=
      ((ContinuousLinearMap.pi fun i ↦ (Φ i).weightedFiniteTermL w κ p).prod
        (ContinuousLinearMap.pi fun a ↦ sphereSobolevK (hf a) (𝒜 a) p w)).toLinearMap))
    (sobolevPointEvalL Φ 𝒜 κ p ∘L (sobolevDomain Φ 𝒜 κ p).subtypeL).toLinearMap
  have hV : finrank ℝ (Fin (x.domain.length + 1) → Fin n → ℝ) = (x.domain.length + 1) * n := by
    rw [Module.finrank_pi_fintype ℝ]
    simp
  have hq := Submodule.finrank_quotient_add_finrank x.flowLineDirections
  rw [ContinuousLinearMap.index_of_apply_eq_piMap_prodMap_piMap_add
    (isClosed_sobolevDomain Φ 𝒜 κ p) (fun i ↦ h.isFredholm_weightedOperatorL i h2p.le hp)
    (fun a ↦ isFredholm_sphereSobolevSuccL (hf a) (𝒜 a) (ENNReal.one_lt_two.trans h2p) hp 0)
    (R := ((ContinuousLinearMap.pi fun i ↦ (Φ i).weightedFiniteTermL w κ p).prod
        (ContinuousLinearMap.pi fun a ↦ sphereSobolevK (hf a) (𝒜 a) p w)) ∘L
          (sobolevPointEvalL Φ 𝒜 κ p ∘L (sobolevDomain Φ 𝒜 κ p).subtypeL)) hK
    -- After `sobolevL_apply` both sides agree by definition, as in `sobolevL_eq_add`.
    fun u ↦ by rw [sobolevL_apply]; rfl,
    finrank_quotient_sobolevDomain, Module.finrank_prod, Module.finrank_pi_fintype ℝ (ι := A)]
  push_cast
  zify at hq hV
  linarith

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
