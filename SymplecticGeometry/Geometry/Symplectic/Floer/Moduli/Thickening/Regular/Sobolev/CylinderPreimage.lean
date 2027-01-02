/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Realization
import SymplecticGeometry.Analysis.Sobolev.Cylinder.ContinuousValue
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetInhomogeneous
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Coeff

/-!
# Weighted preimages of smooth targets are smooth and decay on the cylinders

Let `x` be a thickened Floer trajectory, `Φ` frames along its cylinders, `κ` an admissible weight
of rate `δ` and `2 < r < ∞`. On a cylinder `i`, the weighted realization `sobolevL w Φ hf 𝒜 κ r`
sends an element `u` of `sobolevDomain Φ 𝒜 κ r` to the operator `weightedOperatorL` of the field
`(Φ i).weightedCoeff κ` on its component `ζ = u.val.1 i ∈ W1p F r`, plus the term of finite rank
`weightedFiniteTermL` at `Q = sobolevPointEvalL Φ 𝒜 κ r u`. This file shows that if that image is
the class of a smooth map `g`, of period one in `t`, then the continuous representative of `ζ` is
smooth, and that the section `z ↦ Φ i z (e^{-κ(s)} ζ(z))` that `ζ` stands for tends to zero as
`|s| → ∞`.

## Main results

* `Floer.ThickenedTrajectory.contDiff_continuousValue_of_sobolevL_fst_ae_eq`: if the image of
  `u` on the cylinder `i` is the class of a smooth map `g` of period one in `t`, the continuous
  representative of `u.val.1 i` is smooth.
* `Floer.ThickenedTrajectory.contMDiff_weightedEvalL_of_sobolevL_fst_ae_eq`: the same for a
  target `η` as in `IsRegularAt` (smooth into the tangent bundle, of period one in `t`), read in
  the frame and weighted; then the weighted value `z ↦ Φ i z (e^{-κ(s)} ζ(z))` of `u.val.1 i`
  (`CylinderFrame.weightedEvalL`) is smooth into the tangent bundle of `M`.
* `Floer.ThickenedTrajectory.IsAdmissibleWeight.tendsto_exp_neg_smul_continuousValue`: for every
  `ζ ∈ W1p F r`, `z ↦ e^{-κ(s)} ζ(z)` tends to zero as `|s| → ∞`.
* `Floer.ThickenedTrajectory.IsAdmissibleWeight.tendsto_weightedEvalL`: for every
  `ζ ∈ W1p F r`, the weighted value `z ↦ Φ i z (e^{-κ(s)} ζ(z))` tends to the zero section of
  `TM` as `|s| → ∞`.

## Proof

The image of `u` on the cylinder is `weightedOperatorL (u.val.1 i)` plus the class of
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderFiniteTerm w i z Q)` (`sobolevL_apply`,
`CylinderFrame.coeFn_weightedFiniteTermL`). That map is smooth, since the term of finite rank is
smooth into the tangent bundle (`contMDiff_cylinderFiniteTerm_tangentBundle`) and a frame gives
smooth vector fields smooth weighted coordinates (`CylinderFrame.contDiff_exp_smul_inverse`), and
it has period one in `t` (`cylinderFiniteTerm_add_one`). So `u.val.1 i` solves
`D ζ = g - (that map)` almost everywhere on the strip, where `D` is the operator of
`(Φ i).weightedCoeff κ`, a field of the form `∂ₛ + i ∂ₜ + B`
(`CylinderFrame.weightedCoeff_apply_zero_fst`) with smooth `B`. The library's
inhomogeneous regularity `TauCeti.CylinderSobolev.contDiff_continuousValue_of_jetOperator_ae_eq`
(`Analysis/Sobolev/Cylinder/JetInhomogeneous`) applies.

The decay holds for every element of `W1p F r`: its continuous representative tends to zero as
`|s| → ∞` (`TauCeti.CylinderSobolev.tendsto_continuousValue_comap_fst_cocompact`), and `e^{-κ}` is
bounded, since an admissible weight is bounded below (`IsAdmissibleWeight.bddBelow_range`). A frame
carries coordinates of period one in `t` that tend to zero to a vector field that tends to the
zero section of `TM` (`CylinderFrame.tendsto_totalSpace_mk_apply_zero`).

The smoothness is the cylinder step of the proof of Lemma 9.2.9 of Pardon, as in
`SymplecticGeometry.StableMap.LinearizationSplitting.exists_linearization_eq_of_sobolevL_eq`
(`StableMap/Sobolev/Regularity.lean`) for stable maps, with the weighted spaces of the cylinders.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
-/

public noncomputable section

open Set Filter TauCeti MeasureTheory
open TauCeti.StripSobolev (stripMeasure)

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

open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold VectorBundle.ComplexToReal

/-- **Sections of the weighted space decay at the ends.** For an admissible weight `κ` and
`2 < r < ∞`, for every `ζ ∈ W1p F r`, the map `z ↦ e^{-κ(s)} ζ(z)`, where `ζ(z)` is the
continuous representative of `ζ`, tends to zero as `|s| → ∞`: this is the reading in a frame of
the section `Φ i (e^{-κ} ζ)` of the weighted space that `ζ` stands for. -/
theorem IsAdmissibleWeight.tendsto_exp_neg_smul_continuousValue [CompleteSpace F]
    {Φ : ∀ i, x.CylinderFrame i F}
    {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r)
    (hrt : r ≠ ⊤) (ζ : CylinderSobolev.W1p F r) :
    Tendsto (fun z : ℝ × ℝ ↦ Real.exp (-κ z.1) • CylinderSobolev.continuousValue r ζ z)
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.bddBelow_range
  have hcomap : comap (fun z : ℝ × ℝ ↦ |z.1|) atTop = comap Prod.fst (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop, comap_comap, Function.comp_def]
  rw [hcomap]
  have hv := CylinderSobolev.tendsto_continuousValue_comap_fst_cocompact hr hrt ζ
  refine squeeze_zero_norm (fun z ↦ ?_) (by simpa using hv.norm.const_mul (Real.exp (-C)))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (hC ⟨z.1, rfl⟩)))
    (norm_nonneg _)

/-- **Sections of the weighted space tend to the zero section at the ends.** For an admissible
weight `κ` and `2 < r < ∞`, for every `ζ ∈ W1p F r`, the vector field
`z ↦ Φ i z (e^{-κ(s)} ζ(z))` along the cylinder `i` that `ζ` stands for
(`CylinderFrame.weightedEvalL`) tends to the zero section of `TM` as `|s| → ∞`. -/
theorem IsAdmissibleWeight.tendsto_weightedEvalL [CompleteSpace F]
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hrt : r ≠ ⊤) (i : Fin (x.domain.length + 1))
    (ζ : CylinderSobolev.W1p F r) :
    Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), (Φ i).weightedEvalL κ r z ζ⟩ :
        TangentBundle I M))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop)
      (𝓝ˢ (range (Bundle.zeroSection E (TangentSpace I)))) := by
  simp only [CylinderFrame.weightedEvalL_apply]
  exact (Φ i).tendsto_totalSpace_mk_apply_zero (h.tendsto_exp_neg_smul_continuousValue hr hrt ζ)
    fun z ↦ by rw [CylinderSobolev.continuousValue_apply_add_one]

variable [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  {Φ : ∀ i, x.CylinderFrame i F}
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (hf : ∀ a y, f a y = x.u (x.domain.spherePoint a.property y))
  {𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber}
  {κ : ℝ → ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (2 < r)]

/-- **Weighted preimages of smooth maps are smooth on a cylinder.** Let `κ` be an admissible
weight, `2 < r < ∞`, `u` an element of `sobolevDomain Φ 𝒜 κ r` and `i` a cylinder of the domain
of `x`. If the weighted realization `sobolevL w Φ hf 𝒜 κ r` sends `u`, on `i`, to the class of a
smooth map `g : ℝ × ℝ → F` of period one in `t`, then the continuous representative of the
component `u.val.1 i ∈ W1p F r` is smooth. -/
theorem contDiff_continuousValue_of_sobolevL_fst_ae_eq {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
    (hr : r ≠ ⊤) (u : sobolevDomain Φ 𝒜 κ r) (i : Fin (x.domain.length + 1)) {g : ℝ × ℝ → F}
    (hg : ContDiff ℝ ∞ g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hu : (sobolevL w Φ hf 𝒜 κ r u).1 i =ᵐ[stripMeasure] g) :
    ContDiff ℝ ∞ (CylinderSobolev.continuousValue r (u.val.1 i)) := by
  have := (Φ i).finiteDimensional_complex
  have hκc : Continuous κ := hκ.contDiff.continuous
  obtain ⟨C, hC⟩ := hκ.exists_norm_deriv_le
  obtain ⟨Q, hQ⟩ : ∃ Q, sobolevPointEvalL Φ 𝒜 κ r u = Q := ⟨_, rfl⟩
  have hsum : (sobolevL w Φ hf 𝒜 κ r u).1 i =
      (Φ i).weightedOperatorL κ r (u.val.1 i) + (Φ i).weightedFiniteTermL w κ r Q := by
    rw [sobolevL_apply, SobolevFormProduct.fst_mk, hQ]
  -- The term of finite rank, read in the frame and weighted, is smooth.
  have hk : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦
      Real.exp (κ z.1) • (Φ i z).inverse (x.cylinderFiniteTerm w i z Q) :=
    (Φ i).contDiff_exp_smul_inverse hκ.contDiff
      (x.contMDiff_cylinderFiniteTerm_tangentBundle w i Q)
  refine CylinderSobolev.contDiff_continuousValue_of_jetOperator_ae_eq Fact.out hr (ℓ := ⊤)
    le_top ((hκ.contDiff_weightedCoeff i).clm_comp contDiff_const)
    ((Φ i).weightedCoeff_add_one κ) ((Φ i).weightedCoeff_apply_zero_fst κ)
    ((Φ i).memLp_weightedCoeff hC) (hg.sub hk)
    (fun s t ↦ by simp only [hgper, cylinderFiniteTerm_add_one, CylinderFrame.apply_add_one])
    (u.val.1 i) ?_
  -- The elliptic part is the image minus the term of finite rank.
  rw [hsum] at hu
  filter_upwards [hu, Lp.coeFn_add ((Φ i).weightedOperatorL κ r (u.val.1 i))
    ((Φ i).weightedFiniteTermL w κ r Q), (Φ i).coeFn_weightedFiniteTermL w hκc r Q]
    with z h₁ h₂ h₃
  rw [← h₁, h₂, Pi.add_apply, h₃, add_sub_cancel_right, CylinderFrame.weightedOperatorL_apply]

/-- **Weighted preimages of smooth targets are smooth into the tangent bundle on a cylinder.**
Let `κ` be an admissible weight, `2 < r < ∞`, `u` an element of `sobolevDomain Φ 𝒜 κ r` and `η` a
vector field along the cylinder `i`, smooth into the tangent bundle of `M` and of period one in
`t`, as a target of `IsRegularAt`. If `sobolevL w Φ hf 𝒜 κ r` sends `u`, on `i`, to the class of
its weighted reading `z ↦ e^{κ(s)} (Φ i z)⁻¹ (η z)`, then the vector field
`z ↦ Φ i z (e^{-κ(s)} ζ(z))` that `ζ = u.val.1 i` stands for (`CylinderFrame.weightedEvalL`) is
smooth into the tangent bundle of `M`. -/
theorem contMDiff_weightedEvalL_of_sobolevL_fst_ae_eq {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
    (hr : r ≠ ⊤) (u : sobolevDomain Φ 𝒜 κ r) (i : Fin (x.domain.length + 1))
    {η : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hη : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z : ℝ × ℝ ↦ (⟨x.u (x.domain.cylinderPoint i z), η z⟩ : TangentBundle I M))
    (hηper : ∀ z : ℝ × ℝ, η (z.1, z.2 + 1) = η z)
    (hu : (sobolevL w Φ hf 𝒜 κ r u).1 i =ᵐ[stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (η z)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z), (Φ i).weightedEvalL κ r z (u.val.1 i)⟩ :
        TangentBundle I M) := by
  have hξ := contDiff_continuousValue_of_sobolevL_fst_ae_eq w hf hκ hr u i
    ((Φ i).contDiff_exp_smul_inverse hκ.contDiff hη)
    (fun s t ↦ by rw [CylinderFrame.apply_add_one, hηper (s, t)]) hu
  simp only [CylinderFrame.weightedEvalL_apply]
  exact (Φ i).contMDiff_totalSpace_mk_apply
    ((Real.contDiff_exp.comp (hκ.contDiff.comp contDiff_fst).neg).smul hξ)

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
