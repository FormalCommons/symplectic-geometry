/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.AdjointCoordFrame
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart

/-!
# The adjoint of the weak `∂̄` and the weak `∂̄` on `(0,1)`-forms as one first-order system

Let `M` be a complex manifold with a smooth Riemannian metric and its volume, `Ω ⊆ M` open,
`ψ₁`, `ψ₂`, `ψ₃` weights, `T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂` and
`S = SymplecticGeometry.weakDbarOne E Ω ψ₂ ψ₃`. For `F` in the domains of the Hilbert adjoint
`T†` and of `S`, this file writes the two equations `T† F = u` and `S F = h` in the chart
`φ = extChartAt 𝓘(ℝ, E) p` as one real first-order system in the sense of distributions, for the
vector `G z = (Gₖ z)ₖ` of the readings `Gₖ z` of `F` on the coordinate vectors `b k` of a complex
basis `b` of `E` (`SymplecticGeometry.coordFrameReading`).

The real directions are `w (0, m) = b m` and `w (1, m) = I • b m`, so that for a real test
function `ψ` the conjugate Wirtinger derivative in the direction `b m` is
`∂̄_{b m} ψ = ½ ∑ s, I ^ s ∂_{w (s, m)} ψ`. The coefficients `a (s, m) z` are real-linear maps from
`ι → ℂ` to `ℂ × (ι → ι → ℂ)`: their first component is
`-½ conj (I ^ s) ∑ k, A m k z Gₖ`, with the coefficients `A = weakDbarAdjointCoordCoeff b p b' ψ₂`
of the adjoint in the coordinate frame (`Dbar/AdjointCoordFrame.lean`), and their second
component, at `(i, l)`, is the constant `½ I ^ s (δ_{m i} G_l - δ_{m l} G_i)`, the coefficient of
the weak equation `HasWeakDbarOneOn` on the pair `(b i, b l)`. The zeroth-order coefficient
`b₀ = ∑ⱼ ∂_{wⱼ} aⱼ` absorbs the derivatives of the coefficients that the general weak form
`-∑ⱼ ∫ (∂_{wⱼ} ψ • aⱼ G + ψ • (∂_{wⱼ} aⱼ) G) + ∫ ψ • b₀ G = ∫ ψ • H` contains. The right side
`H` has first component `κ (T† F ∘ φ.symm) e^{-ψ₁ ∘ φ.symm}`, `κ` the Riemannian Jacobian of
`φ.symm`, and second component the readings `(S F)(b i, b l)` of `S F` in the chart.
The weak identity has the form of the hypothesis of Friedrichs' lemma on an open set,
`SymplecticGeometry.exists_subset_tendsto_eLpNorm_sum_apply_fderiv_convolution_sub`
(`Analysis/Sobolev/Mollification/Local.lean`).

## Main definitions

* `SymplecticGeometry.coordFrameReading b p f`: the vector of readings of a `1`-form `f` on the
  coordinate vectors `b k` of the chart at `p`.
* `SymplecticGeometry.weakDbarChartDir b`: the real directions `w`.
* `SymplecticGeometry.weakDbarChartCoeff b p b' ψ`: the first-order coefficients `a`.
* `SymplecticGeometry.weakDbarChartZeroCoeff b p b' ψ`: the zeroth-order coefficient `b₀`.

## Main results

* `SymplecticGeometry.contDiffOn_weakDbarChartCoeff`,
  `SymplecticGeometry.continuousOn_weakDbarChartZeroCoeff`: for a weight smooth on `Ω`, the
  coefficients `a` are smooth, and `b₀` is continuous, on the chart image of `Ω`.
* `SymplecticGeometry.neg_sum_integral_add_integral_weakDbarChartZeroCoeff_eq`: the weak identity
  of the system, for every smooth real `ψ` with compact support in `φ '' (U ∩ Ω)`, where
  `U = unitaryCoframeDomain E p`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1 and §5.2.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {ι ι' : Type*} (b : Module.Basis ι ℂ E) (p : M)

/-- The readings of a `1`-form `f` in the chart `φ = extChartAt 𝓘(ℝ, E) p` on the coordinate
vectors: at `z`, the vector whose entry `k` is the pullback of `f` by `φ.symm` at `z` evaluated on
the basis vector `b k`. -/
def coordFrameReading (f : RoughForm 𝓘(ℝ, E) M ℂ 1) (z : E) : ι → ℂ := fun k ↦
  mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) f z ![b k]

/-- The entry `k` of `coordFrameReading b p f z` is the reading of `f` on `b k`. -/
@[simp]
theorem coordFrameReading_apply (f : RoughForm 𝓘(ℝ, E) M ℂ 1) (z : E) (k : ι) :
    coordFrameReading b p f z k =
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) f z ![b k] :=
  (rfl)

/-- The real directions of the chart system: `b m` for `j = (0, m)` and `I • b m` for
`j = (1, m)`. -/
def weakDbarChartDir (j : Fin 2 × ι) : E := I ^ (j.1 : ℕ) • b j.2

/-- The definition of `weakDbarChartDir`. -/
theorem weakDbarChartDir_def (j : Fin 2 × ι) : weakDbarChartDir b j = I ^ (j.1 : ℕ) • b j.2 :=
  (rfl)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/AdjointDomain.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι] [Fintype ι'] [DecidableEq ι']
  (b' : Module.Basis ι' ℝ E)

/-- The first-order coefficients of the chart system of the adjoint of the weak `∂̄` and of the
weak `∂̄` on `(0,1)`-forms: for `j = (s, m)`, the real-linear map that sends `g : ι → ℂ` to the
pair whose first component is `-½ conj (I ^ s) ∑ k, A m k z * g k`, for
`A = weakDbarAdjointCoordCoeff b p b' ψ`, and whose second component at `(i, l)` is
`½ I ^ s (δ_{m i} g l - δ_{m l} g i)` (`SymplecticGeometry.weakDbarChartCoeff_apply`). -/
def weakDbarChartCoeff (ψ : M → ℝ) (j : Fin 2 × ι) (z : E) :
    (ι → ℂ) →L[ℝ] ℂ × (ι → ι → ℂ) :=
  ∑ k, (-(2 : ℂ)⁻¹ * conj (I ^ (j.1 : ℕ)) * weakDbarAdjointCoordCoeff b p b' ψ j.2 k z) •
      (ContinuousLinearMap.inl ℝ ℂ (ι → ι → ℂ)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) k) +
    ((2 : ℂ)⁻¹ * I ^ (j.1 : ℕ)) • (ContinuousLinearMap.inr ℝ ℂ (ι → ι → ℂ)).comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun l ↦
        (if j.2 = i then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) l else 0) -
          if j.2 = l then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i else 0)

/-- The definition of `weakDbarChartCoeff`. -/
theorem weakDbarChartCoeff_def (ψ : M → ℝ) (j : Fin 2 × ι) (z : E) :
    weakDbarChartCoeff b p b' ψ j z =
      ∑ k, (-(2 : ℂ)⁻¹ * conj (I ^ (j.1 : ℕ)) * weakDbarAdjointCoordCoeff b p b' ψ j.2 k z) •
          (ContinuousLinearMap.inl ℝ ℂ (ι → ι → ℂ)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) k) +
        ((2 : ℂ)⁻¹ * I ^ (j.1 : ℕ)) • (ContinuousLinearMap.inr ℝ ℂ (ι → ι → ℂ)).comp
          (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun l ↦
            (if j.2 = i then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) l else 0) -
              if j.2 = l then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i else 0) :=
  (rfl)

/-- The value of `weakDbarChartCoeff b p b' ψ (s, m) z` on `g : ι → ℂ`: its first component is
`-½ conj (I ^ s) ∑ k, A m k z * g k`, for `A = weakDbarAdjointCoordCoeff b p b' ψ`, and its second
component at `(i, l)` is `½ I ^ s (δ_{m i} g l - δ_{m l} g i)`. -/
theorem weakDbarChartCoeff_apply (ψ : M → ℝ) (j : Fin 2 × ι) (z : E) (g : ι → ℂ) :
    weakDbarChartCoeff b p b' ψ j z g =
      (-(2 : ℂ)⁻¹ * conj (I ^ (j.1 : ℕ)) * ∑ k, weakDbarAdjointCoordCoeff b p b' ψ j.2 k z * g k,
        fun i l ↦ (2 : ℂ)⁻¹ * I ^ (j.1 : ℕ) *
          ((if j.2 = i then g l else 0) - if j.2 = l then g i else 0)) := by
  ext
  · simp [weakDbarChartCoeff_def, Finset.mul_sum, mul_assoc, Prod.fst_sum]
  · simp only [weakDbarChartCoeff_def]
    split_ifs <;> simp_all [Prod.snd_sum]

/-- For a weight `ψ` smooth on `Ω`, the coefficients `weakDbarChartCoeff b p b' ψ j` are smooth on
the part of the target of the chart at `p` that the inverse chart maps into `Ω`. -/
theorem contDiffOn_weakDbarChartCoeff {Ω : Set M} {ψ : M → ℝ}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (j : Fin 2 × ι) :
    ContDiffOn ℝ ∞ (weakDbarChartCoeff b p b' ψ j)
      ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) := by
  simp only [funext (weakDbarChartCoeff_def b p b' ψ j)]
  exact (ContDiffOn.sum fun k _ ↦ (contDiffOn_const.mul
    (contDiffOn_weakDbarAdjointCoordCoeff b p b' hψ j.2 k)).smul contDiffOn_const).add
      contDiffOn_const

/-- The zeroth-order coefficient of the chart system: the sum over the directions `w j` of the
derivatives `∂_{w j} a j` of the first-order coefficients `a = weakDbarChartCoeff b p b' ψ`. -/
def weakDbarChartZeroCoeff (ψ : M → ℝ) (z : E) : (ι → ℂ) →L[ℝ] ℂ × (ι → ι → ℂ) :=
  ∑ j, fderiv ℝ (weakDbarChartCoeff b p b' ψ j) z (weakDbarChartDir b j)

/-- The definition of `weakDbarChartZeroCoeff`. -/
theorem weakDbarChartZeroCoeff_def (ψ : M → ℝ) (z : E) :
    weakDbarChartZeroCoeff b p b' ψ z =
      ∑ j, fderiv ℝ (weakDbarChartCoeff b p b' ψ j) z (weakDbarChartDir b j) :=
  (rfl)

/-- For a weight `ψ` smooth on an open set `Ω`, the zeroth-order coefficient
`weakDbarChartZeroCoeff b p b' ψ` is continuous on the part of the target of the chart at `p`
that the inverse chart maps into `Ω`. -/
theorem continuousOn_weakDbarChartZeroCoeff {Ω : Set M} {ψ : M → ℝ}
    (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) :
    ContinuousOn (weakDbarChartZeroCoeff b p b' ψ)
      ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) := by
  simp only [funext (weakDbarChartZeroCoeff_def b p b' ψ)]
  exact continuousOn_finsetSum _ fun j _ ↦
    ((contDiffOn_weakDbarChartCoeff b p b' hψ j).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target_inter_preimage hΩ p) (by simp)).clm_apply continuousOn_const

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set M} {ψ₁ ψ₂ ψ₃ : M → ℝ}

/-- **The adjoint of the weak `∂̄` and the weak `∂̄` on `(0,1)`-forms as one first-order system
in a chart.** Let `Ω` be open, `ψ₁`, `ψ₃` weights continuous on `Ω` and `ψ₂` a weight smooth on
`Ω`, and let `F` be a square-integrable `(0,1)`-form of weight `ψ₂` in the domain of the Hilbert
adjoint `T†` of `T = weakDbar E Ω ψ₁ ψ₂` and in the domain of `S = weakDbarOne E Ω ψ₂ ψ₃`. Let
`φ` be the extended chart at `p`, `U = unitaryCoframeDomain E p`, `b` a complex basis and `b'` a
real basis of `E`, `κ` the Riemannian Jacobian of `φ.symm` for `b'`, and `G = coordFrameReading
b p F'` the readings of (a representative `F'` of) `F` on the coordinate vectors. Then for every
smooth `ψ : E → ℝ` with compact support inside `φ '' (U ∩ Ω)`, with the directions
`w = weakDbarChartDir b` and the coefficients `a = weakDbarChartCoeff b p b' ψ₂` and
`b₀ = weakDbarChartZeroCoeff b p b' ψ₂`, for the Haar measure of `b'`,
`-∑ j, ∫ (∂_{w j} ψ • a j G + ψ • (∂_{w j} a j) G) + ∫ ψ • b₀ G = ∫ ψ • H`,
where `H z` is the pair of `κ z (T† F)(φ.symm z) e^{-ψ₁ (φ.symm z)}` and of the readings
`(i, l) ↦ (S F)(b i, b l)` at `z` of (a representative of) `S F` in the chart. -/
theorem neg_sum_integral_add_integral_weakDbarChartZeroCoeff_eq (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω)
    (hψ₃ : ContinuousOn ψ₃ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (hFS : F ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    -∑ j, ∫ z, (fderiv ℝ ψ z (weakDbarChartDir b j) •
          weakDbarChartCoeff b p b' ψ₂ j z (coordFrameReading b p
            (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
              (F.val x)) z) +
        ψ z • fderiv ℝ (weakDbarChartCoeff b p b' ψ₂ j) z (weakDbarChartDir b j)
          (coordFrameReading b p
            (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
              (F.val x)) z)) ∂b'.addHaar +
      ∫ z, ψ z • weakDbarChartZeroCoeff b p b' ψ₂ z (coordFrameReading b p
          (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
            (F.val x)) z) ∂b'.addHaar =
    ∫ z, ψ z • ((riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
          (((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
              Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
                ((extChartAt 𝓘(ℝ, E) p).symm z) : ℂ) *
            Real.exp (-ψ₁ ((extChartAt 𝓘(ℝ, E) p).symm z)))),
        (fun i l ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
          (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
            ((weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val x)) z ![b i, b l] : ι → ι → ℂ)) ∂b'.addHaar := by
  set G := coordFrameReading b p
    (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x)) with hGdef
  set S' := (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω
  have hS'o : IsOpen S' := isOpen_extChartAt_target_inter_preimage hΩ p
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  have hmaps := mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (E := E) p Ω
  have hKS' : tsupport ψ ⊆ S' := fun z hz ↦ ⟨hDt (hψU hz), (hmaps (hψU hz)).2⟩
  have hψ₂c := hψ₂.continuousOn
  -- Local integrability on `S'` of the readings, for the Haar measure of `b'`.
  have hG : LocallyIntegrableOn G S' b'.addHaar := by
    refine LocallyIntegrableOn.of_isAddHaarMeasure (μ := (Module.finBasis ℝ E).addHaar) _ ?_
    rw [locallyIntegrableOn_iff hS'o.isLocallyClosed]
    exact fun K hKS hK ↦ Integrable.of_eval fun k ↦
      (ComplexL2Form.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ₂c F.val p
        ![b k]).integrableOn_compact_subset hKS hK
  have hψ₂m := hψ₂c.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  have hψ₃m := hψ₃.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  -- The complex test function `θ = ψ` and its conjugate Wirtinger derivatives.
  set θ : E → ℂ := fun z ↦ (ψ z : ℂ) with hθdef
  have hθ : ContDiff ℝ ∞ θ := ofRealCLM.contDiff.comp hψ
  have hθc : HasCompactSupport θ := hψc.comp_left ofReal_zero
  have hθK : tsupport θ ⊆ tsupport ψ := tsupport_comp_subset ofReal_zero ψ
  have hcw (z v : E) : conjWirtingerDeriv θ z v =
      (2 : ℂ)⁻¹ * ∑ s : Fin 2, I ^ (s : ℕ) * (fderiv ℝ ψ z (I ^ (s : ℕ) • v) : ℂ) := by
    have hd := hψ.differentiable (by simp) z
    rw [hθdef, conjWirtingerDeriv_ofReal_comp_apply_eq_lineDeriv hd, hd.lineDeriv_eq_fderiv,
      hd.lineDeriv_eq_fderiv]
    simp [Fin.sum_univ_two]
  -- Local integrability of the right side, and continuity of the coefficients on `S'`.
  have hu := (locallyIntegrableOn_comp_extChartAt_symm_of_memLp one_le_two
    (Lp.memLp ((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
      Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)))) hΩ hψ₁ p).of_isAddHaarMeasure
    b'.addHaar
  have hh (i l : ι) := (ComplexL2Form.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ₃
    (weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val p ![b i, b l]).of_isAddHaarMeasure b'.addHaar
  have ha (j : Fin 2 × ι) : ContinuousOn (weakDbarChartCoeff b p b' ψ₂ j) S' :=
    (contDiffOn_weakDbarChartCoeff b p b' hψ₂ j).continuousOn
  have hda (j : Fin 2 × ι) : ContinuousOn
      (fun z ↦ fderiv ℝ (weakDbarChartCoeff b p b' ψ₂ j) z (weakDbarChartDir b j)) S' :=
    ((contDiffOn_weakDbarChartCoeff b p b' hψ₂ j).continuousOn_fderiv_of_isOpen hS'o
      (by simp)).clm_apply continuousOn_const
  have hdψ (v : E) : Continuous (fun z ↦ fderiv ℝ ψ z v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψK (v : E) : tsupport (fun z ↦ fderiv ℝ ψ z v) ⊆ S' :=
    (tsupport_fderiv_apply_subset ℝ v).trans hKS'
  -- Integrability of each term.
  have hX (j : Fin 2 × ι) : Integrable (fun z ↦ fderiv ℝ ψ z (weakDbarChartDir b j) •
      weakDbarChartCoeff b p b' ψ₂ j z (G z)) b'.addHaar :=
    hG.integrable_smul_clm_apply_of_hasCompactSupport (hdψ _).continuousOn
      (hψc.fderiv_apply (𝕜 := ℝ) _) (hdψK _) ((ha j).mono (hdψK _))
  have hY (j : Fin 2 × ι) : Integrable (fun z ↦ ψ z •
      fderiv ℝ (weakDbarChartCoeff b p b' ψ₂ j) z (weakDbarChartDir b j) (G z)) b'.addHaar :=
    hG.integrable_smul_clm_apply_of_hasCompactSupport hψ.continuous.continuousOn hψc hKS'
      ((hda j).mono hKS')
  have hκ : ContinuousOn (fun z ↦ riemannianJacobian (I := 𝓘(ℝ, E)) b'
      (extChartAt 𝓘(ℝ, E) p).symm z * Real.exp (-ψ₁ ((extChartAt 𝓘(ℝ, E) p).symm z))) S' :=
    ((contDiffOn_riemannianJacobian_extChartAt_symm (I := 𝓘(ℝ, E)) (M := M) (m := ∞) (n := ∞)
      b' p (by simp)).continuousOn.mono inter_subset_left).mul
        (Real.continuous_exp.comp_continuousOn
          (hψ₁.comp ((continuousOn_extChartAt_symm p).mono inter_subset_left)
            fun _ hz ↦ hz.2).neg)
  set H : E → ℂ × (ι → ι → ℂ) := fun z ↦ ((riemannianJacobian (I := 𝓘(ℝ, E)) b'
      (extChartAt 𝓘(ℝ, E) p).symm z •
        (((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
            Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
              ((extChartAt 𝓘(ℝ, E) p).symm z) : ℂ) *
          Real.exp (-ψ₁ ((extChartAt 𝓘(ℝ, E) p).symm z)))),
      (fun i l ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
        (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
          ((weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val x)) z ![b i, b l] : ι → ι → ℂ)) with hHdef
  have hH : Integrable (fun z ↦ ψ z • H z) b'.addHaar := by
    refine Integrable.prodMk ?_ (Integrable.of_eval fun i ↦ Integrable.of_eval fun l ↦ ?_)
    · refine (hu.integrable_smul_clm_apply_of_hasCompactSupport
        (A := fun z ↦ ((riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z *
          Real.exp (-ψ₁ ((extChartAt 𝓘(ℝ, E) p).symm z)) : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ)
        hψ.continuous.continuousOn hψc hKS'
        ((ofRealCLM.continuous.comp_continuousOn (hκ.mono hKS')).smul continuousOn_const)).congr
        (ae_of_all _ fun z ↦ ?_)
      simp only [hHdef, smul_apply, ContinuousLinearMap.id_apply,
        Complex.real_smul, smul_eq_mul]
      push_cast
      ring
    · exact (hh i l).integrable_smul_clm_apply_of_hasCompactSupport
        (A := fun _ ↦ ContinuousLinearMap.id ℝ ℂ) hψ.continuous.continuousOn hψc hKS'
        continuousOn_const
  -- `set` does not fold the right side, whose type it elaborated differently; fold it by hand.
  change _ = ∫ z, ψ z • H z ∂b'.addHaar
  -- The terms with the derivatives of the coefficients cancel the zeroth-order term.
  rw [Finset.sum_congr rfl fun j _ ↦ integral_add (hX j) (hY j), Finset.sum_add_distrib,
    ← integral_finsetSum _ fun j _ ↦ hX j, ← integral_finsetSum _ fun j _ ↦ hY j]
  have hYZ : ∫ z, ∑ j, ψ z • fderiv ℝ (weakDbarChartCoeff b p b' ψ₂ j) z (weakDbarChartDir b j)
      (G z) ∂b'.addHaar = ∫ z, ψ z • weakDbarChartZeroCoeff b p b' ψ₂ z (G z) ∂b'.addHaar :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      simp [weakDbarChartZeroCoeff_def, Finset.smul_sum])
  rw [hYZ, neg_add, neg_add_cancel_right]
  have hXs := integrable_finsetSum Finset.univ fun j _ ↦ hX j
  refine Prod.ext ?_ (funext fun i ↦ funext fun l ↦ ?_)
  · -- The first component is the identity of `Dbar/AdjointCoordFrame.lean` for `θ = ψ`.
    have h1 :=
      setIntegral_sum_conj_conjWirtingerDeriv_mul_weakDbarAdjointCoordCoeff_eq_adjoint_weakDbar
        b p b' hΩ hψ₁ hψ₂c hF hθ (hθK.trans hψU)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero] at h1
    · rw [Prod.fst_neg, fst_integral hXs, fst_integral hH, ← integral_neg]
      convert h1 using 1
      · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        beta_reduce
        rw [Prod.fst_sum]
        simp only [Prod.smul_fst, weakDbarChartCoeff_apply, hcw,
          weakDbarChartDir_def, Fintype.sum_prod_type, Fin.sum_univ_two, hGdef,
          coordFrameReading_apply, map_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, map_add, map_mul,
          map_one, conj_I, conj_ofReal, map_inv₀, map_ofNat, Complex.real_smul]
        ring
      · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [hHdef, hθdef, Prod.smul_fst, conj_ofReal, Complex.real_smul]
        ring
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hθK.trans hψU h), map_zero]
      simp
    · intro z hz
      simp [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hz (hθK.trans hψU h)]
  · -- The second component is the weak equation `∂̄F = S F` on the pair `(b i, b l)`.
    have h2 := (hasWeakDbarOneOn_def.1 ((mem_graph_weakDbarOne_iff hΩ hψ₂m hψ₃m).1
      ((weakDbarOne E Ω ψ₂ ψ₃).mem_graph ⟨F, hFS⟩)) p (b i) (b l)).2.2 θ hθ hθc (hθK.trans hKS')
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero] at h2
    · have hX2 := hXs.snd
      rw [Prod.snd_neg, Pi.neg_apply, Pi.neg_apply, snd_integral hXs, snd_integral hH,
        eval_integral hX2.eval i, eval_integral (hX2.eval i).eval l, eval_integral hH.snd.eval i,
        eval_integral (hH.snd.eval i).eval l,
        Measure.isAddLeftInvariant_eq_smul b'.addHaar (Module.finBasis ℝ E).addHaar,
        integral_smul_nnreal_measure, integral_smul_nnreal_measure, ← smul_neg]
      congr 1
      convert congrArg Neg.neg h2 using 1
      · congr 1
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        beta_reduce
        rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_apply]
        simp only [Prod.smul_snd, Pi.smul_apply,
          weakDbarChartCoeff_apply, hcw, weakDbarChartDir_def, Fintype.sum_prod_type,
          Fin.sum_univ_two, hGdef, coordFrameReading_apply]
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, mul_sub, smul_sub,
          mul_ite, mul_zero, smul_ite, smul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.real_smul]
        ring
      · rw [neg_neg]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [hHdef, hθdef, Prod.smul_snd, Pi.smul_apply, Complex.real_smul]
        ring
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hθK.trans hKS' h), mul_zero]
    · intro z hz
      simp [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hz (hθK.trans hKS' h)]

end SymplecticGeometry

end
