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
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts

/-!
# The adjoint of the weak `∂̄` and the weak `∂̄` on `(0,1)`-forms as one first-order system

Let `M` be a complex manifold with a smooth Riemannian metric and its volume, `Ω ⊆ M` open,
`ψ₁`, `ψ₂`, `ψ₃` weights, `T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂` and
`S = SymplecticGeometry.weakDbarOne E Ω ψ₂ ψ₃`. For `F` in the domains of the Hilbert adjoint
`T†` and of `S`, this file writes the two equations `T† F = u` and `S F = h` in the chart
`φ = extChartAt 𝓘(ℝ, E) p` as one real first-order system in the sense of distributions, for the
vector `G z = (Gₖ z)ₖ` of the readings `Gₖ z` of `F` on the coordinate vectors `b k` of a complex
basis `b` of `E` (`SymplecticGeometry.coordFrameReading`, from `Dbar/AdjointCoordFrame.lean`).

The real directions are the vectors `w (s, m) = c s • b m` of the real basis
`Complex.basisOneI.smulTower b`, where `c = Complex.basisOneI`, so `c 0 = 1` and `c 1 = I`. For a
real test function `ψ` the conjugate Wirtinger derivative in the direction `b m` is
`∂̄_{b m} ψ = ½ ∑ s, c s ∂_{w (s, m)} ψ`. The coefficients `a (s, m) z` are real-linear maps from
`ι → ℂ` to `ℂ × (ι → ι → ℂ)`: their first component is `-½ conj (c s) ∑ k, A m k z Gₖ`, with the
coefficients `A = weakDbarAdjointCoordCoeff b p b' ψ₂` of the adjoint in the coordinate frame
(`Dbar/AdjointCoordFrame.lean`), and their second component, at `(i, l)`, is the constant
`½ c s (δ_{m i} G_l - δ_{m l} G_i)`, the coefficient of the weak equation `HasWeakDbarOneOn` on
the pair `(b i, b l)`. The zeroth-order coefficient `b₀ = ∑ⱼ ∂_{wⱼ} aⱼ` absorbs the derivatives of
the coefficients that the general weak form
`-∑ⱼ ∫ (∂_{wⱼ} ψ • aⱼ G + ψ • (∂_{wⱼ} aⱼ) G) + ∫ ψ • b₀ G = ∫ ψ • H` contains. The right side
`H` (`SymplecticGeometry.weakDbarChartRhs`) has first component
`κ (T† F ∘ φ.symm) e^{-ψ₁ ∘ φ.symm}`, `κ` the Riemannian Jacobian of `φ.symm`, and second
component the readings `(S F)(b i, b l)` of `S F` in the chart
(`SymplecticGeometry.coordFrameReading₂`). The weak identity has the form of the hypothesis of
Friedrichs' lemma on an open set,
`SymplecticGeometry.exists_subset_tendsto_eLpNorm_sum_apply_fderiv_convolution_sub`
(`Analysis/Sobolev/Mollification/Local.lean`).

## Main definitions

* `SymplecticGeometry.coordFrameReading₂ b p h`: the readings of a `2`-form `h` on the pairs
  `(b i, b l)` of coordinate vectors in the chart at `p`, as `coordFrameReading` reads a `1`-form.
* `SymplecticGeometry.weakDbarChartCoeff b p b' ψ`: the first-order coefficients `a`.
* `SymplecticGeometry.weakDbarChartZeroCoeff b p b' ψ`: the zeroth-order coefficient `b₀`.
* `SymplecticGeometry.weakDbarChartRhs b p b' ψ u h`: the right side `H`.

## Main results

* `SymplecticGeometry.contDiffOn_weakDbarChartCoeff`,
  `SymplecticGeometry.continuousOn_weakDbarChartZeroCoeff`: for a weight smooth on `Ω`, the
  coefficients `a` are smooth, and `b₀` is continuous, on the chart image of `Ω`.
* `SymplecticGeometry.continuousOn_sum_weakDbarChartCoeff_add`: for a `C¹` vector `G`, the left side
  `∑ j, a j (∂_{w j} G) + b₀ G` of the system is continuous on the chart image of `Ω`.
* `SymplecticGeometry.neg_integral_sum_fderiv_smul_weakDbarChartCoeff_eq_integral_smul`: for a
  `C¹` vector `G`, integration by parts in each direction `w j` turns
  `-∫ ∑ j, ∂_{w j} g • a j G` into `∫ g • (∑ j, a j (∂_{w j} G) + b₀ G)`.
* `SymplecticGeometry.snd_sum_weakDbarChartCoeff_add_eq_coordFrameReading₂_delBar`:
  for a smooth `1`-form `f`, the second component of the system applied to its readings
  `G = coordFrameReading b p f`, `(∑ j, a j (∂_{w j} G) + b₀ G).2`, is pointwise the matrix of
  readings of `∂̄ f` on pairs of coordinate vectors; `b₀` contributes nothing to it
  (`SymplecticGeometry.snd_weakDbarChartZeroCoeff_apply`).
* `SymplecticGeometry.locallyIntegrableOn_coordFrameReading`,
  `SymplecticGeometry.locallyIntegrableOn_coordFrameReading₂`,
  `SymplecticGeometry.integrable_smul_weakDbarChartRhs`: the readings of square-integrable forms
  are locally integrable on the chart image of `Ω`, and so is `H` against a test function.
* `SymplecticGeometry.neg_integral_sum_fderiv_smul_fst_weakDbarChartCoeff_eq`,
  `SymplecticGeometry.HasWeakDbarOneOn.neg_integral_sum_fderiv_smul_snd_weakDbarChartCoeff_eq`:
  the two components of the system, for a real test function.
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

/-- The readings of a `2`-form `h` in the chart `φ = extChartAt 𝓘(ℝ, E) p` on pairs of coordinate
vectors: at `z`, the matrix whose entry `(i, l)` is the pullback of `h` by `φ.symm` at `z`
evaluated on the pair `(b i, b l)`. -/
def coordFrameReading₂ (h : RoughForm 𝓘(ℝ, E) M ℂ 2) (z : E) : ι → ι → ℂ := fun i l ↦
  mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) h z ![b i, b l]

/-- The entry `(i, l)` of `coordFrameReading₂ b p h z` is the reading of `h` on `(b i, b l)`. -/
@[simp]
theorem coordFrameReading₂_apply (h : RoughForm 𝓘(ℝ, E) M ℂ 2) (z : E) (i l : ι) :
    coordFrameReading₂ b p h z i l =
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) h z
        ![b i, b l] :=
  (rfl)

section Rhs

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [Fintype ι'] [DecidableEq ι']
  (b' : Module.Basis ι' ℝ E)

/-- The right side of the chart system of the adjoint of the weak `∂̄` and of the weak `∂̄` on
`(0,1)`-forms, for a function `u` (in the system, `T† F`), a weight `ψ` and a `2`-form `h` (in the
system, `S F`): at `z`, the pair of `κ z u (φ.symm z) e^{-ψ (φ.symm z)}`, with `κ` the Riemannian
Jacobian of the inverse chart `φ.symm` for the real basis `b'`, and of the readings
`coordFrameReading₂ b p h z` of `h` on pairs of coordinate vectors. -/
def weakDbarChartRhs (ψ : M → ℝ) (u : M → ℂ) (h : RoughForm 𝓘(ℝ, E) M ℂ 2) (z : E) :
    ℂ × (ι → ι → ℂ) :=
  (riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
      (u ((extChartAt 𝓘(ℝ, E) p).symm z) * Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z))),
    coordFrameReading₂ b p h z)

/-- The definition of `weakDbarChartRhs`. -/
theorem weakDbarChartRhs_def (ψ : M → ℝ) (u : M → ℂ) (h : RoughForm 𝓘(ℝ, E) M ℂ 2) (z : E) :
    weakDbarChartRhs b p b' ψ u h z =
      (riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
          (u ((extChartAt 𝓘(ℝ, E) p).symm z) * Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z))),
        coordFrameReading₂ b p h z) :=
  (rfl)

/-- The first component of `weakDbarChartRhs b p b' ψ u h z` is
`κ z u (φ.symm z) e^{-ψ (φ.symm z)}`. -/
@[simp]
theorem fst_weakDbarChartRhs (ψ : M → ℝ) (u : M → ℂ) (h : RoughForm 𝓘(ℝ, E) M ℂ 2) (z : E) :
    (weakDbarChartRhs b p b' ψ u h z).1 =
      riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
        (u ((extChartAt 𝓘(ℝ, E) p).symm z) * Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z))) :=
  (rfl)

/-- The second component of `weakDbarChartRhs b p b' ψ u h z` is the matrix of readings of `h` on
pairs of coordinate vectors. -/
@[simp]
theorem snd_weakDbarChartRhs (ψ : M → ℝ) (u : M → ℂ) (h : RoughForm 𝓘(ℝ, E) M ℂ 2) (z : E) :
    (weakDbarChartRhs b p b' ψ u h z).2 = coordFrameReading₂ b p h z :=
  (rfl)

end Rhs

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/AdjointDomain.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable [Fintype ι'] [DecidableEq ι'] (b' : Module.Basis ι' ℝ E)
  [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

/-- The first-order coefficients of the chart system of the adjoint of the weak `∂̄` and of the
weak `∂̄` on `(0,1)`-forms: for `j = (s, m)` and `c = Complex.basisOneI s` (so `c = 1` for `s = 0`
and `c = I` for `s = 1`), the real-linear map that sends `g : ι → ℂ` to the pair whose first
component is `-½ conj c ∑ k, A m k z * g k`, for `A = weakDbarAdjointCoordCoeff b p b' ψ`, and
whose second component at `(i, l)` is `½ c (δ_{m i} g l - δ_{m l} g i)`
(`SymplecticGeometry.weakDbarChartCoeff_apply`). -/
def weakDbarChartCoeff (ψ : M → ℝ) (j : Fin 2 × ι) (z : E) :
    (ι → ℂ) →L[ℝ] ℂ × (ι → ι → ℂ) :=
  ∑ k, (-(2 : ℂ)⁻¹ * conj (Complex.basisOneI j.1) * weakDbarAdjointCoordCoeff b p b' ψ j.2 k z) •
      (ContinuousLinearMap.inl ℝ ℂ (ι → ι → ℂ)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) k) +
    ((2 : ℂ)⁻¹ * Complex.basisOneI j.1) • (ContinuousLinearMap.inr ℝ ℂ (ι → ι → ℂ)).comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun l ↦
        (if j.2 = i then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) l else 0) -
          if j.2 = l then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i else 0)

/-- The definition of `weakDbarChartCoeff`. -/
theorem weakDbarChartCoeff_def (ψ : M → ℝ) (j : Fin 2 × ι) (z : E) :
    weakDbarChartCoeff b p b' ψ j z =
      ∑ k, (-(2 : ℂ)⁻¹ * conj (Complex.basisOneI j.1) *
            weakDbarAdjointCoordCoeff b p b' ψ j.2 k z) •
          (ContinuousLinearMap.inl ℝ ℂ (ι → ι → ℂ)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) k) +
        ((2 : ℂ)⁻¹ * Complex.basisOneI j.1) • (ContinuousLinearMap.inr ℝ ℂ (ι → ι → ℂ)).comp
          (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun l ↦
            (if j.2 = i then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) l else 0) -
              if j.2 = l then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i else 0) :=
  (rfl)

/-- The value of `weakDbarChartCoeff b p b' ψ (s, m) z` on `g : ι → ℂ`: for
`c = Complex.basisOneI s`, its first component is `-½ conj c ∑ k, A m k z * g k`, for
`A = weakDbarAdjointCoordCoeff b p b' ψ`, and its second component at `(i, l)` is
`½ c (δ_{m i} g l - δ_{m l} g i)`. -/
@[simp]
theorem weakDbarChartCoeff_apply (ψ : M → ℝ) (j : Fin 2 × ι) (z : E) (g : ι → ℂ) :
    weakDbarChartCoeff b p b' ψ j z g =
      (-(2 : ℂ)⁻¹ * conj (Complex.basisOneI j.1) *
          ∑ k, weakDbarAdjointCoordCoeff b p b' ψ j.2 k z * g k,
        fun i l ↦ (2 : ℂ)⁻¹ * Complex.basisOneI j.1 *
          ((if j.2 = i then g l else 0) - if j.2 = l then g i else 0)) := by
  ext
  · simp [weakDbarChartCoeff_def, Finset.mul_sum, mul_assoc, Prod.fst_sum, -coe_basisOneI]
  · simp only [weakDbarChartCoeff_def]
    split_ifs <;> simp_all [Prod.snd_sum, -coe_basisOneI]

/-- The second component of `∑ j, weakDbarChartCoeff b p b' ψ j z (v j)` at `(i, l)`, for
`v : Fin 2 × ι → ι → ℂ`: it is `½ (v (0, i) l + I v (1, i) l) - ½ (v (0, l) i + I v (1, l) i)`. -/
theorem snd_sum_weakDbarChartCoeff_apply (ψ : M → ℝ) (z : E) (v : Fin 2 × ι → ι → ℂ) (i l : ι) :
    (∑ j, weakDbarChartCoeff b p b' ψ j z (v j)).2 i l =
      2⁻¹ * (v (0, i) l + I * v (1, i) l) - 2⁻¹ * (v (0, l) i + I * v (1, l) i) := by
  simp only [Prod.snd_add, Pi.add_apply, Prod.snd_sum, Finset.sum_apply, weakDbarChartCoeff_apply,
    coe_basisOneI, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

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

/-- The zeroth-order coefficient of the chart system: the sum over the real directions
`w j = Complex.basisOneI.smulTower b j` (the vectors `b m` and `I • b m`) of the derivatives
`∂_{w j} a j` of the first-order coefficients `a = weakDbarChartCoeff b p b' ψ`. -/
def weakDbarChartZeroCoeff (ψ : M → ℝ) (z : E) : (ι → ℂ) →L[ℝ] ℂ × (ι → ι → ℂ) :=
  ∑ j, fderiv ℝ (weakDbarChartCoeff b p b' ψ j) z (Complex.basisOneI.smulTower b j)

/-- The definition of `weakDbarChartZeroCoeff`. -/
theorem weakDbarChartZeroCoeff_def (ψ : M → ℝ) (z : E) :
    weakDbarChartZeroCoeff b p b' ψ z =
      ∑ j, fderiv ℝ (weakDbarChartCoeff b p b' ψ j) z (Complex.basisOneI.smulTower b j) :=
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

/-- For a weight `ψ` smooth on an open set `Ω` and a `C¹` map `G : E → ι → ℂ` on the part
`S'` of the target of the chart at `p` that the inverse chart maps into `Ω`, the left side
`∑ j, a j (∂_{w j} G) + b₀ G` of the chart system, for `w = Complex.basisOneI.smulTower b`,
`a = weakDbarChartCoeff b p b' ψ` and `b₀ = weakDbarChartZeroCoeff b p b' ψ`, is continuous on
`S'`. -/
theorem continuousOn_sum_weakDbarChartCoeff_add {Ω : Set M} {ψ : M → ℝ} (hΩ : IsOpen Ω)
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {G : E → ι → ℂ}
    (hG : ContDiffOn ℝ 1 G
      ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)) :
    ContinuousOn (fun y ↦ ∑ j, weakDbarChartCoeff b p b' ψ j y
        (fderiv ℝ G y (Complex.basisOneI.smulTower b j)) + weakDbarChartZeroCoeff b p b' ψ y (G y))
      ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :=
  (continuousOn_finsetSum _ fun j _ ↦
    (contDiffOn_weakDbarChartCoeff b p b' hψ j).continuousOn.clm_apply
      ((hG.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target_inter_preimage hΩ p)
        le_rfl).clm_apply continuousOn_const)).add
    ((continuousOn_weakDbarChartZeroCoeff b p b' hΩ hψ).clm_apply hG.continuousOn)

/-- The second component of the zeroth-order coefficient `weakDbarChartZeroCoeff b p b' ψ z`
vanishes: the second components of the first-order coefficients `weakDbarChartCoeff b p b' ψ j`
do not depend on the point, so the second components of their derivatives vanish. -/
@[simp]
theorem snd_weakDbarChartZeroCoeff_apply (ψ : M → ℝ) (z : E) (g : ι → ℂ) :
    (weakDbarChartZeroCoeff b p b' ψ z g).2 = 0 := by
  let S := ContinuousLinearMap.compL ℝ (ι → ℂ) (ℂ × (ι → ι → ℂ)) (ι → ι → ℂ)
    (ContinuousLinearMap.snd ℝ ℂ (ι → ι → ℂ))
  have hS (j : Fin 2 × ι) (v : E) : S (fderiv ℝ (weakDbarChartCoeff b p b' ψ j) z v) = 0 := by
    by_cases hd : DifferentiableAt ℝ (weakDbarChartCoeff b p b' ψ j) z
    · have hc : S ∘ weakDbarChartCoeff b p b' ψ j =
          fun _ ↦ S (weakDbarChartCoeff b p b' ψ j z) := by
        ext y g i l
        simp [S]
      have := (S.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
      rw [hc, fderiv_const_apply] at this
      rw [← ContinuousLinearMap.comp_apply, ← this, zero_apply]
    · simp [fderiv_zero_of_not_differentiableAt hd]
  simp only [weakDbarChartZeroCoeff_def, FunLike.coe_sum, Finset.sum_apply, Prod.snd_sum]
  exact Finset.sum_eq_zero fun j _ ↦ congrArg (· g) (hS j _)

/-- **`∂̄` of a smooth `1`-form in the coordinate frame.** Let `f` be a smooth `1`-form on the
complex manifold `M`, `G = coordFrameReading b p f` its readings on the coordinate vectors `b k`
in the chart `φ = extChartAt 𝓘(ℝ, E) p`, and `w = Complex.basisOneI.smulTower b` the real
directions. At every point `z` of the chart target, the second component of the chart system
applied to `G`, `∑ j, a j z (∂_{w j} G z) + b₀ z (G z)` with `a = weakDbarChartCoeff b p b' ψ` and
`b₀ = weakDbarChartZeroCoeff b p b' ψ`, is the matrix `coordFrameReading₂ b p (∂̄ f) z` of
readings of `∂̄ f` on pairs of coordinate vectors, for every weight `ψ`. -/
theorem snd_sum_weakDbarChartCoeff_add_eq_coordFrameReading₂_delBar
    (ψ : M → ℝ) (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    (∑ j, weakDbarChartCoeff b p b' ψ j z
          (fderiv ℝ (coordFrameReading b p f.val) z (Complex.basisOneI.smulTower b j)) +
        weakDbarChartZeroCoeff b p b' ψ z (coordFrameReading b p f.val z)).2 =
      coordFrameReading₂ b p
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val z := by
  set G := coordFrameReading b p f.val
  -- The reading of `f` on a constant vector `b k` is the entry `k` of `G`.
  have hGk (k : ι) : (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
      (range 𝓘(ℝ, E)) f.val (F := ℂ) (k := 1) y ![b k]) = fun y ↦ G y k :=
    funext fun y ↦ (coordFrameReading_apply b p f.val y k).symm
  have hG : DifferentiableAt ℝ G z :=
    ((contDiffOn_coordFrameReading b p f).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  ext i l
  rw [Prod.snd_add, snd_weakDbarChartZeroCoeff_apply, add_zero, coordFrameReading₂_apply,
    SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair f p hz, hGk, hGk,
    snd_sum_weakDbarChartCoeff_apply]
  simp [conjWirtingerDeriv_apply, fderiv_apply hG, Module.Basis.smulTower_apply]

variable [MeasurableSpace E] [BorelSpace E] {Ω : Set M} {ψ₁ ψ₂ ψ₃ : M → ℝ}

/-- **Integration by parts in the chart system.** Let `Ω` be open, `ψ` a weight smooth on `Ω`,
and `G : E → ι → ℂ` a `C¹` map on the part `S'` of the target of the chart `φ` at `p` that
`φ.symm` maps into `Ω`. Write `w = Complex.basisOneI.smulTower b`,
`a = weakDbarChartCoeff b p b' ψ` and `b₀ = weakDbarChartZeroCoeff b p b' ψ`. Then for every
`C¹` real `g` with compact support in `S'`, for the Haar measure of `b'`,
`-∫ ∑ j, ∂_{w j} g • a j G = ∫ g • (∑ j, a j (∂_{w j} G) + b₀ G)`. -/
theorem neg_integral_sum_fderiv_smul_weakDbarChartCoeff_eq_integral_smul {ψ : M → ℝ}
    (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {G : E → ι → ℂ}
    (hG : ContDiffOn ℝ 1 G
      ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hgS : tsupport g ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :
    -∫ y, ∑ j, fderiv ℝ g y (Complex.basisOneI.smulTower b j) •
        weakDbarChartCoeff b p b' ψ j y (G y) ∂b'.addHaar =
      ∫ y, g y • (∑ j, weakDbarChartCoeff b p b' ψ j y
          (fderiv ℝ G y (Complex.basisOneI.smulTower b j)) +
        weakDbarChartZeroCoeff b p b' ψ y (G y)) ∂b'.addHaar := by
  set S' := (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω
  set w := Complex.basisOneI.smulTower b with hwdef
  have hS'o : IsOpen S' := isOpen_extChartAt_target_inter_preimage hΩ p
  have hS'm : MeasurableSet S' := hS'o.measurableSet
  have ha (j : Fin 2 × ι) := contDiffOn_weakDbarChartCoeff b p b' hψ j
  have hk (j : Fin 2 × ι) : ContDiffOn ℝ 1 (fun y ↦ weakDbarChartCoeff b p b' ψ j y (G y)) S' :=
    ((ha j).of_le (by simp)).clm_apply hG
  have hk' (j : Fin 2 × ι) : ContinuousOn
      (fun y ↦ fderiv ℝ (fun y ↦ weakDbarChartCoeff b p b' ψ j y (G y)) y (w j)) S' :=
    ((hk j).continuousOn_fderiv_of_isOpen hS'o le_rfl).clm_apply continuousOn_const
  -- On `S'`, the derivative of `a j y (G y)` along `w j` is `a j (∂_{w j} G) + (∂_{w j} a j) G`.
  have hderiv (j : Fin 2 × ι) {y : E} (hy : y ∈ S') :
      fderiv ℝ (fun y ↦ weakDbarChartCoeff b p b' ψ j y (G y)) y (w j) =
        weakDbarChartCoeff b p b' ψ j y (fderiv ℝ G y (w j)) +
          fderiv ℝ (weakDbarChartCoeff b p b' ψ j) y (w j) (G y) := by
    have hn : S' ∈ 𝓝 y := hS'o.mem_nhds hy
    rw [fderiv_clm_apply (((ha j).contDiffAt hn).differentiableAt (by simp))
      ((hG.contDiffAt hn).differentiableAt one_ne_zero)]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
  have hint (j : Fin 2 × ι) : Integrable (fun y ↦ fderiv ℝ g y (w j) •
      weakDbarChartCoeff b p b' ψ j y (G y)) b'.addHaar :=
    ((hk j).continuousOn.locallyIntegrableOn hS'm).integrable_smul_left_of_hasCompactSupport
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      (hgc.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans hgS)
  have hint' (j : Fin 2 × ι) : Integrable (fun y ↦ g y •
      fderiv ℝ (fun y ↦ weakDbarChartCoeff b p b' ψ j y (G y)) y (w j)) b'.addHaar :=
    ((hk' j).locallyIntegrableOn hS'm).integrable_smul_left_of_hasCompactSupport
      hg.continuous.continuousOn hgc hgS
  -- Integration by parts in each direction `w j`.
  rw [integral_finsetSum _ fun j _ ↦ hint j, ← Finset.sum_neg_distrib,
    Finset.sum_congr rfl fun j _ ↦ neg_eq_iff_eq_neg.2
      ((hasWeakFDerivOn_iff.1 ((hk j).hasWeakFDerivOn_fderiv
        (μ := b'.addHaar) (Ω := ⟨S', hS'o⟩)) (w j)).integral_fderiv_smul_eq_neg_integral_smul
          hg hgc hgS),
    ← integral_finsetSum _ fun j _ ↦ hint' j]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ S'
  · simp only [hderiv _ hy, weakDbarChartZeroCoeff_def, FunLike.coe_sum, Finset.sum_apply,
      Finset.sum_add_distrib, Finset.smul_sum, smul_add, ← hwdef]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hgS h)]

/-- The second component of the chart system: if `∂̄f = h` weakly on `Ω`, then for every smooth
real `ψ` with compact support in the chart image of `Ω`, every pair `(i, l)` and the Haar measure
of `b'`, `-∫ ∑ j, ∂_{w j} ψ (a j G).2 i l = ∫ ψ h' i l`, where
`w j = Complex.basisOneI.smulTower b j`, `a = weakDbarChartCoeff b p b' ψ₂`,
`G = coordFrameReading b p f` and `h' = coordFrameReading₂ b p h`. -/
theorem HasWeakDbarOneOn.neg_integral_sum_fderiv_smul_snd_weakDbarChartCoeff_eq
    {f : RoughForm 𝓘(ℝ, E) M ℂ 1} {h : RoughForm 𝓘(ℝ, E) M ℂ 2} (hfh : HasWeakDbarOneOn Ω f h)
    (ψ₂ : M → ℝ) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)
    (i l : ι) :
    -∫ z, ∑ j, fderiv ℝ ψ z (Complex.basisOneI.smulTower b j) •
        (weakDbarChartCoeff b p b' ψ₂ j z (coordFrameReading b p f z)).2 i l ∂b'.addHaar =
      ∫ z, ψ z • coordFrameReading₂ b p h z i l ∂b'.addHaar := by
  have h2 := hfh.integral_sub_eq_neg_integral p (b i) (b l) b'.addHaar
    (θ := fun z ↦ (ψ z : ℂ)) (ofRealCLM.contDiff.comp hψ) (hψc.comp_left ofReal_zero)
    ((tsupport_comp_subset ofReal_zero ψ).trans hψS)
  rw [← neg_neg (∫ z, ψ z • coordFrameReading₂ b p h z i l ∂b'.addHaar)]
  convert congrArg Neg.neg h2 using 2
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hd := hψ.differentiable (by simp) z
    have hs := snd_sum_weakDbarChartCoeff_apply b p b' ψ₂ z
      (fun j ↦ fderiv ℝ ψ z (Complex.basisOneI.smulTower b j) • coordFrameReading b p f z) i l
    simp only [Prod.snd_sum, Finset.sum_apply, map_smul, Prod.smul_snd, Pi.smul_apply] at hs
    beta_reduce
    rw [hs]
    simp only [conjWirtingerDeriv_ofReal_comp_apply_eq_lineDeriv hd, hd.lineDeriv_eq_fderiv,
      Module.Basis.smulTower_apply, coe_basisOneI, coordFrameReading_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, Complex.real_smul]
    ring
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [coordFrameReading₂_apply, Complex.real_smul]
    ring

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

omit [LinearOrder ι] [LocallyFiniteOrderBot ι] in
/-- For a weight `ψ` continuous on an open set `Ω`, the readings `coordFrameReading b p f` of
(a representative of) a class `f` of square-integrable `1`-forms for the weighted measure are
locally integrable, for any Haar measure, on the part of the target of the chart at `p` that the
inverse chart maps into `Ω`. -/
theorem locallyIntegrableOn_coordFrameReading {ψ : M → ℝ} (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (f : ComplexL2Form 𝓘(ℝ, E) M 1 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ))
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (coordFrameReading b p
        (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x).symm (f x)))
      ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) μ := by
  refine LocallyIntegrableOn.of_isAddHaarMeasure (μ := (Module.finBasis ℝ E).addHaar) _ ?_
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ p).isLocallyClosed]
  refine fun K hKS hK ↦ Integrable.of_eval fun k ↦ ?_
  simp only [coordFrameReading_apply]
  exact (ComplexL2Form.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ f p
    ![b k]).integrableOn_compact_subset hKS hK

omit [LinearOrder ι] [LocallyFiniteOrderBot ι] in
/-- For a weight `ψ` continuous on an open set `Ω`, the readings `coordFrameReading₂ b p h` of
(a representative of) a class `h` of square-integrable `2`-forms for the weighted measure are
locally integrable, for any Haar measure, on the part of the target of the chart at `p` that the
inverse chart maps into `Ω`. -/
theorem locallyIntegrableOn_coordFrameReading₂ {ψ : M → ℝ} (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω)
    (h : ComplexL2Form 𝓘(ℝ, E) M 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ))
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (coordFrameReading₂ b p
        (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x).symm (h x)))
      ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) μ := by
  refine LocallyIntegrableOn.of_isAddHaarMeasure (μ := (Module.finBasis ℝ E).addHaar) _ ?_
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ p).isLocallyClosed]
  exact fun K hKS hK ↦ Integrable.of_eval fun i ↦ Integrable.of_eval fun l ↦
    (ComplexL2Form.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ h p
      ![b i, b l]).integrableOn_compact_subset hKS hK

omit [LinearOrder ι] [LocallyFiniteOrderBot ι] in
/-- For weights `ψ₁`, `ψ₃` continuous on an open set `Ω`, a square-integrable `u` of weight `ψ₁`
and a class `h` of square-integrable `2`-forms of weight `ψ₃`, the right side
`weakDbarChartRhs b p b' ψ₁ u h'` of the chart system, `h'` a representative of `h`, times a
continuous real `ψ` with compact support in the chart image of `Ω`, is integrable for the Haar
measure of `b'`. -/
theorem integrable_smul_weakDbarChartRhs (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₃ : ContinuousOn ψ₃ Ω) (u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
    (h : ComplexL2Form 𝓘(ℝ, E) M 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃))
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :
    Integrable (fun z ↦ ψ z • weakDbarChartRhs b p b' ψ₁ u
      (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x).symm (h x)) z) b'.addHaar := by
  set κ : E → ℝ := fun z ↦ riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z *
    Real.exp (-ψ₁ ((extChartAt 𝓘(ℝ, E) p).symm z)) with hκdef
  have hκ : ContinuousOn κ ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :=
    ((contDiffOn_riemannianJacobian_extChartAt_symm (I := 𝓘(ℝ, E)) (M := M) (m := ∞) (n := ∞)
      b' p (by simp)).continuousOn.mono inter_subset_left).mul
        (Real.continuous_exp.comp_continuousOn
          (hψ₁.comp ((continuousOn_extChartAt_symm p).mono inter_subset_left)
            fun _ hz ↦ hz.2).neg)
  have hu := (locallyIntegrableOn_comp_extChartAt_symm_of_memLp one_le_two (Lp.memLp u) hΩ hψ₁
    p).of_isAddHaarMeasure b'.addHaar
  have hψκ : tsupport (fun z ↦ ψ z * κ z) ⊆ tsupport ψ := tsupport_mul_subset_left
  refine Integrable.prodMk ?_ ((locallyIntegrableOn_coordFrameReading₂ b p hΩ hψ₃ h
    b'.addHaar).integrable_smul_left_of_hasCompactSupport hψ.continuousOn hψc hψS)
  refine (hu.integrable_smul_left_of_hasCompactSupport
    ((hψ.continuousOn.mul (hκ.mono hψS)).mono hψκ) hψc.mul_right (hψκ.trans hψS)).congr
    (ae_of_all _ fun z ↦ ?_)
  simp only [hκdef, Pi.mul_apply, fst_weakDbarChartRhs, Complex.real_smul]
  push_cast
  ring

variable [T2Space M]

/-- The first component of the chart system: for `F` in the domain of the Hilbert adjoint `T†` of
`T = weakDbar E Ω ψ₁ ψ₂` and every smooth real `ψ` with support in `φ '' (U ∩ Ω)`, for the Haar
measure of `b'`, `-∫ ∑ j, ∂_{w j} ψ (a j G).1 = ∫ ψ κ (T† F ∘ φ.symm) e^{-ψ₁ ∘ φ.symm}`, where
`w j = Complex.basisOneI.smulTower b j`, `a = weakDbarChartCoeff b p b' ψ₂`, `G` is the reading
`coordFrameReading b p` of (a representative of) `F` and `κ` is the Riemannian Jacobian of
`φ.symm` for `b'`. -/
theorem neg_integral_sum_fderiv_smul_fst_weakDbarChartCoeff_eq (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContinuousOn ψ₂ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
    (hψU : tsupport ψ ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    -∫ z, ∑ j, fderiv ℝ ψ z (Complex.basisOneI.smulTower b j) •
        (weakDbarChartCoeff b p b' ψ₂ j z (coordFrameReading b p
          (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
            (F.val x)) z)).1 ∂b'.addHaar =
      ∫ z, ψ z • (riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
          (((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
              Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
                ((extChartAt 𝓘(ℝ, E) p).symm z) : ℂ) *
            Real.exp (-ψ₁ ((extChartAt 𝓘(ℝ, E) p).symm z)))) ∂b'.addHaar := by
  have hθK : tsupport (fun z ↦ (ψ z : ℂ)) ⊆ tsupport ψ := tsupport_comp_subset ofReal_zero ψ
  have h1 :=
    setIntegral_sum_conj_conjWirtingerDeriv_mul_weakDbarAdjointCoordCoeff_eq_adjoint_weakDbar
      b p b' hΩ hψ₁ hψ₂ hF
      (θ := fun z ↦ (ψ z : ℂ)) (ofRealCLM.contDiff.comp hψ) (hθK.trans hψU)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at h1
  · rw [← integral_neg]
    convert h1 using 1
    · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hd := hψ.differentiable (by simp) z
      simp only [conjWirtingerDeriv_ofReal_comp_apply_eq_lineDeriv hd, hd.lineDeriv_eq_fderiv,
        weakDbarChartCoeff_apply, Module.Basis.smulTower_apply, coe_basisOneI,
        Fintype.sum_prod_type, Fin.sum_univ_two, coordFrameReading_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, map_add, map_mul,
        map_one, conj_I, conj_ofReal, map_inv₀, map_ofNat, Complex.real_smul]
      ring
    · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [conj_ofReal, Complex.real_smul]
      ring
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hθK.trans hψU h), map_zero]
    simp
  · intro z hz
    simp [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hz (hθK.trans hψU h)]

/-- **The adjoint of the weak `∂̄` and the weak `∂̄` on `(0,1)`-forms as one first-order system
in a chart.** Let `Ω` be open, `ψ₁`, `ψ₃` weights continuous on `Ω` and `ψ₂` a weight smooth on
`Ω`, and let `F` be a square-integrable `(0,1)`-form of weight `ψ₂` in the domain of the Hilbert
adjoint `T†` of `T = weakDbar E Ω ψ₁ ψ₂` and in the domain of `S = weakDbarOne E Ω ψ₂ ψ₃`. Let
`φ` be the extended chart at `p`, `U = unitaryCoframeDomain E p`, `b` a complex basis and `b'` a
real basis of `E`, and `G = coordFrameReading b p F'` the readings of (a representative `F'` of)
`F` on the coordinate vectors. Then for every smooth `ψ : E → ℝ` with compact support inside
`φ '' (U ∩ Ω)`, with the real directions `w = Complex.basisOneI.smulTower b` and the coefficients
`a = weakDbarChartCoeff b p b' ψ₂` and `b₀ = weakDbarChartZeroCoeff b p b' ψ₂`, for the Haar
measure of `b'`,
`-∑ j, ∫ (∂_{w j} ψ • a j G + ψ • (∂_{w j} a j) G) + ∫ ψ • b₀ G = ∫ ψ • H`,
where `H = weakDbarChartRhs b p b' ψ₁ (T† F) (S F)'` and `(S F)'` is a representative of
`S F`. -/
theorem neg_sum_integral_add_integral_weakDbarChartZeroCoeff_eq (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω)
    (hψ₃ : ContinuousOn ψ₃ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (hFS : F ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    -∑ j, ∫ z, (fderiv ℝ ψ z (Complex.basisOneI.smulTower b j) •
          weakDbarChartCoeff b p b' ψ₂ j z (coordFrameReading b p
            (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
              (F.val x)) z) +
        ψ z • fderiv ℝ (weakDbarChartCoeff b p b' ψ₂ j) z (Complex.basisOneI.smulTower b j)
          (coordFrameReading b p
            (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
              (F.val x)) z)) ∂b'.addHaar +
      ∫ z, ψ z • weakDbarChartZeroCoeff b p b' ψ₂ z (coordFrameReading b p
          (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
            (F.val x)) z) ∂b'.addHaar =
    ∫ z, ψ z • weakDbarChartRhs b p b' ψ₁
        ((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
          Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)))
        (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
          ((weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val x)) z ∂b'.addHaar := by
  set G := coordFrameReading b p
    (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x))
    with hGdef
  set S' := (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω
  have hS'o : IsOpen S' := isOpen_extChartAt_target_inter_preimage hΩ p
  have hKS' : tsupport ψ ⊆ S' := fun z hz ↦
    ⟨image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω (hψU hz),
      (mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (E := E) p Ω (hψU hz)).2⟩
  have hG : LocallyIntegrableOn G S' b'.addHaar :=
    locallyIntegrableOn_coordFrameReading b p hΩ hψ₂.continuousOn F.val b'.addHaar
  have hdψK (v : E) : tsupport (fun z ↦ fderiv ℝ ψ z v) ⊆ S' :=
    (tsupport_fderiv_apply_subset ℝ v).trans hKS'
  -- Integrability of each term.
  have hX (j : Fin 2 × ι) : Integrable (fun z ↦ fderiv ℝ ψ z (Complex.basisOneI.smulTower b j) •
      weakDbarChartCoeff b p b' ψ₂ j z (G z)) b'.addHaar :=
    hG.integrable_smul_clm_apply_of_hasCompactSupport
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      (hψc.fderiv_apply (𝕜 := ℝ) _) (hdψK _)
      ((contDiffOn_weakDbarChartCoeff b p b' hψ₂ j).continuousOn.mono (hdψK _))
  have hY (j : Fin 2 × ι) : Integrable (fun z ↦ ψ z •
      fderiv ℝ (weakDbarChartCoeff b p b' ψ₂ j) z (Complex.basisOneI.smulTower b j) (G z))
      b'.addHaar :=
    hG.integrable_smul_clm_apply_of_hasCompactSupport hψ.continuous.continuousOn hψc hKS'
      ((((contDiffOn_weakDbarChartCoeff b p b' hψ₂ j).continuousOn_fderiv_of_isOpen hS'o
        (by simp)).clm_apply continuousOn_const).mono hKS')
  have hH := integrable_smul_weakDbarChartRhs b p b' hΩ hψ₁ hψ₃
    ((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
      Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)))
    (weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val hψ.continuous hψc hKS'
  -- The terms with the derivatives of the coefficients cancel the zeroth-order term.
  rw [Finset.sum_congr rfl fun j _ ↦ integral_add (hX j) (hY j), Finset.sum_add_distrib,
    ← integral_finsetSum _ fun j _ ↦ hX j, ← integral_finsetSum _ fun j _ ↦ hY j]
  have hYZ : ∫ z, ∑ j, ψ z •
      fderiv ℝ (weakDbarChartCoeff b p b' ψ₂ j) z (Complex.basisOneI.smulTower b j) (G z)
        ∂b'.addHaar = ∫ z, ψ z • weakDbarChartZeroCoeff b p b' ψ₂ z (G z) ∂b'.addHaar :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      simp [weakDbarChartZeroCoeff_def, Finset.smul_sum])
  rw [hYZ, neg_add, neg_add_cancel_right]
  have hXs := integrable_finsetSum Finset.univ fun j _ ↦ hX j
  refine Prod.ext ?_ (funext fun i ↦ funext fun l ↦ ?_)
  · rw [Prod.fst_neg, fst_integral hXs, fst_integral hH]
    refine ((congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun z ↦ ?_))).trans
      (neg_integral_sum_fderiv_smul_fst_weakDbarChartCoeff_eq b p b' hΩ hψ₁ hψ₂.continuousOn
        hF hψ hψU)).trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    · simp only [Prod.fst_sum, Prod.smul_fst, hGdef]
    · simp only [Prod.smul_fst, fst_weakDbarChartRhs]
  · have hX2 := hXs.snd
    have hfh := (mem_graph_weakDbarOne_iff hΩ
      (hψ₂.continuousOn.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet)
      (hψ₃.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet)).1
      ((weakDbarOne E Ω ψ₂ ψ₃).mem_graph ⟨F, hFS⟩)
    rw [Prod.snd_neg, Pi.neg_apply, Pi.neg_apply, snd_integral hXs, snd_integral hH,
      eval_integral hX2.eval i, eval_integral (hX2.eval i).eval l, eval_integral hH.snd.eval i,
      eval_integral (hH.snd.eval i).eval l]
    refine ((congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun z ↦ ?_))).trans
      (hfh.neg_integral_sum_fderiv_smul_snd_weakDbarChartCoeff_eq b p b' ψ₂ hψ hψc hKS' i
        l)).trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    · simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, hGdef]
    · simp only [Prod.smul_snd, Pi.smul_apply, snd_weakDbarChartRhs]

end SymplecticGeometry

end
