/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.AdjointDomain
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth

/-!
# The adjoint of the weak `∂̄` on rough forms, in the coordinate frame of a chart

Let `M` be a complex manifold with a smooth Riemannian metric and its volume, `Ω ⊆ M` open,
`ψ₁`, `ψ₂` weights continuous on `Ω`, and `T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂`. The file
`Dbar/AdjointDomain.lean` reads the identity `⟪T† F, g⟫ = ⟪F, ∂̄g⟫` in the unitary coframe
`ω j = unitaryCoframeCutoffForm b p j` of the chart `φ = extChartAt 𝓘(ℝ, E) p`
(`SymplecticGeometry.setIntegral_sum_conj_conjWirtingerDeriv_mul_exp_eq_adjoint_weakDbar`). This
file reads the same identity in the coordinate frame of the chart, where the weak equation
`∂̄F = H` for `(0,1)`-forms is stated (`SymplecticGeometry.HasWeakDbarOneOn`): the unknowns are
the values `Gₖ z = F (φ.symm z) (dφ⁻¹ (b k))` of `F` on the coordinate vectors, that is the
pullbacks `mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) F z ![b k]`, which make up the
vector `SymplecticGeometry.coordFrameReading b p F z`.

Two pointwise facts make the change of frame. Write `a` for the matrix of coefficients of the
unitary frame in the coordinate forms and `d = unitaryCoframeDualCoeffAt b p`, the conjugate
transpose of `a⁻¹`. At a point where a `1`-form `α` has type `(0,1)`, its coefficients in the
unitary frame are `⟪ω j, α⟫ = ∑ k, conj (d j k) α(dφ⁻¹ (b k))`
(`SymplecticGeometry.complexAlternatingFormInner_unitaryCoframeAt_eq_sum`, in
`Dbar/UnitaryCoframe.lean`), since
`α(dφ⁻¹ (b k)) = ∑ j, ⟪ω j, α⟫ a j k`. And the conjugate Wirtinger derivative is conjugate
linear in its direction, so `conj (∂̄_{X j} θ) = ∑ m, d j m conj (∂̄_{b m} θ)` for the dual
frame `X j = ∑ m, d j m • b m`. Collecting terms gives the coefficients
`A m k = κ e^{-ψ₂ ∘ φ.symm} ∑ j, d j m conj (d j k)`
(`SymplecticGeometry.weakDbarAdjointCoordCoeff`), where `κ` is the Riemannian Jacobian of
`φ.symm`; they do not depend on `F`, and they are smooth wherever `ψ₂ ∘ φ.symm` is.

## Main definitions

* `SymplecticGeometry.coordFrameReading b p f`: the readings `f(dφ⁻¹ (b k))` of a `1`-form `f`
  on the coordinate vectors, in the chart at `p`.
* `SymplecticGeometry.weakDbarAdjointCoordCoeff b p b' ψ m k`: the coefficient `A m k` above.

## Main results

* `SymplecticGeometry.contDiffOn_coordFrameReading`: the readings of a smooth `1`-form are smooth
  on the chart target.
* `SymplecticGeometry.contDiffOn_weakDbarAdjointCoordCoeff`: for a weight smooth on `Ω`, the
  coefficients are smooth on the chart image of `Ω`.
* `setIntegral_sum_conj_conjWirtingerDeriv_mul_weakDbarAdjointCoordCoeff_eq_adjoint_weakDbar`:
  for `F` in the domain of `T†` and a smooth `θ` supported in `φ '' (U ∩ Ω)`, with
  `U = unitaryCoframeDomain E p`,
  `∫ ∑ m, ∑ k, conj (∂̄_{b m} θ) A m k Gₖ = ∫ κ (T† F ∘ φ.symm) conj θ e^{-ψ₁ ∘ φ.symm}` over
  `φ '' (U ∩ Ω)`.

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

section Reading

variable {ι : Type*} (b : Module.Basis ι ℂ E) (p : M)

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

end Reading

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

omit [FiniteDimensional ℂ E] in
/-- The readings `coordFrameReading b p α` of a smooth `1`-form `α` on the coordinate vectors are
smooth on the target of the chart at `p`. -/
theorem contDiffOn_coordFrameReading {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E) (p : M)
    (α : SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    ContDiffOn ℝ ∞ (coordFrameReading b p α.val) (extChartAt 𝓘(ℝ, E) p).target :=
  contDiffOn_pi.2 fun k ↦ ((ContinuousAlternatingMap.apply ℝ E ℂ ![b k]).contDiff.comp_contDiffOn
    (SmoothForm.contDiffOn_mpullbackWithin_extChartAt_symm α p)).congr
      fun y _ ↦ coordFrameReading_apply b p α.val y k

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/AdjointDomain.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable {ι ι' : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι] [Fintype ι']
  [DecidableEq ι'] (b : Module.Basis ι ℂ E) (p : M) (b' : Module.Basis ι' ℝ E)

/-- The coefficients of the adjoint of the weak `∂̄` in the coordinate frame of the chart `φ` at
`p`: for indices `m`, `k` of the complex basis `b` and a point `z` of the model,
`κ z e^{-ψ (φ.symm z)} ∑ j, d j m z * conj (d j k z)`, where `κ` is the Riemannian Jacobian of
`φ.symm` for the real basis `b'` and `d = unitaryCoframeDualCoeffAt b p` are the coefficients of
the frame dual to the unitary frame. -/
def weakDbarAdjointCoordCoeff (ψ : M → ℝ) (m k : ι) (z : E) : ℂ :=
  ((riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z *
      Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z)) : ℝ) : ℂ) *
    ∑ j, unitaryCoframeDualCoeffAt b p j m z * conj (unitaryCoframeDualCoeffAt b p j k z)

/-- The definition of `weakDbarAdjointCoordCoeff`. -/
theorem weakDbarAdjointCoordCoeff_def (ψ : M → ℝ) (m k : ι) (z : E) :
    weakDbarAdjointCoordCoeff b p b' ψ m k z =
      ((riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z *
          Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z)) : ℝ) : ℂ) *
        ∑ j, unitaryCoframeDualCoeffAt b p j m z * conj (unitaryCoframeDualCoeffAt b p j k z) :=
  (rfl)

/-- For a weight `ψ` smooth on `Ω`, the coefficients `weakDbarAdjointCoordCoeff b p b' ψ m k` are
smooth on the part of the target of the chart at `p` that the inverse chart maps into `Ω`. -/
theorem contDiffOn_weakDbarAdjointCoordCoeff {Ω : Set M} {ψ : M → ℝ}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (m k : ι) :
    ContDiffOn ℝ ∞ (weakDbarAdjointCoordCoeff b p b' ψ m k)
      ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) := by
  have hκ := (contDiffOn_riemannianJacobian_extChartAt_symm (I := 𝓘(ℝ, E)) (M := M)
    (m := ∞) (n := ∞) b' p (by simp)).mono
      (inter_subset_left (t := (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω))
  have hd (j l : ι) := (contDiffOn_unitaryCoframeDualCoeffAt b p j l).mono
    (inter_subset_left (t := (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω))
  have he : ContDiffOn ℝ ∞ (fun z ↦ Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z)))
      ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :=
    Real.contDiff_exp.comp_contDiffOn (hψ.contDiffOn_comp_extChartAt_symm p).neg
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hκ.mul he)).mul
    (ContDiffOn.sum fun j _ ↦ (hd j m).mul
      ((Complex.conjCLE.restrictScalars ℝ).contDiff.comp_contDiffOn (hd j k)))

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set M} {ψ₁ ψ₂ : M → ℝ}

-- The right side is that of `setIntegral_sum_conj_conjWirtingerDeriv_mul_exp_eq_adjoint_weakDbar`,
-- which the proof rewrites first.
/-- **The adjoint of the weak `∂̄` in the coordinate frame of a holomorphic chart.** Let `Ω` be
open, `ψ₁`, `ψ₂` weights continuous on `Ω`, `F` a square-integrable `(0,1)`-form of weight `ψ₂`
in the domain of the Hilbert adjoint `T†` of `T = weakDbar E Ω ψ₁ ψ₂`, `φ` the extended chart at
`p`, `U = unitaryCoframeDomain E p`, `b` a complex basis of `E`, `b'` a real basis of `E` and `κ`
the Riemannian Jacobian of `φ.symm` for `b'`. Write `Gₖ z = coordFrameReading b p F' z k` for the
reading on `b k` of a representative `F'` of `F`, the pullback of `F'` by `φ.symm` at `z`
evaluated on `b k`, and `A = weakDbarAdjointCoordCoeff b p b' ψ₂`. Then for
every smooth `θ : E → ℂ` with support inside `φ '' (U ∩ Ω)`, the integral over `φ '' (U ∩ Ω)` for
the Haar measure of `b'` of `∑ m, ∑ k, conj (∂̄_{b m} θ) A m k Gₖ` equals that of
`κ · (T† F ∘ φ.symm) conj θ e^{-ψ₁ ∘ φ.symm}`, where `∂̄_v` is the conjugate Wirtinger derivative
in the direction `v`. -/
theorem setIntegral_sum_conj_conjWirtingerDeriv_mul_weakDbarAdjointCoordCoeff_eq_adjoint_weakDbar
    (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContinuousOn ψ₂ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain) {θ : E → ℂ}
    (hθ : ContDiff ℝ ∞ θ)
    (hθU : tsupport θ ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    ∫ z in extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω),
        ∑ m, ∑ k, conj (conjWirtingerDeriv θ z (b m)) * weakDbarAdjointCoordCoeff b p b' ψ₂ m k z *
          coordFrameReading b p
            (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
              (F.val x)) z k ∂b'.addHaar =
      ∫ z in extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω),
        riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
          (((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
              Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
                ((extChartAt 𝓘(ℝ, E) p).symm z) : ℂ) * conj (θ z) *
            Real.exp (-ψ₁ ((extChartAt 𝓘(ℝ, E) p).symm z))) ∂b'.addHaar := by
  rw [← setIntegral_sum_conj_conjWirtingerDeriv_mul_exp_eq_adjoint_weakDbar hΩ hψ₁ hψ₂ hF b p b'
    hθ hθU]
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  have hmaps := mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (E := E) p Ω
  have hDm : MeasurableSet (extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :=
    (isOpen_image_extChartAt_unitaryCoframeDomain_inter p hΩ).measurableSet
  -- Almost everywhere on `φ '' (U ∩ Ω)`, `F` has type `(0,1)` at `φ.symm z`.
  have hψ₂m := hψ₂.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  have hae := ((ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm
    (I := 𝓘(ℝ, E)) b'.addHaar hΩ).1
      ((ae_weightedRestrict_iff hψ₂m).1 (ComplexL2Form.mem_ofType_iff.1 F.property)) p)
  have haeD := ae_restrict_of_ae_restrict_of_subset
    (s := extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω))
    (fun z hz ↦ (⟨hDt hz, (hmaps hz).2⟩ : z ∈ (extChartAt 𝓘(ℝ, E) p).target ∩
      (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)) hae
  refine integral_congr_ae ?_
  filter_upwards [haeD, ae_restrict_mem hDm] with z hz hzD
  -- Here `![b k]` is a vector of `E`, not of a tangent space, so `simp` does not match it with
  -- `mpullbackWithin_apply_one`; the lemma is stated in this form first.
  have hpb (k : ι) : mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
      (range 𝓘(ℝ, E)) (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
        (F.val x)) z ![b k] =
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1)
        ((extChartAt 𝓘(ℝ, E) p).symm z)).symm (F.val ((extChartAt 𝓘(ℝ, E) p).symm z))
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
          (b k)] :=
    mpullbackWithin_apply_one _ _ _ _ _
  simp only [unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure (hmaps hzD).1)]
  simp only [complexAlternatingFormInner_unitaryCoframeAt_eq_sum b p (hDt hzD) hz,
    coordFrameReading_apply, hpb,
    unitaryCoframeDualAt_def, map_sum, map_smulₛₗ, weakDbarAdjointCoordCoeff_def,
    Complex.real_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  -- Both sides are triple sums over the same indices, in different orders.
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, conj_conj]
  push_cast
  ring

end SymplecticGeometry

end
