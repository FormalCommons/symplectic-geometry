/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Flat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SymplecticGeometry.Geometry.Manifold.Quotient.AssociatedBundle
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Subbundle
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import SymplecticGeometry.Topology.Covering.AssociatedBundle

/-!
# Test
-/

public section

open scoped RealInnerProductSpace

namespace SymplecticGeometry

open _root_.Bundle Module TauCeti ClosedConnectedOrientedSurface
open scoped Manifold ContDiff

/-- The equivariant function of `flatProjT`, read in the flat rank-three bundle, is
`flatLiftT - a • flatLiftS` at each point, for some `a`. -/
private theorem exists_associatedSectionEquiv_coe_flatProjT (w : Circle × Circle) :
    ∃ a : ℝ, ((isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv kleinFourRep
        (fun x ↦ (flatProjT x : flatVectorBundleCore.Fiber x)) :
        Circle × Circle → EuclideanSpace ℝ (Fin 3)) w = flatLiftT w - a • flatLiftS w := by
  obtain ⟨L, hL⟩ :=
    (isQuotientCoveringMap_npowTorus 2).exists_associatedSectionEquiv_apply_eq kleinFourRep w
  have hS := hL flatSectionS
  have hT := hL flatSectionT
  rw [associatedSectionEquiv_flatSectionS] at hS
  rw [associatedSectionEquiv_flatSectionT] at hT
  refine ⟨⟪flatUnitS (npowTorus 2 w), flatSectionT (npowTorus 2 w)⟫ *
    ‖flatSectionS (npowTorus 2 w)‖⁻¹, ?_⟩
  rw [hL, coe_flatProjT, map_sub, map_smul, flatUnitS_def, map_smul, ← hS, ← hT, smul_smul]

/-- The cross product with `flatLiftS w` kills the multiples of `flatLiftS w`, so it sends the
equivariant function of `flatProjT` to `flatLiftS × flatLiftT`. -/
private theorem euclideanCrossProduct_associatedSectionEquiv_coe_flatProjT (w : Circle × Circle) :
    euclideanCrossProduct (flatLiftS w)
        (((isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv kleinFourRep
          (fun x ↦ (flatProjT x : flatVectorBundleCore.Fiber x)) :
          Circle × Circle → EuclideanSpace ℝ (Fin 3)) w) =
      euclideanCrossProduct (flatLiftS w) (flatLiftT w) := by
  obtain ⟨a, ha⟩ := exists_associatedSectionEquiv_coe_flatProjT w
  rw [ha, map_sub, map_smul]
  simp [cross_self]
/-- `flatProjT`, read in the flat rank-three bundle, is smooth. -/
private theorem contMDiff_coe_flatProjT :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun x ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (flatProjT x : flatVectorBundleCore.Fiber x) := by
  simp_rw [coe_flatProjT]
  exact contMDiff_flatSectionT.sub_section
    ((contMDiff_flatUnitS.inner_bundle contMDiff_flatSectionT).smul_section contMDiff_flatUnitS)


/-- If the derivative of `w ↦ flatLiftS w × flatLiftT w` on the cover is injective at a point `w`
over a zero of `flatProjT`, then `flatProjT` is transverse to the zero section at `w²`. -/
theorem surjective_sectionLinearization_flatProjT_npowTorus {w : Circle × Circle}
    (hw : flatProjT (npowTorus 2 w) = 0)
    (h : Function.Injective (mvfderiv (M := torus) (𝓡 2)
      (fun w ↦ euclideanCrossProduct (flatLiftS w) (flatLiftT w)) w)) :
    Function.Surjective (sectionLinearization (F := Fin 2 → ℝ)
      (E := fun x ↦ flatUnitSOrthogonal x) (𝓡 2) id flatProjT (npowTorus 2 w)) := by
  -- The cover `Circle × Circle` carries the charts of the torus.
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) torus)
  have hp := isQuotientCoveringMap_npowTorus 2
  set g := (hp.associatedSectionEquiv kleinFourRep
    (fun x ↦ (flatProjT x : flatVectorBundleCore.Fiber x)) :
    Circle × Circle → EuclideanSpace ℝ (Fin 3)) with hg
  have hgs : ContMDiff (M := torus) (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g :=
    contMDiff_section_flatVectorBundleCore_iff.1 contMDiff_coe_flatProjT
  have hg0 : g w = 0 := by
    obtain ⟨L, hL⟩ := hp.exists_associatedSectionEquiv_apply_eq kleinFourRep w
    rw [hg, hL, hw, ZeroMemClass.coe_zero, map_zero]
  -- The cross product with `flatLiftS` turns the derivative of `g` into that of `s × t`.
  let c : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ euclideanCrossProduct
  have hc : Continuous fun w : torus ↦ c (flatLiftS w) :=
    (LinearMap.continuous_of_finiteDimensional c).comp contMDiff_flatLiftS.continuous
  have hD := mvfderiv_eq_comp_of_eventuallyEq_clm_apply (I := 𝓡 2) (M := torus) (x := w)
    (f := fun w ↦ euclideanCrossProduct (flatLiftS w) (flatLiftT w))
    (Filter.Eventually.of_forall fun w ↦
      euclideanCrossProduct_associatedSectionEquiv_coe_flatProjT w)
    hc.continuousAt (hgs.mdifferentiableAt (by simp)) hg0
  rw [hD] at h
  -- Through the cover, the linearization of `flatProjT` read in the flat bundle is injective.
  have hpd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (npowTorus 2) w :=
    isLocalDiffeomorph_npowTorus two_ne_zero w
  have hsurj : Function.Surjective (mfderiv (𝓡 2) (𝓡 2) (npowTorus 2) w) := by
    rw [← hpd.mfderivToContinuousLinearEquiv_coe (by simp), ContinuousLinearEquiv.coe_coe]
    exact (hpd.mfderivToContinuousLinearEquiv _).surjective
  have hamb := congrArg DFunLike.coe <| hp.sectionLinearization_comp_mfderiv kleinFourRep
    (hpd.mdifferentiableAt (by simp)) (contMDiff_coe_flatProjT.mdifferentiableAt (by simp))
    (by simp [hw])
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp,
    ← Trivialization.symm_continuousLinearEquivAt_eq' _
      (hp.mem_associatedCore_baseSet_self kleinFourRep w)] at hamb
  have hambinj : Function.Injective (sectionLinearization (F := EuclideanSpace ℝ (Fin 3)) (𝓡 2) id
      (fun x ↦ (flatProjT x : flatVectorBundleCore.Fiber x)) (npowTorus 2 w)) := by
    refine Function.Injective.of_comp_right ?_ hsurj
    rw [hamb]
    exact (ContinuousLinearEquiv.injective _).comp
      (Function.Injective.of_comp (f := ⇑(c (flatLiftS w))) h)
  -- The linearization of `flatProjT` is then injective, and onto by dimension.
  have hσ := (Trivialization.mdifferentiableAt_section_iff (𝓡 2)
    (trivializationAt (Fin 2 → ℝ) (fun z ↦ flatUnitSOrthogonal z) (npowTorus 2 w)) flatProjT
      (FiberBundle.mem_baseSet_trivializationAt' _)).1
      (contMDiff_flatProjT.mdifferentiableAt (by simp))
  rw [hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal.sectionLinearization_coe_of_eq_zero
    (b := id) continuousAt_id hσ hw, ContinuousLinearMap.coe_comp] at hambinj
  have : Fact (finrank ℝ (flatVectorBundleCore.Fiber (npowTorus 2 w)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have (x : torus) : FiniteDimensional ℝ (flatVectorBundleCore.Fiber x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have hfin : finrank ℝ (flatUnitSOrthogonal (id (npowTorus 2 w))) = 2 := by
    rw [id_eq, flatUnitSOrthogonal_def]
    exact Submodule.finrank_orthogonal_span_singleton (flatUnitS_ne_zero _)
  have : FiniteDimensional ℝ (flatUnitSOrthogonal (id (npowTorus 2 w))) :=
    FiniteDimensional.finiteDimensional_submodule _
  have hfinT : finrank ℝ (TangentSpace (𝓡 2) (npowTorus 2 w)) = 2 := finrank_euclideanSpace_fin
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfinT.trans hfin.symm)).1
    hambinj.of_comp

/-- The function `w ↦ flatLiftS w × flatLiftT w` on the cover is smooth. -/
private theorem contMDiff_flatLiftS_cross_flatLiftT :
    ContMDiff (M := torus) (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun w ↦ euclideanCrossProduct (flatLiftS w) (flatLiftT w) :=
  ((LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ euclideanCrossProduct :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))).contDiff.comp_contMDiff
    contMDiff_flatLiftS).clm_apply contMDiff_flatLiftT

/-- The map `(a, b) ↦ (e^{ia}, e^{ib})` from `ℝ²` to the torus. -/
private noncomputable def circleExpTorus (θ : ℝ × ℝ) : torus :=
  (Circle.exp θ.1, Circle.exp θ.2)

/-- `(a, b) ↦ (e^{ia}, e^{ib})` is smooth into the torus. -/
private theorem contMDiff_circleExp_prod :
    ContMDiff (M' := torus) 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      circleExpTorus :=
  contMDiff_prodMk_torus (contMDiff_circleExp.comp contDiff_fst.contMDiff)
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

private theorem flatLiftS_cross_flatLiftT_circleExp_zero (θ : ℝ × ℝ) :
    euclideanCrossProduct (flatLiftS (Circle.exp θ.1, Circle.exp θ.2))
        (flatLiftT (Circle.exp θ.1, Circle.exp θ.2)) 0 =
      -((Real.cos θ.1 * Real.cos θ.2 - Real.sin θ.1 * Real.sin θ.2) * Real.cos θ.2) := by
  simp [flatLiftS_def, flatLiftT_def, cross_apply, Circle.coe_exp, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem flatLiftS_cross_flatLiftT_circleExp_two (θ : ℝ × ℝ) :
    euclideanCrossProduct (flatLiftS (Circle.exp θ.1, Circle.exp θ.2))
        (flatLiftT (Circle.exp θ.1, Circle.exp θ.2)) 2 =
      Real.sin θ.1 * Real.cos θ.2 - Real.sin θ.2 * Real.cos θ.1 := by
  simp [flatLiftS_def, flatLiftT_def, cross_apply, Circle.coe_exp, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem injective_fderiv_flatLiftS_cross_flatLiftT_circleExp {a : ℝ}
    (ha : Real.sin a * (6 * Real.cos a ^ 2 - 1) ≠ 0) :
    Function.Injective (fderiv ℝ (fun θ : ℝ × ℝ ↦
      euclideanCrossProduct (flatLiftS (Circle.exp θ.1, Circle.exp θ.2))
        (flatLiftT (Circle.exp θ.1, Circle.exp θ.2))) (a, a)) := by
  set G := fun θ : ℝ × ℝ ↦ euclideanCrossProduct (flatLiftS (Circle.exp θ.1, Circle.exp θ.2))
    (flatLiftT (Circle.exp θ.1, Circle.exp θ.2)) with hG
  have hGd : DifferentiableAt ℝ G (a, a) :=
    ((contMDiff_flatLiftS_cross_flatLiftT.comp contMDiff_circleExp_prod).mdifferentiableAt
      (by simp)).differentiableAt
  have hc₁ := (Real.hasDerivAt_cos a).comp_hasFDerivAt (a, a) (hasFDerivAt_fst (𝕜 := ℝ) (p := (a, a)) (E := ℝ) (F := ℝ))
  have hc₂ := (Real.hasDerivAt_cos a).comp_hasFDerivAt (a, a) (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, a)) (E := ℝ) (F := ℝ))
  have hs₁ := (Real.hasDerivAt_sin a).comp_hasFDerivAt (a, a) (hasFDerivAt_fst (𝕜 := ℝ) (p := (a, a)) (E := ℝ) (F := ℝ))
  have hs₂ := (Real.hasDerivAt_sin a).comp_hasFDerivAt (a, a) (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, a)) (E := ℝ) (F := ℝ))
  have e₀ := (((hc₁.mul hc₂).sub (hs₁.mul hs₂)).mul hc₂).neg
  have e₂ := (hs₁.mul hc₂).sub (hs₂.mul hc₁)
  have h₀ := e₀.unique (((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp (a, a)
    hGd.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦
      by
        simp only [Function.comp_apply, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, hG]
        exact (flatLiftS_cross_flatLiftT_circleExp_zero θ).symm))
  have h₂ := e₂.unique (((EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp (a, a)
    hGd.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦
      by
        simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, hG]
        exact (flatLiftS_cross_flatLiftT_circleExp_two θ).symm))
  rw [injective_iff_map_eq_zero]
  intro v hv
  have k₀ := congrArg (· v) h₀
  have k₂ := congrArg (· v) h₂
  simp [hv] at k₀ k₂
  have e : v.1 = v.2 := by linear_combination k₂ - (v.1 - v.2) * Real.sin_sq_add_cos_sq a
  rw [e] at k₀
  have e₂ : v.2 = 0 := (mul_eq_zero.1 (by
    linear_combination k₀ + Real.sin a * v.2 * Real.sin_sq_add_cos_sq a :
      Real.sin a * (6 * Real.cos a ^ 2 - 1) * v.2 = 0)).resolve_left ha
  exact Prod.ext (e.trans e₂) e₂

private theorem injective_mvfderiv_flatLiftS_cross_flatLiftT_circleExp {a : ℝ}
    (ha : Real.sin a * (6 * Real.cos a ^ 2 - 1) ≠ 0) :
    Function.Injective (mvfderiv (M := torus) (𝓡 2)
      (fun w ↦ euclideanCrossProduct (flatLiftS w) (flatLiftT w))
      (circleExpTorus (a, a))) := by
  have hcomp := mvfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ × ℝ)) (M := torus)
    (f := circleExpTorus) (a, a)
    (contMDiff_flatLiftS_cross_flatLiftT.mdifferentiableAt (by simp))
    (contMDiff_circleExp_prod.mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv] at hcomp
  have hinj : Function.Injective ((fderiv ℝ ((fun w : torus ↦
      euclideanCrossProduct (flatLiftS w) (flatLiftT w)) ∘
        circleExpTorus) (a, a)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a, a)).toContinuousLinearMap) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (injective_fderiv_flatLiftS_cross_flatLiftT_circleExp ha).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a, a)).injective
  rw [hcomp, ContinuousLinearMap.coe_comp] at hinj
  have hB := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (M' := torus)
      (circleExpTorus) (a, a)).toLinearMap)
    (by simp)).1 hinj.of_comp
  intro x y hxy
  obtain ⟨u, rfl⟩ := hB x
  obtain ⟨u', rfl⟩ := hB y
  exact congrArg _ (hinj hxy)

end SymplecticGeometry

end
