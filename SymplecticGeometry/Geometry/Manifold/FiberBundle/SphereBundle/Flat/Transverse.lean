/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Flat
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.FiberDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SymplecticGeometry.Geometry.Manifold.Quotient.AssociatedBundle
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Subbundle
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.EulerNumber
import SymplecticGeometry.Topology.Covering.AssociatedBundle
import SymplecticGeometry.Geometry.Manifold.FiberBundle.FiberOrientation

/-!
# The flat sphere bundle over the torus: an odd Chern number and the ruled surface

The section `SymplecticGeometry.flatProjT = t - ⟪ŝ, t⟫ ŝ` of the rank-two bundle `ŝ^⊥` over the
torus (`SphereBundle/Flat.lean`) vanishes exactly at `(i, i)`, `(-1, -1)` and `(-i, -i)`. This
file shows that it is transverse to the zero section there
(`SymplecticGeometry.surjective_sectionLinearization_flatProjT`), so that the first Chern number
of `ŝ^⊥` with the complex structure `w ↦ ŝ × w` is a sum of three signs `±1`, hence odd
(`SymplecticGeometry.odd_chernNumber_flatUnitSOrthogonal`, by
`SymplecticGeometry.Bundle.chernNumber_eq_sum_sign_of_transverse`). The vertical Chern number of
the flat sphere bundle along its unit section `ŝ` is congruent to it modulo `2`, so it is odd too
(`SymplecticGeometry.flatSphereBundle.odd_verticalChernNumber_unitSection`). For a smooth map
`f : S → torus` of degree `±1`, the vertical Chern number of the pull-back along `f^*ŝ` is the
degree times that Chern number modulo `2`, so it is odd as well
(`SymplecticGeometry.odd_verticalChernNumber_flatSphereBundle`).

Since sections of the product `S × OnePoint ℂ` have even vertical Chern number, and the parity
is invariant under diffeomorphism over `S`, that pull-back is not the product. By the
classification of oriented sphere bundles over `S`
(`SymplecticGeometry.exists_diffeomorph_prod_xor_ruledSurface`) it is therefore diffeomorphic over
`S` to `ruledSurface S` (`SymplecticGeometry.exists_diffeomorph_flatSphereBundle_ruledSurface`).

The coordinate changes of both bundles preserve the orientation of the fibre `OnePoint ℂ`, and `S`
is connected, so the fibre maps of any diffeomorphism over `S` between them, read through their
charts, either all preserve or all reverse that orientation
(`flatSphereBundle.pullback.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`,
by the theorem of the same name in `TauCeti.MapFiber.Atlas.HasStructureGroup`).
This is the form in which `TauCeti.MapFiber.Atlas.IsOrientedCompatible.mpullback_diffeomorph_symm`
carries a compatible form along such a diffeomorphism.

## Transversality through the cover and the cross product

The linearization is computed on the cover `Circle × Circle` of the square map, a local
diffeomorphism. There `flatProjT` reads as an equivariant function `g` of the form
`flatLiftT - a • flatLiftS` (`SymplecticGeometry.associatedSectionEquiv_coe_flatProjT_apply`),
so `flatLiftS × g = flatLiftS × flatLiftT` pointwise. At a zero `w`
of `g`, the derivative of `flatLiftS × g` is the cross product with `flatLiftS w` after the
derivative of `g` (Tau Ceti's `mvfderiv_eq_comp_of_eventuallyEq_clm_apply`); so if the derivative
of `s × t` is injective at `w`, so is that of `g`. Through
`IsQuotientCoveringMap.injective_sectionLinearization_iff`, the linearization of `flatProjT` at
`w²`, read in the flat rank-three bundle, is then injective, and so is that of `flatProjT` itself
(`TauCeti.HasLocalContMDiffSubbundleFrames.sectionLinearization_coe_of_eq_zero`). Both its source
and its target have dimension two, so it is onto.

The derivative of `s × t` is computed along `(a, b) ↦ (e^{ia}, e^{ib})`, where the first and last
coordinates of `s × t` are `-cos (a + b) cos b` and `sin (a - b)`. At `(a, a)` their derivatives
together form an injective map on `ℝ²` when `sin a (6 cos² a - 1) ≠ 0`, which holds at
`a = π/4, π/2, -π/4`, the points over the three zeros.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9.
-/

public section

open scoped RealInnerProductSpace

namespace SymplecticGeometry

open _root_.Bundle Module TauCeti ClosedConnectedOrientedSurface
open scoped Manifold ContDiff

/-- The cross product with `flatLiftS w` kills the multiples of `flatLiftS w`, so it sends the
equivariant function of `flatProjT` to `flatLiftS × flatLiftT`. -/
private theorem euclideanCrossProduct_associatedSectionEquiv_coe_flatProjT (w : Circle × Circle) :
    euclideanCrossProduct (flatLiftS w)
        (((isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv kleinFourRep
          (fun x ↦ (flatProjT x : flatVectorBundleCore.Fiber x)) :
          Circle × Circle → EuclideanSpace ℝ (Fin 3)) w) =
      euclideanCrossProduct (flatLiftS w) (flatLiftT w) := by
  rw [associatedSectionEquiv_coe_flatProjT_apply, map_sub, map_smul]
  simp [cross_self]

/-- If the derivative of `w ↦ flatLiftS w × flatLiftT w` on the cover is injective at a point `w`
over a zero of `flatProjT`, then `flatProjT` is transverse to the zero section at `w²`. -/
private theorem surjective_sectionLinearization_flatProjT_npowTorus {w : Circle × Circle}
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
    Circle × Circle → EuclideanSpace ℝ (Fin 3))
  have hgs : ContMDiff (M := torus) (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g :=
    contMDiff_section_flatVectorBundleCore_iff.1 contMDiff_coe_flatProjT
  have hg0 : g w = 0 :=
    (hp.associatedSectionEquiv_apply_eq_zero_iff kleinFourRep _ w).2 (by
      rw [hw, ZeroMemClass.coe_zero])
  -- The cross product with `flatLiftS` turns the derivative of `g` into that of `s × t`.
  let c := euclideanCrossProduct.toContinuousBilinearMap
  have hc : Continuous fun w : torus ↦ c (flatLiftS w) :=
    c.continuous.comp contMDiff_flatLiftS.continuous
  have hD := mvfderiv_eq_comp_of_eventuallyEq_clm_apply (I := 𝓡 2) (M := torus) (x := w)
    (f := fun w ↦ euclideanCrossProduct (flatLiftS w) (flatLiftT w))
    (Filter.Eventually.of_forall fun w ↦
      euclideanCrossProduct_associatedSectionEquiv_coe_flatProjT w)
    hc.continuousAt (hgs.mdifferentiableAt (by simp)) hg0
  rw [hD] at h
  -- Through the cover, the linearization of `flatProjT` read in the flat bundle is injective.
  have hpd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (npowTorus 2) w :=
    isLocalDiffeomorph_npowTorus two_ne_zero w
  have hambinj : Function.Injective (sectionLinearization (F := EuclideanSpace ℝ (Fin 3)) (𝓡 2) id
      (fun x ↦ (flatProjT x : flatVectorBundleCore.Fiber x)) (npowTorus 2 w)) :=
    (hp.injective_sectionLinearization_iff kleinFourRep hpd (by simp)
      (contMDiff_coe_flatProjT.mdifferentiableAt (by simp)) (by simp [hw])).2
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
  (euclideanCrossProduct.toContinuousBilinearMap.contMDiff.comp contMDiff_flatLiftS).clm_apply
    contMDiff_flatLiftT

/-- The map `(a, b) ↦ (e^{ia}, e^{ib})` from `ℝ²` to the torus. -/
private noncomputable def circleExpTorus (θ : ℝ × ℝ) : torus :=
  (Circle.exp θ.1, Circle.exp θ.2)

/-- The map `(a, b) ↦ (e^{ia}, e^{ib})` is smooth into the torus. -/
private theorem contMDiff_circleExpTorus :
    ContMDiff (M' := torus) 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      circleExpTorus :=
  contMDiff_prodMk_torus (contMDiff_circleExp.comp contDiff_fst.contMDiff)
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

/-- At `(e^{ia}, e^{ib})`, the first coordinate of `s × t` is `-cos (a + b) cos b`. -/
private theorem flatLiftS_cross_flatLiftT_circleExp_zero (θ : ℝ × ℝ) :
    euclideanCrossProduct (flatLiftS (Circle.exp θ.1, Circle.exp θ.2))
        (flatLiftT (Circle.exp θ.1, Circle.exp θ.2)) 0 =
      -((Real.cos θ.1 * Real.cos θ.2 - Real.sin θ.1 * Real.sin θ.2) * Real.cos θ.2) := by
  simp [flatLiftS_def, flatLiftT_def, cross_apply, Circle.coe_exp, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- At `(e^{ia}, e^{ib})`, the last coordinate of `s × t` is `sin (a - b)`. -/
private theorem flatLiftS_cross_flatLiftT_circleExp_two (θ : ℝ × ℝ) :
    euclideanCrossProduct (flatLiftS (Circle.exp θ.1, Circle.exp θ.2))
        (flatLiftT (Circle.exp θ.1, Circle.exp θ.2)) 2 =
      Real.sin θ.1 * Real.cos θ.2 - Real.sin θ.2 * Real.cos θ.1 := by
  simp [flatLiftS_def, flatLiftT_def, cross_apply, Circle.coe_exp, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- If `sin a (6 cos² a - 1) ≠ 0`, the derivative at `(a, a)` of `s × t` along
`(a, b) ↦ (e^{ia}, e^{ib})` is injective. -/
private theorem injective_fderiv_flatLiftS_cross_flatLiftT_circleExp {a : ℝ}
    (ha : Real.sin a * (6 * Real.cos a ^ 2 - 1) ≠ 0) :
    Function.Injective (fderiv ℝ (fun θ : ℝ × ℝ ↦
      euclideanCrossProduct (flatLiftS (Circle.exp θ.1, Circle.exp θ.2))
        (flatLiftT (Circle.exp θ.1, Circle.exp θ.2))) (a, a)) := by
  set G := fun θ : ℝ × ℝ ↦ euclideanCrossProduct (flatLiftS (Circle.exp θ.1, Circle.exp θ.2))
    (flatLiftT (Circle.exp θ.1, Circle.exp θ.2)) with hG
  have hGd : DifferentiableAt ℝ G (a, a) :=
    ((contMDiff_flatLiftS_cross_flatLiftT.comp contMDiff_circleExpTorus).mdifferentiableAt
      (by simp)).differentiableAt
  -- The derivatives of the first and last coordinates, from those of `sin` and `cos`.
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := (a, a))
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := (a, a))
  have hc₁ := (Real.hasDerivAt_cos a).comp_hasFDerivAt (a, a) h₁
  have hc₂ := (Real.hasDerivAt_cos a).comp_hasFDerivAt (a, a) h₂
  have hs₁ := (Real.hasDerivAt_sin a).comp_hasFDerivAt (a, a) h₁
  have hs₂ := (Real.hasDerivAt_sin a).comp_hasFDerivAt (a, a) h₂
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
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, neg_smul, smul_neg, neg_add_rev,
    neg_neg, add_apply, neg_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, ContinuousLinearMap.coe_fst', Fin.isValue, ContinuousLinearMap.comp_apply, hv,
    PiLp.proj_apply, PiLp.zero_apply] at k₀ k₂
  have e : v.1 = v.2 := by linear_combination k₂ - (v.1 - v.2) * Real.sin_sq_add_cos_sq a
  rw [e] at k₀
  have e₂ : v.2 = 0 := (mul_eq_zero.1 (by
    linear_combination k₀ + Real.sin a * v.2 * Real.sin_sq_add_cos_sq a :
      Real.sin a * (6 * Real.cos a ^ 2 - 1) * v.2 = 0)).resolve_left ha
  exact Prod.ext (e.trans e₂) e₂

/-- If `sin a (6 cos² a - 1) ≠ 0`, the derivative of `s × t` on the cover at `(e^{ia}, e^{ia})`
is injective, since `(a, b) ↦ (e^{ia}, e^{ib})` has derivative onto the tangent plane there. -/
private theorem injective_mvfderiv_flatLiftS_cross_flatLiftT_circleExp {a : ℝ}
    (ha : Real.sin a * (6 * Real.cos a ^ 2 - 1) ≠ 0) :
    Function.Injective (mvfderiv (M := torus) (𝓡 2)
      (fun w ↦ euclideanCrossProduct (flatLiftS w) (flatLiftT w))
      (circleExpTorus (a, a))) := by
  have hcomp := mvfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ × ℝ)) (M := torus)
    (f := circleExpTorus) (a, a)
    (contMDiff_flatLiftS_cross_flatLiftT.mdifferentiableAt (by simp))
    (contMDiff_circleExpTorus.mdifferentiableAt (by simp))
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
  exact hinj.of_comp_right hB

/-- The coordinates of the square of `(e^{ia}, e^{ia})` are both `e^{2ia}`. -/
private theorem coe_npowTorus_circleExp (a : ℝ) :
    (((npowTorus 2 (Circle.exp a, Circle.exp a)).1 : ℂ),
        ((npowTorus 2 (Circle.exp a, Circle.exp a)).2 : ℂ)) =
      (Complex.exp (↑(2 * a) * Complex.I), Complex.exp (↑(2 * a) * Complex.I)) := by
  simp only [npowTorus_fst, npowTorus_snd, Circle.coe_pow, Circle.coe_exp,
    ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

/-- The square of `(e^{iπ/4}, e^{iπ/4})` is `(i, i)`. -/
private theorem coe_npowTorus_circleExp_pi_div_four :
    (((npowTorus 2 (Circle.exp (Real.pi / 4), Circle.exp (Real.pi / 4))).1 : ℂ),
        ((npowTorus 2 (Circle.exp (Real.pi / 4), Circle.exp (Real.pi / 4))).2 : ℂ)) =
      (Complex.I, Complex.I) := by
  rw [coe_npowTorus_circleExp, show (↑(2 * (Real.pi / 4)) * Complex.I : ℂ) =
    Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- The square of `(e^{iπ/2}, e^{iπ/2})` is `(-1, -1)`. -/
private theorem coe_npowTorus_circleExp_pi_div_two :
    (((npowTorus 2 (Circle.exp (Real.pi / 2), Circle.exp (Real.pi / 2))).1 : ℂ),
        ((npowTorus 2 (Circle.exp (Real.pi / 2), Circle.exp (Real.pi / 2))).2 : ℂ)) =
      (-1, -1) := by
  rw [coe_npowTorus_circleExp, show (↑(2 * (Real.pi / 2)) * Complex.I : ℂ) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

/-- The square of `(e^{-iπ/4}, e^{-iπ/4})` is `(-i, -i)`. -/
private theorem coe_npowTorus_circleExp_neg_pi_div_four :
    (((npowTorus 2 (Circle.exp (-(Real.pi / 4)), Circle.exp (-(Real.pi / 4)))).1 : ℂ),
        ((npowTorus 2 (Circle.exp (-(Real.pi / 4)), Circle.exp (-(Real.pi / 4)))).2 : ℂ)) =
      (-Complex.I, -Complex.I) := by
  rw [coe_npowTorus_circleExp, show (↑(2 * -(Real.pi / 4)) * Complex.I : ℂ) =
    -(Real.pi / 2 * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
    Complex.inv_I]

/-- The zeros of `flatProjT` are the squares of `(e^{ia}, e^{ia})` for `a = π/4, π/2, -π/4`. -/
private theorem flatProjT_eq_zero_iff_eq_npowTorus (z : torus) :
    flatProjT z = 0 ↔ z = npowTorus 2 (Circle.exp (Real.pi / 4), Circle.exp (Real.pi / 4)) ∨
      z = npowTorus 2 (Circle.exp (Real.pi / 2), Circle.exp (Real.pi / 2)) ∨
      z = npowTorus 2 (Circle.exp (-(Real.pi / 4)), Circle.exp (-(Real.pi / 4))) := by
  -- A point of the torus is determined by its two complex coordinates.
  have torus_ext {x y : torus} (h : ((x.1 : ℂ), (x.2 : ℂ)) = ((y.1 : ℂ), (y.2 : ℂ))) : x = y :=
    Prod.ext (Circle.ext (congrArg Prod.fst h)) (Circle.ext (congrArg Prod.snd h))
  rw [flatProjT_eq_zero_iff]
  refine or_congr ⟨fun h ↦ torus_ext ?_, fun h ↦ ?_⟩
    (or_congr ⟨fun h ↦ torus_ext ?_, fun h ↦ ?_⟩ ⟨fun h ↦ torus_ext ?_, fun h ↦ ?_⟩) <;>
    simp only [h, coe_npowTorus_circleExp_pi_div_four, coe_npowTorus_circleExp_pi_div_two,
      coe_npowTorus_circleExp_neg_pi_div_four]

/-- **`flatProjT` is transverse to the zero section.** At each of its zeros, the linearization of
the section `flatProjT` of `ŝ^⊥` is onto. -/
theorem surjective_sectionLinearization_flatProjT {z : torus} (hz : flatProjT z = 0) :
    Function.Surjective (sectionLinearization (F := Fin 2 → ℝ)
      (E := fun x ↦ flatUnitSOrthogonal x) (𝓡 2) id flatProjT z) := by
  have h₁ : Real.sin (Real.pi / 4) * (6 * Real.cos (Real.pi / 4) ^ 2 - 1) ≠ 0 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have h₂ : Real.sin (Real.pi / 2) * (6 * Real.cos (Real.pi / 2) ^ 2 - 1) ≠ 0 := by
    norm_num
  have h₃ : Real.sin (-(Real.pi / 4)) * (6 * Real.cos (-(Real.pi / 4)) ^ 2 - 1) ≠ 0 := by
    rw [Real.sin_neg, Real.cos_neg, neg_mul, neg_ne_zero]
    exact h₁
  rcases (flatProjT_eq_zero_iff_eq_npowTorus z).1 hz with rfl | rfl | rfl
  · exact surjective_sectionLinearization_flatProjT_npowTorus hz
      (injective_mvfderiv_flatLiftS_cross_flatLiftT_circleExp h₁)
  · exact surjective_sectionLinearization_flatProjT_npowTorus hz
      (injective_mvfderiv_flatLiftS_cross_flatLiftT_circleExp h₂)
  · exact surjective_sectionLinearization_flatProjT_npowTorus hz
      (injective_mvfderiv_flatLiftS_cross_flatLiftT_circleExp h₃)

/-- The model `ℝ²` of `ŝ^⊥` has twice the complex dimension of `ℂ`. -/
local instance : Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- **The first Chern number of `ŝ^⊥` is odd.** The first Chern number of the bundle `ŝ^⊥` over the
torus, with the complex structure `w ↦ ŝ × w` and the orientation of the torus, is odd. -/
theorem odd_chernNumber_flatUnitSOrthogonal :
    Odd (Bundle.chernNumber
      (torus.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) ℂ flatUnitSOrthogonalComplexStructure.Fiber) := by
  classical
  -- It is a sum of signs `±1` over the three zeros of the transverse section `flatProjT`.
  obtain ⟨-, h⟩ := SymplecticGeometry.Bundle.chernNumber_eq_sum_sign_of_transverse
    finrank_euclideanSpace_fin torus.o flatUnitSOrthogonalComplexStructure
    (contMDiff_flatProjT.of_le (by simp)) fun _ ↦ surjective_sectionLinearization_flatProjT
  have hset : {z | flatProjT z = 0} =
      (({npowTorus 2 (Circle.exp (Real.pi / 4), Circle.exp (Real.pi / 4)),
        npowTorus 2 (Circle.exp (Real.pi / 2), Circle.exp (Real.pi / 2)),
        npowTorus 2 (Circle.exp (-(Real.pi / 4)), Circle.exp (-(Real.pi / 4)))} :
          Finset torus) : Set torus) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, flatProjT_eq_zero_iff_eq_npowTorus]
  -- The three points are distinct, as their first coordinates `i`, `-1` and `-i` are.
  have hne {x y : torus} {u v : ℂ} (hx : ((x.1 : ℂ), (x.2 : ℂ)) = (u, u))
      (hy : ((y.1 : ℂ), (y.2 : ℂ)) = (v, v)) (huv : u ≠ v) : x ≠ y := by
    rintro rfl
    exact huv (congrArg Prod.fst (hx.symm.trans hy))
  rw [h, hset, finsum_mem_coe_finset, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · split_ifs <;> decide
  · exact Finset.notMem_singleton.2 (hne coe_npowTorus_circleExp_pi_div_two
      coe_npowTorus_circleExp_neg_pi_div_four (by norm_num [Complex.ext_iff]))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne coe_npowTorus_circleExp_pi_div_four coe_npowTorus_circleExp_pi_div_two
      (by norm_num [Complex.ext_iff]), hne coe_npowTorus_circleExp_pi_div_four
      coe_npowTorus_circleExp_neg_pi_div_four (by norm_num [Complex.ext_iff])⟩

/-- **The vertical Chern number along `ŝ` is odd.** The vertical Chern number of the flat sphere
bundle over the torus along its unit section `ŝ` is odd: it is congruent modulo `2` to the first
Chern number of `ŝ^⊥` with `w ↦ ŝ × w`, which is odd. -/
theorem flatSphereBundle.odd_verticalChernNumber_unitSection :
    Odd (verticalChernNumber flatSphereBundle.isContMDiff_unitVectorsAtlas
      flatSphereBundle.hasStructureGroup_unitVectorsAtlas flatSphereBundle.unitSection
      flatSphereBundle.contMDiff_unitSection) :=
  Int.odd_iff.2 ((Int.ModEq.eq flatSphereBundle.verticalChernNumber_unitSection_modEq).trans
    (Int.odd_iff.1 odd_chernNumber_flatUnitSOrthogonal))

/-- **The vertical Chern number of the pulled-back flat sphere bundle is odd.** For a smooth map
`f : S → torus` of degree `±1`, the vertical Chern number of the pull-back of the flat sphere
bundle along the pulled-back unit section `f^*ŝ` is odd: modulo `2` it is the degree of `f` times
the first Chern number of `ŝ^⊥`, and both factors are odd. Over the torus itself this is
`SymplecticGeometry.flatSphereBundle.odd_verticalChernNumber_unitSection`. -/
theorem odd_verticalChernNumber_flatSphereBundle {S : ClosedConnectedOrientedSurface}
    (f : C^∞⟮𝓡 2, S; 𝓡 2, torus⟯) (hf : (degree S.o torus.o f).natAbs = 1) :
    Odd (verticalChernNumber (flatSphereBundle.pullback.isContMDiff_unitVectorsAtlas f)
      (flatSphereBundle.pullback.hasStructureGroup_unitVectorsAtlas f)
      (flatSphereBundle.pullback.unitSection f)
      (flatSphereBundle.pullback.contMDiff_unitSection f)) := by
  have hdeg : Odd (degree S.o torus.o f) := Int.natAbs_odd.1 (by rw [hf]; exact odd_one)
  exact Int.odd_iff.2 ((Int.ModEq.eq
    (flatSphereBundle.pullback.verticalChernNumber_unitSection_modEq f)).trans
    (Int.odd_iff.1 (hdeg.mul odd_chernNumber_flatUnitSOrthogonal)))

/-- **The pulled-back flat sphere bundle is the ruled surface.** For a smooth map
`f : S → torus` of degree `±1`, the pull-back of the flat sphere bundle along `f` is diffeomorphic
over `S` to `ruledSurface S`. Such a map exists when `0 < TauCeti.surfaceGenus S`
(`SymplecticGeometry.ClosedConnectedOrientedSurface.exists_contMDiff_torus_natAbs_degree_eq_one`).
-/
theorem exists_diffeomorph_flatSphereBundle_ruledSurface {S : ClosedConnectedOrientedSurface}
    (f : C^∞⟮𝓡 2, S; 𝓡 2, torus⟯) (hf : (degree S.o torus.o f).natAbs = 1) :
    ∃ Φ : flatSphereBundle.pullback f ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ ruledSurface S,
      ∀ y, ruledSurface.proj S (Φ y) = SymplecticGeometry.Bundle.UnitVectors.proj y := by
  -- The product is ruled out: sections of it have even vertical Chern number, while that of the
  -- pull-back along `f^*ŝ` is odd.
  exact (exists_diffeomorph_prod_xor_ruledSurface
    (flatSphereBundle.pullback.isContMDiff_unitVectorsAtlas f)
    (flatSphereBundle.pullback.hasStructureGroup_unitVectorsAtlas f)).or.resolve_left
    fun ⟨Φ, hΦ⟩ ↦ Int.not_even_iff_odd.2 (odd_verticalChernNumber_flatSphereBundle f hf)
      (even_verticalChernNumber_of_diffeomorph_prod _ _ Φ hΦ _ _
        (flatSphereBundle.pullback.proj_unitSection f))

namespace flatSphereBundle.pullback

open scoped TauCeti.ComplexManifold

/-- **The fibre maps of a diffeomorphism from the pulled-back flat sphere bundle to the ruled
surface all preserve or all reverse orientation.** Let `f : S → torus` be smooth and let `Φ` be a
diffeomorphism over `S` from the pull-back of the flat sphere bundle along `f` to
`ruledSurface S`, such as the one of
`SymplecticGeometry.exists_diffeomorph_flatSphereBundle_ruledSurface`. Over a point `c`, read
through the chart of `SymplecticGeometry.Bundle.unitVectorsAtlas` at `c` and a chart of
`SymplecticGeometry.ruledSurfaceAtlas S` whose base set contains `c`, `Φ` is a diffeomorphism of
`OnePoint ℂ` (`Bundle.Trivialization.fiberDiffeomorph`). Either all of these preserve
`complexCurveOrientation ℂ (OnePoint ℂ)` at every point, or all of them reverse it at every
point: these are the fibre hypotheses of
`TauCeti.MapFiber.Atlas.IsOrientedCompatible.mpullback_diffeomorph_symm` and of
`IsOrientedCompatible.mpullback_diffeomorph_symm_of_isOrientationReversingAt`.
-/
theorem forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
    {S : ClosedConnectedOrientedSurface} (f : C^∞⟮𝓡 2, S; 𝓡 2, torus⟯)
    (Φ : flatSphereBundle.pullback f ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ ruledSurface S)
    (hΦ : ∀ y, ruledSurface.proj S (Φ y) = SymplecticGeometry.Bundle.UnitVectors.proj y) :
    (∀ b' c (hc' : c ∈ ((ruledSurfaceAtlas S).trivAt b').baseSet) v,
      Manifold.Orientation.IsOrientationPreservingAt (complexCurveOrientation ℂ (OnePoint ℂ))
        (complexCurveOrientation ℂ (OnePoint ℂ))
        (((Bundle.unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
          c).fiberDiffeomorph ((ruledSurfaceAtlas S).trivAt b')
          ((isContMDiff_unitVectorsAtlas f).isContMDiff_trivAt c)
          ((isContMDiff_ruledSurfaceAtlas S).isContMDiff_trivAt b') Φ hΦ
          ((Bundle.unitVectorsAtlas _).mem_baseSet_trivAt c) hc') v) ∨
    (∀ b' c (hc' : c ∈ ((ruledSurfaceAtlas S).trivAt b').baseSet) v,
      Manifold.Orientation.IsOrientationReversingAt (complexCurveOrientation ℂ (OnePoint ℂ))
        (complexCurveOrientation ℂ (OnePoint ℂ))
        (((Bundle.unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
          c).fiberDiffeomorph ((ruledSurfaceAtlas S).trivAt b')
          ((isContMDiff_unitVectorsAtlas f).isContMDiff_trivAt c)
          ((isContMDiff_ruledSurfaceAtlas S).isContMDiff_trivAt b') Φ hΦ
          ((Bundle.unitVectorsAtlas _).mem_baseSet_trivAt c) hc') v) := by
  have hH := hasStructureGroup_unitVectorsAtlas f
  have hH' := hasStructureGroup_ruledSurfaceAtlas S
  rw [diffPlus_eq_orientationPreservingSubgroup_complexCurveOrientation] at hH hH'
  -- The fibre map through the charts at `c` and `b'`, written out as a function.
  have hfib (b' c : S) (hc' : c ∈ ((ruledSurfaceAtlas S).trivAt b').baseSet) :=
    funext fun v ↦ Trivialization.fiberDiffeomorph_apply
      ((Bundle.unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt c)
      ((ruledSurfaceAtlas S).trivAt b') ((isContMDiff_unitVectorsAtlas f).isContMDiff_trivAt c)
      ((isContMDiff_ruledSurfaceAtlas S).isContMDiff_trivAt b') Φ hΦ
      ((Bundle.unitVectorsAtlas _).mem_baseSet_trivAt c) hc' v
  refine (hH.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt hH'
    (isContMDiff_unitVectorsAtlas f) (isContMDiff_ruledSurfaceAtlas S) Φ hΦ).imp
    (fun h b' c hc' v ↦ ?_) fun h b' c hc' v ↦ ?_
  · rw [hfib b' c hc']
    exact h c b' c ((Bundle.unitVectorsAtlas _).mem_baseSet_trivAt c) hc' v
  · rw [hfib b' c hc']
    exact h c b' c ((Bundle.unitVectorsAtlas _).mem_baseSet_trivAt c) hc' v

end flatSphereBundle.pullback

end SymplecticGeometry

end
