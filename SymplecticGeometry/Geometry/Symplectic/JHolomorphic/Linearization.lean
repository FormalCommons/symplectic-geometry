/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization

/-!
# The derivative of the half-normalized Cauchy–Riemann expression in coordinates

For maps `u : U → V` between normed spaces, `j : U →L[ℝ] U` and a field `J` of endomorphisms of
`V`, `SymplecticGeometry.normalizedCauchyRiemannDeriv j J u ξ x` is the derivative of
`u ↦ J(u x) ∘ CR(u) x / 2` in the direction `ξ`, where `CR` is Tau Ceti's coordinate
Cauchy–Riemann operator `TauCeti.cauchyRiemannOperator`. Besides Tau Ceti's linearization
`TauCeti.cauchyRiemannLinearization` of `CR`, it has a term from the derivative of `J(u x)`,
which vanishes where `CR(u) x = 0`; there it is Tau Ceti's
`TauCeti.normalizedCauchyRiemannLinearization`
(`SymplecticGeometry.normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization`). It is
real-linear in differentiable directions (`SymplecticGeometry.normalizedCauchyRiemannDeriv_add`,
`SymplecticGeometry.normalizedCauchyRiemannDeriv_smul`), and depends only on the germ of the
direction (`Filter.EventuallyEq.normalizedCauchyRiemannDeriv_eq`) and on that of the map
(`Filter.EventuallyEq.normalizedCauchyRiemannDeriv_eq_of_map`).

`SymplecticGeometry.fderiv_inv_two_smul_comp_cauchyRiemannOperator` shows that it is the
derivative along a jointly `C²` family of maps. Its proof is adapted from Tau Ceti's
`TauCeti.fderiv_normalizedCauchyRiemannOperator_apply`: the same differentiability steps, then
the product rule and Tau Ceti's `TauCeti.fderiv_cauchyRiemannOperator_apply`. The hypothesis that
the defect vanishes, and the step that uses `J² = -1`, are removed, so the term from the
derivative of `J(u x)` stays.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1.
-/

public section

noncomputable section

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap Filter
open scoped Topology

variable {P U V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The formula for the derivative of the half-normalized Cauchy–Riemann expression
`J(u) ∘ (du ∘ j - J(u) ∘ du) / 2` at a map `u : U → V` in the direction `ξ : U → V`, taken at
`x`, for a field `J` of endomorphisms of `V` (`fderiv_inv_two_smul_comp_cauchyRiemannOperator`):
`(dJ(u x)(ξ x) ∘ (du ∘ j - J(u x) ∘ du) + J(u x) ∘ D_u ξ) / 2`, where `D_u` is Tau Ceti's
`TauCeti.cauchyRiemannLinearization`. At a zero of the Cauchy–Riemann defect the first term
vanishes and this is Tau Ceti's `TauCeti.normalizedCauchyRiemannLinearization`
(`normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization`). -/
def normalizedCauchyRiemannDeriv (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V) (x : U) :
    U →L[ℝ] V :=
  (2⁻¹ : ℝ) • ((fderiv ℝ J (u x) (ξ x)).comp (cauchyRiemannOperator j J u x) +
    (J (u x)).comp (cauchyRiemannLinearization j J u ξ x))

/-- The definition of `normalizedCauchyRiemannDeriv`. -/
theorem normalizedCauchyRiemannDeriv_def (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V)
    (x : U) :
    normalizedCauchyRiemannDeriv j J u ξ x =
      (2⁻¹ : ℝ) • ((fderiv ℝ J (u x) (ξ x)).comp (cauchyRiemannOperator j J u x) +
        (J (u x)).comp (cauchyRiemannLinearization j J u ξ x)) :=
  (rfl)

/-- Evaluation of `normalizedCauchyRiemannDeriv` on a vector. -/
@[simp]
theorem normalizedCauchyRiemannDeriv_apply (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V)
    (x v : U) :
    normalizedCauchyRiemannDeriv j J u ξ x v =
      (2⁻¹ : ℝ) • (fderiv ℝ J (u x) (ξ x) (cauchyRiemannOperator j J u x v) +
        J (u x) (cauchyRiemannLinearization j J u ξ x v)) := by
  rw [normalizedCauchyRiemannDeriv_def, smul_apply, add_apply, comp_apply, comp_apply]

/-- At a zero of the Cauchy–Riemann defect, `normalizedCauchyRiemannDeriv` is Tau Ceti's
half-normalized linearization. -/
theorem normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {u : U → V} {x : U} (h : cauchyRiemannOperator j J u x = 0)
    (ξ : U → V) :
    normalizedCauchyRiemannDeriv j J u ξ x = normalizedCauchyRiemannLinearization j J u ξ x := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannLinearization_def, h, comp_zero,
    zero_add]

/-- `normalizedCauchyRiemannDeriv` is additive in differentiable directions. -/
@[simp]
theorem normalizedCauchyRiemannDeriv_add (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ η : U → V)
    (x : U) (hξ : DifferentiableAt ℝ ξ x) (hη : DifferentiableAt ℝ η x) :
    normalizedCauchyRiemannDeriv j J u (ξ + η) x =
      normalizedCauchyRiemannDeriv j J u ξ x + normalizedCauchyRiemannDeriv j J u η x := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannDeriv_def,
    normalizedCauchyRiemannDeriv_def, cauchyRiemannLinearization_add j J u ξ η x hξ hη,
    Pi.add_apply, map_add, add_comp, comp_add, ← smul_add]
  abel_nf

/-- `normalizedCauchyRiemannDeriv` respects real multiples of the direction. -/
@[simp]
theorem normalizedCauchyRiemannDeriv_smul (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V)
    (x : U) (c : ℝ) :
    normalizedCauchyRiemannDeriv j J u (c • ξ) x = c • normalizedCauchyRiemannDeriv j J u ξ x := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannDeriv_def,
    cauchyRiemannLinearization_smul, Pi.smul_apply, map_smul, smul_comp, comp_smul, ← smul_add,
    smul_comm]

/-- `normalizedCauchyRiemannDeriv` at `x` depends only on the germ of the direction at `x`. -/
theorem _root_.Filter.EventuallyEq.normalizedCauchyRiemannDeriv_eq {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {u ξ η : U → V} {x : U} (h : ξ =ᶠ[𝓝 x] η) :
    normalizedCauchyRiemannDeriv j J u ξ x = normalizedCauchyRiemannDeriv j J u η x := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannDeriv_def,
    h.cauchyRiemannLinearization_eq, h.self_of_nhds]

/-- `normalizedCauchyRiemannDeriv` at `x` depends only on the germ of the map at `x`. -/
theorem _root_.Filter.EventuallyEq.normalizedCauchyRiemannDeriv_eq_of_map {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {u u' : U → V} {x : U} (h : u =ᶠ[𝓝 x] u') (ξ : U → V) :
    normalizedCauchyRiemannDeriv j J u ξ x = normalizedCauchyRiemannDeriv j J u' ξ x := by
  ext v
  simp only [normalizedCauchyRiemannDeriv_apply, cauchyRiemannOperator_apply,
    cauchyRiemannLinearization_apply, h.fderiv_eq, h.self_of_nhds]

/-- **The derivative of the half-normalized Cauchy–Riemann expression along a family of maps.**
For a family `u q` of maps `U → V`, jointly `C²` near `(p, x)`, and a field `J` of endomorphisms
differentiable at `u p x`, the derivative at `p` in the direction `h` of
`q ↦ J(u q x) ∘ (d(u q) ∘ j - J(u q x) ∘ d(u q)) / 2`, taken at `x`, is
`normalizedCauchyRiemannDeriv` of `u p` in the direction `y ↦ ∂_h u q y` at `q = p`. Unlike
Tau Ceti's `TauCeti.fderiv_normalizedCauchyRiemannOperator_apply`, the defect of `u p` need not
vanish at `x`, and `J` need not square to `-1`. -/
theorem fderiv_inv_two_smul_comp_cauchyRiemannOperator (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u : P → U → V) (p : P) (x : U) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, x))
    (hJ : DifferentiableAt ℝ J (u p x)) (h : P) :
    fderiv ℝ (fun q ↦ (2⁻¹ : ℝ) • (J (u q x)).comp (cauchyRiemannOperator j J (u q) x)) p h =
      normalizedCauchyRiemannDeriv j J (u p) (fun y ↦ fderiv ℝ (u · y) p h) x := by
  have hup : DifferentiableAt ℝ (u · x) p := by
    exact (hu.differentiableAt (by norm_num)).comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x).differentiableAt
  have hJp : DifferentiableAt ℝ (Function.uncurry fun _ : P ↦ J) (p, u p x) :=
    hJ.comp (p, u p x) differentiableAt_snd
  have hcr := differentiableAt_cauchyRiemannOperator j (fun _ : P ↦ J) u p x hu hJp
  have hJu : DifferentiableAt ℝ (fun q ↦ J (u q x)) p := hJ.comp p hup
  rw [fderiv_fun_const_smul (hJu.clm_comp hcr), fderiv_clm_comp hJu hcr]
  ext v
  have hd := fderiv_cauchyRiemannOperator_apply j (fun _ : P ↦ J) u p x hu hJp h v
  simp only [fderiv_fun_const, zero_apply, sub_zero] at hd
  have hc : fderiv ℝ (fun q ↦ J (u q x)) p = (fderiv ℝ J (u p x)).comp (fderiv ℝ (u · x) p) :=
    fderiv_comp p hJ hup
  simp only [smul_apply, add_apply, comp_apply, compL_apply, flip_apply,
    normalizedCauchyRiemannDeriv_apply, hc, hd]
  rw [add_comm]


end SymplecticGeometry

end
