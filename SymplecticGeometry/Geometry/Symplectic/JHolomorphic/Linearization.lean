/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality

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
(`Filter.EventuallyEq.normalizedCauchyRiemannDeriv_eq_of_map`). It is Tau Ceti's
`TauCeti.normalizedCauchyRiemannLinearization` plus a term that depends on the direction only
through its value at `x`
(`SymplecticGeometry.normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization_add`).

`SymplecticGeometry.fderiv_inv_two_smul_comp_cauchyRiemannOperator` shows that it is the
derivative along a jointly `C²` family of maps, along which the expression is differentiable
(`SymplecticGeometry.differentiableAt_inv_two_smul_comp_cauchyRiemannOperator`). Its proof is
adapted from Tau Ceti's `TauCeti.fderiv_normalizedCauchyRiemannOperator_apply`: the same
differentiability steps, then the product rule and Tau Ceti's
`TauCeti.fderiv_cauchyRiemannOperator_apply`. The hypothesis that the defect vanishes, and the
step that uses `J² = -1`, are removed, so the term from the derivative of `J(u x)` stays.

Under changes of coordinates it transforms as follows. Under a `C²` target map `Φ` whose
differential intertwines the endomorphism fields, it is carried by `dΦ`, up to the second
derivative of `Φ` applied to `J(u x) ∘ CR(u) x / 2`
(`SymplecticGeometry.normalizedCauchyRiemannDeriv_comp`). Under a source map whose differential
intertwines the source endomorphisms, it is composed with that differential
(`SymplecticGeometry.normalizedCauchyRiemannDeriv_comp_right`).

`SymplecticGeometry.inhomogeneousCauchyRiemannDeriv j J ν u ξ x` adds to it the derivative of
`ν x` at `u x` in the direction `ξ x`, for an inhomogeneous term `ν : U → V → (U →L[ℝ] V)` in
coordinates: it linearizes the inhomogeneous equation `J(u) ∘ CR(u) / 2 + ν(·, u) = 0`
(`SymplecticGeometry.fderiv_inv_two_smul_comp_cauchyRiemannOperator_add`). It is real-linear in
differentiable directions, and depends only on the germs of the direction
(`Filter.EventuallyEq.inhomogeneousCauchyRiemannDeriv_eq`) and of the map
(`Filter.EventuallyEq.inhomogeneousCauchyRiemannDeriv_eq_of_map`). At a
solution, the change of `ν` under a target map cancels the second-derivative term above, so it is
carried by `dΦ` (`SymplecticGeometry.inhomogeneousCauchyRiemannDeriv_comp`). Under a source map
it is composed with the differential, at every point
(`SymplecticGeometry.inhomogeneousCauchyRiemannDeriv_comp_right`). If `ν x y` is complex
antilinear for `j` and `J y`, then at a solution it is complex antilinear for `j` and `J(u x)`
(`SymplecticGeometry.isComplexAntilinear_inhomogeneousCauchyRiemannDeriv`): the equation makes
the complex linear parts of the term from the derivative of `J(u x)` and of the derivative of
`ν x` cancel.

`ContDiffAt.contDiffAt_normalizedCauchyRiemannDeriv` and
`ContDiffAt.contDiffAt_inhomogeneousCauchyRiemannDeriv` give their regularity, with that of the
defect, `ContDiffAt.contDiffAt_cauchyRiemannOperator`: `Cⁿ` where the
data are `Cⁿ⁺¹`. The first adapts Tau Ceti's
`ContDiffAt.contDiffAt_normalizedCauchyRiemannLinearization`, which it uses, with the regularity
of the term from the derivative of `J(u x)` added.

The proof of `SymplecticGeometry.normalizedCauchyRiemannDeriv_comp_apply` is adapted from Tau
Ceti's `TauCeti.cauchyRiemannLinearization_comp_apply`: it differentiates the intertwining
identity of `dΦ` in the same way, here applied to the defect, and then uses that lemma itself and
`TauCeti.cauchyRiemannOperator_comp`. The source changes follow Tau Ceti's
`TauCeti.normalizedCauchyRiemannLinearization_comp_right`, and
`SymplecticGeometry.inhomogeneousCauchyRiemannDeriv_comp` follows
`TauCeti.normalizedCauchyRiemannLinearization_comp_of_cauchyRiemannOperator_eq_zero`, with the
inhomogeneous equation in place of the vanishing of the defect.
`SymplecticGeometry.isComplexAntilinear_inhomogeneousCauchyRiemannDeriv` extends the proof of
`TauCeti.isComplexAntilinear_cauchyRiemannLinearization` by the derivative of the antilinearity
of `ν x`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1 and Proposition 3.1.1; Section 8.1 for the inhomogeneous equation.
-/

public section

noncomputable section

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap Filter
open scoped Topology

variable {P U V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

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

/-- `normalizedCauchyRiemannDeriv` is Tau Ceti's half-normalized linearization plus half of
`dJ(u x)(ξ x) ∘ CR(u) x`, a term that sees the direction only through its value at `x`. -/
theorem normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization_add
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V) (x : U) :
    normalizedCauchyRiemannDeriv j J u ξ x = normalizedCauchyRiemannLinearization j J u ξ x +
      (2⁻¹ : ℝ) • (fderiv ℝ J (u x) (ξ x)).comp (cauchyRiemannOperator j J u x) := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannLinearization_def, smul_add,
    add_comm]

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

/-- For a family `u q` of maps `U → V`, jointly `C²` near `(p, x)`, and a field `J` of
endomorphisms differentiable at `u p x`, the expression
`q ↦ J(u q x) ∘ (d(u q) ∘ j - J(u q x) ∘ d(u q)) / 2`, taken at `x`, is differentiable at `p`. -/
theorem differentiableAt_inv_two_smul_comp_cauchyRiemannOperator (j : U →L[ℝ] U)
    (J : V → V →L[ℝ] V) (u : P → U → V) (p : P) (x : U)
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, x)) (hJ : DifferentiableAt ℝ J (u p x)) :
    DifferentiableAt ℝ (fun q ↦ (2⁻¹ : ℝ) • (J (u q x)).comp (cauchyRiemannOperator j J (u q) x))
      p :=
  ((hJ.comp p (hu.uncurry_right.differentiableAt (by norm_num))).clm_comp
    (differentiableAt_cauchyRiemannOperator j (fun _ : P ↦ J) u p x hu
      (hJ.comp (p, u p x) differentiableAt_snd))).fun_const_smul _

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
  have hup : DifferentiableAt ℝ (u · x) p := hu.uncurry_right.differentiableAt (by norm_num)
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


/-! ### Changes of coordinates -/

/-- **Change of target coordinates, evaluated form.** Let `Φ : V → W` be `C²` at `u x`, with
`dΦ` intertwining `J` and `K` near `u x`. Then `normalizedCauchyRiemannDeriv` of `Φ ∘ u` in the
pushed-forward direction `y ↦ dΦ(u y)(ξ y)`, applied to `v`, is `dΦ(u x)` applied to that of `u`
in the direction `ξ`, plus the second derivative `d²Φ(u x)(ξ x)` applied to
`J(u x)(CR(u) x v) / 2`. -/
theorem normalizedCauchyRiemannDeriv_comp_apply (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (K : W → W →L[ℝ] W) (u ξ : U → V) (Φ : V → W) (x v : U) (hu : DifferentiableAt ℝ u x)
    (hξ : DifferentiableAt ℝ ξ x) (hΦ : ContDiffAt ℝ 2 Φ (u x))
    (hJ : DifferentiableAt ℝ J (u x)) (hK : DifferentiableAt ℝ K (Φ (u x)))
    (hJK : ∀ᶠ y in 𝓝 (u x), (fderiv ℝ Φ y).comp (J y) = (K (Φ y)).comp (fderiv ℝ Φ y)) :
    normalizedCauchyRiemannDeriv j K (Φ ∘ u) (fun y ↦ fderiv ℝ Φ (u y) (ξ y)) x v =
      fderiv ℝ Φ (u x) (normalizedCauchyRiemannDeriv j J u ξ x v) +
        fderiv ℝ (fderiv ℝ Φ) (u x) (ξ x)
          ((2⁻¹ : ℝ) • J (u x) (cauchyRiemannOperator j J u x v)) := by
  have hdΦ := (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΦu := hΦ.differentiableAt (by norm_num)
  -- Differentiate the intertwining identity, applied to the defect, in the direction `ξ x`.
  have hleft := (hdΦ.hasFDerivAt.clm_apply
    (hJ.hasFDerivAt.clm_apply
      (hasFDerivAt_const (x := u x) (cauchyRiemannOperator j J u x v)))).fderiv
  have hright := ((hK.hasFDerivAt.comp (u x) hΦu.hasFDerivAt).clm_apply
    (hdΦ.hasFDerivAt.clm_apply
      (hasFDerivAt_const (x := u x) (cauchyRiemannOperator j J u x v)))).fderiv
  have heq : (fun z ↦ fderiv ℝ Φ z (J z (cauchyRiemannOperator j J u x v))) =ᶠ[𝓝 (u x)]
      (fun z ↦ K (Φ z) (fderiv ℝ Φ z (cauchyRiemannOperator j J u x v))) := by
    filter_upwards [hJK] with z hz
    exact congrArg (fun L : V →L[ℝ] W ↦ L (cauchyRiemannOperator j J u x v)) hz
  have ht := congrArg (fun L : V →L[ℝ] W ↦ L (ξ x))
    (hleft.symm.trans (heq.fderiv_eq.trans hright))
  simp only [add_apply, comp_apply, flip_apply, zero_apply, map_zero, zero_add,
    Function.comp_apply] at ht
  have hbase := congrArg (fun L : V →L[ℝ] W ↦ L (cauchyRiemannLinearization j J u ξ x v))
    hJK.self_of_nhds
  simp only [comp_apply] at hbase
  rw [normalizedCauchyRiemannDeriv_apply, normalizedCauchyRiemannDeriv_apply,
    cauchyRiemannOperator_comp j J K u Φ x hu hΦu hJK.self_of_nhds,
    cauchyRiemannLinearization_comp_apply j J K u ξ Φ x v hu hξ hΦ hJ hK hJK]
  simp only [Function.comp_apply, comp_apply, map_add, map_smul, ← hbase]
  linear_combination (norm := module) (-2⁻¹ : ℝ) • ht

/-- **Change of target coordinates.** Let `Φ : V → W` be `C²` at `u x`, with `dΦ` intertwining
`J` and `K` near `u x`. Then `normalizedCauchyRiemannDeriv` of `Φ ∘ u` in the pushed-forward
direction `y ↦ dΦ(u y)(ξ y)` is `dΦ(u x)` composed with that of `u` in the direction `ξ`, plus
`d²Φ(u x)(ξ x)` composed with `J(u x) ∘ CR(u) x / 2`. Unlike Tau Ceti's
`TauCeti.normalizedCauchyRiemannLinearization_comp_of_cauchyRiemannOperator_eq_zero`, the defect
`CR(u) x` need not vanish. -/
theorem normalizedCauchyRiemannDeriv_comp (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (K : W → W →L[ℝ] W) (u ξ : U → V) (Φ : V → W) (x : U) (hu : DifferentiableAt ℝ u x)
    (hξ : DifferentiableAt ℝ ξ x) (hΦ : ContDiffAt ℝ 2 Φ (u x))
    (hJ : DifferentiableAt ℝ J (u x)) (hK : DifferentiableAt ℝ K (Φ (u x)))
    (hJK : ∀ᶠ y in 𝓝 (u x), (fderiv ℝ Φ y).comp (J y) = (K (Φ y)).comp (fderiv ℝ Φ y)) :
    normalizedCauchyRiemannDeriv j K (Φ ∘ u) (fun y ↦ fderiv ℝ Φ (u y) (ξ y)) x =
      (fderiv ℝ Φ (u x)).comp (normalizedCauchyRiemannDeriv j J u ξ x) +
        (fderiv ℝ (fderiv ℝ Φ) (u x) (ξ x)).comp
          ((2⁻¹ : ℝ) • (J (u x)).comp (cauchyRiemannOperator j J u x)) := by
  ext v
  rw [normalizedCauchyRiemannDeriv_comp_apply j J K u ξ Φ x v hu hξ hΦ hJ hK hJK, add_apply,
    comp_apply, comp_apply, smul_apply, comp_apply]

section Source

variable {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℝ U']

/-- **Change of source coordinates.** If the differential of `ψ : U' → U` at `y` intertwines
`j'` and `j`, then `normalizedCauchyRiemannDeriv` of `u ∘ ψ` in the direction `ξ ∘ ψ` at `y` is
that of `u` in the direction `ξ` at `ψ y`, composed with `dψ y`. The differential need not be
invertible. -/
theorem normalizedCauchyRiemannDeriv_comp_right (j' : U' →L[ℝ] U') (j : U →L[ℝ] U)
    (J : V → V →L[ℝ] V) (u ξ : U → V) (ψ : U' → U) (y : U')
    (hu : DifferentiableAt ℝ u (ψ y)) (hξ : DifferentiableAt ℝ ξ (ψ y))
    (hψ : DifferentiableAt ℝ ψ y) (hj : (fderiv ℝ ψ y).comp j' = j.comp (fderiv ℝ ψ y)) :
    normalizedCauchyRiemannDeriv j' J (u ∘ ψ) (ξ ∘ ψ) y =
      (normalizedCauchyRiemannDeriv j J u ξ (ψ y)).comp (fderiv ℝ ψ y) := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannDeriv_def,
    cauchyRiemannOperator_comp_right j' j J u ψ y hu hψ hj,
    cauchyRiemannLinearization_comp_right j' j J u ξ ψ y hu hξ hψ hj, smul_comp, add_comp,
    comp_assoc, comp_assoc, Function.comp_apply, Function.comp_apply]

end Source

/-! ### The linearization of the inhomogeneous equation -/

/-- The coordinate linearization of the inhomogeneous Cauchy–Riemann equation
`J(u) ∘ (du ∘ j - J(u) ∘ du) / 2 + ν(·, u) = 0`, for an inhomogeneous term
`ν : U → V → (U →L[ℝ] V)` in coordinates: at `x`, in the direction `ξ`, it is
`normalizedCauchyRiemannDeriv j J u ξ x` plus the derivative of `ν x` at `u x` in the direction
`ξ x` (`fderiv_inv_two_smul_comp_cauchyRiemannOperator_add`). -/
def inhomogeneousCauchyRiemannDeriv (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (ν : U → V → U →L[ℝ] V) (u ξ : U → V) (x : U) : U →L[ℝ] V :=
  normalizedCauchyRiemannDeriv j J u ξ x + fderiv ℝ (ν x) (u x) (ξ x)

/-- The definition of `inhomogeneousCauchyRiemannDeriv`. -/
theorem inhomogeneousCauchyRiemannDeriv_def (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (ν : U → V → U →L[ℝ] V) (u ξ : U → V) (x : U) :
    inhomogeneousCauchyRiemannDeriv j J ν u ξ x =
      normalizedCauchyRiemannDeriv j J u ξ x + fderiv ℝ (ν x) (u x) (ξ x) :=
  (rfl)

/-- Evaluation of `inhomogeneousCauchyRiemannDeriv` on a vector. -/
@[simp]
theorem inhomogeneousCauchyRiemannDeriv_apply (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (ν : U → V → U →L[ℝ] V) (u ξ : U → V) (x v : U) :
    inhomogeneousCauchyRiemannDeriv j J ν u ξ x v =
      normalizedCauchyRiemannDeriv j J u ξ x v + fderiv ℝ (ν x) (u x) (ξ x) v := by
  rw [inhomogeneousCauchyRiemannDeriv_def, add_apply]

/-- Without inhomogeneous term, `inhomogeneousCauchyRiemannDeriv` is
`normalizedCauchyRiemannDeriv`. -/
@[simp]
theorem inhomogeneousCauchyRiemannDeriv_zero (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u ξ : U → V) (x : U) :
    inhomogeneousCauchyRiemannDeriv j J 0 u ξ x = normalizedCauchyRiemannDeriv j J u ξ x := by
  rw [inhomogeneousCauchyRiemannDeriv_def, Pi.zero_apply, fderiv_zero,
    Pi.zero_apply, zero_apply, add_zero]

/-- `inhomogeneousCauchyRiemannDeriv` is additive in differentiable directions. -/
@[simp]
theorem inhomogeneousCauchyRiemannDeriv_add (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (ν : U → V → U →L[ℝ] V) (u ξ η : U → V) (x : U) (hξ : DifferentiableAt ℝ ξ x)
    (hη : DifferentiableAt ℝ η x) :
    inhomogeneousCauchyRiemannDeriv j J ν u (ξ + η) x =
      inhomogeneousCauchyRiemannDeriv j J ν u ξ x +
        inhomogeneousCauchyRiemannDeriv j J ν u η x := by
  rw [inhomogeneousCauchyRiemannDeriv_def, inhomogeneousCauchyRiemannDeriv_def,
    inhomogeneousCauchyRiemannDeriv_def, normalizedCauchyRiemannDeriv_add j J u ξ η x hξ hη,
    Pi.add_apply, map_add]
  abel

/-- `inhomogeneousCauchyRiemannDeriv` respects real multiples of the direction. -/
@[simp]
theorem inhomogeneousCauchyRiemannDeriv_smul (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (ν : U → V → U →L[ℝ] V) (u ξ : U → V) (x : U) (c : ℝ) :
    inhomogeneousCauchyRiemannDeriv j J ν u (c • ξ) x =
      c • inhomogeneousCauchyRiemannDeriv j J ν u ξ x := by
  rw [inhomogeneousCauchyRiemannDeriv_def, inhomogeneousCauchyRiemannDeriv_def,
    normalizedCauchyRiemannDeriv_smul, Pi.smul_apply, map_smul, smul_add]

/-- `inhomogeneousCauchyRiemannDeriv` at `x` depends only on the germ of the direction at
`x`. -/
theorem _root_.Filter.EventuallyEq.inhomogeneousCauchyRiemannDeriv_eq {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {ν : U → V → U →L[ℝ] V} {u ξ η : U → V} {x : U} (h : ξ =ᶠ[𝓝 x] η) :
    inhomogeneousCauchyRiemannDeriv j J ν u ξ x = inhomogeneousCauchyRiemannDeriv j J ν u η x := by
  rw [inhomogeneousCauchyRiemannDeriv_def, inhomogeneousCauchyRiemannDeriv_def,
    h.normalizedCauchyRiemannDeriv_eq, h.self_of_nhds]

/-- `inhomogeneousCauchyRiemannDeriv` at `x` depends only on the germ of the map at `x`. -/
theorem _root_.Filter.EventuallyEq.inhomogeneousCauchyRiemannDeriv_eq_of_map {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {ν : U → V → U →L[ℝ] V} {u u' : U → V} {x : U} (h : u =ᶠ[𝓝 x] u')
    (ξ : U → V) :
    inhomogeneousCauchyRiemannDeriv j J ν u ξ x = inhomogeneousCauchyRiemannDeriv j J ν u' ξ x := by
  rw [inhomogeneousCauchyRiemannDeriv_def, inhomogeneousCauchyRiemannDeriv_def,
    h.normalizedCauchyRiemannDeriv_eq_of_map, h.self_of_nhds]

/-- **At a solution of the inhomogeneous equation the linearization is complex antilinear.** Let
`j² = -1`, let `J` square to `-1` near `u x`, and let `ν x y` be complex antilinear for `j` and
`J y` for `y` near `u x`, with `J` and `ν x` differentiable at `u x`. If
`J(u x) ∘ CR(u) x / 2 + ν x (u x) = 0`, then `inhomogeneousCauchyRiemannDeriv j J ν u ξ x` is
complex antilinear for `j` and `J(u x)`, for every direction `ξ`. The complex linear parts of the
terms with `dJ(ξ x)` in `normalizedCauchyRiemannDeriv` and of the derivative of `ν x` cancel by the
equation. For `ν = 0` this is Tau Ceti's `TauCeti.isComplexAntilinear_cauchyRiemannLinearization`,
whose proof this one extends. -/
theorem isComplexAntilinear_inhomogeneousCauchyRiemannDeriv {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {ν : U → V → U →L[ℝ] V} {u : U → V} (ξ : U → V) {x : U}
    (hj : ∀ v, j (j v) = -v) (hJ : ∀ᶠ y in 𝓝 (u x), ∀ v, J y (J y v) = -v)
    (hJd : DifferentiableAt ℝ J (u x)) (hνd : DifferentiableAt ℝ (ν x) (u x))
    (hν : ∀ᶠ y in 𝓝 (u x), ∀ v, ν x y (j v) = -J y (ν x y v))
    (hu : (2⁻¹ : ℝ) • (J (u x)).comp (cauchyRiemannOperator j J u x) + ν x (u x) = 0) :
    IsComplexAntilinear j.toLinearMap (J (u x)).toLinearMap
      (inhomogeneousCauchyRiemannDeriv j J ν u ξ x).toLinearMap := by
  have hJ0 : ∀ w, J (u x) (J (u x) w) = -w := hJ.self_of_nhds
  have hA : ∀ w, fderiv ℝ J (u x) (ξ x) (J (u x) w) = -J (u x) (fderiv ℝ J (u x) (ξ x) w) :=
    fderiv_apply_apply_eq_neg_of_eventually_sq hJ (ξ x)
  -- The derivative of the antilinearity of `ν x y` in `y`, in the direction `ξ x`.
  have hB : ∀ v, fderiv ℝ (ν x) (u x) (ξ x) (j v) =
      -fderiv ℝ J (u x) (ξ x) (ν x (u x) v) - J (u x) (fderiv ℝ (ν x) (u x) (ξ x) v) := by
    intro v
    have h2 := (hJd.hasFDerivAt.clm_apply
      (by simpa using hνd.hasFDerivAt.clm_apply (hasFDerivAt_const v (u x)))).fun_neg
    have he : (fun y ↦ ν x y (j v)) =ᶠ[𝓝 (u x)] fun y ↦ -J y (ν x y v) := hν.mono fun y hy ↦ hy v
    rw [← fderiv_clm_apply_const_apply hνd (j v), he.fderiv_eq, h2.fderiv]
    simp only [neg_apply, add_apply, comp_apply, flip_apply]
    abel
  have hE : ∀ v, ν x (u x) v = -((2⁻¹ : ℝ) • J (u x) (cauchyRiemannOperator j J u x v)) := by
    intro v
    have h := congrArg (fun L ↦ L v) hu
    simp only [add_apply, smul_apply, comp_apply, zero_apply] at h
    exact eq_neg_of_add_eq_zero_right h
  apply isComplexAntilinear_of_apply
  intro v
  simp only [ContinuousLinearMap.coe_coe, inhomogeneousCauchyRiemannDeriv_apply,
    normalizedCauchyRiemannDeriv_apply, hB, hE, cauchyRiemannOperator_apply,
    cauchyRiemannLinearization_apply, map_add, map_sub, map_neg, map_smul, hj, hJ0, hA]
  module

/-- **The derivative of the inhomogeneous Cauchy–Riemann expression along a family of maps.**
For a family `u q` of maps `U → V`, jointly `C²` near `(p, x)`, a field `J` of endomorphisms
differentiable at `u p x`, and an inhomogeneous term `ν` with `ν x` differentiable at `u p x`, the
derivative at `p` in the direction `h` of `q ↦ J(u q x) ∘ CR(u q) x / 2 + ν x (u q x)` is
`inhomogeneousCauchyRiemannDeriv` of `u p` in the direction `y ↦ ∂_h u q y` at `q = p`. -/
theorem fderiv_inv_two_smul_comp_cauchyRiemannOperator_add (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (ν : U → V → U →L[ℝ] V) (u : P → U → V) (p : P) (x : U)
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, x)) (hJ : DifferentiableAt ℝ J (u p x))
    (hν : DifferentiableAt ℝ (ν x) (u p x)) (h : P) :
    fderiv ℝ (fun q ↦ (2⁻¹ : ℝ) • (J (u q x)).comp (cauchyRiemannOperator j J (u q) x) +
        ν x (u q x)) p h =
      inhomogeneousCauchyRiemannDeriv j J ν (u p) (fun y ↦ fderiv ℝ (u · y) p h) x := by
  have hup : DifferentiableAt ℝ (u · x) p := hu.uncurry_right.differentiableAt (by norm_num)
  have hs := differentiableAt_inv_two_smul_comp_cauchyRiemannOperator j J u p x hu hJ
  have hνu : DifferentiableAt ℝ (fun q ↦ ν x (u q x)) p := hν.comp p hup
  rw [fderiv_fun_add hs hνu, add_apply,
    fderiv_inv_two_smul_comp_cauchyRiemannOperator j J u p x hu hJ h,
    inhomogeneousCauchyRiemannDeriv_def, fderiv_fun_comp p hν hup, comp_apply]

/-- **Change of target coordinates at a solution.** Let `Φ : V → W` be `C²` at `u x`, with `dΦ`
intertwining `J` and `K` near `u x`, and let the inhomogeneous terms satisfy
`ν' x (Φ y) = dΦ(y) ∘ ν x y` for `y` near `u x`. If `u` solves the inhomogeneous equation
`J(u x) ∘ CR(u) x / 2 + ν x (u x) = 0` at `x`, then `inhomogeneousCauchyRiemannDeriv` for `K`,
`ν'` and `Φ ∘ u` in the direction `y ↦ dΦ(u y)(ξ y)` is `dΦ(u x)` composed with that for `J`,
`ν` and `u` in the direction `ξ`. -/
theorem inhomogeneousCauchyRiemannDeriv_comp (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (K : W → W →L[ℝ] W) (ν : U → V → U →L[ℝ] V) (ν' : U → W → U →L[ℝ] W) (u ξ : U → V)
    (Φ : V → W) (x : U) (hu : DifferentiableAt ℝ u x) (hξ : DifferentiableAt ℝ ξ x)
    (hΦ : ContDiffAt ℝ 2 Φ (u x)) (hJ : DifferentiableAt ℝ J (u x))
    (hK : DifferentiableAt ℝ K (Φ (u x)))
    (hJK : ∀ᶠ y in 𝓝 (u x), (fderiv ℝ Φ y).comp (J y) = (K (Φ y)).comp (fderiv ℝ Φ y))
    (hν : DifferentiableAt ℝ (ν x) (u x)) (hν' : DifferentiableAt ℝ (ν' x) (Φ (u x)))
    (hνν' : ∀ᶠ y in 𝓝 (u x), ν' x (Φ y) = (fderiv ℝ Φ y).comp (ν x y))
    (hsol : (2⁻¹ : ℝ) • (J (u x)).comp (cauchyRiemannOperator j J u x) + ν x (u x) = 0) :
    inhomogeneousCauchyRiemannDeriv j K ν' (Φ ∘ u) (fun y ↦ fderiv ℝ Φ (u y) (ξ y)) x =
      (fderiv ℝ Φ (u x)).comp (inhomogeneousCauchyRiemannDeriv j J ν u ξ x) := by
  have hdΦ := (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΦu := hΦ.differentiableAt (by norm_num)
  -- Differentiate the transformation rule of the inhomogeneous terms in the direction `ξ x`.
  have hc : fderiv ℝ (ν' x ∘ Φ) (u x) = (fderiv ℝ (ν' x) (Φ (u x))).comp (fderiv ℝ Φ (u x)) :=
    fderiv_comp (u x) hν' hΦu
  rw [(show ν' x ∘ Φ =ᶠ[𝓝 (u x)] fun y ↦ (fderiv ℝ Φ y).comp (ν x y) from hνν').fderiv_eq,
    (hdΦ.hasFDerivAt.clm_comp hν.hasFDerivAt).fderiv] at hc
  have ht := congrArg (fun L : V →L[ℝ] U →L[ℝ] W ↦ L (ξ x)) hc
  simp only [add_apply, comp_apply, compL_apply, flip_apply] at ht
  -- The second-derivative terms add up to `d²Φ(u x)(ξ x)` applied to the equation.
  have h0 := congrArg ((fderiv ℝ (fderiv ℝ Φ) (u x) (ξ x)).comp) hsol
  rw [comp_add, comp_zero] at h0
  rw [inhomogeneousCauchyRiemannDeriv_def, inhomogeneousCauchyRiemannDeriv_def,
    normalizedCauchyRiemannDeriv_comp j J K u ξ Φ x hu hξ hΦ hJ hK hJK, Function.comp_apply,
    ← ht, comp_add, ← sub_eq_zero, ← h0]
  abel

section Source

variable {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℝ U']

/-- **Change of source coordinates.** If the differential of `ψ : U' → U` at `y` intertwines
`j'` and `j`, and the inhomogeneous terms satisfy `ν' y w = ν (ψ y) w ∘ dψ y` for `w` near
`u (ψ y)`, then `inhomogeneousCauchyRiemannDeriv` for `j'`, `ν'` and `u ∘ ψ` in the direction
`ξ ∘ ψ` at `y` is that for `j`, `ν` and `u` in the direction `ξ` at `ψ y`, composed with
`dψ y`. No equation needs to hold. -/
theorem inhomogeneousCauchyRiemannDeriv_comp_right (j' : U' →L[ℝ] U') (j : U →L[ℝ] U)
    (J : V → V →L[ℝ] V) (ν : U → V → U →L[ℝ] V) (ν' : U' → V → U' →L[ℝ] V) (u ξ : U → V)
    (ψ : U' → U) (y : U') (hu : DifferentiableAt ℝ u (ψ y)) (hξ : DifferentiableAt ℝ ξ (ψ y))
    (hψ : DifferentiableAt ℝ ψ y) (hj : (fderiv ℝ ψ y).comp j' = j.comp (fderiv ℝ ψ y))
    (hν : DifferentiableAt ℝ (ν (ψ y)) (u (ψ y)))
    (hνν' : ∀ᶠ w in 𝓝 (u (ψ y)), ν' y w = (ν (ψ y) w).comp (fderiv ℝ ψ y)) :
    inhomogeneousCauchyRiemannDeriv j' J ν' (u ∘ ψ) (ξ ∘ ψ) y =
      (inhomogeneousCauchyRiemannDeriv j J ν u ξ (ψ y)).comp (fderiv ℝ ψ y) := by
  have hc : fderiv ℝ (ν' y) (u (ψ y)) =
      ((compL ℝ U' U V).flip (fderiv ℝ ψ y)).comp (fderiv ℝ (ν (ψ y)) (u (ψ y))) := by
    rw [(show ν' y =ᶠ[𝓝 (u (ψ y))] ((compL ℝ U' U V).flip (fderiv ℝ ψ y)) ∘ ν (ψ y) from
      hνν').fderiv_eq, fderiv_comp _ (ContinuousLinearMap.differentiableAt _) hν,
      ContinuousLinearMap.fderiv]
  rw [inhomogeneousCauchyRiemannDeriv_def, inhomogeneousCauchyRiemannDeriv_def,
    normalizedCauchyRiemannDeriv_comp_right j' j J u ξ ψ y hu hξ hψ hj, Function.comp_apply,
    Function.comp_apply, hc, add_comp, comp_apply, flip_apply, compL_apply]

end Source

section Regularity

/-- **Regularity of the Cauchy–Riemann defect.** If the map `u` is `Cⁿ⁺¹` at `x` and the field
`J` is `Cⁿ` at `u x`, then Tau Ceti's `TauCeti.cauchyRiemannOperator j J u` is `Cⁿ` at `x`. -/
theorem _root_.ContDiffAt.contDiffAt_cauchyRiemannOperator {n : WithTop ℕ∞} {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {u : U → V} {x : U} (hu : ContDiffAt ℝ (n + 1) u x)
    (hJ : ContDiffAt ℝ n J (u x)) :
    ContDiffAt ℝ n (cauchyRiemannOperator j J u) x := by
  have hdu := hu.fderiv_right le_rfl
  refine ((hdu.clm_comp (contDiffAt_const (c := j))).sub
    ((hJ.comp x (hu.of_le le_self_add)).clm_comp hdu)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  ext v
  simp [cauchyRiemannOperator_apply]

/-- **Regularity of `normalizedCauchyRiemannDeriv`.** If the map `u` and the direction `ξ` are
`Cⁿ⁺¹` at `x`, and the field `J` is `Cⁿ⁺¹` at `u x`, then `normalizedCauchyRiemannDeriv j J u ξ`
is `Cⁿ` at `x`. -/
theorem _root_.ContDiffAt.contDiffAt_normalizedCauchyRiemannDeriv {n : WithTop ℕ∞}
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V} {u ξ : U → V} {x : U}
    (hu : ContDiffAt ℝ (n + 1) u x) (hξ : ContDiffAt ℝ (n + 1) ξ x)
    (hJ : ContDiffAt ℝ (n + 1) J (u x)) :
    ContDiffAt ℝ n (normalizedCauchyRiemannDeriv j J u ξ) x := by
  have hn : n ≤ n + 1 := le_self_add
  have hdJ := (hJ.fderiv_right le_rfl).comp x (hu.of_le hn)
  have hCR : ContDiffAt ℝ n (cauchyRiemannOperator j J u) x :=
    hu.contDiffAt_cauchyRiemannOperator (hJ.of_le hn)
  refine ((hu.contDiffAt_normalizedCauchyRiemannLinearization (j := j) hξ hJ).add
    (((hdJ.clm_apply (hξ.of_le hn)).clm_comp hCR).const_smul (2⁻¹ : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  exact normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization_add j J u ξ y

/-- **Regularity of `inhomogeneousCauchyRiemannDeriv`.** If the map `u` and the direction `ξ`
are `Cⁿ⁺¹` at `x`, the field `J` is `Cⁿ⁺¹` at `u x`, and the inhomogeneous term `ν` is jointly
`Cⁿ⁺¹` at `(x, u x)`, then `inhomogeneousCauchyRiemannDeriv j J ν u ξ` is `Cⁿ` at `x`. -/
theorem _root_.ContDiffAt.contDiffAt_inhomogeneousCauchyRiemannDeriv {n : WithTop ℕ∞}
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V} {ν : U → V → U →L[ℝ] V} {u ξ : U → V} {x : U}
    (hu : ContDiffAt ℝ (n + 1) u x) (hξ : ContDiffAt ℝ (n + 1) ξ x)
    (hJ : ContDiffAt ℝ (n + 1) J (u x))
    (hν : ContDiffAt ℝ (n + 1) (Function.uncurry ν) (x, u x)) :
    ContDiffAt ℝ n (inhomogeneousCauchyRiemannDeriv j J ν u ξ) x := by
  have hn : n ≤ n + 1 := le_self_add
  have hdν : ContDiffAt ℝ n (fun y ↦ fderiv ℝ (ν y) (u y)) x := hν.fderiv (hu.of_le hn) le_rfl
  refine ((hu.contDiffAt_normalizedCauchyRiemannDeriv (j := j) hξ hJ).add
    (hdν.clm_apply (hξ.of_le hn))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact inhomogeneousCauchyRiemannDeriv_def j J ν u ξ y

end Regularity

end SymplecticGeometry

end
