/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Complex

/-!
# Elementary properties of the phase form of a section

Tau Ceti's `CovariantDerivative.phaseForm` gives, for a connection `∇` on a real vector bundle `V`
with fibre inner products, a field `J` of endomorphisms of `V` and a section `u`, the real
one-form `θ(v) = ⟪J u, ∇_v u⟫`. This file adds a few general facts about it.

* It vanishes at a zero of `u` (`CovariantDerivative.phaseForm_of_eq_zero`).
* At a point where `u` is differentiable, it depends only on the germ of `u`
  (`CovariantDerivative.phaseForm_congr_of_eventuallyEq`), by Tau Ceti's
  `IsCovariantDerivativeOn.congr_of_eventuallyEq_of_mem`, and it does not change when `u` is
  replaced by `-u` (`CovariantDerivative.phaseForm_neg`), or by `c • u` for a real function `c`
  that is `1` near the point or `-1` near it
  (`CovariantDerivative.phaseForm_smul_of_eventuallyEq_one_or_neg_one`).
* For a constant field `J = c • id`, such as multiplication by `i` on a complex bundle, its value
  is `⟪c • u, ∇_v u⟫` (`CovariantDerivative.phaseForm_smul_id_apply`).
* On a complex bundle with a complex linear `∇` (`TauCeti.IsComplexLinearOperator`), the phase
  form for multiplication by `i` of `exp (i θ) • u`, for a real function `θ`, is that of `u` plus
  `‖u‖ ^ 2 dθ` (`CovariantDerivative.phaseForm_exp_mul_I_smul`), so plus `dθ` at a point where
  `‖u‖ = 1` (`CovariantDerivative.phaseForm_exp_mul_I_smul_of_norm_eq_one`). This rests on
  `IsCovariantDerivativeOn.exp_mul_I_smul`.
-/

public section

open Bundle Filter
open scoped Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  (cov : _root_.CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)

/-- The phase form of a section vanishes at a zero of the section. -/
theorem phaseForm_of_eq_zero {u : Π x : M, V x} {x : M} (hx : u x = 0) :
    cov.phaseForm J u x = 0 := by
  ext v
  simp [hx]

/-- The phase form at `x` of a section differentiable at `x` depends only on the germ of the
section at `x`. -/
theorem phaseForm_congr_of_eventuallyEq {u u' : Π x : M, V x} {x : M} (hu : MDiffAt (T% u) x)
    (h : ∀ᶠ y in 𝓝 x, u y = u' y) :
    cov.phaseForm J u x = cov.phaseForm J u' x := by
  ext v
  rw [phaseForm_apply, phaseForm_apply, h.self_of_nhds,
    cov.isCovariantDerivativeOn.congr_of_eventuallyEq_of_mem hu h (Set.mem_univ x)]

/-- A section differentiable at `x` and its negative have the same phase form at `x`. -/
theorem phaseForm_neg {u : Π x : M, V x} {x : M} (hu : MDiffAt (T% u) x) :
    cov.phaseForm J (-u) x = cov.phaseForm J u x := by
  ext v
  rw [phaseForm_apply, phaseForm_apply, cov.isCovariantDerivativeOn.neg hu (Set.mem_univ x)]
  simp

/-- Multiplying a section differentiable at `x` by a real function that is `1` near `x`, or `-1`
near `x`, does not change its phase form at `x`. -/
theorem phaseForm_smul_of_eventuallyEq_one_or_neg_one {u : Π x : M, V x} {c : M → ℝ} {x : M}
    (hu : MDiffAt (T% u) x) (hc : (∀ᶠ y in 𝓝 x, c y = 1) ∨ ∀ᶠ y in 𝓝 x, c y = -1) :
    cov.phaseForm J (fun y ↦ c y • u y) x = cov.phaseForm J u x := by
  obtain ⟨a, ha, hca⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ᶠ y in 𝓝 x, c y = a := by
    rcases hc with hc | hc
    exacts [⟨1, .inl rfl, hc⟩, ⟨-1, .inr rfl, hc⟩]
  have hca' : c =ᶠ[𝓝 x] fun _ ↦ a := hca
  have hmd : MDiffAt c x :=
    (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ))).congr_of_eventuallyEq hca'
  have hcu : (fun y ↦ c y • u y) = c • u := funext fun y ↦ (Pi.smul_apply' y c u).symm
  have hd0 : d% c x = 0 := by rw [hca'.mvfderiv_eq, mvfderiv_const]
  ext v
  rw [phaseForm_apply, phaseForm_apply, hcu,
    cov.isCovariantDerivativeOn.leibniz_apply hu hmd v (Set.mem_univ x),
    hca.self_of_nhds]
  rcases ha with rfl | rfl <;> simp [hd0]

/-- For a constant field `J = c • id` of endomorphisms, the phase form of `u` takes the value
`⟪c • u x, ∇_v u⟫` on `v`. -/
theorem phaseForm_smul_id_apply {R : Type*} [Monoid R] [∀ x, DistribMulAction R (V x)]
    [∀ x, SMulCommClass ℝ R (V x)] [∀ x, ContinuousConstSMul R (V x)] (c : R)
    (u : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    cov.phaseForm (fun _ ↦ c • .id ℝ _) u x v = inner ℝ (c • u x) (cov u x v) := by
  simp


section Complex

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, NormedSpace ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  (cov : _root_.CovariantDerivative I F V)

/-- **The phase form of a change of phase.** For a complex linear covariant derivative on a
complex vector bundle whose fibres have a real inner product, a real function `θ` and a section
`u`, both differentiable at `x`, the phase form at `x` of `y ↦ exp (i θ y) • u y`, for
multiplication by `i`, is that of `u` plus `‖u x‖ ^ 2 • dθ_x`. -/
theorem phaseForm_exp_mul_I_smul (hℂ : TauCeti.IsComplexLinearOperator F cov) {u : Π x : M, V x}
    {θ : M → ℝ} {x : M} (hθ : MDifferentiableAt I 𝓘(ℝ) θ x)
    (hu : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (u y)) x) :
    cov.phaseForm (fun _ ↦ Complex.I • .id ℝ _) (fun y ↦ Complex.exp (θ y * Complex.I) • u y) x =
      cov.phaseForm (fun _ ↦ Complex.I • .id ℝ _) u x + ‖u x‖ ^ 2 • mvfderiv I θ x := by
  ext v
  rw [phaseForm_smul_id_apply, cov.isCovariantDerivativeOnUniv.exp_mul_I_smul hℂ hu hθ,
    smul_comm Complex.I, smul_apply,
    SymplecticGeometry.real_inner_complex_smul_complex_smul, Complex.norm_exp_ofReal_mul_I,
    one_pow, one_mul, add_apply, inner_add_right,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    add_apply, smul_apply, phaseForm_smul_id_apply,
    smul_comm Complex.I, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Complex.norm_I, one_mul, smul_eq_mul, mul_comm]

/-- **The phase form of a change of phase of a unit section.** With the hypotheses of
`CovariantDerivative.phaseForm_exp_mul_I_smul`, if moreover `‖u x‖ = 1`, then the phase form at
`x` of `y ↦ exp (i θ y) • u y` is that of `u` plus `dθ_x`. -/
theorem phaseForm_exp_mul_I_smul_of_norm_eq_one (hℂ : TauCeti.IsComplexLinearOperator F cov)
    {u : Π x : M, V x} {θ : M → ℝ} {x : M} (hθ : MDifferentiableAt I 𝓘(ℝ) θ x)
    (hu : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (u y)) x)
    (h1 : ‖u x‖ = 1) :
    cov.phaseForm (fun _ ↦ Complex.I • .id ℝ _) (fun y ↦ Complex.exp (θ y * Complex.I) • u y) x =
      cov.phaseForm (fun _ ↦ Complex.I • .id ℝ _) u x + mvfderiv I θ x := by
  rw [phaseForm_exp_mul_I_smul cov hℂ hθ hu, h1, one_pow, one_smul]

end Complex

end CovariantDerivative

end
