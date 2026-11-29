/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Derivatives along perturbed vector fields

Let `f`, `h` be `C¹` functions and `X`, `Z` continuous vector fields on a manifold `M`. The
derivative `d(f + s h) (X + (s l) Z)` is a polynomial in `s` whose coefficients are continuous on
`M`, so it depends jointly continuously on `(s, y)`. Where `df (X) > 0` on a compact set, the tube
lemma `IsCompact.eventually_forall_of_forall_eventually` then keeps it positive on that set for
all `s` near `0`.

## Main results

* `IsCompact.eventually_forall_mvfderiv_add_mul_apply_add_smul_pos`: on a compact set where
  `df (X) > 0`, also `d(f + s h) (X + (s l) Z) > 0` for all `s` near `0`.
-/

public section

open Filter
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- **Positivity of `dF (Y)` survives a small perturbation on a compact set.** Let `f`, `h` be
`C¹` functions and `X`, `Z` continuous vector fields on `M`, and `A` a compact set on which
`df (X) > 0`. Then for every `l ∈ ℝ` and every `s` close enough to `0`,
`d(f + s h) (X + (s l) Z) > 0` on `A`. -/
theorem IsCompact.eventually_forall_mvfderiv_add_mul_apply_add_smul_pos {f h : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 h)
    {X Z : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (T% X))
    (hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (T% Z)) (l : ℝ) {A : Set M} (hA : IsCompact A)
    (hpos : ∀ y ∈ A, 0 < mvfderiv 𝓘(ℝ, E) f y (X y)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ A,
      0 < mvfderiv 𝓘(ℝ, E) (fun x ↦ f x + s * h x) y (X y + (s * l) • Z y) := by
  have hc {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 g)
      {V : (x : M) → TangentSpace 𝓘(ℝ, E) x}
      (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (T% V)) :
      Continuous fun q : ℝ × M ↦ mvfderiv 𝓘(ℝ, E) g q.2 (V q.2) :=
    ((hg.contMDiff_mvfderiv_apply (m := 0) le_rfl).continuous.comp hV.continuous).comp
      continuous_snd
  -- `d(f + s h) (X + (s l) Z)`, expanded linearly in `s`.
  let F := fun q : ℝ × M ↦
    mvfderiv 𝓘(ℝ, E) f q.2 (X q.2) + q.1 * (l * mvfderiv 𝓘(ℝ, E) f q.2 (Z q.2) +
      mvfderiv 𝓘(ℝ, E) h q.2 (X q.2)) + q.1 * (q.1 * (l * mvfderiv 𝓘(ℝ, E) h q.2 (Z q.2)))
  have hexp (s : ℝ) (y : M) :
      mvfderiv 𝓘(ℝ, E) (fun x ↦ f x + s * h x) y (X y + (s * l) • Z y) = F (s, y) := by
    have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f y := (hf y).mdifferentiableAt one_ne_zero
    have hhd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) h y := (hh y).mdifferentiableAt one_ne_zero
    have hF : (fun x ↦ f x + s * h x) = f + (fun _ ↦ s) * h := rfl
    rw [hF, mvfderiv_add hfd (mdifferentiableAt_const.mul hhd),
      mvfderiv_mul mdifferentiableAt_const hhd, mvfderiv_const]
    simp only [F, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_zero, add_zero, map_add, map_smul, smul_eq_mul]
    ring
  have hcont : Continuous F :=
    ((hc hf hX).add (continuous_fst.mul ((continuous_const.mul (hc hf hZ)).add (hc hh hX)))).add
      (continuous_fst.mul (continuous_fst.mul (continuous_const.mul (hc hh hZ))))
  simp only [hexp]
  exact hA.eventually_forall_of_forall_eventually fun y hy ↦
    continuousAt_const.eventually_lt (hcont.continuousAt (x := (0, y)))
      ((hpos y hy).trans_eq (by simp only [F, zero_mul]; rw [add_zero, add_zero]))
