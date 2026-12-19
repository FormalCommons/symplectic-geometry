/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# The scaled inversion `z ↦ t / z` of the projective line

For a unit `t` of a field `K`, `OnePoint.scaledInversion t` is the Möbius transformation
`z ↦ t / z`, the class in `PGL(2, K)` of `!![0, t; 1, 0]`. It exchanges `0` and `∞` and is an
involution (`OnePoint.scaledInversion_mul_self`). Composed with Tau Ceti's inversion
`OnePoint.inversion`, `z ↦ 1 / z`, it is the dilation `z ↦ t * z`
(`OnePoint.scaledInversion_smul_inversion_smul_coe`).

Over a nontrivially normed field, `t / z` tends to `0` when `t` tends to `0` among the units and
`z` tends to a point other than `0`, the point `∞` included
(`OnePoint.tendsto_scaledInversion_smul`). This is the analytic step of the smoothing of a node
by plumbing, where the coordinates `u` and `v` on the two sides of the node are glued by `u v = t`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace OnePoint

open Matrix Filter Topology
open scoped MatrixGroups

section Field

variable {K : Type*} [Field K]

/-- The Möbius transformation `z ↦ t / z` for a unit `t`, the class in `PGL(2, K)` of
`!![0, t; 1, 0]`. -/
def scaledInversion (t : Kˣ) : PGL(2, K) :=
  ProjGenLinGroup.mk
    (GeneralLinearGroup.mkOfDetNeZero (!![0, (t : K); 1, 0] : Matrix (Fin 2) (Fin 2) K)
      (by simp))

variable [DecidableEq K]

/-- The scaled inversion `z ↦ t / z` sends `∞` to `0`. -/
@[simp]
theorem scaledInversion_smul_infty (t : Kˣ) :
    scaledInversion t • (∞ : OnePoint K) = ((0 : K) : OnePoint K) := by
  simp [scaledInversion, smul_infty_eq_ite]

/-- The scaled inversion `z ↦ t / z` sends `0` to `∞`. -/
@[simp]
theorem scaledInversion_smul_zero (t : Kˣ) :
    scaledInversion t • ((0 : K) : OnePoint K) = (∞ : OnePoint K) := by
  simp [scaledInversion]

/-- The scaled inversion `z ↦ t / z` sends a nonzero affine point `z` to `t / z`. -/
@[simp]
theorem scaledInversion_smul_coe (t : Kˣ) {z : K} (hz : z ≠ 0) :
    scaledInversion t • (z : OnePoint K) = (((t : K) / z : K) : OnePoint K) := by
  simp [scaledInversion, smul_some_eq_ite, hz]

omit [DecidableEq K] in
/-- The scaled inversion `z ↦ t / z` is an involution. -/
@[simp]
theorem scaledInversion_mul_self (t : Kˣ) : scaledInversion t * scaledInversion t = 1 := by
  classical
  refine FaithfulSMul.eq_of_smul_eq_smul (α := OnePoint K) fun y ↦ ?_
  induction y using OnePoint.rec with
  | infty => simp [mul_smul]
  | coe z =>
    by_cases hz : z = 0
    · simp [mul_smul, hz]
    · simp [mul_smul, hz, div_div_cancel₀ (Units.ne_zero t)]

omit [DecidableEq K] in
/-- The scaled inversion `z ↦ t / z` is its own inverse. -/
@[simp]
theorem inv_scaledInversion (t : Kˣ) : (scaledInversion t)⁻¹ = scaledInversion t :=
  inv_eq_of_mul_eq_one_right (scaledInversion_mul_self t)

/-- Followed by the inversion `z ↦ 1 / z`, the scaled inversion `z ↦ t / z` is the dilation
`z ↦ t * z`. -/
theorem scaledInversion_smul_inversion_smul_coe (t : Kˣ) (z : K) :
    scaledInversion t • inversion (K := K) • (z : OnePoint K) =
      (((t : K) * z : K) : OnePoint K) := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, div_eq_mul_inv]

end Field

section Normed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- **The plumbing limit.** As the unit `t` tends to `0` and the point `z` of the projective line
tends to a point `b ≠ 0`, possibly `∞`, the point `t / z` tends to `0`. -/
theorem tendsto_scaledInversion_smul_prod {b : OnePoint 𝕜} (hb : b ≠ ((0 : 𝕜) : OnePoint 𝕜)) :
    Tendsto (fun p : 𝕜ˣ × OnePoint 𝕜 ↦ scaledInversion p.1 • p.2)
      (comap Units.val (𝓝 0) ×ˢ 𝓝 b) (𝓝 ((0 : 𝕜) : OnePoint 𝕜)) := by
  -- Write `z = 1 / w`: then `w` tends to the affine point `1 / b`, and `t / z = t * w`.
  obtain ⟨c, hc⟩ : ∃ c : 𝕜, (c : OnePoint 𝕜) = inversion • b :=
    OnePoint.ne_infty_iff_exists.1 ((inversion_smul_eq_infty_iff b).not.2 hb)
  have hinv : Tendsto (fun p : 𝕜ˣ × OnePoint 𝕜 ↦ (p.1, inversion (K := 𝕜) • p.2))
      (comap Units.val (𝓝 0) ×ˢ 𝓝 b) (comap Units.val (𝓝 0) ×ˢ 𝓝 (c : OnePoint 𝕜)) :=
    tendsto_fst.prodMk (hc.symm ▸ ((continuous_const_smul _).tendsto b).comp tendsto_snd)
  have hmul : Tendsto (fun p : 𝕜ˣ × OnePoint 𝕜 ↦ scaledInversion p.1 • inversion (K := 𝕜) • p.2)
      (comap Units.val (𝓝 0) ×ˢ 𝓝 (c : OnePoint 𝕜)) (𝓝 ((0 : 𝕜) : OnePoint 𝕜)) := by
    rw [nhds_coe_eq, prod_map_right, tendsto_map'_iff]
    have h1 : Tendsto (fun p : 𝕜ˣ × 𝕜 ↦ (p.1 : 𝕜)) (comap Units.val (𝓝 0) ×ˢ 𝓝 c) (𝓝 0) :=
      tendsto_comap.comp tendsto_fst
    have h2 : Tendsto (fun p : 𝕜ˣ × 𝕜 ↦ p.2) (comap Units.val (𝓝 0) ×ˢ 𝓝 c) (𝓝 c) :=
      tendsto_snd
    have h : Tendsto (fun p : 𝕜ˣ × 𝕜 ↦ (p.1 : 𝕜) * p.2) (comap Units.val (𝓝 0) ×ˢ 𝓝 c)
        (𝓝 0) := by
      simpa using h1.mul h2
    refine ((continuous_coe.tendsto 0).comp h).congr fun p ↦ ?_
    exact (scaledInversion_smul_inversion_smul_coe p.1 p.2).symm
  refine (hmul.comp hinv).congr fun p ↦ ?_
  change scaledInversion p.1 • inversion (K := 𝕜) • inversion (K := 𝕜) • p.2 = _
  rw [← mul_smul (inversion (K := 𝕜)) inversion, inversion_mul_self, one_smul]

/-- **The plumbing limit, along a filter.** If units `t x` tend to `0` and points `z x` of the
projective line tend to a point `b ≠ 0`, possibly `∞`, then `t x / z x` tends to `0`. -/
theorem tendsto_scaledInversion_smul {α : Type*} {l : Filter α} {t : α → 𝕜ˣ}
    {z : α → OnePoint 𝕜} {b : OnePoint 𝕜} (ht : Tendsto t l (comap Units.val (𝓝 0)))
    (hz : Tendsto z l (𝓝 b)) (hb : b ≠ ((0 : 𝕜) : OnePoint 𝕜)) :
    Tendsto (fun x ↦ scaledInversion (t x) • z x) l (𝓝 ((0 : 𝕜) : OnePoint 𝕜)) := by
  -- Elaborated first without the expected type, the composite is accepted at once.
  have h := (tendsto_scaledInversion_smul_prod hb).comp (ht.prodMk hz)
  exact h

end Normed

end OnePoint
