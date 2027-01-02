/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Compactification.OnePoint.Division
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.LinearAlgebra.Matrix.Notation
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.LinearAlgebra.Projectivization.OnePoint

/-!
# Möbius transformations and homogeneous coordinates on the projective line

Over an infinite field `K`, some element of `PSL(2, K)` sends any given finite set of points of
`OnePoint K` to points of `K` (`OnePoint.exists_psl_smul_ne_infty`): it is enough to send to `∞`
a point outside the set, which the transitivity of the action of `PSL(2, K)` on `OnePoint K` (in
Tau Ceti's `TauCeti.Topology.Compactification.OnePoint.ProjectiveLine`) allows.

Over any field, `OnePoint.ofHomogeneous u` is the point of `OnePoint K` with homogeneous
coordinates `u : Fin 2 → K`, the quotient `OnePoint.projDiv (u 0) (u 1)`, which is `∞` for
`u = 0`; where `u 1 ≠ 0` it is the finite point `u 0 / u 1` (`OnePoint.ofHomogeneous_eq_coe_div`).
For `u ≠ 0` it is the point of the line spanned by `u` under Mathlib's
`OnePoint.equivProjectivization` (`OnePoint.ofHomogeneous_eq_symm_mk`); two such points agree
exactly when the determinant of the matrix with rows `u` and `w` vanishes
(`OnePoint.ofHomogeneous_eq_ofHomogeneous_iff`, from Tau Ceti's `OnePoint.eq_iff_det_eq_zero`),
while for any two vectors, zero or not, that give the same point the determinant vanishes
(`OnePoint.det_eq_zero_of_ofHomogeneous_eq`). In the other direction, `OnePoint.toHomogeneous z`
is a choice of homogeneous coordinates of `z`: `![a, 1]` for `a ∈ K` and `![1, 0]` for `∞`
(`OnePoint.ofHomogeneous_toHomogeneous`), and for `u ≠ 0` the coordinates
`OnePoint.toHomogeneous (OnePoint.ofHomogeneous u)` are a nonzero multiple of `u`
(`OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul`). The matrix `OnePoint.centeredMatrix z`
is the Möbius coordinate centred at `z`, a translation for `z ∈ K` and the inversion for `z = ∞`;
it sends `![0, 1]` to `OnePoint.toHomogeneous z` (`OnePoint.centeredMatrix_mulVec_zero_one`), and
in the coordinate centred at `c` the first homogeneous coordinate of `z` vanishes exactly when
`z = c` (`OnePoint.adjugate_centeredMatrix_mulVec_toHomogeneous_zero_eq_zero_iff`). A point `z`
that is `∞` exactly when `c` is has nonzero second coordinate there
(`OnePoint.adjugate_centeredMatrix_mulVec_toHomogeneous_one_ne_zero`), and the coordinate centred
at such a `z` is the one centred at `c` followed by the translation by the affine coordinate of
`z` (`OnePoint.centeredMatrix_eq_centeredMatrix_mul`). The
Möbius transformation of an invertible matrix `g` acts as `g *ᵥ` on homogeneous coordinates
(`OnePoint.ofHomogeneous_mulVec_toHomogeneous`), so the coordinates `toHomogeneous (g • z)` are a
nonzero multiple of `g *ᵥ toHomogeneous z` (`OnePoint.exists_toHomogeneous_smul_eq_smul_mulVec`).
Over a proper nontrivially normed field the map
`OnePoint.ofHomogeneous` is continuous at every `u ≠ 0` (`OnePoint.continuousAt_ofHomogeneous`),
and near each point the points have homogeneous coordinates that are `C^n` in the point and
proportional to `OnePoint.toHomogeneous` (`OnePoint.exists_contMDiffAt_toHomogeneous_eq_smul`).
Over a normed field, the point of `u ≠ 0` lies in the closed disc of radius `a / b` around `0`,
for `0 < b`, exactly when `b * ‖u 0‖ ≤ a * ‖u 1‖`
(`OnePoint.ofHomogeneous_mem_image_coe_closedBall_iff`), and the point of any `u` lies in the open
disc of radius `ρ` around `0` exactly when `‖u 0‖ < ρ * ‖u 1‖`
(`OnePoint.ofHomogeneous_mem_image_coe_ball_iff`).

A quotient `projDiv a b` of finite points is `∞` exactly when `b = 0`
(`OnePoint.coe_projDiv_coe_eq_infty_iff`), so a finite one has `b ≠ 0`
(`OnePoint.ne_zero_of_coe_projDiv_coe_ne_infty`). So, for maps `f` and `g` to a nontrivially
normed field with `g` continuous at `x`, if `projDiv (f x) (g x)` is finite, then near `x` the
affine chart `OnePoint.affineChart` reads `projDiv (f y) (g y)` as `f y / g y`
(`OnePoint.eventuallyEq_affineChart_coe_projDiv_coe`).

Where `c k + d ≠ 0`, the Möbius transformation of `g = (a b; c d)` sends `k` to the finite point
`(a k + b) / (c k + d)` (`OnePoint.smul_coe_of_ne_zero`).

Two invertible matrices act alike on `OnePoint K` exactly when one is a nonzero multiple of the
other (`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`).
-/

public section

open Filter Topology

open scoped MatrixGroups

namespace OnePoint

/-- A quotient of finite points is `∞` exactly when its denominator is `0`. -/
@[simp]
theorem coe_projDiv_coe_eq_infty_iff {F : Type*} [DivisionRing F] {a b : F} :
    projDiv (a : OnePoint F) (b : OnePoint F) = ∞ ↔ b = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ coe_projDiv_coe_zero a⟩
  by_contra hb
  rw [coe_projDiv_coe _ hb] at h
  exact coe_ne_infty _ h

/-- A quotient of finite points that is not `∞` has a nonzero denominator. -/
theorem ne_zero_of_coe_projDiv_coe_ne_infty {F : Type*} [DivisionRing F] {a b : F}
    (h : projDiv (a : OnePoint F) (b : OnePoint F) ≠ ∞) : b ≠ 0 :=
  mt coe_projDiv_coe_eq_infty_iff.2 h

/-- **The affine reading of a finite quotient is the quotient nearby.** Let `f` and `g` be maps
to a nontrivially normed field `F`, with `g` continuous at `x`. If `projDiv (f x) (g x)` is not
`∞`, then near `x` the affine chart reads `projDiv (f y) (g y)` as `f y / g y`. -/
theorem eventuallyEq_affineChart_coe_projDiv_coe {X F : Type*} [TopologicalSpace X]
    [NontriviallyNormedField F] {f g : X → F} {x : X} (hg : ContinuousAt g x)
    (h : projDiv (f x : OnePoint F) (g x : OnePoint F) ≠ ∞) :
    (fun y ↦ affineChart (projDiv (f y : OnePoint F) (g y : OnePoint F))) =ᶠ[𝓝 x] f / g := by
  filter_upwards [hg.eventually_ne (ne_zero_of_coe_projDiv_coe_ne_infty h)] with y hy
  rw [coe_projDiv_coe _ hy, affineChart_coe, Pi.div_apply]

section Infinite

variable {K : Type*} [Field K] [DecidableEq K] [Infinite K]

/-- **A Möbius transformation sends finitely many given points to finite points.** -/
theorem exists_psl_smul_ne_infty (S : Finset (OnePoint K)) :
    ∃ g : PSL(2, K), ∀ z ∈ S, g • z ≠ ∞ := by
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset S
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, K) e ∞
  refine ⟨g, fun z hz h ↦ he ?_⟩
  rwa [← smul_left_cancel_iff g |>.1 (h.trans hg.symm)]

end Infinite

section Homogeneous

variable {K : Type*} [Field K]

/-- The point of the projective line with homogeneous coordinates `u`: the quotient
`u 0 / u 1` in `OnePoint K`, which is `∞` where `u 1 = 0`, also for `u = 0`. -/
noncomputable def ofHomogeneous (u : Fin 2 → K) : OnePoint K :=
  projDiv (u 0 : OnePoint K) (u 1 : OnePoint K)

theorem ofHomogeneous_def (u : Fin 2 → K) :
    ofHomogeneous u = projDiv (u 0 : OnePoint K) (u 1 : OnePoint K) :=
  (rfl)

/-- Where `u 1 ≠ 0`, the point with homogeneous coordinates `u` is the finite point
`u 0 / u 1`. -/
theorem ofHomogeneous_eq_coe_div {u : Fin 2 → K} (h : u 1 ≠ 0) :
    ofHomogeneous u = ((u 0 / u 1 : K) : OnePoint K) := by
  rw [ofHomogeneous_def, coe_projDiv_coe _ h]

/-- Multiplying both terms of a quotient of finite points by a nonzero scalar does not change
the quotient, also when the second term is `0`. -/
theorem coe_mul_projDiv_coe_mul {c : K} (hc : c ≠ 0) (a b : K) :
    projDiv ((c * a : K) : OnePoint K) ((c * b : K) : OnePoint K) =
      projDiv (a : OnePoint K) (b : OnePoint K) := by
  by_cases h : b = 0
  · rw [h, mul_zero, coe_projDiv_coe_zero, coe_projDiv_coe_zero]
  · rw [coe_projDiv_coe _ h, coe_projDiv_coe _ (mul_ne_zero hc h), mul_div_mul_left _ _ hc]

/-- Rescaling the coordinates by a nonzero scalar does not change the point. -/
theorem ofHomogeneous_smul_of_ne_zero {c : K} (hc : c ≠ 0) (u : Fin 2 → K) :
    ofHomogeneous (c • u) = ofHomogeneous u := by
  simp only [ofHomogeneous_def, Pi.smul_apply, smul_eq_mul, coe_mul_projDiv_coe_mul hc]

/-- The point with homogeneous coordinates `![a, 1]` is `a`. -/
@[simp]
theorem ofHomogeneous_vecCons_one (a : K) : ofHomogeneous ![a, 1] = a := by
  simp [ofHomogeneous_def, coe_projDiv_coe]

/-- The point with homogeneous coordinates `![1, 0]` is `∞`. -/
@[simp]
theorem ofHomogeneous_one_zero : ofHomogeneous ![(1 : K), 0] = ∞ := by
  simp [ofHomogeneous_def, coe_projDiv_coe_zero]

/-- Homogeneous coordinates of a point of the projective line: `![a, 1]` for `a ∈ K` and
`![1, 0]` for `∞`. -/
def toHomogeneous (z : OnePoint K) : Fin 2 → K :=
  z.elim ![1, 0] fun a ↦ ![a, 1]

theorem toHomogeneous_def (z : OnePoint K) :
    toHomogeneous z = z.elim ![1, 0] fun a ↦ ![a, 1] :=
  (rfl)

@[simp]
theorem toHomogeneous_coe (a : K) : toHomogeneous (a : OnePoint K) = ![a, 1] := by
  rw [toHomogeneous_def, elim_some]

@[simp]
theorem toHomogeneous_infty : toHomogeneous (∞ : OnePoint K) = ![1, 0] := by
  rw [toHomogeneous_def, elim_infty]

theorem toHomogeneous_ne_zero (z : OnePoint K) : toHomogeneous z ≠ 0 := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe a => simp

/-- The homogeneous coordinates `OnePoint.toHomogeneous z` give back the point `z`. -/
@[simp]
theorem ofHomogeneous_toHomogeneous (z : OnePoint K) : ofHomogeneous (toHomogeneous z) = z := by
  induction z using OnePoint.rec with
  | infty => rw [toHomogeneous_infty, ofHomogeneous_one_zero]
  | coe a => rw [toHomogeneous_coe, ofHomogeneous_vecCons_one]

/-- A point of a disjoint union of copies of the projective line is the point given by the
homogeneous coordinates of its second component, on the same copy. -/
theorem sigma_mk_ofHomogeneous_toHomogeneous {ι : Type*} (y : Σ _ : ι, OnePoint K) :
    (⟨y.1, ofHomogeneous (toHomogeneous y.2)⟩ : Σ _ : ι, OnePoint K) = y :=
  Sigma.ext rfl (heq_of_eq (ofHomogeneous_toHomogeneous _))

/-- **The Möbius coordinate centred at a point of the projective line.** The matrix of the map
`u ↦ u + a` for `z = a ∈ K` and of `u ↦ 1 / u` for `z = ∞`: it sends `0` to `z`, and the
coordinate that it gives near `z` is `z - a`, or `1 / z` at `∞`. -/
def centeredMatrix (z : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  z.elim !![0, 1; 1, 0] fun a ↦ !![1, a; 0, 1]

theorem centeredMatrix_def (z : OnePoint K) :
    centeredMatrix z = z.elim !![0, 1; 1, 0] fun a ↦ !![1, a; 0, 1] :=
  (rfl)

@[simp]
theorem centeredMatrix_coe (a : K) : centeredMatrix (a : OnePoint K) = !![1, a; 0, 1] := by
  rw [centeredMatrix_def, elim_some]

@[simp]
theorem centeredMatrix_infty : centeredMatrix (∞ : OnePoint K) = !![0, 1; 1, 0] := by
  rw [centeredMatrix_def, elim_infty]

open scoped Matrix in
/-- The centred matrix sends `![0, 1]`, the point `0`, to the homogeneous coordinates of its
centre. -/
theorem centeredMatrix_mulVec_zero_one (z : OnePoint K) :
    centeredMatrix z *ᵥ ![0, 1] = toHomogeneous z := by
  induction z using OnePoint.rec with
  | infty => ext i; fin_cases i <;> simp
  | coe a => ext i; fin_cases i <;> simp

open scoped Matrix in
/-- In the coordinate centred at `c`, the first homogeneous coordinate of a point `z` vanishes
exactly when `z` is the centre. -/
theorem adjugate_centeredMatrix_mulVec_toHomogeneous_zero_eq_zero_iff {c z : OnePoint K} :
    (Matrix.adjugate (centeredMatrix c) *ᵥ toHomogeneous z) 0 = 0 ↔ z = c := by
  induction c using OnePoint.rec with
  | infty =>
    induction z using OnePoint.rec with
    | infty => simp [Matrix.adjugate_fin_two]
    | coe b => simp [Matrix.adjugate_fin_two]
  | coe a =>
    induction z using OnePoint.rec with
    | infty => simp [Matrix.adjugate_fin_two]
    | coe b => simp [Matrix.adjugate_fin_two, ← sub_eq_add_neg, sub_eq_zero]

open scoped Matrix in
/-- In the coordinate centred at `c`, a point `z` that is `∞` exactly when `c` is has nonzero
second homogeneous coordinate. -/
theorem adjugate_centeredMatrix_mulVec_toHomogeneous_one_ne_zero {c z : OnePoint K}
    (h : z = ∞ ↔ c = ∞) : (Matrix.adjugate (centeredMatrix c) *ᵥ toHomogeneous z) 1 ≠ 0 := by
  induction c using OnePoint.rec with
  | infty =>
    obtain rfl := h.2 rfl
    simp [Matrix.adjugate_fin_two]
  | coe a =>
    induction z using OnePoint.rec with
    | infty => exact absurd (h.1 rfl) (coe_ne_infty a)
    | coe b => simp [Matrix.adjugate_fin_two]

open scoped Matrix in
/-- For a point `z` that is `∞` exactly when `c` is, the coordinate centred at `z` is the one
centred at `c` followed by the translation by the affine coordinate `s` of `z` in the coordinate
centred at `c`: `s = b - a` for finite `z = b` and `c = a`, and `s = 0` when both are `∞`. -/
theorem centeredMatrix_eq_centeredMatrix_mul {c z : OnePoint K} (h : z = ∞ ↔ c = ∞) :
    centeredMatrix z = centeredMatrix c *
      !![1, (Matrix.adjugate (centeredMatrix c) *ᵥ toHomogeneous z) 0 /
        (Matrix.adjugate (centeredMatrix c) *ᵥ toHomogeneous z) 1; 0, 1] := by
  induction c using OnePoint.rec with
  | infty =>
    obtain rfl := h.2 rfl
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  | coe a =>
    induction z using OnePoint.rec with
    | infty => exact absurd (h.1 rfl) (coe_ne_infty a)
    | coe b => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- The centred matrix is invertible. -/
theorem det_centeredMatrix_ne_zero (z : OnePoint K) : (centeredMatrix z).det ≠ 0 := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe a => simp

section DecidableEq

variable [DecidableEq K]

/-- For `u ≠ 0`, `ofHomogeneous u` is the point of the line spanned by `u`. -/
theorem ofHomogeneous_eq_symm_mk {u : Fin 2 → K} (hu : u ≠ 0) :
    ofHomogeneous u = (equivProjectivization K).symm (Projectivization.mk K u hu) := by
  rw [equivProjectivization_symm_apply_mk, ofHomogeneous_def]
  by_cases h : u 1 = 0
  · simp [h]
  · simp [h, coe_projDiv_coe _ h, div_eq_inv_mul]

theorem equivProjectivization_ofHomogeneous {u : Fin 2 → K} (hu : u ≠ 0) :
    equivProjectivization K (ofHomogeneous u) = Projectivization.mk K u hu := by
  rw [ofHomogeneous_eq_symm_mk hu, Equiv.apply_symm_apply]

/-- The point of `g • u` is the image under `g` of the point of `u`. -/
theorem ofHomogeneous_gl_smul (g : GL (Fin 2) K) {u : Fin 2 → K} (hu : u ≠ 0) :
    ofHomogeneous (g • u) = g • ofHomogeneous u := by
  rw [ofHomogeneous_eq_symm_mk ((smul_ne_zero_iff_ne g).2 hu), Equiv.symm_apply_eq,
    equivProjectivization_smul, equivProjectivization_ofHomogeneous hu, Projectivization.smul_mk]

open scoped Matrix in
/-- **The Möbius transformation in homogeneous coordinates.** For an invertible matrix `g`, the
point with homogeneous coordinates `g *ᵥ toHomogeneous z` is the image of `z` under `g`. -/
theorem ofHomogeneous_mulVec_toHomogeneous (g : GL (Fin 2) K) (z : OnePoint K) :
    ofHomogeneous ((g : Matrix (Fin 2) (Fin 2) K) *ᵥ toHomogeneous z) = g • z := by
  rw [← Matrix.smul_eq_mulVec, ← Units.smul_def,
    ofHomogeneous_gl_smul _ (toHomogeneous_ne_zero z), ofHomogeneous_toHomogeneous]

/-- Where its denominator `c k + d` does not vanish, a Möbius transformation sends `k` to
`(a k + b) / (c k + d)`. -/
theorem smul_coe_of_ne_zero {g : GL (Fin 2) K} {k : K} (h : g 1 0 * k + g 1 1 ≠ 0) :
    g • (k : OnePoint K) = (((g 0 0 * k + g 0 1) / (g 1 0 * k + g 1 1) : K) : OnePoint K) := by
  rw [smul_some_eq_ite]
  simp [h]

end DecidableEq

/-- Two nonzero vectors give the same point exactly when the determinant of the matrix with rows
`u` and `w` vanishes. -/
theorem ofHomogeneous_eq_ofHomogeneous_iff {u w : Fin 2 → K} (hu : u ≠ 0) (hw : w ≠ 0) :
    ofHomogeneous u = ofHomogeneous w ↔ (Matrix.of ![u, w]).det = 0 := by
  classical
  exact eq_iff_det_eq_zero (equivProjectivization_ofHomogeneous hu)
    (equivProjectivization_ofHomogeneous hw)

/-- If two vectors give the same point, the determinant of the matrix with rows `u` and `w`
vanishes. Unlike `OnePoint.ofHomogeneous_eq_ofHomogeneous_iff`, neither vector needs to be
nonzero: a zero row makes the determinant vanish. -/
theorem det_eq_zero_of_ofHomogeneous_eq {u w : Fin 2 → K}
    (h : ofHomogeneous u = ofHomogeneous w) : (Matrix.of ![u, w]).det = 0 := by
  by_cases hu : u = 0
  · exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by simp [hu]
  by_cases hw : w = 0
  · exact Matrix.det_eq_zero_of_row_eq_zero 1 fun j ↦ by simp [hw]
  exact (ofHomogeneous_eq_ofHomogeneous_iff hu hw).1 h

/-- The homogeneous coordinates `OnePoint.toHomogeneous` of the point of a nonzero vector `u` are
a nonzero multiple of `u`. -/
theorem exists_toHomogeneous_ofHomogeneous_eq_smul {u : Fin 2 → K} (hu : u ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ toHomogeneous (ofHomogeneous u) = c • u := by
  by_cases h : u 1 = 0
  · have h0 : u 0 ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨(u 0)⁻¹, inv_ne_zero h0, ?_⟩
    rw [ofHomogeneous_def, h, coe_projDiv_coe_zero, toHomogeneous_infty,
      Matrix.inv_smul_eq_vec2_one_div h0, h, zero_div]
  · refine ⟨(u 1)⁻¹, inv_ne_zero h, ?_⟩
    rw [ofHomogeneous_eq_coe_div h, toHomogeneous_coe, Matrix.inv_smul_eq_vec2_div_one h]

open scoped Matrix in
/-- For a nonzero vector `u`, a matrix `M` sends the homogeneous coordinates
`OnePoint.toHomogeneous` of the point of `u` to a vector with the point of `M *ᵥ u`. -/
theorem ofHomogeneous_mulVec_toHomogeneous_ofHomogeneous (M : Matrix (Fin 2) (Fin 2) K)
    {u : Fin 2 → K} (hu : u ≠ 0) :
    ofHomogeneous (M *ᵥ toHomogeneous (ofHomogeneous u)) = ofHomogeneous (M *ᵥ u) := by
  obtain ⟨c, hc, h⟩ := exists_toHomogeneous_ofHomogeneous_eq_smul hu
  rw [h, Matrix.mulVec_smul, ofHomogeneous_smul_of_ne_zero hc]

open scoped Matrix in
/-- **The Möbius transformation on the chosen homogeneous coordinates.** For an invertible matrix
`g`, the homogeneous coordinates `OnePoint.toHomogeneous` of `g • z` are a nonzero multiple of
`g *ᵥ toHomogeneous z`. -/
theorem exists_toHomogeneous_smul_eq_smul_mulVec [DecidableEq K] (g : GL (Fin 2) K)
    (z : OnePoint K) :
    ∃ a : K, a ≠ 0 ∧
      toHomogeneous (g • z) = a • ((g : Matrix (Fin 2) (Fin 2) K) *ᵥ toHomogeneous z) := by
  have hne : (g : Matrix (Fin 2) (Fin 2) K) *ᵥ toHomogeneous z ≠ 0 := fun h0 ↦
    toHomogeneous_ne_zero z (Matrix.eq_zero_of_mulVec_eq_zero g.det_ne_zero h0)
  obtain ⟨a, ha, h⟩ := exists_toHomogeneous_ofHomogeneous_eq_smul hne
  rw [ofHomogeneous_mulVec_toHomogeneous] at h
  exact ⟨a, ha, h⟩

end Homogeneous

/-- **The point of a vector in a closed disc.** For `u ≠ 0` and `0 < b`, the point with
homogeneous coordinates `u` lies in the closed disc of radius `a / b` around `0` exactly when
`b * ‖u 0‖ ≤ a * ‖u 1‖`. -/
theorem ofHomogeneous_mem_image_coe_closedBall_iff {𝕜 : Type*} [NormedField 𝕜]
    {u : Fin 2 → 𝕜} (hu : u ≠ 0) {a b : ℝ} (hb : 0 < b) :
    ofHomogeneous u ∈ ((↑) : 𝕜 → OnePoint 𝕜) '' Metric.closedBall 0 (a / b) ↔
      b * ‖u 0‖ ≤ a * ‖u 1‖ := by
  by_cases h : u 1 = 0
  · have h0 : u 0 ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by fin_cases i <;> assumption)
    rw [ofHomogeneous_def, h, coe_projDiv_coe_zero, norm_zero, mul_zero]
    simp only [Set.mem_image, coe_ne_infty, and_false, exists_false, false_iff, not_le]
    exact mul_pos hb (norm_pos_iff.2 h0)
  · rw [ofHomogeneous_eq_coe_div h]
    simp only [Set.mem_image, coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
      dist_zero_right, norm_div]
    rw [div_le_div_iff₀ (norm_pos_iff.2 h) hb, mul_comm]

/-- **The point of a vector in an open disc.** The point with homogeneous coordinates `u` lies in
the open disc of radius `ρ` around `0` exactly when `‖u 0‖ < ρ * ‖u 1‖`. For `u = 0`, whose point
is `∞`, both sides are false. -/
theorem ofHomogeneous_mem_image_coe_ball_iff {𝕜 : Type*} [NormedField 𝕜] {u : Fin 2 → 𝕜}
    {ρ : ℝ} :
    ofHomogeneous u ∈ ((↑) : 𝕜 → OnePoint 𝕜) '' Metric.ball 0 ρ ↔ ‖u 0‖ < ρ * ‖u 1‖ := by
  by_cases h : u 1 = 0
  · rw [ofHomogeneous_def, h, coe_projDiv_coe_zero, norm_zero, mul_zero]
    simp
  · rw [ofHomogeneous_eq_coe_div h]
    simp only [Set.mem_image, coe_eq_coe, exists_eq_right, Metric.mem_ball, dist_zero_right,
      norm_div]
    rw [div_lt_iff₀ (norm_pos_iff.2 h)]

/-- The point with homogeneous coordinates `u` depends continuously on `u ≠ 0`. -/
theorem continuousAt_ofHomogeneous {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
    {u : Fin 2 → 𝕜} (hu : u ≠ 0) : ContinuousAt ofHomogeneous u := by
  classical
  refine ContinuousOn.continuousAt ?_ (isOpen_ne.mem_nhds hu)
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {u : Fin 2 → 𝕜 | u ≠ 0} ofHomogeneous =
      (equivProjectivization 𝕜).symm ∘ Projectivization.mk' 𝕜 := by
    ext ⟨u, hu⟩
    exact ofHomogeneous_eq_symm_mk hu
  rw [this]
  exact continuous_equivProjectivization_symm.comp Projectivization.continuous_mk'

open scoped Manifold in
/-- **Smooth local homogeneous coordinates.** Near each point `a` of `OnePoint 𝕜`, for every
`n`, there are homogeneous coordinates `u b` of the points `b`, `C^n` in `b` at `a` for the
models over `𝕜`, of which the coordinates `OnePoint.toHomogeneous b` are nonzero multiples. Over
`ℂ` they are holomorphic, while `OnePoint.toHomogeneous` is not continuous at `∞`. -/
theorem exists_contMDiffAt_toHomogeneous_eq_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] (n : WithTop ℕ∞) (a : OnePoint 𝕜) :
    ∃ u : OnePoint 𝕜 → Fin 2 → 𝕜, ContMDiffAt 𝓘(𝕜) 𝓘(𝕜, Fin 2 → 𝕜) n u a ∧
      ∀ᶠ b in 𝓝 a, ∃ c : 𝕜, c ≠ 0 ∧ toHomogeneous b = c • u b := by
  classical
  obtain ⟨u, hu, hmk⟩ := exists_contMDiffAt_eventually_equivProjectivization_eq_mk
    (n := n) (contMDiffAt_id (I := 𝓘(𝕜)) (x := a))
  refine ⟨u, hu, hmk.mono fun b ⟨hb, hbe⟩ ↦ ?_⟩
  obtain ⟨c, hc, hce⟩ := exists_toHomogeneous_ofHomogeneous_eq_smul hb
  refine ⟨c, hc, ?_⟩
  rwa [(equivProjectivization 𝕜).injective
    ((equivProjectivization_ofHomogeneous hb).trans hbe.symm)] at hce


end OnePoint

namespace Matrix.GeneralLinearGroup

/-- **Invertible matrices with the same Möbius transformation differ by a scalar.** Two elements
of `GL (Fin 2) K` act alike on the projective line `OnePoint K` exactly when one is a nonzero
multiple of the other, since the scalar matrices are the kernel of the action (Tau Ceti's
`TauCeti.ker_toPermHom_onePoint_eq_center`, through the faithful action of `PGL(2, K)`). -/
theorem forall_smul_onePoint_eq_iff {K : Type*} [Field K] [DecidableEq K]
    {g g' : GL (Fin 2) K} :
    (∀ x : OnePoint K, g • x = g' • x) ↔
      ∃ k : K, k ≠ 0 ∧ (g' : Matrix (Fin 2) (Fin 2) K) = k • (g : Matrix (Fin 2) (Fin 2) K) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1
      (FaithfulSMul.eq_of_smul_eq_smul (α := OnePoint K) fun x ↦ by
        simpa using h x : ProjGenLinGroup.mk g = ProjGenLinGroup.mk g')
    refine ⟨u, u.ne_zero, ?_⟩
    rw [← hu, Units.val_mul, coe_scalar, scalar_apply, ← smul_eq_mul_diagonal]
  · rintro ⟨k, hk, h⟩ x
    have hg' : g' = g * scalar (Fin 2) (Units.mk0 k hk) := by
      ext : 1
      rw [h, Units.val_mul, coe_scalar, Matrix.scalar_apply, ← smul_eq_mul_diagonal,
        Units.val_mk0]
    rw [hg', mul_smul, TauCeti.scalar_smul_onePoint_eq_self]

end Matrix.GeneralLinearGroup

end
