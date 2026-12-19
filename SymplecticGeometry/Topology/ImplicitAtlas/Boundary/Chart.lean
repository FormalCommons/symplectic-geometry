/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Charts on the regular loci of an implicit atlas with boundary

TODO
-/

public section

open Set Topology TopologicalSpace

universe w

namespace SymplecticGeometry

/-! ### The model -/

/-- The first coordinate `x ↦ x 0` on `ULift (EuclideanSpace ℝ (Fin n))` for `n ≥ 1`, and the
zero functional for `n = 0`. -/
noncomputable def halfSpaceFunctionalOrZero :
    (n : ℕ) → StrongDual ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n)))
  | 0 => 0
  | m + 1 => euclideanHalfSpaceFunctional (m + 1)

@[simp]
theorem halfSpaceFunctionalOrZero_zero : halfSpaceFunctionalOrZero.{w} 0 = 0 :=
  (rfl)

@[simp]
theorem halfSpaceFunctionalOrZero_succ (m : ℕ) :
    halfSpaceFunctionalOrZero.{w} (m + 1) = euclideanHalfSpaceFunctional (m + 1) :=
  (rfl)

theorem halfSpaceFunctionalOrZero_succ_ne_zero (m : ℕ) :
    halfSpaceFunctionalOrZero.{w} (m + 1) ≠ 0 := by
  rw [halfSpaceFunctionalOrZero_succ]
  exact euclideanHalfSpaceFunctional_ne_zero (m + 1)

/-- The model space of dimension `n`: the half-space `{x | 0 ≤ x 0}` of
`ULift (EuclideanSpace ℝ (Fin n))` for `n ≥ 1`, and all of it for `n = 0`. -/
abbrev HalfSpaceOrSelf (n : ℕ) : Type w :=
  {x : ULift.{w} (EuclideanSpace ℝ (Fin n)) | 0 ≤ halfSpaceFunctionalOrZero n x}

/-- In dimension `0` the model space is the whole space. -/
private noncomputable def halfSpaceOrSelfZeroHomeomorph :
    HalfSpaceOrSelf.{w} 0 ≃ₜ ULift.{w} (EuclideanSpace ℝ (Fin 0)) :=
  (Homeomorph.setCongr (by ext; simp)).trans (Homeomorph.Set.univ _)

/-- The model with corners of dimension `0`, the identity of the whole space. -/
private noncomputable def modelWithCornersHalfSpaceOrSelfZero :
    ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin 0))) (HalfSpaceOrSelf.{w} 0) :=
  ModelWithCorners.ofConvexRange
    halfSpaceOrSelfZeroHomeomorph.toOpenPartialHomeomorph.toPartialEquiv
    (by simp) (by simpa using convex_univ) halfSpaceOrSelfZeroHomeomorph.continuous
    halfSpaceOrSelfZeroHomeomorph.symm.continuous (by simp)

/-- The model with corners of dimension `n` on `HalfSpaceOrSelf n`: the library's half-space model
`ContinuousLinearMap.halfSpaceModelWithCorners` of the first coordinate for `n ≥ 1`, and the
identity for `n = 0`. -/
noncomputable def modelWithCornersHalfSpaceOrSelf :
    (n : ℕ) → ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) (HalfSpaceOrSelf.{w} n)
  | 0 => modelWithCornersHalfSpaceOrSelfZero
  | m + 1 => (halfSpaceFunctionalOrZero (m + 1)).halfSpaceModelWithCorners
      (halfSpaceFunctionalOrZero_succ_ne_zero m)

/-- In dimension `m + 1`, the model is the half-space model of the first coordinate. -/
theorem modelWithCornersHalfSpaceOrSelf_succ (m : ℕ) :
    modelWithCornersHalfSpaceOrSelf.{w} (m + 1) =
      (halfSpaceFunctionalOrZero (m + 1)).halfSpaceModelWithCorners
        (halfSpaceFunctionalOrZero_succ_ne_zero m) :=
  (rfl)

/-- The model with corners `modelWithCornersHalfSpaceOrSelf n` is the inclusion of the
half-space. -/
@[simp]
theorem coe_modelWithCornersHalfSpaceOrSelf (n : ℕ) :
    ⇑(modelWithCornersHalfSpaceOrSelf.{w} n) = Subtype.val := by
  cases n with
  | zero => rfl
  | succ m => exact ContinuousLinearMap.coe_halfSpaceModelWithCorners _ _

/-- A point of the model space is sent into the interior of the range of the model exactly when
the dimension is `0` or its first coordinate is positive. -/
theorem modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff {n : ℕ}
    (y : HalfSpaceOrSelf.{w} n) :
    modelWithCornersHalfSpaceOrSelf n y ∈ interior (range (modelWithCornersHalfSpaceOrSelf n)) ↔
      n = 0 ∨ 0 < halfSpaceFunctionalOrZero n y := by
  cases n with
  | zero => simp
  | succ m =>
    rw [modelWithCornersHalfSpaceOrSelf_succ,
      ContinuousLinearMap.interior_range_halfSpaceModelWithCorners]
    simp

/-- The model space contains an open copy of `ℝⁿ` in the interior of the range of the model: the
whole model space for `n = 0`, and a ball in the open half-space `{x | 0 < x 0}` for `n ≥ 1`. -/
private theorem exists_isOpenEmbedding_halfSpaceOrSelf (n : ℕ) :
    ∃ j : EuclideanSpace ℝ (Fin n) → HalfSpaceOrSelf.{w} n, IsOpenEmbedding j ∧
      ∀ v, n = 0 ∨ 0 < halfSpaceFunctionalOrZero n (j v) := by
  -- Corestrict an open embedding `u` into the ambient space whose range lies in the half-space.
  have key (u : EuclideanSpace ℝ (Fin n) → ULift.{w} (EuclideanSpace ℝ (Fin n)))
      (hu : IsOpenEmbedding u) (hpos : ∀ v, n = 0 ∨ 0 < halfSpaceFunctionalOrZero n (u v))
      (hnn : ∀ v, 0 ≤ halfSpaceFunctionalOrZero n (u v)) :
      ∃ j : EuclideanSpace ℝ (Fin n) → HalfSpaceOrSelf.{w} n, IsOpenEmbedding j ∧
        ∀ v, n = 0 ∨ 0 < halfSpaceFunctionalOrZero n (j v) := by
    refine ⟨codRestrict u {x | 0 ≤ halfSpaceFunctionalOrZero n x} hnn, ⟨hu.isEmbedding.codRestrict _ _, ?_⟩, hpos⟩
    have : range (codRestrict u {x | 0 ≤ halfSpaceFunctionalOrZero n x} hnn) = Subtype.val ⁻¹' range u := by
      ext y
      simp
    rw [this]
    exact hu.isOpen_range.preimage continuous_subtypeVal
  cases n with
  | zero =>
    exact key ULift.up Homeomorph.ulift.symm.isOpenEmbedding (fun _ ↦ Or.inl rfl) (by simp)
  | succ m =>
    let c : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 2
    have hpos (v : EuclideanSpace ℝ (Fin (m + 1))) :
        0 < halfSpaceFunctionalOrZero.{w} (m + 1) (ULift.up (OpenPartialHomeomorph.univBall c 1 v)) := by
      have hv : OpenPartialHomeomorph.univBall c 1 v ∈ Metric.ball c 1 := by
        rw [← OpenPartialHomeomorph.univBall_target c one_pos]
        exact (OpenPartialHomeomorph.univBall c 1).map_source
          (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ v)
      have h0 := (PiLp.norm_apply_le (OpenPartialHomeomorph.univBall c 1 v - c) 0).trans_lt
        (by rwa [← dist_eq_norm])
      simp only [halfSpaceFunctionalOrZero_succ, euclideanHalfSpaceFunctional_apply]
      simp only [PiLp.sub_apply, c, Real.norm_eq_abs] at h0
      simp at h0
      linarith [abs_lt.1 h0]
    exact key (fun v ↦ ULift.up (OpenPartialHomeomorph.univBall c 1 v))
      (Homeomorph.ulift.symm.isOpenEmbedding.comp
        ((OpenPartialHomeomorph.univBall c 1).isOpenEmbedding
          (OpenPartialHomeomorph.univBall_source c 1)))
      (fun v ↦ Or.inr (hpos v)) (fun v ↦ (hpos v).le)

end SymplecticGeometry
