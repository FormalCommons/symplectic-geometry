/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Basic
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate

/-!
# The cores of the components of a tree of spheres

Let `C : TreeCurve L` be a tree of spheres and `ρ₀` a radius. The core `C.core ρ₀ v` of a
component `v` is the set of points `z` of its sphere `OnePoint ℂ` that lie outside the open disc
of radius `ρ₀` about each special point `c` of `v`, flag points and marks alike. The disc about
`c` is measured in the Möbius coordinate `OnePoint.centeredMatrix c`, that is in `z - c` for
finite `c` and in `1 / z` for `c = ∞`, as `StableCurve.TreeCurve.centeredCoord` measures the
necks of the plumbing. In homogeneous coordinates, `z` lies outside that disc when the vector
`![a, b] = adjugate (OnePoint.centeredMatrix c) *ᵥ OnePoint.toHomogeneous z` satisfies
`ρ₀ * ‖b‖ ≤ ‖a‖`, the form in which `StableCurve.TreeCurve.offNecks` states its discs.

Following [Pardon2016], §C.4, the gluing of a tree keeps each component at its own scale, away
from its special points; the cores are the parts of the components that it keeps.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.core`: the core of a component.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.coe_mem_core_iff` and
  `SymplecticGeometry.StableCurve.TreeCurve.infty_mem_core_iff`: membership in the core as
  explicit inequalities, `ρ₀ ≤ ‖w - a‖` at a finite special point `a` and `ρ₀ * ‖w‖ ≤ 1` at a
  special point `∞`.
* `SymplecticGeometry.StableCurve.TreeCurve.isClosed_core` and
  `SymplecticGeometry.StableCurve.TreeCurve.isCompact_core`: the core is closed, hence compact.
* `SymplecticGeometry.StableCurve.TreeCurve.notMem_core_of_mem_specialPoints`: for `0 < ρ₀`, the
  core contains no special point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public noncomputable section

open Set Metric TauCeti
open scoped Matrix OnePoint

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L) (ρ₀ : ℝ) (v : C.V)

/-- **The core of a component of a tree of spheres.** The points `z` of the component `v` that
lie outside the open disc of radius `ρ₀` about every special point `c` of `v`, the disc being
measured in the Möbius coordinate `OnePoint.centeredMatrix c`: with `![a, b]` the coordinates
`adjugate (OnePoint.centeredMatrix c) *ᵥ OnePoint.toHomogeneous z` of `z` at `c`,
`ρ₀ * ‖b‖ ≤ ‖a‖`. -/
def core : Set (OnePoint ℂ) :=
  {z | ∀ c ∈ C.marking.specialPoints v,
    ρ₀ * ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 1‖ ≤
      ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 0‖}

variable {C ρ₀ v}

theorem mem_core_iff {z : OnePoint ℂ} : z ∈ C.core ρ₀ v ↔
    ∀ c ∈ C.marking.specialPoints v,
      ρ₀ * ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 1‖ ≤
        ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 0‖ :=
  Iff.rfl

/-- **Membership in the core at a finite point**, as explicit inequalities: `w` lies at distance
at least `ρ₀` from every finite special point `a` of `v`, and, if `∞` is a special point of `v`,
`ρ₀ * ‖w‖ ≤ 1`, that is `w` lies outside the disc `‖1 / w‖ < ρ₀` about `∞`. -/
theorem coe_mem_core_iff {w : ℂ} : (w : OnePoint ℂ) ∈ C.core ρ₀ v ↔
    (∀ a : ℂ, (a : OnePoint ℂ) ∈ C.marking.specialPoints v → ρ₀ ≤ ‖w - a‖) ∧
      (∞ ∈ C.marking.specialPoints v → ρ₀ * ‖w‖ ≤ 1) := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun ha ↦ ?_⟩, fun ⟨h₁, h₂⟩ c hc ↦ ?_⟩
  · simpa [Matrix.adjugate_fin_two, sub_eq_add_neg] using h _ ha
  · simpa [Matrix.adjugate_fin_two] using h _ ha
  · induction c using OnePoint.rec with
    | infty => simpa [Matrix.adjugate_fin_two] using h₂ hc
    | coe a => simpa [Matrix.adjugate_fin_two, sub_eq_add_neg] using h₁ a hc

/-- **Membership of `∞` in the core**: `∞` lies in the core unless it is a special point of `v`
and `0 < ρ₀`. -/
theorem infty_mem_core_iff : ∞ ∈ C.core ρ₀ v ↔ (∞ ∈ C.marking.specialPoints v → ρ₀ ≤ 0) := by
  refine ⟨fun h ha ↦ by simpa [Matrix.adjugate_fin_two] using h _ ha, fun h c hc ↦ ?_⟩
  induction c using OnePoint.rec with
  | infty => simpa [Matrix.adjugate_fin_two] using h hc
  | coe a => simp [Matrix.adjugate_fin_two]

/-- **The core is closed** in the sphere `OnePoint ℂ`: it is the intersection of finitely many
complements of Möbius images of open discs. -/
theorem isClosed_core : IsClosed (C.core ρ₀ v) := by
  set A : OnePoint ℂ → GL (Fin 2) ℂ := fun c ↦
    (Matrix.GeneralLinearGroup.mkOfDetNeZero _ (OnePoint.det_centeredMatrix_ne_zero c)).adjugate
  -- The point `z` lies outside the disc about `c` when `A c • z` lies outside the disc about `0`.
  have key : ∀ c z : OnePoint ℂ,
      ρ₀ * ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 1‖ ≤
          ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 0‖ ↔
        A c • z ∉ ((↑) : ℂ → OnePoint ℂ) '' ball 0 ρ₀ := fun c z ↦ by
    classical
    rw [← OnePoint.ofHomogeneous_mulVec_toHomogeneous, Matrix.GeneralLinearGroup.coe_adjugate,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, OnePoint.ofHomogeneous_mem_image_coe_ball_iff,
      not_lt]
  have : C.core ρ₀ v = ⋂ c ∈ C.marking.specialPoints v,
      (fun z ↦ A c • z) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' ball 0 ρ₀)ᶜ := by
    ext z
    simp only [mem_core_iff, mem_iInter, mem_preimage, mem_compl_iff, key]
  rw [this]
  exact isClosed_biInter fun c _ ↦
    (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl.preimage (continuous_const_smul _)

/-- **The core is compact**, being closed in the sphere. -/
theorem isCompact_core : IsCompact (C.core ρ₀ v) :=
  isClosed_core.isCompact

/-- **The core contains no special point**: for `0 < ρ₀`, a special point `c` of `v` lies in the
disc of radius `ρ₀` about itself. -/
theorem notMem_core_of_mem_specialPoints (hρ₀ : 0 < ρ₀) {c : OnePoint ℂ}
    (hc : c ∈ C.marking.specialPoints v) : c ∉ C.core ρ₀ v := fun h ↦ by
  have hle := h c hc
  rw [← OnePoint.centeredMatrix_mulVec_zero_one, Matrix.adjugate_mulVec_mulVec] at hle
  have hdet := OnePoint.det_centeredMatrix_ne_zero c
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, norm_zero, mul_one] at hle
  exact hle.not_gt (by positivity)

end TreeCurve

end SymplecticGeometry.StableCurve

end
