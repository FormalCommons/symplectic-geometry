/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Basic.ENNReal.Real
public import TauCeti.Analysis.Approximation.QuasiENorm.Basic

/-!
# Seminorms from `ℝ≥0∞`-valued functions

An extended seminorm, such as an `Lᵖ` norm of a map or of its derivatives, takes the value `∞`.
Where a function `f : V → ℝ≥0∞` is subadditive and absolutely homogeneous on a submodule `P`,
the elements of `P` at which `f` is finite form a submodule, and `f` read in `ℝ` is a seminorm
on it.

## Main definitions

* `SymplecticGeometry.IsENNRealSeminormOn P f`: `f` is subadditive and absolutely homogeneous
  on `P`.
* `SymplecticGeometry.IsENNRealSeminormOn.finiteSubmodule`: the elements of `P` at which `f` is
  finite.
* `SymplecticGeometry.IsENNRealSeminormOn.seminorm`: the seminorm `x ↦ (f x).toReal` on that
  submodule.

## Main results

* `SymplecticGeometry.IsENNRealSeminormOn.of_isRhoNorm_one`: a Tau Ceti quasi-norm with the
  triangle inequality is subadditive and absolutely homogeneous on all of `V`.
* `SymplecticGeometry.IsENNRealSeminormOn.finiteSubmodule_eq_inf`: for a Tau Ceti quasi-norm
  that is subadditive and absolutely homogeneous on `P`, the submodule of finite values is
  `P ⊓ TauCeti.QuasiENorm.finiteSubmodule`; `finiteSubmodule_eq_of_top` is the case `P = ⊤`.

## Relation to Tau Ceti's quasi-norms

Tau Ceti's `TauCeti.QuasiENorm` is an `ℝ≥0∞`-valued homogeneous function on the whole module
with a quasi-triangle inequality, and `TauCeti.QuasiENorm.finiteSubmodule` is the submodule where
it is finite (written `N x < ∞` there, `f x ≠ ∞` here). A quasi-norm with
`TauCeti.QuasiENorm.IsRhoNorm 1` is the case `P = ⊤` of `IsENNRealSeminormOn`, with the same
submodule of finite values. `IsENNRealSeminormOn` asks for the triangle inequality on a submodule
`P` only, as for a norm of derivatives, which is subadditive on differentiable maps but not on all
maps, and it adds the real `Seminorm` on the finite part, which Tau Ceti does not give.
-/

public section

open scoped ENNReal

namespace SymplecticGeometry

variable {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- An `ℝ≥0∞`-valued function `f` is subadditive and absolutely homogeneous on the
submodule `P`. -/
structure IsENNRealSeminormOn (P : Submodule 𝕜 V) (f : V → ℝ≥0∞) : Prop where
  add_le : ∀ x ∈ P, ∀ y ∈ P, f (x + y) ≤ f x + f y
  smul : ∀ (c : 𝕜), ∀ x ∈ P, f (c • x) = ‖c‖ₑ * f x

namespace IsENNRealSeminormOn

variable {P : Submodule 𝕜 V} {f : V → ℝ≥0∞}

theorem map_zero (h : IsENNRealSeminormOn P f) : f 0 = 0 := by
  simpa using h.smul 0 0 P.zero_mem

/-- The elements of `P` at which `f` is finite. -/
def finiteSubmodule (h : IsENNRealSeminormOn P f) : Submodule 𝕜 V where
  carrier := {x | x ∈ P ∧ f x ≠ ∞}
  add_mem' {x y} hx hy := ⟨P.add_mem hx.1 hy.1,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx.2, hy.2⟩) (h.add_le x hx.1 y hy.1)⟩
  zero_mem' := ⟨P.zero_mem, by simp [h.map_zero]⟩
  smul_mem' c x hx := ⟨P.smul_mem c hx.1, by
    rw [h.smul c x hx.1]; exact ENNReal.mul_ne_top eNorm_ne_top hx.2⟩

@[simp]
theorem mem_finiteSubmodule_iff (h : IsENNRealSeminormOn P f) {x : V} :
    x ∈ h.finiteSubmodule ↔ x ∈ P ∧ f x ≠ ∞ :=
  Iff.rfl

theorem finiteSubmodule_le (h : IsENNRealSeminormOn P f) : h.finiteSubmodule ≤ P :=
  fun _ hx ↦ hx.1

/-- The seminorm `x ↦ (f x).toReal` on the elements of `P` at which `f` is finite. -/
def seminorm (h : IsENNRealSeminormOn P f) : Seminorm 𝕜 h.finiteSubmodule :=
  Seminorm.of (fun x ↦ (f x).toReal)
    (fun x y ↦ by
      rw [Submodule.coe_add, ← ENNReal.toReal_add x.property.2 y.property.2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨x.property.2, y.property.2⟩)
        (h.add_le x x.property.1 y y.property.1))
    (fun c x ↦ by
      rw [Submodule.coe_smul, h.smul c x x.property.1, ENNReal.toReal_mul, toReal_eNorm])

@[simp]
theorem seminorm_apply (h : IsENNRealSeminormOn P f) (x : h.finiteSubmodule) :
    h.seminorm x = (f x).toReal :=
  (rfl)

theorem ofReal_seminorm (h : IsENNRealSeminormOn P f) (x : h.finiteSubmodule) :
    ENNReal.ofReal (h.seminorm x) = f x := by
  rw [seminorm_apply, ENNReal.ofReal_toReal x.property.2]

/-- A Tau Ceti quasi-norm that satisfies the triangle inequality (`IsRhoNorm 1`) is
subadditive and absolutely homogeneous on the whole module. -/
theorem of_isRhoNorm_one {N : TauCeti.QuasiENorm 𝕜 V} (hN : N.IsRhoNorm 1) :
    IsENNRealSeminormOn (⊤ : Submodule 𝕜 V) N where
  add_le x _ y _ := by simpa using hN.rpow_add_le x y
  smul c x _ := N.map_smul_eq_mul c x

/-- If a Tau Ceti quasi-norm is subadditive and absolutely homogeneous on `P`, the elements of
`P` at which it is finite are the elements of `P ⊓ TauCeti.QuasiENorm.finiteSubmodule`. -/
theorem finiteSubmodule_eq_inf {N : TauCeti.QuasiENorm 𝕜 V} (h : IsENNRealSeminormOn P N) :
    h.finiteSubmodule = P ⊓ N.finiteSubmodule := by
  ext x
  simp [lt_top_iff_ne_top]

/-- If a Tau Ceti quasi-norm is subadditive and absolutely homogeneous on the whole module, the
elements at which it is finite form `TauCeti.QuasiENorm.finiteSubmodule`. -/
theorem finiteSubmodule_eq_of_top {N : TauCeti.QuasiENorm 𝕜 V}
    (h : IsENNRealSeminormOn (⊤ : Submodule 𝕜 V) N) :
    h.finiteSubmodule = N.finiteSubmodule := by
  ext x
  simp [lt_top_iff_ne_top]

end IsENNRealSeminormOn

end SymplecticGeometry

end
