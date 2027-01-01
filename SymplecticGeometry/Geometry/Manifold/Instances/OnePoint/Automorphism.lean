/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The Möbius matrix of a biholomorphism of the Riemann sphere

A biholomorphism `f` of the Riemann sphere `OnePoint ℂ` is the Möbius transformation of an
invertible matrix (Tau Ceti's `Diffeomorph.exists_coe_eq_smul`). This file fixes one such matrix,
`f.mobiusMatrix hn`, and shows that it is determined up to a nonzero scalar, since two invertible
matrices with the same Möbius transformation differ by one
(`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`). Definitions that attach a matrix to a
biholomorphism of the sphere, such as `TauCeti.NodalGluing.Iso.componentMatrix`, go through it.

## Main definitions

* `Diffeomorph.mobiusMatrix`: a matrix whose Möbius transformation is a given biholomorphism of
  the Riemann sphere.

## Main results

* `Diffeomorph.apply_eq_mobiusMatrix_smul`: the biholomorphism is the Möbius transformation of
  that matrix.
* `Diffeomorph.exists_eq_smul_mobiusMatrix`: an invertible matrix whose Möbius transformation is
  the biholomorphism is a nonzero multiple of that matrix;
  `Diffeomorph.exists_eq_smul_mobiusMatrix_mul` is the same with a Möbius transformation first.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open scoped Manifold

namespace Diffeomorph

variable {n : WithTop ℕ∞} (f : OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (hn : n ≠ 0)

/-- **The Möbius matrix of a biholomorphism of the Riemann sphere.** A diffeomorphism `f` of
`OnePoint ℂ` of class `Cⁿ` with `n ≠ 0` for the complex structure is the Möbius transformation of
an invertible matrix (Tau Ceti's `Diffeomorph.exists_coe_eq_smul`); this is one such matrix. It is
determined up to a nonzero scalar (`Diffeomorph.exists_eq_smul_mobiusMatrix`). -/
def mobiusMatrix : GL (Fin 2) ℂ :=
  (f.exists_coe_eq_smul hn).choose

/-- A biholomorphism of the Riemann sphere is the Möbius transformation of its matrix. -/
theorem apply_eq_mobiusMatrix_smul (x : OnePoint ℂ) : f x = f.mobiusMatrix hn • x :=
  congrFun (f.exists_coe_eq_smul hn).choose_spec x

/-- **The Möbius matrix, after a Möbius transformation, up to a scalar.** If the biholomorphism
`f` sends `h • x` to `g • x` for every `x`, then `g` is a nonzero multiple of
`f.mobiusMatrix hn * h`. -/
theorem exists_eq_smul_mobiusMatrix_mul {g h : GL (Fin 2) ℂ} (hg : ∀ x, f (h • x) = g • x) :
    ∃ k : ℂ, k ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) =
      k • ((f.mobiusMatrix hn : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨k, hk, hkeq⟩ := (Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff
    (g := f.mobiusMatrix hn * h) (g' := g)).1 fun x ↦ by
    rw [mul_smul, ← apply_eq_mobiusMatrix_smul, hg]
  exact ⟨k, hk, by rw [hkeq, Units.val_mul]⟩

/-- **The Möbius matrix is determined up to a scalar.** An invertible matrix `g` whose Möbius
transformation is the biholomorphism `f` is a nonzero multiple of `f.mobiusMatrix hn`. -/
theorem exists_eq_smul_mobiusMatrix {g : GL (Fin 2) ℂ} (hg : ∀ x, f x = g • x) :
    ∃ k : ℂ, k ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) =
      k • (f.mobiusMatrix hn : Matrix (Fin 2) (Fin 2) ℂ) := by
  simpa using f.exists_eq_smul_mobiusMatrix_mul hn (h := 1) (by simpa using hg)

end Diffeomorph
