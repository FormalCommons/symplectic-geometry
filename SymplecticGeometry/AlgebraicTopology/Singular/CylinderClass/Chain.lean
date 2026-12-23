/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
import Batteries.Data.Fin.Fold

/-!
# Classes of cylinders along a chain of loops

For loops `f 0, …, f k` in `X` and classes of cylinders `c i` from `f i` to `f (i + 1)`, this file
defines their concatenation `SymplecticGeometry.CylinderClass.chain f c`, a class of cylinders from
`f 0` to `f k`, and the transport `SymplecticGeometry.CylinderClass.cast` of a class along
equalities of its two loops. The levels of a Floer trajectory are such a chain: the class of a
trajectory is the concatenation of the classes of its levels.

## Main definitions

* `SymplecticGeometry.CylinderClass.cast`: a class from `x` to `y` read as a class from `x'` to
  `y'`, for `x = x'` and `y = y'`; it is concatenation with the classes `CylinderClass.ofEq` of
  the constant cylinders (`cast_eq_trans_ofEq`).
* `SymplecticGeometry.CylinderClass.chain`: the concatenation `c 0 + ⋯ + c (k - 1)` of the classes
  along a chain of `k + 1` loops, with `chain_zero` for a chain of one loop and `chain_succ` for
  the concatenation with one more class at the end.
-/

public noncomputable section

namespace SymplecticGeometry.CylinderClass

variable {X : Type} [TopologicalSpace X] {x x' x'' y y' y'' : C(AddCircle (1 : ℝ), X)}

/-! ### Transport along equalities of loops -/

/-- A class of cylinders from `x` to `y`, read as a class from `x'` to `y'` along equalities
`x = x'` and `y = y'`. -/
def cast (hx : x = x') (hy : y = y') (c : CylinderClass x y) : CylinderClass x' y' :=
  hx ▸ hy ▸ c

/-- Transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl (c : CylinderClass x y) : c.cast rfl rfl = c :=
  (rfl)

/-- Two transports in a row are one transport. -/
@[simp]
theorem cast_cast (hx : x = x') (hy : y = y') (hx' : x' = x'') (hy' : y' = y'')
    (c : CylinderClass x y) : (c.cast hx hy).cast hx' hy' = c.cast (hx.trans hx') (hy.trans hy') :=
  by subst hx hy hx' hy'; rfl

/-- Transport along `x = x'` and `y = y'` is concatenation with the classes `CylinderClass.ofEq`
of the constant cylinders: from `x'` back to `x` before `c`, and from `y` to `y'` after it. -/
theorem cast_eq_trans_ofEq (hx : x = x') (hy : y = y') (c : CylinderClass x y) :
    c.cast hx hy = (ofEq hx).symm.trans (c.trans (ofEq hy)) := by
  subst hx hy
  rw [cast_rfl, ofEq_rfl, symm_refl, refl_trans, ofEq_rfl, trans_refl]

/-! ### Concatenation along a chain of loops -/

/-- **The concatenation of classes of cylinders along a chain of loops.** For loops
`f 0, …, f k` and classes `c i` from `f i` to `f (i + 1)`, the class `c 0 + ⋯ + c (k - 1)` from
`f 0` to `f k`, the class `refl (f 0)` for `k = 0`: the dependent left fold `Fin.dfoldl` of
`CylinderClass.trans` along the chain. -/
def chain {k : ℕ} (f : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)) :
    CylinderClass (f 0) (f (Fin.last k)) :=
  Fin.dfoldl k (fun i ↦ CylinderClass (f 0) (f i)) (fun i b ↦ b.trans (c i)) (refl (f 0))

/-- The concatenation along a chain of one loop is the class of the constant cylinder. -/
@[simp]
theorem chain_zero (f : Fin 1 → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin 0, CylinderClass (f i.castSucc) (f i.succ)) : chain f c = refl (f 0) :=
  Fin.dfoldl_zero _ _

/-- The concatenation along a chain of `k + 2` loops is the concatenation along its first `k + 1`
loops, followed by the last class. -/
theorem chain_succ {k : ℕ} (f : Fin (k + 2) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin (k + 1), CylinderClass (f i.castSucc) (f i.succ)) :
    chain f c =
      (chain (fun i : Fin (k + 1) ↦ f i.castSucc) fun i ↦ c i.castSucc).trans (c (Fin.last k)) :=
  Fin.dfoldl_succ_last _ _

/-- The concatenation along a chain of two loops is the one class between them. -/
@[simp]
theorem chain_one (f : Fin 2 → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin 1, CylinderClass (f i.castSucc) (f i.succ)) : chain f c = c 0 := by
  rw [chain_succ, chain_zero]
  exact refl_trans _

end SymplecticGeometry.CylinderClass

end
