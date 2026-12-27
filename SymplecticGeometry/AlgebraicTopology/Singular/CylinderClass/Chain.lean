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
  the constant cylinders (`cast_eq_trans_ofEq`), and it commutes with concatenation
  (`cast_trans`).
* `SymplecticGeometry.CylinderClass.chain`: the concatenation `c 0 + ⋯ + c (k - 1)` of the classes
  along a chain of `k + 1` loops, with `chain_zero` for a chain of one loop and `chain_succ` for
  the concatenation with one more class at the end.

## Main results

* `SymplecticGeometry.CylinderClass.cast_chain_eq_of_finCast`: the concatenation does not change
  when the chain is reindexed along an equality `m = k` of its lengths.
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

/-- The class of a homotopy read between equal loops (`ContinuousMap.Homotopy.cast`) is the class
of the homotopy, transported along the same equalities. -/
@[simp]
theorem mk_cast (w : ContinuousMap.Homotopy x y) (hx : x = x') (hy : y = y') :
    mk (w.cast hx hy) = (mk w).cast hx hy := by
  subst hx hy
  rfl

/-- Transport along `x = x'` and `y = y'` is concatenation with the classes `CylinderClass.ofEq`
of the constant cylinders: `ofEq hx.symm` from `x'` to `x` before `c`, and `ofEq hy` from `y` to
`y'` after it. -/
theorem cast_eq_trans_ofEq (hx : x = x') (hy : y = y') (c : CylinderClass x y) :
    c.cast hx hy = (ofEq hx.symm).trans (c.trans (ofEq hy)) := by
  subst hx hy
  simp

/-- Transport commutes with concatenation: transporting `c.trans c'` along `x = x'` and `z = z'`
is concatenating the transports of `c` along `x = x'`, `y = y'` and of `c'` along `y = y'`,
`z = z'`. -/
theorem cast_trans {z z' : C(AddCircle (1 : ℝ), X)} (hx : x = x') (hy : y = y') (hz : z = z')
    (c : CylinderClass x y) (c' : CylinderClass y z) :
    (c.trans c').cast hx hz = (c.cast hx hy).trans (c'.cast hy hz) := by
  subst hx hy hz
  simp only [cast_rfl]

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

/-- **Reindexing a chain along `m = k`.** For loops `f' j` equal to `f (Fin.cast _ j)` and classes
`c' i` that are the classes `c (Fin.cast h i)` read between these loops, the concatenation along
`f'` and that along `f` agree, once both are read between the same two loops. -/
theorem cast_chain_eq_of_finCast {k m : ℕ} (h : m = k) {f : Fin (k + 1) → C(AddCircle (1 : ℝ), X)}
    {c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)}
    {f' : Fin (m + 1) → C(AddCircle (1 : ℝ), X)}
    (hf : ∀ j, f' j = f (Fin.cast (congrArg (· + 1) h) j))
    {c' : ∀ i : Fin m, CylinderClass (f' i.castSucc) (f' i.succ)}
    (hc : ∀ i, c' i = (c (Fin.cast h i)).cast (by rw [hf]; exact congrArg f (Fin.ext rfl))
      (by rw [hf]; exact congrArg f (Fin.ext rfl)))
    (hx : f' 0 = x) (hy : f' (Fin.last m) = y) (hx' : f 0 = x) (hy' : f (Fin.last k) = y) :
    (chain f' c').cast hx hy = (chain f c).cast hx' hy' := by
  subst h
  obtain rfl : f' = f := funext hf
  obtain rfl : c' = c := funext fun i ↦ (hc i).trans (cast_rfl _)
  rfl

end SymplecticGeometry.CylinderClass

end
