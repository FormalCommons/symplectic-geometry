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
  along a chain of `k + 1` loops, with `chain_zero` for a chain of one loop, `chain_succ` for
  the concatenation with one more class at the end, and the induction principle `chain_induction`
  built on them.

## Main results

* `SymplecticGeometry.CylinderClass.cast_chain_eq_of_finCast`: the concatenation does not change
  when the chain is reindexed along an equality `m = k` of its lengths.
* `SymplecticGeometry.CylinderClass.chain_trans_trans_symm`: replacing each class `c i` of a chain
  by `e i`, then `c i`, then the reverse of `e (i + 1)`, for classes `e j` from other loops `g j`
  to the loops of the chain, gives the chain along `g` whose concatenation is `chain f c` between
  `e 0` and the reverse of the last `e`.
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

/-- **Induction along a chain.** A property `motive k f c (chain f c)` of the concatenations holds
for every chain if it holds for `refl (f 0)` on each chain of one loop, and if, for each chain `f`
of `k + 2` loops, it passes from any class `b` from `f 0` to `f (Fin.last k).castSucc`, taken on
the chain of the first `k + 1` loops, to `b` followed by `c (Fin.last k)`, taken on `f`.

Unlike `chain_succ`, the step gives the shorter concatenation as a class `b` from `f 0`, not from
`f (Fin.castSucc 0)`, so that lemmas about `trans` rewrite it; in the induction hypothesis,
`dsimp only [Fin.castSucc_zero]` puts `f 0` in place of `f (Fin.castSucc 0)`. -/
@[elab_as_elim]
theorem chain_induction
    {motive : ∀ (k : ℕ) (f : Fin (k + 1) → C(AddCircle (1 : ℝ), X)),
      (∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)) →
        CylinderClass (f 0) (f (Fin.last k)) → Prop}
    (zero : ∀ f c, motive 0 f c (refl (f 0)))
    (succ : ∀ k f c (b : CylinderClass (f 0) (f (Fin.last k).castSucc)),
      motive k (fun i ↦ f i.castSucc) (fun i ↦ c i.castSucc) b →
        motive (k + 1) f c (b.trans (c (Fin.last k))))
    {k : ℕ} (f : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)) : motive k f c (chain f c) := by
  induction k with
  | zero => exact chain_zero f c ▸ zero f c
  | succ k ih => exact chain_succ f c ▸ succ k f c _ (ih _ _)

/-- The concatenation along a chain of two loops is the one class between them. -/
@[simp]
theorem chain_one (f : Fin 2 → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin 1, CylinderClass (f i.castSucc) (f i.succ)) : chain f c = c 0 := by
  rw [chain_succ, chain_zero]
  exact refl_trans _

/-- **Conjugating the classes of a chain at its loops telescopes.** For loops `f 0, …, f k` and
`g 0, …, g k`, classes `c i` of cylinders from `f i` to `f (i + 1)` and classes `e j` from `g j`
to `f j`, the concatenation along `g` of the classes `e i` followed by `c i` and by the reverse of
`e (i + 1)` is `e 0` followed by `chain f c` and by the reverse of `e k`: the classes `e j` at the
inner loops cancel. -/
theorem chain_trans_trans_symm {k : ℕ} (f g : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ))
    (e : ∀ j, CylinderClass (g j) (f j)) :
    chain g (fun i ↦ (e i.castSucc).trans ((c i).trans (e i.succ).symm)) =
      (e 0).trans ((chain f c).trans (e (Fin.last k)).symm) := by
  revert g e
  refine chain_induction (fun f c g e ↦ ?_) (fun k f c b ih g e ↦ ?_) f c
  · rw [chain_zero, refl_trans]
    exact (trans_symm _).symm
  · have h := ih (fun j ↦ g j.castSucc) fun j ↦ e j.castSucc
    dsimp only [Fin.castSucc_zero, Fin.castSucc_succ] at h
    rw [chain_succ]
    -- the shorter chain along `g` that `chain_succ` splits off runs from `g (Fin.castSucc 0)`, and
    -- the last class ends at `g (Fin.last k).succ`; `dsimp` puts `g 0` and `g (Fin.last (k + 1))`
    -- in their place
    dsimp only [Fin.castSucc_zero, Fin.succ_last]
    rw [h]
    simp only [trans_assoc, symm_trans_trans]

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
