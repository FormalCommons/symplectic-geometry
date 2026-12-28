/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Chain
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Torsor

/-!
# Concatenation of classes of cylinders and the action of the torus classes

The torus classes of the class of a loop `x` act on the classes of cylinders from `x`
(`SymplecticGeometry/AlgebraicTopology/Singular/CylinderClass/Torsor.lean`). This file shows how
that action meets the concatenation `SymplecticGeometry.CylinderClass.trans` of classes:

* `SymplecticGeometry.CylinderClass.trans_symm_rev`: reversing a concatenation concatenates the
  reversed classes in the other order.
* `SymplecticGeometry.CylinderClass.coe_trans_vsub_trans`: putting one class `δ` from `x'` to `x`
  before two classes from `x` to `y` keeps their difference, as a homology class.
* `SymplecticGeometry.CylinderClass.trans_vadd`: so the translation by a torus class commutes with
  putting `δ` in front, the torus class being read for `x'` in place of `x`.
* `SymplecticGeometry.CylinderClass.vadd_trans`: the translation commutes with putting a class
  after.
* `SymplecticGeometry.CylinderClass.trans_vsub_trans`: putting one class after two classes from
  `x` to `y` keeps their difference.
* `SymplecticGeometry.CylinderClass.coe_cast_vsub_cast`: transporting two classes along the same
  equalities of loops keeps their difference, as a homology class.
* `SymplecticGeometry.CylinderClass.vsub_trans_chain`: for classes `d j` from one loop to each
  loop of a chain, the difference of the last one with the first one followed by the
  concatenation along the chain is the sum of the differences at the steps of the chain.
* `SymplecticGeometry.CylinderClass.chain_trans_trans_symm`: replacing each class `c i` of a chain
  by `e i`, then `c i`, then the reverse of `e (i + 1)`, for classes `e j` from other loops `g j`
  to the loops of the chain, gives the chain along `g` whose concatenation is `chain f c` between
  `e 0` and the reverse of the last `e`.
* `SymplecticGeometry.CylinderClass.coe_chain_vsub_chain`: the difference of the concatenations
  of two chains of classes along the same loops is the sum of the differences of their classes.
* `SymplecticGeometry.CylinderClass.trans_symm_trans_trans` and
  `SymplecticGeometry.CylinderClass.vadd_symm_trans_vadd`: the class `β.symm.trans β'` from the
  end of `β` to the end of `β'`, for two classes `β`, `β'` from the same loop, does not change
  when one class is put in front of both, or when both are translated by one torus class.

These are the steps by which a change of the reference loop of a free homotopy class of loops
commutes with the action of its torus classes on cappings.
-/

public section

namespace SymplecticGeometry.CylinderClass

variable {X : Type} [TopologicalSpace X] {x x' y z : C(AddCircle (1 : ℝ), X)}

/-- **Reversing a concatenation** of classes of cylinders concatenates the reversed classes in the
other order. -/
theorem trans_symm_rev (β : CylinderClass x y) (β' : CylinderClass y z) :
    (β.trans β').symm = β'.symm.trans β.symm := by
  induction β using ind with | h w =>
  induction β' using ind with | h w' =>
  rw [← mk_trans, ← mk_symm, ← mk_symm, ← mk_symm, ← mk_trans,
    ContinuousMap.Homotopy.symm_trans]

/-- **Concatenating in front keeps differences**: for a class `δ` of cylinders from `x'` to `x`
and classes `β β'` from `x` to `y`, the difference of `δ.trans β` and `δ.trans β'`, a torus class
of `x'`, is the homology class `β -ᵥ β'`. -/
@[simp]
theorem coe_trans_vsub_trans (δ : CylinderClass x' x) (β β' : CylinderClass x y) :
    (↑(δ.trans β -ᵥ δ.trans β' : torusClasses (ZerothHomotopy.mk x')) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) =
      ↑(β -ᵥ β' : torusClasses (ZerothHomotopy.mk x)) := by
  induction δ using ind with | h v =>
  induction β using ind with | h w =>
  induction β' using ind with | h w' =>
  rw [← mk_trans, ← mk_trans, coe_mk_vsub_mk, coe_mk_vsub_mk,
    ContinuousMap.Homotopy.cylinderHomologyClass_trans_trans,
    ContinuousMap.Homotopy.cylinderHomologyClass_self, zero_add]

/-- **Translation commutes with concatenating in front.** For a class `δ` of cylinders from `x'`
to `x`, a class `β` from `x` to `y`, and torus classes `h` of `x` and `h'` of `x'` that are the
same homology class, `δ.trans (h +ᵥ β) = h' +ᵥ δ.trans β`. -/
theorem trans_vadd (δ : CylinderClass x' x) {h : torusClasses (ZerothHomotopy.mk x)}
    {h' : torusClasses (ZerothHomotopy.mk x')}
    (hh : (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) = h') (β : CylinderClass x y) :
    δ.trans (h +ᵥ β) = h' +ᵥ δ.trans β := by
  rw [eq_vadd_iff_vsub_eq, Subtype.ext_iff, coe_trans_vsub_trans, vadd_vsub, hh]

/-- **Translation commutes with concatenating after**: for a torus class `h` of `x`, a class `β`
of cylinders from `x` to `y` and a class `γ` from `y` to `z`,
`(h +ᵥ β).trans γ = h +ᵥ β.trans γ`. -/
theorem vadd_trans (h : torusClasses (ZerothHomotopy.mk x)) (β : CylinderClass x y)
    (γ : CylinderClass y z) : (h +ᵥ β).trans γ = h +ᵥ β.trans γ := by
  rw [vadd_def, vadd_def, trans_assoc]

/-- **Putting one class in front of two classes and comparing them cancels it**: for a class `δ`
from `x'` to `x` and classes `β` from `x` to `y` and `β'` from `x` to `z`,
`(δ.trans β).symm.trans (δ.trans β') = β.symm.trans β'`. -/
@[simp]
theorem trans_symm_trans_trans (δ : CylinderClass x' x) (β : CylinderClass x y)
    (β' : CylinderClass x z) : (δ.trans β).symm.trans (δ.trans β') = β.symm.trans β' := by
  rw [trans_symm_rev, trans_assoc, symm_trans_trans]

/-- **Translating two classes by one torus class and comparing them cancels it**: for a torus
class `h` of `x` and classes `β` from `x` to `y` and `β'` from `x` to `z`,
`(h +ᵥ β).symm.trans (h +ᵥ β') = β.symm.trans β'`. -/
@[simp]
theorem vadd_symm_trans_vadd (h : torusClasses (ZerothHomotopy.mk x)) (β : CylinderClass x y)
    (β' : CylinderClass x z) : (h +ᵥ β).symm.trans (h +ᵥ β') = β.symm.trans β' := by
  rw [vadd_def, vadd_def, trans_symm_trans_trans]

/-- **Concatenating after keeps differences**: for classes `β β'` of cylinders from `x` to `y`
and a class `γ` from `y` to `z`, the difference of `β.trans γ` and `β'.trans γ` is `β -ᵥ β'`. -/
@[simp]
theorem trans_vsub_trans (β β' : CylinderClass x y) (γ : CylinderClass y z) :
    (β.trans γ -ᵥ β'.trans γ : torusClasses (ZerothHomotopy.mk x)) = β -ᵥ β' := by
  conv_lhs => rw [← vsub_vadd β β', vadd_trans]
  exact vadd_vsub _ _

/-- **Transport keeps differences**: transporting two classes `β β'` of cylinders from `x` to `y`
along the same equalities `x = x'` and `y = y'` keeps their difference, as a homology class. -/
@[simp]
theorem coe_cast_vsub_cast {y' : C(AddCircle (1 : ℝ), X)} (hx : x = x') (hy : y = y')
    (β β' : CylinderClass x y) :
    (↑(β.cast hx hy -ᵥ β'.cast hx hy : torusClasses (ZerothHomotopy.mk x')) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) =
      ↑(β -ᵥ β' : torusClasses (ZerothHomotopy.mk x)) := by
  subst hx hy
  simp only [cast_rfl]

/-- **Differences telescope along a chain.** For loops `f 0, …, f k`, classes `c i` of cylinders
from `f i` to `f (i + 1)`, and classes `d j` from one loop `r` to each `f j`, the difference of
`d k` with `d 0` followed by the concatenation `chain f c` is the sum over `i < k` of the
differences of `d (i + 1)` with `d i` followed by `c i`. -/
theorem vsub_trans_chain {r : C(AddCircle (1 : ℝ), X)} {k : ℕ}
    (f : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ))
    (d : ∀ j, CylinderClass r (f j)) :
    (d (Fin.last k) -ᵥ (d 0).trans (chain f c) : torusClasses (ZerothHomotopy.mk r)) =
      ∑ i, (d i.succ -ᵥ (d i.castSucc).trans (c i)) := by
  induction k with
  | zero =>
    rw [chain_zero, trans_refl, Fin.sum_univ_zero]
    exact vsub_self _
  | succ k ih =>
    -- `chain_succ` splits off the last class; the remaining chain starts at `f (Fin.castSucc 0)`,
    -- which is `f 0` only up to unfolding, so the steps are stated as a `calc`.
    calc d (Fin.last (k + 1)) -ᵥ (d 0).trans (chain f c)
        = d (Fin.last k).succ -ᵥ ((d (Fin.castSucc 0)).trans
            (chain (fun j ↦ f j.castSucc) fun i ↦ c i.castSucc)).trans (c (Fin.last k)) :=
          congrArg (d _ -ᵥ ·) ((congrArg _ (chain_succ f c)).trans (trans_assoc _ _ _).symm)
      _ = (d (Fin.last k).succ -ᵥ (d (Fin.last k).castSucc).trans (c (Fin.last k))) +
            (d (Fin.last k).castSucc -ᵥ (d (Fin.castSucc 0)).trans
              (chain (fun j ↦ f j.castSucc) fun i ↦ c i.castSucc)) := by
          rw [← trans_vsub_trans _ _ (c (Fin.last k)), vsub_add_vsub_cancel]
      _ = ∑ i, (d i.succ -ᵥ (d i.castSucc).trans (c i)) := by
          rw [ih (fun j ↦ f j.castSucc) (fun i ↦ c i.castSucc) fun j ↦ d j.castSucc,
            Fin.sum_univ_castSucc, add_comm]
          -- the summands agree up to `Fin.succ_castSucc`, which holds by unfolding `Fin`
          rfl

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
  induction k with
  | zero =>
    rw [chain_zero, chain_zero, refl_trans]
    exact (trans_symm _).symm
  | succ k ih =>
    -- `chain_succ` splits off the last class; the shorter chain starts at `g (Fin.castSucc 0)`,
    -- which is `g 0` only up to unfolding `Fin`, so `rw` cannot rewrite it in the goal and the
    -- induction hypothesis is applied under `congrArg`
    refine ((chain_succ g _).trans
      (congrArg (fun b : CylinderClass (g (Fin.castSucc 0)) (g (Fin.last k).castSucc) ↦
        b.trans ((e (Fin.last k).castSucc).trans
          ((c (Fin.last k)).trans (e (Fin.last k).succ).symm)))
      (ih (fun j ↦ f j.castSucc) (fun j ↦ g j.castSucc) (fun i ↦ c i.castSucc)
        fun j ↦ e j.castSucc))).trans ?_
    rw [chain_succ f c]
    simp only [trans_assoc, symm_trans_trans]
    -- `e (Fin.castSucc 0)` on the left is `e 0` on the right
    exact congrArg (e 0).trans (trans_assoc _ _ _).symm

/-- **The differences of two chains add up along the chain.** For loops `f 0, …, f k` and classes
`c i` and `d i` of cylinders from `f i` to `f (i + 1)`, the difference of the concatenations
`chain f d` and `chain f c` is, as a homology class, the sum over `i < k` of the differences of
`d i` and `c i`. -/
theorem coe_chain_vsub_chain {k : ℕ} (f : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (c d : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)) :
    (↑(chain f d -ᵥ chain f c : torusClasses (ZerothHomotopy.mk (f 0))) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) =
      ∑ i, ↑(d i -ᵥ c i : torusClasses (ZerothHomotopy.mk (f i.castSucc))) := by
  induction k with
  | zero => rw [Fin.sum_univ_zero, chain_zero, chain_zero, vsub_self, ZeroMemClass.coe_zero]
  | succ k ih =>
    -- as in `chain_trans_trans_symm`, the middle term is put in under `congrArg`
    rw [chain_succ f d]
    refine (congrArg Subtype.val (vsub_add_vsub_cancel _
      ((chain (fun j ↦ f j.castSucc) fun i ↦ d i.castSucc).trans (c (Fin.last k)))
      (chain f c))).symm.trans ?_
    rw [chain_succ f c, AddSubgroup.coe_add, coe_trans_vsub_trans, trans_vsub_trans, ih,
      Fin.sum_univ_castSucc, add_comm]

end SymplecticGeometry.CylinderClass

end
