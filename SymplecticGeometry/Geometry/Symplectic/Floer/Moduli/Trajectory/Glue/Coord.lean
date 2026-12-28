/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Param
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The coordinate of a class of the glued trajectory domain

Let `D` be a trajectory domain, `a j ≥ 0` a real parameter at each break `j` and `t f` a complex
parameter at each node, and `τ = D.glueParam a t` the gluing parameters of `Glue/Param.lean`. The
smoothing `TreeCurve.smoothing` of `D.toTreeCurve` in the centred coordinates
`TreeCurve.centeredCoord` merges the components joined by nodes with `τ f ≠ 0` into classes, and
reads each class in the coordinate of its base component, through the Möbius transformations
`TreeCurve.smoothingMoebius`. This file gives, on each class, the coordinate in which the
cylinders of `D` that it contains form one cylinder, with the standard shifts.

**The run of a class.** The cylinders that lie in a class `c` are those of indices
`TrajectoryDomain.glueRun D a t c`. They are consecutive, since the path in the tree between two
cylinders runs through the cylinders between them, and a class contains the path between any two
of its components (`TrajectoryDomain.glueRun_eq_Icc`); we write `j` and `k` for the first and the
last index (`TrajectoryDomain.glueRunStart`, `TrajectoryDomain.glueRunEnd`).

**The shifts.** With `a l = e^{-2 R_l}`, so that `-log a l = 2 R_l`, the shift of the cylinder `i`
is `c_i = d_i - (∑ d) / n`, where `d_i = -∑_{i ≤ l < k} log a l` and the sum runs over the `n`
cylinders of the run (`TrajectoryDomain.glueShift`). Thus `c_l - c_{l+1} = 2 R_l`
(`TrajectoryDomain.glueShift_castSucc_sub_glueShift_succ`) and the shifts of the run sum to `0`
(`TrajectoryDomain.sum_glueShift`); a single break gives the shifts `R` and `-R`.

**The coordinate.** `TrajectoryDomain.glueCoord D a t c : GL (Fin 2) ℂ` is the Möbius
transformation from the coordinate of the base component of `c` to the new one: the identity on a
class with no cylinder, and on a class with cylinders the inverse of the Möbius transformation of
the cylinder `j` followed by `z ↦ e^{-2π c_j} z`. The plumbing of the break `l` identifies
`z = w / τ` between the coordinate `z` of the cylinder `l` and `w` of the cylinder `l + 1`
(`TrajectoryDomain.transitionMatrix_branchMatrix_cylinders`), and
`τ = a l ^ (2π) = e^{-2π (c_l - c_{l+1})}`. So the cylinder `i` of the run, read in the new
coordinate, is `z ↦ e^{-2π c_i} z`
(`TrajectoryDomain.glueCoord_mul_smoothingMoebius_cylinders_smul_coe`): in the coordinate
`s + i t = log ζ / (2π)` of the class it is the cylinder `i` shifted by `c_i`, with no twist. In
particular the points `0` and `∞` of every cylinder of the run, such as the mark `x⁻` or the flag
point of the break `j - 1` on the cylinder `j` and the mark `x⁺` or the flag point of the break
`k` on the cylinder `k`, go to `0` and `∞`
(`TrajectoryDomain.glueCoord_smul_smoothingPoint_of_eq_zero`,
`TrajectoryDomain.glueCoord_smul_smoothingPoint_of_eq_infty`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueRun`: the indices of the cylinders of a class.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueShift`: the shifts of the cylinders of a class.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueCoord`: the change of coordinate on a class.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.glueRun_eq_Icc`: the cylinders of a class are
  consecutive.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueShift_castSucc_sub_glueShift_succ` and
  `SymplecticGeometry.Floer.TrajectoryDomain.sum_glueShift`: the shifts of consecutive cylinders
  differ by `-log a l`, and the shifts of a run sum to `0`.
* `SymplecticGeometry.Floer.TrajectoryDomain.coe_glueCoord_mul_smoothingMoebius_cylinders`: on the
  cylinder `i` of a run, the new coordinate is the multiplication by `e^{-2π c_i}`.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueCoord_smul_smoothingPoint_of_eq_zero` and
  `SymplecticGeometry.Floer.TrajectoryDomain.glueCoord_smul_smoothingPoint_of_eq_infty`: the
  positions of the points `0` and `∞` of the cylinders of a run go to `0` and `∞`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
-/

public noncomputable section

open Set Finset TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped Matrix OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The branch matrices along the cylinders -/

/-- **The branch matrix of a break**, in the centred coordinates: `!![1, 0; 0, τ]`, the map
`w ↦ w / τ` from the coordinate of the cylinder `l + 1` to that of the cylinder `l`. -/
theorem branchMatrix_breakBranch (τ : D.Flag → ℂ) (l : Fin D.length) :
    D.branchMatrix D.centeredCoord τ (D.breakBranch l) = !![1, 0; 0, τ (D.breakNode l)] := by
  rw [TreeCurve.branchMatrix_def, centeredCoord_breakBranch, centeredCoord_rev_breakBranch,
    Matrix.adjugate_one, Matrix.mul_one, breakNode_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The transition matrix between two cylinders.** For `i ≤ i'`, the transition matrix of the
branch matrices in the centred coordinates from the cylinder `i` to the cylinder `i'` is
`!![1, 0; 0, ∏ τ]`, the product over the breaks `l` with `i ≤ l < i'`. -/
theorem transitionMatrix_branchMatrix_cylinders (τ : D.Flag → ℂ) {i i' : Fin (D.length + 1)}
    (hii' : i ≤ i') :
    D.transitionMatrix (D.branchMatrix D.centeredCoord τ) (D.cylinders i) (D.cylinders i') =
      !![1, 0; 0, ∏ l : Fin D.length with i ≤ l.castSucc ∧ l.castSucc < i',
        τ (D.breakNode l)] := by
  induction i' using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 hii'
    rw [TreeCurve.transitionMatrix_self, Finset.filter_false_of_mem (by simp),
      Finset.prod_empty, Matrix.one_fin_two]
  | succ l ih =>
    rcases eq_or_lt_of_le hii' with rfl | hlt
    · rw [TreeCurve.transitionMatrix_self, Finset.filter_false_of_mem, Finset.prod_empty,
        Matrix.one_fin_two]
      intro l' _ h
      have := h.1.trans_lt h.2
      simp at this
    · have hle : i ≤ l.castSucc := Fin.le_castSucc_iff.2 hlt
      have hb : (serreGraph D.data).IsBetween (D.cylinders i) (D.cylinders l.castSucc)
          (D.cylinders l.succ) :=
        (D.isBetween_fst_marking_zero_cylinders_of_le (Fin.castSucc_le_succ l)).trans_left_right
          (D.isBetween_fst_marking_zero_cylinders_of_le hle)
      have hs : (Finset.univ.filter fun l' : Fin D.length ↦ i ≤ l'.castSucc ∧
          l'.castSucc < l.succ) = insert l (Finset.univ.filter fun l' : Fin D.length ↦
            i ≤ l'.castSucc ∧ l'.castSucc < l.castSucc) := by
        ext l'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
        simp only [Fin.le_def, Fin.val_castSucc] at hle
        omega
      rw [D.transitionMatrix_eq_mul_of_isBetween _ hb, ih hle,
        ← D.src_breakBranch l, ← D.tgt_breakBranch l, TreeCurve.transitionMatrix_src_tgt,
        branchMatrix_breakBranch, hs, Finset.prod_insert (by simp)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mul_comm]

/-! ### The run of cylinders of a class -/

variable (a : Fin D.length → ℝ) (t : D.Flag → ℂ)

/-- **The run of a class**: the indices of the cylinders of `D` that lie in the class `c` of the
curve smoothed at the nodes with nonzero gluing parameter `D.glueParam a t`. -/
def glueRun (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) :
    Finset (Fin (D.length + 1)) := by
  classical
  exact Finset.univ.filter fun i ↦ D.data.contractClass _ (D.cylinders i) = c

variable {D a t} in
/-- The cylinder `i` is in the run of `c` exactly when it lies in the class `c`. -/
@[simp]
theorem mem_glueRun_iff {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    {i : Fin (D.length + 1)} :
    i ∈ D.glueRun a t c ↔ D.data.contractClass _ (D.cylinders i) = c := by
  classical
  simp [glueRun]

/-- The first index of the run of a class, or `0` if the class has no cylinder. -/
def glueRunStart (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) : Fin (D.length + 1) :=
  if h : (D.glueRun a t c).Nonempty then (D.glueRun a t c).min' h else 0

/-- The last index of the run of a class, or `0` if the class has no cylinder. -/
def glueRunEnd (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) : Fin (D.length + 1) :=
  if h : (D.glueRun a t c).Nonempty then (D.glueRun a t c).max' h else 0

variable {D a t}

/-- A class with a cylinder contains the first cylinder of its run. -/
theorem glueRunStart_mem {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    (h : (D.glueRun a t c).Nonempty) : D.glueRunStart a t c ∈ D.glueRun a t c := by
  rw [glueRunStart, dite_eq_left h]
  exact Finset.min'_mem _ h

/-- A class with a cylinder contains the last cylinder of its run. -/
theorem glueRunEnd_mem {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    (h : (D.glueRun a t c).Nonempty) : D.glueRunEnd a t c ∈ D.glueRun a t c := by
  rw [glueRunEnd, dite_eq_left h]
  exact Finset.max'_mem _ h

/-- Every index of the run is at least its first index. -/
theorem glueRunStart_le {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    {i : Fin (D.length + 1)} (hi : i ∈ D.glueRun a t c) : D.glueRunStart a t c ≤ i := by
  rw [glueRunStart, dite_eq_left ⟨i, hi⟩]
  exact Finset.min'_le _ _ hi

/-- Every index of the run is at most its last index. -/
theorem le_glueRunEnd {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    {i : Fin (D.length + 1)} (hi : i ∈ D.glueRun a t c) : i ≤ D.glueRunEnd a t c := by
  rw [glueRunEnd, dite_eq_left ⟨i, hi⟩]
  exact Finset.le_max' _ _ hi

/-- **The run of a class is an interval**: the cylinders of a class with a cylinder are those
from the first to the last index of its run. The path between two cylinders runs through the
cylinders between them, and it crosses only nodes with nonzero gluing parameter when its ends
lie in one class. -/
theorem glueRun_eq_Icc {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    (h : (D.glueRun a t c).Nonempty) :
    D.glueRun a t c = Finset.Icc (D.glueRunStart a t c) (D.glueRunEnd a t c) := by
  ext i
  refine ⟨fun hi ↦ Finset.mem_Icc.2 ⟨glueRunStart_le hi, le_glueRunEnd hi⟩, fun hi ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have hj := mem_glueRun_iff.1 (glueRunStart_mem h)
  have hk := mem_glueRun_iff.1 (glueRunEnd_mem h)
  have hb : (serreGraph D.data).IsBetween (D.cylinders (D.glueRunStart a t c)) (D.cylinders i)
      (D.cylinders (D.glueRunEnd a t c)) :=
    (D.isBetween_fst_marking_zero_cylinders_of_le h2).trans_left_right
      (D.isBetween_fst_marking_zero_cylinders_of_le h1)
  refine mem_glueRun_iff.2 (Eq.trans (Eq.symm ?_) hj)
  exact (FlagPairData.contractClass_eq_iff D.isTree).2 fun e he ↦
    (FlagPairData.contractClass_eq_iff D.isTree).1 (hj.trans hk.symm) e
      (hb.crosses_of_crosses_left he)

/-! ### The shifts -/

variable (D a t) in
/-- **The shifts of the cylinders of a class.** For the run of the class `c`, with last index `k`
and `n` elements, the shift of the cylinder `i` is `d_i - (∑ d) / n`, where
`d_i = -∑_{i ≤ l < k} log (a l)` and the sum of the `d` runs over the run. With
`a l = e^{-2 R_l}` this is `c_i` with `c_l - c_{l+1} = 2 R_l` and `∑ c = 0`. -/
def glueShift (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) (i : Fin (D.length + 1)) :
    ℝ :=
  let d : Fin (D.length + 1) → ℝ := fun i ↦
    -∑ l : Fin D.length with i ≤ l.castSucc ∧ l.castSucc < D.glueRunEnd a t c, Real.log (a l)
  d i - (∑ m ∈ D.glueRun a t c, d m) / (D.glueRun a t c).card

/-- Two shifts differ by the sum of `-log (a l)` over the breaks between them: for `i ≤ i'` up to
the last index of the run, `c_i - c_{i'} = -∑_{i ≤ l < i'} log (a l)`. -/
theorem glueShift_sub_glueShift {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    {i i' : Fin (D.length + 1)} (hii' : i ≤ i') (hi' : i' ≤ D.glueRunEnd a t c) :
    D.glueShift a t c i - D.glueShift a t c i' =
      -∑ l : Fin D.length with i ≤ l.castSucc ∧ l.castSucc < i', Real.log (a l) := by
  have hs : (Finset.univ.filter fun l : Fin D.length ↦
      i ≤ l.castSucc ∧ l.castSucc < D.glueRunEnd a t c) =
        (Finset.univ.filter fun l : Fin D.length ↦ i ≤ l.castSucc ∧ l.castSucc < i') ∪
          (Finset.univ.filter fun l : Fin D.length ↦
            i' ≤ l.castSucc ∧ l.castSucc < D.glueRunEnd a t c) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.le_def,
      Fin.lt_def, Fin.val_castSucc]
    simp only [Fin.le_def] at hii' hi'
    omega
  have hd : Disjoint (Finset.univ.filter fun l : Fin D.length ↦
      i ≤ l.castSucc ∧ l.castSucc < i') (Finset.univ.filter fun l : Fin D.length ↦
        i' ≤ l.castSucc ∧ l.castSucc < D.glueRunEnd a t c) := by
    refine Finset.disjoint_filter.2 fun l _ h h' ↦ ?_
    exact absurd (h'.1.trans_lt h.2) (lt_irrefl _)
  simp only [glueShift, hs, Finset.sum_union hd]
  ring

/-- **Consecutive shifts.** For a break `l` whose second cylinder is at most the last index of
the run, the shifts of the cylinders `l` and `l + 1` differ by `-log (a l)`, that is by `2 R` for
`a l = e^{-2R}`. -/
theorem glueShift_castSucc_sub_glueShift_succ
    {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}} {l : Fin D.length}
    (hl : l.succ ≤ D.glueRunEnd a t c) :
    D.glueShift a t c l.castSucc - D.glueShift a t c l.succ = -Real.log (a l) := by
  rw [glueShift_sub_glueShift (Fin.castSucc_le_succ l) hl]
  congr 1
  convert Finset.sum_singleton (fun l ↦ Real.log (a l)) l using 2
  ext l'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
    Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  omega

/-- **The shifts of a run sum to `0`**, the sum running over the cylinders of the class, which
are those from the first to the last index of the run (`TrajectoryDomain.glueRun_eq_Icc`). -/
theorem sum_glueShift (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) :
    ∑ i ∈ D.glueRun a t c, D.glueShift a t c i = 0 := by
  rcases (D.glueRun a t c).eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
  · have hn : ((D.glueRun a t c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.card_pos.ne'
    simp only [glueShift, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring

/-! ### The change of coordinate on a class -/

variable (D a t) in
/-- **The change of coordinate on a class of the glued trajectory domain.** The Möbius
transformation from the coordinate of the base component of the class `c` (the coordinate in
which `TreeCurve.smoothing` reads `c`) to the coordinate of the glued cylinder: the identity if `c`
contains no cylinder; otherwise, with `j` the first index of its run, the inverse of the Möbius
transformation `TreeCurve.smoothingMoebius` of the cylinder `j` followed by `z ↦ e^{-2π c_j} z`,
`c_j` the shift of the cylinder `j`. -/
def glueCoord (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) : GL (Fin 2) ℂ :=
  if (D.glueRun a t c).Nonempty then
    Matrix.GeneralLinearGroup.diagonal ![Units.mk0 _
      (Complex.exp_ne_zero (-(2 * Real.pi * D.glueShift a t c (D.glueRunStart a t c)))), 1] *
      (D.smoothingMoebius D.centeredCoord (D.glueParam a t) (D.cylinders (D.glueRunStart a t c)))⁻¹
  else 1

/-- On a class with no cylinder, the change of coordinate is the identity. -/
theorem glueCoord_of_glueRun_eq_empty {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    (h : D.glueRun a t c = ∅) : D.glueCoord a t c = 1 := by
  rw [glueCoord, ite_eq_right (by simp [h])]

/-- **The new coordinate on a cylinder of the run.** For `0 ≤ a` and a cylinder `i` in the class
`c`, the change of coordinate of `c` composed with the Möbius transformation of the cylinder `i`
has the matrix `!![e^{-2π c_i}, 0; 0, 1]` up to a nonzero scalar, `c_i` the shift of the cylinder
`i`: the cylinder `i` is shifted by `c_i`. -/
theorem coe_glueCoord_mul_smoothingMoebius_cylinders (ha : 0 ≤ a)
    {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}} {i : Fin (D.length + 1)}
    (hi : D.data.contractClass _ (D.cylinders i) = c) :
    ∃ s : ℂ, s ≠ 0 ∧ ((D.glueCoord a t c *
      D.smoothingMoebius D.centeredCoord (D.glueParam a t) (D.cylinders i) : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) =
          s • !![Complex.exp (-(2 * Real.pi * D.glueShift a t c i)), 0; 0, 1] := by
  have hmem : i ∈ D.glueRun a t c := mem_glueRun_iff.2 hi
  set j := D.glueRunStart a t c with hj_def
  have hj : j ∈ D.glueRun a t c := glueRunStart_mem ⟨i, hmem⟩
  have hji : j ≤ i := glueRunStart_le hmem
  have hZ : ∀ e, (D.centeredCoord e).det ≠ 0 := D.det_centeredCoord_ne_zero
  have hτ : ∀ f ∈ {f | D.glueParam a t f ≠ 0}, D.glueParam a t f ≠ 0 := fun _ hf ↦ hf
  -- The cylinders `j` and `i` lie in the class of the base component `b`.
  set b := D.data.contractBase {f | D.glueParam a t f ≠ 0} c
  have hb : D.data.contractClass _ b = c := D.data.contractClass_contractBase _ _
  have hbj : D.data.contractClass _ b = D.data.contractClass _ (D.cylinders j) :=
    hb.trans (mem_glueRun_iff.1 hj).symm
  obtain ⟨s, hs, hsT⟩ := TreeCurve.exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq
    hZ hτ hbj (D.cylinders i)
  have hMj := D.coe_smoothingMoebius (D.glueParam a t) hZ (D.cylinders j)
  have hMi := D.coe_smoothingMoebius (D.glueParam a t) hZ (D.cylinders i)
  rw [mem_glueRun_iff.1 hj] at hMj
  rw [hi] at hMi
  -- The product `P` of the gluing parameters of the breaks from `j` to `i`.
  set P := ∏ l : Fin D.length with j ≤ l.castSucc ∧ l.castSucc < i,
    D.glueParam a t (D.breakNode l) with hP
  have hT := D.transitionMatrix_branchMatrix_cylinders (D.glueParam a t) hji
  rw [← hP] at hT
  have hPne : P ≠ 0 := by
    have := TreeCurve.det_transitionMatrix_branchMatrix_ne_zero_of_contractClass_eq hZ hτ
      ((mem_glueRun_iff.1 hj).trans hi.symm)
    rwa [hT, Matrix.det_fin_two_of, one_mul, zero_mul, sub_zero] at this
  -- Each `a l` between `j` and `i` is positive, and `P = e^{-2π (c_j - c_i)}`.
  have hPexp : Complex.exp (-(2 * Real.pi * D.glueShift a t c j)) =
      P * Complex.exp (-(2 * Real.pi * D.glueShift a t c i)) := by
    have hsub := glueShift_sub_glueShift hji (le_glueRunEnd hmem)
    have hP' : P = Complex.exp (2 * Real.pi *
        ∑ l : Fin D.length with j ≤ l.castSucc ∧ l.castSucc < i, (Real.log (a l) : ℂ)) := by
      rw [hP, Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hne : D.glueParam a t (D.breakNode l) ≠ 0 := (Finset.prod_ne_zero_iff.1 hPne) l hl
      rw [glueParam_breakNode] at hne ⊢
      have hal : 0 < a l := by
        refine (ha l).lt_of_ne fun h ↦ hne ?_
        rw [← h, Pi.zero_apply, Real.zero_rpow (by positivity), Complex.ofReal_zero]
      rw [Real.rpow_def_of_pos hal, Complex.ofReal_exp]
      push_cast
      ring_nf
    have hsub' : (D.glueShift a t c j : ℂ) = D.glueShift a t c i -
        ∑ l : Fin D.length with j ≤ l.castSucc ∧ l.castSucc < i, (Real.log (a l) : ℂ) := by
      have := congrArg (fun x : ℝ ↦ (x : ℂ)) hsub
      push_cast at this
      linear_combination this
    rw [hP', ← Complex.exp_add, hsub']
    congr 1
    ring
  have hc : (D.glueRun a t c).Nonempty := ⟨i, hmem⟩
  refine ⟨s⁻¹ * P, mul_ne_zero (inv_ne_zero hs) hPne, ?_⟩
  -- `M_i = s⁻¹ • M_j * T(j, i)`.
  have hMi' : (D.smoothingMoebius D.centeredCoord (D.glueParam a t) (D.cylinders i) :
      Matrix (Fin 2) (Fin 2) ℂ) = s⁻¹ • ((D.smoothingMoebius D.centeredCoord (D.glueParam a t)
        (D.cylinders j) : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, P]) := by
    rw [hMi, hMj, ← hT, hsT, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hdiag (x : ℂ) (hx : x ≠ 0) : ((Matrix.GeneralLinearGroup.diagonal ![Units.mk0 x hx, 1] :
      GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![x, 0; 0, 1] := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp
  rw [glueCoord, ite_eq_left hc, Units.val_mul, Units.val_mul, hdiag, ← hj_def, hMi',
    Matrix.mul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (((D.smoothingMoebius _ _ _)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ),
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, hPexp]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [mul_comm, mul_left_comm]

/-- **The cylinder `i` of the run is shifted by `c_i`.** For `0 ≤ a` and a cylinder `i` in the
class `c`, the point `z ∈ ℂ` of the cylinder `i` has the coordinate `e^{-2π c_i} z` in the new
coordinate of `c`. -/
theorem glueCoord_mul_smoothingMoebius_cylinders_smul_coe (ha : 0 ≤ a)
    {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}} {i : Fin (D.length + 1)}
    (hi : D.data.contractClass _ (D.cylinders i) = c) (z : ℂ) :
    (D.glueCoord a t c * D.smoothingMoebius D.centeredCoord (D.glueParam a t) (D.cylinders i)) •
      (z : OnePoint ℂ) = ((Complex.exp (-(2 * Real.pi * D.glueShift a t c i)) * z : ℂ) :
        OnePoint ℂ) := by
  obtain ⟨s, hs, h⟩ := coe_glueCoord_mul_smoothingMoebius_cylinders ha hi
  classical
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, mul_zero,
    mul_one] at h10 h11 h00 h01
  rw [OnePoint.smul_some_eq_ite, h10, h11, h00, h01, zero_mul, zero_add, ite_eq_right hs, add_zero]
  congr 1
  field_simp

/-- For `0 ≤ a` and a cylinder `i` in the class `c`, the point `∞` of the cylinder `i` stays at
`∞` in the new coordinate of `c`. -/
theorem glueCoord_mul_smoothingMoebius_cylinders_smul_infty (ha : 0 ≤ a)
    {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}} {i : Fin (D.length + 1)}
    (hi : D.data.contractClass _ (D.cylinders i) = c) :
    (D.glueCoord a t c * D.smoothingMoebius D.centeredCoord (D.glueParam a t) (D.cylinders i)) •
      (∞ : OnePoint ℂ) = ∞ := by
  obtain ⟨s, -, h⟩ := coe_glueCoord_mul_smoothingMoebius_cylinders ha hi
  refine OnePoint.smul_infty_eq_self_iff.2 ?_
  rw [congrFun (congrFun h 1) 0]
  simp

/-- The change of coordinate of the class of a special point `p`, applied to the position of `p`
on its class, is the image of the point of `p` under the change of coordinate of the class
composed with the Möbius transformation of the component of `p`. -/
theorem glueCoord_smul_smoothingPoint (p : D.Flag × Bool ⊕ Fin 2) :
    D.glueCoord a t (D.data.contractClass _ (D.marking.specialPoint p).1) •
      D.smoothingPoint D.centeredCoord D.specialVector (D.glueParam a t) p =
        (D.glueCoord a t (D.data.contractClass _ (D.marking.specialPoint p).1) *
          D.smoothingMoebius D.centeredCoord (D.glueParam a t) (D.marking.specialPoint p).1) •
            (D.marking.specialPoint p).2 := by
  rw [← D.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint (D.glueParam a t)
    D.det_centeredCoord_ne_zero
    (by rw [TreeCurve.specialVector_def]; exact OnePoint.toHomogeneous_ne_zero _), mul_smul,
    TreeCurve.specialVector_def, OnePoint.ofHomogeneous_toHomogeneous]

/-- **The points `0` of the cylinders go to `0`.** For `0 ≤ a` and a special point `p` at the
point `0` of a cylinder, such as the mark `x⁻` or the flag point of a break on the cylinder after
it, the change of coordinate of its class sends the position of `p` on the class to `0`. -/
theorem glueCoord_smul_smoothingPoint_of_eq_zero (ha : 0 ≤ a) {p : D.Flag × Bool ⊕ Fin 2}
    {i : Fin (D.length + 1)}
    (hp : D.marking.specialPoint p = ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩) :
    D.glueCoord a t (D.data.contractClass _ (D.marking.specialPoint p).1) •
      D.smoothingPoint D.centeredCoord D.specialVector (D.glueParam a t) p =
        ((0 : ℂ) : OnePoint ℂ) := by
  rw [glueCoord_smul_smoothingPoint, hp]
  exact (glueCoord_mul_smoothingMoebius_cylinders_smul_coe ha rfl 0).trans (by rw [mul_zero])

/-- **The points `∞` of the cylinders go to `∞`.** For `0 ≤ a` and a special point `p` at the
point `∞` of a cylinder, such as the mark `x⁺` or the flag point of a break on the cylinder
before it, the change of coordinate of its class sends the position of `p` on the class to
`∞`. -/
theorem glueCoord_smul_smoothingPoint_of_eq_infty (ha : 0 ≤ a) {p : D.Flag × Bool ⊕ Fin 2}
    {i : Fin (D.length + 1)}
    (hp : D.marking.specialPoint p = ⟨D.cylinders i, ∞⟩) :
    D.glueCoord a t (D.data.contractClass _ (D.marking.specialPoint p).1) •
      D.smoothingPoint D.centeredCoord D.specialVector (D.glueParam a t) p = ∞ := by
  rw [glueCoord_smul_smoothingPoint, hp]
  exact glueCoord_mul_smoothingMoebius_cylinders_smul_infty ha rfl

end TrajectoryDomain

end SymplecticGeometry.Floer

end
