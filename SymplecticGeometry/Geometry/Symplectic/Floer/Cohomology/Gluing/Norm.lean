/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Chain
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedMin
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Coord
import Mathlib.Analysis.Calculus.Deriv.Shift
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Translates
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Zero

/-!
# The norms of the glued domain: the glued admissible weight

This file holds the weight that the norms of the glued domain, in which the gluing of thickened
trajectories is uniform in the gluing parameter, put on the cylinders of the glued domain. The
norms themselves, which sum the seminorms of the pieces of the glued domain, are in
`Gluing/GluedNorm.lean`.

Let `D` be a trajectory domain, `a` the break parameters and `t` the node parameters of
`Glue/Param.lean`, and `c` a class of the glued domain, whose cylinders `j, …, k` of `D` form
one cylinder of the glued domain, the cylinder `i` being shifted by `c_i`
(`TrajectoryDomain.glueShift`, `Glue/Coord.lean`): the coordinate `s` of the class is
`s_i - c_i` on the cylinder `i`. A weight `κ : ℝ → ℝ` on the cylinders of `D` (in the
applications an admissible weight, `ThickenedTrajectory.IsAdmissibleWeight`) gives the weight
`TrajectoryDomain.glueWeight D a t κ ε c` on the glued cylinder: the chain of smoothed minima of
width `ε`, as `SmoothedMax/Chain.lean` builds chains of smoothed maxima, of the translates
`s ↦ κ (s + c_i)` for `i = j, …, k`, each read in the coordinate of its own cylinder.

For a single glued break `l`, with `a l = e^{-2R}`, the shifts are `R` and `-R`, and the weight is
`s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))`, the function that `SmoothedMax/Translates.lean`
studies. So, if `κ` has slope `-δ` and `δ` off `[-R₀, R₀]` and `|κ'| ≤ δ`, for `R` large the glued
weight agrees with the weight of the cylinder `l` on the left of the neck and with that of the
cylinder `l + 1` on its right, away from a window of width `2 ε / δ` that does not depend on `R`.
Between that window and the cores, its derivative is `δ` on the side of the cylinder `l` and `-δ`
on the other, as the weights on the necks of [Pardon2016], Appendix C.

The same holds for a class with any number of glued breaks, once every neck is long. The neck of
the break `l` has its middle at `s = -(c_l + c_{l+1}) / 2`. On the left of that middle, past the
window, the translate by `c_l` lies at least `2 ε` below that by `c_{l+1}`, and on its right the
reverse holds. So, at a point that lies past the windows, on the right of the necks before the
cylinder `i` and on the left of those after it, the translates fall by at least `2 ε` from each
to the next up to the cylinder `i` and then rise so; the chain is then the translate by `c_i`
(`smoothedMaxChain_eventuallyEq_of_le`). For the first and the last cylinder of the run this
describes the glued weight on the two ends. Inside the window of the neck of a break `l`, at a
point past the windows of the other necks, the translates fall so up to the cylinder `l` and rise
so from the cylinder `l + 1` on; the chain is then the smoothed minimum of the translates by `c_l`
and `c_{l+1}` (`smoothedMaxChain_eventuallyEq_smoothedMax_of_lt`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueRunShift`: the shifts of the cylinders of a
  class, counted from the first one.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueWeight`: the glued weight on a class.

## Main results

* `TrajectoryDomain.contDiff_glueWeight`: the glued weight is as smooth as `κ`.
* `TrajectoryDomain.abs_deriv_glueWeight_le`: its derivative is bounded by `δ` when that of `κ`
  is.
* `TrajectoryDomain.glueWeight_zero`, `TrajectoryDomain.glueWeight_of_eq_zero` and
  `ThickenedTrajectory.GluingParam.glueWeight_zero`: at zero gluing parameters every class is
  one cylinder of `D`, with shift `0`, and the glued weight is `κ`.
* `TrajectoryDomain.glueWeight_of_glueRunStart_eq_glueRunEnd`: on a class with one cylinder, the
  glued weight is `κ` read in the shifted coordinate.
* `TrajectoryDomain.glueWeight_eq_smoothedMin`: on a class with one glued break, the glued weight
  is the smoothed minimum of the opposite translates of `κ`.
* `TrajectoryDomain.glueWeight_eventuallyEq_left`, `TrajectoryDomain.glueWeight_eventuallyEq_right`,
  `TrajectoryDomain.deriv_glueWeight_eq_of_le`, `TrajectoryDomain.deriv_glueWeight_eq_neg_of_le`:
  on a long neck of a class with one glued break, the glued weight agrees with the translate of
  the weight of each side, with derivative `δ` on the side of the first cylinder and `-δ` on the
  other.
* `TrajectoryDomain.glueWeight_eventuallyEq_comp_add_glueShift`,
  `TrajectoryDomain.deriv_glueWeight_eq_deriv_comp_add_glueShift`,
  `TrajectoryDomain.deriv_glueWeight_eq_of_le_add_glueShift`,
  `TrajectoryDomain.deriv_glueWeight_eq_neg_of_add_glueShift_le`: on a class with any number of
  glued breaks, all of them long, the glued weight agrees with the translate of the weight of each
  cylinder off the middles of the necks, with derivative `δ` and `-δ` on the two sides of each
  neck.
* `TrajectoryDomain.glueWeight_eventuallyEq_smoothedMin`: on such a class, on the neck of each
  glued break, past the windows of the other necks, the glued weight is the smoothed minimum of the
  translates of the weights of the two cylinders of the break.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C: weights on the necks.
-/

public noncomputable section

open Set Filter Topology Finset TauCeti NodalGluing

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain) (a : Fin D.length → ℝ) (t : D.Flag → ℂ)

/-- **The shifts of a run, counted from its first cylinder**: the shift
`TrajectoryDomain.glueShift` of the cylinder `j + l` of `D`, `j` the first index of the run of the
class `c`, and `0` past the last cylinder of `D`. -/
def glueRunShift (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) (l : ℕ) : ℝ :=
  if h : (D.glueRunStart a t c : ℕ) + l < D.length + 1 then
    D.glueShift a t c ⟨D.glueRunStart a t c + l, h⟩
  else 0

theorem glueRunShift_def (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) (l : ℕ) :
    D.glueRunShift a t c l =
      if h : (D.glueRunStart a t c : ℕ) + l < D.length + 1 then
        D.glueShift a t c ⟨D.glueRunStart a t c + l, h⟩
      else 0 :=
  (rfl)

/-- A shift of a run, at an offset that stays within `D`, is the shift of that cylinder. -/
theorem glueRunShift_of_lt (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) {l : ℕ}
    (h : (D.glueRunStart a t c : ℕ) + l < D.length + 1) :
    D.glueRunShift a t c l = D.glueShift a t c ⟨D.glueRunStart a t c + l, h⟩ := by
  rw [glueRunShift_def, dite_eq_left h]

/-- For a cylinder `i` of `D` from the first cylinder of the run of `c` on, the shift of the run
at the offset `i - j`, `j` the first index of the run, is the shift of `i`. -/
theorem glueRunShift_sub_glueRunStart (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0})
    {i : Fin (D.length + 1)} (hi : D.glueRunStart a t c ≤ i) :
    D.glueRunShift a t c ((i : ℕ) - D.glueRunStart a t c) = D.glueShift a t c i := by
  rw [Fin.le_def] at hi
  rw [D.glueRunShift_of_lt a t c (by omega)]
  congr 1
  ext
  simp only
  omega

/-- The first shift of a run is that of its first cylinder. -/
@[simp]
theorem glueRunShift_zero (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) :
    D.glueRunShift a t c 0 = D.glueShift a t c (D.glueRunStart a t c) := by
  rw [D.glueRunShift_of_lt a t c (by simpa using (D.glueRunStart a t c).isLt)]
  simp only [add_zero, Fin.eta]

/-- **The glued weight on a class.** For a weight `κ : ℝ → ℝ` and a width `ε`, the weight on the
cylinder of the glued domain formed by the cylinders `j, …, k` of the run of the class `c`, in
the coordinate of the class: the chain of smoothed minima of width `ε` of the translates
`s ↦ κ (s + c_i)`, `c_i` the shift of the cylinder `i` (`TrajectoryDomain.glueShift`), for
`i = j, …, k` in this order. It is written with the chain of smoothed maxima of the `-κ (s + c_i)`,
negated. -/
def glueWeight (κ : ℝ → ℝ) (ε : ℝ) (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) :
    ℝ → ℝ :=
  fun s ↦ -smoothedMaxChain ε (fun l s ↦ -κ (s + D.glueRunShift a t c l))
    ((D.glueRunEnd a t c : ℕ) - D.glueRunStart a t c) s

theorem glueWeight_def (κ : ℝ → ℝ) (ε : ℝ)
    (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) :
    D.glueWeight a t κ ε c = fun s ↦ -smoothedMaxChain ε (fun l s ↦ -κ (s + D.glueRunShift a t c l))
      ((D.glueRunEnd a t c : ℕ) - D.glueRunStart a t c) s :=
  (rfl)

variable {D a t} {κ : ℝ → ℝ} {δ ε R₀ R : ℝ}
  {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}

/-- **The glued weight is as smooth as the weight.** -/
theorem contDiff_glueWeight {n : ℕ∞} (hκ : ContDiff ℝ n κ) (ε : ℝ)
    (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) :
    ContDiff ℝ n (D.glueWeight a t κ ε c) :=
  (contDiff_smoothedMaxChain ε fun _ _ ↦ (hκ.comp (contDiff_id.add contDiff_const)).neg).neg

/-- **The derivative of the glued weight is bounded by `δ`** when that of the weight is. -/
theorem abs_deriv_glueWeight_le (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (ε : ℝ)
    (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) (s : ℝ) :
    |deriv (D.glueWeight a t κ ε c) s| ≤ δ := by
  rw [glueWeight_def, deriv.fun_neg, abs_neg]
  refine abs_deriv_smoothedMaxChain_le ε (fun j _ ↦ ((hκ _).comp s
    (differentiableAt_id.add_const _)).neg) fun j _ ↦ ?_
  rw [deriv.fun_neg, abs_neg, deriv_comp_add_const]
  exact hκδ _

/-- **On a class with one cylinder**, whose run starts and ends at the same index `i`, the glued
weight is `κ` read in the coordinate of the class, `s ↦ κ (s + c_i)`. -/
theorem glueWeight_of_glueRunStart_eq_glueRunEnd (h : D.glueRunStart a t c = D.glueRunEnd a t c)
    (κ : ℝ → ℝ) (ε : ℝ) :
    D.glueWeight a t κ ε c = fun s ↦ κ (s + D.glueShift a t c (D.glueRunStart a t c)) := by
  ext s
  simp [glueWeight_def, h]

/-- **At zero parameters the glued weight is the weight**, on every class. -/
@[simp]
theorem glueWeight_zero (κ : ℝ → ℝ) (ε : ℝ)
    (c : D.data.ContractClass {f | D.glueParam 0 0 f ≠ 0}) : D.glueWeight 0 0 κ ε c = κ := by
  rw [glueWeight_of_glueRunStart_eq_glueRunEnd (glueRunStart_eq_glueRunEnd_zero c)]
  simp

/-- **At zero parameters the glued weight is the weight**, for parameters given as equal to
`0`. -/
theorem glueWeight_of_eq_zero (ha : a = 0) (ht : t = 0) (κ : ℝ → ℝ) (ε : ℝ)
    (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) : D.glueWeight a t κ ε c = κ := by
  subst ha ht
  exact glueWeight_zero κ ε c

/-! ### A class with one glued break -/

/-- **The glued weight on a class with one glued break.** If the run of `c` is the pair of
cylinders `l` and `l + 1`, and `-log (a l) = 2 R`, the glued weight is
`s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))`. -/
theorem glueWeight_eq_smoothedMin {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (hR : -Real.log (a l) / 2 = R) (κ : ℝ → ℝ) (ε : ℝ) :
    D.glueWeight a t κ ε c = fun s ↦ smoothedMin ε (κ (s + R)) (κ (s - R)) := by
  have hn : (D.glueRunEnd a t c : ℕ) - D.glueRunStart a t c = 1 := by
    rw [hs, he, Fin.val_succ, Fin.val_castSucc]
    omega
  have hsh₁ : D.glueRunShift a t c 1 = -R := by
    rw [D.glueRunShift_of_lt a t c (by rw [hs, Fin.val_castSucc]; omega), ← hR, neg_div,
      neg_neg, ← glueShift_succ_of_glueRunStart_of_glueRunEnd hs he]
    congr 1
    ext
    simp [hs]
  ext s
  simp only [glueWeight_def]
  rw [hn]
  simp only [smoothedMaxChain_succ_apply, smoothedMaxChain_zero, glueRunShift_zero, hsh₁, hs,
    glueShift_castSucc_of_glueRunStart_of_glueRunEnd hs he, hR]
  rw [smoothedMin_def, ← sub_eq_add_neg]

/-- **The glued weight is the translate of the weight of the first cylinder on the left of a long
neck.** Let the run of `c` be the cylinders `l` and `l + 1`, with `-log (a l) = 2 R`. Let `κ` be
differentiable with `|κ'| ≤ δ`, `κ' = -δ` on `(-∞, -R₀]` and `κ' = δ` on `[R₀, ∞)`, and let
`0 < δ`, `0 < ε`; put `s₀ = (κ (-R₀) - κ R₀) / (2 δ)`. For `R₀ + |s₀| + ε / δ ≤ R`, the glued weight
agrees with `s ↦ κ (s + R)` near every `s ≤ s₀ - ε / δ`. -/
theorem glueWeight_eventuallyEq_left {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (hRl : -Real.log (a l) / 2 = R) (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ}
    (hsle : s ≤ (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    D.glueWeight a t κ ε c =ᶠ[𝓝 s] fun s ↦ κ (s + R) := by
  rw [glueWeight_eq_smoothedMin hs he hRl]
  exact smoothedMin_comp_add_comp_sub_eventuallyEq_left hδ hε hκ hκδ hbot htop hR hsle

/-- **The glued weight is the translate of the weight of the second cylinder on the right of a
long neck.** Under the hypotheses of `TrajectoryDomain.glueWeight_eventuallyEq_left`, the glued
weight agrees with `s ↦ κ (s - R)` near every `s₀ + ε / δ ≤ s`. -/
theorem glueWeight_eventuallyEq_right {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (hRl : -Real.log (a l) / 2 = R) (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ}
    (hsle : (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤ s) :
    D.glueWeight a t κ ε c =ᶠ[𝓝 s] fun s ↦ κ (s - R) := by
  rw [glueWeight_eq_smoothedMin hs he hRl]
  exact smoothedMin_comp_add_comp_sub_eventuallyEq_right hδ hε hκ hκδ hbot htop hR hsle

/-- **The slope of the glued weight on the side of the first cylinder.** Under the hypotheses of
`TrajectoryDomain.glueWeight_eventuallyEq_left`, the derivative of the glued weight is `δ` at
every `s` with `R₀ - R ≤ s ≤ s₀ - ε / δ`. -/
theorem deriv_glueWeight_eq_of_le {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (hRl : -Real.log (a l) / 2 = R) (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ}
    (hs₁ : R₀ - R ≤ s) (hs₂ : s ≤ (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    deriv (D.glueWeight a t κ ε c) s = δ := by
  rw [glueWeight_eq_smoothedMin hs he hRl]
  exact deriv_smoothedMin_comp_add_comp_sub_eq_of_le hδ hε hκ hκδ hbot htop hR hs₁ hs₂

/-- **The slope of the glued weight on the side of the second cylinder.** Under the hypotheses of
`TrajectoryDomain.glueWeight_eventuallyEq_left`, the derivative of the glued weight is `-δ` at
every `s` with `s₀ + ε / δ ≤ s ≤ R - R₀`. -/
theorem deriv_glueWeight_eq_neg_of_le {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (hRl : -Real.log (a l) / 2 = R) (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ}
    (hs₁ : (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤ s) (hs₂ : s ≤ R - R₀) :
    deriv (D.glueWeight a t κ ε c) s = -δ := by
  rw [glueWeight_eq_smoothedMin hs he hRl]
  exact deriv_smoothedMin_comp_add_comp_sub_eq_neg_of_le hδ hε hκ hκδ hbot htop hR hs₁ hs₂

/-! ### A class with any number of glued breaks -/

/-- On the left of the middle of the neck of a glued break `l` of the run of `c`, the translate
of the weight by the shift of the cylinder `l` lies at least `2 ε` below that by the shift of the
cylinder `l + 1`. The middle of the neck is at `s = -(c_l + c_{l+1}) / 2`. -/
private theorem two_mul_le_comp_add_glueShift_succ_sub (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ) {l : Fin D.length} (hl : l.succ ≤ D.glueRunEnd a t c)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2) {s : ℝ}
    (hs : s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 ≤
      (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    2 * ε ≤ κ (s + D.glueShift a t c l.succ) - κ (s + D.glueShift a t c l.castSucc) := by
  have hd := glueShift_castSucc_sub_glueShift_succ (c := c) hl
  have h := two_mul_le_comp_sub_sub_comp_add hδ hε.le hκ hκδ hbot htop hR hs
  rwa [show s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 -
      -Real.log (a l) / 2 = s + D.glueShift a t c l.succ by linarith,
    show s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 +
      -Real.log (a l) / 2 = s + D.glueShift a t c l.castSucc by linarith] at h

/-- On the right of the middle of the neck of a glued break `l` of the run of `c`, the translate
of the weight by the shift of the cylinder `l + 1` lies at least `2 ε` below that by the shift of
the cylinder `l`. -/
private theorem comp_add_glueShift_succ_sub_le_neg_two_mul (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ) {l : Fin D.length} (hl : l.succ ≤ D.glueRunEnd a t c)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2) {s : ℝ}
    (hs : (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤
      s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2) :
    κ (s + D.glueShift a t c l.succ) - κ (s + D.glueShift a t c l.castSucc) ≤ -(2 * ε) := by
  have hd := glueShift_castSucc_sub_glueShift_succ (c := c) hl
  have h := comp_sub_sub_comp_add_le_neg_two_mul hδ hε.le hκ hκδ hbot htop hR hs
  rwa [show s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 -
      -Real.log (a l) / 2 = s + D.glueShift a t c l.succ by linarith,
    show s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 +
      -Real.log (a l) / 2 = s + D.glueShift a t c l.castSucc by linarith] at h

/-- The consecutive shifts of a run, in the indices of `D`: for an offset `j` before the last
cylinder of the run, the shifts at `j` and `j + 1` are those of the cylinders of the break
`l = j₀ + j`, `j₀` the first index of the run. -/
private theorem exists_glueRunShift_eq {j : ℕ}
    (hj : j < (D.glueRunEnd a t c : ℕ) - D.glueRunStart a t c) :
    ∃ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc ∧ l.succ ≤ D.glueRunEnd a t c ∧
      (l : ℕ) = D.glueRunStart a t c + j ∧ D.glueRunShift a t c j = D.glueShift a t c l.castSucc ∧
      D.glueRunShift a t c (j + 1) = D.glueShift a t c l.succ := by
  have he := (D.glueRunEnd a t c).isLt
  refine ⟨⟨D.glueRunStart a t c + j, by omega⟩, ?_, ?_, rfl, ?_, ?_⟩
  · simp [Fin.le_def]
  · simp only [Fin.le_def, Fin.val_succ]
    omega
  · rw [D.glueRunShift_of_lt a t c (by omega)]
    exact congrArg _ (Fin.ext (Fin.val_castSucc _).symm)
  · rw [D.glueRunShift_of_lt a t c (by omega)]
    congr 1

/-- Near a point that lies on the right of the middles of the necks of the breaks of the run of
`c` before the offset `p`, and on the left of those of the breaks from the offset `q` on, past the
windows, the negated translates of the weight rise by at least `ε` from each to the next up to the
offset `p`, and fall so from the offset `q` on. -/
private theorem eventually_neg_comp_add_glueRunShift_le (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2)
    {p q : ℕ} (hpn : p ≤ (D.glueRunEnd a t c : ℕ) - D.glueRunStart a t c) {s : ℝ}
    (hleft : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc →
      (l : ℕ) < D.glueRunStart a t c + p →
      (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤
        s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2)
    (hright : ∀ l : Fin D.length, (D.glueRunStart a t c : ℕ) + q ≤ l →
      l.succ ≤ D.glueRunEnd a t c →
      s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 ≤
        (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    ∀ᶠ s' in 𝓝 s,
      (∀ j < p, -κ (s' + D.glueRunShift a t c j) + ε ≤ -κ (s' + D.glueRunShift a t c (j + 1))) ∧
      ∀ j, q ≤ j → j < (D.glueRunEnd a t c : ℕ) - D.glueRunStart a t c →
        -κ (s' + D.glueRunShift a t c (j + 1)) + ε ≤ -κ (s' + D.glueRunShift a t c j) := by
  have hcont (r : ℝ) : ContinuousAt (fun s ↦ κ (s + r)) s :=
    (hκ.continuous.comp (continuous_id.add continuous_const)).continuousAt
  set n := (D.glueRunEnd a t c : ℕ) - D.glueRunStart a t c
  refine Filter.Eventually.and ?_ ?_
  · have h := (eventually_all_finset (Finset.range p) (l := 𝓝 s)
      (p := fun j s' ↦ -κ (s' + D.glueRunShift a t c j) + ε ≤
        -κ (s' + D.glueRunShift a t c (j + 1)))).2 fun j hj ↦ by
      rw [Finset.mem_range] at hj
      obtain ⟨l, hl₁, hl₂, hlv, hj₀, hj₁⟩ := exists_glueRunShift_eq (c := c) (j := j) (by omega)
      have h := comp_add_glueShift_succ_sub_le_neg_two_mul hδ hε hκ hκδ hbot htop hl₂
        (hR l hl₁ hl₂) (hleft l hl₁ (by omega))
      rw [hj₀, hj₁]
      filter_upwards [((hcont _).add continuousAt_const).eventually_lt (hcont _)
        (by linarith : κ (s + D.glueShift a t c l.succ) + ε <
          κ (s + D.glueShift a t c l.castSucc))] with s' hs'
      simp only [Pi.add_apply] at hs'
      linarith
    exact h.mono fun s' hs' j hj ↦ hs' j (Finset.mem_range.2 hj)
  · have h := (eventually_all_finset (Finset.range n) (l := 𝓝 s)
      (p := fun j s' ↦ q ≤ j → -κ (s' + D.glueRunShift a t c (j + 1)) + ε ≤
        -κ (s' + D.glueRunShift a t c j))).2 fun j hj ↦ by
      rw [Finset.mem_range] at hj
      by_cases hqj : q ≤ j
      · obtain ⟨l, hl₁, hl₂, hlv, hj₀, hj₁⟩ := exists_glueRunShift_eq (c := c) hj
        have h := two_mul_le_comp_add_glueShift_succ_sub hδ hε hκ hκδ hbot htop hl₂
          (hR l hl₁ hl₂) (hright l (by omega) hl₂)
        rw [hj₀, hj₁]
        filter_upwards [((hcont _).add continuousAt_const).eventually_lt (hcont _)
          (by linarith : κ (s + D.glueShift a t c l.castSucc) + ε <
            κ (s + D.glueShift a t c l.succ))] with s' hs' _
        simp only [Pi.add_apply] at hs'
        linarith
      · exact Eventually.of_forall fun _ h ↦ absurd h hqj
    exact h.mono fun s' hs' j hqj hj ↦ hs' j (Finset.mem_range.2 hj) hqj

/-- **The glued weight is the translate of the weight of each cylinder off the middles of the
necks.** Let `κ` be differentiable with `|κ'| ≤ δ`, `κ' = -δ` on `(-∞, -R₀]` and `κ' = δ` on
`[R₀, ∞)`, let `0 < δ`, `0 < ε`, and put `s₀ = (κ (-R₀) - κ R₀) / (2 δ)`. Let every glued break
`l` of the run of `c` have `R₀ + |s₀| + ε / δ ≤ R_l`, where `-log (a l) = 2 R_l`. Let `i` be a
cylinder of the run, and let `s` lie at least `s₀ + ε / δ` to the right of the middle
`-(c_l + c_{l+1}) / 2` of the neck of each break `l` before `i`, and at most `s₀ - ε / δ` to the
right of that of each break `l` after `i`. Then the glued weight agrees with `s ↦ κ (s + c_i)`
near `s`. For the first and the last cylinder of the run, one of the two conditions is empty: these
are the two ends. -/
theorem glueWeight_eventuallyEq_comp_add_glueShift (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2)
    {i : Fin (D.length + 1)} (hi₁ : D.glueRunStart a t c ≤ i) (hi₂ : i ≤ D.glueRunEnd a t c)
    {s : ℝ}
    (hleft : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ i →
      (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤
        s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2)
    (hright : ∀ l : Fin D.length, i ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 ≤
        (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    D.glueWeight a t κ ε c =ᶠ[𝓝 s] fun s ↦ κ (s + D.glueShift a t c i) := by
  have hshift := D.glueRunShift_sub_glueRunStart a t c hi₁
  rw [Fin.le_def] at hi₁ hi₂
  have hev := eventually_neg_comp_add_glueRunShift_le (p := (i : ℕ) - D.glueRunStart a t c)
    (q := (i : ℕ) - D.glueRunStart a t c) hδ hε hκ hκδ hbot htop hR (by omega)
    (fun l hl₁ hl ↦ hleft l hl₁ (by rw [Fin.le_def, Fin.val_succ]; omega))
    (fun l hl hl₂ ↦ hright l (by rw [Fin.le_def, Fin.val_castSucc]; omega) hl₂)
  have h := smoothedMaxChain_eventuallyEq_of_le hε (by omega) hev
  rw [glueWeight_def]
  filter_upwards [h] with s' hs'
  rw [hs', neg_neg, hshift]

/-- **The glued weight on the neck of a glued break**, on a class with any number of glued
breaks. Under the hypotheses on `κ`, `δ`, `ε` and the breaks of
`TrajectoryDomain.glueWeight_eventuallyEq_comp_add_glueShift`, let `l` be a glued break of the
run of `c`, and let `s` lie at least `s₀ + ε / δ` to the right of the middle of the neck of each
break before `l`, and at most `s₀ - ε / δ` to the right of that of each break after `l`. Then the
glued weight agrees near `s` with `s ↦ smoothedMin ε (κ (s + c_l)) (κ (s + c_{l+1}))`, the
smoothed minimum of the translates of the weights of the two cylinders of the break. -/
theorem glueWeight_eventuallyEq_smoothedMin (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2)
    {l : Fin D.length} (hl₁ : D.glueRunStart a t c ≤ l.castSucc)
    (hl₂ : l.succ ≤ D.glueRunEnd a t c) {s : ℝ}
    (hleft : ∀ l' : Fin D.length, D.glueRunStart a t c ≤ l'.castSucc → l'.succ ≤ l.castSucc →
      (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤
        s + (D.glueShift a t c l'.castSucc + D.glueShift a t c l'.succ) / 2)
    (hright : ∀ l' : Fin D.length, l.succ ≤ l'.castSucc → l'.succ ≤ D.glueRunEnd a t c →
      s + (D.glueShift a t c l'.castSucc + D.glueShift a t c l'.succ) / 2 ≤
        (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    D.glueWeight a t κ ε c =ᶠ[𝓝 s] fun s ↦
      smoothedMin ε (κ (s + D.glueShift a t c l.castSucc)) (κ (s + D.glueShift a t c l.succ)) := by
  have hl := Fin.castSucc_le_succ l
  have hshift₀ := D.glueRunShift_sub_glueRunStart a t c hl₁
  have hshift₁ := D.glueRunShift_sub_glueRunStart a t c (hl₁.trans hl)
  rw [Fin.le_def, Fin.val_castSucc] at hl₁
  rw [Fin.le_def, Fin.val_succ] at hl₂
  rw [Fin.val_castSucc] at hshift₀
  rw [Fin.val_succ, show (l : ℕ) + 1 - D.glueRunStart a t c =
    (l : ℕ) - D.glueRunStart a t c + 1 by omega] at hshift₁
  have hev := eventually_neg_comp_add_glueRunShift_le (p := (l : ℕ) - D.glueRunStart a t c)
    (q := (l : ℕ) - D.glueRunStart a t c + 1) hδ hε hκ hκδ hbot htop hR (by omega)
    (fun l' hl₁' hl ↦ hleft l' hl₁' (by rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega))
    (fun l' hl hl₂' ↦ hright l' (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega) hl₂')
  have h := smoothedMaxChain_eventuallyEq_smoothedMax_of_lt hε (by omega) hev
  rw [glueWeight_def]
  filter_upwards [h] with s' hs'
  rw [hs', hshift₀, hshift₁, smoothedMin_def]

/-- **The derivative of the glued weight off the middles of the necks.** Under the hypotheses of
`TrajectoryDomain.glueWeight_eventuallyEq_comp_add_glueShift`, the derivative of the glued weight
at `s` is `κ' (s + c_i)`. -/
theorem deriv_glueWeight_eq_deriv_comp_add_glueShift (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2)
    {i : Fin (D.length + 1)} (hi₁ : D.glueRunStart a t c ≤ i) (hi₂ : i ≤ D.glueRunEnd a t c)
    {s : ℝ}
    (hleft : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ i →
      (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤
        s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2)
    (hright : ∀ l : Fin D.length, i ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 ≤
        (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    deriv (D.glueWeight a t κ ε c) s = deriv κ (s + D.glueShift a t c i) := by
  rw [(glueWeight_eventuallyEq_comp_add_glueShift hδ hε hκ hκδ hbot htop hR hi₁ hi₂ hleft
    hright).deriv_eq, deriv_comp_add_const]

/-- **The slope `δ` of the glued weight on the right of the core of a cylinder**: on the side of
the next neck towards its first cylinder, or on the positive end for the last cylinder. Under the
hypotheses of `TrajectoryDomain.glueWeight_eventuallyEq_comp_add_glueShift`, if moreover
`R₀ ≤ s + c_i`, the derivative of the glued weight at `s` is `δ`. -/
theorem deriv_glueWeight_eq_of_le_add_glueShift (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2)
    {i : Fin (D.length + 1)} (hi₁ : D.glueRunStart a t c ≤ i) (hi₂ : i ≤ D.glueRunEnd a t c)
    {s : ℝ}
    (hleft : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ i →
      (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤
        s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2)
    (hright : ∀ l : Fin D.length, i ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 ≤
        (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ)
    (hs : R₀ ≤ s + D.glueShift a t c i) :
    deriv (D.glueWeight a t κ ε c) s = δ := by
  rw [deriv_glueWeight_eq_deriv_comp_add_glueShift hδ hε hκ hκδ hbot htop hR hi₁ hi₂ hleft
    hright]
  exact htop _ hs

/-- **The slope `-δ` of the glued weight on the left of the core of a cylinder**: on the side
of the previous neck towards its second cylinder, or on the negative end for the first cylinder.
Under the hypotheses of `TrajectoryDomain.glueWeight_eventuallyEq_comp_add_glueShift`, if moreover
`s + c_i ≤ -R₀`, the derivative of the glued weight at `s` is `-δ`. -/
theorem deriv_glueWeight_eq_neg_of_add_glueShift_le (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2)
    {i : Fin (D.length + 1)} (hi₁ : D.glueRunStart a t c ≤ i) (hi₂ : i ≤ D.glueRunEnd a t c)
    {s : ℝ}
    (hleft : ∀ l : Fin D.length, D.glueRunStart a t c ≤ l.castSucc → l.succ ≤ i →
      (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤
        s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2)
    (hright : ∀ l : Fin D.length, i ≤ l.castSucc → l.succ ≤ D.glueRunEnd a t c →
      s + (D.glueShift a t c l.castSucc + D.glueShift a t c l.succ) / 2 ≤
        (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ)
    (hs : s + D.glueShift a t c i ≤ -R₀) :
    deriv (D.glueWeight a t κ ε c) s = -δ := by
  rw [deriv_glueWeight_eq_deriv_comp_add_glueShift hδ hε hκ hκδ hbot htop hR hi₁ hi₂ hleft
    hright]
  exact hbot _ hs

end TrajectoryDomain

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

/-- **At the gluing parameter `0` the glued weight is the weight**, on every class of the glued
domain `GluingParam.glueDomain`. -/
theorem GluingParam.glueWeight_zero (κ : ℝ → ℝ) (ε : ℝ)
    (k : (0 : x.GluingParam).deformDomain.data.ContractClass
      {f | (0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
        (0 : x.GluingParam).nodeParam f ≠ 0}) :
    (0 : x.GluingParam).deformDomain.glueWeight (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam κ ε k = κ :=
  TrajectoryDomain.glueWeight_of_eq_zero GluingParam.glueBreakParam_zero
    GluingParam.nodeParam_zero κ ε k

end ThickenedTrajectory

end SymplecticGeometry.Floer
