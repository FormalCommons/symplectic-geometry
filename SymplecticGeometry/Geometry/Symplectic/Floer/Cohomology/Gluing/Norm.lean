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

This file is to hold the norms in which the gluing of thickened trajectories is uniform in the
gluing parameter. It starts with the weight that these norms put on the cylinders of the glued
domain.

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

For a class with several glued breaks this file gives the definition, its smoothness and the bound
on its derivative; where it agrees with each translate is not proved here.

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
  on a long neck, the glued weight agrees with the translate of the weight of each side, with
  derivative `δ` on the side of the first cylinder and `-δ` on the other.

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

/-- The first shift of a run is that of its first cylinder. -/
@[simp]
theorem glueRunShift_zero (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) :
    D.glueRunShift a t c 0 = D.glueShift a t c (D.glueRunStart a t c) := by
  rw [glueRunShift_def, dite_eq_left (by simpa using (D.glueRunStart a t c).isLt)]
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

variable {D a t} {κ : ℝ → ℝ} {δ ε R₀ : ℝ} {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}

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

/-- At zero parameters, a class has at most one cylinder: the classes are those of the curve
smoothed at no node. -/
theorem glueRunStart_eq_glueRunEnd_zero (c : D.data.ContractClass {f | D.glueParam 0 0 f ≠ 0}) :
    D.glueRunStart 0 0 c = D.glueRunEnd 0 0 c := by
  by_cases hc : (D.glueRun 0 0 c).Nonempty
  · have hS : {f | D.glueParam 0 0 f ≠ 0} = ∅ := by simp
    have hinj : Function.Injective (D.data.contractClass {f | D.glueParam 0 0 f ≠ 0}) :=
      hS ▸ D.data.contractClass_empty_injective
    exact D.cylinders_injective (hinj ((mem_glueRun_iff.1 (glueRunStart_mem hc)).trans
      (mem_glueRun_iff.1 (glueRunEnd_mem hc)).symm))
  · have he := Finset.not_nonempty_iff_eq_empty.1 hc
    rw [glueRunStart_of_glueRun_eq_empty he, glueRunEnd_of_glueRun_eq_empty he]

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

/-- **The shifts of a class with one glued break.** If the run of `c` is the pair of cylinders
`l` and `l + 1`, their shifts are `R` and `-R`, where `-log (a l) = 2 R`. -/
theorem glueShift_of_glueRun_eq_pair {l : Fin D.length}
    (hs : D.glueRunStart a t c = l.castSucc) (he : D.glueRunEnd a t c = l.succ) :
    D.glueShift a t c l.castSucc = -Real.log (a l) / 2 ∧
      D.glueShift a t c l.succ = -(-Real.log (a l) / 2) := by
  have hne : (D.glueRun a t c).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [glueRunStart_of_glueRun_eq_empty h] at hs
    rw [glueRunEnd_of_glueRun_eq_empty h] at he
    exact absurd (hs.symm.trans he) Fin.castSucc_lt_succ.ne
  have hsub := glueShift_castSucc_sub_glueShift_succ (c := c) (l := l) he.ge
  have hsum := sum_glueShift c
  rw [glueRun_eq_Icc hne, hs, he] at hsum
  have hpair : Finset.Icc l.castSucc l.succ = {l.castSucc, l.succ} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Fin.le_def, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    omega
  rw [hpair, Finset.sum_pair Fin.castSucc_lt_succ.ne] at hsum
  constructor <;> linarith

/-- **The glued weight on a class with one glued break.** If the run of `c` is the pair of
cylinders `l` and `l + 1`, and `-log (a l) = 2 R`, the glued weight is
`s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))`. -/
theorem glueWeight_eq_smoothedMin {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (κ : ℝ → ℝ) (ε : ℝ) :
    D.glueWeight a t κ ε c = fun s ↦
      smoothedMin ε (κ (s + -Real.log (a l) / 2)) (κ (s - -Real.log (a l) / 2)) := by
  obtain ⟨h₁, h₂⟩ := glueShift_of_glueRun_eq_pair hs he
  have hn : (D.glueRunEnd a t c : ℕ) - D.glueRunStart a t c = 1 := by
    rw [hs, he, Fin.val_succ, Fin.val_castSucc]
    omega
  have hsh₁ : D.glueRunShift a t c 1 = -(-Real.log (a l) / 2) := by
    have hlt : (D.glueRunStart a t c : ℕ) + 1 < D.length + 1 := by
      rw [hs, Fin.val_castSucc]
      omega
    rw [glueRunShift_def, dite_eq_left hlt, ← h₂]
    congr 1
    ext
    simp [hs]
  ext s
  simp only [glueWeight_def]
  rw [hn]
  simp only [smoothedMaxChain_succ_apply, smoothedMaxChain_zero, glueRunShift_zero, hsh₁, hs, h₁]
  rw [smoothedMin_def, ← sub_eq_add_neg]

/-- **The glued weight is the translate of the weight of the first cylinder on the left of a long
neck.** Let the run of `c` be the cylinders `l` and `l + 1`, with `-log (a l) = 2 R`. Let `κ` be
differentiable with `|κ'| ≤ δ`, `κ' = -δ` on `(-∞, -R₀]` and `κ' = δ` on `[R₀, ∞)`, and let
`0 < δ`, `0 < ε`; put `s₀ = (κ (-R₀) - κ R₀) / (2 δ)`. For `R₀ + |s₀| + ε / δ ≤ R`, the glued weight
agrees with `s ↦ κ (s + R)` near every `s ≤ s₀ - ε / δ`. -/
theorem glueWeight_eventuallyEq_left {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (hδ : 0 < δ) (hε : 0 < ε) (hκ : Differentiable ℝ κ)
    (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2) {s : ℝ}
    (hsle : s ≤ (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    D.glueWeight a t κ ε c =ᶠ[𝓝 s] fun s ↦ κ (s + -Real.log (a l) / 2) := by
  rw [glueWeight_eq_smoothedMin hs he]
  exact smoothedMin_comp_add_comp_sub_eventuallyEq_left hδ hε hκ hκδ hbot htop hR hsle

/-- **The glued weight is the translate of the weight of the second cylinder on the right of a
long neck.** Under the hypotheses of `TrajectoryDomain.glueWeight_eventuallyEq_left`, the glued
weight agrees with `s ↦ κ (s - R)` near every `s₀ + ε / δ ≤ s`. -/
theorem glueWeight_eventuallyEq_right {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (hδ : 0 < δ) (hε : 0 < ε) (hκ : Differentiable ℝ κ)
    (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2) {s : ℝ}
    (hsle : (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤ s) :
    D.glueWeight a t κ ε c =ᶠ[𝓝 s] fun s ↦ κ (s - -Real.log (a l) / 2) := by
  rw [glueWeight_eq_smoothedMin hs he]
  exact smoothedMin_comp_add_comp_sub_eventuallyEq_right hδ hε hκ hκδ hbot htop hR hsle

/-- **The slope of the glued weight on the side of the first cylinder.** Under the hypotheses of
`TrajectoryDomain.glueWeight_eventuallyEq_left`, the derivative of the glued weight is `δ` at
every `s` with `R₀ - R ≤ s ≤ s₀ - ε / δ`. -/
theorem deriv_glueWeight_eq_of_le {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (hδ : 0 < δ) (hε : 0 < ε) (hκ : Differentiable ℝ κ)
    (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2) {s : ℝ}
    (hs₁ : R₀ - -Real.log (a l) / 2 ≤ s) (hs₂ : s ≤ (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    deriv (D.glueWeight a t κ ε c) s = δ := by
  rw [(glueWeight_eventuallyEq_left hs he hδ hε hκ hκδ hbot htop hR hs₂).deriv_eq,
    deriv_comp_add_const]
  exact htop _ (by linarith)

/-- **The slope of the glued weight on the side of the second cylinder.** Under the hypotheses of
`TrajectoryDomain.glueWeight_eventuallyEq_left`, the derivative of the glued weight is `-δ` at
every `s` with `s₀ + ε / δ ≤ s ≤ R - R₀`. -/
theorem deriv_glueWeight_eq_neg_of_le {l : Fin D.length} (hs : D.glueRunStart a t c = l.castSucc)
    (he : D.glueRunEnd a t c = l.succ) (hδ : 0 < δ) (hε : 0 < ε) (hκ : Differentiable ℝ κ)
    (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ -Real.log (a l) / 2) {s : ℝ}
    (hs₁ : (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤ s) (hs₂ : s ≤ -Real.log (a l) / 2 - R₀) :
    deriv (D.glueWeight a t κ ε c) s = -δ := by
  rw [(glueWeight_eventuallyEq_right hs he hδ hε hκ hκδ hbot htop hR hs₁).deriv_eq,
    deriv_comp_sub_const]
  exact hbot _ (by linarith)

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
