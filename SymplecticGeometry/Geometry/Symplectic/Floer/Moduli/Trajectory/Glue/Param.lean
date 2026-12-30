/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The coordinates and gluing parameters at the nodes of a trajectory domain

To glue a trajectory domain `D : Floer.TrajectoryDomain`, the tree of spheres `D.toTreeCurve` is
smoothed by `TreeCurve.smoothing` (`Smooth/Plumbing/Smoothing/Basic.lean`). This file gives the
data that the smoothing takes.

**Coordinates.** At each branch `e`, the coordinate centred at its flag point,
`TreeCurve.centeredCoord D.toTreeCurve e` of `Smoothing/Centered.lean`: `z - a` at a flag point
`a ∈ ℂ` and `1 / z` at `∞`. At the node `D.breakNode j` that joins the cylinders `j` and `j + 1`
(`TrajectoryDomain.breakBranch`, in `Trajectory/Basic.lean`), this is the coordinate `1 / z` at
`∞` of the cylinder `j` and `w` at `0` of the cylinder `j + 1`
(`TrajectoryDomain.centeredCoord_breakBranch`, `TrajectoryDomain.centeredCoord_rev_breakBranch`).
So the branch matrix of the break `j`, for any parameters `τ`, is `!![1, 0; 0, τ]`, the map
`w ↦ w / τ` (`TrajectoryDomain.branchMatrix_breakBranch`), and the transition matrix from the
cylinder `i` to the cylinder `i' ≥ i` is `!![1, 0; 0, ∏ τ]`, over the breaks between them
(`TrajectoryDomain.transitionMatrix_branchMatrix_cylinders`).
At a node that is not a break, it is `z - p` on a cylinder at the point of attachment `p`, and the
translation, or `1 / z` at `∞`, centred at the flag point on a sphere. The special points have the
homogeneous coordinates
`TreeCurve.specialVector D.toTreeCurve`, with `TreeCurve.specialVector_inl`, and the hypothesis
`hy` of the smoothing is `TreeCurve.eq_of_det_specialVector_eq_zero`. The plumbing at a node with
flag points `a` and `a'` in `ℂ` thus identifies `(z - a) * (z' - a') = τ f`: in the Möbius
coordinates `u = z - a` and `u' = z' - a'` centred at the two points of the node, the gluing
parameter `τ f` is the `τ` of `u * u' = τ`. Möbius coordinates centred at a finite point by a
translation are these; others change `τ f` by the product of their derivatives at the node, to
first order.

**Gluing parameters.** `D.glueParam a t : D.Flag → ℂ` takes a real `a j` at each break `j` and a
complex `t f` at each node. At the break `j` it is `a j ^ (2π)`, and elsewhere `t f`
(`TrajectoryDomain.glueParam_breakNode`, `TrajectoryDomain.glueParam_of_notMem_range`). With
`a j = e^{-2R}`, the plumbing `(1 / z) * w = e^{-4πR}` identifies `z = e^{2πR} ζ` with
`w = e^{-2πR} ζ`: the cylinder `j` shifted by `R` and the cylinder `j + 1` by `-R`, in the
coordinate `s + i t = log ζ / (2π)`, with no twist in `t`, as in Tau Ceti's
`TauCeti.Floer.preglue`. For `0 ≤ a j` the parameter of the break vanishes exactly when `a j = 0`
(`TrajectoryDomain.glueParam_breakNode_eq_zero_iff`), so that `a j = 0` keeps the node. Radii fit
the necks for all parameters near `0` (`TrajectoryDomain.exists_eventually_neckDiscs_glueParam`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueParam`: the gluing parameters from the
  parameters of the breaks and of the other nodes.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.centeredCoord_breakBranch` and
  `SymplecticGeometry.Floer.TrajectoryDomain.centeredCoord_rev_breakBranch`: the coordinates `1 / z`
  and `w` at the two sides of a break.
* `SymplecticGeometry.Floer.TrajectoryDomain.transitionMatrix_branchMatrix_cylinders`: the
  transition matrix between two cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueParam_comp`: the gluing parameters along a map
  of flags that matches the breaks of two domains.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueParam_breakNode_eq_zero_iff`: the parameter of a
  break vanishes exactly when its real parameter does.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_eventually_neckDiscs_glueParam`: radii fit
  the necks of all small parameters.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing SymplecticGeometry.StableCurve

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The coordinates at the breaks -/

/-- At the break `j`, the coordinate centred at the point `∞` of the cylinder `j` is the
inversion `1 / z`. -/
@[simp]
theorem centeredCoord_breakBranch (j : Fin D.length) :
    D.centeredCoord (D.breakBranch j) = !![0, 1; 1, 0] := by
  rw [TreeCurve.centeredCoord_def, flagPoint_breakBranch, OnePoint.centeredMatrix_infty]

/-- At the break `j`, the coordinate centred at the point `0` of the cylinder `j + 1` is the
identity: the coordinate is `w` itself. -/
theorem centeredCoord_rev_breakBranch (j : Fin D.length) :
    D.centeredCoord ((serreGraph D.data).rev (D.breakBranch j)) = 1 := by
  rw [TreeCurve.centeredCoord_def, flagPoint_rev_breakBranch, OnePoint.centeredMatrix_coe,
    Matrix.one_fin_two]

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
        D.isBetween_cylinders_of_le hle (Fin.castSucc_le_succ l)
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

/-! ### The gluing parameters -/

/-- **The gluing parameters of a trajectory domain.** From a real `a j` at each break `j` and a
complex `t f` at each node `f`: the parameter `a j ^ (2π)` at the node of the break `j`, and
`t f` at every other node. -/
def glueParam (a : Fin D.length → ℝ) (t : D.Flag → ℂ) : D.Flag → ℂ :=
  Function.extend D.breakNode (fun j ↦ ((a j ^ (2 * Real.pi) : ℝ) : ℂ)) t

theorem glueParam_def (a : Fin D.length → ℝ) (t : D.Flag → ℂ) :
    D.glueParam a t = Function.extend D.breakNode (fun j ↦ ((a j ^ (2 * Real.pi) : ℝ) : ℂ)) t :=
  (rfl)

/-- The gluing parameter of the break `j` is `a j ^ (2π)`. -/
@[simp]
theorem glueParam_breakNode (a : Fin D.length → ℝ) (t : D.Flag → ℂ) (j : Fin D.length) :
    D.glueParam a t (D.breakNode j) = ((a j ^ (2 * Real.pi) : ℝ) : ℂ) := by
  rw [glueParam_def, D.breakNode_injective.extend_apply]

/-- The gluing parameter of a node that is not a break is `t f`. -/
theorem glueParam_of_notMem_range (a : Fin D.length → ℝ) (t : D.Flag → ℂ) {f : D.Flag}
    (hf : f ∉ range D.breakNode) : D.glueParam a t f = t f := by
  rw [glueParam_def, Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hf ⟨j, hj⟩]

/-- **Transport of the gluing parameters along a map of flags.** Let `φ` send the flags of `D'`
to those of `D`, and `σ` the breaks of `D'` to those of `D`, so that `φ` sends the node of the
break `j` of `D'` to the node of the break `σ j` of `D`, and nodes of `D'` that are not breaks
to nodes of `D` that are not breaks. Then the gluing parameters of `D'` at the break parameters
`a ∘ σ` and the node parameters `t ∘ φ` are those of `D` at `a` and `t`, read along `φ`. -/
theorem glueParam_comp {D' : TrajectoryDomain} (φ : D'.Flag → D.Flag)
    (σ : Fin D'.length → Fin D.length) (hσ : ∀ j, D.breakNode (σ j) = φ (D'.breakNode j))
    (hφ : ∀ f ∉ range D'.breakNode, φ f ∉ range D.breakNode) (a : Fin D.length → ℝ)
    (t : D.Flag → ℂ) : D'.glueParam (a ∘ σ) (t ∘ φ) = D.glueParam a t ∘ φ := by
  funext f
  by_cases hf : f ∈ range D'.breakNode
  · obtain ⟨j, rfl⟩ := hf
    rw [glueParam_breakNode, Function.comp_apply, Function.comp_apply, ← hσ, glueParam_breakNode]
  · rw [glueParam_of_notMem_range _ _ _ hf, Function.comp_apply, Function.comp_apply,
      glueParam_of_notMem_range _ _ _ (hφ f hf)]

/-- **A break is kept exactly when its parameter vanishes.** For `0 ≤ a j`, the gluing parameter
of the break `j` vanishes exactly when `a j = 0`. -/
theorem glueParam_breakNode_eq_zero_iff {a : Fin D.length → ℝ} (t : D.Flag → ℂ)
    {j : Fin D.length} (ha : 0 ≤ a j) : D.glueParam a t (D.breakNode j) = 0 ↔ a j = 0 := by
  rw [glueParam_breakNode, Complex.ofReal_eq_zero, Real.rpow_eq_zero ha (by positivity)]

/-- The gluing parameters of the zero parameters vanish. -/
@[simp]
theorem glueParam_zero : D.glueParam 0 0 = 0 := by
  ext f
  by_cases hf : f ∈ range D.breakNode
  · obtain ⟨j, rfl⟩ := hf
    simp [Real.zero_rpow (by positivity : 2 * Real.pi ≠ 0)]
  · rw [glueParam_of_notMem_range _ _ _ hf, Pi.zero_apply]

/-- The gluing parameters tend to `0` with the parameters of the breaks and of the nodes. -/
theorem tendsto_glueParam :
    Tendsto (fun p : (Fin D.length → ℝ) × (D.Flag → ℂ) ↦ D.glueParam p.1 p.2) (𝓝 0) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun f ↦ ?_
  by_cases hf : f ∈ range D.breakNode
  · obtain ⟨j, rfl⟩ := hf
    simp only [glueParam_breakNode, Pi.zero_apply]
    have hc : ContinuousAt (fun p : (Fin D.length → ℝ) × (D.Flag → ℂ) ↦
        ((p.1 j ^ (2 * Real.pi) : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp <|
        (Real.continuousAt_rpow_const _ _ (.inr (by positivity))).comp
          ((continuous_apply j).comp continuous_fst).continuousAt
    simpa [Real.zero_rpow (by positivity : 2 * Real.pi ≠ 0)] using hc.tendsto
  · simp only [glueParam_of_notMem_range _ _ _ hf, Pi.zero_apply]
    exact ((continuous_apply f).comp continuous_snd).tendsto' _ _ (by simp)

/-- **Radii for small parameters.** Some radii fit the necks, in the coordinates centred at the
flag points of `D`, for the gluing parameters of all parameters `a` of the breaks and `t` of the
nodes near `0`. -/
theorem exists_eventually_neckDiscs_glueParam :
    ∃ r : D.Flag → ℝ, ∀ᶠ p : (Fin D.length → ℝ) × (D.Flag → ℂ) in 𝓝 0,
      D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam p.1 p.2) r := by
  obtain ⟨r, hr⟩ := D.exists_eventually_neckDiscs_centeredCoord
  exact ⟨r, D.tendsto_glueParam.eventually hr⟩

end TrajectoryDomain

end SymplecticGeometry.Floer

end
