/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centred
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The coordinates and gluing parameters at the nodes of a trajectory domain

To glue a trajectory domain `D : Floer.TrajectoryDomain`, the tree of spheres `D.toTreeCurve` is
smoothed by `TreeCurve.smoothing` (`Smooth/Plumbing/Smoothing/Basic.lean`). This file gives the
data that the smoothing takes.

**Coordinates.** At each branch `e`, the coordinate centred at its flag point,
`TreeCurve.centredCoord D.toTreeCurve e` of `Smoothing/Centred.lean`: `z - a` at a flag point
`a ∈ ℂ` and `1 / z` at `∞`. At the node `D.breakNode j` that joins the cylinders `j` and `j + 1`
(`TrajectoryDomain.exists_node_cylinders`), this is the coordinate `1 / z` at `∞` of the cylinder
`j` and `w` at `0` of the cylinder `j + 1`. At a node that is not a break, it is `z - p` on a
cylinder at the point of attachment `p`, and the translation, or `1 / z` at `∞`, centred at the
flag point on a sphere. The special points have the homogeneous coordinates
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

* `SymplecticGeometry.Floer.TrajectoryDomain.breakNode`: the node between consecutive
  cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueParam`: the gluing parameters from the
  parameters of the breaks and of the other nodes.

## Main results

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
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The breaks -/

/-- **The node of a break.** The node between the cylinders `j` and `j + 1`, over a branch from
the cylinder `j` to the cylinder `j + 1` whose flag points are `∞` on the first and `0` on the
second (`TrajectoryDomain.exists_node_cylinders`). -/
def breakNode (j : Fin D.length) : D.Flag :=
  (D.exists_node_cylinders j).choose.1

/-- The node of the break `j` lies over a branch from the cylinder `j` to the cylinder `j + 1`,
with flag points `∞` on the first and `0` on the second. -/
theorem exists_breakNode_eq (j : Fin D.length) :
    ∃ e : (serreGraph D.data).E, e.1 = D.breakNode j ∧
      (serreGraph D.data).src e = D.cylinders j.castSucc ∧
      (serreGraph D.data).tgt e = D.cylinders j.succ ∧
      (flagPoint D.data e).2 = ∞ ∧
      (flagPoint D.data ((serreGraph D.data).rev e)).2 = ((0 : ℂ) : OnePoint ℂ) :=
  have h := (D.exists_node_cylinders j).choose_spec
  ⟨_, rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Different breaks have different nodes. -/
theorem breakNode_injective : Function.Injective D.breakNode := by
  intro j k hjk
  obtain ⟨e, he, hs, ht, -⟩ := D.exists_breakNode_eq j
  obtain ⟨e', he', hs', ht', -⟩ := D.exists_breakNode_eq k
  rcases serreGraph_eq_or_eq_rev_of_fst_eq (he.trans (hjk.trans he'.symm)) with rfl | rfl
  · exact Fin.castSucc_injective _ (D.cylinders_injective (hs.symm.trans hs'))
  · rw [SerreGraph.src_rev] at hs
    rw [SerreGraph.tgt_rev] at ht
    have h₁ := congrArg Fin.val (D.cylinders_injective (hs.symm.trans ht'))
    have h₂ := congrArg Fin.val (D.cylinders_injective (ht.symm.trans hs'))
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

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
      D.NeckDiscs D.centredCoord D.specialVector (D.glueParam p.1 p.2) r := by
  obtain ⟨r, hr⟩ := D.exists_eventually_neckDiscs_centredCoord
  exact ⟨r, D.tendsto_glueParam.eventually hr⟩

end TrajectoryDomain

end SymplecticGeometry.Floer

end
