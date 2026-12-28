/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Chart.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Analysis.Calculus.Deriv.Slope
import SymplecticGeometry.Data.Fin.Tuple.Injective
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The derivative of the chart of the plumbing at a stable tree

This file shows that the chart of the plumbing `TreeCurve.plumbChart C hC` of
`Smooth/Chart/Basic.lean` is a homeomorphism near `0`, by Mathlib's inverse function theorem.
The chart is the cross-ratio chart of McDuff–Salamon [McDuffSalamon2012], Appendix D.

Along the line of the plumbing `TreeCurve.plumb C hC 0 (Pi.single f τ)` of
`Smooth/Plumbing/CrossRatio.lean` on which only the gluing parameter `τ` of a node `f` moves, the
coordinate of `f` has a nonzero derivative at `τ = 0`
(`TreeCurve.exists_hasDerivAt_crossRatioChart_plumb_node`). The plumbing computes the cross ratio
of the quadruple of `f` on its first end
(`TreeCurve.ChartLabels.crossRatioComponent_coordQuad_node`), since that is the only component onto
which the marks of the labels `c`, `b`, `a` project at pairwise distinct points
(`TreeCurve.eq_of_injective_pointToward`). The vectors of the marks of `a` and `b` on the first end,
and those of `c` and `d` on the second end, do not depend on `τ`, since the paths to these marks do
not cross `f` (`TreeCurve.markVector_congr_of_crosses`). On the first end the vectors of `c` and `d`
are their vectors on the second end moved by the plumbing matrix of the branch `(f, false)`, of
determinant `-τ`. So the numerator of the cross ratio is `τ` times a nonzero constant, while its
denominator does not vanish at `τ = 0`.

These facts make the derivative `D` of the chart of the plumbing at `0` injective
(`TreeCurve.injective_fderiv_plumbChart`). A node row of `D` is a nonzero multiple of its own
coordinate (`TreeCurve.exists_fderiv_plumbChart_node`): it vanishes on the vectors whose
coordinate of that node vanishes, since along them the node coordinate of the plumbing stays
`0`, and its diagonal entry is the derivative in the gluing parameter of the node. On the vectors
whose node coordinates all vanish, a stratum row of `D` is a nonzero multiple of its own
coordinate (`TreeCurve.exists_fderiv_plumbChart_stratum`). So a vector in the kernel of `D` has
node coordinates `0`, and then stratum coordinates `0`. In finite dimension `D` is then
invertible (`TreeCurve.plumbChartFDerivEquiv`), and it is a strict derivative since the chart is
smooth near `0`. Mathlib's inverse function theorem
`HasStrictFDerivAt.toOpenPartialHomeomorph` then makes the chart of the plumbing a homeomorphism
of an open neighbourhood of `0` onto an open neighbourhood of its value at `0`
(`TreeCurve.plumbChartOpenPartialHomeomorph`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.plumbChartFDerivEquiv`: the derivative of the chart
  of the plumbing at `0`, as a continuous linear automorphism, and
  `SymplecticGeometry.StableCurve.TreeCurve.plumbChartOpenPartialHomeomorph`: the chart of the
  plumbing as a homeomorphism near `0`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_hasDerivAt_crossRatioChart_plumb_node`: the
  coordinate of a node, along the plumbing in its gluing parameter alone, has a nonzero derivative
  at `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.injective_fderiv_plumbChart`,
  `SymplecticGeometry.StableCurve.TreeCurve.hasStrictFDerivAt_plumbChart`: the derivative of the
  chart of the plumbing at `0` is injective, and invertible as a strict derivative.
* `SymplecticGeometry.StableCurve.TreeCurve.zero_mem_plumbChartOpenPartialHomeomorph_source`,
  `SymplecticGeometry.StableCurve.TreeCurve.coe_plumbChartOpenPartialHomeomorph`: the chart of
  the plumbing is a homeomorphism of a neighbourhood of `0` onto an open set.
* `SymplecticGeometry.StableCurve.TreeCurve.contDiffAt_plumbChartOpenPartialHomeomorph_symm`: its
  inverse is `C^n` wherever the chart of the plumbing is, by Tau Ceti's
  `HasStrictFDerivAt.contDiffAt_toOpenPartialHomeomorph_symm`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

namespace TreeCurve

open Filter Function OnePoint Set Topology
open scoped MatrixGroups

variable {L : Type*} {C : TreeCurve L} [Fintype L] (hC : C.IsStable)

/-! ### The derivative of a node coordinate in its gluing parameter -/

section NodeDeriv

open Filter Topology MvPolynomial TauCeti NodalGluing

namespace ChartLabels

variable (l : C.ChartLabels)

omit [Fintype L] in
/-- **The cross ratio of a node is computed on its first end**: the component
`TreeCurve.crossRatioComponent` that the plumbing chooses for the quadruple of the node `f` is the
first end of `f`. -/
theorem crossRatioComponent_coordQuad_node (f : C.Flag) :
    C.crossRatioComponent (l.coordQuad (.node l f)) = C.data.fst f := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_crossRatioComponent (l.coordQuad (.node l f))
  simp only [coe_coordQuad_node, Matrix.cons_val] at h01 h02 h12
  -- The first end also sees the marks of `c`, `b`, `a` at pairwise distinct points, and no other
  -- component does.
  refine C.eq_of_injective_pointToward (q := ![l.quad f 2, l.quad f 0, l.quad f 1])
    (Fin.injective_three_iff.2 ⟨h02, h01, h12.symm⟩)
    (Fin.injective_three_iff.2 ⟨?_, ?_, l.pointToward_fst_quad_zero_ne_one f⟩)
  · simpa [l.pointToward_fst_quad_two] using
      (l.pointToward_fst_quad_zero_ne_fstPoint f).symm
  · simpa [l.pointToward_fst_quad_two] using
      (l.pointToward_fst_quad_one_ne_fstPoint f).symm

end ChartLabels

variable {hC}

omit [Fintype L] in
/-- With only the gluing parameter of `f` nonzero, the vector of a mark on the source of a branch
`e₀` over `f` is the one at gluing parameters `0`, when the mark does not project onto that source
at the flag point of `e₀`. -/
private theorem markVector_single_eq [Finite L] {f : C.Flag} {e₀ : (serreGraph C.data).E}
    (hf : e₀.1 = f) {i : L}
    (hi : C.pointToward ((serreGraph C.data).src e₀) i ≠ (flagPoint C.data e₀).2) (τ : ℂ) :
    C.markVector (C.plumbingMatrix C.stratumCoord (Pi.single f τ))
        (fun j ↦ ![C.stratumCoord (.inr j), 1]) ((serreGraph C.data).src e₀) i =
      C.markVector (C.plumbingMatrix C.stratumCoord 0)
        (fun j ↦ ![C.stratumCoord (.inr j), 1]) ((serreGraph C.data).src e₀) i :=
  C.markVector_congr_of_crosses _ fun e he ↦ by
    rw [plumbingMatrix_def, plumbingMatrix_def, Pi.single_eq_of_ne (fun h ↦
      not_crosses_of_pointToward_ne_flagPoint hi (h.trans hf.symm) he), Pi.zero_apply]

/-- **The numerator of the cross ratio of a node is linear in its gluing parameter.** With all
stratum parameters `0` and only the gluing parameter `τ` of `f` nonzero, the numerator
`TreeCurve.plumbNum` of the quadruple of `f` is `τ` times a nonzero constant: its first factor
does not depend on `τ`, and its second is the determinant `-τ` of the plumbing matrix of the
branch `(f, false)` times a nonzero determinant on the second end. -/
private theorem exists_eval_plumbNum_coordQuad_node (l : C.ChartLabels) (f : C.Flag) :
    ∃ K : ℂ, K ≠ 0 ∧ ∀ τ : ℂ,
      eval (Sum.elim 0 (Pi.single f τ)) (C.plumbNum (l.coordQuad (.node l f))) = τ * K := by
  obtain ⟨e₀, he₀⟩ : ∃ e : (serreGraph C.data).E, e = (f, false) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e : (serreGraph C.data).E, e = (f, true) := ⟨_, rfl⟩
  have hf₀ : e₀.1 = f := by rw [he₀]
  have hf₁ : e₁.1 = f := by rw [he₁]
  have hsrc : (serreGraph C.data).src e₀ = C.data.fst f := by
    rw [he₀]
    exact serreGraph_src_false f
  have hsnd : (serreGraph C.data).src e₁ = C.data.snd f := by
    rw [he₁]
    exact serreGraph_src_true f
  have htgt : (serreGraph C.data).tgt e₀ = (serreGraph C.data).src e₁ := by
    rw [hsnd, he₀]
    exact serreGraph_tgt_false f
  have hfp₀ : (flagPoint C.data e₀).2 = (fstPoint C.data f).2 := by
    rw [he₀, flagPoint_false]
  have hfp₁ : (flagPoint C.data e₁).2 = (sndPoint C.data f).2 := by
    rw [he₁, flagPoint_true]
  have hA := C.det_markVector_stratumCoord_zero_ne_zero (v := (serreGraph C.data).src e₀)
    (i := l.quad f 0) (j := l.quad f 1) (by rw [hsrc]; exact l.pointToward_fst_quad_zero_ne_one f)
  have hB := C.det_markVector_stratumCoord_zero_ne_zero (v := (serreGraph C.data).src e₁)
    (i := l.quad f 2) (j := l.quad f 3) (by rw [hsnd]; exact l.pointToward_snd_quad_two_ne_three f)
  refine ⟨_, neg_ne_zero.2 (mul_ne_zero hA hB), fun τ ↦ ?_⟩
  rw [plumbNum_def, map_mul, eval_det_plumbVector, eval_det_plumbVector,
    l.crossRatioComponent_coordQuad_node, ← hsrc]
  simp only [ChartLabels.coe_coordQuad_node, Matrix.cons_val, Pi.zero_apply, add_zero]
  have hne {k : Fin 4} (h : C.pointToward (C.data.fst f) (l.quad f k) ≠ (fstPoint C.data f).2) :
      C.pointToward ((serreGraph C.data).src e₀) (l.quad f k) ≠ (flagPoint C.data e₀).2 := by
    rwa [hsrc, hfp₀]
  have hne' {k : Fin 4} (h : C.pointToward (C.data.snd f) (l.quad f k) ≠ (sndPoint C.data f).2) :
      C.pointToward ((serreGraph C.data).src e₁) (l.quad f k) ≠ (flagPoint C.data e₁).2 := by
    rwa [hsnd, hfp₁]
  rw [markVector_single_eq hf₀ (hne (l.pointToward_fst_quad_zero_ne_fstPoint f)),
    markVector_single_eq hf₀ (hne (l.pointToward_fst_quad_one_ne_fstPoint f)),
    C.markVector_eq_mulVec_of_crosses _ _ (i := l.quad f 2) (e := e₀)
      (by rw [hsrc, he₀]; exact l.crosses_fst_quad_two f),
    C.markVector_eq_mulVec_of_crosses _ _ (i := l.quad f 3) (e := e₀)
      (by rw [hsrc, he₀]; exact l.crosses_fst_quad_three f),
    Matrix.det_of_mulVec_mulVec, det_plumbingMatrix, hf₀, Pi.single_eq_same, htgt,
    markVector_single_eq hf₁ (hne' (l.pointToward_snd_quad_two_ne_sndPoint f)),
    markVector_single_eq hf₁ (hne' (l.pointToward_snd_quad_three_ne_sndPoint f))]
  ring

variable (hC) in
/-- **The derivative of a node coordinate in its gluing parameter.** Along the line of the
plumbing of a stable tree `C` where only the gluing parameter `τ` of the node `f` moves, the
coordinate of the cross-ratio chart at `C` that reads the gluing parameter of `f` has a nonzero
derivative at `τ = 0`. -/
theorem exists_hasDerivAt_crossRatioChart_plumb_node (f : C.Flag) :
    ∃ d ≠ 0, HasDerivAt (fun τ : ℂ ↦ C.crossRatioChart hC (C.plumb hC 0 (Pi.single f τ))
      ((C.chartLabels hC).coordIndexEquiv (.node _ f))) d 0 := by
  set l := C.chartLabels hC
  set i := l.coordIndexEquiv (.node l f)
  set q := l.coordQuad (.node l f)
  set P := l.plumbParams
  obtain ⟨K, hK, hN⟩ := exists_eval_plumbNum_coordQuad_node l f
  -- This line of the plumbing is the chart of the plumbing along the axis of `f`.
  have hline (τ : ℂ) : C.crossRatioChart hC (C.plumb hC 0 (Pi.single f τ)) i =
      C.plumbChart hC (Pi.single i τ) i := by
    rw [plumbChart_def, l.plumbParams_single_node]
  have hN' (τ : ℂ) :
      eval (Sum.elim (P (Pi.single i τ)).1 (P (Pi.single i τ)).2) (C.plumbNum q) = τ * K := by
    rw [l.plumbParams_single_node]
    exact hN τ
  set D := fun τ : ℂ ↦ eval (Sum.elim (P (Pi.single i τ)).1 (P (Pi.single i τ)).2) (C.plumbDen q)
  have hs : Tendsto (fun τ : ℂ ↦ (Pi.single i τ : Fin (Fintype.card L - 3) → ℂ)) (𝓝 0) (𝓝 0) :=
    (continuous_single i).tendsto' 0 0 (Pi.single_zero i)
  -- Near `0` the chart of the plumbing is a quotient with a nonvanishing, continuous denominator.
  have hdiv := hs.eventually (C.eventually_plumbChart_coordIndexEquiv_eq_div hC)
  have hD0 : D 0 ≠ 0 := (hdiv.self_of_nhds (.node l f)).1
  have hD : ContinuousAt D 0 :=
    (C.analyticAt_eval_plumbParams hC (C.plumbDen q) _).continuousAt.comp
      (continuous_single i).continuousAt
  refine ⟨K / D 0, div_ne_zero hK hD0, ?_⟩
  -- Near `0` the coordinate is `τ` times the continuous function `K / D τ`.
  refine (hasDerivAt_sub_smul_of_continuousAt
    (continuousAt_const.div hD hD0)).congr_of_eventuallyEq ?_
  filter_upwards [hdiv] with τ hτ
  rw [hline, (hτ (.node l f)).2, hN', mul_div_assoc, sub_zero, smul_eq_mul, Pi.div_apply]

end NodeDeriv

/-! ### The derivative of the chart of the plumbing at `0` -/

section FDeriv

/-- **The chart of the plumbing along a line through `0`.** The coordinate `x` of the chart of
the plumbing at `τ • w` has derivative `fderiv ℂ (plumbChart C hC) 0 w x` at `τ = 0`. -/
theorem hasDerivAt_plumbChart_smul (w : Fin (Fintype.card L - 3) → ℂ)
    (x : Fin (Fintype.card L - 3)) :
    HasDerivAt (fun τ : ℂ ↦ C.plumbChart hC (τ • w) x)
      (fderiv ℂ (C.plumbChart hC) 0 w x) 0 := by
  simpa using hasDerivAt_pi.1
    (((C.contDiffAt_plumbChart hC 1).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt w) x

/-- **The node rows of the derivative of the chart of the plumbing.** The coordinate of a node
`f` of the derivative at `0` of the chart of the plumbing of a stable tree is a nonzero multiple
of the coordinate of `f` of the vector. -/
theorem exists_fderiv_plumbChart_node (f : C.Flag) :
    ∃ c ≠ 0, ∀ v, fderiv ℂ (C.plumbChart hC) 0 v
        ((C.chartLabels hC).coordIndexEquiv (.node _ f)) =
      c * v ((C.chartLabels hC).coordIndexEquiv (.node _ f)) := by
  set D := fderiv ℂ (C.plumbChart hC) 0
  set P := (C.chartLabels hC).plumbParams with hP_def
  obtain ⟨c, hc, hder⟩ := C.exists_hasDerivAt_crossRatioChart_plumb_node hC f
  set x := (C.chartLabels hC).coordIndexEquiv (.node _ f) with hx
  refine ⟨c, hc, fun v ↦ ?_⟩
  set w₀ : Fin (Fintype.card L - 3) → ℂ := Pi.single x 1
  -- On the line through `w₀`, only the gluing parameter of `f` moves.
  have hP (τ : ℂ) : P (τ • w₀) = (0, Pi.single f τ) := by
    rw [show τ • w₀ = Pi.single x τ by simp [w₀, ← Pi.single_smul']]
    exact (C.chartLabels hC).plumbParams_single_node f τ
  have hw₀ : D w₀ x = c := by
    refine (C.hasDerivAt_plumbChart_smul hC w₀ x).unique ?_
    simpa only [plumbChart_def, ← hP_def, hP] using hder
  -- The row vanishes on the vectors whose coordinate of `f` vanishes, since there the node
  -- coordinate of the plumbing stays `0`.
  have hu : D (v - v x • w₀) x = 0 := by
    set u := v - v x • w₀
    have hu0 : u x = 0 := by simp [u, w₀]
    refine (C.hasDerivAt_plumbChart_smul hC u x).unique
      ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    have hγ : Tendsto (fun τ : ℂ ↦ P (τ • u)) (𝓝 0) (𝓝 0) :=
      (P.continuous.comp (continuous_id.smul continuous_const)).tendsto' 0 0 (by simp)
    filter_upwards [hγ.eventually (C.eventually_crossRatioChart_plumb_node_eq_zero hC f)]
      with τ hτ
    rw [plumbChart_def, ← hP_def, hx]
    exact hτ (by simp [P, ← hx, hu0])
  simp only [map_sub, _root_.map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw₀] at hu
  linear_combination hu

/-- **The stratum rows of the derivative of the chart of the plumbing.** On the vectors whose
node coordinates vanish, the stratum coordinate `i` of the derivative at `0` of the chart of the
plumbing of a stable tree is a nonzero multiple of the coordinate `i` of the vector. -/
theorem exists_fderiv_plumbChart_stratum (i : (C.chartLabels hC).StratumIndex) :
    ∃ d ≠ 0, ∀ v : Fin (Fintype.card L - 3) → ℂ,
      (∀ f, v ((C.chartLabels hC).coordIndexEquiv (.node _ f)) = 0) →
        fderiv ℂ (C.plumbChart hC) 0 v ((C.chartLabels hC).coordIndexEquiv (.stratum i)) =
          d * v ((C.chartLabels hC).coordIndexEquiv (.stratum i)) := by
  obtain ⟨g, d, hd, hg, hgeq⟩ := C.exists_hasDerivAt_crossRatioChart_plumb_stratum hC i
  refine ⟨d, hd, fun v hv ↦ ?_⟩
  set a := v ((C.chartLabels hC).coordIndexEquiv (.stratum i))
  -- On the line through `v` the gluing parameters stay `0`.
  have hP₂ (τ : ℂ) : ((C.chartLabels hC).plumbParams (τ • v)).2 = 0 :=
    funext fun f ↦ by simp [hv]
  have hγ : Tendsto (fun τ : ℂ ↦ ((C.chartLabels hC).plumbParams (τ • v)).1) (𝓝 0) (𝓝 0) :=
    (continuous_fst.comp ((C.chartLabels hC).plumbParams.continuous.comp
      (continuous_id.smul continuous_const))).tendsto' 0 0 (by simp)
  have hga : HasDerivAt (fun τ : ℂ ↦ g (τ * a)) (d * a) 0 :=
    hg.comp_of_eq 0 (hasDerivAt_mul_const a) (zero_mul a).symm
  refine (C.hasDerivAt_plumbChart_smul hC v _).unique (hga.congr_of_eventuallyEq ?_)
  filter_upwards [hγ.eventually C.stratumParams_mem_nhds] with τ hτ
  rw [plumbChart_def, hP₂, hgeq _ hτ fun p hp ↦ by simp [hp],
    (C.chartLabels hC).plumbParams_fst_val]
  simp [a]

/-- **The derivative of the chart of the plumbing at `0` is injective.** In the order of
`CoordIndex.equivSum`, stratum coordinates then nodes, it is block triangular: each node row is a
nonzero multiple of its own coordinate (`exists_fderiv_plumbChart_node`), and on the vectors
whose node coordinates vanish, each stratum row is a nonzero multiple of its own coordinate
(`exists_fderiv_plumbChart_stratum`). -/
theorem injective_fderiv_plumbChart : Injective (fderiv ℂ (C.plumbChart hC) 0) := by
  set e := (C.chartLabels hC).coordIndexEquiv
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hnode (f : C.Flag) : v (e (.node _ f)) = 0 := by
    obtain ⟨c, hc, h⟩ := C.exists_fderiv_plumbChart_node hC f
    simpa [hv, hc] using (h v).symm
  have hstratum (i : (C.chartLabels hC).StratumIndex) : v (e (.stratum i)) = 0 := by
    obtain ⟨d, hd, h⟩ := C.exists_fderiv_plumbChart_stratum hC i
    simpa [hv, hd] using (h v hnode).symm
  funext k
  obtain ⟨x, rfl⟩ := e.surjective k
  cases x with
  | stratum i => exact hstratum i
  | node f => exact hnode f

variable (C) in
/-- **The derivative of the chart of the plumbing at `0`**, as a continuous linear automorphism
of the coordinate space: it is injective (`injective_fderiv_plumbChart`), hence invertible in
finite dimension. -/
noncomputable def plumbChartFDerivEquiv :
    (Fin (Fintype.card L - 3) → ℂ) ≃L[ℂ] (Fin (Fintype.card L - 3) → ℂ) :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℂ (C.plumbChart hC) 0).toLinearMap
    (C.injective_fderiv_plumbChart hC)).toContinuousLinearEquiv

@[simp]
theorem coe_plumbChartFDerivEquiv :
    (C.plumbChartFDerivEquiv hC : (Fin (Fintype.card L - 3) → ℂ) →L[ℂ] _) =
      fderiv ℂ (C.plumbChart hC) 0 :=
  ContinuousLinearMap.ext fun v ↦ by simp [plumbChartFDerivEquiv]

@[simp]
theorem plumbChartFDerivEquiv_apply (v : Fin (Fintype.card L - 3) → ℂ) :
    C.plumbChartFDerivEquiv hC v = fderiv ℂ (C.plumbChart hC) 0 v :=
  congr($(C.coe_plumbChartFDerivEquiv hC) v)

/-- **The chart of the plumbing has an invertible strict derivative at `0`.** -/
theorem hasStrictFDerivAt_plumbChart :
    HasStrictFDerivAt (C.plumbChart hC)
      (C.plumbChartFDerivEquiv hC : (Fin (Fintype.card L - 3) → ℂ) →L[ℂ] _) 0 := by
  rw [coe_plumbChartFDerivEquiv]
  exact (C.contDiffAt_plumbChart hC 1).hasStrictFDerivAt_fderiv one_ne_zero

variable (C) in
/-- **The chart of the plumbing as a local homeomorphism at `0`**: by the inverse function
theorem, the chart of the plumbing of a stable tree restricts to a homeomorphism of an open
neighbourhood of `0` (`zero_mem_plumbChartOpenPartialHomeomorph_source`) onto an open
neighbourhood of its value at `0` (`plumbChart_zero_mem_plumbChartOpenPartialHomeomorph_target`).
-/
noncomputable def plumbChartOpenPartialHomeomorph :
    OpenPartialHomeomorph (Fin (Fintype.card L - 3) → ℂ) (Fin (Fintype.card L - 3) → ℂ) :=
  (C.hasStrictFDerivAt_plumbChart hC).toOpenPartialHomeomorph _

@[simp]
theorem coe_plumbChartOpenPartialHomeomorph :
    ⇑(C.plumbChartOpenPartialHomeomorph hC) = C.plumbChart hC :=
  (C.hasStrictFDerivAt_plumbChart hC).toOpenPartialHomeomorph_coe

theorem zero_mem_plumbChartOpenPartialHomeomorph_source :
    0 ∈ (C.plumbChartOpenPartialHomeomorph hC).source :=
  (C.hasStrictFDerivAt_plumbChart hC).mem_toOpenPartialHomeomorph_source

theorem plumbChart_zero_mem_plumbChartOpenPartialHomeomorph_target :
    C.plumbChart hC 0 ∈ (C.plumbChartOpenPartialHomeomorph hC).target :=
  (C.hasStrictFDerivAt_plumbChart hC).image_mem_toOpenPartialHomeomorph_target

/-- **The inverse of the chart of the plumbing is smooth where the chart is.** At a point `y` of
the target of the chart of the plumbing as a local homeomorphism, its inverse is `C^n` if the
chart of the plumbing is `C^n` at the image of `y` under the inverse. -/
theorem contDiffAt_plumbChartOpenPartialHomeomorph_symm {n : WithTop ℕ∞}
    {y : Fin (Fintype.card L - 3) → ℂ} (hy : y ∈ (C.plumbChartOpenPartialHomeomorph hC).target)
    (hcont : ContDiffAt ℂ n (C.plumbChart hC) ((C.plumbChartOpenPartialHomeomorph hC).symm y)) :
    ContDiffAt ℂ n (C.plumbChartOpenPartialHomeomorph hC).symm y :=
  (C.hasStrictFDerivAt_plumbChart hC).contDiffAt_toOpenPartialHomeomorph_symm hy hcont

/-- The value of the cross-ratio chart at the class of `C` lies in the target of the chart of the
plumbing. -/
theorem crossRatioChart_toModuli_mem_plumbChartOpenPartialHomeomorph_target :
    C.crossRatioChart hC (C.toModuli hC) ∈ (C.plumbChartOpenPartialHomeomorph hC).target := by
  rw [← plumbChart_zero]
  exact C.plumbChart_zero_mem_plumbChartOpenPartialHomeomorph_target hC

/-- The inverse of the chart of the plumbing takes the value of the cross-ratio chart at the class
of `C` to `0`. -/
@[simp]
theorem plumbChartOpenPartialHomeomorph_symm_crossRatioChart_toModuli :
    (C.plumbChartOpenPartialHomeomorph hC).symm (C.crossRatioChart hC (C.toModuli hC)) = 0 := by
  rw [← plumbChart_zero, ← coe_plumbChartOpenPartialHomeomorph]
  exact (C.plumbChartOpenPartialHomeomorph hC).left_inv
    (C.zero_mem_plumbChartOpenPartialHomeomorph_source hC)

end FDeriv

end TreeCurve

end StableCurve

end SymplecticGeometry

end
