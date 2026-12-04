/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.NormalExtension.Chart
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# Prescribing a normal derivative along a parametrized submanifold

Let `𝕜` be `ℝ` or `ℂ`, `γ : F → E` a `Cⁿ` map, `1 ≤ n`, into a finite-dimensional space, and
`N s : F →L[𝕜] E` a `Cⁿ` family of linear maps such that `(u, v) ↦ Dγ x₀ u + N x₀ v` is
injective: the vectors `N x₀ v` are transverse to the image of `γ` at `x₀`. Then any `Cⁿ` family
`b s` of linear forms on `F` is the derivative along `N s` of a single `Cⁿ` function `g` near
`γ x₀` that vanishes on the image of `γ`: `g (γ s) = 0` and `Dg (γ s) (N s u) = b s u` for `s`
near `x₀` (`ContDiffOn.exists_contDiffOn_eq_zero_and_fderiv_eq`).

The proof completes `N` by a complement `W` of the range of `(u, v) ↦ Dγ x₀ u + N x₀ v` to a
frame `(u, v, w) ↦ Dγ x₀ u + N x₀ v + w`, inverts the normal extension
`(s, v, w) ↦ γ s + N s v + w` near `(x₀, 0)` by Tau Ceti's
`TauCeti.exists_normalExtensionChart`, and takes `g (γ s + N s v + w) = b s v`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Lemma 8.7.
-/

public section

open Set Filter Function Topology

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

/-- **A function with a prescribed derivative normal to a parametrized submanifold.** Let
`γ : F → E`, a family of linear maps `N : F → F →L[𝕜] E` and a family of linear forms
`b : F → F →L[𝕜] 𝕜` be of class `Cⁿ`, `1 ≤ n`, on an open set `U ∋ x₀`, with
`(u, v) ↦ Dγ x₀ u + N x₀ v` injective. Then there are an open set `V` and a function `g` of
class `Cⁿ` on `V` such that for `s` near `x₀` the point `γ s` lies in `V`, `g (γ s) = 0`, and
`Dg (γ s) (N s u) = b s u` for all `u`. -/
theorem ContDiffOn.exists_contDiffOn_eq_zero_and_fderiv_eq {γ : F → E} {N : F → F →L[𝕜] E}
    {b : F → F →L[𝕜] 𝕜} {U : Set F} {x₀ : F} (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hn : 1 ≤ n)
    (hγ : ContDiffOn 𝕜 n γ U) (hN : ContDiffOn 𝕜 n N U) (hb : ContDiffOn 𝕜 n b U)
    (hinj : Injective ((fderiv 𝕜 γ x₀).coprod (N x₀))) :
    ∃ V : Set E, IsOpen V ∧ ∃ g : E → 𝕜, ContDiffOn 𝕜 n g V ∧
      ∀ᶠ s in 𝓝 x₀, γ s ∈ V ∧ g (γ s) = 0 ∧ ∀ u, fderiv 𝕜 g (γ s) (N s u) = b s u := by
  set D₀ := (fderiv 𝕜 γ x₀).coprod (N x₀)
  -- `F` embeds in the finite-dimensional `E` by `u ↦ D₀ (u, 0)`.
  have : FiniteDimensional 𝕜 F := FiniteDimensional.of_injective
    (D₀.toLinearMap ∘ₗ LinearMap.inl 𝕜 F F) (hinj.comp LinearMap.inl_injective)
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range D₀.toLinearMap)
  set A : F → F × W →L[𝕜] E := fun s ↦ (N s).coprod W.subtypeL with hA_def
  have hA : ContDiffOn 𝕜 n A U := contDiffOn_clm_apply.2 fun p ↦ by
    simpa [hA_def] using (hN.clm_apply contDiffOn_const).add contDiffOn_const
  have hframe : ((fderiv 𝕜 γ x₀).coprod (A x₀)).IsInvertible := by
    have hbij : Bijective (D₀.toLinearMap.coprod W.subtype) :=
      LinearMap.bijective_coprod_iff.2 ⟨hinj, W.injective_subtype, by simpa using hW⟩
    refine ContinuousLinearMap.isInvertible_iff_bijective.2 ?_
    convert hbij.comp (Equiv.prodAssoc F F W).symm.bijective using 1
    ext ⟨u, v, w⟩
    simp [hA_def, D₀, add_assoc]
  obtain ⟨e, he, hsrc, hsrcU, -, -, hesymm⟩ :=
    TauCeti.exists_normalExtensionChart hU isOpen_univ hx₀ hn hγ hA
      (mapsTo_univ _ _) hframe
  have hmaps : MapsTo (fun p ↦ (e.symm p).1) e.target U := fun p hp ↦
    (hsrcU (e.map_target hp)).1
  have hg : ContDiffOn 𝕜 n (fun p ↦ b (e.symm p).1 (e.symm p).2.1) e.target :=
    (hb.comp (contDiff_fst.comp_contDiffOn hesymm) hmaps).clm_apply
      ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hesymm)
  refine ⟨e.target, e.open_target, _, hg, ?_⟩
  have hS : {s : F | (s, (0 : F × W)) ∈ e.source} ∈ 𝓝 x₀ :=
    (e.open_source.preimage (continuous_id.prodMk continuous_const)).mem_nhds hsrc
  filter_upwards [hS] with s hs
  have hes : e (s, 0) = γ s := by rw [he]; exact TauCeti.normalExtension_zero γ A s
  have hγs : γ s ∈ e.target := hes ▸ e.map_source hs
  have hsym : e.symm (γ s) = (s, 0) := hes ▸ e.left_inv hs
  refine ⟨hγs, by simp [hsym], fun u ↦ ?_⟩
  have hsU : s ∈ U := (hsrcU hs).1
  -- The composite `g ∘ e` is `q ↦ b q.1 q.2.1` near `(s, 0)`; compare their derivatives.
  have he' : HasFDerivAt e ((fderiv 𝕜 γ s).coprod (A s)) (s, 0) := by
    rw [he]
    exact TauCeti.hasFDerivAt_normalExtension_zero
      ((hγ.differentiableOn hn0).differentiableAt (hU.mem_nhds hsU)).hasFDerivAt
      (hA.continuousOn.continuousAt (hU.mem_nhds hsU))
  have hgd : DifferentiableAt 𝕜 (fun p ↦ b (e.symm p).1 (e.symm p).2.1) (e (s, 0)) :=
    hes ▸ (hg.differentiableOn hn0).differentiableAt (e.open_target.mem_nhds hγs)
  have hg' := hgd.hasFDerivAt.comp (s, (0 : F × W)) he'
  have hb' := ((hb.differentiableOn hn0).differentiableAt (hU.mem_nhds hsU)).hasFDerivAt
  have hG := (hb'.comp (s, (0 : F × W)) hasFDerivAt_fst).clm_apply
    ((ContinuousLinearMap.fst 𝕜 F W).comp (ContinuousLinearMap.snd 𝕜 F (F × W))).hasFDerivAt
  have hcongr : (fun q : F × F × W ↦ b q.1 q.2.1) =ᶠ[𝓝 (s, 0)]
      (fun p ↦ b (e.symm p).1 (e.symm p).2.1) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hs] with q hq
    simp [e.left_inv hq]
  have := congrArg (fun L ↦ L (0, u, 0)) ((hG.congr_of_eventuallyEq hcongr.symm).unique hg')
  simpa [hes, hA_def] using this.symm

end
