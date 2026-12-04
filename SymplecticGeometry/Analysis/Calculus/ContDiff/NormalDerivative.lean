/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.NormalExtension.Chart

/-!
# Prescribing a normal derivative along a parametrized submanifold

Let `γ : F → E` be a smooth map of finite-dimensional real spaces, and `N s : F →L[ℝ] E` a smooth
family of linear maps such that `(u, v) ↦ Dγ x₀ u + N x₀ v` is injective: the vectors `N x₀ v`
are transverse to the image of `γ` at `x₀`. Then any smooth family `b s` of linear forms on `F`
is the derivative along `N s` of a single smooth function `g` near `γ x₀` that vanishes on the
image of `γ`: `g (γ s) = 0` and `Dg (γ s) (N s u) = b s u` for `s` near `x₀`
(`ContDiffOn.exists_contDiffOn_eq_zero_and_fderiv_eq`).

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
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A function with a prescribed derivative normal to a parametrized submanifold.** Let
`γ : F → E`, a family of linear maps `N : F → F →L[ℝ] E` and a family of linear forms
`b : F → F →L[ℝ] ℝ` be smooth on an open set `U ∋ x₀`, with `(u, v) ↦ Dγ x₀ u + N x₀ v`
injective. Then there are an open set `V` and a function `g`, smooth on `V`, such that for `s`
near `x₀` the point `γ s` lies in `V`, `g (γ s) = 0`, and `Dg (γ s) (N s u) = b s u` for all
`u`. -/
theorem ContDiffOn.exists_contDiffOn_eq_zero_and_fderiv_eq {γ : F → E} {N : F → F →L[ℝ] E}
    {b : F → F →L[ℝ] ℝ} {U : Set F} {x₀ : F} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hγ : ContDiffOn ℝ ∞ γ U) (hN : ContDiffOn ℝ ∞ N U) (hb : ContDiffOn ℝ ∞ b U)
    (hinj : Injective ((fderiv ℝ γ x₀).coprod (N x₀))) :
    ∃ V : Set E, IsOpen V ∧ ∃ g : E → ℝ, ContDiffOn ℝ ∞ g V ∧
      ∀ᶠ s in 𝓝 x₀, γ s ∈ V ∧ g (γ s) = 0 ∧ ∀ u, fderiv ℝ g (γ s) (N s u) = b s u := by
  set D₀ := (fderiv ℝ γ x₀).coprod (N x₀)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range D₀.toLinearMap)
  set A : F → F × W →L[ℝ] E := fun s ↦ (N s).coprod W.subtypeL with hA_def
  have hA : ContDiffOn ℝ ∞ A U := contDiffOn_clm_apply.2 fun p ↦ by
    simpa [hA_def] using (hN.clm_apply contDiffOn_const).add contDiffOn_const
  have hframe : ((fderiv ℝ γ x₀).coprod (A x₀)).IsInvertible := by
    have hD (u : F) (v : F) (w : W) :
        (fderiv ℝ γ x₀).coprod (A x₀) (u, v, w) = D₀ (u, v) + w := by
      simp [hA_def, D₀, add_assoc]
    refine ⟨ContinuousLinearEquiv.ofBijective ((fderiv ℝ γ x₀).coprod (A x₀))
      (LinearMap.ker_eq_bot.2 ?_)
      (LinearMap.range_eq_top.2 ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    · rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ h
      simp only [ContinuousLinearMap.coe_coe, hD] at h
      have hw : ((w : E) - w') ∈ LinearMap.range D₀.toLinearMap ⊓ W := by
        refine ⟨⟨(u', v') - (u, v), ?_⟩, sub_mem w.prop w'.prop⟩
        simp only [ContinuousLinearMap.coe_coe, map_sub]
        rw [sub_eq_sub_iff_add_eq_add, ← h, add_comm]
      rw [hW.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hw
      have hww : w = w' := Subtype.ext hw
      subst hww
      have := hinj (add_right_cancel h)
      simp_all
    · intro y
      obtain ⟨r, hr, w, hw, rfl⟩ :=
        Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top (x := y))
      obtain ⟨⟨u, v⟩, rfl⟩ := hr
      exact ⟨(u, v, ⟨w, hw⟩), hD u v ⟨w, hw⟩⟩
  obtain ⟨e, he, hsrc, hsrcU, -, -, hesymm⟩ :=
    TauCeti.exists_normalExtensionChart (ℓ := ∞) hU isOpen_univ hx₀ (by simp) hγ hA
      (mapsTo_univ _ _) hframe
  have hmaps : MapsTo (fun p ↦ (e.symm p).1) e.target U := fun p hp ↦
    (hsrcU (e.map_target hp)).1
  have hg : ContDiffOn ℝ ∞ (fun p ↦ b (e.symm p).1 (e.symm p).2.1) e.target :=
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
  have he' : HasFDerivAt e ((fderiv ℝ γ s).coprod (A s)) (s, 0) := by
    rw [he]
    exact TauCeti.hasFDerivAt_normalExtension_zero
      ((hγ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hsU)).hasFDerivAt
      (hA.continuousOn.continuousAt (hU.mem_nhds hsU))
  have hgd : DifferentiableAt ℝ (fun p ↦ b (e.symm p).1 (e.symm p).2.1) (e (s, 0)) :=
    hes ▸ (hg.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds hγs)
  have hg' := hgd.hasFDerivAt.comp (s, (0 : F × W)) he'
  have hb' := ((hb.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hsU)).hasFDerivAt
  have hG := (hb'.comp (s, (0 : F × W)) hasFDerivAt_fst).clm_apply
    ((ContinuousLinearMap.fst ℝ F W).comp (ContinuousLinearMap.snd ℝ F (F × W))).hasFDerivAt
  have hcongr : (fun q : F × F × W ↦ b q.1 q.2.1) =ᶠ[𝓝 (s, 0)]
      (fun p ↦ b (e.symm p).1 (e.symm p).2.1) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hs] with q hq
    simp [e.left_inv hq]
  have := congrArg (fun L ↦ L (0, u, 0)) ((hG.congr_of_eventuallyEq hcongr.symm).unique hg')
  simpa [hes, hA_def] using this.symm

end
