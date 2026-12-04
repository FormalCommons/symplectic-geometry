/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import SymplecticGeometry.Analysis.Complex.TaylorExtension

import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Local inverses composed with truncated Taylor extensions

For a finite type `ι'`, write a point `z` of `EuclideanSpace ℂ ι'` as `x + i y`, with `x` and
`y` in `EuclideanSpace ℝ ι'` the two components of Tau Ceti's
`TauCeti.complexEuclideanEquivRealProd ι' z`, and call `z` real when `y = 0`. This file builds
from the truncated Taylor extensions of `SymplecticGeometry.Analysis.Complex.TaylorExtension`
the local changes of coordinates that make a smooth map almost holomorphic along the real
points. The vanishing-order results that compare such maps are in
`SymplecticGeometry.Analysis.Complex.Wirtinger.VanishingOnReal`.

## Main results

* `SymplecticGeometry.exists_localInverse_comp_taylorExtension`: for `h : ℂⁿ → W` smooth near a
  real point `z₀` with invertible real derivative there, and `1 ≤ N`, there is a map `G`, smooth
  near `z₀`, that fixes the real points, has derivative the identity at the real points where the
  derivative of `h` is complex linear, and makes `h ∘ G` a truncated Taylor extension
  `taylorExtension N f` near `z₀`, with bounds `C * ‖y‖ ^ N` on `∂̄ (h ∘ G)` and
  `C * ‖y‖ ^ (N - 1)` on its derivative.
  It is `h⁻¹ ∘ taylorExtension N f`, for the local inverse `h⁻¹` that Tau Ceti's
  `TauCeti.ContDiffOn.exists_openPartialHomeomorph` gives, smooth on its target, and `f` a
  globally smooth map that agrees with `y ↦ h (y + i 0)` near the real part of `z₀`; the
  derivative at the real points comes from
  `SymplecticGeometry.fderiv_comp_eq_id_of_eventuallyEq_id`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]:
  the proof of Proposition 5.55 builds its charts from such extensions.
-/

public section

namespace SymplecticGeometry

open TauCeti Topology
open scoped ContDiff

variable {ι' : Type*} [Fintype ι'] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

open Metric Set in
/-- Let `h : ℂⁿ → W` be smooth on an open set `S`, with an invertible real derivative at a real
point `z₀ ∈ S`, and let `1 ≤ N`. Then there are an open neighbourhood `U ⊆ S` of `z₀`, a map
`G : ℂⁿ → ℂⁿ`, smooth on `U` with `G '' U ⊆ S`, a smooth map `f : ℝⁿ → W` and a constant `C`
such that:
* `G` fixes the real points of `U`;
* `G` has derivative the identity at each real point `z ∈ U` where the derivative of `h`
  commutes with multiplication by `i`;
* `h ∘ G` is the truncated Taylor extension `taylorExtension N f` on `U`, where `f` agrees
  with `y ↦ h (y + i 0)` on the real parts of the points of `U`;
* on `U`, writing `z = x + i y`, the conjugate Wirtinger derivative of `h ∘ G` has norm at most
  `C * ‖y‖ ^ N`, and its derivative, taken in the bundled form
  `w ↦ complexAntilinearPartL (fderiv ℝ (h ∘ G) w)`, has norm at most `C * ‖y‖ ^ (N - 1)`. -/
theorem exists_localInverse_comp_taylorExtension {N : ℕ} (hN : 1 ≤ N)
    {h : EuclideanSpace ℂ ι' → W} {S : Set (EuclideanSpace ℂ ι')} (hS : IsOpen S)
    (hh : ContDiffOn ℝ ∞ h S) {z₀ : EuclideanSpace ℂ ι'} (hz₀S : z₀ ∈ S)
    (hz₀ : (complexEuclideanEquivRealProd ι' z₀).2 = 0) (hinv : (fderiv ℝ h z₀).IsInvertible) :
    ∃ U, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ S ∧
    ∃ (G : EuclideanSpace ℂ ι' → EuclideanSpace ℂ ι') (f : EuclideanSpace ℝ ι' → W) (C : ℝ),
      ContDiffOn ℝ ∞ G U ∧ G '' U ⊆ S ∧
      (∀ z ∈ U, (complexEuclideanEquivRealProd ι' z).2 = 0 → G z = z) ∧
      (∀ z ∈ U, (complexEuclideanEquivRealProd ι' z).2 = 0 →
        (∀ v, fderiv ℝ h z (Complex.I • v) = Complex.I • fderiv ℝ h z v) →
        fderiv ℝ G z = ContinuousLinearMap.id ℝ _) ∧
      (∀ z ∈ U, ‖conjWirtingerDeriv (h ∘ G) z‖ ≤
        C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N) ∧
      (∀ z ∈ U, ‖fderiv ℝ (fun w ↦ ContinuousLinearMap.complexAntilinearPartL
          (fderiv ℝ (h ∘ G) w)) z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ (N - 1)) ∧
      ContDiff ℝ ∞ f ∧ (∀ z ∈ U, h (G z) = taylorExtension N f z) ∧
      ∀ z ∈ U, f (complexEuclideanEquivRealProd ι' z).1 =
        h ((complexEuclideanEquivRealProd ι').symm
          ((complexEuclideanEquivRealProd ι' z).1, 0)) := by
  set e := complexEuclideanEquivRealProd ι'
  have hre : ∀ z, (e z).2 = 0 → e.symm ((e z).1, 0) = z := fun _ ↦
    complexEuclideanEquivRealProd_symm_fst_zero_of_snd_eq_zero
  have hhS : ∀ z ∈ S, ContDiffAt ℝ ∞ h z := fun z hz ↦ hh.contDiffAt (hS.mem_nhds hz)
  -- `P`: the local homeomorphism of the inverse function theorem, `P.symm` the local inverse.
  obtain ⟨A, hA⟩ := hinv
  obtain ⟨P, hP, hz₀P, hPS, hPc⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hh hS hz₀S (by simp) hA
  have hPsymm : ∀ a ∈ P.target, ContDiffAt ℝ ∞ P.symm a := fun a ha ↦
    hPc.contDiffAt (P.open_target.mem_nhds ha)
  -- `f`: a smooth map on `ℝⁿ` that agrees with `y ↦ h (y + i 0)` on `ball (e z₀).1 δ`.
  have hofR : Continuous fun y : EuclideanSpace ℝ ι' ↦ e.symm (y, 0) := by fun_prop
  obtain ⟨f, δ, C, hδ, hf, hfh, hC⟩ :=
    exists_contDiff_eqOn_ball_norm_conjWirtingerDeriv_taylorExtension_le (N := N)
      (g := fun y ↦ h (e.symm (y, 0)))
      (hS.preimage hofR) (hh.comp (e.symm.contDiff.comp (contDiff_prodMk_left _)).contDiffOn
        fun _ hy ↦ hy) (show e.symm ((e z₀).1, 0) ∈ S by rwa [hre _ hz₀])
  set T := taylorExtension N f
  have hT : ContDiff ℝ ∞ T := contDiff_infty_taylorExtension hf
  -- At the real points of `U`, `T` agrees with `h`.
  have hreal : ∀ z, (e z).1 ∈ ball (e z₀).1 δ → (e z).2 = 0 → T z = h z := fun z hz hz0 ↦ by
    rw [← hre _ hz0]
    simp only [T]
    rw [taylorExtension_ofReal, hfh hz]
  set U := {z | (e z).1 ∈ ball (e z₀).1 δ} ∩ {z | ‖(e z).2‖ < 1} ∩ P.source ∩ T ⁻¹' P.target
  have hU : IsOpen U :=
    (((isOpen_ball.preimage (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)).inter
      P.open_source).inter (P.open_target.preimage hT.continuous)
  have hz₀U : z₀ ∈ U := by
    refine ⟨⟨⟨mem_ball_self hδ, by simp [hz₀]⟩, hz₀P⟩, ?_⟩
    rw [mem_preimage, hreal z₀ (mem_ball_self hδ) hz₀, ← hP]
    exact P.map_source hz₀P
  set G := fun z ↦ P.symm (T z)
  have hGT : ∀ z ∈ U, h (G z) = T z := fun z hz ↦ hP ▸ P.right_inv hz.2
  have hev : ∀ z ∈ U, h ∘ G =ᶠ[𝓝 z] T := fun z hz ↦ by
    filter_upwards [hU.mem_nhds hz] with w hw using hGT w hw
  refine ⟨U, hU, hz₀U, fun z hz ↦ hPS hz.1.2, G, f, C,
    fun z hz ↦ ((hPsymm _ hz.2).comp z hT.contDiffAt).contDiffWithinAt, ?_, ?_, ?_, ?_, ?_, hf,
    hGT, fun z hz ↦ hfh hz.1.1.1⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hPS (P.map_target hz.2)
  · intro z hz hz0
    simp only [G, hreal z hz.1.1.1 hz0, ← hP]
    exact P.left_inv hz.1.2
  · -- The derivative of `T` at `z` is that of `h`, and `P.symm` inverts `h` near `z`.
    intro z hz hz0 hI
    have hhz : DifferentiableAt ℝ h z := (hhS z (hPS hz.1.2)).differentiableAt (by simp)
    have hTz : fderiv ℝ T z = fderiv ℝ h z := by
      rw [← hre _ hz0] at hhz hI ⊢
      refine fderiv_taylorExtension_comp_ofReal hN (hf.of_le (mod_cast le_top)) ?_ hhz hI
      filter_upwards [isOpen_ball.mem_nhds hz.1.1.1] with y hy using hfh hy
    have hPd : DifferentiableAt ℝ P.symm (h z) :=
      (hPsymm _ (hreal z hz.1.1.1 hz0 ▸ hz.2)).differentiableAt (by simp)
    exact fderiv_comp_eq_id_of_eventuallyEq_id hPd hhz (hT.differentiable (by simp) z)
      (hreal z hz.1.1.1 hz0) hTz (hP ▸ P.eventually_left_inverse hz.1.2)
  · intro z hz
    rw [(hev z hz).conjWirtingerDeriv_eq]
    exact (hC z hz.1.1.1).1
  · intro z hz
    have : (fun w ↦ ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ (h ∘ G) w)) =ᶠ[𝓝 z]
        fun w ↦ ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ T w) := by
      filter_upwards [(hev z hz).fderiv (𝕜 := ℝ)] with w hw
      rw [hw]
    rw [this.fderiv_eq]
    exact (hC z hz.1.1.1).2 hz.1.1.2.le

end SymplecticGeometry

end
