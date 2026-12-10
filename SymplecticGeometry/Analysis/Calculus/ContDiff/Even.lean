/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContDiff.Even.Smooth
import TauCeti.Analysis.Calculus.ContDiff.Even
import TauCeti.Analysis.Calculus.Deriv.Parity

/-!
# Smooth even and odd functions of one real variable

Whitney's theorem: a smooth even function `f : ℝ → ℝ` is `g (t ^ 2)` for a smooth `g`, and a
smooth odd one is `t * g (t ^ 2)`. Hence `v ↦ f ‖v‖` is smooth on a real inner product space
for every smooth even `f`.

The even case is Tau Ceti's `ContDiff.exists_contDiff_apply_sq_eq`, Whitney's theorem with a
smooth parameter, read with the parameter held fixed. The odd case follows from it and Tau Ceti's
`Function.Odd.exists_contDiff_eq_smul`, which writes an odd function of class `C^{k + 1}` as
`x • D x` with `D` even of class `C^k`.

## Main results

* `Function.Even.exists_contDiff_comp_sq`: a smooth even `f` is `g (t ^ 2)` with `g` smooth.
* `Function.Odd.exists_contDiff_mul_comp_sq`: a smooth odd `f` is `t * g (t ^ 2)` with `g`
  smooth.
* `Function.Even.contDiff_comp_norm`: for a smooth even `f`, `v ↦ f ‖v‖` is smooth.
* `Function.Even.hasFDerivAt_comp_norm_zero`: for an even `f` differentiable at `0`, `v ↦ f ‖v‖`
  has derivative `0` at `0`.

## References

* H. Whitney, *Differentiable even functions*, Duke Math. J. 10 (1943), 159–160.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace Function

/-- **Whitney's theorem.** A smooth even function `f : ℝ → ℝ` is `g (t ^ 2)` for a smooth
function `g : ℝ → ℝ`. -/
theorem Even.exists_contDiff_comp_sq {f : ℝ → ℝ} (hf : f.Even)
    (hc : ContDiff ℝ ∞ f) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t, f t = g (t ^ 2) := by
  obtain ⟨g, hg, hgf⟩ := ContDiff.exists_contDiff_apply_sq_eq (P := ℝ) (f := f ∘ Prod.snd)
    (hc.comp contDiff_snd) fun _ x ↦ hf x
  exact ⟨fun s ↦ g (0, s), hg.comp (by fun_prop), fun t ↦ (hgf 0 t).symm⟩

/-- **Whitney's theorem**, odd case. A smooth odd function `f : ℝ → ℝ` is `t * g (t ^ 2)` for
a smooth function `g : ℝ → ℝ`. -/
theorem Odd.exists_contDiff_mul_comp_sq {f : ℝ → ℝ} (hf : f.Odd)
    (hc : ContDiff ℝ ∞ f) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t, f t = t * g (t ^ 2) := by
  obtain ⟨k, hkc, hke, hk⟩ := hf.exists_contDiff_eq_smul (k := ⊤) (by simpa using hc)
  obtain ⟨g, hg, hkg⟩ := hke.exists_contDiff_comp_sq hkc
  exact ⟨g, hg, fun t ↦ by rw [hk, hkg, smul_eq_mul]⟩

/-- For a smooth even function `f : ℝ → ℝ`, the function `v ↦ f ‖v‖` is smooth on a real
inner product space. -/
theorem Even.contDiff_comp_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {f : ℝ → ℝ} (hf : f.Even) (hc : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun v : V ↦ f ‖v‖ := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_contDiff_comp_sq hc
  rw [show (fun v : V ↦ f ‖v‖) = g ∘ fun v ↦ ‖v‖ ^ 2 from funext fun v ↦ hfg _]
  exact hg.comp (contDiff_norm_sq ℝ)

/-- For an even function `f : ℝ → ℝ` that is differentiable at `0`, the function `v ↦ f ‖v‖` on a
real normed space has derivative `0` at `0`. -/
theorem Even.hasFDerivAt_comp_norm_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → ℝ} (hf : f.Even) (hd : DifferentiableAt ℝ f 0) :
    HasFDerivAt (fun v : V ↦ f ‖v‖) (0 : V →L[ℝ] ℝ) 0 := by
  -- Evenness gives `f' 0 = 0`, so `f t - f 0 = o(t)`; then compose with the norm.
  have ho := hasDerivAt_iff_isLittleO.1 (hf.deriv_zero ▸ hd.hasDerivAt)
  have ht : Tendsto (fun v : V ↦ ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm (E := V)).tendsto 0
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_norm_right (g' := fun v : V ↦ v) ?_
  simpa [Function.comp_def] using ho.comp_tendsto ht

end Function

end
