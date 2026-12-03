/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Analysis.Calculus.ContDiff.Seeley.Extension
import TauCeti.Analysis.Calculus.ContDiff.Even
import TauCeti.Analysis.Calculus.Deriv.Parity

/-!
# Smooth even and odd functions of one real variable

Whitney's theorem: a smooth even function `f : ℝ → ℝ` is `g (t ^ 2)` for a smooth `g`, and a
smooth odd one is `t * g (t ^ 2)`. Hence `v ↦ f ‖v‖` is smooth on a real inner product space
for every smooth even `f`.

Tau Ceti proves Whitney's theorem in finite order: an even function of class `C^{2k}` is
`E (x ^ 2)` with `E` of class `C^k` (`Function.Even.exists_contDiff_apply_sq_eq`), and an odd
function of class `C^{k + 1}` is `x • D x` with `D` even of class `C^k`
(`Function.Odd.exists_contDiff_eq_smul`). On `[0, ∞)` the function `E` is `s ↦ e (√s)` for
every `k`, so for a smooth even `f` the function `s ↦ f (√s)` is smooth on `[0, ∞)`, and Seeley's
extension (`SymplecticGeometry.contDiff_seeleyExtend`) gives a smooth function on `ℝ` that
agrees with it there.

## Main results

* `Function.Even.contDiffOn_comp_sqrt`: for a smooth even `f`, `s ↦ f (√s)` is smooth on
  `[0, ∞)`.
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

/-- For a smooth even `f : ℝ → ℝ`, the function `s ↦ f (√s)` is smooth on `[0, ∞)`. -/
theorem Even.contDiffOn_comp_sqrt {f : ℝ → ℝ} (hf : f.Even) (hc : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (fun s ↦ f √s) (Ici 0) := by
  refine contDiffOn_infty.2 fun n ↦ ?_
  obtain ⟨E, hE, hEf⟩ :=
    hf.exists_contDiff_apply_sq_eq (k := n) (hc.of_le (WithTop.coe_le_coe.2 le_top))
  exact hE.contDiffOn.congr fun s hs ↦ by rw [← hEf, Real.sq_sqrt hs]

/-- **Whitney's theorem.** A smooth even function `f : ℝ → ℝ` is `g (t ^ 2)` for a smooth
function `g : ℝ → ℝ`. -/
theorem Even.exists_contDiff_comp_sq {f : ℝ → ℝ} (hf : f.Even)
    (hc : ContDiff ℝ ∞ f) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t, f t = g (t ^ 2) := by
  refine ⟨_, SymplecticGeometry.contDiff_seeleyExtend (hf.contDiffOn_comp_sqrt hc),
    fun t ↦ ?_⟩
  rw [SymplecticGeometry.seeleyExtend_of_nonneg _ (sq_nonneg t), Real.sqrt_sq_eq_abs]
  rcases abs_choice t with h | h <;> simp [h, hf t]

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
