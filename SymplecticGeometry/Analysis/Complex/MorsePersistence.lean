/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Calculus.Morse.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.RealPart
import SymplecticGeometry.Analysis.Complex.CauchyEstimate
import TauCeti.Analysis.Calculus.Morse.Persistence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Persistence of nondegenerate critical points of the real part of a holomorphic function

Let `F` be holomorphic on an open set `W` of a finite-dimensional complex normed space, and `K ⊆ W`
compact, such that every critical point of `Re ∘ F` in `K` is nondegenerate. Then every `G`
holomorphic on `W` that is uniformly close to `F` on a fixed compact set `L ⊆ W`
again has only nondegenerate critical points of `Re ∘ G` in `K` (in the namespace `TauCeti`,
`HasNondegenerateCriticalPointsOn.exists_isCompact_forall_hasNondegenerateCriticalPointsOn_re`).

Only a `C⁰` bound is asked of `G - F`. Cauchy's estimates on a compact set
(`IsCompact.exists_norm_fderiv_le_mul`, `IsCompact.exists_norm_fderiv_fderiv_le_mul`) turn it into
bounds on the first and second complex derivatives of `G - F` on `K`. These bound the first and
second real derivatives of `Re ∘ G - Re ∘ F` (`DifferentiableAt.norm_fderiv_re_sub_fderiv_re_le`,
`ContDiffAt.norm_fderiv_fderiv_re_sub_fderiv_fderiv_re_le`), and Tau Ceti's persistence theorem
under `C²`-small changes,
`TauCeti.HasNondegenerateCriticalPointsOn.exists_pos_forall_hasNondegenerateCriticalPointsOn`,
concludes.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 1.
* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §2.
-/

public section

open Metric Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ}

namespace TauCeti.HasNondegenerateCriticalPointsOn

/-- **Nondegenerate critical points of the real part persist under `C⁰`-small holomorphic
changes.** Let `F` be holomorphic on an open set `W` of a finite-dimensional complex normed space,
and `K ⊆ W` compact, such that every critical point of `z ↦ Re (F z)` in `K` is nondegenerate.
Then there are a compact `L ⊆ W` and `δ > 0` such that for every `G` holomorphic on `W` with
`‖G z - F z‖ < δ` on `L`, every critical point of `z ↦ Re (G z)` in `K` is nondegenerate. -/
theorem exists_isCompact_forall_hasNondegenerateCriticalPointsOn_re [FiniteDimensional ℂ E]
    {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (hF : DifferentiableOn ℂ F W)
    (hM : HasNondegenerateCriticalPointsOn (fun z ↦ (F z).re) K) :
    ∃ L, IsCompact L ∧ L ⊆ W ∧ ∃ δ > 0, ∀ G : E → ℂ, DifferentiableOn ℂ G W →
      (∀ z ∈ L, ‖G z - F z‖ < δ) → HasNondegenerateCriticalPointsOn (fun z ↦ (G z).re) K := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  -- `K ⊆ thickening r K ⊆ cthickening r K ⊆ W`; the `C⁰` bound is asked on `cthickening r K`.
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  have hUW : thickening r K ⊆ W := (thickening_subset_cthickening r K).trans hrW
  have hKU : K ⊆ thickening r K := self_subset_thickening hr K
  obtain ⟨C₁, hC₁, h₁⟩ := hK.exists_norm_fderiv_le_mul (F := ℂ) isOpen_thickening hKU
  obtain ⟨C₂, hC₂, h₂⟩ := hK.exists_norm_fderiv_fderiv_le_mul (F := ℂ) isOpen_thickening hKU
  -- Tau Ceti's tolerance for `C²`-small changes of `Re ∘ F` on `K`.
  have hFc' : ContDiffOn ℂ 2 F W := hF.contDiffOn_of_finiteDimensional hW
  have hFc : ContDiffOn ℝ 2 (fun z ↦ (F z).re) W :=
    Complex.reCLM.contDiff.comp_contDiffOn (hFc'.restrict_scalars ℝ)
  obtain ⟨δ₀, hδ₀, hpert⟩ := hM.exists_pos_forall_hasNondegenerateCriticalPointsOn hK
    ((hFc.continuousOn_fderiv_of_isOpen hW one_le_two).mono hKW)
    (((hFc.fderiv_of_isOpen hW (by norm_num)).continuousOn_fderiv_of_isOpen hW le_rfl).mono hKW)
  set ε := δ₀ / (C₁ + C₂ + 1)
  have hε : 0 < ε := div_pos hδ₀ (by positivity)
  have hCε {C : ℝ} (hC : C ≤ C₁ + C₂) : C * ε ≤ δ₀ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨cthickening r K, hK.cthickening, hrW, ε, hε, fun G hG hGF ↦ ?_⟩
  have hGF' : DifferentiableOn ℂ (G - F) (thickening r K) := (hG.sub hF).mono hUW
  have hbd : ∀ z ∈ thickening r K, ‖(G - F) z‖ ≤ ε :=
    fun z hz ↦ (hGF z (thickening_subset_cthickening r K hz)).le
  have hGc : ContDiffOn ℂ 2 G W := hG.contDiffOn_of_finiteDimensional hW
  -- Near a point of `W`, the derivative of `G - F` is `G' - F'`.
  have hsub : ∀ y ∈ W, fderiv ℂ (G - F) y = fderiv ℂ G y - fderiv ℂ F y := fun y hy ↦
    fderiv_sub (hG.differentiableAt (hW.mem_nhds hy)) (hF.differentiableAt (hW.mem_nhds hy))
  refine hpert (fun z ↦ (G z).re) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · exact Complex.reCLM.contDiff.contDiffAt.comp y
      ((hGc.contDiffAt (hW.mem_nhds (hKW hy))).restrict_scalars ℝ)
  · have hyW : W ∈ 𝓝 y := hW.mem_nhds (hKW hy)
    refine ((hG.differentiableAt hyW).norm_fderiv_re_sub_fderiv_re_le
      (hF.differentiableAt hyW)).trans ?_
    rw [← hsub y (hKW hy)]
    exact (h₁ _ ε hGF' hbd y hy).trans (hCε (by linarith))
  · have hyW : W ∈ 𝓝 y := hW.mem_nhds (hKW hy)
    have hd {H : E → ℂ} (hH : ContDiffOn ℂ 2 H W) : DifferentiableAt ℂ (fderiv ℂ H) y :=
      ((hH.fderiv_of_isOpen (m := 1) hW one_add_one_eq_two.le).differentiableOn
        one_ne_zero).differentiableAt hyW
    refine ((hGc.contDiffAt hyW).norm_fderiv_fderiv_re_sub_fderiv_fderiv_re_le
      (hFc'.contDiffAt hyW)).trans ?_
    have hev : fderiv ℂ (G - F) =ᶠ[𝓝 y] fderiv ℂ G - fderiv ℂ F :=
      eventually_of_mem hyW hsub
    rw [← fderiv_sub (hd hGc) (hd hFc'), ← hev.fderiv_eq]
    exact (h₂ _ ε hGF' hbd y hy).trans (hCε (by linarith))

end TauCeti.HasNondegenerateCriticalPointsOn

end
