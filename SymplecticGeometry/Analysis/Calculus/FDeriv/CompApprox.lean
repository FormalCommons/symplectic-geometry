/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.Compactness.Normed

/-!
# Composition with a `C¹` map preserves `C¹` closeness on a compact set

Let `h` be `C¹` on an open set `W`, and `a` a map that is differentiable at the points of a
compact set `C`, maps `C` into `W`, and has derivative bounded on `C`. Then every map `T` close
enough to `a` in value and derivative at a point `x` of `C` maps `x` into `W`, and `h ∘ T` is
then as close as we want to `h ∘ a` in value and derivative at `x`
(`ContDiffOn.exists_pos_norm_comp_sub_comp_lt`). The proof uses the uniform continuity of `h`
and of its derivative near the compact set `a '' C`, in the form of Tau Ceti's
`IsCompact.exists_pos_forall_norm_sub_le`.
-/

public section

open Set Metric Function

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Let `h` be `C¹` on an open set `W`, `C` a compact set, and `a` a map differentiable at the
points of `C`, with `a '' C ⊆ W` and `‖fderiv 𝕜 a x‖ ≤ B` on `C`. For every `ε > 0` there is
`η > 0` such that, for every `T` differentiable at a point `x` of `C` and within `η` of `a` at `x`
in value and derivative, `T x` lies in `W`, and `h ∘ T` is within `ε` of `h ∘ a` at `x` in value
and derivative. -/
theorem ContDiffOn.exists_pos_norm_comp_sub_comp_lt {h : F → G} {W : Set F}
    (hh : ContDiffOn 𝕜 1 h W) (hW : IsOpen W) {a : E → F} {C : Set E} (hC : IsCompact C)
    (hda : ∀ x ∈ C, DifferentiableAt 𝕜 a x) {B : ℝ} (hDa : ∀ x ∈ C, ‖fderiv 𝕜 a x‖ ≤ B)
    (haW : MapsTo a C W) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ T : E → F, ∀ x ∈ C, DifferentiableAt 𝕜 T x → ‖T x - a x‖ < η →
      ‖fderiv 𝕜 T x - fderiv 𝕜 a x‖ < η →
        T x ∈ W ∧ ‖h (T x) - h (a x)‖ < ε ∧ ‖fderiv 𝕜 (h ∘ T) x - fderiv 𝕜 (h ∘ a) x‖ < ε := by
  have hac : ContinuousOn a C := fun x hx ↦ (hda x hx).continuousAt.continuousWithinAt
  have haC : a '' C ⊆ W := image_subset_iff.2 haW
  have hhc : ContinuousOn (fderiv 𝕜 h) W := hh.continuousOn_fderiv_of_isOpen hW le_rfl
  have hdh (y) (hy : y ∈ W) : DifferentiableAt 𝕜 h y :=
    (hh.differentiableOn one_ne_zero y hy).differentiableAt (hW.mem_nhds hy)
  obtain ⟨r, hr, hrW⟩ := (hC.image_of_continuousOn hac).exists_thickening_subset_open hW haC
  obtain ⟨δ₁, hδ₁, hδ₁h⟩ := hC.exists_pos_forall_norm_sub_le hac (Φ := fun q ↦ h q.2)
    (fun p hp ↦ ContinuousAt.comp (g := h) (f := Prod.snd) (x := (p, a p))
      (hh.continuousOn.continuousAt (hW.mem_nhds (haW hp))) continuousAt_snd)
    (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂h⟩ := hC.exists_pos_forall_norm_sub_le hac
    (Φ := fun q ↦ fderiv 𝕜 h q.2)
    (fun p hp ↦ ContinuousAt.comp (g := fderiv 𝕜 h) (f := Prod.snd) (x := (p, a p))
      (hhc.continuousAt (hW.mem_nhds (haW hp))) continuousAt_snd)
    (show 0 < ε / (4 * (|B| + 1)) by positivity)
  obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn (f := fun x ↦ fderiv 𝕜 h (a x))
    (hhc.comp hac haW)
  set η := min (min δ₁ δ₂) (min r (min 1 (ε / (4 * (|A| + 1)))))
  refine ⟨η, by positivity, fun T x hx hT hTx hDTx ↦ ?_⟩
  simp only [η, lt_min_iff] at hTx hDTx
  obtain ⟨⟨hd1, hd2⟩, hdr, -, -⟩ := hTx
  obtain ⟨-, -, hDT1, hDT2⟩ := hDTx
  replace hDT2 := hDT2.le
  have hTxW : T x ∈ W := hrW <| mem_thickening_iff.2 ⟨a x, mem_image_of_mem a hx, by
    rwa [dist_eq_norm]⟩
  refine ⟨hTxW, (hδ₁h x hx _ hd1.le).trans_lt (half_lt_self hε), ?_⟩
  rw [fderiv_comp x (hdh _ hTxW) hT, fderiv_comp x (hdh _ (haW hx)) (hda x hx)]
  have hsplit : fderiv 𝕜 h (T x) ∘L fderiv 𝕜 T x - fderiv 𝕜 h (a x) ∘L fderiv 𝕜 a x =
      (fderiv 𝕜 h (T x) - fderiv 𝕜 h (a x)) ∘L fderiv 𝕜 T x +
        fderiv 𝕜 h (a x) ∘L (fderiv 𝕜 T x - fderiv 𝕜 a x) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  have hDT : ‖fderiv 𝕜 T x‖ ≤ |B| + 1 := by
    linarith [norm_le_insert' (fderiv 𝕜 T x) (fderiv 𝕜 a x), hDa x hx, le_abs_self B]
  have h1 := hδ₂h x hx _ hd2.le
  have h2 : ‖fderiv 𝕜 h (a x)‖ ≤ |A| := (hA x hx).trans (le_abs_self A)
  have h3 : |A| * (ε / (4 * (|A| + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg A]
  have h4 : ε / (4 * (|B| + 1)) * (|B| + 1) = ε / 4 := by field_simp
  rw [hsplit]
  calc _ ≤ ‖fderiv 𝕜 h (T x) - fderiv 𝕜 h (a x)‖ * ‖fderiv 𝕜 T x‖ +
        ‖fderiv 𝕜 h (a x)‖ * ‖fderiv 𝕜 T x - fderiv 𝕜 a x‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ ε / (4 * (|B| + 1)) * (|B| + 1) + |A| * (ε / (4 * (|A| + 1))) := by gcongr
    _ < ε := by linarith

end
