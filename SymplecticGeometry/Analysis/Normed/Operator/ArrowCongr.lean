/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.Spectrum

/-!
# The norm of conjugation by continuous linear equivalences

For continuous linear equivalences `e₁ : E ≃L[𝕜] F` and `e₂ : E' ≃L[𝕜] F'`, Mathlib's
`ContinuousLinearEquiv.arrowCongr e₁ e₂` sends `X : E →L[𝕜] E'` to `e₂ ∘ X ∘ e₁⁻¹`. This file
bounds its operator norm, and the operator norm of each of its values.

It also shows that conjugating a field of endomorphisms `J : E → (E →L[𝕜] E)` by equivalences
close to the identity, and evaluating it at points close to a compact set `K`, stays inside a
given set that is a neighbourhood of each point of the graph of `J` over `K`, with a margin that
is uniform on `K`. The inverse of an equivalence `A` with `‖A - 1‖ ≤ 1 / 2` has norm at most `2`
by Tau Ceti's `ContinuousLinearMap.norm_inverse_one_sub_le`, which needs no completeness of `E`;
the uniformity over `K` comes from Mathlib's `IsCompact.eventually_forall_of_forall_eventually`.

## Main results

* `ContinuousLinearEquiv.norm_arrowCongr_apply_le`: the operator norm of `e₂ ∘ X ∘ e₁⁻¹` is at
  most `‖e₂‖ * ‖X‖ * ‖e₁⁻¹‖`.
* `ContinuousLinearEquiv.norm_arrowCongr_le`: the operator norm of `e₁.arrowCongr e₂` is at most
  `‖e₂‖ * ‖e₁⁻¹‖`.
* `IsCompact.exists_pos_forall_symm_comp_comp_mem`: the uniform margin for `A⁻¹ ∘ J z ∘ A`.
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 E F E' F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- The conjugate `e₂ ∘ X ∘ e₁⁻¹` of a continuous linear map `X` has operator norm at most
`‖e₂‖ * ‖X‖ * ‖e₁⁻¹‖`. -/
theorem norm_arrowCongr_apply_le (e₁ : E ≃L[𝕜] F) (e₂ : E' ≃L[𝕜] F') (X : E →L[𝕜] E') :
    ‖e₁.arrowCongr e₂ X‖ ≤ ‖(e₂ : E' →L[𝕜] F')‖ * ‖X‖ * ‖(e₁.symm : F →L[𝕜] E)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [arrowCongr_apply]
  calc ‖e₂ (X (e₁.symm w))‖ ≤ ‖(e₂ : E' →L[𝕜] F')‖ * (‖X‖ * (‖(e₁.symm : F →L[𝕜] E)‖ * ‖w‖)) :=
        (e₂ : E' →L[𝕜] F').le_opNorm_of_le
          (X.le_opNorm_of_le ((e₁.symm : F →L[𝕜] E).le_opNorm w))
    _ = ‖(e₂ : E' →L[𝕜] F')‖ * ‖X‖ * ‖(e₁.symm : F →L[𝕜] E)‖ * ‖w‖ := by ring

/-- The conjugate `e₂ ∘ X ∘ e₁⁻¹` of a continuous linear map `X` has operator norm at most
`‖e₂‖₊ * ‖X‖₊ * ‖e₁⁻¹‖₊`. -/
theorem nnnorm_arrowCongr_apply_le (e₁ : E ≃L[𝕜] F) (e₂ : E' ≃L[𝕜] F') (X : E →L[𝕜] E') :
    ‖e₁.arrowCongr e₂ X‖₊ ≤ ‖(e₂ : E' →L[𝕜] F')‖₊ * ‖X‖₊ * ‖(e₁.symm : F →L[𝕜] E)‖₊ :=
  norm_arrowCongr_apply_le e₁ e₂ X

/-- The map `X ↦ e₂ ∘ X ∘ e₁⁻¹` between spaces of continuous linear maps has operator norm at most
`‖e₂‖ * ‖e₁⁻¹‖`. -/
theorem norm_arrowCongr_le (e₁ : E ≃L[𝕜] F) (e₂ : E' ≃L[𝕜] F') :
    ‖((e₁.arrowCongr e₂ : (E →L[𝕜] E') ≃L[𝕜] (F →L[𝕜] F')) : (E →L[𝕜] E') →L[𝕜] (F →L[𝕜] F'))‖ ≤
      ‖(e₂ : E' →L[𝕜] F')‖ * ‖(e₁.symm : F →L[𝕜] E)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe]
  exact (norm_arrowCongr_apply_le e₁ e₂ X).trans_eq (by ring)

end ContinuousLinearEquiv

open Filter Topology in
/-- **A uniform margin for conjugation near the identity.** Let `K` be a compact set in a normed
space `E`, `J : E → (E →L[𝕜] E)` continuous at every point of `K`, and `T` a set of pairs that
is a neighbourhood of `(y, J y)` for every `y ∈ K`. Then there is `η > 0` such that
`(y, A⁻¹ ∘ J z ∘ A)` lies in `T` for every `y ∈ K`, every `z` with `‖z - y‖ ≤ η` and every
equivalence `A` with `‖A - 1‖ ≤ η`. -/
theorem IsCompact.exists_pos_forall_symm_comp_comp_mem {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {K : Set E} (hK : IsCompact K)
    {J : E → E →L[𝕜] E} (hJ : ∀ y ∈ K, ContinuousAt J y) {T : Set (E × (E →L[𝕜] E))}
    (hT : ∀ y ∈ K, T ∈ 𝓝 (y, J y)) :
    ∃ η > 0, ∀ y ∈ K, ∀ z, ‖z - y‖ ≤ η → ∀ A : E ≃L[𝕜] E,
      ‖(A : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ ≤ η →
        (y, (A.symm : E →L[𝕜] E) ∘L J z ∘L (A : E →L[𝕜] E)) ∈ T := by
  set I := ContinuousLinearMap.id 𝕜 E
  -- A parameter `(w, B, C)` near `(0, 1, 1)` stands for the point `y + w` and the maps `B`, `C`.
  have hP : ∀ y ∈ K, ∀ᶠ q : (E × (E →L[𝕜] E) × (E →L[𝕜] E)) × E in 𝓝 ((0, I, I), y),
      (q.2, q.1.2.2 ∘L J (q.2 + q.1.1) ∘L q.1.2.1) ∈ T := by
    intro y hy
    have hJy : ContinuousAt (fun q : (E × (E →L[𝕜] E) × (E →L[𝕜] E)) × E ↦ J (q.2 + q.1.1))
        ((0, I, I), y) :=
      (hJ y hy).comp_of_eq (continuousAt_snd.add continuousAt_fst.fst) (add_zero y)
    have hc := continuousAt_snd.prodMk (continuousAt_fst.snd.snd.clm_comp
      (hJy.clm_comp continuousAt_fst.snd.fst))
    refine hc.eventually ?_
    simpa [I] using hT y hy
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := ((0 : E), I, I))
      (P := fun p y ↦ (y, p.2.2 ∘L J (y + p.1) ∘L p.2.1) ∈ T) hP)
  refine ⟨min (ε / 3) (1 / 2), by positivity, fun y hy z hz A hA ↦ ?_⟩
  have hη₁ := min_le_left (ε / 3) (1 / 2)
  have hη₂ := min_le_right (ε / 3) (1 / 2)
  have hsymm : ‖(A.symm : E →L[𝕜] E)‖ ≤ 2 := by
    have h := ContinuousLinearMap.norm_inverse_one_sub_le (A := 1 - (A : E →L[𝕜] E))
      (q := min (ε / 3) (1 / 2)) (by rw [norm_sub_rev, ContinuousLinearMap.one_def]; exact hA)
      (by linarith)
    rw [sub_sub_cancel, ContinuousLinearMap.inverse_equiv] at h
    exact h.trans (by rw [inv_le_comm₀ (by linarith) two_pos]; linarith)
  have hsymm' : ‖(A.symm : E →L[𝕜] E) - I‖ < ε := by
    have hrw : (A.symm : E →L[𝕜] E) - I = -((A.symm : E →L[𝕜] E) ∘L ((A : E →L[𝕜] E) - I)) := by
      ext x
      simp [I]
    rw [hrw, norm_neg]
    calc _ ≤ ‖(A.symm : E →L[𝕜] E)‖ * ‖(A : E →L[𝕜] E) - I‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * min (ε / 3) (1 / 2) := mul_le_mul hsymm hA (norm_nonneg _) zero_le_two
      _ < ε := by linarith
  have hdist : dist (z - y, (A : E →L[𝕜] E), (A.symm : E →L[𝕜] E)) (0, I, I) < ε := by
    simp only [Prod.dist_eq, max_lt_iff]
    simp only [dist_eq_norm, sub_zero]
    exact ⟨by linarith, by linarith, hsymm'⟩
  simpa using hball hdist y hy

end
