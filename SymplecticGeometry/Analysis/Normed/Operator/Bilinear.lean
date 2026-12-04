/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Module
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Continuous bilinear maps

* `ContinuousLinearMap.nonneg_of_forall_notMem_nonneg`: a continuous bilinear form `B` on a real
  normed space with `B v v ≥ 0` for every `v` outside a proper subspace has `B u u ≥ 0` for
  every `u`, since the complement of a proper subspace is dense.
* `ContinuousLinearMap.apply_mk_apply_mk_eq_smul_add_smul_add_smul`: a continuous bilinear map
  `B` on `𝕜 × 𝕜` with `B (0, 1) (1, 0) = B (1, 0) (0, 1)` is determined by its values
  `B (1, 0) (1, 0)`, `B (1, 0) (0, 1)` and `B (0, 1) (0, 1)`; it is Tau Ceti's
  `ContinuousLinearMap.apply_mk_eq_smul_add_smul` applied in both arguments.
* `ContinuousOn.clm_bilinearComp`: the pullback `(v, w) ↦ B x (L₁ x v) (L₂ x w)` of a family of
  continuous bilinear maps along two families of continuous linear maps, all continuous on a set
  of parameters in any topological space, is continuous on it. It is the continuous analogue of
  Tau Ceti's `ContDiffOn.clm_bilinearComp`, with the same proof. `Continuous.clm_bilinearComp`
  is its form for families continuous everywhere, deduced as Tau Ceti's `Continuous.bilinearComp`
  is.
-/

public section

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `L` be a proper subspace of a real normed space. If a continuous bilinear form `B`
satisfies `B v v ≥ 0` for every `v ∉ L`, then `B u u ≥ 0` for every `u`. -/
theorem nonneg_of_forall_notMem_nonneg {L : Submodule ℝ E} (hL : L ≠ ⊤)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (h : ∀ v ∉ L, 0 ≤ B v v) (u : E) : 0 ≤ B u u := by
  -- The complement of a proper subspace is dense, and `B u u ≥ 0` is a closed condition.
  have hdense : Dense (L : Set E)ᶜ :=
    interior_eq_empty_iff_dense_compl.1
      (Set.not_nonempty_iff_eq_empty.1 fun hi ↦ hL (L.eq_top_of_nonempty_interior' hi))
  have hclosed : IsClosed {u : E | 0 ≤ B u u} :=
    isClosed_le continuous_const (B.continuous.clm_apply continuous_id)
  exact hclosed.closure_subset_iff.2 (fun v hv ↦ h v hv) (hdense.closure_eq ▸ Set.mem_univ u)

section Prod

variable {𝕜 G : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A continuous bilinear map `B` on `𝕜 × 𝕜` that takes the same value on `((0, 1), (1, 0))` as on
`((1, 0), (0, 1))`, such as a second derivative, is given by its values on pairs of coordinate
vectors: `B (a, b) (a', b') = a a' B₁₁ + (a b' + b a') B₁₂ + b b' B₂₂`, where
`B₁₁ = B (1, 0) (1, 0)`, `B₁₂ = B (1, 0) (0, 1)` and `B₂₂ = B (0, 1) (0, 1)`. -/
theorem apply_mk_apply_mk_eq_smul_add_smul_add_smul {B : 𝕜 × 𝕜 →L[𝕜] 𝕜 × 𝕜 →L[𝕜] G}
    (hB : B (0, 1) (1, 0) = B (1, 0) (0, 1)) (a b a' b' : 𝕜) :
    B (a, b) (a', b') = (a * a') • B (1, 0) (1, 0) + (a * b' + b * a') • B (1, 0) (0, 1) +
      (b * b') • B (0, 1) (0, 1) := by
  rw [B.apply_mk_eq_smul_add_smul, add_apply, smul_apply, smul_apply,
    (B (1, 0)).apply_mk_eq_smul_add_smul, (B (0, 1)).apply_mk_eq_smul_add_smul, hB]
  module

end Prod

end ContinuousLinearMap

section BilinearComp

variable {𝕜 X E₁ E₂ F₁ F₂ G : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The pullback `(v, w) ↦ B x (L₁ x v) (L₂ x w)` of a family of continuous bilinear maps along
two families of continuous linear maps is continuous on a set where all three families are. -/
theorem ContinuousOn.clm_bilinearComp {s : Set X} {B : X → F₁ →L[𝕜] F₂ →L[𝕜] G}
    {L₁ : X → E₁ →L[𝕜] F₁} {L₂ : X → E₂ →L[𝕜] F₂} (hB : ContinuousOn B s)
    (hL₁ : ContinuousOn L₁ s) (hL₂ : ContinuousOn L₂ s) :
    ContinuousOn (fun x ↦ (B x).bilinearComp (L₁ x) (L₂ x)) s := by
  refine (((ContinuousLinearMap.compL 𝕜 E₂ F₂ G).flip.continuous.comp_continuousOn hL₂).clm_comp
    (hB.clm_comp hL₁)).congr fun x _ ↦ ?_
  ext u v
  simp

/-- The pullback `(v, w) ↦ B x (L₁ x v) (L₂ x w)` of a continuous family of continuous bilinear
maps along two continuous families of continuous linear maps is continuous. -/
theorem Continuous.clm_bilinearComp {B : X → F₁ →L[𝕜] F₂ →L[𝕜] G} {L₁ : X → E₁ →L[𝕜] F₁}
    {L₂ : X → E₂ →L[𝕜] F₂} (hB : Continuous B) (hL₁ : Continuous L₁) (hL₂ : Continuous L₂) :
    Continuous fun x ↦ (B x).bilinearComp (L₁ x) (L₂ x) :=
  continuousOn_univ.mp (hB.continuousOn.clm_bilinearComp hL₁.continuousOn hL₂.continuousOn)

end BilinearComp

end
