/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Calculus.Bilinear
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
* `ContinuousLinearMap.compL_flip_apply`: the flip of `ContinuousLinearMap.compL` at `g`, applied
  to `f`, is `f ∘L g`.
* `Filter.Tendsto.clm_comp`: composition of continuous linear maps respects limits along any
  filter; it is the `Tendsto` form of Mathlib's `ContinuousAt.clm_comp`.
* `ContinuousOn.clm_bilinearComp`: the pullback `(v, w) ↦ B x (L₁ x v) (L₂ x w)` of a family of
  continuous bilinear maps along two families of continuous linear maps, all continuous on a set
  of parameters in any topological space, is continuous on it. `Continuous.clm_bilinearComp` is
  its form for families continuous everywhere. Tau Ceti has the joint continuity of
  `(B, L₁, L₂) ↦ B.bilinearComp L₁ L₂` (`ContinuousLinearMap.continuous_bilinearComp`) and the
  form at a point (`ContinuousAt.clm_bilinearComp`); both forms here are deduced from the former.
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

section CompL

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- The flip of `ContinuousLinearMap.compL` at `g`, applied to `f`, is the composite `f ∘L g`. -/
theorem compL_flip_apply (g : E →L[𝕜] F) (f : F →L[𝕜] G) :
    (compL 𝕜 E F G).flip g f = f.comp g := by
  simp

end CompL

end ContinuousLinearMap

section CompTendsto

open Filter Topology

variable {α 𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] {l : Filter α}

/-- If `g a → g₀` and `f a → f₀` along a filter, then `g a ∘L f a → g₀ ∘L f₀` along it. -/
theorem Filter.Tendsto.clm_comp {g : α → F →L[𝕜] G} {f : α → E →L[𝕜] F} {g₀ : F →L[𝕜] G}
    {f₀ : E →L[𝕜] F} (hg : Tendsto g l (𝓝 g₀)) (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun a ↦ g a ∘L f a) l (𝓝 (g₀ ∘L f₀)) :=
  ((ContinuousLinearMap.compL 𝕜 E F G).continuous₂.tendsto _).comp (hg.prodMk_nhds hf)

end CompTendsto

section BilinearComp

variable {𝕜 X E₁ E₂ F₁ F₂ G : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The pullback `(v, w) ↦ B x (L₁ x v) (L₂ x w)` of a family of continuous bilinear maps along
two families of continuous linear maps is continuous on a set where all three families are. -/
theorem ContinuousOn.clm_bilinearComp {s : Set X} {B : X → F₁ →L[𝕜] F₂ →L[𝕜] G}
    {L₁ : X → E₁ →L[𝕜] F₁} {L₂ : X → E₂ →L[𝕜] F₂} (hB : ContinuousOn B s)
    (hL₁ : ContinuousOn L₁ s) (hL₂ : ContinuousOn L₂ s) :
    ContinuousOn (fun x ↦ (B x).bilinearComp (L₁ x) (L₂ x)) s :=
  ContinuousLinearMap.continuous_bilinearComp.comp_continuousOn
    (f := fun x ↦ (B x, L₁ x, L₂ x)) (hB.prodMk (hL₁.prodMk hL₂))

/-- The pullback `(v, w) ↦ B x (L₁ x v) (L₂ x w)` of a continuous family of continuous bilinear
maps along two continuous families of continuous linear maps is continuous. -/
theorem Continuous.clm_bilinearComp {B : X → F₁ →L[𝕜] F₂ →L[𝕜] G} {L₁ : X → E₁ →L[𝕜] F₁}
    {L₂ : X → E₂ →L[𝕜] F₂} (hB : Continuous B) (hL₁ : Continuous L₁) (hL₂ : Continuous L₂) :
    Continuous fun x ↦ (B x).bilinearComp (L₁ x) (L₂ x) :=
  ContinuousLinearMap.continuous_bilinearComp.comp (f := fun x ↦ (B x, L₁ x, L₂ x))
    (hB.prodMk (hL₁.prodMk hL₂))

end BilinearComp

end
