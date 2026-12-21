/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Chart coordinates of a parametrized section over a set of parameters

Let `σ q x ∈ V x` be a section of a vector bundle `V` over `M` that depends on a parameter `q` in a
normed space `Q`. Read along the chart at `α` and in the trivialization of `V` at `α`, it becomes a
map `(q, y) ↦ σ q ((extChartAt I α).symm y)` between vector spaces. If the section is jointly
`C^n` on `U × M`, within that set, for a set `U ⊆ Q` of parameters, this map is `C^n` on
`U × (extChartAt I α).target`
(`TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod_of_contMDiffOn`).

Tau Ceti's `TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod` asks the section to
be `C^n` at every point of `U × M`, which for a set `U` that is not open is more than its
regularity within `U × M`. The proof here adapts Tau Ceti's to regularity within the set: it reads
the section in the trivialization by `Bundle.Trivialization.contMDiffWithinAt_iff` and composes
with the inverse chart, which maps `U × (extChartAt I α).target` into `U × M`.
-/

public section

open Bundle Set
open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 Q F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : WithTop ℕ∞} [IsManifold I n M]
  [ContMDiffVectorBundle n F V I]

/-- **The chart coordinates of a section that is `C^n` over a set of parameters are `C^n`.** The
coordinates, in the trivialization at `α`, of a section `(q, x) ↦ σ q x` of a vector bundle `V`
over `M` depending on a point `q` of a normed space `Q`, read along the chart at `α`, are `C^n` on
`U × (extChartAt I α).target` when the section is jointly `C^n` on `U × M` and the chart target
lies over the base set of the trivialization. The set `U` need not be open. -/
theorem contDiffOn_trivializationAt_extChartAt_symm_prod_of_contMDiffOn {U : Set Q}
    {σ : Q → (x : M) → V x} {α : M}
    (hbase : ∀ w ∈ (extChartAt I α).target,
      (extChartAt I α).symm w ∈ (trivializationAt F V α).baseSet)
    (hσ : ContMDiffOn (𝓘(𝕜, Q).prod I) (I.prod 𝓘(𝕜, F)) n
      (fun p : Q × M ↦ TotalSpace.mk' F p.2 (σ p.1 p.2)) (U ×ˢ univ)) :
    ContDiffOn 𝕜 n (fun p : Q × E ↦ (trivializationAt F V α
        ⟨(extChartAt I α).symm p.2, σ p.1 ((extChartAt I α).symm p.2)⟩).2)
      (U ×ˢ (extChartAt I α).target) := by
  rintro ⟨q, y⟩ ⟨hq, hy⟩
  -- The coordinates of the section in the trivialization at `α` are `C^n` within `U × M` at
  -- `(q, x)`, for the point `x` with chart coordinate `y`.
  have hcoord := ((Bundle.Trivialization.contMDiffWithinAt_iff (e := trivializationAt F V α)
    (f := fun p : Q × M ↦ TotalSpace.mk' F p.2 (σ p.1 p.2))
    ((trivializationAt F V α).mem_source.2 (hbase y hy))).1
    (hσ (q, (extChartAt I α).symm y) ⟨hq, mem_univ _⟩)).2
  -- The map `(q, y) ↦ (q, x)` into `Q × M` is `C^n` over the chart target.
  have hψ : ContMDiffWithinAt 𝓘(𝕜, Q × E) (𝓘(𝕜, Q).prod I) n
      (fun p : Q × E ↦ (p.1, (extChartAt I α).symm p.2)) (U ×ˢ (extChartAt I α).target) (q, y) :=
    (contDiff_fst.contMDiff _).contMDiffWithinAt.prodMk
      (((contMDiffOn_extChartAt_symm (I := I) (n := n) α _ hy).comp (q, y)
        (contDiff_snd.contMDiff _).contMDiffWithinAt fun _ hp ↦ hp.2))
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1
    (hcoord.comp (q, y) hψ fun _ (hp : _ ∈ U ×ˢ _) ↦ mk_mem_prod hp.1 (mem_univ _)) :)

end TauCeti.Manifold

end
