/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Continuity of a partial derivative within a set, with parameters in a manifold

Let `F : V → P → M → F'` be a function of a point `z` of a normed space `V`, a parameter in a
normed space `P` and a point of a manifold `M`, that is `C¹` on `(S ×ˢ univ) ×ˢ univ` for a set
`S ⊆ V` of unique differentiability. Then the partial derivative within `S` in the first variable,
`(z, p, y) ↦ fderivWithin 𝕜 (F · p y) S z`, is continuous on `S ×ˢ univ`
(`ContMDiffOn.continuousOn_fderivWithin_fst`). In the extended chart at a point of `M` the function
is `C¹` on a product of sets of unique differentiability, so its derivative within that product is
continuous, and the partial derivative is that derivative composed with the inclusion of `V`.
-/

public section

open Set
open scoped Manifold

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- If `F : V → P → M → F'` is `C¹` on `(S ×ˢ univ) ×ˢ univ`, for a set `S` of unique
differentiability, then its derivative within `S` in the first variable,
`(z, p, y) ↦ fderivWithin 𝕜 (F · p y) S z`, is continuous on `S ×ˢ univ`. -/
theorem _root_.ContMDiffOn.continuousOn_fderivWithin_fst {S : Set V} (hS : UniqueDiffOn 𝕜 S)
    {F : V → P → M → F'}
    (hF : ContMDiffOn (𝓘(𝕜, V × P).prod I) 𝓘(𝕜, F') 1
      (fun q : (V × P) × M ↦ F q.1.1 q.1.2 q.2) ((S ×ˢ univ) ×ˢ univ)) :
    ContinuousOn (fun p : V × P × M ↦ fderivWithin 𝕜 (fun z ↦ F z p.2.1 p.2.2) S p.1)
      (S ×ˢ univ) := by
  rintro ⟨x, t, y⟩ hp
  set e := extChartAt I y
  set U := (S ×ˢ (univ : Set P)) ×ˢ e.target
  -- `F` read in the chart at `y` is `C¹` on `U`.
  set G : (V × P) × E → F' := fun q ↦ F q.1.1 q.1.2 (e.symm q.2)
  have hφ : ContMDiffOn 𝓘(𝕜, (V × P) × E) (𝓘(𝕜, V × P).prod I) 1
      (fun q : (V × P) × E ↦ (q.1, e.symm q.2)) (univ ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm y).comp
      contDiff_snd.contMDiff.contMDiffOn fun q hq ↦ hq.2)
  have hG : ContDiffOn 𝕜 1 G U := contMDiffOn_iff_contDiffOn.mp
    (hF.comp (hφ.mono (prod_mono (subset_univ _) subset_rfl)) fun q hq ↦ ⟨hq.1, mem_univ _⟩)
  have hU : UniqueDiffOn 𝕜 U :=
    (UniqueDiffOn.prod hS uniqueDiffOn_univ).prod (uniqueDiffOn_extChartAt_target y)
  set L : V →L[𝕜] (V × P) × E := ((ContinuousLinearMap.id 𝕜 V).prod 0).prod 0
  -- The derivative of `G` in the first variable is its full derivative composed with `L`.
  have hpartial (q : (V × P) × E) (hq : q ∈ U) :
      fderivWithin 𝕜 (fun z ↦ G ((z, q.1.2), q.2)) S q.1.1 = (fderivWithin 𝕜 G U q).comp L := by
    have hk : HasFDerivWithinAt (fun z : V ↦ ((z, q.1.2), q.2)) L S q.1.1 :=
      ((hasFDerivWithinAt_id _ _).prodMk (hasFDerivWithinAt_const _ _ _)).prodMk
        (hasFDerivWithinAt_const _ _ _)
    have hmaps : MapsTo (fun z : V ↦ ((z, q.1.2), q.2)) S U := fun z hz ↦ ⟨⟨hz, mem_univ _⟩, hq.2⟩
    exact ((hG.differentiableOn one_ne_zero q hq).hasFDerivWithinAt.comp q.1.1 hk
      hmaps).fderivWithin (hS _ hq.1.1)
  have hmem (p : V × P × M) (hp : p ∈ S ×ˢ (univ ×ˢ e.source)) :
      ((p.1, p.2.1), e p.2.2) ∈ U :=
    ⟨⟨hp.1, mem_univ _⟩, e.map_source hp.2.2⟩
  have hcont : ContinuousOn (fun p : V × P × M ↦
      (fderivWithin 𝕜 G U ((p.1, p.2.1), e p.2.2)).comp L) (S ×ˢ (univ ×ˢ e.source)) :=
    ((hG.continuousOn_fderivWithin hU le_rfl).comp
      ((continuous_fst.prodMk continuous_snd.fst).continuousOn.prodMk
        ((continuousOn_extChartAt y).comp continuous_snd.snd.continuousOn
          fun p (hp : p ∈ S ×ˢ (univ ×ˢ e.source)) ↦ hp.2.2))
      hmem).clm_comp continuousOn_const
  have heq (p : V × P × M) (hp : p ∈ S ×ˢ (univ ×ˢ e.source)) :
      fderivWithin 𝕜 (fun z ↦ F z p.2.1 p.2.2) S p.1 =
        (fderivWithin 𝕜 G U ((p.1, p.2.1), e p.2.2)).comp L := by
    rw [← hpartial _ (hmem p hp)]
    simp only [G, e.left_inv hp.2.2]
  have hy : y ∈ e.source := mem_extChartAt_source y
  have hpy : (x, t, y) ∈ S ×ˢ (univ ×ˢ e.source) := ⟨hp.1, mem_univ _, hy⟩
  refine ((hcont _ hpy).congr heq (heq _ hpy)).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨univ ×ˢ (univ ×ˢ e.source),
    isOpen_univ.prod (isOpen_univ.prod (isOpen_extChartAt_source y)), ⟨mem_univ _, mem_univ _, hy⟩,
    fun p hp ↦ ⟨hp.2.1, mem_univ _, hp.1.2.2⟩⟩

end SymplecticGeometry

end
