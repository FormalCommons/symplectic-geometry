/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Continuity of a partial derivative within a set, with a parameter in a manifold

Let `F : V → N → F'` be a function of a point `z` of a normed space `V` and a point of a manifold
`N`, that is `Cⁿ` with `1 ≤ n` on `S ×ˢ K` for a set `S ⊆ V` of unique differentiability and any
set `K ⊆ N`. Then the partial derivative within `S` in the first variable,
`(z, y) ↦ fderivWithin 𝕜 (F · y) S z`, is continuous on `S ×ˢ K`
(`ContMDiffOn.continuousOn_fderivWithin_fst`). This is the case `m = 0`
of Mathlib's `ContMDiffWithinAt.mfderivWithin`, applied to `(q, z) ↦ F z q.2` along
`Prod.fst`, where between normed spaces the manifold derivative is `fderivWithin`. The proof
adapts Tau Ceti's `ContMDiffAt.fderiv_right`, the same argument for `fderiv` and
`ContMDiffAt.mfderiv`, to a derivative within a set. Tau Ceti's
`ContMDiffOn.continuousOn_derivWithin_fst` is the case `V = 𝕜 = F' = ℝ`, read through
`derivWithin`, and has the same proof.
-/

public section

open Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- If `F : V → N → F'` is `Cⁿ` with `1 ≤ n` on `S ×ˢ K`, for a set `S` of unique
differentiability and any set `K`, then its derivative within `S` in the first variable,
`(z, y) ↦ fderivWithin 𝕜 (F · y) S z`, is continuous on `S ×ˢ K`. -/
theorem ContMDiffOn.continuousOn_fderivWithin_fst {S : Set V} (hS : UniqueDiffOn 𝕜 S)
    {K : Set N} {F : V → N → F'} {n : WithTop ℕ∞}
    (hF : ContMDiffOn (𝓘(𝕜, V).prod I) 𝓘(𝕜, F') n (Function.uncurry F) (S ×ˢ K))
    (hn : 1 ≤ n) :
    ContinuousOn (fun p : V × N ↦ fderivWithin 𝕜 (fun z ↦ F z p.2) S p.1) (S ×ˢ K) := by
  intro p hp
  have hf : ContMDiffWithinAt ((𝓘(𝕜, V).prod I).prod 𝓘(𝕜, V)) 𝓘(𝕜, F') n
      (Function.uncurry fun (q : V × N) (z : V) ↦ F z q.2) ((S ×ˢ K) ×ˢ S) (p, p.1) :=
    hF.comp (f := fun q : (V × N) × V ↦ (q.2, q.1.2))
      (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)).contMDiffOn
      (fun q (hq : q ∈ (S ×ˢ K) ×ˢ S) ↦ ⟨hq.2, hq.1.2⟩) _ ⟨hp, hp.1⟩
  have h := ContMDiffWithinAt.mfderivWithin (m := 0) hf contMDiffWithinAt_fst hp
    (fun q hq ↦ hq.1) (by simpa using hn) hS.uniqueMDiffOn
  -- `mfderivWithin` uses the normed-space instances on tangent fibres, whereas the model-space
  -- lemma uses those on `V` and `F'`. `erw` unfolds these fibre instances; `rw` cannot match them.
  erw [inTangentCoordinates_model_space (I := 𝓘(𝕜, V)) (I' := 𝓘(𝕜, F'))] at h
  -- Mathlib identifies the tangent spaces of a normed space with the space itself by
  -- definitional equality: the identifications `NormedSpace.fromTangentSpace` in
  -- `mfderivWithin_eq_fderivWithin` are identities, which `exact` unfolds.
  refine h.continuousWithinAt.congr (fun _ _ ↦ ?_) ?_ <;>
    exact (mfderivWithin_eq_fderivWithin (f := fun z ↦ F z _) (s := S)).symm
