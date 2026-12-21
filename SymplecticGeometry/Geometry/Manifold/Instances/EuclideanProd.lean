/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.EuclideanProd

/-!
# Differentials of the projections for Euclidean charts on products

Tau Ceti's `TauCeti.prodEuclideanChartedSpace` charts a product `M × N` of spaces charted on
`𝕜ⁿ` and `𝕜ᵐ` on the single Euclidean space `𝕜ⁿ⁺ᵐ`. This file gives the differentials
of the projections for these charts, from Mathlib's facts about the product charts through Tau
Ceti's diffeomorphism `TauCeti.prodEuclideanDiffeomorph`, whose underlying map is the identity:

* `TauCeti.mfderiv_fst_prodEuclideanChartedSpace_apply`,
  `TauCeti.mfderiv_snd_prodEuclideanChartedSpace_apply`: the differentials of the projections are
  the components of the differential of `TauCeti.prodEuclideanDiffeomorph`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]
  {r : WithTop ℕ∞}

/-- For the charts `TauCeti.prodEuclideanChartedSpace`, the differential of the first projection
`M × N → M` at `x` is the first component of the differential of the identity
`TauCeti.prodEuclideanDiffeomorph` into Mathlib's product charts. -/
theorem mfderiv_fst_prodEuclideanChartedSpace_apply (hr : r ≠ 0) (x : M × N) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ∀ v : TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) x,
      mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))
          (Prod.fst : M × N → M) x v =
        (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
          (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)))
          (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r) x v).1 := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  intro v
  set Φ := prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r
  have h := (hasMFDerivAt_fst (Φ x)).comp x (Φ.contMDiff.mdifferentiableAt hr).hasMFDerivAt
  rw [show Prod.fst ∘ Φ = Prod.fst by simp [Φ]] at h
  rw [h.mfderiv]
  -- `TangentSpace (_.prod _) _` is the product of the tangent spaces of the factors only by
  -- unfolding, so the projection of `hasMFDerivAt_fst` is matched with `.1` by `rfl`
  rfl

/-- For the charts `TauCeti.prodEuclideanChartedSpace`, the differential of the second projection
`M × N → N` at `x` is the second component of the differential of the identity
`TauCeti.prodEuclideanDiffeomorph` into Mathlib's product charts. -/
theorem mfderiv_snd_prodEuclideanChartedSpace_apply (hr : r ≠ 0) (x : M × N) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ∀ v : TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) x,
      mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))
          (Prod.snd : M × N → N) x v =
        (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
          (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)))
          (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r) x v).2 := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  intro v
  set Φ := prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r
  have h := (hasMFDerivAt_snd (Φ x)).comp x (Φ.contMDiff.mdifferentiableAt hr).hasMFDerivAt
  rw [show Prod.snd ∘ Φ = Prod.snd by simp [Φ]] at h
  rw [h.mfderiv]
  -- as in `mfderiv_fst_prodEuclideanChartedSpace_apply`
  rfl

end TauCeti

end
