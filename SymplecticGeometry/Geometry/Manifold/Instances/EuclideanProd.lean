/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd

/-!
# Projections and pairs for Euclidean charts on products

Tau Ceti's `TauCeti.prodEuclideanChartedSpace` charts a product `M × N` of spaces charted on
`𝕜ⁿ` and `𝕜ᵐ` on the single Euclidean space `𝕜ⁿ⁺ᵐ`. This file gives the basic smooth maps for
these charts, from Mathlib's facts about the product charts through Tau Ceti's diffeomorphism
`TauCeti.prodEuclideanDiffeomorph`, whose underlying map is the identity:

* `TauCeti.contMDiff_fst_prodEuclideanChartedSpace` and
  `TauCeti.contMDiff_snd_prodEuclideanChartedSpace`: the two projections are `C^r`;
* `TauCeti.contMDiff_prodMk_prodEuclideanChartedSpace`: a pair `x ↦ (f x, g x)` of `C^r` maps is
  `C^r`;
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

/-- For the charts `TauCeti.prodEuclideanChartedSpace`, the first projection `M × N → M` is
`C^r`. -/
theorem contMDiff_fst_prodEuclideanChartedSpace :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r
      (Prod.fst : M × N → M) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  simpa using contMDiff_fst.comp
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).contMDiff

/-- For the charts `TauCeti.prodEuclideanChartedSpace`, the second projection `M × N → N` is
`C^r`. -/
theorem contMDiff_snd_prodEuclideanChartedSpace :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r
      (Prod.snd : M × N → N) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  simpa using contMDiff_snd.comp
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).contMDiff

/-- For the charts `TauCeti.prodEuclideanChartedSpace` on `M × N`, a pair `x ↦ (f x, g x)` of
`C^r` maps `f : X → M` and `g : X → N` is `C^r`. -/
theorem contMDiff_prodMk_prodEuclideanChartedSpace {E H X : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → M} {g : X → N}
    (hf : ContMDiff I 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r f)
    (hg : ContMDiff I 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r g) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff I 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (fun x ↦ (f x, g x)) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  simpa using
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).symm.contMDiff.comp
      (hf.prodMk hg)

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
