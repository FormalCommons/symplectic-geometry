/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.LinearMap
public import SymplecticGeometry.Topology.FiberBundle.Pullback

/-!
# Scalar multiplication descends to associated bundles

Let `P` be a principal `G`-bundle and `F` a model fibre that is a normed space over a field `𝕜'`
which is a normed algebra over a nontrivially normed field `𝕜`, with an action of `G` commuting
with both scalar actions. Multiplication by `c : 𝕜'` is a `𝕜`-linear map of `F` that commutes
with `G`, so Tau Ceti's `TauCeti.AssociatedBundle.continuousLinearMap` descends it to the fibres
of `AssociatedBundle G P F`. This file shows that the descended map is multiplication by `c` on
the fibres. Tau Ceti's
`Geometry/Manifold/VectorBundle/Associated/CovariantDerivative/HermitianLine.lean` proves the
case of the model fibre `ℂ` and `c = i` inside a proof; the statement here is its general form.

## Main results

* `TauCeti.AssociatedBundle.continuousLinearMap_lsmul_apply`: the map descended from
  `ContinuousLinearMap.lsmul 𝕜 𝕜' c` is `v ↦ c • v`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter I, §5
  (associated bundles).
-/

public section

noncomputable section

open Bundle

namespace TauCeti.AssociatedBundle

variable {B G F 𝕜 𝕜' : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F] [IsScalarTower 𝕜 𝕜' F]
  [DistribMulAction G F] [SMulCommClass G 𝕜' F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F]

/-- **Scalar multiplication descends**: multiplication by `c : 𝕜'`, a `𝕜`-linear map of the model
fibre that commutes with the action of `G`, descends
(`TauCeti.AssociatedBundle.continuousLinearMap`) to multiplication by `c` on the fibres of
`AssociatedBundle G P F`. -/
@[simp]
theorem continuousLinearMap_lsmul_apply (c : 𝕜')
    (hc : ∀ (g : G) (w : F), ContinuousLinearMap.lsmul 𝕜 𝕜' c (g • w) =
      g • ContinuousLinearMap.lsmul 𝕜 𝕜' c w) {b : B} (v : AssociatedBundle G P F b) :
    continuousLinearMap (P := P) (ContinuousLinearMap.lsmul 𝕜 𝕜' c) hc b v = c • v := by
  obtain ⟨p, v, rfl⟩ := exists_mk v
  rw [continuousLinearMap_mk, ContinuousLinearMap.lsmul_apply, mk_smul_scalar]

end TauCeti.AssociatedBundle

end
