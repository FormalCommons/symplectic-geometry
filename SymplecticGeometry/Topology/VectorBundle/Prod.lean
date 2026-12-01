/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.FiberBundle.Prod

/-!
# Continuous fibre norms on a fibrewise product

The fibre of the fibrewise product `E₁ ×ᵇ E₂` of two bundles over one base is the product
`E₁ x × E₂ x`, with the sup norm of `Prod`. If both factors have continuous fibre norms
(`TauCeti.ContinuousFiberNorm`), so has the product: its fibre norm is the maximum of the
fibre norms of the two components, and each component depends continuously on a vector of the
product (`FiberBundle.Prod.continuous_totalSpaceFst`, `FiberBundle.Prod.continuous_totalSpaceSnd`).
Tau Ceti gives the class for continuous Riemannian, trivial and pull-back bundles; this file adds
the instance for fibrewise products.

## Main results

* `TauCeti.ContinuousFiberNorm.prod`: the fibrewise product of two bundles with continuous fibre
  norms has a continuous fibre norm.
-/

public section

open Bundle

namespace TauCeti

variable {B : Type*} {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
  {E₁ E₂ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedAddCommGroup (E₂ x)]

/-- The fibrewise product of two bundles with continuous fibre norms, whose fibres carry the sup
norm, has a continuous fibre norm. -/
instance ContinuousFiberNorm.prod [ContinuousFiberNorm F₁ E₁] [ContinuousFiberNorm F₂ E₂] :
    ContinuousFiberNorm (F₁ × F₂) (E₁ ×ᵇ E₂) where
  continuous_norm := by
    simp only [Prod.norm_def]
    exact ((ContinuousFiberNorm.continuous_norm (F := F₁) (E := E₁)).comp
        (FiberBundle.Prod.continuous_totalSpaceFst (F₂ := F₂) (E₂ := E₂))).sup
      ((ContinuousFiberNorm.continuous_norm (F := F₂) (E := E₂)).comp
        (FiberBundle.Prod.continuous_totalSpaceSnd (F₁ := F₁) (E₁ := E₁)))

end TauCeti

end
