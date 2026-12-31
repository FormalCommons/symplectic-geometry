/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike

/-!
# Stratifications along an order isomorphism of the poset

Let `σ : X → S` be a stratification (`TauCeti.IsStratification`, Pardon, Definition 6.1.1) and
`e : S ≃o S'` an order isomorphism. Then `e ∘ σ` is a stratification by `S'`, since its closed
strata `(e ∘ σ)⁻¹(Iic s')` are the closed strata `σ⁻¹(Iic (e⁻¹ s'))` of `σ`
(`TauCeti.IsStratification.orderIso_comp`). Its open-boundary strata are likewise those of `σ`, so
if `σ` is cell-like on `U` for the dimensions `dim` (`TauCeti.IsCellLikeOn`, Pardon,
Definition 6.1.2), then `e ∘ σ` is cell-like on `U` for every `dim'` with `dim' ∘ e = dim`
(`TauCeti.IsCellLikeOn.orderIso_comp`, `TauCeti.IsCellLike.orderIso_comp`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 6.1.1
  and 6.1.2.
-/

public section

open Set

namespace TauCeti

variable {X S S' : Type*} [TopologicalSpace X] [Preorder S] [Preorder S'] {σ : X → S}

/-- A stratification composed with an order isomorphism of the poset is a stratification: the
closed strata of `e ∘ σ` are those of `σ`. -/
theorem IsStratification.orderIso_comp (hσ : IsStratification σ) (e : S ≃o S') :
    IsStratification (e ∘ σ) := isStratification_iff.2 fun s' ↦ by
  rw [preimage_comp, e.preimage_Iic]
  exact isStratification_iff.1 hσ (e.symm s')

/-- A stratification cell-like on `U` for the dimensions `dim`, composed with an order isomorphism
`e` of the poset, is cell-like on `U` for every dimension function `dim'` with `dim' ∘ e = dim`:
the closed and open-boundary strata of `e ∘ σ` are those of `σ`. -/
theorem IsCellLikeOn.orderIso_comp {U : Set X} {dim : S → ℤ} (h : IsCellLikeOn σ U dim)
    (e : S ≃o S') {dim' : S' → ℤ} (hdim : ∀ s, dim' (e s) = dim s) :
    IsCellLikeOn (e ∘ σ) U dim' := isCellLikeOn_iff.2 fun s' ↦ by
  have hs : dim' s' = dim (e.symm s') := by rw [← hdim, e.apply_symm_apply]
  rw [preimage_comp, preimage_comp, e.preimage_Iic, e.preimage_Iio, hs]
  exact isCellLikeOn_iff.1 h (e.symm s')

/-- A cell-like stratification for the dimensions `dim`, composed with an order isomorphism `e` of
the poset, is cell-like for every dimension function `dim'` with `dim' ∘ e = dim`. -/
theorem IsCellLike.orderIso_comp {dim : S → ℤ} (h : IsCellLike σ dim) (e : S ≃o S')
    {dim' : S' → ℤ} (hdim : ∀ s, dim' (e s) = dim s) : IsCellLike (e ∘ σ) dim' :=
  isCellLike_iff.2 ⟨h.isStratification.orderIso_comp e, h.isCellLikeOn_univ.orderIso_comp e hdim⟩

end TauCeti

end
