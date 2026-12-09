/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Monoidal
import SymplecticGeometry.Topology.VectorBundle.FiniteRank.Basic

/-!
# Tensor products of finite-rank cores

Tau Ceti's `TauCeti.FiniteRankBundleCore.tensor A D` is the tensor product of two finite-rank
cores, with coordinates `Fin (A.rank * D.rank) → 𝕜` and with the Kronecker products of the
transitions as transitions. Tau Ceti identifies its fibres with the tensor products of the fibres
(`TauCeti.FiniteRankBundleCore.tensorFiberEquiv`). This file adds the action of the trivializations
on fibres and the tensor products of morphisms between pullbacks.

## Main definitions and results

* `TauCeti.FiniteRankBundleCore.toLinearMap_linearEquivAt_trivializationAt`: in the chart at
  `x₀`, the trivialization acts on the fibre over `x` by the transition `coordChange x x₀ x`;
* `TauCeti.FiniteRankBundleCore.tensorIsoPullback e₁ e₂`: the tensor product of isomorphisms
  between two pullbacks, read through Tau Ceti's `pullback_tensorObj` as an isomorphism between
  the pullbacks of the tensor products;
* `TauCeti.FiniteRankBundleCore.fiberMap_eqToHom_tensorHom_eqToHom`, with its forms
  `fiberMap_tensorIsoPullback_hom` and `fiberMap_tensorIsoPullback_inv` for isomorphisms: the
  tensor product of morphisms between two pullbacks, read through Tau Ceti's `pullback_tensorObj`
  as a morphism between the pullbacks of the tensor products, is the Kronecker product of their
  fibre maps in each fibre.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3 (tensor products and exterior powers of vector bundles).
* M. F. Atiyah, *K-Theory*, Benjamin (1967), §1.2.
-/

public section

open Bundle CategoryTheory Module
open scoped TensorProduct

namespace TauCeti

namespace FiniteRankBundleCore

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]

section Trivialization

/-- In the chart of a finite-rank core at `x₀`, the linear equivalence that the trivialization
gives on the fibre over a point `x` of its domain is the transition `A.core.coordChange x x₀ x`. -/
theorem toLinearMap_linearEquivAt_trivializationAt (A : FiniteRankBundleCore 𝕜 B) {x₀ x : B}
    (hx : x ∈ (trivializationAt (Fin A.rank → 𝕜) A.core.Fiber x₀).baseSet) :
    (Trivialization.linearEquivAt 𝕜 (trivializationAt (Fin A.rank → 𝕜) A.core.Fiber x₀) x
      hx).toLinearMap = (A.core.coordChange x x₀ x).toLinearMap := by
  have h := A.core.trivializationAt_continuousLinearMapAt (R := 𝕜) hx
  rw [A.indexAt_eq, A.indexAt_eq] at h
  rw [← h]
  ext v
  simp [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_def_of_mem _ hx,
    Trivialization.linearEquivAt_apply]

end Trivialization

section Pullback

open MonoidalCategory

variable {X : Type*} [TopologicalSpace X] {A A' D D' : FiniteRankBundleCore 𝕜 B} (p : C(X, B))

/-- Read through `pullback_tensorObj`, the tensor product of morphisms `f` and `g` between
pullbacks along `p` acts on the fibres of the pullbacks of the tensor products by the Kronecker
product of their fibre maps. -/
theorem fiberMap_eqToHom_tensorHom_eqToHom (f : A.pullback p ⟶ A'.pullback p)
    (g : D.pullback p ⟶ D'.pullback p) (x : X) :
    (eqToHom (pullback_tensorObj A D p) ≫ (f ⊗ₘ g) ≫
      eqToHom (pullback_tensorObj A' D' p).symm).fiberMap x =
      (f.fiberMap x).kronecker (g.fiberMap x) := by
  ext v i
  simp only [fiberMap_comp, ContinuousLinearMap.comp_apply, fiberMap_eqToHom,
    Function.comp_apply]
  -- The casts are along `rank_pullback` and `rank_tensorObj`, which hold by `rfl`.
  exact congrFun (DFunLike.congr_fun (fiberMap_tensorHom_monoidal _ _ _) _) _

variable {p} in
/-- The tensor product of isomorphisms `e₁ : A|_p ≅ A'|_p` and `e₂ : D|_p ≅ D'|_p` between
pullbacks along `p`, read through `pullback_tensorObj` as an isomorphism between the pullbacks of
the tensor products, `(A ⊗ D)|_p ≅ (A' ⊗ D')|_p`. -/
def tensorIsoPullback (e₁ : A.pullback p ≅ A'.pullback p) (e₂ : D.pullback p ≅ D'.pullback p) :
    (A ⊗ D).pullback p ≅ (A' ⊗ D').pullback p :=
  eqToIso (pullback_tensorObj A D p) ≪≫ (e₁ ⊗ᵢ e₂) ≪≫ eqToIso (pullback_tensorObj A' D' p).symm

variable (e₁ : A.pullback p ≅ A'.pullback p) (e₂ : D.pullback p ≅ D'.pullback p)

theorem tensorIsoPullback_def :
    tensorIsoPullback e₁ e₂ = eqToIso (pullback_tensorObj A D p) ≪≫ (e₁ ⊗ᵢ e₂) ≪≫
      eqToIso (pullback_tensorObj A' D' p).symm :=
  (rfl)

theorem tensorIsoPullback_hom :
    (tensorIsoPullback e₁ e₂).hom = eqToHom (pullback_tensorObj A D p) ≫ (e₁.hom ⊗ₘ e₂.hom) ≫
      eqToHom (pullback_tensorObj A' D' p).symm := by
  rw [tensorIsoPullback_def, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom,
    tensorIso_hom]

theorem tensorIsoPullback_inv :
    (tensorIsoPullback e₁ e₂).inv = eqToHom (pullback_tensorObj A' D' p) ≫ (e₁.inv ⊗ₘ e₂.inv) ≫
      eqToHom (pullback_tensorObj A D p).symm := by
  rw [tensorIsoPullback_def, Iso.trans_inv, Iso.trans_inv, eqToIso.inv, eqToIso.inv,
    tensorIso_inv, Category.assoc]

/-- The tensor product of isomorphisms `e₁` and `e₂` between pullbacks along `p`, read through
`pullback_tensorObj`, acts on the fibres of the pullbacks of the tensor products by the Kronecker
product of their fibre maps. -/
@[simp]
theorem fiberMap_tensorIsoPullback_hom (x : X) :
    (tensorIsoPullback e₁ e₂).hom.fiberMap x =
      (e₁.hom.fiberMap x).kronecker (e₂.hom.fiberMap x) := by
  rw [tensorIsoPullback_hom]
  exact fiberMap_eqToHom_tensorHom_eqToHom p _ _ x

/-- The inverse of the tensor product of isomorphisms `e₁` and `e₂` between pullbacks along `p`,
read through `pullback_tensorObj`, acts on the fibres of the pullbacks of the tensor products by
the Kronecker product of the fibre maps of `e₁⁻¹` and `e₂⁻¹`. -/
@[simp]
theorem fiberMap_tensorIsoPullback_inv (x : X) :
    (tensorIsoPullback e₁ e₂).inv.fiberMap x =
      (e₁.inv.fiberMap x).kronecker (e₂.inv.fiberMap x) := by
  rw [tensorIsoPullback_inv]
  exact fiberMap_eqToHom_tensorHom_eqToHom p _ _ x

end Pullback

end FiniteRankBundleCore

end TauCeti

end
