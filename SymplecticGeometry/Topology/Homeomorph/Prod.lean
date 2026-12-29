/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Topology.Constructions.SumProd
import SymplecticGeometry.Logic.Equiv.Prod

/-!
# Homeomorphisms of a product given fibre by fibre

A homeomorphism `Φ` of `X × F` of the form `Φ q = (q.1, g q)`, such as
`Φ (p, v) = (p, χ p v)` for a family `χ` of maps of `F`, has an inverse that preserves the first
coordinate (`Homeomorph.fst_symm_apply_of_apply_eq_prodMk`). This is
`Equiv.fst_symm_apply_of_forall_fst_apply` for `Φ`, with the inverse written as the
homeomorphism `Φ.symm` rather than as `Φ.toEquiv.symm`, so that it can be passed where a
hypothesis on `Φ.symm` is expected.

The file also gives the interchange `((x, y), z) ↦ ((x, z), y)` of the last two factors of a
product of three spaces as a homeomorphism (`Homeomorph.prodRightComm`), which commutes with
diagonal actions on the factors (`Homeomorph.prodRightComm_smul`,
`Homeomorph.prodRightComm_toContinuousMap_smul`).
-/

public section

namespace Homeomorph

/-- A homeomorphism of `X × F` of the form `q ↦ (q.1, g q)` has an inverse that preserves the
first coordinate. -/
theorem fst_symm_apply_of_apply_eq_prodMk {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    {Φ : X × F ≃ₜ X × F} {g : X × F → F} (hg : ∀ q, Φ q = (q.1, g q)) (q : X × F) :
    (Φ.symm q).1 = q.1 := by
  rw [← coe_symm_toEquiv]
  exact Equiv.fst_symm_apply_of_forall_fst_apply (by simp [hg]) q

variable (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The interchange `((x, y), z) ↦ ((x, z), y)` of the last two factors of a product of three
spaces, as a homeomorphism. -/
def prodRightComm : (X × Y) × Z ≃ₜ (X × Z) × Y where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem prodRightComm_apply (p : (X × Y) × Z) :
    prodRightComm X Y Z p = ((p.1.1, p.2), p.1.2) :=
  (rfl)

/-- The inverse of `prodRightComm X Y Z` is `prodRightComm X Z Y`. -/
@[simp]
theorem prodRightComm_symm : (prodRightComm X Y Z).symm = prodRightComm X Z Y :=
  (rfl)

variable {X Y Z} in
/-- The interchange `prodRightComm X Y Z` commutes with the diagonal actions of `G` on the two
products, given actions of `G` on `X`, `Y` and `Z`. -/
theorem prodRightComm_smul {G : Type*} [SMul G X] [SMul G Y] [SMul G Z] (c : G)
    (p : (X × Y) × Z) : prodRightComm X Y Z (c • p) = c • prodRightComm X Y Z p :=
  (rfl)

variable {X Y Z} in
/-- `prodRightComm_smul` for the continuous map underlying `prodRightComm X Y Z`, the form in
which an equivariant continuous map is asked for. -/
theorem prodRightComm_toContinuousMap_smul {G : Type*} [SMul G X] [SMul G Y] [SMul G Z] (c : G)
    (p : (X × Y) × Z) :
    (prodRightComm X Y Z).toContinuousMap (c • p) = c • (prodRightComm X Y Z).toContinuousMap p :=
  prodRightComm_smul c p

end Homeomorph

end
