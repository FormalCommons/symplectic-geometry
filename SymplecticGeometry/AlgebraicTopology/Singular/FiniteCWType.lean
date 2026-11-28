/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import SymplecticGeometry.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-!
# Integral homology of a space of finite CW type maps onto `ℤ` where rational homology lives

For a space `X` of finite CW type and a degree `q` in which the rational singular homology
`H_q(X; ℚ)` is nonzero, some linear map from the integral singular homology `H_q(X; ℤ)` to `ℤ`
is onto. The integral homology is finitely generated
(`TauCeti.finite_singularHomology_of_finiteCWType`), and it is not a torsion group, since its
torsion is detected by rational homology (`TauCeti.isAddTorsion_singularChains_homology_iff`),
so `Module.exists_surjective_linearMap_of_not_isTorsion` applies.

A compact boundaryless smooth manifold has finite CW type (`TauCeti.FiniteCWType.of_isManifold`),
so the result applies to its homology. The comparison of the scalar action of `ℤ` on an object
of `ModuleCat ℤ` with the canonical one of the abelian group follows the proof of
`TauCeti.isTorsion'_singularChains_int_homology_iff`.

## Main results

* `TauCeti.exists_surjective_singularHomology_int_of_nontrivial`: the surjection onto `ℤ`.
-/

public section

open CategoryTheory AlgebraicTopology MonoidalCategory

namespace TauCeti

/-- If the rational singular homology `H_q(X; ℚ)` of a space `X` of finite CW type is nonzero,
some linear map from the integral singular homology `H_q(X; ℤ)` to `ℤ` is onto. -/
theorem exists_surjective_singularHomology_int_of_nontrivial (X : Type) [TopologicalSpace X]
    [FiniteCWType X] (q : ℕ)
    (hq : Nontrivial (((singularChains ℚ).obj (TopCat.of X)).homology q)) :
    ∃ f : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of X) →ₗ[ℤ] ℤ, Function.Surjective f := by
  have := finite_singularHomology_of_finiteCWType X (ModuleCat.of ℤ ℤ) q
  refine Module.exists_surjective_linearMap_of_not_isTorsion fun h ↦ not_subsingleton _
    ((isAddTorsion_singularChains_homology_iff (TopCat.of X) q).1 ?_)
  -- An element of `ℤ⁰` acts through `ModuleCat`'s scalar action, which is the canonical action of
  -- the abelian group.
  refine isAddTorsion_iff_isTorsion_int.2 fun x ↦ (@h x).imp fun a ha ↦ ?_
  simp only [Submonoid.smul_def] at ha ⊢
  exact (int_smul_eq_zsmul _ _ _).symm.trans ha

end TauCeti

end
