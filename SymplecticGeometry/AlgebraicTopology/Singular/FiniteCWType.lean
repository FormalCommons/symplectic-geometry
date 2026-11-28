/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import TauCeti.Algebra.Module.Primitive.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange

/-!
# Integral homology of a space of finite CW type maps onto `ℤ` where rational homology lives

For a space `X` of finite CW type and a degree `q` in which the rational singular homology
`H_q(X; ℚ)` is nonzero, some linear map from the integral singular homology `H_q(X; ℤ)` to `ℤ`
is onto. The integral homology is finitely generated
(`TauCeti.finite_singularHomology_of_finiteCWType`), and it is not a torsion group, since its
torsion is detected by rational homology (`TauCeti.isAddTorsion_singularChains_homology_iff`).
So it has an element outside its torsion subgroup, and
`TauCeti.exists_integral_coordinate_of_notMem_torsion` gives a surjective homomorphism from it
to `ℤ`, which is `ℤ`-linear.

A compact boundaryless smooth manifold has finite CW type (`TauCeti.FiniteCWType.of_isManifold`),
so the result applies to its homology.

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
  -- `ModuleCat`'s scalar action of `ℤ` is the canonical action of the abelian group.
  have := Module.Finite.iff_addGroup_fg.1
    (Subsingleton.elim (AddCommGroup.toIntModule _) (ModuleCat.isModule _) ▸ this)
  obtain ⟨x, hx⟩ := (not_isAddTorsion_iff _).1 fun h ↦ not_subsingleton _
    ((isAddTorsion_singularChains_homology_iff (TopCat.of X) q).1 h)
  obtain ⟨-, f, -, hf, -⟩ := exists_integral_coordinate_of_notMem_torsion
    (H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) (h := x) hx
  exact ⟨{ f with map_smul' := fun r y ↦
    (congrArg f (int_smul_eq_zsmul _ r y)).trans (map_zsmul f r y) }, hf⟩

end TauCeti

end
