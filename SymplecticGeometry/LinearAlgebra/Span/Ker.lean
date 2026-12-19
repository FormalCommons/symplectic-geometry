/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
import SymplecticGeometry.Order.ModularLattice

/-!
# Two spanning subspaces whose intersection is not in a hyperplane meet it in spanning subspaces

Let `U` and `S` be subspaces of a vector space `V` with `U ⊔ S = ⊤`, and `φ` a linear form on `V`.
If `U ⊓ S` has a vector `x` with `φ x ≠ 0`, then `U ⊓ ker φ` and `S ⊓ ker φ` together span the
hyperplane `ker φ` (`Submodule.inf_ker_sup_inf_ker_eq_ker`). Indeed `K ∙ x ⊔ ker φ = ⊤`
(`LinearMap.span_singleton_sup_ker_eq_top`), so `U ⊓ S` and `ker φ` are codisjoint, and this is
the lattice statement `inf_sup_inf_eq_of_codisjoint`.

This is the linear algebra behind reading a transverse intersection inside a level set: two
submanifolds meeting transversally, both tangent to a vector on which the derivative of a function
does not vanish, still meet transversally inside the level set of that function.
-/

public section

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Let `U ⊔ S = ⊤` and let `φ` be a linear form that does not vanish at some vector `x` of
`U ⊓ S`. Then `U ⊓ ker φ` and `S ⊓ ker φ` together span `ker φ`. -/
theorem inf_ker_sup_inf_ker_eq_ker {U S : Submodule K V} (hUS : U ⊔ S = ⊤) (φ : V →ₗ[K] K)
    {x : V} (hx : x ∈ U ⊓ S) (hφx : φ x ≠ 0) :
    U ⊓ LinearMap.ker φ ⊔ S ⊓ LinearMap.ker φ = LinearMap.ker φ :=
  inf_sup_inf_eq_of_codisjoint (codisjoint_iff.2 hUS) <| codisjoint_iff.2 <| top_unique <|
    (LinearMap.span_singleton_sup_ker_eq_top φ hφx).ge.trans <|
      sup_le_sup_right ((span_singleton_le_iff_mem _ _).2 hx) _

end Submodule

end
