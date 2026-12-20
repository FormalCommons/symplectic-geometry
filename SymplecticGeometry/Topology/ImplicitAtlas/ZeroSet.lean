/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension count of the local product model of the zero-set atlas

This file is a part of Tau Ceti's file `TauCeti/Topology/ImplicitAtlas/ZeroSet.lean`, as of the
commit `ee9a02b7a0` of Tau Ceti, the version that this library is pinned to. It contains one
step of the proof of Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`, and not that theorem
itself, which the library takes from Tau Ceti:

* `TauCeti.ImplicitAtlas.ThickeningData.finrank_ker_eq`: a continuous linear map from
  `V × E_J` onto `F × E_(J \ I)` has a kernel of dimension `dim V - dim F + dim E_I`.

It is stated under its Tau Ceti name and namespace, with Tau Ceti's statement, proof and
docstring, and with only the variables that it uses. The one change is that it is public, where
Tau Ceti's is `private`, since
`SymplecticGeometry/Topology/ImplicitAtlas/ZeroSet/InteriorChart.lean` uses it. Because of it, a
move of Tau Ceti past this commit keeps this file: it can be deleted only once Tau Ceti makes this
declaration public.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 5.3.1.
-/

public section

open Set Function Module Topology

namespace TauCeti.ImplicitAtlas

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A : Type*} {E : A → Type*} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)]

namespace ThickeningData

variable [DecidableEq A]

/-- The dimension count of the local product model: the kernel of the derivative of `s_J`
together with the extra obstruction has dimension `dim V - dim F + dim E_I`. -/
theorem finrank_ker_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    [∀ α, FiniteDimensional ℝ (E α)] {I J : Finset A} (h : I ⊆ J)
    (G : (V × ((α : J) → E α)) →L[ℝ] F × ((α : ↥(J \ I)) → E α)) (hG : Surjective G) :
    (finrank ℝ G.ker : ℤ) =
      ((finrank ℝ V : ℤ) - finrank ℝ F) + ∑ α ∈ I, (finrank ℝ (E α) : ℤ) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker G.toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top] at hrn
  simp only [finrank_prod, finrank_pi_fintype, Finset.sum_coe_sort J (fun α ↦ finrank ℝ (E α)),
    Finset.sum_coe_sort (J \ I) (fun α ↦ finrank ℝ (E α))] at hrn
  have hsdiff := Finset.sum_sdiff h (f := fun α ↦ finrank ℝ (E α))
  have hcast : ((∑ α ∈ I, finrank ℝ (E α) : ℕ) : ℤ) = ∑ α ∈ I, (finrank ℝ (E α) : ℤ) :=
    Nat.cast_sum I _
  omega

end ThickeningData

end TauCeti.ImplicitAtlas

end
