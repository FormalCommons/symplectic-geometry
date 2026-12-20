/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
import SymplecticGeometry.LinearAlgebra.FiniteDimensional.OneSidedInverse
import SymplecticGeometry.LinearAlgebra.FiniteDimensional.Submodule
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous linear maps on finite-dimensional spaces

A subspace `S` of a finite-dimensional space `E` has a complement that is the image of an
injective continuous linear map out of any finite-dimensional Hausdorff space `F` with
`dim F + dim S = dim E`: an injective linear map onto a complement of `S`
(`Submodule.exists_linearMap_injective_range_eq`) is continuous.

Continuous linear maps `f : M → N` and `g : N → M` between finite free modules of the same rank,
such as finite-dimensional spaces of the same dimension, satisfy `f ∘ g = id` if and only if
`g ∘ f = id`. This is `LinearMap.comp_eq_id_comm_of_finrank_eq` for the underlying linear maps,
and extends Tau Ceti's `ContinuousLinearMap.comp_eq_one_comm`, the case `N = M`.

In a finite-dimensional Hausdorff space, every pair of complementary subspaces is a pair of
topological complements.

A closed subspace of finite codimension, together with some finitely many points of any dense set,
spans the whole space. This combines Tau Ceti's `Submodule.sup_eq_top_of_dense` and
`Submodule.exists_finset_subset_sup_span_eq_top`.

## Main results

* `Submodule.exists_continuousLinearMap_injective_isCompl_range`: an injective continuous linear
  map `F →L[𝕜] E` whose range is a complement of `S`, when `dim F + dim S = dim E`.
* `Submodule.IsCompl.isTopCompl_of_finiteDimensional`: in a finite-dimensional Hausdorff space,
  complements are topological complements.
* `Submodule.exists_finset_subset_codisjoint_span_of_dense`: a closed subspace of finite
  codimension and the span of some finitely many points of a dense set are codisjoint.
* `ContinuousLinearMap.comp_eq_id_comm_of_finrank_eq`: between finite free modules of the same
  rank, a one-sided inverse of a continuous linear map is a two-sided inverse.
-/

public section

open Module

namespace Submodule

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]

/-- A subspace `S` of a finite-dimensional space `E` has a complement that is the range of an
injective continuous linear map `L : F →L[𝕜] E`, for any finite-dimensional Hausdorff space `F`
with `dim F + dim S = dim E`. -/
theorem exists_continuousLinearMap_injective_isCompl_range (S : Submodule 𝕜 E)
    (h : finrank 𝕜 F + finrank 𝕜 S = finrank 𝕜 E) :
    ∃ L : F →L[𝕜] E, Function.Injective L ∧ IsCompl S (LinearMap.range (L : F →ₗ[𝕜] E)) := by
  obtain ⟨C, hC⟩ := S.exists_isCompl
  have hd : finrank 𝕜 F = finrank 𝕜 C := by
    have := finrank_add_eq_of_isCompl hC
    omega
  obtain ⟨L, hL, hr⟩ := C.exists_linearMap_injective_range_eq hd
  exact ⟨LinearMap.toContinuousLinearMap L, by simpa using hL, by
    rwa [LinearMap.coe_toContinuousLinearMap, hr]⟩

/-- In a finite-dimensional Hausdorff space, complementary subspaces are topological complements:
the projection onto `p` along `q`, being linear, is continuous. -/
theorem IsCompl.isTopCompl_of_finiteDimensional [T2Space E] {p q : Submodule 𝕜 E}
    (h : IsCompl p q) : IsTopCompl p q :=
  ⟨h, LinearMap.continuous_of_finiteDimensional _⟩

end Submodule

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]

/-- **Finitely many points of a dense set complete a closed subspace of finite codimension.**
For a closed subspace `S` of finite codimension and a dense set `s`, there are finitely many
points of `s` whose span and `S` together span the whole space. -/
theorem exists_finset_subset_codisjoint_span_of_dense {S : Submodule 𝕜 E}
    (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)] {s : Set E} (hs : Dense s) :
    ∃ t : Finset E, ↑t ⊆ s ∧ Codisjoint S (span 𝕜 (t : Set E)) := by
  obtain ⟨t, hts, ht⟩ := exists_finset_subset_sup_span_eq_top
    (sup_eq_top_of_dense hS (hs.mono subset_span))
  exact ⟨t, hts, codisjoint_iff.2 ht⟩

end Submodule

namespace ContinuousLinearMap

variable {R M N : Type*} [Semiring R] [StrongRankCondition R] [IsStablyFiniteRing R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [Module.Free R M] [Module.Finite R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [Module.Free R N] [Module.Finite R N]

/-- Between finite free modules `M`, `N` of the same rank over a stably finite semiring, such as
finite-dimensional spaces of the same dimension, continuous linear maps `f : M → N` and
`g : N → M` satisfy `f ∘ g = id` if and only if `g ∘ f = id`. -/
theorem comp_eq_id_comm_of_finrank_eq (h : finrank R M = finrank R N) {f : M →L[R] N}
    {g : N →L[R] M} : f ∘L g = .id R N ↔ g ∘L f = .id R M := by
  simp only [← coe_inj, coe_id]
  exact LinearMap.comp_eq_id_comm_of_finrank_eq h

end ContinuousLinearMap

end
