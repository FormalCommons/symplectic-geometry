/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import SymplecticGeometry.LinearAlgebra.Eigenspace.SpectralSubspace
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import SymplecticGeometry.FieldTheory.IsAlgClosed.Basic

/-!
# Spectral subspaces of an adjoint pair

Let `f` and `g` be endomorphisms of a real vector space `V` that are adjoint for a bilinear map
`B`, that is `B (f x) y = B x (g y)`. This file shows how `B` pairs the spectral subspaces
`Module.End.spectralSubspace` of `f` with those of `g`.

## Main results

* `LinearMap.IsAdjointPair.apply_eq_zero_of_mem_spectralSubspace`: `B` vanishes between the
  spectral subspace of `f` for `S` and that of `g` for `T` when `S` and `T` are disjoint.
* `LinearMap.IsAdjointPair.nondegenerate_domRestrict₁₂_spectralSubspace`: for a nondegenerate
  `B` on a finite-dimensional space and a set `S` stable under complex conjugation, `B` pairs the
  spectral subspaces of `f` and of `g` for `S` nondegenerately.

The first result follows from Tau Ceti's `LinearMap.IsAdjointPair.apply_eq_zero_of_isCoprime`.
The second adapts the proof of Tau Ceti's
`LinearMap.IsAdjointPair.nondegenerate_domRestrict₁₂_maxGenEigenspace` to spectral subspaces,
with
the splitting `Module.End.isCompl_spectralSubspace_compl` in place of Fitting's decomposition.

## References

* K. Hoffman and R. Kunze, *Linear Algebra*, 2nd ed., Prentice-Hall, 1971, §6.8 (the primary
  decomposition theorem).
-/

public section

open Polynomial ComplexConjugate

namespace LinearMap.IsAdjointPair

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {B : V →ₗ[ℝ] V →ₗ[ℝ] W} {f g : Module.End ℝ V} {S T : Set ℂ}

/-- For an adjoint pair `f`, `g` of a bilinear map `B`, `B` vanishes between the spectral
subspace of `f` for `S` and that of `g` for `T` when `S` and `T` are disjoint. -/
theorem apply_eq_zero_of_mem_spectralSubspace (h : IsAdjointPair B B f g) (hST : Disjoint S T)
    {v w : V} (hv : v ∈ f.spectralSubspace S) (hw : w ∈ g.spectralSubspace T) : B v w = 0 := by
  obtain ⟨p, -, hpS, hpv⟩ := Module.End.mem_spectralSubspace_iff.1 hv
  obtain ⟨q, -, hqT, hqw⟩ := Module.End.mem_spectralSubspace_iff.1 hw
  exact h.apply_eq_zero_of_isCoprime (isCoprime_of_forall_aeval_eq_zero_mem hpS
    fun z hz hzS => Set.disjoint_left.1 hST hzS (hqT z hz)) hpv hqw

/-- For a nondegenerate bilinear map `B` on a finite-dimensional real vector space, an adjoint
pair `f`, `g` and a set `S` stable under complex conjugation, `B` pairs the spectral subspace of
`f` for `S` nondegenerately with that of `g` for `S`. -/
theorem nondegenerate_domRestrict₁₂_spectralSubspace [FiniteDimensional ℝ V]
    (hB : B.Nondegenerate) (h : IsAdjointPair B B f g) (hS : ∀ z ∈ S, conj z ∈ S) :
    (B.domRestrict₁₂ (f.spectralSubspace S) (g.spectralSubspace S)).Nondegenerate := by
  have hg := (g.isCompl_spectralSubspace_compl hS).sup_eq_top
  have hf := (f.isCompl_spectralSubspace_compl hS).sup_eq_top
  refine ⟨fun v hv => Subtype.ext (hB.1 v fun u => ?_),
    fun w hw => Subtype.ext (hB.2 w fun u => ?_)⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hg ▸ Submodule.mem_top (x := u))
    rw [map_add, ← domRestrict₁₂_apply B _ _ v ⟨a, ha⟩, hv ⟨a, ha⟩,
      h.apply_eq_zero_of_mem_spectralSubspace disjoint_compl_right v.property hb, add_zero]
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hf ▸ Submodule.mem_top (x := u))
    rw [map_add, LinearMap.add_apply, ← domRestrict₁₂_apply B _ _ ⟨a, ha⟩ w, hw ⟨a, ha⟩,
      h.apply_eq_zero_of_mem_spectralSubspace disjoint_compl_left hb w.property, add_zero]

end LinearMap.IsAdjointPair
