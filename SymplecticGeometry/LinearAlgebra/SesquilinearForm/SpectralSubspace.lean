/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Eigenspace.SpectralSubspace
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import SymplecticGeometry.FieldTheory.IsAlgClosed.Basic

/-!
# Spectral subspaces of an adjoint pair

Let `f` and `g` be endomorphisms of a real vector space `V` that are adjoint for a bilinear map
`B`, that is `B (f x) y = B x (g y)`. This file shows how `B` pairs the spectral subspaces
`LinearMap.spectralSubspace` of `f` with those of `g`.

## Main results

* `LinearMap.IsAdjointPair.apply_eq_zero_of_mem_spectralSubspace`: `B` vanishes between the
  spectral subspace of `f` for `S` and that of `g` for `T` when `S` and `T` are disjoint;
  `LinearMap.IsAdjointPair.apply_eq_zero_of_mem_spectralSubspace_of_one_sub`: for the pair `f`,
  `1 - f`, `B` vanishes between the spectral subspaces of `f` for `S` and for `T` when no
  `λ ∈ S` and `μ ∈ T` have `λ + μ = 1`, in particular on the spectral subspace of `f` for
  `re ≤ 0` (`LinearMap.IsAdjointPair.apply_eq_zero_of_mem_spectralSubspace_re_nonpos`).
  `LinearMap.isAdjointPair_one_sub_iff` says when `f` and `1 - f` are an adjoint pair.
* `LinearMap.IsAdjointPair.eq_zero_of_mem_spectralSubspace`: for `B` separating on the left, a
  finite-dimensional space and a set `S` stable under complex conjugation, a vector of the
  spectral subspace of `f` for `S` that `B` pairs to zero with that of `g` for `S` is zero.
* `LinearMap.IsAdjointPair.nondegenerate_domRestrict₁₂_spectralSubspace`: for a nondegenerate
  `B` on a finite-dimensional space and a set `S` stable under complex conjugation, `B` pairs the
  spectral subspaces of `f` and of `g` for `S` nondegenerately.

The first result follows from Tau Ceti's `LinearMap.IsAdjointPair.apply_eq_zero_of_isCoprime`.
The second and third adapt the proofs of Tau Ceti's
`LinearMap.IsAdjointPair.eq_zero_of_mem_maxGenEigenspace` and
`LinearMap.IsAdjointPair.nondegenerate_domRestrict₁₂_maxGenEigenspace` to spectral subspaces,
with the splitting `Module.End.isCompl_spectralSubspace_compl` in place of Fitting's decomposition.

## References

* K. Hoffman and R. Kunze, *Linear Algebra*, 2nd ed., Prentice-Hall, 1971, §6.8 (the primary
  decomposition theorem).
-/

public section

open Polynomial ComplexConjugate

namespace LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {B : V →ₗ[ℝ] V →ₗ[ℝ] W} {f g : Module.End ℝ V} {S T : Set ℂ}

/-- An endomorphism `f` and `1 - f` are adjoint for a bilinear map `B` if and only if
`B (f u) v + B u (f v) = B u v` for all `u` and `v`. -/
theorem isAdjointPair_one_sub_iff :
    IsAdjointPair B B f ⇑(1 - f) ↔ ∀ u v, B (f u) v + B u (f v) = B u v := by
  refine forall₂_congr fun u v => ?_
  rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, eq_sub_iff_add_eq]

namespace IsAdjointPair

/-- For an adjoint pair `f`, `g` of a bilinear map `B`, `B` vanishes between the spectral
subspace of `f` for `S` and that of `g` for `T` when `S` and `T` are disjoint. -/
theorem apply_eq_zero_of_mem_spectralSubspace (h : IsAdjointPair B B f g) (hST : Disjoint S T)
    {v w : V} (hv : v ∈ f.spectralSubspace S) (hw : w ∈ g.spectralSubspace T) : B v w = 0 := by
  obtain ⟨p, -, hpS, hpv⟩ := Module.End.mem_spectralSubspace_iff.1 hv
  obtain ⟨q, -, hqT, hqw⟩ := Module.End.mem_spectralSubspace_iff.1 hw
  exact h.apply_eq_zero_of_isCoprime (isCoprime_of_forall_aeval_eq_zero_mem hpS
    fun z hz hzS => Set.disjoint_left.1 hST hzS (hqT z hz)) hpv hqw

/-- For a bilinear map `B` for which `f` and `1 - f` are an adjoint pair, `B` vanishes between
the spectral subspace of `f` for `S` and that of `f` for `T` when no `λ ∈ S` and `μ ∈ T` have
`λ + μ = 1`. -/
theorem apply_eq_zero_of_mem_spectralSubspace_of_one_sub (h : IsAdjointPair B B f ⇑(1 - f))
    (hST : ∀ z ∈ S, 1 - z ∉ T) {v w : V} (hv : v ∈ f.spectralSubspace S)
    (hw : w ∈ f.spectralSubspace T) : B v w = 0 := by
  have hw' : w ∈ (1 - f).spectralSubspace ((fun z => 1 - z) ⁻¹' T) := by
    rw [← one_smul ℝ (1 : Module.End ℝ V), Module.End.spectralSubspace_smul_one_sub]
    simpa [Set.preimage_preimage] using hw
  exact h.apply_eq_zero_of_mem_spectralSubspace (Set.disjoint_left.2 hST) hv hw'

/-- For a bilinear map `B` for which `f` and `1 - f` are an adjoint pair, `B` vanishes on the
spectral subspace of `f` for the closed left half-plane `re ≤ 0`. -/
theorem apply_eq_zero_of_mem_spectralSubspace_re_nonpos (h : IsAdjointPair B B f ⇑(1 - f))
    {v w : V} (hv : v ∈ f.spectralSubspace {z | z.re ≤ 0})
    (hw : w ∈ f.spectralSubspace {z | z.re ≤ 0}) : B v w = 0 :=
  h.apply_eq_zero_of_mem_spectralSubspace_of_one_sub
    (fun z (hz : z.re ≤ 0) (h : (1 - z).re ≤ 0) => by simp at h; linarith) hv hw

/-- For a bilinear map `B` separating on the left on a finite-dimensional real vector space, an
adjoint pair `f`, `g` and a set `S` stable under complex conjugation, a vector of the spectral
subspace of `f` for `S` that `B` pairs to zero with the spectral subspace of `g` for `S` is
zero. -/
theorem eq_zero_of_mem_spectralSubspace [FiniteDimensional ℝ V] (hB : B.SeparatingLeft)
    (h : IsAdjointPair B B f g) (hS : ∀ z ∈ S, conj z ∈ S) {v : V}
    (hv : v ∈ f.spectralSubspace S) (hvw : ∀ w ∈ g.spectralSubspace S, B v w = 0) : v = 0 := by
  refine hB v fun u => ?_
  have hg := (g.isCompl_spectralSubspace_compl fun z _ =>
    ⟨fun h => by simpa using hS _ h, hS z⟩).sup_eq_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hg ▸ Submodule.mem_top (x := u))
  rw [map_add, hvw a ha, h.apply_eq_zero_of_mem_spectralSubspace disjoint_compl_right hv hb,
    add_zero]

/-- For a nondegenerate bilinear map `B` on a finite-dimensional real vector space, an adjoint
pair `f`, `g` and a set `S` stable under complex conjugation, `B` pairs the spectral subspace of
`f` for `S` nondegenerately with that of `g` for `S`. -/
theorem nondegenerate_domRestrict₁₂_spectralSubspace [FiniteDimensional ℝ V]
    (hB : B.Nondegenerate) (h : IsAdjointPair B B f g) (hS : ∀ z ∈ S, conj z ∈ S) :
    (B.domRestrict₁₂ (f.spectralSubspace S) (g.spectralSubspace S)).Nondegenerate :=
  ⟨fun v hv => Subtype.ext (h.eq_zero_of_mem_spectralSubspace hB.1 hS v.property
      fun w hw => hv ⟨w, hw⟩),
    fun w hw => Subtype.ext ((h.flip).eq_zero_of_mem_spectralSubspace
      (flip_separatingLeft.2 hB.2) hS w.property fun v hv => hw ⟨v, hv⟩)⟩

end IsAdjointPair

end LinearMap
