/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import SymplecticGeometry.LinearAlgebra.FiniteDimensional.OneSidedInverse
import SymplecticGeometry.LinearAlgebra.FiniteDimensional.Submodule
import SymplecticGeometry.LinearAlgebra.FiniteDimensional.SupRange
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous linear maps on finite-dimensional spaces

A subspace `S` of a finite-dimensional space `E` has a complement that is the image of an
injective continuous linear map out of any finite-dimensional Hausdorff space `F` with
`dim F + dim S = dim E`: an injective linear map onto a complement of `S`
(`Submodule.exists_linearMap_injective_range_eq`) is continuous. Dually, when `dim F = dim S`,
some continuous linear map `E → F` is injective on `S`: a left inverse of the inclusion of `S`,
followed by an isomorphism of `S` with `F`.

Continuous linear maps `f : M → N` and `g : N → M` between finite free modules of the same rank,
such as finite-dimensional spaces of the same dimension, satisfy `f ∘ g = id` if and only if
`g ∘ f = id`. This is `LinearMap.comp_eq_id_comm_of_finrank_eq` for the underlying linear maps,
and extends Tau Ceti's `ContinuousLinearMap.comp_eq_one_comm`, the case `N = M`.

If the ranges of continuous linear maps `D₁ : E → F` and `D₂ : E' → F` between finite-dimensional
spaces span `F` and `dim E + dim E' ≤ dim F`, then `(a, b) ↦ D₁ a - D₂ b` is invertible: it is
injective by `LinearMap.injective_coprod_of_sup_range_eq_top`, the dimensions are then equal, and
Tau Ceti's `ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq` applies.

In a finite-dimensional Hausdorff space, every pair of complementary subspaces is a pair of
topological complements, and a complement of the line spanned by `v ≠ 0` is the zero set of a
continuous linear form that is `1` at `v`. In any Hausdorff space, a translate of a
finite-dimensional subspace is closed.

A closed subspace of finite codimension, together with some finitely many points of any dense set,
spans the whole space. This combines Tau Ceti's `Submodule.sup_eq_top_of_dense` and
`Submodule.exists_finset_subset_sup_span_eq_top`.

## Main results

* `Submodule.exists_continuousLinearMap_injective_isCompl_range`: an injective continuous linear
  map `F →L[𝕜] E` whose range is a complement of `S`, when `dim F + dim S = dim E`.
* `Submodule.exists_continuousLinearMap_ker_inf_eq_bot`: a continuous linear map `E →L[𝕜] F`
  whose kernel meets `S` only in `0`, when `dim F = dim S`.
* `Submodule.IsCompl.isTopCompl_of_finiteDimensional`: in a finite-dimensional Hausdorff space,
  complements are topological complements.
* `Submodule.exists_continuousLinearMap_apply_eq_zero_iff_of_isCompl_span_singleton`: there, a
  complement of the line through `v ≠ 0` is the zero set of a continuous linear form `ℓ` with
  `ℓ v = 1`.
* `Submodule.exists_finset_subset_codisjoint_span_of_dense`: a closed subspace of finite
  codimension and the span of some finitely many points of a dense set are codisjoint.
* `Submodule.isClosed_setOf_sub_mem`: a translate `{v | v - z ∈ S}` of a finite-dimensional
  subspace is closed.
* `ContinuousLinearMap.comp_eq_id_comm_of_finrank_eq`: between finite free modules of the same
  rank, a one-sided inverse of a continuous linear map is a two-sided inverse.
* `ContinuousLinearMap.isInvertible_comp_fst_sub_comp_snd_of_sup_range_eq_top`:
  `(a, b) ↦ D₁ a - D₂ b` is invertible when the ranges of `D₁` and `D₂` span the target and the
  dimensions of the sources add up to at most that of the target.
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

omit [T2Space F] in
/-- A subspace `S` of a finite-dimensional Hausdorff space `E` is mapped injectively into any
finite-dimensional space `F` with `dim F = dim S` by some continuous linear map
`φ : E →L[𝕜] F`: the kernel of `φ` meets `S` only in `0`. -/
theorem exists_continuousLinearMap_ker_inf_eq_bot [T2Space E] (S : Submodule 𝕜 E)
    (h : finrank 𝕜 F = finrank 𝕜 S) : ∃ φ : E →L[𝕜] F, φ.ker ⊓ S = ⊥ := by
  -- A left inverse `P : E → S` of the inclusion, followed by an isomorphism `S ≃ F`.
  obtain ⟨P, hP⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  refine ⟨LinearMap.toContinuousLinearMap
    ((LinearEquiv.ofFinrankEq S F h.symm).toLinearMap ∘ₗ P), eq_bot_iff.2 ?_⟩
  rintro x ⟨hx, hxS⟩
  have hPx : P x = 0 := by simpa using hx
  simpa [hPx] using (LinearMap.congr_fun hP ⟨x, hxS⟩).symm

/-- In a finite-dimensional Hausdorff space, complementary subspaces are topological complements:
the projection onto `p` along `q`, being linear, is continuous. -/
theorem IsCompl.isTopCompl_of_finiteDimensional [T2Space E] {p q : Submodule 𝕜 E}
    (h : IsCompl p q) : IsTopCompl p q :=
  ⟨h, LinearMap.continuous_of_finiteDimensional _⟩

/-- **A complement of a line is the kernel of a linear form.** If a subspace `K` of a
finite-dimensional Hausdorff space `E` is a complement of the line spanned by a vector `v ≠ 0`,
there is a continuous linear form `ℓ` on `E` whose zeros are the points of `K`, with `ℓ v = 1`. -/
theorem exists_continuousLinearMap_apply_eq_zero_iff_of_isCompl_span_singleton [T2Space E]
    {v : E} {K : Submodule 𝕜 E} (hv : v ≠ 0) (hK : IsCompl (𝕜 ∙ v) K) :
    ∃ ℓ : E →L[𝕜] 𝕜, (∀ y, ℓ y = 0 ↔ y ∈ K) ∧ ℓ v = 1 := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton 𝕜 E v) := smul_left_injective 𝕜 hv
  have hK' : IsCompl (LinearMap.range (LinearMap.toSpanSingleton 𝕜 E v)) K := by
    rwa [LinearMap.range_toSpanSingleton]
  refine ⟨LinearMap.toContinuousLinearMap
    (LinearMap.linearProjOfIsCompl K (LinearMap.toSpanSingleton 𝕜 E v) hinj hK'),
    fun y ↦ ?_, ?_⟩
  · rw [LinearMap.coe_toContinuousLinearMap', ← LinearMap.mem_ker,
      LinearMap.ker_linearProjOfIsCompl]
  · simpa [LinearMap.coe_toContinuousLinearMap'] using
      LinearMap.linearProjOfIsCompl_apply_left K _ hinj hK' 1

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

/-- **A translate of a finite-dimensional subspace is closed.** In a Hausdorff space, the affine
subspace `{v | v - z ∈ S}` through `z` with finite-dimensional direction `S` is closed. -/
theorem isClosed_setOf_sub_mem [T2Space E] (S : Submodule 𝕜 E) [FiniteDimensional 𝕜 S] (z : E) :
    IsClosed {v | v - z ∈ S} :=
  S.isClosed_of_finiteDimensional.preimage (continuous_sub_right z)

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

namespace ContinuousLinearMap

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E'] [IsTopologicalAddGroup E']
  [ContinuousSMul 𝕜 E'] [FiniteDimensional 𝕜 E']
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]

/-- If the ranges of `D₁ : E →L[𝕜] F` and `D₂ : E' →L[𝕜] F` together span `F` and
`dim E + dim E' ≤ dim F`, then `(a, b) ↦ D₁ a - D₂ b` is invertible. -/
theorem isInvertible_comp_fst_sub_comp_snd_of_sup_range_eq_top {D₁ : E →L[𝕜] F} {D₂ : E' →L[𝕜] F}
    (htr : LinearMap.range D₁.toLinearMap ⊔ LinearMap.range D₂.toLinearMap = ⊤)
    (hdim : finrank 𝕜 E + finrank 𝕜 E' ≤ finrank 𝕜 F) :
    (D₁ ∘L fst 𝕜 E E' - D₂ ∘L snd 𝕜 E E').IsInvertible := by
  -- The dimensions are equal: the two ranges have the dimensions of `E` and `E'`.
  have hdim' : finrank 𝕜 (E × E') = finrank 𝕜 F := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range D₁.toLinearMap)
      (LinearMap.range D₂.toLinearMap)
    rw [htr, finrank_top, LinearMap.finrank_range_of_sup_range_eq_top htr hdim,
      LinearMap.finrank_range_of_sup_range_eq_top
        (sup_comm (LinearMap.range D₁.toLinearMap) _ ▸ htr)
        ((add_comm (finrank 𝕜 E') _).trans_le hdim)] at hs
    rw [finrank_prod]
    omega
  refine (isInvertible_iff_injective_of_finrank_eq hdim').2 ?_
  have hinj := LinearMap.injective_coprod_of_sup_range_eq_top (f := D₁.toLinearMap)
    (g := -D₂.toLinearMap) (by rwa [LinearMap.range_neg]) hdim
  have heq : ⇑(D₁ ∘L fst 𝕜 E E' - D₂ ∘L snd 𝕜 E E') =
      ⇑(D₁.toLinearMap.coprod (-D₂.toLinearMap)) := by
    funext x
    simp [sub_eq_add_neg]
  rw [heq]
  exact hinj

end ContinuousLinearMap

end
