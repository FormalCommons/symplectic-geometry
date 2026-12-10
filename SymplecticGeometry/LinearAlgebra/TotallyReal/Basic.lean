/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear

/-!
# Quadratic forms positive off a totally real subspace

Let `L` be a subspace of a real vector space `E` that is totally real for an endomorphism `J`
(Tau Ceti's `TauCeti.IsTotallyReal`). This file shows that a continuous bilinear form `B` with
`B v v > 0` for every `v ∉ L` has `B v v + B (J v) (J v) > 0` for every `v ≠ 0`, once `J` is
injective. This is the linear algebra behind criteria for strict plurisubharmonicity whose
Hessian degenerates along a totally real subspace. It also shows that, when `J ∘ A` is injective,
the doubled frame of a linear map `A` is injective exactly when the image of `A` is totally real.
Finally, a subspace on which a bilinear map that tames `J` vanishes is totally real.

## Main results

* `TauCeti.IsTotallyReal.apply_eq_zero_of_mem_of_apply_mem`: if `v` and `J v` both lie in `L`,
  then `J v = 0`.
* `TauCeti.IsTotallyReal.injective_coprod`: for `A` with image totally real for `J` and `J ∘ A`
  injective, the doubled frame `(x, y) ↦ A x + J (A y)` is injective. The argument is the first
  half of Tau Ceti's `TauCeti.IsMaximalTotallyReal.bijective_coprod`.
* `TauCeti.isTotallyReal_range_of_injective_coprod`: the converse, with no hypothesis on
  `J ∘ A`. It is the counterpart for total reality of Tau Ceti's
  `TauCeti.isMaximalTotallyReal_range_of_bijective_coprod`.
* `TauCeti.injective_coprod_iff_isTotallyReal_range`: the two directions together, for `J ∘ A`
  injective. It is the counterpart for total reality of Tau Ceti's
  `TauCeti.bijective_coprod_iff_isMaximalTotallyReal_range`.
* `TauCeti.IsTotallyReal.add_pos_of_forall_notMem_pos`: the positivity statement above. The form
  `B` is nonnegative everywhere by `ContinuousLinearMap.nonneg_of_forall_notMem_nonneg`, and by
  the previous lemma at most one of `v` and `J v` lies in `L`.
* `TauCeti.isTotallyReal_of_forall_apply_eq_zero`: a subspace on which a bilinear map `ω` with
  `ω v (J v) > 0` for `v ≠ 0` vanishes is totally real for `J`. The argument is that of Tau
  Ceti's `TauCeti.SymplecticForm.IsIsotropic.disjoint_map_of_tames`, for a bare bilinear map in
  place of a symplectic form.
* `LinearEquiv.isTotallyReal_map_iff`: a linear equivalence `e` with `K ∘ e = e ∘ J` carries the
  submodules totally real for `J` exactly onto those totally real for `K`. It is the counterpart
  for total reality of Tau Ceti's `LinearEquiv.isMaximalTotallyReal_map_iff`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace TauCeti

namespace IsTotallyReal

section Semiring

variable {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E] {J : E →ₗ[R] E}
  {L : Submodule R E}

/-- If `v` and `J v` both lie in a totally real subspace `L`, then `J v = 0`. -/
theorem apply_eq_zero_of_mem_of_apply_mem (hL : IsTotallyReal J L) {v : E} (hv : v ∈ L)
    (hJv : J v ∈ L) : J v = 0 :=
  Submodule.disjoint_def.1 hL.disjoint _ hJv ⟨v, hv, rfl⟩

/-- A linear equivalence `e` with `K ∘ e = e ∘ J` identifies the submodules that are totally real
for `J` with those that are totally real for `K`: `L` is totally real for `J` exactly when its
image under `e` is totally real for `K`. -/
theorem _root_.LinearEquiv.isTotallyReal_map_iff {F : Type*} [AddCommMonoid F] [Module R F]
    {K : F →ₗ[R] F} (e : E ≃ₗ[R] F) (he : K ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ J) :
    IsTotallyReal K (L.map e.toLinearMap) ↔ IsTotallyReal J L := by
  rw [isTotallyReal_iff, isTotallyReal_iff, ← Submodule.map_comp, he, Submodule.map_comp]
  exact disjoint_map_orderIso_iff (Submodule.orderIsoMapComap e)

end Semiring

section Ring

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  {J : E →ₗ[R] E} {A : F →ₗ[R] E}

/-- If the image of `A` is totally real for `J` and `J ∘ A` is injective, then the doubled frame
`(x, y) ↦ A x + J (A y)` is injective. -/
theorem injective_coprod (hA : IsTotallyReal J (LinearMap.range A))
    (hJA : Function.Injective (J ∘ₗ A)) : Function.Injective (A.coprod (J ∘ₗ A)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _
      (by simpa only [LinearMap.range_comp] using hA.disjoint),
    LinearMap.ker_eq_bot.2 (hJA.of_comp (f := J)), LinearMap.ker_eq_bot.2 hJA, Submodule.prod_bot]

/-- If the doubled frame `(x, y) ↦ A x + J (A y)` is injective, then the image of `A` is totally
real for `J`. -/
theorem _root_.TauCeti.isTotallyReal_range_of_injective_coprod
    (h : Function.Injective (A.coprod (J ∘ₗ A))) : IsTotallyReal J (LinearMap.range A) := by
  rw [isTotallyReal_iff, Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ ⟨_, ⟨y, rfl⟩, hy⟩
  have h0 : (x, -y) = 0 := h (by simp [hy])
  rw [show x = 0 from congrArg Prod.fst h0, map_zero]

/-- For `J ∘ A` injective, the doubled frame `(x, y) ↦ A x + J (A y)` is injective exactly when
the image of `A` is totally real for `J`. -/
@[simp] theorem _root_.TauCeti.injective_coprod_iff_isTotallyReal_range
    (hJA : Function.Injective (J ∘ A)) :
    Function.Injective (A.coprod (J ∘ₗ A)) ↔ IsTotallyReal J (LinearMap.range A) :=
  ⟨isTotallyReal_range_of_injective_coprod, fun h ↦ h.injective_coprod hJA⟩

end Ring

section Bilinear

variable {R E M : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E] [AddCommMonoid M]
  [Module R M] [Preorder M] {J : E →ₗ[R] E} {L : Submodule R E}

/-- Let `ω` be a bilinear map with values in a preordered module such that `0 < ω v (J v)` for
every `v ≠ 0`, as for a form that tames `J`. If `ω` vanishes on `L × L`, then `L` is totally
real for `J`. -/
theorem _root_.TauCeti.isTotallyReal_of_forall_apply_eq_zero {ω : E →ₗ[R] E →ₗ[R] M}
    (hω : ∀ v, v ≠ 0 → 0 < ω v (J v)) (hL : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) :
    IsTotallyReal J L := by
  rw [isTotallyReal_iff, Submodule.disjoint_def]
  rintro _ hJv ⟨v, hv, rfl⟩
  obtain rfl : v = 0 := by_contra fun h ↦ (hω v h).ne' (hL v hv _ hJv)
  exact J.map_zero

end Bilinear

variable {J : E →ₗ[ℝ] E} {L : Submodule ℝ E}

/-- Let `L` be totally real for an injective `J`. If a continuous bilinear form `B` satisfies
`B v v > 0` for every `v ∉ L`, then `B v v + B (J v) (J v) > 0` for every `v ≠ 0`. -/
theorem add_pos_of_forall_notMem_pos (hL : IsTotallyReal J L) (hJ : Function.Injective J)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v ∉ L, 0 < B v v) {v : E} (hv : v ≠ 0) :
    0 < B v v + B (J v) (J v) := by
  have hnonneg (w : E) (hw : w ∉ L) (u : E) : 0 ≤ B u u :=
    B.nonneg_of_forall_notMem_nonneg (L := L) (fun h ↦ hw (h ▸ Submodule.mem_top))
      (fun v hv ↦ (hpos v hv).le) u
  by_cases h₁ : v ∈ L
  · have h₂ : J v ∉ L := fun h ↦
      hv (hJ ((hL.apply_eq_zero_of_mem_of_apply_mem h₁ h).trans J.map_zero.symm))
    exact add_pos_of_nonneg_of_pos (hnonneg _ h₂ v) (hpos _ h₂)
  · exact add_pos_of_pos_of_nonneg (hpos v h₁) (hnonneg v h₁ _)

end IsTotallyReal

end TauCeti

end
