/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Internal direct sums pulled back along an injective linear map

Let `A i` be submodules of `M` whose sum is direct, in the sense that
`DirectSum.coeAddMonoidHom A : (⨁ i, A i) → M` is injective, and let `f : N →ₗ[R] M` be injective
with range `⨆ i, A i`. Then `N` is the internal direct sum of the submodules `(A i).comap f`. Over a
semiring, injectivity of `DirectSum.coeAddMonoidHom A` is the hypothesis to use: it implies supremum
independence of `A`, and over a ring the two agree.

## Main results

* `DirectSum.isInternal_submodule_comap_of_injective`: the pullbacks `(A i).comap f` form an
  internal direct sum of `N`.

This is a semiring version of Tau Ceti's `DirectSum.isInternal_submodule_comap_subtype`, which
works over a ring, for `f` the inclusion of the supremum, and assumes only supremum independence.
The injectivity part of the proof follows that of Tau Ceti's `DirectSum.isInternal_comap`.
-/

public section

namespace DirectSum

variable {R ι M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι]

/-- If the sum of the submodules `A i` of `M` is direct, that is,
`DirectSum.coeAddMonoidHom A` is injective, and `f : N →ₗ[R] M` is injective with range
`⨆ i, A i`, then `N` is the internal direct sum of the pullbacks `(A i).comap f`. -/
theorem isInternal_submodule_comap_of_injective {A : ι → Submodule R M} {f : N →ₗ[R] M}
    (hA : Function.Injective (DirectSum.coeAddMonoidHom A)) (hf : Function.Injective f)
    (hrange : ⨆ i, A i = LinearMap.range f) :
    IsInternal fun i ↦ (A i).comap f := by
  let φ : ∀ i, (A i).comap f →+ A i := fun i ↦
    ((f.toAddMonoidHom).comp (AddSubmonoidClass.subtype _)).codRestrict (A i)
      fun x ↦ x.property
  have hφ : ∀ i (x : (A i).comap f), (φ i x : M) = f x := fun _ _ ↦ rfl
  have hcoe : ∀ y : ⨁ i, (A i).comap f,
      f (DirectSum.coeAddMonoidHom (fun i ↦ (A i).comap f) y) =
        DirectSum.coeAddMonoidHom A (map φ y) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of i x => simp [hφ]
    | add y z hy hz => simp [hy, hz]
  refine ⟨fun y z hyz ↦ ?_, fun n ↦ ?_⟩
  · refine (map_injective φ).2 (fun i x y hxy ↦ Subtype.ext (hf ?_)) (hA ?_)
    · rw [← hφ, ← hφ, hxy]
    · rw [← hcoe, ← hcoe]
      exact congrArg f hyz
  · have hmem : f n ∈ ⨆ i, A i := hrange ▸ LinearMap.mem_range_self f n
    refine Submodule.iSup_induction' A (motive := fun m _ ↦ ∀ n, f n = m →
      n ∈ AddMonoidHom.mrange (DirectSum.coeAddMonoidHom fun i ↦ (A i).comap f))
      (fun i m hm n hn ↦ ⟨of _ i ⟨n, by simpa [hn] using hm⟩, by simp⟩)
      (fun n hn ↦ ⟨0, by simpa using (hf (hn.trans f.map_zero.symm)).symm⟩)
      (fun m₁ m₂ h₁ h₂ ih₁ ih₂ n hn ↦ ?_) hmem n rfl
      |> AddMonoidHom.mem_mrange.1
    obtain ⟨n₁, rfl⟩ : m₁ ∈ LinearMap.range f := hrange ▸ h₁
    obtain ⟨n₂, rfl⟩ : m₂ ∈ LinearMap.range f := hrange ▸ h₂
    obtain rfl : n = n₁ + n₂ := hf (by rw [hn, map_add])
    exact add_mem (ih₁ n₁ rfl) (ih₂ n₂ rfl)

end DirectSum

end
