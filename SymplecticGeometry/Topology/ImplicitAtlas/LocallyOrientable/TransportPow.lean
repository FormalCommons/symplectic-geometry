/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Transport
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Powers of the orientation transport

Tau Ceti's orientation transport `TauCeti.ImplicitAtlas.orientationTransport` along an element
`g ∈ Γ_I` is multiplicative (`TauCeti.ImplicitAtlas.orientationTransport_comp`). This file draws
two consequences for an element fixing a point `x` of `X_I`.

* `TauCeti.ImplicitAtlas.orientationTransport_pow`: the transport along `g ^ j` is the `j`-th
  power of the transport along `g`, as endomorphisms of the local homology at `x`.
* `TauCeti.ImplicitAtlas.orientationTransport_eq_id_of_isUnit_orderOf`: where the integral local
  homology at `x` is a copy of `ULift ℤ`, the transport is multiplication by an integer `t`, and
  `t ^ orderOf g = 1`. So if the image of `t` in a commutative ring `k` in which the order of `g`
  is a unit acts trivially on a nontrivial `k`-module, the transport is the identity. This is the
  step that compares local orientability with Pardon's condition with coefficients in `k`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 4.1.1 and 4.1.2.
-/

public section

open CategoryTheory

universe w

namespace TauCeti.ImplicitAtlas

variable {A : Type*} {Γ : A → Type*} [∀ α, Group (Γ α)] {E : A → Type*}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  [∀ α, AddCommGroup (E α)] [∀ α, Module ℝ (E α)]
  (ρ : ∀ α, Representation ℝ (Γ α) (E α)) {I : Finset A}

/-- **The orientation transport along a power.** If `g ∈ Γ_I` fixes `x`, the orientation
transport along `g ^ j` is the `j`-th power of the orientation transport along `g`, as
endomorphisms of the local homology at `x`. -/
theorem orientationTransport_pow {g : (α : I) → Γ α} {x : T I} (hg : act I g x = x) (j : ℕ)
    (hj : act I (g ^ j) x = x) (n : ℕ) :
    End.of (orientationTransport ρ (g ^ j) hj n) = End.of (orientationTransport ρ g hg n) ^ j := by
  induction j with
  | zero =>
    rw [orientationTransport_congr ρ (pow_zero g), orientationTransport_one, pow_zero, End.of_id]
  | succ j ih =>
    have hj' : act I (g ^ j) x = x := by
      rw [map_pow, Homeomorph.coe_pow]
      exact Function.iterate_fixed hg j
    rw [orientationTransport_congr ρ (pow_succ g j), ← orientationTransport_comp ρ hg hj',
      pow_succ, ← ih hj', End.of_comp]

/-- **An orientation transport that is trivial over `k` is trivial.** Let `g ∈ Γ_I` fix a point
`x` of `X_I` at which the integral local homology in degree `n` is a copy of `ULift ℤ`, so that
the orientation transport of `g` is multiplication by an integer `t`. If the order of `g` is a unit
in a commutative ring `k`, and the image of `t` in `k` acts trivially on a nontrivial `k`-module,
then the orientation transport of `g` is the identity.

Indeed `t ^ orderOf g = 1`, so `t = ±1`; if `t = -1`, the order of `g` is even, so `2` is a unit
in `k`, which rules out `-v = v` for `v ≠ 0`. -/
theorem orientationTransport_eq_id_of_isUnit_orderOf
    {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M] [Nontrivial M]
    {g : (α : I) → Γ α} {x : T I} (hg : act I g x = x) {n : ℕ}
    (i : localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} n ≅ ModuleCat.of ℤ (ULift.{w} ℤ))
    (hk : IsUnit (orderOf g : k))
    (h : ∀ t : ℤ, orientationTransport ρ g hg n = t • 𝟙 _ → ∀ v : M, (t : k) • v = v) :
    orientationTransport ρ g hg n = 𝟙 _ := by
  obtain ⟨t, ht, -⟩ := i.existsUnique_eq_zsmul_id_of_uliftInt (orientationTransport ρ g hg n)
  -- the order of `g` is positive, since otherwise `0` is a unit of `k` and `M` is trivial
  have hord : orderOf g ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, isUnit_zero_iff] at hk
    have : Subsingleton k := subsingleton_of_zero_eq_one hk
    exact not_subsingleton M (Module.subsingleton k M)
  -- the transport along `g ^ orderOf g = 1` is multiplication by `t ^ orderOf g`
  have hm := orientationTransport_pow ρ hg (orderOf g)
    (by rw [pow_orderOf_eq_one, map_one, Homeomorph.one_apply]) n
  rw [ht, End.of_smul, End.of_id, smul_pow, one_pow,
    orientationTransport_congr ρ (pow_orderOf_eq_one g), orientationTransport_one, End.of_id] at hm
  have hm' := congrArg End.asHom hm
  rw [End.smul_asHom, End.one_asHom] at hm'
  obtain ⟨c, -, hc⟩ := i.existsUnique_eq_zsmul_id_of_uliftInt
    (𝟙 (localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} n))
  have htm : t ^ orderOf g = 1 := by
    rw [hc _ hm', hc 1 (one_smul ℤ _).symm]
  rcases (pow_eq_one_iff_of_ne_zero hord).1 htm with rfl | ⟨rfl, he⟩
  · rw [ht, one_smul]
  · -- `t = -1` makes the order of `g` even, so `2` is a unit of `k`
    exfalso
    have h2 : IsUnit (2 : k) :=
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (α := k) he.two_dvd) (by simpa using hk)
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have hv' := h (-1) ht v
    rw [Int.cast_neg, Int.cast_one, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul k v,
      h2.smul_eq_zero] at hv'
    exact hv hv'

end TauCeti.ImplicitAtlas

end
