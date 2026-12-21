/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.AffineShuffle
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients

/-!
# The boundary of the staircase product of ordered chains

Let `K` and `L` be abstract simplicial complexes on linearly ordered types and `k` a commutative
ring. The staircase product `TauCeti.OrderedSimplicialChain.staircaseProd k` of an ordered
`p`-chain `x` of `K` and an ordered `q`-chain `y` of `L` satisfies the Leibniz rule

`∂ (x ⊠ y) = ∂ x ⊠ y + (-1) ^ p • (x ⊠ ∂ y)`,

with `∂` the ordered simplicial boundary `TauCeti.OrderedSimplicialChain.boundary`, and with the
term of a factor of degree `0` left out, since an ordered `0`-chain has no boundary. The degrees
`p + q` and `(p + q - 1) + 1` agree only up to an equation, so the chains are moved between them
by Mathlib's `LinearEquiv.cast`.

With integer coefficients, the formula is the boundary formula of the signed staircase product of
functions on finite sets, `SymplecticGeometry.flagFaceSum_staircaseProd`, read through the
injective map `TauCeti.OrderedSimplicialChain.toFinsetFinsupp`, which carries the boundary to the
face operator (`TauCeti.OrderedSimplicialChain.toFinsetFinsupp_boundary`) and the staircase
product to the signed staircase product
(`TauCeti.OrderedSimplicialChain.toFinsetFinsupp_staircaseProd`). For a general `k`, both sides
are `k`-bilinear, and on two cells they are the images of the integral ones under the ring
homomorphism `ℤ →+* k` applied to the coefficients: a change of coefficients commutes with the
staircase product (`TauCeti.OrderedSimplicialChain.mapRange_staircaseProd`), since the staircase
chain of two cells has integer coefficients
(`AbstractSimplicialComplex.RealizationCell.mapRange_staircaseChain`), and it commutes with the
boundary (`TauCeti.OrderedSimplicialChain.boundary_mapRange`) and
with `LinearEquiv.cast` (`TauCeti.OrderedSimplicialChain.mapRange_cast`).

## Main results

* `TauCeti.OrderedSimplicialChain.boundary_staircaseProd`: the boundary formula when both factors
  have positive degree.
* `TauCeti.OrderedSimplicialChain.boundary_staircaseProd_of_left_zero`,
  `TauCeti.OrderedSimplicialChain.boundary_staircaseProd_of_right_zero`: the boundary formula when
  the first, respectively the second, factor has degree `0`.

## References

* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
-/

public section

noncomputable section

universe u

namespace TauCeti.OrderedSimplicialChain

open _root_.AbstractSimplicialComplex

variable {α β : Type u} [LinearOrder α] [LinearOrder β] {K : _root_.AbstractSimplicialComplex α}
  {L : _root_.AbstractSimplicialComplex β} {p q : ℕ}

/-- The boundary formula of `boundary_staircaseProd` with integer coefficients. -/
private theorem boundary_staircaseProd_int (x : OrderedSimplicialChain K ℤ (p + 1))
    (y : OrderedSimplicialChain L ℤ (q + 1)) :
    boundary ℤ (p + 1 + q) (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain _ ℤ) (by omega)
        (staircaseProd ℤ x y)) =
      LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain _ ℤ) (by omega)
          (staircaseProd ℤ (boundary ℤ p x) y) +
        (-1 : ℤ) ^ (p + 1) • staircaseProd ℤ x (boundary ℤ q y) := by
  apply toFinsetFinsupp_injective
  rw [toFinsetFinsupp_boundary, toFinsetFinsupp_cast, toFinsetFinsupp_staircaseProd,
    SymplecticGeometry.flagFaceSum_staircaseProd fun _ ↦ card_of_mem_support_toFinsetFinsupp x,
    map_add, map_zsmul, toFinsetFinsupp_cast, toFinsetFinsupp_staircaseProd,
    toFinsetFinsupp_staircaseProd, toFinsetFinsupp_boundary, toFinsetFinsupp_boundary]

/-- The boundary formula of `boundary_staircaseProd_of_left_zero` with integer coefficients. -/
private theorem boundary_staircaseProd_of_left_zero_int (x : OrderedSimplicialChain K ℤ 0)
    (y : OrderedSimplicialChain L ℤ (q + 1)) :
    boundary ℤ q (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain _ ℤ) (by omega)
        (staircaseProd ℤ x y)) =
      LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain _ ℤ) (by omega)
          (staircaseProd ℤ x (boundary ℤ q y)) := by
  apply toFinsetFinsupp_injective
  rw [toFinsetFinsupp_boundary, toFinsetFinsupp_cast, toFinsetFinsupp_staircaseProd,
    SymplecticGeometry.flagFaceSum_staircaseProd fun _ ↦ card_of_mem_support_toFinsetFinsupp x,
    flagFaceSum_toFinsetFinsupp_zero, map_zero, LinearMap.zero_apply, zero_add, pow_zero,
    one_smul, toFinsetFinsupp_cast, toFinsetFinsupp_staircaseProd, toFinsetFinsupp_boundary]

/-- The boundary formula of `boundary_staircaseProd_of_right_zero` with integer coefficients. -/
private theorem boundary_staircaseProd_of_right_zero_int (x : OrderedSimplicialChain K ℤ (p + 1))
    (y : OrderedSimplicialChain L ℤ 0) :
    boundary ℤ p (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain _ ℤ) (by omega)
        (staircaseProd ℤ x y)) =
      LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain _ ℤ) (by omega)
          (staircaseProd ℤ (boundary ℤ p x) y) := by
  apply toFinsetFinsupp_injective
  rw [toFinsetFinsupp_boundary, toFinsetFinsupp_cast, toFinsetFinsupp_staircaseProd,
    SymplecticGeometry.flagFaceSum_staircaseProd fun _ ↦ card_of_mem_support_toFinsetFinsupp x,
    flagFaceSum_toFinsetFinsupp_zero, map_zero, smul_zero, add_zero,
    toFinsetFinsupp_cast, toFinsetFinsupp_staircaseProd, toFinsetFinsupp_boundary]

variable {k : Type*} [CommRing k]

/-- The **boundary of the staircase product** of an ordered `(p + 1)`-chain `x` of `K` and an
ordered `(q + 1)`-chain `y` of `L`, with coefficients in a commutative ring `k`:
`∂ (x ⊠ y) = ∂ x ⊠ y + (-1) ^ (p + 1) • (x ⊠ ∂ y)`, with `⊠` the staircase product
`staircaseProd k` and `∂` the ordered simplicial boundary. The chains `x ⊠ y` and `∂ x ⊠ y`, of
degrees `(p + 1) + (q + 1)` and `p + (q + 1)`, are read in degrees `(p + 1 + q) + 1` and
`p + 1 + q` by `LinearEquiv.cast`. -/
theorem boundary_staircaseProd (x : OrderedSimplicialChain K k (p + 1))
    (y : OrderedSimplicialChain L k (q + 1)) :
    boundary k (p + 1 + q) (LinearEquiv.cast (R := k) (M := OrderedSimplicialChain _ k) (by omega)
        (staircaseProd k x y)) =
      LinearEquiv.cast (R := k) (M := OrderedSimplicialChain _ k) (by omega)
          (staircaseProd k (boundary k p x) y) +
        (-1 : k) ^ (p + 1) • staircaseProd k x (boundary k q y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx', smul_add]
    abel
  | single σ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero, smul_zero, add_zero]
    | add y y' hy hy' =>
      simp only [map_add, hy, hy', smul_add]
      abel
    | single τ b =>
      have h := congrArg (Finsupp.mapRange (Int.castRingHom k) (Int.castRingHom k).map_zero)
        (boundary_staircaseProd_int (K := K) (L := L) (Finsupp.single σ 1) (Finsupp.single τ 1))
      rw [Finsupp.mapRange_add (map_add _), ← boundary_mapRange, mapRange_cast,
        mapRange_cast, mapRange_staircaseProd, mapRange_staircaseProd, ← boundary_mapRange,
        Finsupp.mapRange_smul' _ ((-1 : k) ^ (p + 1)) _ fun z ↦ by simp,
        mapRange_staircaseProd, ← boundary_mapRange] at h
      simp only [Finsupp.mapRange_single, map_one] at h
      rw [← Finsupp.smul_single_one σ a, ← Finsupp.smul_single_one τ b]
      simp only [map_smul, LinearMap.smul_apply, h, smul_add, smul_comm _ ((-1 : k) ^ (p + 1))]

/-- The **boundary of the staircase product** of an ordered `0`-chain `x` of `K` and an ordered
`(q + 1)`-chain `y` of `L`, with coefficients in a commutative ring `k`: `∂ (x ⊠ y) = x ⊠ ∂ y`,
with `⊠` the staircase product `staircaseProd k` and `∂` the ordered simplicial boundary. The
chains `x ⊠ y` and `x ⊠ ∂ y`, of degrees `0 + (q + 1)` and `0 + q`, are read in degrees `q + 1`
and `q` by `LinearEquiv.cast`. -/
theorem boundary_staircaseProd_of_left_zero (x : OrderedSimplicialChain K k 0)
    (y : OrderedSimplicialChain L k (q + 1)) :
    boundary k q (LinearEquiv.cast (R := k) (M := OrderedSimplicialChain _ k) (by omega)
        (staircaseProd k x y)) =
      LinearEquiv.cast (R := k) (M := OrderedSimplicialChain _ k) (by omega)
          (staircaseProd k x (boundary k q y)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single σ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single τ b =>
      have h := congrArg (Finsupp.mapRange (Int.castRingHom k) (Int.castRingHom k).map_zero)
        (boundary_staircaseProd_of_left_zero_int (K := K) (L := L) (Finsupp.single σ 1)
          (Finsupp.single τ 1))
      rw [← boundary_mapRange, mapRange_cast, mapRange_cast, mapRange_staircaseProd,
        mapRange_staircaseProd, ← boundary_mapRange] at h
      simp only [Finsupp.mapRange_single, map_one] at h
      rw [← Finsupp.smul_single_one σ a, ← Finsupp.smul_single_one τ b]
      simp only [map_smul, LinearMap.smul_apply, h]

/-- The **boundary of the staircase product** of an ordered `(p + 1)`-chain `x` of `K` and an
ordered `0`-chain `y` of `L`, with coefficients in a commutative ring `k`: `∂ (x ⊠ y) = ∂ x ⊠ y`,
with `⊠` the staircase product `staircaseProd k` and `∂` the ordered simplicial boundary. The
chains `x ⊠ y` and `∂ x ⊠ y`, of degrees `(p + 1) + 0` and `p + 0`, are read in degrees `p + 1`
and `p` by `LinearEquiv.cast`. -/
theorem boundary_staircaseProd_of_right_zero (x : OrderedSimplicialChain K k (p + 1))
    (y : OrderedSimplicialChain L k 0) :
    boundary k p (LinearEquiv.cast (R := k) (M := OrderedSimplicialChain _ k) (by omega)
        (staircaseProd k x y)) =
      LinearEquiv.cast (R := k) (M := OrderedSimplicialChain _ k) (by omega)
          (staircaseProd k (boundary k p x) y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single σ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single τ b =>
      have h := congrArg (Finsupp.mapRange (Int.castRingHom k) (Int.castRingHom k).map_zero)
        (boundary_staircaseProd_of_right_zero_int (K := K) (L := L) (Finsupp.single σ 1)
          (Finsupp.single τ 1))
      rw [← boundary_mapRange, mapRange_cast, mapRange_cast, mapRange_staircaseProd,
        mapRange_staircaseProd, ← boundary_mapRange] at h
      simp only [Finsupp.mapRange_single, map_one] at h
      rw [← Finsupp.smul_single_one σ a, ← Finsupp.smul_single_one τ b]
      simp only [map_smul, LinearMap.smul_apply, h]

end TauCeti.OrderedSimplicialChain

end
