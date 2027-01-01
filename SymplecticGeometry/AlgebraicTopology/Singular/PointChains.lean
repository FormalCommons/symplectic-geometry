/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Point

/-!
# The singular chains of a point, on elements

Let `P` be a one-point space and `R` a ring. In each degree `n`, the singular simplicial set of
`P` has a single simplex, the constant one (`TopCat.uniqueToSSetObj`), so the module of singular
`n`-chains of `P` with coefficients in `R` is free of rank one on the chain
`SymplecticGeometry.pointSingularChain R P n` of that simplex. Tau Ceti identifies the singular
chain complex of `P` with the alternating constant complex on the coefficients
(`TauCeti.pointSingularChainIsoAlternatingConst`); this file reads that identification on
elements.

## Main declarations

* `SymplecticGeometry.pointSingularChain R P n`: the chain of the constant `n`-simplex of `P`, with
  coefficient `1`.
* `SymplecticGeometry.pointSingularChainsEquiv R P n`: the linear isomorphism between the
  singular `n`-chains of `P` and `R`, sending the chain of the simplex with coefficient `a` to `a`.
* `SymplecticGeometry.restrictScalarsChainMap_f_pointSingularChainsEquiv_symm` and
  `SymplecticGeometry.pointSingularChainsEquiv_restrictScalarsChainMap_f`: under this
  isomorphism, the change of coefficients along a ring homomorphism `f` is `f`.
* `SymplecticGeometry.existsUnique_eq_smul_pointSingularChain`: every `n`-chain of `P` is
  `r • pointSingularChain R P n` for a unique `r : R`.
* `SymplecticGeometry.pointSingularChains_d_pointSingularChain`: the differential from degree
  `n + 1` to degree `n` sends the constant simplex to the constant simplex when `n + 1` is even,
  and to `0` when it is odd.
* `SymplecticGeometry.pointSingularChains_d_one_zero`: the differential from degree `1` to degree
  `0` vanishes.
* `SymplecticGeometry.pointSingularChains_d_two_one_smul`,
  `SymplecticGeometry.bijective_pointSingularChains_d`: the differential from degree `2` to degree
  `1` sends `r • pointSingularChain R P 2` to `r • pointSingularChain R P 1`, and, more generally,
  the differential out of each positive even degree is bijective.
* `SymplecticGeometry.singularChains_map_eq_zero_of_d_eq_zero`: so a chain of a positive even
  degree pushed forward from `P` to any space vanishes when its boundary does.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.1, the homology of a point.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti
open scoped Simplicial

universe u

namespace TopCat

/-- The singular simplicial set of a one-point space has a single simplex in each degree, the
constant one. -/
instance uniqueToSSetObj (P : TopCat.{u}) [Unique P] (n : SimplexCategoryᵒᵖ) :
    Unique ((toSSet.obj P).obj n) :=
  letI := Unique.mk' C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), P)
  (P.toSSetObjEquiv n).unique

end TopCat

namespace SymplecticGeometry

variable (R : Type u) [Ring R] (P : TopCat.{u}) [Unique P]

/-- The singular `n`-chain of a one-point space `P` given by its unique, constant, `n`-simplex
with coefficient `1`. -/
def pointSingularChain (n : ℕ) : ((singularChains R).obj P).X n :=
  simplexChain default 1

theorem pointSingularChain_def (n : ℕ) :
    pointSingularChain R P n = simplexChain default 1 :=
  (rfl)

/-- The chain of any singular `n`-simplex of a one-point space, with coefficient `a`, is
`a • pointSingularChain R P n`. -/
theorem simplexChain_eq_smul_pointSingularChain {n : ℕ} (σ : (TopCat.toSSet.obj P) _⦋n⦌)
    (a : R) : simplexChain σ a = a • pointSingularChain R P n := by
  rw [pointSingularChain_def, Subsingleton.elim σ default, simplexChain_eq_smul]

/-- The singular `n`-chains of a one-point space `P` with coefficients in `R` are isomorphic to
`R`: the degree-`n` component of `TauCeti.pointSingularChainIsoAlternatingConst`. -/
def pointSingularChainsEquiv (n : ℕ) : ((singularChains R).obj P).X n ≃ₗ[R] R :=
  ((HomologicalComplex.eval _ _ n).mapIso
    (pointSingularChainIsoAlternatingConst (ModuleCat.of R R) P)).toLinearEquiv

variable {R P}

/-- The isomorphism `pointSingularChainsEquiv` is the degree-`n` component of
`TauCeti.pointSingularChainIsoAlternatingConst`. -/
theorem pointSingularChainsEquiv_apply {n : ℕ} (x : ((singularChains R).obj P).X n) :
    pointSingularChainsEquiv R P n x =
      ((pointSingularChainIsoAlternatingConst (ModuleCat.of R R) P).hom.f n).hom x :=
  (rfl)

/-- The isomorphism `pointSingularChainsEquiv` sends the chain of a simplex with coefficient `a`
to `a`. -/
@[simp]
theorem pointSingularChainsEquiv_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj P) _⦋n⦌) (a : R) :
    pointSingularChainsEquiv R P n (simplexChain σ a) = a :=
  congrArg (fun f ↦ ModuleCat.Hom.hom f a)
    (ιChainComplex_pointSingularChainIsoAlternatingConst_hom_f (ModuleCat.of R R) P n σ)

variable (R P) in
/-- The isomorphism `pointSingularChainsEquiv` sends the chain of the constant simplex to `1`. -/
@[simp]
theorem pointSingularChainsEquiv_pointSingularChain (n : ℕ) :
    pointSingularChainsEquiv R P n (pointSingularChain R P n) = 1 :=
  pointSingularChainsEquiv_simplexChain _ _

/-- The inverse of `pointSingularChainsEquiv` sends `a` to `a • pointSingularChain R P n`. -/
@[simp]
theorem pointSingularChainsEquiv_symm_apply (n : ℕ) (a : R) :
    (pointSingularChainsEquiv R P n).symm a = a • pointSingularChain R P n := by
  rw [LinearEquiv.symm_apply_eq, map_smul, pointSingularChainsEquiv_pointSingularChain,
    smul_eq_mul, mul_one]

/-- Every singular `n`-chain `x` of a one-point space is `r • pointSingularChain R P n`, with
`r = pointSingularChainsEquiv R P n x`. -/
theorem eq_smul_pointSingularChain {n : ℕ} (x : ((singularChains R).obj P).X n) :
    x = pointSingularChainsEquiv R P n x • pointSingularChain R P n := by
  rw [← pointSingularChainsEquiv_symm_apply, LinearEquiv.symm_apply_apply]

section RestrictScalars

variable {S : Type u} [Ring S] (f : R →+* S)

/-- The change of coefficients along a ring homomorphism `f : R →+* S`
(`SSet.restrictScalarsChainMap` along `ModuleCat.unitToRestrictScalars f`) sends the `n`-chain
of a one-point space with coefficient `a` to the `n`-chain with coefficient `f a`. -/
theorem restrictScalarsChainMap_f_pointSingularChainsEquiv_symm (n : ℕ) (a : R) :
    (SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) (TopCat.toSSet.obj P)).f n
      ((pointSingularChainsEquiv R P n).symm a) = (pointSingularChainsEquiv S P n).symm (f a) := by
  rw [pointSingularChainsEquiv_symm_apply, pointSingularChainsEquiv_symm_apply,
    ← simplexChain_eq_smul_pointSingularChain R P default,
    ← simplexChain_eq_smul_pointSingularChain S P default,
    TopCat.restrictScalarsChainMap_f_simplexChain]

/-- The coefficient of the change of coefficients of an `n`-chain `x` of a one-point space, along
a ring homomorphism `f : R →+* S`, is the image under `f` of the coefficient of `x`. -/
theorem pointSingularChainsEquiv_restrictScalarsChainMap_f {n : ℕ}
    (x : ((singularChains R).obj P).X n) :
    pointSingularChainsEquiv S P n
        ((SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f)
          (TopCat.toSSet.obj P)).f n x) = f (pointSingularChainsEquiv R P n x) := by
  rw [← LinearEquiv.apply_symm_apply (pointSingularChainsEquiv S P n) (f _),
    ← restrictScalarsChainMap_f_pointSingularChainsEquiv_symm, LinearEquiv.symm_apply_apply]

end RestrictScalars

/-- Two multiples of the chain of the constant simplex of a one-point space agree only when
their coefficients do. -/
theorem smul_pointSingularChain_inj {n : ℕ} {r s : R} :
    r • pointSingularChain R P n = s • pointSingularChain R P n ↔ r = s := by
  simp only [← pointSingularChainsEquiv_symm_apply, EmbeddingLike.apply_eq_iff_eq]

/-- Every singular `n`-chain of a one-point space is `r • pointSingularChain R P n` for a unique
`r : R`. -/
theorem existsUnique_eq_smul_pointSingularChain {n : ℕ} (x : ((singularChains R).obj P).X n) :
    ∃! r : R, x = r • pointSingularChain R P n :=
  ⟨_, eq_smul_pointSingularChain x, fun _ h ↦
    smul_pointSingularChain_inj.1 (h.symm.trans (eq_smul_pointSingularChain x))⟩

/-- Under `pointSingularChainsEquiv`, the differential of the singular chains of a one-point space
from degree `n + 1` to degree `n` is the identity of `R` when `n + 1` is even and `0` when it is
odd. -/
theorem pointSingularChainsEquiv_d {n : ℕ} (x : ((singularChains R).obj P).X (n + 1)) :
    pointSingularChainsEquiv R P n (((singularChains R).obj P).d (n + 1) n x) =
      if Even (n + 1) then pointSingularChainsEquiv R P (n + 1) x else 0 := by
  rw [pointSingularChainsEquiv_apply, pointSingularChainsEquiv_apply]
  -- `singularChains R` is by definition the simplicial chain complex of `TopCat.toSSet`, the
  -- source of Tau Ceti's isomorphism, so its commutation with the differentials applies to `x`.
  refine (congrArg (fun g ↦ g.hom x)
    ((pointSingularChainIsoAlternatingConst (ModuleCat.of R R) P).hom.comm (n + 1) n)).symm.trans ?_
  split_ifs with hn
  · have hd : (ChainComplex.alternatingConst.obj (ModuleCat.of R R)).d (n + 1) n = 𝟙 _ := by
      simp [ChainComplex.alternatingConst, hn]
    rw [hd, Category.comp_id]
  · have hd : (ChainComplex.alternatingConst.obj (ModuleCat.of R R)).d (n + 1) n = 0 := by
      simp [ChainComplex.alternatingConst, hn]
    rw [hd, Limits.comp_zero, ModuleCat.hom_zero]
    -- The zero map is stated on Tau Ceti's complex, which is `singularChains R` by definition.
    exact LinearMap.zero_apply (M := ((singularChains R).obj P).X (n + 1)) x

/-- The differential of the singular chains of a one-point space from degree `1` to degree `0`
vanishes: the two faces of a `1`-simplex are the same point. -/
theorem pointSingularChains_d_one_zero (x : ((singularChains R).obj P).X 1) :
    ((singularChains R).obj P).d 1 0 x = 0 :=
  (pointSingularChainsEquiv R P 0).injective (by
    rw [pointSingularChainsEquiv_d, map_zero, ite_eq_right_iff]
    exact fun h => absurd h Nat.not_even_one)

/-- The differential of the singular chains of a one-point space from degree `n + 1` to degree
`n` sends the constant `(n + 1)`-simplex to the constant `n`-simplex when `n + 1` is even, and to
`0` when `n + 1` is odd: it is the alternating sum of `n + 2` equal faces. -/
@[simp]
theorem pointSingularChains_d_pointSingularChain (n : ℕ) :
    ((singularChains R).obj P).d (n + 1) n (pointSingularChain R P (n + 1)) =
      if Even (n + 1) then pointSingularChain R P n else 0 := by
  rw [eq_smul_pointSingularChain (((singularChains R).obj P).d (n + 1) n _),
    pointSingularChainsEquiv_d, pointSingularChainsEquiv_pointSingularChain]
  split_ifs <;> simp

/-- The differential of the singular chains of a one-point space from degree `2` to degree `1`
sends `r • pointSingularChain R P 2` to `r • pointSingularChain R P 1`. -/
theorem pointSingularChains_d_two_one_smul (r : R) :
    ((singularChains R).obj P).d 2 1 (r • pointSingularChain R P 2) =
      r • pointSingularChain R P 1 := by
  simp

/-- The differential of the singular chains of a one-point space out of a positive even degree
`n + 1` is bijective. In particular every `1`-chain of a point is the boundary of a unique
`2`-chain. -/
theorem bijective_pointSingularChains_d {n : ℕ} (hn : Even (n + 1)) :
    Function.Bijective (((singularChains R).obj P).d (n + 1) n) :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_pointSingularChainComplex_d (ModuleCat.of R R) P (n + 1) hn n.succ_ne_zero)

/-- **A chain pushed forward from a point is determined by its boundary.** For a one-point space
`P`, a map `c : P ⟶ Z` and an `(n + 1)`-chain `x` of `P` with `n + 1` even, if the pushforward of
`x` along `c` is a cycle, it is zero. The map `c` has a left inverse, so the boundary of `x` is
zero, and the differential of the chains of a point out of an even positive degree is
injective. -/
theorem singularChains_map_eq_zero_of_d_eq_zero {Z : TopCat.{u}} (c : P ⟶ Z) {n : ℕ}
    (hn : Even (n + 1)) {x : ((singularChains R).obj P).X (n + 1)}
    (h : ((singularChains R).obj Z).d (n + 1) n (((singularChains R).map c).f (n + 1) x) = 0) :
    ((singularChains R).map c).f (n + 1) x = 0 := by
  have hc : c ≫ TopCat.ofHom (ContinuousMap.const Z (default : P)) = 𝟙 P := by
    ext; exact Subsingleton.elim _ _
  have hx : ((singularChains R).obj P).d (n + 1) n x = 0 := by
    have := congrArg (((singularChains R).map
      (TopCat.ofHom (ContinuousMap.const Z (default : P)))).f n) h
    rwa [map_zero, ← ModuleCat.comp_apply, ← HomologicalComplex.Hom.comm, ModuleCat.comp_apply,
      ← ModuleCat.comp_apply (((singularChains R).map c).f (n + 1)),
      ← HomologicalComplex.comp_f, ← Functor.map_comp, hc, CategoryTheory.Functor.map_id,
      HomologicalComplex.id_f, ModuleCat.id_apply] at this
  rw [(bijective_pointSingularChains_d hn).1 (hx.trans (map_zero _).symm), map_zero]

end SymplecticGeometry

end
