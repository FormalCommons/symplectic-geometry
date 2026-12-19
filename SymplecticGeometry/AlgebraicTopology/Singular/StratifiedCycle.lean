/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedLocalHomology
import SymplecticGeometry.Algebra.Homology.TotalComplex.DownNat
import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedExcision

/-!
# The map from the stratified chains to the relative chains, in homology

Let `M` be a manifold with boundary `(univ, B)` of dimension `d`, with a cell-like stratification
`σ : M → S` by a finite poset (`TauCeti.IsCellLike σ dim`), let `L` be coefficient lines on the
strata (`SymplecticGeometry.StratumLines`), let `p ∉ B`, and let `e t : L.line t ⟶ R`, for the
strata `t` of dimension `d`, satisfy the sign condition at `p`. This file studies, in homology,
the chain map `SymplecticGeometry.stratifiedChainsToPointCompl` from the stratified chains at `p`
to the relative chains of `(M, M \ {p})`, following the proof of Proposition 6.2.3 of Pardon.

Here the stratum of `p` is a top stratum: `dim (σ p) = d`. Then the stratified chains are
assembled from the column of index `0` of their double complex
(`SymplecticGeometry.stratifiedChainsHomologyIso`, with `i = 0`), and that column is the chains
of `σ p` alone. Under this identification, the map that `stratifiedChainsToPointCompl` induces in
homology is the map induced by the inclusion of pairs `(M^{≤σ p}, M^{≤σ p} \ {p}) ⟶ (M, M \ {p})`
with `e (σ p)` on the coefficients
(`SymplecticGeometry.stratifiedChainsHomologyIso_hom_homologyMap_stratifiedChainsToPointCompl`).
No sign appears, since the column has index `0`.

If moreover `e (σ p)` is an isomorphism, the inclusion of pairs is an excision in every degree
(`SymplecticGeometry.isIso_homologyMap_stratumChainsToPair_of_dim_eq`), so
`stratifiedChainsToPointCompl` is a quasi-isomorphism
(`SymplecticGeometry.quasiIso_stratifiedChainsToPointCompl_of_dim_eq`). This is the base case of
the induction in Pardon's proof of Proposition 6.2.3. As the identification above holds in every
degree `j`, the degrees other than `d` need no argument of their own.

The proof compares the augmentation `HomologicalComplex₂.totalAugmentation`, of which
`stratifiedChainsToPointCompl` is an instance, with the projection
`HomologicalComplex₂.totalToExtendOfDToEqZero` onto the column `0`, which induces the inverse of
`stratifiedChainsHomologyIso` (`HomologicalComplex₂.homologyMap_totalAugmentation`,
`SymplecticGeometry.stratifiedChainsHomologyIso_inv_eq`). On that column, the map to the relative
chains is the projection onto the summand of `σ p` followed by the map of the chains of `σ p`
(`SymplecticGeometry.stratifiedChainsColumnZeroToPointCompl_eq_of_dim_eq`): this projection is
the isomorphism `SymplecticGeometry.stratifiedChainsColumnIsoStratumChains` of the column with
the chains of `σ p`, whose inverse is the inclusion of that summand.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and Proposition 6.2.3
  ][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] {M : Type w} [TopologicalSpace M] {σ : M → S} (p : M)
  [Finite S] (L : StratumLines σ dim C) (d : ℤ) {R : C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- When the stratum of `p` has dimension `d`, the map `stratifiedChainsColumnZeroToPointCompl`
from the column of index `0` to the relative chains of `(M, M \ {p})` is the projection onto the
summand of `σ p`, followed by the map from the chains of `σ p` along the inclusion of pairs, for
`e (σ p)`: the chains of the other strata of dimension `d` vanish. -/
theorem stratifiedChainsColumnZeroToPointCompl_eq_of_dim_eq (h : TauCeti.IsCellLike σ dim)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (hp : dim (σ p) = d) :
    stratifiedChainsColumnZeroToPointCompl p L d e =
      biproduct.π (fun t : {t : S // dim t = d - ↑(0 : ℕ)} ↦
          stratumChains C σ p (L.line t.val) t.val) ⟨σ p, by simpa using hp⟩ ≫
        stratumChainsToPair p
          (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic (σ p)))
          (e (σ p) hp) := by
  have hi : ((0 : ℕ) : ℤ) = d - dim (σ p) := by simp [hp]
  rw [← stratifiedChainsColumnIsoStratumChains_hom p L d h 0 hi, ← Iso.inv_comp_eq,
    stratifiedChainsColumnIsoStratumChains_inv, ι_stratifiedChainsColumnZeroToPointCompl]

variable {p}

/-- **The degree-`j` map at a point of a top stratum.** Let `M` be a manifold with boundary
`(univ, B)` of dimension `d` with a cell-like stratification by a finite poset, let `p ∉ B` lie in
a stratum of dimension `d`, and let `e t : L.line t ⟶ R` satisfy the sign condition at `p`. Under
the identification `stratifiedChainsHomologyIso` of the homology of the chains of `σ p` in degree
`j` with that of the stratified chains in degree `0 + j`, the map that
`stratifiedChainsToPointCompl` induces in homology is the map induced by the inclusion of pairs
`(M^{≤σ p}, M^{≤σ p} \ {p}) ⟶ (M, M \ {p})` with `e (σ p)` on the coefficients, followed by the
identification of the degrees `j` and `0 + j` (`eqToHom`, as `0 + j` is not `j` by definition). This
is a step of Pardon's proof of Proposition 6.2.3. -/
theorem stratifiedChainsHomologyIso_hom_homologyMap_stratifiedChainsToPointCompl
    (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    (hpB : p ∉ B) (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e)
    (hp : dim (σ p) = d) (j : ℕ) :
    (stratifiedChainsHomologyIso p L d h 0 j (by omega)).hom ≫
        HomologicalComplex.homologyMap (stratifiedChainsToPointCompl p L d h hM hpB e he)
          (0 + j) =
      HomologicalComplex.homologyMap (stratumChainsToPair p
          (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic (σ p)))
          (e (σ p) hp)) j ≫
        eqToHom (by rw [zero_add]) := by
  have hd := stratifiedChainsDoubleComplex_d_eq_zero p L d h (i := 0) (by omega)
  -- The same identity for any degree `n` equal to `j`: once `n` is replaced by `j`, the
  -- identification of the degrees is the identity.
  have key (n : ℕ) (hn : (ComplexShape.embeddingDownNatAdd 0).f j = n) :
      HomologicalComplex.homologyMap
          ((stratifiedChainsDoubleComplex p L d h).totalToExtendOfDToEqZero 0 hd) n ≫
        (((stratifiedChainsDoubleComplex p L d h).X 0).extendHomologyIso
          (ComplexShape.embeddingDownNatAdd 0) hn).hom ≫
        HomologicalComplex.homologyMap ((stratifiedChainsDoubleComplexXIso p L d h 0).hom ≫
          biproduct.π (fun t : {t : S // dim t = d - ↑(0 : ℕ)} ↦
            stratumChains C σ p (L.line t.val) t.val) ⟨σ p, by simpa using hp⟩ ≫
          stratumChainsToPair p
            (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic (σ p)))
            (e (σ p) hp)) j =
        HomologicalComplex.homologyMap (stratifiedChainsToPointCompl p L d h hM hpB e he) n ≫
          eqToHom (by rw [← hn, ComplexShape.embeddingDownNatAdd_f, add_zero]) := by
    obtain rfl : j = n := by simpa using hn
    rw [eqToHom_refl, Category.comp_id, stratifiedChainsToPointCompl_def,
      HomologicalComplex₂.homologyMap_totalAugmentation _ hd,
      stratifiedChainsColumnZeroToPointCompl_eq_of_dim_eq p L d h e hp]
  rw [← Iso.eq_inv_comp, stratifiedChainsHomologyIso_inv_eq]
  rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp_assoc, Category.assoc,
    reassoc_of% (key (0 + j) (by simp)), eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **The map to the relative chains is a quasi-isomorphism at a point of a top stratum.** Let
`M` be a manifold with boundary `(univ, B)` of dimension `d` with a cell-like stratification by a
finite poset, let `p ∉ B` lie in a stratum of dimension `d`, and let `e t : L.line t ⟶ R`
satisfy the sign condition at `p`, with `e (σ p)` an isomorphism. Then the chain map
`stratifiedChainsToPointCompl` from the stratified chains at `p` to the relative chains of
`(M, M \ {p})` with coefficients in `R` is a quasi-isomorphism. This is the base case, where the
stratum of `p` is a top stratum, of the induction in Pardon's proof of Proposition 6.2.3. -/
theorem quasiIso_stratifiedChainsToPointCompl_of_dim_eq (h : TauCeti.IsCellLike σ dim)
    {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e)
    (hp : dim (σ p) = d) [IsIso (e (σ p) hp)] :
    QuasiIso (stratifiedChainsToPointCompl p L d h hM hpB e he) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := isIso_homologyMap_stratumChainsToPair_of_dim_eq h hM hp (e (σ p) hp) n
  -- The identification `stratifiedChainsHomologyIso` lands in degree `0 + n`.
  have : IsIso ((stratifiedChainsHomologyIso p L d h 0 n (by omega)).hom ≫
      HomologicalComplex.homologyMap (stratifiedChainsToPointCompl p L d h hM hpB e he)
        (0 + n)) := by
    rw [stratifiedChainsHomologyIso_hom_homologyMap_stratifiedChainsToPointCompl L d h hM hpB e
      he hp n]
    infer_instance
  have := IsIso.of_isIso_comp_left (stratifiedChainsHomologyIso p L d h 0 n _).hom
    (HomologicalComplex.homologyMap (stratifiedChainsToPointCompl p L d h hM hpB e he) (0 + n))
  rwa [zero_add] at this

end SymplecticGeometry

end
