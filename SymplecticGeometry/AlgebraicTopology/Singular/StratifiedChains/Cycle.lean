/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CoboundaryPath
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedLocalHomology
import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.LocalHomology
import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedCycle
import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedExcision
import SymplecticGeometry.AlgebraicTopology.Singular.StratumCollarSuspension
import SymplecticGeometry.Topology.Stratification.CellLike

/-!
# The map at an interior point, read on the chains of its stratum

Let `M` be a Hausdorff manifold with boundary `(univ, B)` of dimension `d`, with a cell-like
stratification `σ : M → S` by a finite poset, coefficient lines `L` on its strata, and a point
`p ∉ B`. This file shows `SymplecticGeometry.exists_stratifiedCycle`: there are a stratum `t` of
dimension `d` above `σ p`, a chain of strata from `σ p` to `t` in which each dimension is one more
than the one before (a path in `SymplecticGeometry.DimStep dim`), signs `ε j = ±1` and
isomorphisms `Φ j m : Hⱼ(M^{≤σ p}, M^{≤σ p} \ {p}; R) ≅ Hₘ(M, M \ {p}; R)` for `i + j = m`, where
`i = d - dim (σ p)`, such that for all morphisms `e s : L.line s ⟶ R` on the strata of dimension
`d` that satisfy the sign condition at `p`, the map that
`SymplecticGeometry.stratifiedChainsToPointCompl` induces in homology, read on the chains of `σ p`
through `SymplecticGeometry.stratifiedChainsHomologyIso`, is `ε j` times the map induced by the
composite of the coboundaries along the chain (`SymplecticGeometry.StratumLines.coboundaryPath`)
followed by `e t` on the coefficients, followed by `Φ j m`. Neither `ε` nor `Φ` depends on `e`.

In degree `j = dim (σ p)`, the homology of the chains of `σ p` is the local homology of the
closed stratum `M^{≤σ p}` at `p` in its top degree, and the statement says that the map sends it,
up to the sign and the coefficients, isomorphically onto the local homology of `M` at `p` in degree
`d`: this is the cycle of Pardon's proof of Proposition 6.2.3 whose image generates the local
homology, stated in a general abelian category.

The proof is Pardon's induction on the codimension `i` of the stratum of `p`. If `i = 0`, this is
`SymplecticGeometry.stratifiedChainsHomologyIso_hom_homologyMap_stratifiedChainsToPointCompl`,
with the excision `SymplecticGeometry.isIso_homologyMap_stratumChainsToPair_of_dim_eq` as `Φ`.
Otherwise a stratum `t > σ p` of dimension `d` exists (`TauCeti.IsCellLike.exists_le_and_dim_eq`),
with
collar data of `M^{<t}` in `M^{≤t}` at `p` (`TauCeti.IsCellLike.exists_collarChartData`), and
`CollarChartData.stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToPointCompl`
reduces the statement for `M` to the one for the boundary `M^{<t}`, a manifold without boundary
of dimension `d - 1` stratified by `Iio t`, with the coboundaries into the line of `t` followed by
`e t` as coefficients. So the induction runs over all spaces, posets, lines and coefficients at
once. The chain for `M^{<t}`, read in `S`
(`SymplecticGeometry.StratumLines.restrictPreimage_coboundaryPath`), followed by the arrow into
`t`, is the chain for `M`; the chains of `σ p` in `M` and in `M^{<t}` agree through
`SymplecticGeometry.stratumChainsRestrictPreimageIso`, compatibly with maps of coefficients.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set HomologicalComplex TauCeti

universe w v u

namespace SymplecticGeometry

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The statement of `exists_stratifiedCycle` for every space, poset, lines and point at once, by
induction on the codimension `n` of the stratum of the point. -/
private theorem exists_stratifiedCycle_aux (n : ℕ) :
    ∀ {S : Type} [PartialOrder S] [Finite S] {dim : S → ℤ} {M : Type w} [TopologicalSpace M]
      [T2Space M] {σ : M → S} (p : M) (L : StratumLines σ dim C) (d : ℤ)
      (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
      (hpB : p ∉ B) (hn : (n : ℤ) = d - dim (σ p)),
      ∃ (t : S) (ht : dim t = d) (P : Quiver.Path (DimStep.of dim (σ p)) (DimStep.of dim t))
        (ε : ℕ → ℤ) (Φ : ∀ j m, n + j = m →
          ((stratumChains C σ p R (σ p)).homology j ≅
            ((TopPair.ofSubset ({p}ᶜ : Set (TopCat.of M))).singularChainComplex R).homology m)),
        (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) (j m : ℕ)
          (hm : n + j = m),
          (stratifiedChainsHomologyIso p L d h n j m hn hm).hom ≫
              homologyMap (stratifiedChainsToPointCompl p L d h hM hpB e he ≫
                eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) m =
            ε j • (homologyMap (((TopPair.singularChainComplexFunctor C).map
                ((L.coboundaryPath P).hom ≫ e t ht)).app _) j ≫ (Φ j m hm).hom) := by
  induction n with
  | zero =>
    intro S _ _ dim M _ _ σ p L d h B hM hpB hn
    have hp : dim (σ p) = d := by omega
    let g := TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic (σ p))
    have hiso (m : ℕ) := isIso_homologyMap_stratumChainsToPair_of_dim_eq h hM hp (𝟙 R) m
    refine ⟨σ p, hp, .nil, fun _ ↦ 1,
      fun j m hm ↦ asIso (homologyMap (stratumChainsToPair p g (𝟙 R)) j) ≪≫
        homologyMapIso (eqToIso (TopPair.singularChainComplexFunctor_obj_obj _ _)) j ≪≫
        eqToIso (by congr 1; omega),
      fun _ ↦ .inl rfl, fun e he j m hm ↦ ?_⟩
    obtain rfl : m = j := by omega
    rw [homologyMap_comp, ← Category.assoc,
      stratifiedChainsHomologyIso_hom_homologyMap_stratifiedChainsToPointCompl L d h hM hpB e he hp,
      one_smul]
    simp only [StratumLines.coboundaryPath_nil, Iso.refl_hom, Category.id_comp, Iso.trans_hom,
      asIso_hom, homologyMapIso_hom, eqToIso_refl, Category.comp_id, eqToIso.hom,
      stratumChainsToPair_def, homologyMap_comp, Category.assoc, g]
    rw [(TopPair.singularChainComplexFunctor C).map_id R, NatTrans.id_app, homologyMap_id,
      Category.id_comp]
  | succ n ih =>
    intro S _ _ dim M _ _ σ p L d h B hM hpB hn
    obtain ⟨t, hpt, htd⟩ := h.exists_le_and_dim_eq hM p
    have hlt : σ p < t := hpt.lt_of_ne (by rintro rfl; omega)
    obtain ⟨k, -, ⟨c⟩⟩ := h.exists_collarChartData hM hpB hlt htd
    let p' : σ ⁻¹' Iio t := ⟨p, hlt⟩
    -- The stratum of `p'` in `M^{<t}` is that of `p` by definition, hence the `change`s below.
    obtain ⟨t', ht', P', ε', Φ', hε', H'⟩ := ih p' (L.restrictPreimage (Iio t)) (dim t - 1)
      (h.restrictPreimage (IsLowerSet.Iio t)) (h.isManifoldBoundaryPair_univ_preimage_Iio t)
      (notMem_empty p') (by change (n : ℤ) = dim t - 1 - dim (σ p); omega)
    -- The chain for `M^{<t}`, read in `S`, followed by the arrow from `t'` to `t`.
    let P₁ : Quiver.Path (DimStep.of dim (σ p)) (DimStep.of dim (t' : S)) :=
      (DimStep.map Subtype.val (Subtype.val_strictMono _) fun _ ↦ rfl).mapPath P'
    have hP₁ : L.coboundaryPath P₁ = (L.restrictPreimage (Iio t)).coboundaryPath P' :=
      (L.restrictPreimage_coboundaryPath _ P').symm
    let P : Quiver.Path (DimStep.of dim (σ p)) (DimStep.of dim t) :=
      P₁.cons (DimStep.homMk (a := DimStep.of dim (t' : S)) (b := DimStep.of dim t) t'.property
        (by change dim t = dim (t' : S) + 1; have : dim (t' : S) = dim t - 1 := ht'; omega))
    let ρ := stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p' R ⟨σ p, hlt⟩
    refine ⟨t, htd, P, fun j ↦ (-1) ^ (n + j + 1) * ε' j,
      fun j m hm ↦ homologyMapIso ρ.symm j ≪≫ Φ' j (n + j) rfl ≪≫
        c.localHomologyIso R (n + j) ≪≫ eqToIso (by congr 1; omega),
      fun j ↦ ?_, fun e he j m hm ↦ ?_⟩
    · rcases hε' j with h₁ | h₁ <;> rcases neg_one_pow_eq_or ℤ (n + j + 1) with h₂ | h₂ <;>
        simp [h₁, h₂]
    obtain rfl : m = n + j + 1 := by omega
    have H := H' (fun s hs ↦ L.coboundaryToTop t s hs ≫ e t htd)
      ((L.isTopSignCompatible_coboundaryToTop t p').comp (e t htd)) j (n + j) rfl
    rw [c.stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToPointCompl p' L h hM
      hpB htd e he (i := n) (by change (n : ℤ) + 1 = dim t - dim (σ p); omega) j]
    have hcoef : ((L.restrictPreimage (Iio t)).coboundaryPath P').hom ≫
        L.coboundaryToTop t t' ht' ≫ e t htd = (L.coboundaryPath P).hom ≫ e t htd := by
      simp only [P, StratumLines.coboundaryPath_cons, hP₁, StratumLines.coboundaryToTop_def]
      exact (Category.assoc _ _ _).symm
    have hnat : homologyMap (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p' (L.line (σ p))
          ⟨σ p, hlt⟩).inv j ≫ homologyMap (((TopPair.singularChainComplexFunctor C).map
            ((L.coboundaryPath P).hom ≫ e t htd)).app _) j =
        homologyMap (((TopPair.singularChainComplexFunctor C).map
            ((L.coboundaryPath P).hom ≫ e t htd)).app _) j ≫ homologyMap ρ.inv j := by
      rw [stratumChainsAlongRestrictPreimageIso_inv, stratumChainsAlongRestrictPreimageIso_inv,
        ← homologyMap_comp, ← homologyMap_comp, NatTrans.naturality]
    simp only [hcoef] at H
    -- The local homology of `M^{<t}` at `p` is the homology of its relative chains only up to
    -- unfolding, so `H` is applied as a term.
    refine Eq.trans (congrArg (_ • ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))
      ((congrArg (fun φ ↦ (-1 : ℤ) ^ (n + j + 1) • (_ ≫ φ ≫ (c.localHomologyIso R (n + j)).hom))
        H).trans ?_)
    beta_reduce
    rw [Preadditive.zsmul_comp]
    refine (congrArg (_ • ·) (Preadditive.comp_zsmul _ _ _)).trans ?_
    rw [smul_smul]
    congr 1
    simp only [Iso.trans_hom, homologyMapIso_hom, Iso.symm_hom, eqToIso_refl,
      ← reassoc_of% hnat]
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm


variable {S : Type} [PartialOrder S] [Finite S] {dim : S → ℤ} {M : Type w} [TopologicalSpace M]
  [T2Space M] {σ : M → S} (p : M) (L : StratumLines σ dim C) (d : ℤ)

/-- **The cycle at an interior point, built stratum by stratum.** Let `M` be a Hausdorff manifold
with boundary `(univ, B)` of dimension `d` with a cell-like stratification `σ` by a finite poset
and coefficient lines `L`, let `p ∉ B`, and let `i = d - dim (σ p)`. There are a stratum `t` of
dimension `d`, a chain of strata `P` from `σ p` to `t` in which each dimension is one more than
the one before, signs `ε j = ±1` and isomorphisms
`Φ j m : Hⱼ(M^{≤σ p}, M^{≤σ p} \ {p}; R) ≅ Hₘ(M, M \ {p}; R)` for `i + j = m`, none of which
depends on `e`, such that for every family `e t : L.line t ⟶ R` on the strata of dimension `d`
satisfying the sign condition at `p`, the map induced in degree `m` by
`stratifiedChainsToPointCompl`, read on the chains of `σ p` through
`stratifiedChainsHomologyIso`, is `ε j` times the map induced by the coefficients
`(L.coboundaryPath P).hom ≫ e t`, followed by `Φ j m`.

For `j = dim (σ p)` and `m = d` this is Pardon's cycle of the proof of Proposition 6.2.3, whose
image generates the local homology `H_d(M, M \ {p})`, stated through the map it induces in
homology, as befits a general abelian category of coefficients. The isomorphisms `Φ` are the
excision of the base case and the isomorphisms `CollarChartData.localHomologyIso` of the steps,
for collar data that the proof chooses. -/
theorem exists_stratifiedCycle (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B) {i : ℕ}
    (hi : (i : ℤ) = d - dim (σ p)) :
    ∃ (t : S) (ht : dim t = d) (P : Quiver.Path (DimStep.of dim (σ p)) (DimStep.of dim t))
      (ε : ℕ → ℤ) (Φ : ∀ j m, i + j = m →
        ((stratumChains C σ p R (σ p)).homology j ≅
          ((TopPair.ofSubset ({p}ᶜ : Set (TopCat.of M))).singularChainComplex R).homology m)),
      (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e) (j m : ℕ)
        (hm : i + j = m),
        (stratifiedChainsHomologyIso p L d h i j m hi hm).hom ≫
            homologyMap (stratifiedChainsToPointCompl p L d h hM hpB e he ≫
              eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _)) m =
          ε j • (homologyMap (((TopPair.singularChainComplexFunctor C).map
              ((L.coboundaryPath P).hom ≫ e t ht)).app _) j ≫ (Φ j m hm).hom) :=
  exists_stratifiedCycle_aux R i p L d h hM hpB hi

end SymplecticGeometry

end
