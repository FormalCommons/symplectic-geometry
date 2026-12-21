/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.BoundaryPointChains
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CoboundaryPath
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedLocalHomology
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldBoundaryPair
import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.BoundaryPoint
import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.CollarSegment.LocalHomology
import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedCycle
import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedExcision
import SymplecticGeometry.AlgebraicTopology.Singular.StratumCollarSuspension
import SymplecticGeometry.Topology.Stratification.CellLike
import TauCeti.CategoryTheory.Preadditive.IsIso
import TauCeti.Topology.Stratification.Dimension

/-!
# The stratified cycle and the quasi-isomorphism, at an interior and at a boundary point

Let `M` be a Hausdorff manifold with boundary `(univ, B)` of dimension `d`, with a cell-like
stratification `σ : M → S` by a finite poset, coefficient lines `L` on its strata, and a point
`p ∉ B`. This file shows `SymplecticGeometry.exists_stratifiedCycle`: there are a stratum `t` of
dimension `d` above `σ p`, a chain of strata from `σ p` to `t` in which each dimension is one more
than the one before (a path in `SymplecticGeometry.DimStep dim`), signs `ε j = ±1` and
isomorphisms `Φ j m : Hⱼ(M^{≤σ p}, M^{≤σ p} \ {p}; R) ≅ Hₘ(M, M \ {p}; R)` for `i + j = m`, where
`i = d - dim (σ p)`, such that for all morphisms `e s : L.line s ⟶ R` on the strata of dimension
`d` that satisfy the sign condition at `p`, the map that
`SymplecticGeometry.stratifiedChainsToPointComplSingularChains` induces in homology, read on the
chains of `σ p` through `SymplecticGeometry.stratifiedChainsHomologyIso`, is `ε j` times the map
induced by the composite of the coboundaries along the chain
(`SymplecticGeometry.StratumLines.coboundaryPath`) followed by `e t` on the coefficients, followed
by `Φ j m`. Neither `ε` nor `Φ` depends on `e`.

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
the lemma
`stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToPointComplSingularChains`
of the namespace `SymplecticGeometry.CollarChartData` reduces the statement for `M` to the one for
the boundary `M^{<t}`, a manifold without boundary
of dimension `d - 1` stratified by `Iio t`, with the coboundaries into the line of `t` followed by
`e t` as coefficients: the map
`SymplecticGeometry.closedStratumBoundaryToBoundaryPointSingularChains` followed by the change of
coefficients along `e t` is the map of `M^{<t}` for these coefficients
(`SymplecticGeometry.homologyMap_stratifiedChainsToPointComplSingularChains_comp`). So the
induction runs over all spaces, posets, lines and points at once. The chain for `M^{<t}`, read in
`S` (`SymplecticGeometry.StratumLines.restrictPreimage_coboundaryPath`), followed by the arrow into
`t`, is the chain for `M`; the chains of `σ p` in `M` and in `M^{<t}` agree through
`SymplecticGeometry.stratumChainsRestrictPreimageIso`, which commutes with the changes of
coefficients, as
`SymplecticGeometry.stratumChainsRestrictPreimageIso_inv_comp_singularChainComplexFunctor_map_app`
says.

As a consequence, if `e t` is an isomorphism for every stratum `t ≥ σ p` of dimension `d`, then
`SymplecticGeometry.stratifiedChainsToPointCompl` is a quasi-isomorphism
(`SymplecticGeometry.quasiIso_stratifiedChainsToPointCompl`): in each degree `m ≥ i` the map
it induces in homology is, up to isomorphisms and a sign, the map induced by an isomorphism of
coefficients, and in the degrees `m < i ≤ d` both sides vanish
(`SymplecticGeometry.isZero_homology_stratifiedChains` and
`TauCeti.IsManifoldBoundaryPair.exactAt_singularChainComplex_ofSubset_compl_singleton_of_notMem`).
For Hausdorff `M` this covers the case of a point of a top stratum,
`SymplecticGeometry.quasiIso_stratifiedChainsToPointCompl_of_dim_eq`, which stays because it needs
no separation axiom on `M`.

At a point `p ∈ B` the map is `SymplecticGeometry.stratifiedChainsToHomotopyCofiber`, into the
homotopy cofiber of `C(B, B \ {p}) ⟶ C(M, M \ {p})`. Let `T` be the lower closure of the strata of
dimension `d - 1` that meet `B`: then `σ ⁻¹' T` is `B`, a manifold of dimension `d - 1` without
boundary, stratified by `T` (`TauCeti.IsCellLike.preimage_lowerClosure_eq`,
`TauCeti.IsCellLike.isManifoldBoundaryPair_univ_preimage_lowerClosure`). The theorem
`stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToHomotopyCofiber` reads the
map in homology as the map of `σ ⁻¹' T` at `p` for the morphisms `f s` on the boundary faces, up
to the sign `(-1) ^ (i - 1 + j)`, and `exists_stratifiedCycle` for `σ ⁻¹' T` computes that one.
This gives `SymplecticGeometry.exists_stratifiedCycle_of_mem`: the same statement with a boundary
face `s ≥ σ p` in place of `t`, the morphism `f s` in place of `e t`, and isomorphisms onto
`Hₘ(B, B \ {p}; R)` for `i + j = m + 1`; none of it involves `e`. Hence, if `f s` is an
isomorphism for every boundary face `s ≥ σ p`, the map is a quasi-isomorphism
(`SymplecticGeometry.quasiIso_stratifiedChainsToHomotopyCofiber`), where in the degrees `m < i`
both sides vanish (`SymplecticGeometry.isZero_homology_stratifiedChains` and
`SymplecticGeometry.isZero_homology_homotopyCofiber_boundaryPointChainsMap`). Nothing is asked
of the morphisms `e t`, since the map in homology does not involve them.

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
`stratifiedChainsToPointComplSingularChains`, read on the chains of `σ p` through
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
            homologyMap (stratifiedChainsToPointComplSingularChains p L d h hM hpB e he) m =
          ε j • (homologyMap (((TopPair.singularChainComplexFunctor C).map
              ((L.coboundaryPath P).hom ≫ e t ht)).app _) j ≫ (Φ j m hm).hom) := by
  induction i generalizing S dim M σ p L d B with
  | zero =>
    have hp : dim (σ p) = d := by omega
    let g := TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p}ᶜ : Set M) (Iic (σ p))
    have hiso (m : ℕ) := isIso_homologyMap_stratumChainsToPair_of_dim_eq h hM hp (𝟙 R) m
    refine ⟨σ p, hp, .nil, fun _ ↦ 1,
      fun j m hm ↦ asIso (homologyMap (stratumChainsToPair p g (𝟙 R)) j) ≪≫
        homologyMapIso (eqToIso (TopPair.singularChainComplexFunctor_obj_obj _ _)) j ≪≫
        eqToIso (by congr 1; omega),
      fun _ ↦ .inl rfl, fun e he j m hm ↦ ?_⟩
    obtain rfl : m = j := by omega
    rw [stratifiedChainsToPointComplSingularChains_def, homologyMap_comp, ← Category.assoc,
      stratifiedChainsHomologyIso_hom_homologyMap_stratifiedChainsToPointCompl L d h hM hpB e he hp,
      one_smul]
    simp only [StratumLines.coboundaryPath_nil, Iso.refl_hom, Category.id_comp, Iso.trans_hom,
      asIso_hom, homologyMapIso_hom, eqToIso_refl, Category.comp_id, eqToIso.hom,
      stratumChainsToPair_def, homologyMap_comp, Category.assoc, g]
    rw [(TopPair.singularChainComplexFunctor C).map_id R, NatTrans.id_app, homologyMap_id,
      Category.id_comp]
  | succ n ih =>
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
    let P : Quiver.Path (DimStep.of dim (σ p)) (DimStep.of dim t) :=
      P₁.cons (DimStep.homMk (a := DimStep.of dim (t' : S)) (b := DimStep.of dim t) t'.property
        (by change dim t = dim (t' : S) + 1; have : dim (t' : S) = dim t - 1 := ht'; omega))
    -- The stratum of `p'` in `M^{<t}` is written `(Iio t).restrictPreimage σ p'`, as in the
    -- induction hypothesis and in the step from `M` to `M^{<t}`, and its stratum in `S` is written
    -- `σ p`, as in the statement: the type of `ρ` fixes both, so that `rw` matches the composites.
    let ρ : stratumChains C ((Iio t).restrictPreimage σ) p' R ((Iio t).restrictPreimage σ p') ≅
        stratumChains C σ p R (σ p) :=
      stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p' R _
    refine ⟨t, htd, P, fun j ↦ (-1) ^ (n + j + 1) * ε' j,
      fun j m hm ↦ homologyMapIso ρ.symm j ≪≫ Φ' j (n + j) rfl ≪≫
        c.localHomologyIso R (n + j) ≪≫ eqToIso (by congr 1; omega),
      fun j ↦ ?_, fun e he j m hm ↦ ?_⟩
    · rcases hε' j with h₁ | h₁ <;> rcases neg_one_pow_eq_or ℤ (n + j + 1) with h₂ | h₂ <;>
        simp [h₁, h₂]
    obtain rfl : m = n + j + 1 := by omega
    have hcoef : ((L.restrictPreimage (Iio t)).coboundaryPath P').hom ≫
        L.coboundaryToTop t t' ht' ≫ e t htd = (L.coboundaryPath P).hom ≫ e t htd := by
      have hP₁ : L.coboundaryPath P₁ = (L.restrictPreimage (Iio t)).coboundaryPath P' :=
        (L.restrictPreimage_coboundaryPath _ P').symm
      simp only [P, StratumLines.coboundaryPath_cons, hP₁, StratumLines.coboundaryToTop_def]
      exact (Category.assoc _ _ _).symm
    -- The induction hypothesis for the coefficients `L.coboundaryToTop t · ≫ e t`, with the
    -- change of coefficients along `e t` taken out.
    have H := H' (fun s hs ↦ L.coboundaryToTop t s hs ≫ e t htd)
      ((L.isTopSignCompatible_coboundaryToTop t p').comp (e t htd)) j (n + j) rfl
    rw [homologyMap_stratifiedChainsToPointComplSingularChains_comp
        (he := L.isTopSignCompatible_coboundaryToTop t p'),
      ← closedStratumBoundaryToBoundaryPointSingularChains_def p' L h, hcoef] at H
    -- The coefficients on the right are written as in `H`. Its two sides agree once
    -- `Set.restrictPreimage` is unfolded, so the last step is applied as a term.
    have hρ : homologyMap (((TopPair.singularChainComplexFunctor C).map
          ((L.coboundaryPath P).hom ≫ e t htd)).app (stratumPairAlong σ (fun _ ↦ {p}) (σ p))) j ≫
          homologyMap ρ.inv j =
        homologyMap (pointStratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p' L).inv j ≫
          homologyMap (((TopPair.singularChainComplexFunctor C).map
            (X := (L.restrictPreimage (Iio t)).line
              (DimStep.of (fun s : Iio t ↦ dim s) ((Iio t).restrictPreimage σ p')).stratum)
            ((L.coboundaryPath P).hom ≫ e t htd)).app _) j := by
      rw [← homologyMap_comp, ← homologyMap_comp, pointStratumChainsRestrictPreimageIso_def]
      exact congrArg (homologyMap · j)
        (stratumChainsRestrictPreimageIso_inv_comp_singularChainComplexFunctor_map_app
          (IsLowerSet.Iio t) p' ((Iio t).restrictPreimage σ p')
          ((L.coboundaryPath P).hom ≫ e t htd)).symm
    rw [
      c.stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToPointComplSingularChains
        p' L h hM hpB htd e he (i := n) (by change (n : ℤ) + 1 = dim t - dim (σ p); omega) j,
      reassoc_of% H, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    beta_reduce
    rw [Iso.trans_hom, homologyMapIso_hom, Iso.symm_hom, reassoc_of% hρ, Iso.trans_hom,
      Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
    -- The two sides differ only in implicit arguments that agree once definitions are unfolded,
    -- which `rw` does not do when it closes the goal.
    exact rfl

variable {p R}

/-- **The map to the relative chains is a quasi-isomorphism at an interior point.** Let `M` be a
Hausdorff manifold with boundary `(univ, B)` of dimension `d` with a cell-like stratification `σ`
by a finite poset and coefficient lines `L`, let `p ∉ B`, and let `e t : L.line t ⟶ R`, for the
strata `t` of dimension `d`, satisfy the sign condition at `p`. If `e t` is an isomorphism for
every stratum `t ≥ σ p` of dimension `d`, then the chain map `stratifiedChainsToPointCompl` from
the stratified chains at `p` to the relative chains of `(M, M \ {p})` with coefficients in `R` is
a quasi-isomorphism. This is the local form, at a point off the boundary, of the quasi-isomorphism
of Pardon's Proposition 6.2.3. -/
theorem quasiIso_stratifiedChainsToPointCompl (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∉ B)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (he : L.IsTopSignCompatible p d e)
    (he' : ∀ t (ht : dim t = d), σ p ≤ t → IsIso (e t ht)) :
    QuasiIso (stratifiedChainsToPointCompl p L d h hM hpB e he) := by
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hle := h.isCellLikeOn_univ.dim_le_of_isManifoldBoundaryPair hM (mem_univ p) le_rfl
  have hnonneg := h.isCellLikeOn_univ.nonneg (mem_univ p)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = d - dim (σ p) := ⟨(d - dim (σ p)).toNat, by omega⟩
  by_cases him : i ≤ m
  · -- In degrees `m ≥ i`, the map is read on the chains of `σ p` by `exists_stratifiedCycle`.
    obtain ⟨j, rfl⟩ : ∃ j, m = i + j := ⟨m - i, by omega⟩
    obtain ⟨t, ht, P, ε, Φ, hε, H⟩ := exists_stratifiedCycle R p L d h hM hpB hi
    have := he' t ht (DimStep.le_of_path P)
    have hiso : IsIso (ε j • (homologyMap (((TopPair.singularChainComplexFunctor C).map
        ((L.coboundaryPath P).hom ≫ e t ht)).app _) j ≫ (Φ j (i + j) rfl).hom)) := by
      rcases hε j with hε | hε <;> simp only [hε, one_smul, neg_smul] <;> infer_instance
    rwa [← H e he j (i + j) rfl, stratifiedChainsToPointComplSingularChains_def,
      homologyMap_comp, isIso_comp_left_iff, isIso_comp_right_iff] at hiso
  · -- In degrees `m < i ≤ d`, both sides vanish.
    exact isIso_of_source_target_iso_zero _
      ((isZero_homology_stratifiedChains p L d h (by omega)).isoZero)
      (((hM.exactAt_singularChainComplex_ofSubset_compl_singleton_of_notMem R hpB
        (by omega)).isZero_homology.of_iso
          (homologyMapIso (eqToIso (TopPair.singularChainComplexFunctor_obj_obj _ _)) m)).isoZero)

variable (p R) in
/-- **The map at a boundary point, read on the chains of the stratum of the point.** Let `M` be a
Hausdorff manifold with boundary `(univ, B)` of dimension `d` with a cell-like stratification `σ`
by a finite poset and coefficient lines `L`, let `p ∈ B`, and let `i = d - dim (σ p)`. There are a
stratum `s` of dimension `d - 1` with a point in `B`, a chain of strata `P` from `σ p` to `s` in
which each dimension is one more than the one before, signs `ε j = ±1` and isomorphisms
`Φ j m : Hⱼ(M^{≤σ p}, M^{≤σ p} \ {p}; R) ≅ Hₘ(B, B \ {p}; R)` for `i + j = m + 1`, none of which
depends on `e` or `f`, such that for all families `e` on the strata of dimension `d` and `f` on
those of dimension `d - 1` satisfying the compatibilities at `p`, the map induced in degree
`m + 1` by `stratifiedChainsToHomotopyCofiber`, read on the chains of `σ p` through
`stratifiedChainsHomologyIso` and on the homology of `(B, B \ {p})` through
`homotopyCofiberBoundaryPointChainsMapHomologyIso`, is `ε j` times the map induced by the
coefficients `(L.coboundaryPath P).hom ≫ f s`, followed by `Φ j m`.

This is the boundary case of the cycle of Pardon's proof of Proposition 6.2.3: the boundary `B`,
stratified by the lower closure of its strata of dimension `d - 1`, is a manifold of dimension
`d - 1` without boundary, and `exists_stratifiedCycle` for it gives `s`, `P` and `Φ` through
`stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToHomotopyCofiber`. -/
theorem exists_stratifiedCycle_of_mem (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∈ B) {i : ℕ}
    (hi : (i : ℤ) = d - dim (σ p)) :
    ∃ (s : S) (hs : dim s + 1 = d) (P : Quiver.Path (DimStep.of dim (σ p)) (DimStep.of dim s))
      (ε : ℕ → ℤ) (Φ : ∀ j m, i + j = m + 1 →
        ((stratumChains C σ p R (σ p)).homology j ≅ (boundaryPointPair p B).singularHomology R m)),
      (∃ z ∈ B, σ z = s) ∧ (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ (e : ∀ t, dim t = d → (L.line t ⟶ R)) (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R))
        (he : L.IsTopSignCompatible p d e) (hef : L.IsBoundaryFaceCompatible p B d e f)
        (hf : L.IsBoundarySignCompatible p B d f) (j m : ℕ) (hm : i + j = m + 1),
        (stratifiedChainsHomologyIso p L d h i j (m + 1) hi hm).hom ≫
            homologyMap (stratifiedChainsToHomotopyCofiber p B L d h hM e f he hef hf) (m + 1) ≫
            (homotopyCofiberBoundaryPointChainsMapHomologyIso R p B hM hpB m).hom =
          ε j • (homologyMap (((TopPair.singularChainComplexFunctor C).map
              ((L.coboundaryPath P).hom ≫ f s hs)).app _) j ≫ (Φ j m hm).hom) := by
  -- The boundary as a stratified manifold without boundary of dimension `d - 1`.
  let T : Set S := lowerClosure (σ '' {z ∈ B | dim (σ z) + 1 = d})
  have hT : IsLowerSet T := (lowerClosure _).lower
  have hTB : σ ⁻¹' T = B := h.preimage_lowerClosure_eq hM
  have hM' : TauCeti.IsManifoldBoundaryPair (univ : Set (σ ⁻¹' T)) ∅ (d - 1) :=
    h.isManifoldBoundaryPair_univ_preimage_lowerClosure hM
  let p' : σ ⁻¹' T := ⟨p, hTB ▸ hpB⟩
  have hle : dim (σ p) ≤ d - 1 :=
    (h.restrictPreimage hT).isCellLikeOn_univ.dim_le_of_isManifoldBoundaryPair hM' (mem_univ p')
      le_rfl
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hi' : (i' : ℤ) = d - 1 - dim (σ p) := by push_cast at hi; omega
  obtain ⟨t', ht', P', ε', Φ', hε', H'⟩ := exists_stratifiedCycle R p' (L.restrictPreimage T)
    (d - 1) (h.restrictPreimage hT) hM' (notMem_empty p') (i := i') hi'
  have hs : dim (t' : S) + 1 = d := by
    have : dim (t' : S) = d - 1 := ht'
    omega
  -- The chain for `σ ⁻¹' T`, read in `S`.
  let P : Quiver.Path (DimStep.of dim (σ p)) (DimStep.of dim (t' : S)) :=
    (DimStep.map Subtype.val (Subtype.val_strictMono _) fun _ ↦ rfl).mapPath P'
  -- The stratum `t'` lies above the stratum of `p`, so it has a point, which lies in `B`.
  have hsB : ∃ z ∈ B, σ z = t' := by
    obtain ⟨z, -, hz⟩ := h.isCellLikeOn_univ.inter_preimage_singleton_nonempty_iff.2
      ⟨p, mem_univ _, DimStep.le_of_path P⟩
    rw [mem_preimage, mem_singleton_iff] at hz
    refine ⟨z, ?_, hz⟩
    rw [← hTB, mem_preimage, hz]
    exact t'.property
  let ρ : stratumChains C (T.restrictPreimage σ) p' R (T.restrictPreimage σ p') ≅
      stratumChains C σ p R (σ p) :=
    stratumChainsRestrictPreimageIso hT p' R _
  -- The relative homology of `σ ⁻¹' T` at `p` as that of `(B, B \ {p})`.
  let Ψ : ∀ m, ((TopPair.ofSubset ({p'}ᶜ : Set (TopCat.of (σ ⁻¹' T)))).singularChainComplex
      R).homology m ≅ (boundaryPointPair p B).singularHomology R m := fun m ↦
    homologyMapIso (eqToIso (TopPair.singularChainComplexFunctor_obj_obj _ _)).symm m ≪≫
      homologyMapIso (boundaryPointChainsIsoOfPreimageEq p' hTB R) m ≪≫
      TopPair.singularChainComplexFunctorHomologyIso _ R m
  refine ⟨t', hs, P, fun j ↦ (-1) ^ (i' + j) * ε' j,
    fun j m hm ↦ homologyMapIso ρ.symm j ≪≫ Φ' j (i' + j) rfl ≪≫ Ψ (i' + j) ≪≫
      eqToIso (by congr 1; omega), hsB, fun j ↦ ?_, fun e f he hef hf j m hm ↦ ?_⟩
  · rcases hε' j with h₁ | h₁ <;> rcases neg_one_pow_eq_or ℤ (i' + j) with h₂ | h₂ <;>
      simp [h₁, h₂]
  obtain rfl : m = i' + j := by omega
  have hcoef : ((L.restrictPreimage T).coboundaryPath P').hom ≫ f t' hs =
      (L.coboundaryPath P).hom ≫ f t' hs := by
    exact congrArg (·.hom ≫ f t' hs) (L.restrictPreimage_coboundaryPath _ P')
  have H := H' (fun t _ ↦ f t (by omega)) (hf.isTopSignCompatible_restrictPreimage h hTB.le) j
    (i' + j) rfl
  rw [hcoef] at H
  have hρ : homologyMap (((TopPair.singularChainComplexFunctor C).map
        ((L.coboundaryPath P).hom ≫ f t' hs)).app (stratumPairAlong σ (fun _ ↦ {p}) (σ p))) j ≫
        homologyMap ρ.inv j =
      homologyMap (pointStratumChainsRestrictPreimageIso hT p' L).inv j ≫
        homologyMap (((TopPair.singularChainComplexFunctor C).map
          (X := (L.restrictPreimage T).line
            (DimStep.of (fun s : T ↦ dim s) (T.restrictPreimage σ p')).stratum)
          ((L.coboundaryPath P).hom ≫ f t' hs)).app _) j := by
    rw [← homologyMap_comp, ← homologyMap_comp, pointStratumChainsRestrictPreimageIso_def]
    exact congrArg (homologyMap · j)
      (stratumChainsRestrictPreimageIso_inv_comp_singularChainComplexFunctor_map_app
        hT p' (T.restrictPreimage σ p') ((L.coboundaryPath P).hom ≫ f t' hs)).symm
  rw [stratifiedChainsHomologyIso_hom_comp_homologyMap_stratifiedChainsToHomotopyCofiber L d h hM
    e f hT hTB p' he hef hf hM' (notMem_empty p') hi' j]
  -- The map of `σ ⁻¹' T` into its relative chains, written through the singular chain complex.
  have htpc : homologyMap (stratifiedChainsToPointCompl p' (L.restrictPreimage T) (d - 1)
      (h.restrictPreimage hT) hM' (notMem_empty p') (fun t _ ↦ f t (by omega))
      (hf.isTopSignCompatible_restrictPreimage h hTB.le)) (i' + j) =
      homologyMap (stratifiedChainsToPointComplSingularChains p' (L.restrictPreimage T) (d - 1)
        (h.restrictPreimage hT) hM' (notMem_empty p') (fun t _ ↦ f t (by omega))
        (hf.isTopSignCompatible_restrictPreimage h hTB.le)) (i' + j) ≫
        homologyMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) (i' + j) := by
    rw [stratifiedChainsToPointComplSingularChains_def, homologyMap_comp, Category.assoc,
      ← homologyMap_comp, eqToHom_trans, eqToHom_refl, homologyMap_id, Category.comp_id]
  rw [htpc, Category.assoc, reassoc_of% H, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    smul_smul]
  congr 1
  simp only [Ψ, Iso.trans_hom, homologyMapIso_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, Category.assoc, eqToIso.inv]
  rw [reassoc_of% hρ]
  -- The two sides differ only in the implicit line of `hρ`, written through the stratum of `p'`
  -- in `σ ⁻¹' T`; they agree once definitions are unfolded, which `rw` does not do.
  exact rfl

/-- **The map to the homotopy cofiber is a quasi-isomorphism at a boundary point.** Let `M` be a
Hausdorff manifold with boundary `(univ, B)` of dimension `d` with a cell-like stratification `σ`
by a finite poset and coefficient lines `L`, let `p ∈ B`, and let `e` on the strata of dimension
`d` and `f` on those of dimension `d - 1` satisfy the compatibilities at `p`. If `f s` is an
isomorphism for every stratum `s ≥ σ p` of dimension `d - 1` with a point in `B`, then the chain
map `stratifiedChainsToHomotopyCofiber` from the stratified chains at `p` to the homotopy cofiber
of `C(B, B \ {p}) ⟶ C(M, M \ {p})` is a quasi-isomorphism. This is the local form, at a point of
the boundary, of the quasi-isomorphism of Pardon's Proposition 6.2.3. No condition on `e` is
needed, since the map in homology does not involve it (`exists_stratifiedCycle_of_mem`). -/
theorem quasiIso_stratifiedChainsToHomotopyCofiber (h : TauCeti.IsCellLike σ dim) {B : Set M}
    (hM : TauCeti.IsManifoldBoundaryPair univ B d) (hpB : p ∈ B)
    (e : ∀ t, dim t = d → (L.line t ⟶ R)) (f : ∀ s, dim s + 1 = d → (L.line s ⟶ R))
    (he : L.IsTopSignCompatible p d e) (hef : L.IsBoundaryFaceCompatible p B d e f)
    (hf : L.IsBoundarySignCompatible p B d f)
    (hf' : ∀ s (hs : dim s + 1 = d), σ p ≤ s → (∃ z ∈ B, σ z = s) → IsIso (f s hs)) :
    QuasiIso (stratifiedChainsToHomotopyCofiber p B L d h hM e f he hef hf) := by
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hle := h.isCellLikeOn_univ.dim_le_of_isManifoldBoundaryPair hM (mem_univ p) le_rfl
  have hnonneg := h.isCellLikeOn_univ.nonneg (mem_univ p)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = d - dim (σ p) := ⟨(d - dim (σ p)).toNat, by omega⟩
  obtain ⟨s, hs, P, ε, Φ, hsB, hε, H⟩ := exists_stratifiedCycle_of_mem R p L d h hM hpB hi
  -- The stratum of `p` lies below the stratum `s` of dimension `d - 1`, so `i ≥ 1`.
  have hps : dim (σ p) ≤ dim s := h.dim_le_of_le (DimStep.le_of_path P)
  by_cases him : i ≤ m
  · -- In degrees `m ≥ i`, the map is read on the chains of `σ p` by
    -- `exists_stratifiedCycle_of_mem`.
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, i + j = n + 1 := ⟨n + 1 - i, by omega⟩
    have := hf' s hs (DimStep.le_of_path P) hsB
    have hiso : IsIso (ε j • (homologyMap (((TopPair.singularChainComplexFunctor C).map
        ((L.coboundaryPath P).hom ≫ f s hs)).app _) j ≫ (Φ j n hj).hom)) := by
      rcases hε j with hε | hε <;> simp only [hε, one_smul, neg_smul] <;> infer_instance
    rwa [← H e f he hef hf j n hj, isIso_comp_left_iff, isIso_comp_right_iff] at hiso
  · -- In degrees `m < i ≤ d`, both sides vanish.
    have hmd : (m : ℤ) ≠ d := by omega
    exact isIso_of_source_target_iso_zero _
      ((isZero_homology_stratifiedChains p L d h hmd).isoZero)
      ((isZero_homology_homotopyCofiber_boundaryPointChainsMap R p B hM hpB hmd).isoZero)

end SymplecticGeometry

end
