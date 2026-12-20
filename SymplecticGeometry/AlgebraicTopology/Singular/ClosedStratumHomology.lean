/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.ClosedStratumCofiber
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.AlongRestrict
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedLocalHomology
public import SymplecticGeometry.Algebra.Homology.HomotopyCofiber.Basic
import TauCeti.Algebra.Homology.Linear
import TauCeti.Topology.Stratification.Dimension

/-!
# The homology of a closed stratum from that of its boundary

Let `σ : M → S` be a cell-like stratification by a finite poset with a dimension function `dim`,
let `L : StratumLines σ dim C`, `t : S` and `p` a point of the boundary `M^{<t} = σ ⁻¹' Iio t` of
the closed stratum `M^{≤t} = σ ⁻¹' Iic t`. Since `σ` is cell-like, `M^{<t}` is a manifold without
boundary of dimension `dim t - 1` (`TauCeti.IsCellLike.isManifoldBoundaryPair_univ_preimage_Iio`).
This file shows that the homology of the stratified chains of `M^{≤t}` at `p`, of dimension `dim t`,
is that of the stratified chains of `M^{<t}` at `p`, of dimension `dim t - 1`, shifted up by one,
and computes this isomorphism on the classes that `SymplecticGeometry.stratifiedChainsHomologyIso`
produces from the chains of the stratum of `p`.

* `SymplecticGeometry.closedStratumHomologyIso`: the isomorphism, from degree `k + 1` to degree
  `k`. The stratified chains of `M^{≤t}` are the homotopy cofiber of
  `SymplecticGeometry.closedStratumBoundaryToPointCompl`
  (`SymplecticGeometry.closedStratumChainsIsoHomotopyCofiber`), whose target, the relative chains
  of `(M^{≤t}, M^{≤t} \ {p})`, is acyclic since `p` lies in the boundary of the manifold with
  boundary `M^{≤t}` (`SymplecticGeometry.acyclic_stratumChains_of_lt`). So the homology of that
  cone is that of its source, shifted by one
  (`HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic`).
* `SymplecticGeometry.stratifiedChainsHomologyIso_hom_comp_closedStratumHomologyIso_hom`: if the
  stratum of `p` has codimension `i + 1` in `M^{≤t}`, hence `i` in `M^{<t}`, then
  `SymplecticGeometry.stratifiedChainsHomologyIso` for `M^{≤t}` in degree `j`, followed by
  `closedStratumHomologyIso`, is `(-1) ^ (i + j)` times the map induced by
  `SymplecticGeometry.closedStratumPieceIso` on the chains of the stratum of `p`, followed by
  `SymplecticGeometry.stratifiedChainsHomologyIso` for `M^{<t}`. The sign is the product of the
  sign `(-1) ^ i` of `closedStratumChainsIsoHomotopyCofiber` on the column `i + 1`
  (`SymplecticGeometry.stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_succ`) and
  of the signs `(-1) ^ ((i + 1) * j)` and `(-1) ^ (i * j)` of the projections onto the columns
  (`SymplecticGeometry.stratifiedChainsι_totalToExtendOfDToEqZero_f_extendXIso_hom`); the
  identification of the homology of the cone takes a cycle to its first component with no sign
  (`HomologicalComplex.homotopyCofiber.liftCycles_homologyπ_homologyIsoOfAcyclic_hom`).
* `SymplecticGeometry.closedStratumHomologyIso_hom_comp_stratifiedChainsHomologyIso_inv`: the
  same identity, stated with the inverses of the two `stratifiedChainsHomologyIso`; the previous
  one is derived from it. It is checked on classes, where it reduces to the chain-level formula
  through `SymplecticGeometry.comp_homologyπ_stratifiedChainsHomologyIso_inv`.
* `stratifiedChainsHomologyIso_hom_comp_restrictIic_comp_closedStratumHomologyIso_hom`:
  the same identity read from the stratified chains of the whole space `M`, of dimension `d`
  with `dim t = d`, through the restriction `SymplecticGeometry.stratifiedChainsRestrictIic` to
  `M^{≤t}`. It combines the previous item with
  `homologyMap_stratifiedChainsRestrictIic_comp_stratifiedChainsHomologyIso_inv`;
  the isomorphisms of `SymplecticGeometry.stratumChainsRestrictPreimageIso` for `Iic t` cancel,
  and the sign stays `(-1) ^ (i + j)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and the proof of
  Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set HomologicalComplex

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] [Finite S] {M : Type w} [TopologicalSpace M] {σ : M → S}
  {t : S} (p : σ ⁻¹' Iio t) (L : StratumLines σ dim C) (h : TauCeti.IsCellLike σ dim)

attribute [local instance] Abelian.hasFiniteBiproducts

omit [Finite S] in
include h in
/-- The relative chains of `(M^{≤t}, M^{≤t} \ {p})` at a point `p` of the boundary `M^{<t}` are
acyclic: they are the chains of the top stratum `t` of `M^{≤t}`, which lies strictly above the
stratum of `p`. -/
theorem acyclic_closedStratumBoundaryToPointCompl_target (R : C) :
    (((TopPair.singularChainComplexFunctor C).obj R).obj
      (TopPair.ofSubset ({closedStratumPoint p}ᶜ : Set (TopCat.of (σ ⁻¹' Iic t))))).Acyclic :=
  fun n ↦ (acyclic_stratumChains_of_lt (h.restrictPreimage (IsLowerSet.Iic t))
    (p := closedStratumPoint p) (s := ⟨t, le_rfl⟩) (Subtype.mk_lt_mk.2 p.property) R n).of_iso
    (stratumChainsIsoOfForallLE (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
      (closedStratumPoint p) (fun x ↦ x.property) R)

/-- **The homology of a closed stratum from that of its boundary.** Let `p` be a point of the
boundary `M^{<t}` of the closed stratum `M^{≤t}`, a manifold without boundary of dimension
`dim t - 1` since `σ` is cell-like. Then for `k + 1 = n` the homology in degree `n` of the
stratified chains of `M^{≤t}` at `p`, of dimension `dim t`, is isomorphic to the homology in
degree `k` of the stratified chains of `M^{<t}` at `p`, of dimension `dim t - 1`. It is the map
induced by `closedStratumChainsIsoHomotopyCofiber`, followed by the identification
`HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic` of the homology of a cone with acyclic
target. -/
def closedStratumHomologyIso (n k : ℕ) (hk : k + 1 = n) :
    (stratifiedChains (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t))).homology n ≅
      (stratifiedChains p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t))).homology k :=
  homologyMapIso (closedStratumChainsIsoHomotopyCofiber p L h) n ≪≫
    homotopyCofiber.homologyIsoOfAcyclic _ (fun j ↦ ⟨j + 1, rfl⟩)
      (acyclic_closedStratumBoundaryToPointCompl_target p h (L.line t)) n k hk

theorem closedStratumHomologyIso_hom (n k : ℕ) (hk : k + 1 = n) :
    (closedStratumHomologyIso p L h n k hk).hom =
      homologyMap (closedStratumChainsIsoHomotopyCofiber p L h).hom n ≫
        (homotopyCofiber.homologyIsoOfAcyclic _ (fun j ↦ ⟨j + 1, rfl⟩)
          (acyclic_closedStratumBoundaryToPointCompl_target p h (L.line t)) n k hk).hom :=
  (rfl)

section Compatibility

/-- The double complex of stratified chains of the closed stratum `M^{≤t}` at `p`, of dimension
`dim t`. -/
local notation "Kle" => stratifiedChainsDoubleComplex (closedStratumPoint p)
  (L.restrictPreimage (Iic t)) (dim t) (h.restrictPreimage (IsLowerSet.Iic t))

/-- The double complex of stratified chains of the boundary `M^{<t}` at `p`, of dimension
`dim t - 1`. -/
local notation "Klt" => stratifiedChainsDoubleComplex p (L.restrictPreimage (Iio t)) (dim t - 1)
  (h.restrictPreimage (IsLowerSet.Iio t))

/-- The chain map `closedStratumPieceIso` at the stratum of `p`, from the chains of that stratum in
`M^{≤t}` to those in `M^{<t}`, with the stratum written as
`(Iic t).restrictPreimage σ (closedStratumPoint p)` and `(Iio t).restrictPreimage σ p`, as in
`stratifiedChainsHomologyIso`, so that it composes with that isomorphism without unfolding
`Set.restrictPreimage` (`closedStratumPieceIso_hom`). -/
local notation "Φ" =>
  Iso.hom (stratumChainsRestrictPreimageIso (IsLowerSet.Iic t) (closedStratumPoint p)
      (L.line (Set.restrictPreimage (Iic t) σ (closedStratumPoint p)))
      (Set.restrictPreimage (Iic t) σ (closedStratumPoint p))) ≫
    Iso.inv (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p
      (L.line (Set.restrictPreimage (Iio t) σ p)) (Set.restrictPreimage (Iio t) σ p))

/-- The chain-level form of
`SymplecticGeometry.stratifiedChainsHomologyIso_hom_comp_closedStratumHomologyIso_hom`: the
isomorphism `closedStratumChainsIsoHomotopyCofiber`, followed by the first component of the cone
and by the projection of the stratified chains of `M^{<t}` onto the chains of the stratum of `p`
in column `i`, is the projection of the stratified chains of `M^{≤t}` onto the chains of the
stratum of `p` in column `i + 1`, followed by `(-1) ^ (i + j)` times `closedStratumPieceIso`,
written as `stratumChainsRestrictPreimageIso` for `Iic t` followed by the inverse of that for
`Iio t`. -/
private theorem closedStratumChainsIsoHomotopyCofiber_hom_f_fstX_comp {i : ℕ}
    (hi : (i : ℤ) + 1 = dim t - dim (σ p)) (j k n : ℕ) (hk : k + 1 = n) (hj : i + j = k) :
    (closedStratumChainsIsoHomotopyCofiber p L h).hom.f n ≫
        homotopyCofiber.fstX (closedStratumBoundaryToPointCompl p L h) n k hk ≫
        ((Klt).totalToExtendOfDToEqZero i
          (stratifiedChainsDoubleComplex_d_eq_zero p (L.restrictPreimage (Iio t)) (dim t - 1)
            (h.restrictPreimage (IsLowerSet.Iio t)) (by simp; omega))).f k ≫
        (((Klt).X i).extendXIso (ComplexShape.embeddingDownNatAdd i)
          (by simp [← hj, add_comm])).hom ≫
        ((stratifiedChainsDoubleComplexXIso p (L.restrictPreimage (Iio t)) (dim t - 1)
          (h.restrictPreimage (IsLowerSet.Iio t)) i).hom ≫
          biproduct.π (fun s : {s : Iio t // dim (s : S) = dim t - 1 - i} ↦
            stratumChains C ((Iio t).restrictPreimage σ) p (L.line s.val.val) s.val)
            ⟨(Iio t).restrictPreimage σ p, by rw [Set.restrictPreimage_coe]; omega⟩).f j =
      ((Kle).totalToExtendOfDToEqZero (i + 1)
          (stratifiedChainsDoubleComplex_d_eq_zero (closedStratumPoint p)
            (L.restrictPreimage (Iic t)) (dim t) (h.restrictPreimage (IsLowerSet.Iic t))
            (by simp; omega))).f n ≫
        (((Kle).X (i + 1)).extendXIso (ComplexShape.embeddingDownNatAdd (i + 1))
          (by simp; omega)).hom ≫
        ((stratifiedChainsDoubleComplexXIso (closedStratumPoint p) (L.restrictPreimage (Iic t))
          (dim t) (h.restrictPreimage (IsLowerSet.Iic t)) (i + 1)).hom ≫
          biproduct.π (fun s : {s : Iic t // dim (s : S) = dim t - ↑(i + 1)} ↦
            stratumChains C ((Iic t).restrictPreimage σ) (closedStratumPoint p)
              (L.line s.val.val) s.val)
            ⟨(Iic t).restrictPreimage σ (closedStratumPoint p),
              by rw [Set.restrictPreimage_coe]; push_cast; omega⟩).f j ≫
        (((-1 : ℤ) ^ (i + j)) • (Φ)).f j := by
  simp only [zsmul_f_apply, Preadditive.comp_zsmul]
  refine stratifiedChains_hom_ext _ _ _ _ fun s i₁ j₁ hs hn ↦ ?_
  rw [Preadditive.comp_zsmul]
  rcases i₁ with _ | i₁
  · obtain rfl : n = j₁ := by omega
    rw [stratifiedChainsι_totalToExtendOfDToEqZero_f_of_ne_assoc _ _ _ _ s
      (show 0 ≠ i + 1 by omega), zero_comp, smul_zero]
    by_cases hs0 : s = ⟨t, le_rfl⟩
    · subst hs0
      rw [stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_zero_assoc,
        homotopyCofiber.inrX_fstX_assoc, zero_comp, comp_zero]
    · have hlt : s < ⟨t, le_rfl⟩ := lt_of_le_of_ne s.property hs0
      have h0 := TauCeti.IsCellLike.preimage_singleton_eq_empty_of_lt_of_dim_le
        (h.restrictPreimage (IsLowerSet.Iic t)) hlt (by simp at hs ⊢; omega)
      exact ((HomologicalComplex.eval _ _ n).map_isZero
        (isZero_stratumChains (h.restrictPreimage (IsLowerSet.Iic t)) h0 _)).eq_of_src _ _
  · obtain ⟨s, hs'⟩ := s
    have hst : s < t := lt_of_le_of_ne hs' fun e ↦ by
      subst e
      simp at hs
      omega
    rw [stratifiedChainsι_closedStratumChainsIsoHomotopyCofiber_hom_f_succ_assoc p L h hst i₁
      j₁ n hs hn]
    obtain rfl : k = i₁ + j₁ := by omega
    rw [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, Category.assoc,
      homotopyCofiber.inlX_fstX_assoc]
    by_cases hii : i₁ = i
    · subst hii
      obtain rfl : j₁ = j := by omega
      rw [stratifiedChainsι_totalToExtendOfDToEqZero_f_extendXIso_hom_assoc,
        stratifiedChainsι_totalToExtendOfDToEqZero_f_extendXIso_hom_assoc]
      simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, Category.assoc,
        ← HomologicalComplex.comp_f, Iso.inv_hom_id_assoc]
      have hsign : ((((-1 : ℤˣ) ^ i₁ : ℤˣ) : ℤ) * (-1) ^ (i₁ * j₁)) =
          (-1) ^ (i₁ + j₁) * (-1) ^ ((i₁ + 1) * j₁) := by
        rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_add, ← pow_add,
          show i₁ + j₁ + (i₁ + 1) * j₁ = i₁ + i₁ * j₁ + 2 * j₁ by ring, pow_add _ (i₁ + i₁ * j₁),
          pow_mul]
        simp
      rw [hsign]
      congr 1
      by_cases hsp : s = σ p
      · subst hsp
        -- The projection of `closedStratumPieceIso` writes the stratum of `p` as `⟨σ p, _⟩`:
        -- unfold the statement's `restrictPreimage` strata to that form.
        obtain ⟨x, hx⟩ := p
        dsimp only [closedStratumPoint, Set.restrictPreimage_mk]
        simp [closedStratumPieceIso_hom]
      · simp [Subtype.ext_iff, hsp]
    · rw [stratifiedChainsι_totalToExtendOfDToEqZero_f_of_ne_assoc _ _ _ _ _ hii, zero_comp,
        comp_zero, smul_zero, stratifiedChainsι_totalToExtendOfDToEqZero_f_of_ne_assoc _ _ _ _ _
          (show i₁ + 1 ≠ i + 1 by omega), zero_comp, smul_zero]

/-- **The homology of a closed stratum against `stratifiedChainsHomologyIso`, inverse form.**
Let `i` be such that `i + 1 = dim t - dim (σ p)`. Then `closedStratumHomologyIso` from degree
`i + 1 + j` to degree `i + j`, followed by the inverse of `stratifiedChainsHomologyIso` for `M^{<t}`
in column `i` and degree `j`, is `(-1) ^ (i + j)` times the inverse of
`stratifiedChainsHomologyIso` for `M^{≤t}` in column `i + 1` and degree `j`, followed by the map
induced in degree `j` by `closedStratumPieceIso`, written as the isomorphism
`stratumChainsRestrictPreimageIso` for `Iic t` followed by the inverse of that for `Iio t`, with
the stratum of `p` in the form that `stratifiedChainsHomologyIso` gives it. This is the form of
`stratifiedChainsHomologyIso_hom_comp_closedStratumHomologyIso_hom` that composes with statements
about `(stratifiedChainsHomologyIso …).inv`. -/
@[reassoc]
theorem closedStratumHomologyIso_hom_comp_stratifiedChainsHomologyIso_inv {i : ℕ}
    (hi : (i : ℤ) + 1 = dim t - dim (σ p)) (j : ℕ) :
    (closedStratumHomologyIso p L h (i + 1 + j) (i + j) (by omega)).hom ≫
      (stratifiedChainsHomologyIso p (L.restrictPreimage (Iio t)) (dim t - 1)
        (h.restrictPreimage (IsLowerSet.Iio t)) i j (i + j)
        (by rw [Set.restrictPreimage_coe]; omega) rfl).inv =
      ((-1 : ℤ) ^ (i + j)) •
        ((stratifiedChainsHomologyIso (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
          (h.restrictPreimage (IsLowerSet.Iic t)) (i + 1) j (i + 1 + j)
          (by rw [Set.restrictPreimage_coe]; push_cast; omega) rfl).inv ≫
          homologyMap (Φ) j) := by
  have hc : cyclesMap (closedStratumChainsIsoHomotopyCofiber p L h).hom (i + 1 + j) =
      (homotopyCofiber (closedStratumBoundaryToPointCompl p L h)).liftCycles
        (iCycles _ _ ≫ (closedStratumChainsIsoHomotopyCofiber p L h).hom.f (i + 1 + j))
        (i + j) (ComplexShape.next_eq' _ (ComplexShape.down_mk _ _ (by omega)))
        (by rw [Category.assoc, Hom.comm, iCycles_d_assoc, zero_comp]) := by
    rw [← cancel_mono (iCycles _ _), cyclesMap_i, liftCycles_i]
  refine (cancel_epi (homologyπ _ _)).1 ?_
  rw [closedStratumHomologyIso_hom, Category.assoc, homologyπ_naturality_assoc, hc,
    homotopyCofiber.liftCycles_homologyπ_homologyIsoOfAcyclic_hom_assoc _ _ _ _ _ _ _ rfl]
  refine (comp_homologyπ_stratifiedChainsHomologyIso_inv (closedStratumPoint p)
    (L.restrictPreimage (Iic t)) (dim t) p (L.restrictPreimage (Iio t)) (dim t - 1)
    (h.restrictPreimage (IsLowerSet.Iic t)) (h.restrictPreimage (IsLowerSet.Iio t)) j (i + 1 + j)
    (i + j) (by rw [Set.restrictPreimage_coe]; push_cast; omega)
    (by rw [Set.restrictPreimage_coe]; omega) rfl rfl _
    (((-1 : ℤ) ^ (i + j)) • (Φ)) ?_).trans ?_
  · simp only [Category.assoc, liftCycles_i_assoc]
    rw [closedStratumChainsIsoHomotopyCofiber_hom_f_fstX_comp p L h hi j (i + j) (i + 1 + j)
        (by omega) rfl]
  · -- A `ℤ`-multiple of a chain map is its scalar multiple for the `ℤ`-linear structure of the
    -- preadditive category `C`, so Tau Ceti's `homologyMap_smul` moves the sign out of
    -- `homologyMap`.
    rw [homologyMap_smul, Preadditive.comp_zsmul]

/-- **The homology of a closed stratum against `stratifiedChainsHomologyIso`** (Pardon,
Example 6.2.1 and the proof of Proposition 6.2.3). Let `i` be such that `i + 1 = dim t - dim (σ p)`,
so that the stratum of `p` has codimension `i + 1` in `M^{≤t}` and `i` in `M^{<t}`. Then
`stratifiedChainsHomologyIso` for `M^{≤t}` in column `i + 1` and degree `j`, followed by
`closedStratumHomologyIso` from degree `i + 1 + j` to degree `i + j`, is `(-1) ^ (i + j)` times
the map induced in degree `j` by `closedStratumPieceIso`, from the chains of the stratum of `p` in
`M^{≤t}` to those in `M^{<t}` (written as `stratumChainsRestrictPreimageIso` for `Iic t` followed
by the inverse of that for `Iio t`, as in
`closedStratumHomologyIso_hom_comp_stratifiedChainsHomologyIso_inv`), followed by
`stratifiedChainsHomologyIso` for `M^{<t}` in column `i`. Pardon uses this step inside his proof
of Proposition 6.2.3; here it is stated for the relative chains at a single point. -/
@[reassoc]
theorem stratifiedChainsHomologyIso_hom_comp_closedStratumHomologyIso_hom {i : ℕ}
    (hi : (i : ℤ) + 1 = dim t - dim (σ p)) (j : ℕ) :
    (stratifiedChainsHomologyIso (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
        (h.restrictPreimage (IsLowerSet.Iic t)) (i + 1) j (i + 1 + j)
        (by rw [Set.restrictPreimage_coe]; push_cast; omega) rfl).hom ≫
        (closedStratumHomologyIso p L h (i + 1 + j) (i + j) (by omega)).hom =
      ((-1 : ℤ) ^ (i + j)) •
        (homologyMap (Φ) j ≫
          (stratifiedChainsHomologyIso p (L.restrictPreimage (Iio t)) (dim t - 1)
            (h.restrictPreimage (IsLowerSet.Iio t)) i j (i + j)
            (by rw [Set.restrictPreimage_coe]; omega) rfl).hom) := by
  rw [(Iso.comp_inv_eq _).1
    (closedStratumHomologyIso_hom_comp_stratifiedChainsHomologyIso_inv p L h hi j),
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The restriction to a closed stratum and the passage to its boundary, against
`stratifiedChainsHomologyIso`** (Pardon, proof of Proposition 6.2.3). Let `dim t = d`,
`i + 1 = dim t - dim (σ p)` and `i + 1 + j = n`. Then `stratifiedChainsHomologyIso` for `M`, of
dimension `d`, in column `i + 1` and degree `j`, followed by the restriction
`stratifiedChainsRestrictIic` to `M^{≤t}` (with `k = 0`, read through
`HomologicalComplex.extendHomologyIso`) and by `closedStratumHomologyIso` from degree `n` to degree
`i + j`, is `(-1) ^ (i + j)` times the map induced in degree `j` by the inverse of
`stratumChainsRestrictPreimageIso`, from the chains of `σ p` in `M` to those in `M^{<t}`, followed
by `stratifiedChainsHomologyIso` for `M^{<t}` in column `i`. -/
@[reassoc]
theorem stratifiedChainsHomologyIso_hom_comp_restrictIic_comp_closedStratumHomologyIso_hom
    {d : ℤ} (htd : dim t = d) {i : ℕ} (hi : (i : ℤ) + 1 = dim t - dim (σ p)) (j : ℕ) {n : ℕ}
    (hn : i + 1 + j = n) :
    (stratifiedChainsHomologyIso (p : M) L d h (i + 1) j n (by push_cast; omega) hn).hom ≫
        homologyMap (stratifiedChainsRestrictIic L d h (closedStratumPoint p) (k := 0)
          (by simp [htd])) n ≫
        ((stratifiedChains (closedStratumPoint p) (L.restrictPreimage (Iic t)) (dim t)
            (h.restrictPreimage (IsLowerSet.Iic t))).extendHomologyIso
          (ComplexShape.embeddingDownNatAdd 0)
          (ComplexShape.embeddingDownNatAdd_f 0 _)).hom ≫
        (closedStratumHomologyIso p L h n (i + j) (by omega)).hom =
      ((-1 : ℤ) ^ (i + j)) •
        (homologyMap (stratumChainsRestrictPreimageIso (IsLowerSet.Iio t) p
            (L.line ((Iio t).restrictPreimage σ p)) ((Iio t).restrictPreimage σ p)).inv j ≫
          (stratifiedChainsHomologyIso p (L.restrictPreimage (Iio t)) (dim t - 1)
            (h.restrictPreimage (IsLowerSet.Iio t)) i j (i + j)
            (by rw [Set.restrictPreimage_coe]; omega) rfl).hom) := by
  subst hn
  have hR := homologyMap_stratifiedChainsRestrictIic_comp_stratifiedChainsHomologyIso_inv L d h
    (closedStratumPoint p) (k := 0) (by simp [htd]) (i' := i + 1)
    (by push_cast; omega) j
  simp only [Nat.add_zero] at hR
  have hC := closedStratumHomologyIso_hom_comp_stratifiedChainsHomologyIso_inv p L h hi j
  -- The stratum of `p` is `σ p` in `stratifiedChainsHomologyIso` for `M` and
  -- `(Iio t).restrictPreimage σ p` on the right, equal only by definition: so the two steps that
  -- reach across the whole composite are applied as terms.
  refine Eq.trans ?_ (Preadditive.zsmul_comp _ _ _)
  refine (Iso.comp_inv_eq _).1 ?_
  simp only [Category.assoc]
  rw [hC, Preadditive.comp_zsmul, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
  refine congrArg (_ • ·) ((congrArg (_ ≫ ·) (((reassoc_of% hR) _).trans
    (Category.assoc _ _ _))).trans ((Iso.hom_inv_id_assoc _ _).trans ?_))
  refine (homologyMap_comp _ _ _).symm.trans ?_
  rw [Iso.inv_hom_id_assoc]
  -- The two sides differ only in the implicit source of `homologyMap`, whose stratum is
  -- `(Iic t).restrictPreimage σ (closedStratumPoint p)` on the left and
  -- `(Iio t).restrictPreimage σ p` on the right, equal by definition.
  rfl

end Compatibility

end SymplecticGeometry

end
