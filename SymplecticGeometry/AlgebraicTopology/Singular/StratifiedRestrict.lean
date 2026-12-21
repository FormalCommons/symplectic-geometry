/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Basic
public import SymplecticGeometry.Data.Set.Restrict
public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.Data.Set.Image
public import TauCeti.Data.Set.Restrict
import SymplecticGeometry.Topology.ContinuousMap.Basic

/-!
# Stratified chains on the preimage of a lower set of strata

Let `σ : M → S` be a stratification with a dimension function `dim : S → ℤ`, and let `T : Set S`.
The preimage `σ ⁻¹' T` is stratified by `T` through `T.restrictPreimage σ`; when `σ` is cell-like
for `dim` and `T` is a lower set, so is this restriction, for the dimension function
`fun t ↦ dim t` (Tau Ceti's `TauCeti.IsCellLike.restrictPreimage`). The cases used in Pardon's
proof of Proposition 6.2.3 are `T = Iic t`, the closed stratum `M^{≤t}`, and `T = Iio t`, its
boundary `M^{<t}`. This file passes the data of the stratified chains along a family,
`SymplecticGeometry.stratifiedChainsAlong`, and of those at a point,
`SymplecticGeometry.stratifiedChains`, from `M` to `σ ⁻¹' T`. The restriction of the stratified
chains to the preimage of a lower set of strata built from these data,
`SymplecticGeometry.stratifiedChainsAlongRestrict`, and its case at a point,
`SymplecticGeometry.stratifiedChainsRestrict`, are in `StratifiedChains/AlongRestrict.lean`.

* `SymplecticGeometry.StratumLines.restrictPreimage L T`: the lines of `L` on the strata in `T`,
  with the same coboundaries. Its sign condition is that of `L`, since a stratum of `σ ⁻¹' T` is
  nonempty exactly when the stratum of `M` is (`Set.nonempty_preimage_restrictPreimage_iff`).
* `SymplecticGeometry.StratumLines.coboundaryToTop L t`: the coboundaries of `L` from the strata
  of dimension `dim t - 1` below `t` into the line of `t`, as morphisms `L.line s ⟶ L.line t`
  for `s : Iio t`. They satisfy the sign condition
  `SymplecticGeometry.StratumLines.IsTopSignCompatible` on the boundary `M^{<t}` at every point
  (`SymplecticGeometry.StratumLines.isTopSignCompatible_coboundaryToTop`), by the sign condition
  of `L` for the diamonds with top `t`. This is the sign that lets the chains of `M^{≤t}` be
  compared with those of `M^{<t}`, as in the proof of Proposition 6.2.3.
* `SymplecticGeometry.stratumPairAlongRestrictPreimageIso`: for a lower set `T`, `s ∈ T` and
  a set `K' s` of `σ ⁻¹' T` that meets the closed stratum of `s` in `K s`, the pair of the closed
  stratum of `s` in `σ ⁻¹' T` and its complement of `K' s` is homeomorphic to the pair
  `(M^{≤s}, M^{≤s} \ K s)`, since the closed stratum lies in `σ ⁻¹' T`. It commutes with the
  inclusions of pairs along two families
  (`stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap`). Tau Ceti's
  `TopCat.restrictPreimagePairRestrictPreimageIso` is the same isomorphism for pairs whose
  subspaces are written as preimages under the inclusion of `σ ⁻¹' T`, which those of
  `SymplecticGeometry.stratumPairAlong` are not.
* `SymplecticGeometry.stratumChainsAlongRestrictPreimageIso`: the induced isomorphism of relative
  chains, with any coefficients, the image of the isomorphism of pairs under Tau Ceti's
  `TopPair.singularChainComplexFunctor`. It turns the maps
  `SymplecticGeometry.stratumChainsAlongToPair` along maps of pairs out of the closed strata of
  `M` into those along their composites with the isomorphism of pairs
  (`stratumChainsAlongRestrictPreimageIso_hom_comp_stratumChainsAlongToPair`), and it and its
  inverse commute with the stratum maps of `L` and of its restriction
  (`stratumChainsAlongRestrictPreimageIso_hom_comp_stratumChainsAlongMap`,
  `stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv`) and with the maps
  `SymplecticGeometry.stratumChainsAlongHom` between two families
  (`stratumChainsAlongHom_comp_stratumChainsAlongRestrictPreimageIso_inv`), and both commute
  with the changes of coefficients
  (`stratumChainsAlongRestrictPreimageIso_hom_comp_singularChainComplexFunctor_map_app`,
  `stratumChainsAlongRestrictPreimageIso_inv_comp_singularChainComplexFunctor_map_app`).
* `SymplecticGeometry.stratumPairRestrictPreimageIso` and
  `SymplecticGeometry.stratumChainsRestrictPreimageIso`: for a point `p` of `σ ⁻¹' T`, the same
  isomorphisms for the constant families `{p}` of `M` and of `σ ⁻¹' T`, between the pairs
  `SymplecticGeometry.stratumPair` and the chains `SymplecticGeometry.stratumChains`, and their
  lemmas as cases of those along families. The isomorphism of pairs commutes with the inclusions
  of closed strata (`SymplecticGeometry.stratumPairRestrictPreimageIso_hom_comp_stratumPairMap`),
  a `simp` lemma at a point. Besides, it commutes with the inclusions into `(M, M \ {p})`
  (`SymplecticGeometry.stratumPairRestrictPreimageIso_hom_comp_restrictPreimagePairMap`); so the
  isomorphism of chains, followed by the map into the relative chains of `(M, M \ {p})`, is the
  map of the closed stratum of `σ ⁻¹' T` into those of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` followed by
  the inclusion into `(M, M \ {p})`
  (`stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair_restrictPreimagePairMap`).
* `SymplecticGeometry.pointStratumChainsRestrictPreimageIso`: the isomorphism of chains at the
  stratum of `p` itself, typed with that stratum written as `T.restrictPreimage σ p` on the side of
  `σ ⁻¹' T` and as `σ p` on the side of `M`, in the coefficients and in the closed stratum, which
  are the forms that `SymplecticGeometry.stratifiedChainsHomologyIso` uses for the two spaces.
  In homology, its inverse and that of `SymplecticGeometry.stratumChainsRestrictPreimageIso`
  commute with a change of coefficients out of the line of `σ p`
  (`homologyMap_map_app_comp_homologyMap_stratumChainsRestrictPreimageIso_inv`).
* `SymplecticGeometry.boundaryPointChainsRestrictPreimageIso`: for `T ⊆ T'` and a point `p` of
  `σ ⁻¹' T`, the isomorphism of the relative chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` with those of
  the pair `SymplecticGeometry.boundaryPointPair` of the preimage of `σ ⁻¹' T` in the space
  `σ ⁻¹' T'`, induced by the isomorphism of pairs `TopPair.ofSubsetComplSingletonPreimageValIso`.
  For `T = Iio t` and `T' = Iic t` it compares the boundary `M^{<t}` of the closed stratum, as a
  space, with the same boundary as a subset of `M^{≤t}`, as Pardon's proof of Proposition 6.2.3
  does. For lower sets `T ⊆ T'` it turns the map from the chains of a closed stratum of `σ ⁻¹' T`
  into those of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` into the map from the chains of the same closed
  stratum of `σ ⁻¹' T'` along `SymplecticGeometry.stratumPairToBoundary`, the two closed strata
  being compared by `SymplecticGeometry.stratumChainsRestrictPreimageIso`
  (`SymplecticGeometry.stratumChainsToPair_comp_boundaryPointChainsRestrictPreimageIso_hom`, from
  the same statement for pairs,
  `SymplecticGeometry.restrictPreimagePairMap_comp_ofSubsetComplSingletonPreimageValIso_hom`).

**The boundary of a cell-like manifold.** Let `σ` be cell-like on a manifold with boundary
`(M, B)` of dimension `d`, and let `T` be the lower closure of its boundary faces, so that
`σ ⁻¹' T = B` (`TauCeti.IsCellLike.preimage_lowerClosure_eq`) and `σ ⁻¹' T` is a manifold of
dimension `d - 1` without boundary
(`TauCeti.IsCellLike.isManifoldBoundaryPair_univ_preimage_lowerClosure`). Pardon's proof of
Proposition 6.2.3 at a point of `B` applies the case of an interior point to `σ ⁻¹' T`; two more
facts make this possible.

* `SymplecticGeometry.StratumLines.IsBoundarySignCompatible.isTopSignCompatible_restrictPreimage`:
  for a cell-like `σ` and any `T` with `σ ⁻¹' T ⊆ B`, the sign condition
  `StratumLines.IsBoundarySignCompatible` at a point of `σ ⁻¹' T` gives the sign condition
  `StratumLines.IsTopSignCompatible` of `L.restrictPreimage T` in dimension `d - 1` there.
* `SymplecticGeometry.boundaryPointChainsIsoOfPreimageEq`: for `σ ⁻¹' T = B` and a point `p` of
  `σ ⁻¹' T`, the isomorphism of the relative chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` with those of
  `SymplecticGeometry.boundaryPointPair p B`, induced by `TopPair.ofSubsetComplSingletonIsoOfEq`.
  For a lower set `T` it turns the map from the chains of a closed stratum of `σ ⁻¹' T` into the
  map from the chains of the same closed stratum of `M` along
  `SymplecticGeometry.stratumPairToBoundary`
  (`SymplecticGeometry.stratumChainsToPair_comp_boundaryPointChainsIsoOfPreimageEq_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and the proof of
  Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  {M : Type w} {σ : M → S}

section Lines

variable [Preadditive C]

/-- The restriction of coefficient lines on the strata of `σ : M → S` to the stratification
`T.restrictPreimage σ` of `σ ⁻¹' T` by `T`: the lines of the strata in `T`, with the same
coboundaries. It is exposed so that the lines and coboundaries of the restriction are those of `L`
by definition, as the chains of the restriction are compared with those of `M`, and reducible so
that rewriting sees the chains of a stratum for both lines as the same complex. As `simp` unfolds
`(L.restrictPreimage T).line s` to `L.line ↑s`, statements about the restriction write its lines in
that form, so that a lemma and its `@[reassoc]` form agree. -/
@[expose, reducible]
def StratumLines.restrictPreimage (L : StratumLines σ dim C) (T : Set S) :
    StratumLines (T.restrictPreimage σ) (fun t ↦ dim t) C where
  line t := L.line t
  coboundary _ _ hst hdim := L.coboundary (Subtype.coe_lt_coe.2 hst) hdim
  coboundary_comp_coboundary _ _ _ _ hs₀ hst htu hst' ht'u hne hs hu hs' hu' :=
    L.coboundary_comp_coboundary (nonempty_preimage_restrictPreimage_singleton_iff T |>.1 hs₀)
      (Subtype.coe_lt_coe.2 hst) (Subtype.coe_lt_coe.2 htu) (Subtype.coe_lt_coe.2 hst')
      (Subtype.coe_lt_coe.2 ht'u) (Subtype.coe_injective.ne hne) hs hu hs' hu'

variable (L : StratumLines σ dim C)

/-- The coboundaries into the line of a stratum `t` from the lines of the strata `s < t` of one
dimension less, indexed by the strata of the boundary `σ ⁻¹' Iio t` of the closed stratum of `t`. -/
def StratumLines.coboundaryToTop (t : S) (s : Iio t) (hs : dim s = dim t - 1) :
    L.line s ⟶ L.line t :=
  (L.coboundary (mem_Iio.1 s.property) (by omega)).hom

theorem StratumLines.coboundaryToTop_def (t : S) (s : Iio t) (hs : dim s = dim t - 1) :
    L.coboundaryToTop t s hs = (L.coboundary (mem_Iio.1 s.property) (by omega)).hom :=
  (rfl)

/-- The coboundaries into the line of `t` satisfy the sign condition, for the strata of dimension
`dim t - 1` of the boundary `σ ⁻¹' Iio t` of the closed stratum of `t`, at every point of that
boundary. This is `StratumLines.coboundary_comp_coboundary` for the diamonds with top `t`. -/
theorem StratumLines.isTopSignCompatible_coboundaryToTop (t : S) (p : σ ⁻¹' Iio t) :
    (L.restrictPreimage (Iio t)).IsTopSignCompatible p (dim t - 1) (L.coboundaryToTop t) := by
  refine (isTopSignCompatible_iff ..).2 fun s u u' _ hs₀ hsu hsu' hne hu hu' hud hu'd ↦ ?_
  simp only [coboundaryToTop_def]
  exact L.coboundary_comp_coboundary (nonempty_preimage_restrictPreimage_singleton_iff _ |>.1 hs₀)
    (Subtype.coe_lt_coe.2 hsu) (mem_Iio.1 u.property) (Subtype.coe_lt_coe.2 hsu')
    (mem_Iio.1 u'.property) (Subtype.coe_injective.ne hne) hu (by omega) hu' (by omega)

end Lines

variable [TopologicalSpace M]

section BoundarySign

variable [Preadditive C] {L : StratumLines σ dim C} {T : Set S} {B : Set M}

/-- **The sign condition on the boundary as a stratified space.** Let `σ` be cell-like, and let
`T` be a set of strata whose preimage lies in a set `B`, such as the strata below the boundary
faces of a cell-like manifold with boundary `B`, whose preimage is `B`
(`TauCeti.IsCellLike.preimage_lowerClosure_eq`). If morphisms `f s : L.line s ⟶ R` on the strata
of dimension `d - 1` satisfy the sign condition `StratumLines.IsBoundarySignCompatible` at a point
`p` of `σ ⁻¹' T`, then their restriction to the strata in `T` satisfies the sign condition
`StratumLines.IsTopSignCompatible` at `p` for `L.restrictPreimage T` and the dimension `d - 1`:
a stratum of `T` above a nonempty one is nonempty, as a cell-like closed stratum is the closure
of its stratum, so it has a point in `B`. -/
theorem StratumLines.IsBoundarySignCompatible.isTopSignCompatible_restrictPreimage
    (h : TauCeti.IsCellLike σ dim) (hTB : σ ⁻¹' T ⊆ B) {p : σ ⁻¹' T} {d : ℤ} {R : C}
    {f : ∀ s, dim s + 1 = d → (L.line s ⟶ R)} (hf : L.IsBoundarySignCompatible (p : M) B d f) :
    (L.restrictPreimage T).IsTopSignCompatible p (d - 1) fun t ht ↦ f t (by omega) := by
  refine (isTopSignCompatible_iff ..).2 fun s t t' hps ⟨z, hz⟩ hst hst' htt' ht ht' htd _ ↦ ?_
  rw [mem_preimage, mem_singleton_iff] at hz
  -- A stratum of `T` above the nonempty stratum `s` has a point, which lies in `B`.
  have hmem {u : T} (hsu : s < u) : ∃ w ∈ B, σ w = u := by
    obtain ⟨w, -, hw⟩ := h.isCellLikeOn_univ.inter_preimage_singleton_nonempty_iff.2
      ⟨z.val, mem_univ _, (congrArg Subtype.val hz).le.trans (Subtype.coe_le_coe.2 hsu.le)⟩
    rw [mem_preimage, mem_singleton_iff] at hw
    exact ⟨w, hTB (show σ w ∈ T from hw ▸ u.property), hw⟩
  exact (isBoundarySignCompatible_iff ..).1 hf (Subtype.coe_le_coe.2 hps)
    ⟨z.val, hTB z.property, congrArg Subtype.val hz⟩
    (hmem hst) (hmem hst') (Subtype.coe_lt_coe.2 hst) (Subtype.coe_lt_coe.2 hst')
    (Subtype.coe_injective.ne htt') ht ht' (by omega) (by omega)

end BoundarySign

section LowerSet

variable {T : Set S} (hT : IsLowerSet T)

/-! ### Closed strata along a family -/

section Along

variable (σ) (K : S → Set M) (K' : T → Set (σ ⁻¹' T))

section Pairs

include hT in
/-- For a lower set `T`, `s ∈ T`, and sets `K s` of `M` and `K' s` of `σ ⁻¹' T` that meet the
closed stratum of `s` in the same points, the isomorphism of the pair of the closed stratum of `s`
in `σ ⁻¹' T` and its complement of `K' s` with the pair `(M^{≤s}, M^{≤s} \ K s)`, given by the
inclusion of `σ ⁻¹' T` into `M`. -/
def stratumPairAlongRestrictPreimageIso (s : T)
    (hKK' : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
    (hK'K : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s) :
    stratumPairAlong (T.restrictPreimage σ) K' s ≅ stratumPairAlong σ K s where
  hom := TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨x.val.val, mem_preimage.1 ((preimage_restrictPreimage_Iic T s).subset x.property)⟩,
      by fun_prop⟩
    fun _ hx ↦ ⟨Subtype.property _, fun hxK ↦ hx.2 (hKK' ⟨hx.1, hxK⟩)⟩
  inv := TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨⟨x.val, preimage_mono (hT.Iic_subset s.property) x.property⟩,
      (preimage_restrictPreimage_Iic T s).superset (mem_preimage.2 x.property)⟩, by fun_prop⟩
    fun x hx ↦ ⟨Subtype.property _, fun hxK ↦ hx.2 (hK'K
      ⟨(preimage_restrictPreimage_Iic T s).superset (mem_preimage.2 x.property), hxK⟩)⟩
  hom_inv_id := (TopPair.ofInclusionMap_comp ..).symm.trans TopPair.ofInclusionMap_id
  inv_hom_id := (TopPair.ofInclusionMap_comp ..).symm.trans TopPair.ofInclusionMap_id

variable (s : T) (hKK' : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
  (hK'K : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)

/-- The map of ambient spaces of `SymplecticGeometry.stratumPairAlongRestrictPreimageIso` is the
inclusion of `σ ⁻¹' T` into `M`, on the closed stratum of `s`. -/
@[simp]
theorem stratumPairAlongRestrictPreimageIso_hom_fst :
    TopPair.Hom.fst (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).hom =
      TopCat.ofHom
        ⟨fun x ↦ ⟨x.val.val,
          mem_preimage.1 ((preimage_restrictPreimage_Iic T s).subset x.property)⟩, by fun_prop⟩ :=
  TopPair.ofInclusionMap_fst _ _

/-- The map of ambient spaces of the inverse of
`SymplecticGeometry.stratumPairAlongRestrictPreimageIso` sends a point of the closed stratum of
`s` in `M` to the same point of `σ ⁻¹' T`. -/
@[simp]
theorem stratumPairAlongRestrictPreimageIso_inv_fst :
    TopPair.Hom.fst (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).inv =
      TopCat.ofHom ⟨fun x ↦ ⟨⟨x.val, preimage_mono (hT.Iic_subset s.property) x.property⟩,
        (preimage_restrictPreimage_Iic T s).superset (mem_preimage.2 x.property)⟩,
        by fun_prop⟩ :=
  TopPair.ofInclusionMap_fst _ _

/-- `SymplecticGeometry.stratumPairAlongRestrictPreimageIso` is the identity on points. -/
theorem stratumPairAlongRestrictPreimageIso_hom_fst_apply
    (x : (T.restrictPreimage σ ⁻¹' Iic s : Set (σ ⁻¹' T))) :
    (TopPair.Hom.fst (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).hom x).val =
      x.val.val := by
  rw [stratumPairAlongRestrictPreimageIso_hom_fst, TopCat.ofHom_apply, ContinuousMap.coe_mk]

/-- The inverse of `SymplecticGeometry.stratumPairAlongRestrictPreimageIso` is the identity on
points. -/
theorem stratumPairAlongRestrictPreimageIso_inv_fst_apply (x : (σ ⁻¹' Iic (s : S) : Set M)) :
    ((TopPair.Hom.fst (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).inv x).val).val =
      x.val := by
  rw [stratumPairAlongRestrictPreimageIso_inv_fst, TopCat.ofHom_apply, ContinuousMap.coe_mk]

variable {K K'}

/-- The isomorphisms of pairs along families commute with the inclusions of pairs along two
families `K₁` and `K₂` of `M`, and along two families `K₁'` and `K₂'` of `σ ⁻¹' T`. -/
@[reassoc]
theorem stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap {K₁ K₂ : S → Set M}
    {K₁' K₂' : T → Set (σ ⁻¹' T)} {s t : T}
    (hKK'₁ : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K₁ s ⊆ K₁' s)
    (hK'K₁ : T.restrictPreimage σ ⁻¹' Iic s ∩ K₁' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K₁ s)
    (hKK'₂ : T.restrictPreimage σ ⁻¹' Iic t ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ t ⊆ K₂' t)
    (hK'K₂ : T.restrictPreimage σ ⁻¹' Iic t ∩ K₂' t ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ t)
    (hst : s ≤ t) (hK : σ ⁻¹' Iic (s : S) ∩ K₂ t ⊆ K₁ s)
    (hK' : T.restrictPreimage σ ⁻¹' Iic s ∩ K₂' t ⊆ K₁' s) :
    (stratumPairAlongRestrictPreimageIso σ hT K₁ K₁' s hKK'₁ hK'K₁).hom ≫
        stratumPairAlongMap K₁ K₂ (Subtype.coe_le_coe.2 hst) hK =
      stratumPairAlongMap K₁' K₂' hst hK' ≫
        (stratumPairAlongRestrictPreimageIso σ hT K₂ K₂' t hKK'₂ hK'K₂).hom := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext ?_)
  simp [TopPair.Hom.fst_comp, stratumPairAlongMap_fst]

end Pairs

section Chains

variable [HasCoproducts.{w} C] [Preadditive C]

/-- For a lower set `T`, `s ∈ T`, and sets `K s` of `M` and `K' s` of `σ ⁻¹' T` that meet the
closed stratum of `s` in the same points, the isomorphism of the relative chains, with
coefficients in `R`, of the closed stratum of `s` in `σ ⁻¹' T` relative to the complement of
`K' s` with those of `(M^{≤s}, M^{≤s} \ K s)`, induced by the isomorphism of pairs
`SymplecticGeometry.stratumPairAlongRestrictPreimageIso`. -/
def stratumChainsAlongRestrictPreimageIso (R : C) (s : T)
    (hKK' : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
    (hK'K : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s) :
    stratumChainsAlong C (T.restrictPreimage σ) K' R s ≅ stratumChainsAlong C σ K R s :=
  ((TopPair.singularChainComplexFunctor C).obj R).mapIso
    (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K)

variable (R : C) (s : T)
  (hKK' : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
  (hK'K : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)

theorem stratumChainsAlongRestrictPreimageIso_hom :
    (stratumChainsAlongRestrictPreimageIso σ hT K K' R s hKK' hK'K).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).hom :=
  (rfl)

theorem stratumChainsAlongRestrictPreimageIso_inv :
    (stratumChainsAlongRestrictPreimageIso σ hT K K' R s hKK' hK'K).inv =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).inv :=
  (rfl)

/-- The isomorphisms of chains along families commute with the changes of coefficients along a
morphism `f : X ⟶ Y`. -/
@[reassoc]
theorem stratumChainsAlongRestrictPreimageIso_hom_comp_singularChainComplexFunctor_map_app
    {X Y : C} (f : X ⟶ Y) :
    (stratumChainsAlongRestrictPreimageIso σ hT K K' X s hKK' hK'K).hom ≫
        ((TopPair.singularChainComplexFunctor C).map f).app (stratumPairAlong σ K s) =
      ((TopPair.singularChainComplexFunctor C).map f).app
          (stratumPairAlong (T.restrictPreimage σ) K' s) ≫
        (stratumChainsAlongRestrictPreimageIso σ hT K K' Y s hKK' hK'K).hom := by
  rw [stratumChainsAlongRestrictPreimageIso_hom, stratumChainsAlongRestrictPreimageIso_hom]
  exact ((TopPair.singularChainComplexFunctor C).map f).naturality _

/-- The inverses of the isomorphisms of chains along families commute with the changes of
coefficients along a morphism `f : X ⟶ Y`. -/
@[reassoc]
theorem stratumChainsAlongRestrictPreimageIso_inv_comp_singularChainComplexFunctor_map_app
    {X Y : C} (f : X ⟶ Y) :
    (stratumChainsAlongRestrictPreimageIso σ hT K K' X s hKK' hK'K).inv ≫
        ((TopPair.singularChainComplexFunctor C).map f).app
          (stratumPairAlong (T.restrictPreimage σ) K' s) =
      ((TopPair.singularChainComplexFunctor C).map f).app (stratumPairAlong σ K s) ≫
        (stratumChainsAlongRestrictPreimageIso σ hT K K' Y s hKK' hK'K).inv := by
  rw [stratumChainsAlongRestrictPreimageIso_inv, stratumChainsAlongRestrictPreimageIso_inv]
  exact ((TopPair.singularChainComplexFunctor C).map f).naturality _

variable {K K'}

/-- The isomorphism of chains along families, followed by the map from the chains of the closed
stratum of `s` in `M` along `K` given by a map of pairs `g` and a morphism `f` of coefficients, is
the map from the chains of the closed stratum of `s` in `σ ⁻¹' T` along `K'` given by the
isomorphism of pairs followed by `g`, and `f`. -/
@[reassoc]
theorem stratumChainsAlongRestrictPreimageIso_hom_comp_stratumChainsAlongToPair {P : TopPair.{w}}
    (g : stratumPairAlong σ K s ⟶ P) {X Y : C} (f : X ⟶ Y) :
    (stratumChainsAlongRestrictPreimageIso σ hT K K' X s hKK' hK'K).hom ≫
        stratumChainsAlongToPair K g f =
      stratumChainsAlongToPair K'
        ((stratumPairAlongRestrictPreimageIso σ hT K K' s hKK' hK'K).hom ≫ g) f := by
  rw [stratumChainsAlongRestrictPreimageIso_hom, stratumChainsAlongToPair_def,
    stratumChainsAlongToPair_def, NatTrans.naturality_assoc, Functor.map_comp]

/-- The isomorphisms of chains along `K` and `K'` commute with the stratum maps along `K'` of the
restricted lines `L.restrictPreimage T` and along `K` of `L`. -/
@[reassoc]
theorem stratumChainsAlongRestrictPreimageIso_hom_comp_stratumChainsAlongMap
    (L : StratumLines σ dim C) {s t : T}
    (hKK's : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
    (hK'Ks : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)
    (hKK't : T.restrictPreimage σ ⁻¹' Iic t ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K t ⊆ K' t)
    (hK'Kt : T.restrictPreimage σ ⁻¹' Iic t ∩ K' t ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K t)
    (hst : s < t) (hdim : dim t = dim s + 1)
    (hK : σ ⁻¹' Iic (s : S) ∩ K t ⊆ K s) (hK' : T.restrictPreimage σ ⁻¹' Iic s ∩ K' t ⊆ K' s) :
    (stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line s) s hKK's hK'Ks).hom ≫
        stratumChainsAlongMap L (Subtype.coe_lt_coe.2 hst) hdim hK =
      stratumChainsAlongMap (L.restrictPreimage T) hst hdim hK' ≫
        (stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line t) t hKK't hK'Kt).hom := by
  rw [stratumChainsAlongMap_def,
    stratumChainsAlongRestrictPreimageIso_hom_comp_stratumChainsAlongToPair,
    stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap σ hT hKK's hK'Ks hKK't hK'Kt
      hst.le hK hK',
    stratumChainsAlongMap_def, stratumChainsAlongRestrictPreimageIso_hom]
  exact (stratumChainsAlongToPair_comp_map ..).symm

/-- The inverses of the isomorphisms of chains along `K` and `K'` commute with the stratum maps
along `K` of `L` and along `K'` of the restricted lines `L.restrictPreimage T`. -/
@[reassoc]
theorem stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv
    (L : StratumLines σ dim C) {s t : T}
    (hKK's : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K s ⊆ K' s)
    (hK'Ks : T.restrictPreimage σ ⁻¹' Iic s ∩ K' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K s)
    (hKK't : T.restrictPreimage σ ⁻¹' Iic t ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K t ⊆ K' t)
    (hK'Kt : T.restrictPreimage σ ⁻¹' Iic t ∩ K' t ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K t)
    (hst : s < t) (hdim : dim t = dim s + 1)
    (hK : σ ⁻¹' Iic (s : S) ∩ K t ⊆ K s) (hK' : T.restrictPreimage σ ⁻¹' Iic s ∩ K' t ⊆ K' s) :
    stratumChainsAlongMap L (Subtype.coe_lt_coe.2 hst) hdim hK ≫
        (stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line t) t hKK't hK'Kt).inv =
      (stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line s) s hKK's hK'Ks).inv ≫
        stratumChainsAlongMap (L.restrictPreimage T) hst hdim hK' := by
  rw [← cancel_epi (stratumChainsAlongRestrictPreimageIso σ hT K K' (L.line s) s hKK's hK'Ks).hom,
    Iso.hom_inv_id_assoc,
    stratumChainsAlongRestrictPreimageIso_hom_comp_stratumChainsAlongMap_assoc σ hT L hKK's hK'Ks
      hKK't hK'Kt hst hdim hK hK',
    Iso.hom_inv_id, Category.comp_id]

/-- The inverses of the isomorphisms of chains commute with the maps
`SymplecticGeometry.stratumChainsAlongHom` from the chains along `K₁` to those along `K₂` in `M`
and from the chains along `K₁'` to those along `K₂'` in `σ ⁻¹' T`. -/
@[reassoc]
theorem stratumChainsAlongHom_comp_stratumChainsAlongRestrictPreimageIso_inv {K₁ K₂ : S → Set M}
    {K₁' K₂' : T → Set (σ ⁻¹' T)}
    (hKK'₁ : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K₁ s ⊆ K₁' s)
    (hK'K₁ : T.restrictPreimage σ ⁻¹' Iic s ∩ K₁' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K₁ s)
    (hKK'₂ : T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ s ⊆ K₂' s)
    (hK'K₂ : T.restrictPreimage σ ⁻¹' Iic s ∩ K₂' s ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' K₂ s)
    (hK : ∀ s, σ ⁻¹' Iic s ∩ K₂ s ⊆ K₁ s)
    (hK' : ∀ s, T.restrictPreimage σ ⁻¹' Iic s ∩ K₂' s ⊆ K₁' s) :
    stratumChainsAlongHom σ K₁ K₂ hK R s ≫
        (stratumChainsAlongRestrictPreimageIso σ hT K₂ K₂' R s hKK'₂ hK'K₂).inv =
      (stratumChainsAlongRestrictPreimageIso σ hT K₁ K₁' R s hKK'₁ hK'K₁).inv ≫
        stratumChainsAlongHom (T.restrictPreimage σ) K₁' K₂' hK' R s := by
  rw [← cancel_epi (stratumChainsAlongRestrictPreimageIso σ hT K₁ K₁' R s hKK'₁ hK'K₁).hom,
    Iso.hom_inv_id_assoc, stratumChainsAlongHom_def, stratumChainsAlongHom_def,
    stratumChainsAlongRestrictPreimageIso_hom, stratumChainsAlongRestrictPreimageIso_inv,
    ← Functor.map_comp, ← Functor.map_comp,
    stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap_assoc σ hT hKK'₁ hK'K₁ hKK'₂
      hK'K₂ le_rfl,
    Iso.hom_inv_id, Category.comp_id]

end Chains

end Along

/-! ### Closed strata at a point

The isomorphisms of closed strata at a point `p` of `σ ⁻¹' T` are those along the constant
families `{p}` of `M` and of `σ ⁻¹' T`, as the pairs and chains of closed strata at a point are
those along the constant families. -/

variable (p : σ ⁻¹' T)

section Pairs

/-- For a lower set `T`, a point `p` of `σ ⁻¹' T` and `s ∈ T`, the isomorphism of the pair of the
closed stratum of `s` in `σ ⁻¹' T` and its complement of `p` with the pair of the closed stratum of
`s` in `M` and its complement of `p`, given by the inclusion of `σ ⁻¹' T` into `M`: the isomorphism
`SymplecticGeometry.stratumPairAlongRestrictPreimageIso` for the constant families `{p}`. -/
abbrev stratumPairRestrictPreimageIso (s : T) :
    stratumPair (T.restrictPreimage σ) p s ≅ stratumPair σ p.val s :=
  stratumPairAlongRestrictPreimageIso σ hT (fun _ ↦ {p.val}) (fun _ ↦ {p}) s
    (inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).subset)
    (inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).superset)

/-- The isomorphism of pairs of closed strata commutes with the inclusions of closed strata. -/
@[reassoc (attr := simp)]
theorem stratumPairRestrictPreimageIso_hom_comp_stratumPairMap {s t : T} (hst : s ≤ t) :
    (stratumPairRestrictPreimageIso hT p s).hom ≫
        stratumPairMap σ p.val (Subtype.coe_le_coe.2 hst) =
      stratumPairMap (T.restrictPreimage σ) p hst ≫
        (stratumPairRestrictPreimageIso hT p t).hom :=
  stratumPairAlongRestrictPreimageIso_hom_comp_stratumPairAlongMap σ hT _ _ _ _ hst _ _

/-- The isomorphism of pairs of closed strata, followed by the inclusion of the pair of the closed
stratum of `s` in `M` into `(M, M \ {p})`, is the inclusion of the pair of the closed stratum of
`s` in `σ ⁻¹' T` into `(σ ⁻¹' T, σ ⁻¹' T \ {p})`, followed by the inclusion into
`(M, M \ {p})`. -/
@[reassoc]
theorem stratumPairRestrictPreimageIso_hom_comp_restrictPreimagePairMap (s : T) :
    (stratumPairRestrictPreimageIso hT p s).hom ≫
        TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p.val}ᶜ : Set M) (Iic (s : S)) =
      TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
          ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s) ≫
        TopPair.ofSubsetComplSingletonSubtypeValMap p :=
  TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.restrictPreimagePairMap_fst,
      TopCat.restrictPreimagePairMap_fst, TopPair.ofSubsetComplSingletonSubtypeValMap_fst,
      stratumPairAlongRestrictPreimageIso_hom_fst]
    rfl)

end Pairs

section Chains

variable [HasCoproducts.{w} C] [Preadditive C]

/-- For a lower set `T`, a point `p` of `σ ⁻¹' T` and `s ∈ T`, the isomorphism of the relative
chains of the closed stratum of `s` in `σ ⁻¹' T` with those of the closed stratum of `s` in `M`,
both relative to the complement of `p` and with coefficients in `R`: the isomorphism
`SymplecticGeometry.stratumChainsAlongRestrictPreimageIso` for the constant families `{p}`,
induced by `SymplecticGeometry.stratumPairRestrictPreimageIso`. -/
abbrev stratumChainsRestrictPreimageIso (R : C) (s : T) :
    stratumChains C (T.restrictPreimage σ) p R s ≅ stratumChains C σ p.val R s :=
  stratumChainsAlongRestrictPreimageIso σ hT (fun _ ↦ {p.val}) (fun _ ↦ {p}) R s
    (inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).subset)
    (inter_subset_right.trans (Subtype.val_injective.preimage_singleton p).superset)

theorem stratumChainsRestrictPreimageIso_hom (R : C) (s : T) :
    (stratumChainsRestrictPreimageIso hT p R s).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairRestrictPreimageIso hT p s).hom :=
  stratumChainsAlongRestrictPreimageIso_hom ..

theorem stratumChainsRestrictPreimageIso_inv (R : C) (s : T) :
    (stratumChainsRestrictPreimageIso hT p R s).inv =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (stratumPairRestrictPreimageIso hT p s).inv :=
  stratumChainsAlongRestrictPreimageIso_inv ..

/-- For a lower set `T` and a point `p` of `σ ⁻¹' T`, the isomorphism of the chains of the stratum
of `p` in `σ ⁻¹' T`, with coefficients in its line for `L.restrictPreimage T`, with the chains of
the stratum of `p` in `M`, with coefficients in its line for `L`, both relative to the complement
of `p`. It is `SymplecticGeometry.stratumChainsRestrictPreimageIso` at `T.restrictPreimage σ p`,
whose image in `S` is `σ p` only once `Set.restrictPreimage` is unfolded; here each side writes
the stratum of `p` as `SymplecticGeometry.stratifiedChainsHomologyIso` does for its space, so that
it composes with those isomorphisms for `σ ⁻¹' T` and for `M` without unfolding. -/
def pointStratumChainsRestrictPreimageIso (L : StratumLines σ dim C) :
    stratumChains C (T.restrictPreimage σ) p
        ((L.restrictPreimage T).line (T.restrictPreimage σ p)) (T.restrictPreimage σ p) ≅
      stratumChains C σ p.val (L.line (σ p.val)) (σ p.val) :=
  stratumChainsRestrictPreimageIso hT p _ _

/-- `SymplecticGeometry.pointStratumChainsRestrictPreimageIso` is
`SymplecticGeometry.stratumChainsRestrictPreimageIso` at the stratum of `p` in `σ ⁻¹' T`. Its two
sides have the same type only once `Set.restrictPreimage` is unfolded: proofs rewrite with it
before they unfold the stratum of `p`. -/
theorem pointStratumChainsRestrictPreimageIso_def (L : StratumLines σ dim C) :
    pointStratumChainsRestrictPreimageIso hT p L =
      stratumChainsRestrictPreimageIso hT p (L.line (T.restrictPreimage σ p))
        (T.restrictPreimage σ p) :=
  (rfl)

/-- The isomorphisms of chains of closed strata commute with the changes of coefficients along a
morphism `f : X ⟶ Y`. -/
@[reassoc]
theorem stratumChainsRestrictPreimageIso_hom_comp_singularChainComplexFunctor_map_app (s : T)
    {X Y : C} (f : X ⟶ Y) :
    (stratumChainsRestrictPreimageIso hT p X s).hom ≫
        ((TopPair.singularChainComplexFunctor C).map f).app (stratumPair σ p.val s) =
      ((TopPair.singularChainComplexFunctor C).map f).app
          (stratumPair (T.restrictPreimage σ) p s) ≫
        (stratumChainsRestrictPreimageIso hT p Y s).hom :=
  stratumChainsAlongRestrictPreimageIso_hom_comp_singularChainComplexFunctor_map_app ..

/-- The inverses of the isomorphisms of chains of closed strata commute with the changes of
coefficients along a morphism `f : X ⟶ Y`. -/
@[reassoc]
theorem stratumChainsRestrictPreimageIso_inv_comp_singularChainComplexFunctor_map_app (s : T)
    {X Y : C} (f : X ⟶ Y) :
    (stratumChainsRestrictPreimageIso hT p X s).inv ≫
        ((TopPair.singularChainComplexFunctor C).map f).app
          (stratumPair (T.restrictPreimage σ) p s) =
      ((TopPair.singularChainComplexFunctor C).map f).app (stratumPair σ p.val s) ≫
        (stratumChainsRestrictPreimageIso hT p Y s).inv :=
  stratumChainsAlongRestrictPreimageIso_inv_comp_singularChainComplexFunctor_map_app ..

/-- In homology, the change of coefficients along `g : L.line (σ p) ⟶ R` on the chains of the
stratum of `p` in `M`, followed by the inverse of the isomorphism of chains, is the inverse of
`SymplecticGeometry.pointStratumChainsRestrictPreimageIso`, followed by the change of coefficients
along `g` on the chains of the stratum of `p` in `σ ⁻¹' T`, whose line for `L.restrictPreimage T`
is that of `σ p` for `L`. -/
theorem homologyMap_map_app_comp_homologyMap_stratumChainsRestrictPreimageIso_inv
    [CategoryWithHomology C] (L : StratumLines σ dim C) {R : C} (g : L.line (σ p.val) ⟶ R)
    (j : ℕ) :
    HomologicalComplex.homologyMap (((TopPair.singularChainComplexFunctor C).map g).app
          (stratumPair σ p.val (σ p.val))) j ≫
        HomologicalComplex.homologyMap
          (stratumChainsRestrictPreimageIso hT p R (T.restrictPreimage σ p)).inv j =
      HomologicalComplex.homologyMap (pointStratumChainsRestrictPreimageIso hT p L).inv j ≫
        HomologicalComplex.homologyMap (((TopPair.singularChainComplexFunctor C).map
          (X := (L.restrictPreimage T).line (T.restrictPreimage σ p)) g).app
            (stratumPair (T.restrictPreimage σ) p (T.restrictPreimage σ p))) j := by
  rw [pointStratumChainsRestrictPreimageIso_def]
  exact (HomologicalComplex.homologyMap_comp _ _ j).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · j)
      (stratumChainsRestrictPreimageIso_inv_comp_singularChainComplexFunctor_map_app hT p
        (T.restrictPreimage σ p) g).symm).trans (HomologicalComplex.homologyMap_comp _ _ j))

/-- The isomorphism of chains of closed strata, followed by the map from the chains of the closed
stratum of `s` in `M` along a map of pairs `g` and a morphism `f` of coefficients, is the map from
the chains of the closed stratum of `s` in `σ ⁻¹' T` along the isomorphism of pairs followed by
`g`, and `f`. -/
@[reassoc]
theorem stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair {s : T} {P : TopPair.{w}}
    (g : stratumPair σ p.val s ⟶ P) {X R : C} (f : X ⟶ R) :
    (stratumChainsRestrictPreimageIso hT p X s).hom ≫ stratumChainsToPair p.val g f =
      stratumChainsToPair p ((stratumPairRestrictPreimageIso hT p s).hom ≫ g) f :=
  stratumChainsAlongRestrictPreimageIso_hom_comp_stratumChainsAlongToPair ..

/-- The isomorphism of chains of closed strata, followed by the map from the chains of the closed
stratum of `s` in `M` to the relative chains of `(M, M \ {p})` along the inclusion and a morphism
`f` of coefficients, is the map from the chains of the closed stratum of `s` in `σ ⁻¹' T` to the
relative chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` along the inclusion and `f`, followed by the map
induced by the inclusion of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` into `(M, M \ {p})`. -/
@[reassoc]
theorem stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair_restrictPreimagePairMap
    (s : T) {X R : C} (f : X ⟶ R) :
    (stratumChainsRestrictPreimageIso hT p X s).hom ≫
        stratumChainsToPair p.val
          (TopCat.restrictPreimagePairMap (X := TopCat.of M) σ ({p.val}ᶜ : Set M) (Iic (s : S)))
          f =
      stratumChainsToPair p
          (TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
            ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s)) f ≫
        ((TopPair.singularChainComplexFunctor C).obj R).map
          (TopPair.ofSubsetComplSingletonSubtypeValMap p) := by
  rw [stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair,
    stratumPairRestrictPreimageIso_hom_comp_restrictPreimagePairMap, stratumChainsToPair_comp_map]

/-- The isomorphisms of chains of closed strata commute with the stratum maps of the restricted
lines `L.restrictPreimage T` and of `L`, which have the same coboundaries. -/
@[reassoc]
theorem stratumChainsRestrictPreimageIso_hom_comp_stratumChainsMap (L : StratumLines σ dim C)
    {s t : T} (hst : s < t) (hdim : dim t = dim s + 1) :
    (stratumChainsRestrictPreimageIso hT p (L.line s) s).hom ≫
        stratumChainsMap p.val L (Subtype.coe_lt_coe.2 hst) hdim =
      stratumChainsMap p (L.restrictPreimage T) hst hdim ≫
        (stratumChainsRestrictPreimageIso hT p (L.line t) t).hom :=
  stratumChainsAlongRestrictPreimageIso_hom_comp_stratumChainsAlongMap σ hT L _ _ _ _ hst hdim _ _

/-- The inverses of the isomorphisms of chains of closed strata commute with the stratum maps of
`L` and of the restricted lines `L.restrictPreimage T`. -/
@[reassoc]
theorem stratumChainsMap_comp_stratumChainsRestrictPreimageIso_inv (L : StratumLines σ dim C)
    {s t : T} (hst : s < t) (hdim : dim t = dim s + 1) :
    stratumChainsMap p.val L (Subtype.coe_lt_coe.2 hst) hdim ≫
        (stratumChainsRestrictPreimageIso hT p (L.line t) t).inv =
      (stratumChainsRestrictPreimageIso hT p (L.line s) s).inv ≫
        stratumChainsMap p (L.restrictPreimage T) hst hdim :=
  stratumChainsAlongMap_comp_stratumChainsAlongRestrictPreimageIso_inv σ hT L _ _ _ _ hst hdim _ _

end Chains

/-! ### The boundary of a larger lower set -/

section Boundary

variable {T' : Set S} (hTT' : T ⊆ T')

omit [TopologicalSpace M] in
include hT in
/-- For a lower set `T` and `s ∈ T ⊆ T'`, the closed stratum of `s` in `σ ⁻¹' T'` lies in the
preimage of `σ ⁻¹' T`. -/
theorem preimage_restrictPreimage_Iic_subset_preimage_val (s : T) :
    T'.restrictPreimage σ ⁻¹' Iic ⟨s.val, hTT' s.property⟩ ⊆
      ((↑) : σ ⁻¹' T' → M) ⁻¹' (σ ⁻¹' T) :=
  fun _ hx ↦ hT (Subtype.coe_le_coe.2 hx) s.property

/-- For lower sets `T ⊆ T'`, a point `p` of `σ ⁻¹' T` and `s ∈ T`, the inclusion of the pair of
the closed stratum of `s` in `σ ⁻¹' T` into `(σ ⁻¹' T, σ ⁻¹' T \ {p})`, followed by the
isomorphism `TopPair.ofSubsetComplSingletonPreimageValIso` onto the pair `boundaryPointPair` of
the preimage of `σ ⁻¹' T` in `σ ⁻¹' T'`, is the inclusion of the pair of the closed stratum of `s`
in `σ ⁻¹' T'` into `boundaryPointPair`, after the closed strata of `s` in `σ ⁻¹' T` and in
`σ ⁻¹' T'` are identified through those of `M`. For `T = Iio t` and `T' = Iic t`, the pair
`boundaryPointPair` is that of the boundary of the closed stratum of `t` inside it. -/
theorem restrictPreimagePairMap_comp_ofSubsetComplSingletonPreimageValIso_hom
    (hT' : IsLowerSet T') (s : T) :
    TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
          ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s) ≫
        (TopPair.ofSubsetComplSingletonPreimageValIso (X := TopCat.of M) (preimage_mono hTT')
          p.property).hom =
      (stratumPairRestrictPreimageIso hT p s).hom ≫
        (stratumPairRestrictPreimageIso hT' ⟨p.val, preimage_mono hTT' p.property⟩
          ⟨s.val, hTT' s.property⟩).inv ≫
        stratumPairToBoundary _ (preimage_restrictPreimage_Iic_subset_preimage_val hT hTT' s) :=
  TopPair.hom_ext_of_fst _ (by
    ext x
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      TopCat.restrictPreimagePairMap_fst_apply, stratumPairToBoundary_fst, TopCat.ofHom_apply]
    refine Subtype.ext (Subtype.ext ?_)
    rw [ContinuousMap.inclusion_apply,
      TopPair.ofSubsetComplSingletonPreimageValIso_hom_fst_apply,
      stratumPairAlongRestrictPreimageIso_inv_fst_apply,
      stratumPairAlongRestrictPreimageIso_hom_fst_apply])

section Chains

variable [HasCoproducts.{w} C] [Preadditive C]

/-- For `T ⊆ T'` and a point `p` of `σ ⁻¹' T`, the isomorphism of the relative chains of
`(σ ⁻¹' T, σ ⁻¹' T \ {p})` with those of the pair `boundaryPointPair` of the preimage of
`σ ⁻¹' T` in `σ ⁻¹' T'` and its complement of `p`, with coefficients in `R`, induced by the
isomorphism of pairs `TopPair.ofSubsetComplSingletonPreimageValIso`. For `T = Iio t` and
`T' = Iic t`, these are the relative chains of the boundary of the closed stratum of `t`, as a
space and as a subset of the closed stratum. -/
def boundaryPointChainsRestrictPreimageIso (R : C) :
    ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (σ ⁻¹' T)))) ≅
      ((TopPair.singularChainComplexFunctor C).obj R).obj
        (boundaryPointPair (⟨p.val, preimage_mono hTT' p.property⟩ : σ ⁻¹' T')
          (((↑) : σ ⁻¹' T' → M) ⁻¹' (σ ⁻¹' T))) :=
  ((TopPair.singularChainComplexFunctor C).obj R).mapIso
    (TopPair.ofSubsetComplSingletonPreimageValIso (X := TopCat.of M) (preimage_mono hTT')
      p.property)

omit [PartialOrder S] in
theorem boundaryPointChainsRestrictPreimageIso_hom (R : C) :
    (boundaryPointChainsRestrictPreimageIso (C := C) p hTT' R).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (TopPair.ofSubsetComplSingletonPreimageValIso (X := TopCat.of M) (preimage_mono hTT')
          p.property).hom :=
  (rfl)

omit [PartialOrder S] in
theorem boundaryPointChainsRestrictPreimageIso_inv (R : C) :
    (boundaryPointChainsRestrictPreimageIso (C := C) p hTT' R).inv =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (TopPair.ofSubsetComplSingletonPreimageValIso (X := TopCat.of M) (preimage_mono hTT')
          p.property).inv :=
  (rfl)

/-- For lower sets `T ⊆ T'`, a point `p` of `σ ⁻¹' T`, `s ∈ T` and a morphism `f` of
coefficients, the map from the chains of the closed stratum of `s` in `σ ⁻¹' T` to the relative
chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` along the inclusion and `f`, followed by
`SymplecticGeometry.boundaryPointChainsRestrictPreimageIso`, is the map from the chains of the
closed stratum of `s` in `σ ⁻¹' T'` into those of `boundaryPointPair` along
`SymplecticGeometry.stratumPairToBoundary` and `f`, after the chains of the closed strata of `s`
in `σ ⁻¹' T` and in `σ ⁻¹' T'` are identified through those of `M`. -/
@[reassoc]
theorem stratumChainsToPair_comp_boundaryPointChainsRestrictPreimageIso_hom
    (hT' : IsLowerSet T') (s : T) {X R : C} (f : X ⟶ R) :
    stratumChainsToPair p
          (TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
            ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s)) f ≫
        (boundaryPointChainsRestrictPreimageIso p hTT' R).hom =
      (stratumChainsRestrictPreimageIso hT p X s).hom ≫
        (stratumChainsRestrictPreimageIso hT' ⟨p.val, preimage_mono hTT' p.property⟩ X
          ⟨s.val, hTT' s.property⟩).inv ≫
        stratumChainsToPair _
          (stratumPairToBoundary _ (preimage_restrictPreimage_Iic_subset_preimage_val hT hTT' s))
          f := by
  rw [boundaryPointChainsRestrictPreimageIso_hom, stratumChainsToPair_comp_map,
    restrictPreimagePairMap_comp_ofSubsetComplSingletonPreimageValIso_hom hT p hTT' hT',
    ← stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair, stratumChainsToPair_def,
    stratumChainsToPair_def, stratumChainsRestrictPreimageIso_inv, NatTrans.naturality_assoc,
    Functor.map_comp]

end Chains

end Boundary

/-! ### A lower set of strata over a given subset -/

section PreimageEq

omit [TopologicalSpace M] in
include hT in
/-- For a lower set `T` whose preimage lies in `B` and `s ∈ T`, the closed stratum of `s` in `M`
lies in `B`. -/
theorem preimage_Iic_subset_of_preimage_subset {B : Set M} (hTB : σ ⁻¹' T ⊆ B) (s : T) :
    σ ⁻¹' Iic (s : S) ⊆ B :=
  (preimage_mono (hT.Iic_subset s.property)).trans hTB

variable {B : Set M} (hTB : σ ⁻¹' T = B)

/-- For a lower set `T` whose preimage is `B`, a point `p` of `σ ⁻¹' T` and `s ∈ T`, the inclusion
of the pair of the closed stratum of `s` in `σ ⁻¹' T` into `(σ ⁻¹' T, σ ⁻¹' T \ {p})`, followed by
the isomorphism `TopPair.ofSubsetComplSingletonIsoOfEq` onto the pair `boundaryPointPair` of `B`
in `M`, is the inclusion of the pair of the closed stratum of `s` in `M` into `boundaryPointPair`,
after the closed strata of `s` in `σ ⁻¹' T` and in `M` are identified. -/
theorem restrictPreimagePairMap_comp_ofSubsetComplSingletonIsoOfEq_hom (s : T) :
    TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
          ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s) ≫
        (TopPair.ofSubsetComplSingletonIsoOfEq (X := TopCat.of M) hTB p.property).hom =
      (stratumPairRestrictPreimageIso hT p s).hom ≫
        stratumPairToBoundary p.val (preimage_Iic_subset_of_preimage_subset hT hTB.le s) :=
  TopPair.hom_ext_of_fst _ (by
    ext x
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, TopCat.restrictPreimagePairMap_fst_apply,
      stratumPairToBoundary_fst, TopCat.ofHom_apply]
    refine Subtype.ext ?_
    simp)

section Chains

variable [HasCoproducts.{w} C] [Preadditive C]

/-- For a set `T` of strata whose preimage is `B` and a point `p` of `σ ⁻¹' T`, the isomorphism of
the relative chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` with those of the pair `boundaryPointPair` of `B`
in `M` and its complement of `p`, with coefficients in `R`, induced by the isomorphism of pairs
`TopPair.ofSubsetComplSingletonIsoOfEq`. For the strata below the boundary faces of a cell-like
manifold with boundary `B`, whose preimage is `B` (`TauCeti.IsCellLike.preimage_lowerClosure_eq`),
these are the relative chains of the boundary at `p`, as a space and as a subset of `M`. -/
def boundaryPointChainsIsoOfPreimageEq (R : C) :
    ((TopPair.singularChainComplexFunctor C).obj R).obj
        (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (σ ⁻¹' T)))) ≅
      ((TopPair.singularChainComplexFunctor C).obj R).obj (boundaryPointPair p.val B) :=
  ((TopPair.singularChainComplexFunctor C).obj R).mapIso
    (TopPair.ofSubsetComplSingletonIsoOfEq (X := TopCat.of M) hTB p.property)

omit [PartialOrder S] in
theorem boundaryPointChainsIsoOfPreimageEq_hom (R : C) :
    (boundaryPointChainsIsoOfPreimageEq (C := C) p hTB R).hom =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (TopPair.ofSubsetComplSingletonIsoOfEq (X := TopCat.of M) hTB p.property).hom :=
  (rfl)

omit [PartialOrder S] in
theorem boundaryPointChainsIsoOfPreimageEq_inv (R : C) :
    (boundaryPointChainsIsoOfPreimageEq (C := C) p hTB R).inv =
      ((TopPair.singularChainComplexFunctor C).obj R).map
        (TopPair.ofSubsetComplSingletonIsoOfEq (X := TopCat.of M) hTB p.property).inv :=
  (rfl)

/-- For a lower set `T` whose preimage is `B`, a point `p` of `σ ⁻¹' T`, `s ∈ T` and a morphism
`f` of coefficients, the map from the chains of the closed stratum of `s` in `σ ⁻¹' T` to the
relative chains of `(σ ⁻¹' T, σ ⁻¹' T \ {p})` along the inclusion and `f`, followed by
`SymplecticGeometry.boundaryPointChainsIsoOfPreimageEq`, is the map from the chains of the closed
stratum of `s` in `M` into those of `boundaryPointPair` along
`SymplecticGeometry.stratumPairToBoundary` and `f`, after the chains of the closed strata of `s`
in `σ ⁻¹' T` and in `M` are identified. -/
@[reassoc]
theorem stratumChainsToPair_comp_boundaryPointChainsIsoOfPreimageEq_hom (s : T) {X R : C}
    (f : X ⟶ R) :
    stratumChainsToPair p
          (TopCat.restrictPreimagePairMap (X := TopCat.of (σ ⁻¹' T)) (T.restrictPreimage σ)
            ({p}ᶜ : Set (σ ⁻¹' T)) (Iic s)) f ≫
        (boundaryPointChainsIsoOfPreimageEq p hTB R).hom =
      (stratumChainsRestrictPreimageIso hT p X s).hom ≫
        stratumChainsToPair p.val
          (stratumPairToBoundary p.val (preimage_Iic_subset_of_preimage_subset hT hTB.le s)) f := by
  rw [boundaryPointChainsIsoOfPreimageEq_hom, stratumChainsToPair_comp_map,
    restrictPreimagePairMap_comp_ofSubsetComplSingletonIsoOfEq_hom hT p hTB,
    ← stratumChainsRestrictPreimageIso_hom_comp_stratumChainsToPair]

end Chains

end PreimageEq

end LowerSet

end SymplecticGeometry

end
