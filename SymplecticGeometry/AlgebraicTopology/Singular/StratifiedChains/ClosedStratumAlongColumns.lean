/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.ClosedStratumColumns
public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.AlongToCompl

/-!
# The columns of the stratified chains of a closed stratum along a family

Let `σ : M → S` be a stratification by a finite poset with a dimension function `dim`, let
`L : StratumLines σ dim C`, `t : S`, and let `p` be a point of the boundary `M^{<t}` of the closed
stratum `Y = M^{≤t}`. This file compares the columns of the double complex of stratified chains
of `Y` along a family `K` of sets on its strata `Iic t`, of dimension `dim t`
(`SymplecticGeometry.stratifiedChainsAlongColumn`), with the columns of the stratified chains of
`M^{<t}` at `p` and with relative chains of `Y`, when `K s = {p}` for every stratum `s ≠ t` and
`p ∈ K t`. These are the inputs of the description of the stratified chains of `Y` along such a
family as a homotopy cofiber, in a step of Pardon's proof of Proposition 6.2.3. The family
`fun _ ↦ {p}` gives the stratified chains of `Y` at `p` (`Singular/ClosedStratumColumns.lean`),
and the preimage of the collar segment family gives those of
`Singular/StratifiedChains/CollarSegment/Columns.lean`.

* `SymplecticGeometry.closedStratumAlongColumnSuccIso`: the column of index `i + 1` along `K` is
  isomorphic to the column of index `i` of the stratified chains of `M^{<t}` at `p`, of dimension
  `dim t - 1`. Only strata `s < t` occur in it, where `K s = {p}`, so the map of chains along `K`
  to the chains at `p` (`SymplecticGeometry.stratifiedChainsAlongColumnHom`) is an isomorphism on
  it; the isomorphism is that map followed by `SymplecticGeometry.closedStratumColumnSuccIso`
  (`SymplecticGeometry.closedStratumAlongColumnSuccIso_hom`). Its value on each summand is
  `SymplecticGeometry.ι_closedStratumAlongColumnSuccIso_hom`, and it carries the first
  differential along `K` to that of `M^{<t}`
  (`SymplecticGeometry.stratifiedChainsAlongColumnD_comp_closedStratumAlongColumnSuccIso_hom`).
  For `K = fun _ ↦ {p}` it is `SymplecticGeometry.closedStratumColumnSuccIso`
  (`SymplecticGeometry.closedStratumAlongColumnSuccIso_singleton`). When moreover `K t` meets
  `M^{<t}` at most in `p`, the family shrinks along the strata
  (`SymplecticGeometry.preimage_Iic_inter_subset_of_eq_singleton`), as the first differential
  along `K` requires.
* `SymplecticGeometry.closedStratumAlongColumnZeroIso`: for `σ` cell-like and any family `K`, the
  column of index `0` along `K` is isomorphic to the relative chains of `(Y, Y \ K t)` with
  coefficients in the line of `t`, by the projection to the summand of `t` and the inclusion of
  pairs (`SymplecticGeometry.closedStratumAlongColumnZeroIso_hom`). When `K` is `{p}` away from
  `t` and `p ∈ K t`, it is related to `SymplecticGeometry.closedStratumColumnZeroIso` by
  `SymplecticGeometry.closedStratumAlongColumnZeroIso_hom_comp_map_ofSubsetMap`.
* `SymplecticGeometry.closedStratumAlongColumnZeroIsoOfEq`: the same isomorphism with its target
  written for a set `A` with `K t = A`, as for the collar segment family, whose set at `t` is
  `c.segment` only by a lemma. It has the same two descriptions
  (`SymplecticGeometry.closedStratumAlongColumnZeroIsoOfEq_hom` and
  `SymplecticGeometry.closedStratumAlongColumnZeroIsoOfEq_hom_comp_map_ofSubsetMap`).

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
  {M : Type w} [TopologicalSpace M] {σ : M → S} {t : S}

section Family

variable (p : σ ⁻¹' Iio t) {K : Iic t → Set (σ ⁻¹' Iic t)}

omit [TopologicalSpace M] in
variable {p} in
/-- If `p` lies in every set of a family `K` on the strata of the closed stratum `M^{≤t}`, the
chains along `K` map to the chains at `p`. -/
theorem preimage_Iic_inter_singleton_closedStratumPoint_subset
    (hp : ∀ s, closedStratumPoint p ∈ K s) (s : Iic t) :
    (Iic t).restrictPreimage σ ⁻¹' Iic s ∩
        (fun _ : Iic t ↦ ({closedStratumPoint p} : Set (σ ⁻¹' Iic t))) s ⊆ K s :=
  inter_subset_right.trans (singleton_subset_iff.2 (hp s))

omit [TopologicalSpace M] in
variable {p} in
/-- If a family `K` on the strata of the closed stratum `M^{≤t}` is `{p}` at every stratum other
than `t` and contains `p` at `t`, then `p` lies in every set of it. -/
theorem closedStratumPoint_mem_of_eq_singleton
    (hK : ∀ s : Iic t, s.val ≠ t → K s = {closedStratumPoint p})
    (hp : closedStratumPoint p ∈ K ⟨t, le_rfl⟩) (s : Iic t) :
    closedStratumPoint p ∈ K s := by
  by_cases hs : s.val = t
  · obtain rfl : s = ⟨t, le_rfl⟩ := Subtype.ext hs
    exact hp
  · rw [hK s hs]
    exact mem_singleton _

omit [TopologicalSpace M] in
variable {p} in
/-- A family `K` on the strata of `M^{≤t}` that is `{p}` away from `t`, and whose set
`A = K t` meets `M^{<t}` at most in `p`, shrinks along the strata: `M^{≤s} ∩ K s' ⊆ K s` for
`s < s'`. -/
theorem preimage_Iic_inter_subset_of_eq_singleton {A : Set (σ ⁻¹' Iic t)}
    (hK : ∀ s : Iic t, s.val ≠ t → K s = {closedStratumPoint p})
    (hKA : K ⟨t, le_rfl⟩ = A)
    (hA : (Subtype.val ⁻¹' (σ ⁻¹' Iio t) : Set (σ ⁻¹' Iic t)) ∩ A ⊆ {closedStratumPoint p})
    ⦃s s' : Iic t⦄ (hss' : s < s') :
    (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ K s' ⊆ K s := by
  subst hKA
  have hst : s.val < t := lt_of_lt_of_le hss' s'.property
  rw [hK s hst.ne]
  by_cases hs' : s'.val = t
  · obtain rfl : s' = ⟨t, le_rfl⟩ := Subtype.ext hs'
    exact fun x hx ↦ hA ⟨lt_of_le_of_lt (show σ x.val ≤ s from hx.1) hst, hx.2⟩
  · rw [hK s' hs']
    exact inter_subset_right

section Columns

variable [HasCoproducts.{w} C] [Abelian C] [Finite S] (L : StratumLines σ dim C)
  (hK : ∀ s : Iic t, s.val ≠ t → K s = {closedStratumPoint p})
  (hp : closedStratumPoint p ∈ K ⟨t, le_rfl⟩)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- If `K` is `{p}` away from `t` and contains `p` at `t`, the map of the column of index `i + 1`
along `K` to the column at `p` is an isomorphism: `t` does not occur in that column. -/
theorem isIso_stratifiedChainsAlongColumnHom_closedStratumPoint (i : ℕ) :
    IsIso (stratifiedChainsAlongColumnHom (L.restrictPreimage (Iic t)) (dim t)
      (fun _ ↦ {closedStratumPoint p})
      (preimage_Iic_inter_singleton_closedStratumPoint_subset
        (closedStratumPoint_mem_of_eq_singleton hK hp)) (i + 1)) :=
  isIso_stratifiedChainsAlongColumnHom _ _ _ _ _ fun s ↦
    isIso_stratumChainsAlongHom _ _ _ fun x hx ↦ by
      rw [hK s.val (by simpa using (closedStratumColumnSuccEquiv i s).val.property.ne)] at hx
      exact hx.2

/-- For a family `K` on the strata of the closed stratum `M^{≤t}` that is `{p}` at every stratum
other than `t` and contains `p` at `t`, the column of index `i + 1` of the double complex of
stratified chains of `M^{≤t}` along `K`, of dimension `dim t`, is isomorphic to the column of
index `i` of that of `M^{<t}` at `p`, of dimension `dim t - 1`: the map to the column of the
stratified chains of `M^{≤t}` at `p`, an isomorphism since only strata `s < t` occur, followed by
`SymplecticGeometry.closedStratumColumnSuccIso`. -/
def closedStratumAlongColumnSuccIso (i : ℕ) :
    stratifiedChainsAlongColumn K (L.restrictPreimage (Iic t)) (dim t) (i + 1) ≅
      stratifiedChainsColumn p (L.restrictPreimage (Iio t)) (dim t - 1) i :=
  have := isIso_stratifiedChainsAlongColumnHom_closedStratumPoint p L hK hp i
  asIso (stratifiedChainsAlongColumnHom (L.restrictPreimage (Iic t)) (dim t)
      (fun _ ↦ {closedStratumPoint p})
      (preimage_Iic_inter_singleton_closedStratumPoint_subset
        (closedStratumPoint_mem_of_eq_singleton hK hp)) (i + 1)) ≪≫
    closedStratumColumnSuccIso p L i

/-- The isomorphism `closedStratumAlongColumnSuccIso` is the map of columns from the chains along
`K` to the chains at `p`, followed by `SymplecticGeometry.closedStratumColumnSuccIso`. -/
theorem closedStratumAlongColumnSuccIso_hom (i : ℕ) :
    (closedStratumAlongColumnSuccIso p L hK hp i).hom =
      stratifiedChainsAlongColumnHom (L.restrictPreimage (Iic t)) (dim t)
          (fun _ ↦ {closedStratumPoint p})
          (preimage_Iic_inter_singleton_closedStratumPoint_subset
            (closedStratumPoint_mem_of_eq_singleton hK hp)) (i + 1) ≫
        (closedStratumColumnSuccIso p L i).hom := by
  rw [closedStratumAlongColumnSuccIso, Iso.trans_hom, asIso_hom]

/-- For the family `fun _ ↦ {p}`, the isomorphism `closedStratumAlongColumnSuccIso` is
`SymplecticGeometry.closedStratumColumnSuccIso`. -/
theorem closedStratumAlongColumnSuccIso_singleton (i : ℕ) :
    closedStratumAlongColumnSuccIso p L (K := fun _ ↦ {closedStratumPoint p}) (fun _ _ ↦ rfl)
        (mem_singleton _) i =
      closedStratumColumnSuccIso p L i := by
  ext1
  rw [closedStratumAlongColumnSuccIso_hom, stratifiedChainsAlongColumnHom_self, Category.id_comp]

/-- On the summand of a stratum `s < t`, the isomorphism `closedStratumAlongColumnSuccIso` is the
map of the chains along `K` to the chains at `p`, followed by
`SymplecticGeometry.closedStratumPieceIso` into the summand of `s`. -/
@[reassoc]
theorem ι_closedStratumAlongColumnSuccIso_hom (i : ℕ) {s : S} (hst : s < t)
    (hs : dim s = dim t - ↑(i + 1)) :
    biproduct.ι (fun s : {s : Iic t // dim s = dim t - ↑(i + 1)} ↦
          stratumChainsAlong C ((Iic t).restrictPreimage σ) K (L.line s.val.val) s.val)
        ⟨⟨s, hst.le⟩, hs⟩ ≫ (closedStratumAlongColumnSuccIso p L hK hp i).hom =
      stratumChainsAlongHom ((Iic t).restrictPreimage σ) K (fun _ ↦ {closedStratumPoint p})
          (preimage_Iic_inter_singleton_closedStratumPoint_subset
            (closedStratumPoint_mem_of_eq_singleton hK hp)) (L.line s)
          ⟨s, hst.le⟩ ≫
        (closedStratumPieceIso p L hst).hom ≫
          biproduct.ι (fun s : {s : Iio t // dim s = dim t - 1 - ↑i} ↦
            stratumChains C ((Iio t).restrictPreimage σ) p (L.line s.val.val) s.val)
            ⟨⟨s, hst⟩, by dsimp only; push_cast at hs; omega⟩ := by
  rw [closedStratumAlongColumnSuccIso_hom,
    ι_stratifiedChainsAlongColumnHom_assoc (L.restrictPreimage (Iic t)),
    ι_closedStratumColumnSuccIso_hom]

/-- The isomorphisms `closedStratumAlongColumnSuccIso` carry the first differential of the double
complex of `M^{≤t}` along `K`, from the column of index `i + 2` to that of index `i + 1`, to that
of `M^{<t}` at `p`, from the column of index `i + 1` to that of index `i`. -/
@[reassoc]
theorem stratifiedChainsAlongColumnD_comp_closedStratumAlongColumnSuccIso_hom
    (hK' : ∀ ⦃s s' : Iic t⦄, s < s' → (Iic t).restrictPreimage σ ⁻¹' Iic s ∩ K s' ⊆ K s)
    (i : ℕ) :
    stratifiedChainsAlongColumnD (L.restrictPreimage (Iic t)) (dim t) hK' (i + 1) ≫
        (closedStratumAlongColumnSuccIso p L hK hp i).hom =
      (closedStratumAlongColumnSuccIso p L hK hp (i + 1)).hom ≫
        stratifiedChainsColumnD p (L.restrictPreimage (Iio t)) (dim t - 1) i := by
  rw [closedStratumAlongColumnSuccIso_hom, closedStratumAlongColumnSuccIso_hom, Category.assoc,
    ← stratifiedChainsAlongColumnHom_comp_stratifiedChainsAlongColumnD_assoc _ _ _ _
      (fun _ _ _ ↦ inter_subset_right),
    stratifiedChainsColumnD_comp_closedStratumColumnSuccIso_hom]

end Columns

end Family

section ColumnZero

variable [HasCoproducts.{w} C] [Abelian C] [Finite S] (K : Iic t → Set (σ ⁻¹' Iic t))
  (L : StratumLines σ dim C)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- For a cell-like stratification and any family `K` on the strata of the closed stratum
`M^{≤t}`, the column of index `0` of the double complex of stratified chains of `M^{≤t}` along
`K`, of dimension `dim t`, is isomorphic to the relative chains of `(M^{≤t}, M^{≤t} \ K t)` with
coefficients in the line of `t`. -/
def closedStratumAlongColumnZeroIso (h : TauCeti.IsCellLike σ dim) :
    stratifiedChainsAlongColumn K (L.restrictPreimage (Iic t)) (dim t) 0 ≅
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset ((K ⟨t, le_rfl⟩)ᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  stratifiedChainsAlongColumnZeroIsoOfIsTop K (L.restrictPreimage (Iic t))
      (h.restrictPreimage (IsLowerSet.Iic t)) (t := ⟨t, le_rfl⟩)
      -- Typed as `IsTop`, so that `stratifiedChainsAlongColumnZeroIsoOfIsTop_hom`/`_inv` rewrite
      -- this.
      (show IsTop _ from fun s ↦ s.property) ≪≫
    stratumChainsAlongIsoOfForallLE (σ := (Iic t).restrictPreimage σ) K (t := ⟨t, le_rfl⟩)
      (fun x ↦ x.property) (L.line t)

/-- The isomorphism `closedStratumAlongColumnZeroIso` is the projection to the summand of `t`,
followed by the map of relative chains of the inclusion of pairs `TopPair.inclusionToCompl`, from
the pair of the closed stratum of `t` of `M^{≤t}` along `K` to `(M^{≤t}, M^{≤t} \ K t)`. -/
theorem closedStratumAlongColumnZeroIso_hom (h : TauCeti.IsCellLike σ dim) :
    (closedStratumAlongColumnZeroIso K L h).hom =
      biproduct.π (fun s : {s : Iic t // dim s = dim t - ↑(0 : ℕ)} ↦
          stratumChainsAlong C ((Iic t).restrictPreimage σ) K (L.line s.val.val) s.val)
          ⟨⟨t, le_rfl⟩, by simp⟩ ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.inclusionToCompl (inter_subset_right :
            (Iic t).restrictPreimage σ ⁻¹' Iic ⟨t, le_rfl⟩ ∩ K ⟨t, le_rfl⟩ ⊆ K ⟨t, le_rfl⟩)) := by
  rw [closedStratumAlongColumnZeroIso, Iso.trans_hom,
    stratifiedChainsAlongColumnZeroIsoOfIsTop_hom,
    stratumChainsAlongIsoOfForallLE_hom (σ := (Iic t).restrictPreimage σ) _ (t := ⟨t, le_rfl⟩)
      (fun x ↦ x.property)]
  congr 2
  exact TopPair.eq_inclusionToCompl _ _ (TopCat.restrictPreimagePairMap_fst _ _ _)

variable {K} in
/-- If `K` is `{p}` at every stratum other than `t` and contains `p` at `t`, the isomorphism
`closedStratumAlongColumnZeroIso`, followed by the map of relative chains of
`(M^{≤t}, M^{≤t} \ K t) ⟶ (M^{≤t}, M^{≤t} \ {p})`, is the map of the column `0` along `K` to the
column `0` at `p`, followed by `SymplecticGeometry.closedStratumColumnZeroIso` and
`SymplecticGeometry.stratumChainsIsoOfForallLE`. -/
theorem closedStratumAlongColumnZeroIso_hom_comp_map_ofSubsetMap (p : σ ⁻¹' Iio t)
    (hK : ∀ s : Iic t, s.val ≠ t → K s = {closedStratumPoint p})
    (hp : closedStratumPoint p ∈ K ⟨t, le_rfl⟩) (h : TauCeti.IsCellLike σ dim) :
    (closedStratumAlongColumnZeroIso K L h).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            (compl_subset_compl.2 (singleton_subset_iff.2 hp))) =
      stratifiedChainsAlongColumnHom (L.restrictPreimage (Iic t)) (dim t)
          (fun _ ↦ {closedStratumPoint p})
          (preimage_Iic_inter_singleton_closedStratumPoint_subset
            (closedStratumPoint_mem_of_eq_singleton hK hp)) 0 ≫
        (closedStratumColumnZeroIso p L h).hom ≫
          (stratumChainsIsoOfForallLE (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
            (closedStratumPoint p) (fun x ↦ x.property) (L.line t)).hom := by
  rw [stratumChainsIsoOfForallLE_hom (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
      (closedStratumPoint p) (fun x ↦ x.property), closedStratumAlongColumnZeroIso_hom,
    closedStratumColumnZeroIso_hom, stratifiedChainsAlongColumnHom_def, biproduct.map_π_assoc,
    stratumChainsAlongHom_def, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  rw [TopPair.inclusionToCompl_comp_ofSubsetMap,
    ← TopPair.inclusionToCompl_eq_restrictPreimagePairMap ((Iic t).restrictPreimage σ),
    stratumPairAlongMap_comp_inclusionToCompl]

variable {K} in
/-- The isomorphism `closedStratumAlongColumnZeroIso`, with its target written for a set `A` equal
to the set `K t` of the family: for a cell-like stratification, the column of index `0` of the
double complex of stratified chains of `M^{≤t}` along `K`, of dimension `dim t`, is isomorphic to
the relative chains of `(M^{≤t}, M^{≤t} \ A)` with coefficients in the line of `t`. -/
def closedStratumAlongColumnZeroIsoOfEq (h : TauCeti.IsCellLike σ dim) {A : Set (σ ⁻¹' Iic t)}
    (hKA : K ⟨t, le_rfl⟩ = A) :
    stratifiedChainsAlongColumn K (L.restrictPreimage (Iic t)) (dim t) 0 ≅
      ((TopPair.singularChainComplexFunctor C).obj (L.line t)).obj
        (TopPair.ofSubset (Aᶜ : Set (TopCat.of (σ ⁻¹' Iic t)))) :=
  closedStratumAlongColumnZeroIso K L h ≪≫
    ((TopPair.singularChainComplexFunctor C).obj (L.line t)).mapIso
      (TopPair.ofSubsetIso (Homeomorph.refl _) fun x ↦ by rw [hKA]; exact Iff.rfl)

variable {K} in
/-- The isomorphism `closedStratumAlongColumnZeroIsoOfEq` is the projection to the summand of
`t`, followed by the map of relative chains of the inclusion of pairs `TopPair.inclusionToCompl`,
from the pair of the closed stratum of `t` of `M^{≤t}` along `K` to `(M^{≤t}, M^{≤t} \ A)`. -/
theorem closedStratumAlongColumnZeroIsoOfEq_hom (h : TauCeti.IsCellLike σ dim)
    {A : Set (σ ⁻¹' Iic t)} (hKA : K ⟨t, le_rfl⟩ = A) :
    (closedStratumAlongColumnZeroIsoOfEq L h hKA).hom =
      biproduct.π (fun s : {s : Iic t // dim s = dim t - ↑(0 : ℕ)} ↦
          stratumChainsAlong C ((Iic t).restrictPreimage σ) K (L.line s.val.val) s.val)
          ⟨⟨t, le_rfl⟩, by simp⟩ ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.inclusionToCompl (inter_subset_right.trans hKA.symm.subset :
            (Iic t).restrictPreimage σ ⁻¹' Iic ⟨t, le_rfl⟩ ∩ A ⊆ K ⟨t, le_rfl⟩)) := by
  rw [closedStratumAlongColumnZeroIsoOfEq, Iso.trans_hom, closedStratumAlongColumnZeroIso_hom,
    Functor.mapIso_hom, Category.assoc, ← Functor.map_comp]
  congr 2
  refine TopPair.eq_inclusionToCompl _ _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.inclusionToCompl_fst, TopPair.ofSubsetIso_hom_fst]
  exact TopCat.ext fun _ ↦ rfl

variable {K} in
/-- If `K` is `{p}` at every stratum other than `t` and `K t = A` contains `p`, the isomorphism
`closedStratumAlongColumnZeroIsoOfEq`, followed by the map of relative chains of
`(M^{≤t}, M^{≤t} \ A) ⟶ (M^{≤t}, M^{≤t} \ {p})`, is the map of the column `0` along `K` to the
column `0` at `p`, followed by `SymplecticGeometry.closedStratumColumnZeroIso` and
`SymplecticGeometry.stratumChainsIsoOfForallLE`. -/
theorem closedStratumAlongColumnZeroIsoOfEq_hom_comp_map_ofSubsetMap (p : σ ⁻¹' Iio t)
    (hK : ∀ s : Iic t, s.val ≠ t → K s = {closedStratumPoint p}) {A : Set (σ ⁻¹' Iic t)}
    (hKA : K ⟨t, le_rfl⟩ = A) (hpA : closedStratumPoint p ∈ A) (h : TauCeti.IsCellLike σ dim) :
    (closedStratumAlongColumnZeroIsoOfEq L h hKA).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (L.line t)).map
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (σ ⁻¹' Iic t)))
            (compl_subset_compl.2 (singleton_subset_iff.2 hpA))) =
      stratifiedChainsAlongColumnHom (L.restrictPreimage (Iic t)) (dim t)
          (fun _ ↦ {closedStratumPoint p})
          (preimage_Iic_inter_singleton_closedStratumPoint_subset
            (closedStratumPoint_mem_of_eq_singleton hK (hKA ▸ hpA))) 0 ≫
        (closedStratumColumnZeroIso p L h).hom ≫
          (stratumChainsIsoOfForallLE (σ := (Iic t).restrictPreimage σ) (t := ⟨t, le_rfl⟩)
            (closedStratumPoint p) (fun x ↦ x.property) (L.line t)).hom := by
  rw [closedStratumAlongColumnZeroIsoOfEq, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    ← Functor.map_comp,
    ← closedStratumAlongColumnZeroIso_hom_comp_map_ofSubsetMap L p hK (hKA ▸ hpA) h]
  congr 3
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_)
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.ofSubsetIso_hom_fst_apply,
    Homeomorph.refl_apply, id_eq]
  -- Not a `rw`: the inclusions of complements are typed as `⊆`, not as `MapsTo` of the identity.
  exact (TopPair.ofSubsetMap_fst_apply _ _ _).trans (TopPair.ofSubsetMap_fst_apply _ _ _).symm

end ColumnZero

end SymplecticGeometry

end
