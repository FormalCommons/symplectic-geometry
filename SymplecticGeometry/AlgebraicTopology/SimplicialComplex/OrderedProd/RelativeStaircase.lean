/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseBoundary
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeChain
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pure
import SymplecticGeometry.Order.Extension.Linear

/-!
# The staircase product of relative ordered chains

Let `K` and `K'` be abstract simplicial complexes on linearly ordered types, let `M`, `L` be
families of faces of `K` and `M'`, `L'` families of faces of `K'`, each closed under nonempty
subsets, and let `k` be a commutative ring. Write `P = M.orderedProdLex M'` and
`Q = L.orderedProdLex M' ⊔ M.orderedProdLex L'`; for `L ≤ M` and `L' ≤ M'` this is the staircase
product of the pairs `(M, L)` and `(M', L')`.

The staircase product `TauCeti.OrderedSimplicialChain.staircaseProd k` of a chain supported on
`M` and a chain supported on `M'` is supported on `P`, since every staircase cell of a cell of
`M` and a cell of `M'` is a face of `P`; it is supported on `Q` when the first factor is supported
on `L` or the second on `L'`. So it descends to a `k`-bilinear map of relative chains
`C_p(M, L) × C_q(M', L') → C_{p+q}(P, Q)`, the relative staircase product, built with Mathlib's
`LinearMap.liftQ₂`, which is the class of the staircase product on classes of supported chains.

The boundary formula of the staircase product
(`TauCeti.OrderedSimplicialChain.boundary_staircaseProd`) passes to the quotients, so the
relative staircase product of two relative cycles is a relative cycle. This gives a `k`-bilinear
map on the cycles of the relative chain complexes, in the form of Tau Ceti's product of cocycles
`TauCeti.CochainComplex.moduleCatCyclesMap₂`, here for chain complexes.

## Main definitions

* `TauCeti.OrderedSimplicialChain.staircaseProdOn`: the staircase product of chains supported on
  `M` and on `M'`, as a chain supported on `P`.
* `TauCeti.OrderedSimplicialChain.relativeStaircaseProd`: the staircase product of relative chains
  of `(M, L)` and `(M', L')`, a relative chain of `(P, Q)`.
* `TauCeti.OrderedSimplicialChain.relativeStaircaseProdCycles`: the same on cycles of the relative
  chain complexes.

## Main results

* `AbstractSimplicialComplex.RealizationCell.staircaseCell_val_val_mem_orderedProdLex`: the
  staircase cells of a cell of `M` and a cell of `M'` are faces of `M.orderedProdLex M'`.
* `TauCeti.OrderedSimplicialChain.staircaseProd_mem_supportedOn`: the staircase product of chains
  supported on `M` and `M'` is supported on `M.orderedProdLex M'`.
* `TauCeti.OrderedSimplicialChain.relativeStaircaseProd_mk`,
  `TauCeti.OrderedSimplicialChain.relativeStaircaseProd_π`: the relative staircase product of
  classes is the class of the staircase product.
* `TauCeti.OrderedSimplicialChain.relativeBoundary_relativeStaircaseProd`,
  `TauCeti.OrderedSimplicialChain.relativeBoundary_relativeStaircaseProd_of_left_zero`,
  `TauCeti.OrderedSimplicialChain.relativeBoundary_relativeStaircaseProd_of_right_zero`: the
  boundary formula on relative chains.
* `TauCeti.OrderedSimplicialChain.iCycles_relativeStaircaseProdCycles`: the product of two relative
  cycles is the relative staircase product of the underlying relative chains.

## References

* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (relative chains).
-/

public section

noncomputable section

universe u

open Finset CategoryTheory

namespace AbstractSimplicialComplex.RealizationCell

variable {α β : Type u} [LinearOrder α] [LinearOrder β] {K : AbstractSimplicialComplex α}
  {L : AbstractSimplicialComplex β} {p q : ℕ} {c : Finset (Fin (p + q))}

/-- The staircase cells of a `p`-cell `σ` of `K` whose vertex set lies in `M` and a `q`-cell `τ`
of `L` whose vertex set lies in `M'` are faces of `M.orderedProdLex M'`. -/
theorem staircaseCell_val_val_mem_orderedProdLex {M : PreAbstractSimplicialComplex α}
    {M' : PreAbstractSimplicialComplex β} (σ : RealizationCell K p) (τ : RealizationCell L q)
    (hc : #c = p) (hσ : σ.val.val ∈ M) (hτ : τ.val.val ∈ M') :
    (σ.staircaseCell τ hc).val.val ∈ M.orderedProdLex M' := by
  have h₀ : (σ.staircaseCell τ hc).val.val ∈
      K.toPreAbstractSimplicialComplex.orderedProdLex L.toPreAbstractSimplicialComplex := by
    rw [← orderedProdLex_toPreAbstractSimplicialComplex]
    exact (σ.staircaseCell τ hc).val.property
  have hσ' := σ.card_finsetCongr_linearExtensionEquiv
  have hτ' := τ.card_finsetCongr_linearExtensionEquiv
  have hsub := TauCeti.IntervalDiagram.image_ofLinearExtension_staircaseFlag_subset hσ' hτ' hc
  simp only [Equiv.finsetCongr_apply, TauCeti.image_ofLinearExtension_map_linearExtensionEquiv]
    at hsub
  have hsub' : ((σ.staircaseCell τ hc).val.val.image ofLex) ⊆ σ.val.val ×ˢ τ.val.val := by
    rwa [staircaseCell_val_val,
      TauCeti.image_ofLex_finsetCongr_linearExtensionEquiv_symm_trans_toLex]
  have hne : ((σ.staircaseCell τ hc).val.val.image ofLex).Nonempty :=
    (card_pos.mp (by rw [(σ.staircaseCell τ hc).property]; omega)).image _
  refine (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem h₀).mpr ⟨?_, ?_⟩
  · exact (M.isRelLowerSet_faces hσ).2 ((image_subset_image hsub').trans subset_product_image_fst)
      (hne.image _)
  · exact (M'.isRelLowerSet_faces hτ).2 ((image_subset_image hsub').trans subset_product_image_snd)
      (hne.image _)

end AbstractSimplicialComplex.RealizationCell

namespace TauCeti.OrderedSimplicialChain

open _root_.AbstractSimplicialComplex

variable {α β : Type u} [LinearOrder α] [LinearOrder β] {K : _root_.AbstractSimplicialComplex α}
  {K' : _root_.AbstractSimplicialComplex β} {p q : ℕ} {k : Type*} [CommRing k]
  {M L : PreAbstractSimplicialComplex α} {M' L' : PreAbstractSimplicialComplex β}

/-- The staircase product of a chain supported on `M` and a chain supported on `M'` is supported
on `M.orderedProdLex M'`. -/
theorem staircaseProd_mem_supportedOn {x : OrderedSimplicialChain K k p}
    {y : OrderedSimplicialChain K' k q} (hx : x ∈ supportedOn K k M p)
    (hy : y ∈ supportedOn K' k M' q) :
    staircaseProd k x y ∈ supportedOn (K.orderedProdLex K') k (M.orderedProdLex M') (p + q) := by
  rw [← x.sum_single, ← y.sum_single]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun τ hτ ↦ Submodule.sum_mem _ fun σ hσ ↦ ?_
  rw [staircaseProd_single_single, RealizationCell.staircaseChain_def, Finset.smul_sum]
  refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (single_mem_supportedOn ?_ _)
  exact RealizationCell.staircaseCell_val_val_mem_orderedProdLex σ τ c.property
    (mem_supportedOn_iff.mp hx σ hσ) (mem_supportedOn_iff.mp hy τ hτ)

variable (k M M') in
/-- The **staircase product of supported chains**: the `k`-bilinear map that sends a `p`-chain of
`K` supported on `M` and a `q`-chain of `K'` supported on `M'` to their staircase product, a
`(p + q)`-chain of `K.orderedProdLex K'` supported on `M.orderedProdLex M'`. -/
def staircaseProdOn :
    supportedOn K k M p →ₗ[k] supportedOn K' k M' q →ₗ[k]
      supportedOn (K.orderedProdLex K') k (M.orderedProdLex M') (p + q) :=
  LinearMap.mk₂ k
    (fun x y ↦ ⟨staircaseProd k x y, staircaseProd_mem_supportedOn x.property y.property⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

/-- The staircase product of supported chains is the staircase product of the underlying
chains. -/
@[simp]
theorem coe_staircaseProdOn_apply (x : supportedOn K k M p) (y : supportedOn K' k M' q) :
    (staircaseProdOn k M M' x y : OrderedSimplicialChain (K.orderedProdLex K') k (p + q)) =
      staircaseProd k (x : OrderedSimplicialChain K k p) (y : OrderedSimplicialChain K' k q) :=
  (rfl)

variable (k M L M' L') in
/-- The **relative staircase product**: the `k`-bilinear map from the relative `p`-chains of
`(M, L)` and the relative `q`-chains of `(M', L')` to the relative `(p + q)`-chains of the pair
`(M.orderedProdLex M', L.orderedProdLex M' ⊔ M.orderedProdLex L')` in `K.orderedProdLex K'`,
induced by the staircase product of chains. -/
def relativeStaircaseProd :
    RelativeOrderedSimplicialChain K k M L p →ₗ[k] RelativeOrderedSimplicialChain K' k M' L' q →ₗ[k]
      RelativeOrderedSimplicialChain (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L') (p + q) :=
  ((staircaseProdOn k M M').compr₂ (Submodule.mkQ _)).liftQ₂ _ _
    (fun x hx ↦ LinearMap.ext fun y ↦ (Submodule.Quotient.mk_eq_zero _).mpr <|
      supportedOn_mono le_sup_left _ <| by
        rw [Submodule.subtype_apply, coe_staircaseProdOn_apply]
        exact staircaseProd_mem_supportedOn hx y.property)
    fun y hy ↦ LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr <|
      supportedOn_mono le_sup_right _ <| by
        rw [Submodule.subtype_apply, coe_staircaseProdOn_apply]
        exact staircaseProd_mem_supportedOn x.property hy

/-- The relative staircase product of the classes of two supported chains is the class of their
staircase product. -/
@[simp]
theorem relativeStaircaseProd_mk (x : supportedOn K k M p) (y : supportedOn K' k M' q) :
    relativeStaircaseProd k M L M' L' (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (staircaseProdOn k M M' x y) :=
  (rfl)

/-- The relative staircase product is compatible with the quotient maps
`relativeOrderedSimplicialChainComplexπ` from supported chains to relative chains. -/
theorem relativeStaircaseProd_π (x : supportedOn K k M p) (y : supportedOn K' k M' q) :
    relativeStaircaseProd k M L M' L' ((relativeOrderedSimplicialChainComplexπ k M L).f p x)
        ((relativeOrderedSimplicialChainComplexπ k M' L').f q y) =
      (relativeOrderedSimplicialChainComplexπ k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L')).f (p + q) (staircaseProdOn k M M' x y) := by
  simp only [relativeOrderedSimplicialChainComplexπ_f_apply, relativeStaircaseProd_mk]

/-- The **boundary of the relative staircase product** of a relative `(p + 1)`-chain `x` of
`(M, L)` and a relative `(q + 1)`-chain `y` of `(M', L')`:
`∂ (x ⊠ y) = ∂ x ⊠ y + (-1) ^ (p + 1) • (x ⊠ ∂ y)`, with `⊠` the relative staircase product and
`∂` the relative boundary. The degrees are matched by `LinearEquiv.cast` as in
`boundary_staircaseProd`. -/
theorem relativeBoundary_relativeStaircaseProd (x : RelativeOrderedSimplicialChain K k M L (p + 1))
    (y : RelativeOrderedSimplicialChain K' k M' L' (q + 1)) :
    relativeBoundary _ _ (p + 1 + q) (LinearEquiv.cast (R := k)
        (M := RelativeOrderedSimplicialChain _ k _ _) (by omega)
        (relativeStaircaseProd k M L M' L' x y)) =
      LinearEquiv.cast (R := k) (M := RelativeOrderedSimplicialChain _ k _ _) (by omega)
          (relativeStaircaseProd k M L M' L' (relativeBoundary M L p x) y) +
        (-1 : k) ^ (p + 1) • relativeStaircaseProd k M L M' L' x (relativeBoundary M' L' q y) := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  rw [relativeBoundary_mk, relativeBoundary_mk, relativeStaircaseProd_mk, relativeStaircaseProd_mk,
    relativeStaircaseProd_mk, cast_relativeOrderedSimplicialChain_mk, relativeBoundary_mk,
    cast_relativeOrderedSimplicialChain_mk, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add]
  congr 1
  ext1
  simpa using boundary_staircaseProd (x : OrderedSimplicialChain K k (p + 1))
    (y : OrderedSimplicialChain K' k (q + 1))

/-- The **boundary of the relative staircase product** of a relative `0`-chain `x` of `(M, L)`
and a relative `(q + 1)`-chain `y` of `(M', L')`: `∂ (x ⊠ y) = x ⊠ ∂ y`, with the degrees matched
by `LinearEquiv.cast` as in `boundary_staircaseProd_of_left_zero`. -/
theorem relativeBoundary_relativeStaircaseProd_of_left_zero
    (x : RelativeOrderedSimplicialChain K k M L 0)
    (y : RelativeOrderedSimplicialChain K' k M' L' (q + 1)) :
    relativeBoundary _ _ q (LinearEquiv.cast (R := k)
        (M := RelativeOrderedSimplicialChain _ k _ _) (by omega)
        (relativeStaircaseProd k M L M' L' x y)) =
      LinearEquiv.cast (R := k) (M := RelativeOrderedSimplicialChain _ k _ _) (by omega)
          (relativeStaircaseProd k M L M' L' x (relativeBoundary M' L' q y)) := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  rw [relativeBoundary_mk, relativeStaircaseProd_mk, relativeStaircaseProd_mk,
    cast_relativeOrderedSimplicialChain_mk, relativeBoundary_mk,
    cast_relativeOrderedSimplicialChain_mk]
  congr 1
  ext1
  simpa using boundary_staircaseProd_of_left_zero (x : OrderedSimplicialChain K k 0)
    (y : OrderedSimplicialChain K' k (q + 1))

/-- The **boundary of the relative staircase product** of a relative `(p + 1)`-chain `x` of
`(M, L)` and a relative `0`-chain `y` of `(M', L')`: `∂ (x ⊠ y) = ∂ x ⊠ y`, with the degrees
matched by `LinearEquiv.cast` as in `boundary_staircaseProd_of_right_zero`. -/
theorem relativeBoundary_relativeStaircaseProd_of_right_zero
    (x : RelativeOrderedSimplicialChain K k M L (p + 1))
    (y : RelativeOrderedSimplicialChain K' k M' L' 0) :
    relativeBoundary _ _ p (LinearEquiv.cast (R := k)
        (M := RelativeOrderedSimplicialChain _ k _ _) (by omega)
        (relativeStaircaseProd k M L M' L' x y)) =
      LinearEquiv.cast (R := k) (M := RelativeOrderedSimplicialChain _ k _ _) (by omega)
          (relativeStaircaseProd k M L M' L' (relativeBoundary M L p x) y) := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  rw [relativeBoundary_mk, relativeStaircaseProd_mk, relativeStaircaseProd_mk,
    cast_relativeOrderedSimplicialChain_mk, relativeBoundary_mk,
    cast_relativeOrderedSimplicialChain_mk]
  congr 1
  ext1
  simp only [coe_boundaryOn_apply]
  rw [coe_staircaseProdOn_apply, coe_staircaseProdOn_apply, coe_boundaryOn_apply]
  exact boundary_staircaseProd_of_right_zero (x : OrderedSimplicialChain K k (p + 1))
    (y : OrderedSimplicialChain K' k 0)

/-- The relative staircase product of two relative cycles, moved to degree `n = p + q`, is a
relative cycle: every differential out of degree `n` vanishes on it. -/
theorem relativeOrderedSimplicialChainComplex_d_cast_relativeStaircaseProd {n : ℕ} (h : p + q = n)
    {a : RelativeOrderedSimplicialChain K k M L p} {b : RelativeOrderedSimplicialChain K' k M' L' q}
    (ha : ∀ j, ((relativeOrderedSimplicialChainComplex K k M L).d p j).hom a = 0)
    (hb : ∀ j, ((relativeOrderedSimplicialChainComplex K' k M' L').d q j).hom b = 0) (j : ℕ) :
    ((relativeOrderedSimplicialChainComplex (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L')).d n j).hom
      (LinearEquiv.cast (R := k) (M := RelativeOrderedSimplicialChain _ k _ _) h
        (relativeStaircaseProd k M L M' L' a b)) = 0 := by
  rcases n with _ | n
  · rw [HomologicalComplex.shape _ _ _ (by simp)]
    rfl
  obtain rfl | hj := eq_or_ne j n
  swap
  · rw [HomologicalComplex.shape _ _ _ (by simpa using hj)]
    rfl
  rw [relativeOrderedSimplicialChainComplex_d_hom_apply]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
    obtain rfl : q = j := by omega
    have hb' := hb q
    rw [relativeOrderedSimplicialChainComplex_d_hom_apply] at hb'
    rw [relativeBoundary_relativeStaircaseProd_of_left_zero, hb', map_zero, map_zero]
  | succ p =>
    cases q with
    | zero =>
    obtain rfl : p = j := by omega
    have ha' := ha p
    rw [relativeOrderedSimplicialChainComplex_d_hom_apply] at ha'
    rw [relativeBoundary_relativeStaircaseProd_of_right_zero, ha', map_zero, LinearMap.zero_apply,
      map_zero]
    | succ q =>
    obtain rfl : j = p + 1 + q := by omega
    have ha' := ha p
    have hb' := hb q
    rw [relativeOrderedSimplicialChainComplex_d_hom_apply] at ha' hb'
    rw [relativeBoundary_relativeStaircaseProd, ha', hb', map_zero, LinearMap.zero_apply, map_zero,
      map_zero, smul_zero, add_zero]

variable (k M L M' L') in
/-- The **relative staircase product of relative cycles**: for `p + q = n`, the `k`-bilinear map
from the `p`-cycles of the relative chain complex of `(M, L)` and the `q`-cycles of that of
`(M', L')` to the `n`-cycles of the relative chain complex of
`(M.orderedProdLex M', L.orderedProdLex M' ⊔ M.orderedProdLex L')`, given by the relative
staircase product of the underlying relative chains. -/
def relativeStaircaseProdCycles (p q n : ℕ) (h : p + q = n) :
    (relativeOrderedSimplicialChainComplex K k M L).cycles p →ₗ[k]
      (relativeOrderedSimplicialChainComplex K' k M' L').cycles q →ₗ[k]
        (relativeOrderedSimplicialChainComplex (K.orderedProdLex K') k (M.orderedProdLex M')
          (L.orderedProdLex M' ⊔ M.orderedProdLex L')).cycles n :=
  LinearMap.mk₂ k
    (fun a b ↦ HomologicalComplex.moduleCatCyclesMk _
      (LinearEquiv.cast (R := k) (M := RelativeOrderedSimplicialChain _ k _ _) h
        (relativeStaircaseProd k M L M' L'
          (((relativeOrderedSimplicialChainComplex K k M L).iCycles p).hom a)
          (((relativeOrderedSimplicialChainComplex K' k M' L').iCycles q).hom b))) _ rfl
      (relativeOrderedSimplicialChainComplex_d_cast_relativeStaircaseProd h
        (fun j ↦ by simp) (fun j ↦ by simp) _))
    (fun _ _ _ ↦ HomologicalComplex.moduleCat_iCycles_injective _ n
      (by simp [-LinearEquiv.cast_apply]))
    (fun _ _ _ ↦ HomologicalComplex.moduleCat_iCycles_injective _ n
      (by simp [-LinearEquiv.cast_apply]))
    (fun _ _ _ ↦ HomologicalComplex.moduleCat_iCycles_injective _ n
      (by simp [-LinearEquiv.cast_apply]))
    (fun _ _ _ ↦ HomologicalComplex.moduleCat_iCycles_injective _ n
      (by simp [-LinearEquiv.cast_apply]))

/-- The relative staircase product of two relative cycles has as underlying relative chain the
relative staircase product of their underlying relative chains, moved to degree `n`. -/
@[simp]
theorem iCycles_relativeStaircaseProdCycles (p q n : ℕ) (h : p + q = n)
    (a : (relativeOrderedSimplicialChainComplex K k M L).cycles p)
    (b : (relativeOrderedSimplicialChainComplex K' k M' L').cycles q) :
    ((relativeOrderedSimplicialChainComplex (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L')).iCycles n).hom
        (relativeStaircaseProdCycles k M L M' L' p q n h a b) =
      LinearEquiv.cast (R := k) (M := RelativeOrderedSimplicialChain _ k _ _) h
        (relativeStaircaseProd k M L M' L'
          (((relativeOrderedSimplicialChainComplex K k M L).iCycles p).hom a)
          (((relativeOrderedSimplicialChainComplex K' k M' L').iCycles q).hom b)) :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _

end TauCeti.OrderedSimplicialChain

end
