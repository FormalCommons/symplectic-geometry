/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseBoundary
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeChain
import Mathlib.LinearAlgebra.Quotient.Bilinear
import SymplecticGeometry.Algebra.Homology.ModuleCat.ChainBilinear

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
The descent has the same shape as Tau Ceti's cross product of relative cubical chains,
`TauCeti.RelativeCubicalChain.crossProduct`.

The boundary formula of the staircase product
(`TauCeti.OrderedSimplicialChain.boundary_staircaseProd`) passes to the quotients, so the
relative staircase product of two relative cycles is a relative cycle. This gives a `k`-bilinear
map on the cycles of the relative chain complexes, obtained from the product of cycles of chain
complexes of modules `ChainComplex.moduleCatCyclesMap₂`.

## Main definitions

* `TauCeti.OrderedSimplicialChain.staircaseProdOn`: the staircase product of chains supported on
  `M` and on `M'`, as a chain supported on `P`.
* `TauCeti.OrderedSimplicialChain.relativeStaircaseProd`: the staircase product of relative chains
  of `(M, L)` and `(M', L')`, a relative chain of `(P, Q)`.
* `TauCeti.OrderedSimplicialChain.relativeStaircaseProdCycles`: the same on cycles of the relative
  chain complexes.

## Main results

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

variable (k M L M' L') in
/-- The relative staircase product followed by the identification of degree `p + q` with `n`,
for `h : p + q = n`: the family of products of relative chains that
`relativeStaircaseProdCycles` passes to cycles. -/
def relativeStaircaseProdCast (p q n : ℕ) (h : p + q = n) :
    RelativeOrderedSimplicialChain K k M L p →ₗ[k] RelativeOrderedSimplicialChain K' k M' L' q →ₗ[k]
      RelativeOrderedSimplicialChain (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L') n :=
  (relativeStaircaseProd k M L M' L').compr₂
    (LinearEquiv.cast (R := k) (M := RelativeOrderedSimplicialChain _ k _ _) h).toLinearMap

/-- `relativeStaircaseProdCast` is the relative staircase product followed by `LinearEquiv.cast`
along `h : p + q = n`. -/
theorem relativeStaircaseProdCast_apply (p q n : ℕ) (h : p + q = n)
    (a : RelativeOrderedSimplicialChain K k M L p)
    (b : RelativeOrderedSimplicialChain K' k M' L' q) :
    relativeStaircaseProdCast k M L M' L' p q n h a b =
      LinearEquiv.cast (R := k) (M := RelativeOrderedSimplicialChain _ k _ _) h
        (relativeStaircaseProd k M L M' L' a b) :=
  (rfl)

/-- The **Leibniz rule** for `relativeStaircaseProdCast` with both factors in positive degree:
for `a` of degree `p + 1` and `b` of degree `q + 1`, the differential of the relative chain
complex of the product pair sends `a ⊠ b` to `∂ a ⊠ b + (-1) ^ (p + 1) • a ⊠ ∂ b`, with `⊠` the
family `relativeStaircaseProdCast`. This is the hypothesis `hμ` of
`ChainComplex.moduleCatCyclesMap₂`. -/
theorem relativeOrderedSimplicialChainComplex_d_relativeStaircaseProdCast (p q n : ℕ)
    (h : p + q + 1 = n)
    (a : RelativeOrderedSimplicialChain K k M L (p + 1))
    (b : RelativeOrderedSimplicialChain K' k M' L' (q + 1)) :
    ((relativeOrderedSimplicialChainComplex (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L')).d (n + 1) n).hom
        (relativeStaircaseProdCast k M L M' L' (p + 1) (q + 1) (n + 1) (by omega) a b) =
      relativeStaircaseProdCast k M L M' L' p (q + 1) n (by omega)
          (((relativeOrderedSimplicialChainComplex K k M L).d (p + 1) p).hom a) b +
        (-1 : ℤ) ^ (p + 1) • relativeStaircaseProdCast k M L M' L' (p + 1) q n (by omega) a
          (((relativeOrderedSimplicialChainComplex K' k M' L').d (q + 1) q).hom b) := by
  obtain rfl : n = p + 1 + q := by omega
  rw [relativeOrderedSimplicialChainComplex_d_hom_apply,
    relativeOrderedSimplicialChainComplex_d_hom_apply,
    relativeOrderedSimplicialChainComplex_d_hom_apply, relativeStaircaseProdCast_apply,
    relativeStaircaseProdCast_apply, relativeStaircaseProdCast_apply,
    relativeBoundary_relativeStaircaseProd, ← Int.cast_smul_eq_zsmul k]
  push_cast
  simp only [LinearEquiv.cast_apply, cast_eq]

/-- The **Leibniz rule** for `relativeStaircaseProdCast` with the first factor in degree `0`:
the differential of the relative chain complex of the product pair sends `a ⊠ b` to `a ⊠ ∂ b`.
This is the hypothesis `hμl` of `ChainComplex.moduleCatCyclesMap₂`. -/
theorem relativeOrderedSimplicialChainComplex_d_relativeStaircaseProdCast_of_left_zero (q : ℕ)
    (a : RelativeOrderedSimplicialChain K k M L 0)
    (b : RelativeOrderedSimplicialChain K' k M' L' (q + 1)) :
    ((relativeOrderedSimplicialChainComplex (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L')).d (q + 1) q).hom
        (relativeStaircaseProdCast k M L M' L' 0 (q + 1) (q + 1) (zero_add _) a b) =
      relativeStaircaseProdCast k M L M' L' 0 q q (zero_add q) a
        (((relativeOrderedSimplicialChainComplex K' k M' L').d (q + 1) q).hom b) := by
  rw [relativeOrderedSimplicialChainComplex_d_hom_apply,
    relativeOrderedSimplicialChainComplex_d_hom_apply, relativeStaircaseProdCast_apply,
    relativeStaircaseProdCast_apply, relativeBoundary_relativeStaircaseProd_of_left_zero]

/-- The **Leibniz rule** for `relativeStaircaseProdCast` with the second factor in degree `0`:
the differential of the relative chain complex of the product pair sends `a ⊠ b` to `∂ a ⊠ b`.
This is the hypothesis `hμr` of `ChainComplex.moduleCatCyclesMap₂`. -/
theorem relativeOrderedSimplicialChainComplex_d_relativeStaircaseProdCast_of_right_zero (p : ℕ)
    (a : RelativeOrderedSimplicialChain K k M L (p + 1))
    (b : RelativeOrderedSimplicialChain K' k M' L' 0) :
    ((relativeOrderedSimplicialChainComplex (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L')).d (p + 1) p).hom
        (relativeStaircaseProdCast k M L M' L' (p + 1) 0 (p + 1) (add_zero _) a b) =
      relativeStaircaseProdCast k M L M' L' p 0 p (add_zero p)
        (((relativeOrderedSimplicialChainComplex K k M L).d (p + 1) p).hom a) b := by
  rw [relativeOrderedSimplicialChainComplex_d_hom_apply,
    relativeOrderedSimplicialChainComplex_d_hom_apply, relativeStaircaseProdCast_apply,
    relativeStaircaseProdCast_apply, relativeBoundary_relativeStaircaseProd_of_right_zero]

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
  ChainComplex.moduleCatCyclesMap₂ (relativeStaircaseProdCast k M L M' L')
    relativeOrderedSimplicialChainComplex_d_relativeStaircaseProdCast
    relativeOrderedSimplicialChainComplex_d_relativeStaircaseProdCast_of_left_zero
    relativeOrderedSimplicialChainComplex_d_relativeStaircaseProdCast_of_right_zero p q n h

/-- The relative staircase product of two relative cycles has as underlying relative chain the
relative staircase product of their underlying relative chains, moved to degree `n`. -/
theorem iCycles_relativeStaircaseProdCycles (p q n : ℕ) (h : p + q = n)
    (a : (relativeOrderedSimplicialChainComplex K k M L).cycles p)
    (b : (relativeOrderedSimplicialChainComplex K' k M' L').cycles q) :
    ((relativeOrderedSimplicialChainComplex (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L')).iCycles n).hom
        (relativeStaircaseProdCycles k M L M' L' p q n h a b) =
      LinearEquiv.cast (R := k) (M := RelativeOrderedSimplicialChain _ k _ _) h
        (relativeStaircaseProd k M L M' L'
          (((relativeOrderedSimplicialChainComplex K k M L).iCycles p).hom a)
          (((relativeOrderedSimplicialChainComplex K' k M' L').iCycles q).hom b)) := by
  rw [relativeStaircaseProdCycles, ChainComplex.iCycles_moduleCatCyclesMap₂,
    relativeStaircaseProdCast_apply]

/-- In degree `p + q`, the relative staircase product of two relative cycles has as underlying
relative chain the relative staircase product of their underlying relative chains. -/
@[simp]
theorem iCycles_relativeStaircaseProdCycles_rfl (p q : ℕ)
    (a : (relativeOrderedSimplicialChainComplex K k M L).cycles p)
    (b : (relativeOrderedSimplicialChainComplex K' k M' L').cycles q) :
    ((relativeOrderedSimplicialChainComplex (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L')).iCycles (p + q)).hom
        (relativeStaircaseProdCycles k M L M' L' p q (p + q) rfl a b) =
      relativeStaircaseProd k M L M' L'
        (((relativeOrderedSimplicialChainComplex K k M L).iCycles p).hom a)
        (((relativeOrderedSimplicialChainComplex K' k M' L').iCycles q).hom b) := by
  rw [iCycles_relativeStaircaseProdCycles, LinearEquiv.cast_apply, cast_eq]

end TauCeti.OrderedSimplicialChain

end
