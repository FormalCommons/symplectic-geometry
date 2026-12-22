/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeChain
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Relative top cycles as top-degree relative homology

Let `K` be a family of faces closed under nonempty subsets, lying in an abstract simplicial complex
`A` on a linearly ordered vertex type, and suppose that `K` has no face with more than `k + 1`
vertices, as for a pseudomanifold of dimension `k`
(`TauCeti.PreAbstractSimplicialComplex.IsPure.card_le`).
This file identifies the relative top cycles `K.relativeTopCycles R k` with the homology in degree
`k` of the relative ordered chain complex of the pair `(K, K.pseudomanifoldBoundary k)` in `A`.

In degree `k` the boundary subcomplex has no cells, since its faces have at most `k` vertices, and
`K` has no cells in degree `k + 1`. So the homology in degree `k` is the module of `k`-chains of
`A` supported on `K` whose boundary is supported on the boundary subcomplex; in degree `0` it is
the module of all `0`-chains supported on `K`. The relative top cycles are chains of
`addSingletons ι K` instead of `A`; the inclusion `addSingletons ι K ≤ A` sends each cell to the
cell with the same vertices (`TauCeti.OrderedSimplicialChain.map_inclusion_eq_lmapDomain`), and
it identifies the chains supported on `K` on both sides
(`TauCeti.OrderedSimplicialChain.map_inclusion_supportedOn`). The homology in degree `k`, where
the incoming differential vanishes, is read off from the cycles by Tau Ceti's
`HomologicalComplex.homologyEquivOfIncomingDEqZero`.

The last result compares these classes through the connecting morphism of a triple
`N ≤ K.pseudomanifoldBoundary n ≤ K`. Let `L` be a family of dimension `m`, with `m + 1 = n`,
inside the boundary subcomplex of `K`, such that every face of that boundary off `L` lies in `N`.
A relative top cycle `w` of `L` that agrees with `∂z` on the faces of `L` then has the class of
`∂z` modulo `N`, so the connecting morphism sends the class of `z` to that of `w`. Tau Ceti's
`CategoryTheory.ShortComplex.ShortExact.moduleCat_δ_homologyπ` computes the connecting morphism
from a lift.

## Main definitions

* `PreAbstractSimplicialComplex.relativeTopCyclesToSupportedOn`: the map sending a relative top
  cycle to its image as a `k`-chain of `A` supported on `K`.
* `PreAbstractSimplicialComplex.relativeTopCyclesToRelativeChain`: the map sending a relative top
  cycle to its class as a relative `k`-chain of the pair `(K, K.pseudomanifoldBoundary k)` in `A`.
* `PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology`: the linear isomorphism between
  the relative top cycles and the homology in degree `k` of the relative ordered chain complex.

## Main results

* `PreAbstractSimplicialComplex.eq_of_mk_map_inclusion_eq`: two chains of `addSingletons ι K`
  supported on `K` whose images in `A` have the same class as relative `k`-chains are equal.
* `PreAbstractSimplicialComplex.relativeTopCyclesToRelativeChain_injective`,
  `PreAbstractSimplicialComplex.mem_range_relativeTopCyclesToRelativeChain_iff`: a relative top
  cycle is determined by its class, and the classes of the relative top cycles are exactly the
  relative `k`-chains that are cycles.
* `PreAbstractSimplicialComplex.d_relativeTopCyclesToRelativeChain`,
  `PreAbstractSimplicialComplex.relativeBoundary_relativeTopCyclesToRelativeChain`: the class of a
  relative top cycle is killed by the differential, and so by the relative boundary.
* `PreAbstractSimplicialComplex.homologyπ_eq_relativeTopCyclesEquivHomology`: the image of a
  relative top cycle is the homology class of the cycle given by its class as a relative chain.
* `PreAbstractSimplicialComplex.triple_δ_relativeTopCyclesEquivHomology`: the connecting morphism
  of the triple `N ≤ K.pseudomanifoldBoundary n ≤ K` sends the class of `z` to the image of the
  class of `w`, with coefficients moved from `ℤ` to an isomorphic ring.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (relative groups, and the
  long exact sequence of a triple).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.OrderedSimplicialChain

universe u v

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
  {A : AbstractSimplicialComplex ι} (R : Type v) [Ring R]

omit [LinearOrder ι] in
/-- In degree `k`, only the zero chain is supported on the boundary subcomplex of `K` as a
pseudomanifold of dimension `k`. -/
theorem supportedOn_pseudomanifoldBoundary_eq_bot (A : AbstractSimplicialComplex ι) (k : ℕ) :
    supportedOn A R (K.pseudomanifoldBoundary k) k = ⊥ :=
  supportedOn_eq_bot fun _ hσ hc ↦ by
    have := card_le_of_mem_pseudomanifoldBoundary hσ
    omega

variable {R}

/-- The image of a relative top cycle of `K` under the inclusion `addSingletons ι K ≤ A` is a
chain of `A` supported on `K`. -/
theorem map_inclusion_mem_supportedOn_of_mem_relativeTopCycles
    (h : (addSingletons ι K).toPreAbstractSimplicialComplex ≤ A.toPreAbstractSimplicialComplex)
    {k : ℕ} {z : OrderedSimplicialChain (addSingletons ι K) R k}
    (hz : z ∈ K.relativeTopCycles R k) :
    OrderedSimplicialChain.map R (SimplicialMap.inclusion h) k z ∈ supportedOn A R K k :=
  (map_inclusion_mem_supportedOn_iff h).mpr (relativeTopCycles_le_supportedOn R k hz)

/-- A relative top cycle of `K`, as a `k`-chain supported on `K` of an abstract simplicial complex
`A` containing `K`: the cells of `addSingletons ι K` are sent to the cells of `A` with the same
vertices. -/
def relativeTopCyclesToSupportedOn (hKA : K ≤ A.toPreAbstractSimplicialComplex) (k : ℕ) :
    K.relativeTopCycles R k →ₗ[R] supportedOn A R K k :=
  LinearMap.codRestrict (supportedOn A R K k)
    (OrderedSimplicialChain.map R (SimplicialMap.inclusion (addSingletons_le_iff.mpr hKA)) k ∘ₗ
      (K.relativeTopCycles R k).subtype)
    fun z ↦ map_inclusion_mem_supportedOn_of_mem_relativeTopCycles _ z.property

/-- The chain of `A` given by a relative top cycle is its image under the inclusion
`addSingletons ι K ≤ A`. -/
@[simp]
theorem coe_relativeTopCyclesToSupportedOn_apply (hKA : K ≤ A.toPreAbstractSimplicialComplex)
    {k : ℕ} (z : K.relativeTopCycles R k) :
    (relativeTopCyclesToSupportedOn hKA k z : OrderedSimplicialChain A R k) =
      OrderedSimplicialChain.map R (SimplicialMap.inclusion (addSingletons_le_iff.mpr hKA)) k z :=
  (rfl)

/-- The class, as a relative `k`-chain of the pair `(K, K.pseudomanifoldBoundary k)` in an
abstract simplicial complex `A` containing `K`, of a relative top cycle of `K`: the class of its
image as a chain of `A` supported on `K` (`relativeTopCyclesToSupportedOn`). -/
def relativeTopCyclesToRelativeChain (hKA : K ≤ A.toPreAbstractSimplicialComplex) (k : ℕ) :
    K.relativeTopCycles R k →ₗ[R]
      RelativeOrderedSimplicialChain A R K (K.pseudomanifoldBoundary k) k :=
  Submodule.mkQ _ ∘ₗ relativeTopCyclesToSupportedOn hKA k

theorem relativeTopCyclesToRelativeChain_def (hKA : K ≤ A.toPreAbstractSimplicialComplex)
    (k : ℕ) :
    relativeTopCyclesToRelativeChain (R := R) hKA k =
      Submodule.mkQ _ ∘ₗ relativeTopCyclesToSupportedOn hKA k :=
  (rfl)

/-- A relative top cycle goes to the class of its image as a chain of `A` supported on `K`. -/
theorem relativeTopCyclesToRelativeChain_eq_mk (hKA : K ≤ A.toPreAbstractSimplicialComplex)
    {k : ℕ} (z : K.relativeTopCycles R k) :
    relativeTopCyclesToRelativeChain hKA k z =
      Submodule.Quotient.mk (relativeTopCyclesToSupportedOn hKA k z) :=
  (rfl)

/-- A relative top cycle goes to the class of its image under the inclusion
`addSingletons ι K ≤ A`. -/
theorem relativeTopCyclesToRelativeChain_apply (hKA : K ≤ A.toPreAbstractSimplicialComplex)
    {k : ℕ} (z : K.relativeTopCycles R k) :
    relativeTopCyclesToRelativeChain hKA k z = Submodule.Quotient.mk
      ⟨OrderedSimplicialChain.map R (SimplicialMap.inclusion (addSingletons_le_iff.mpr hKA)) k z,
        map_inclusion_mem_supportedOn_of_mem_relativeTopCycles _ z.property⟩ :=
  (rfl)

/-- Two chains of `addSingletons ι K` supported on `K` whose images in `A` have the same class as
relative `k`-chains are equal: in degree `k` no chain but zero is supported on the boundary
subcomplex, and the inclusion `addSingletons ι K ≤ A` is injective on chains. -/
theorem eq_of_mk_map_inclusion_eq (hKA : K ≤ A.toPreAbstractSimplicialComplex) {k : ℕ}
    {a b : OrderedSimplicialChain (addSingletons ι K) R k}
    (ha : OrderedSimplicialChain.map R (SimplicialMap.inclusion (addSingletons_le_iff.mpr hKA)) k a
      ∈ supportedOn A R K k)
    (hb : OrderedSimplicialChain.map R (SimplicialMap.inclusion (addSingletons_le_iff.mpr hKA)) k b
      ∈ supportedOn A R K k)
    (h : (Submodule.Quotient.mk ⟨_, ha⟩ :
      RelativeOrderedSimplicialChain A R K (K.pseudomanifoldBoundary k) k) =
        Submodule.Quotient.mk ⟨_, hb⟩) : a = b := by
  rw [Submodule.Quotient.eq, supportedOn_pseudomanifoldBoundary_eq_bot, Submodule.comap_bot,
    LinearMap.mem_ker, Submodule.subtype_apply, Submodule.coe_sub, sub_eq_zero] at h
  exact map_injective_of_injective R k (SimplicialMap.inclusion_injective _) h

/-- Two relative top cycles with the same class as relative chains are equal. -/
theorem relativeTopCyclesToRelativeChain_injective (hKA : K ≤ A.toPreAbstractSimplicialComplex)
    (k : ℕ) : Function.Injective (relativeTopCyclesToRelativeChain (R := R) hKA k) :=
  fun _ _ h ↦ Subtype.ext (eq_of_mk_map_inclusion_eq hKA _ _ h)

/-- A relative `k`-chain of the pair `(K, K.pseudomanifoldBoundary k)` in `A` is the class of a
relative top cycle exactly when it is a cycle: the differential out of degree `k` kills it. -/
theorem mem_range_relativeTopCyclesToRelativeChain_iff
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) {k : ℕ}
    (y : RelativeOrderedSimplicialChain A R K (K.pseudomanifoldBoundary k) k) :
    y ∈ LinearMap.range (relativeTopCyclesToRelativeChain hKA k) ↔
      ((relativeOrderedSimplicialChainComplex A R K (K.pseudomanifoldBoundary k)).d k
        ((ComplexShape.down ℕ).next k)).hom y = 0 := by
  have hB := addSingletons_le_iff.mpr hKA
  have hK : K ≤ (addSingletons ι K).toPreAbstractSimplicialComplex :=
    fun σ hσ ↦ (mem_addSingletons K).mpr (Or.inl hσ)
  -- A relative chain is the class of a chain of `A` supported on `K`, which is the image of a
  -- chain of `addSingletons ι K` supported on `K`.
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp
    ((map_inclusion_supportedOn (R := R) hB hK k).ge x.property)
  obtain rfl : x = ⟨_, (map_inclusion_mem_supportedOn_iff hB).mpr hz⟩ := Subtype.ext hzx.symm
  cases k with
  | zero =>
    rw [← relativeTopCycles_zero] at hz
    refine iff_of_true ⟨⟨z, hz⟩, rfl⟩ ?_
    rw [ChainComplex.next_nat_zero, HomologicalComplex.shape _ _ _ (by simp), ModuleCat.hom_zero]
    exact LinearMap.zero_apply _
  | succ n =>
    rw [ChainComplex.next_nat_succ, relativeOrderedSimplicialChainComplex_d_hom_apply,
      Submodule.mkQ_apply, relativeBoundary_mk]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
    rw [Submodule.mem_comap, Submodule.coe_subtype, coe_boundaryOn_apply,
      ← LinearMap.comp_apply (boundary R n), boundary_comp_map, LinearMap.comp_apply,
      map_inclusion_mem_supportedOn_iff hB (M := K.pseudomanifoldBoundary (n + 1))]
    refine Iff.trans ?_ (mem_supportedOn_iff.trans mem_relativeTopCycles_succ_iff.symm).symm
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hz' ↦ ⟨⟨z, hz'⟩, rfl⟩⟩
    rw [relativeTopCyclesToRelativeChain_apply] at hw
    exact eq_of_mk_map_inclusion_eq hKA _ _ hw ▸ w.property

/-- The class of a relative top cycle is a cycle of the relative ordered chain complex of the pair
`(K, K.pseudomanifoldBoundary k)` in `A`: every differential out of degree `k` kills it. -/
@[simp]
theorem d_relativeTopCyclesToRelativeChain (hKA : K ≤ A.toPreAbstractSimplicialComplex) {k : ℕ}
    (j : ℕ) (z : K.relativeTopCycles R k) :
    ((relativeOrderedSimplicialChainComplex A R K (K.pseudomanifoldBoundary k)).d k j).hom
      (relativeTopCyclesToRelativeChain hKA k z) = 0 := by
  by_cases hj : (ComplexShape.down ℕ).Rel k j
  · obtain rfl := (ComplexShape.down ℕ).next_eq' hj
    exact (mem_range_relativeTopCyclesToRelativeChain_iff hKA _).mp ⟨z, rfl⟩
  · rw [HomologicalComplex.shape _ _ _ hj, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The relative boundary of the class of a relative top cycle of dimension `n + 1` is zero. This
is `d_relativeTopCyclesToRelativeChain` in degree `n + 1` in the form that `simp` reaches once
`relativeOrderedSimplicialChainComplex_d_hom_apply` has rewritten the differential. -/
@[simp]
theorem relativeBoundary_relativeTopCyclesToRelativeChain
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) (n : ℕ) (z : K.relativeTopCycles R (n + 1)) :
    relativeBoundary K (K.pseudomanifoldBoundary (n + 1)) n
      (relativeTopCyclesToRelativeChain hKA (n + 1) z) = 0 := by
  simpa using d_relativeTopCyclesToRelativeChain hKA n z

/-- The relative top cycles of `K`, as a pseudomanifold of dimension `k` inside an abstract
simplicial complex `A`, are the homology in degree `k` of the relative ordered chain complex of
the pair `(K, K.pseudomanifoldBoundary k)` in `A`, provided that `K` has no face with more than
`k + 1` vertices; a pseudomanifold of dimension `k` has none, by `IsPure.card_le`. A relative top
cycle goes to the homology class of the cycle given by its class as a relative chain
(`homologyπ_eq_relativeTopCyclesEquivHomology`). -/
def relativeTopCyclesEquivHomology (hKA : K ≤ A.toPreAbstractSimplicialComplex) {k : ℕ}
    (hk : ∀ σ ∈ K, σ.card ≤ k + 1) :
    K.relativeTopCycles R k ≃ₗ[R]
      (relativeOrderedSimplicialChainComplex A R K (K.pseudomanifoldBoundary k)).homology k :=
  (LinearEquiv.ofInjective _ (relativeTopCyclesToRelativeChain_injective hKA k)).trans <|
    (HomologicalComplex.homologyEquivOfIncomingDEqZero _ (by simp) rfl
      -- The module in degree `k` is by definition the module of relative `k`-chains.
      (LinearEquiv.refl R (RelativeOrderedSimplicialChain A R K (K.pseudomanifoldBoundary k) k))
      (relativeOrderedSimplicialChainComplex_d_succ_eq_zero R K _ fun σ hσ hc ↦ by
        have := hk σ hσ
        omega)
      (Submodule.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦
        hxy ▸ (mem_range_relativeTopCyclesToRelativeChain_iff hKA x).mpr hx,
        fun hy ↦ ⟨y, (mem_range_relativeTopCyclesToRelativeChain_iff hKA y).mp hy, rfl⟩⟩)).symm

/-- The image of a relative top cycle `z` is the homology class of the cycle whose underlying
relative chain is the class of `z`. -/
theorem homologyπ_eq_relativeTopCyclesEquivHomology
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) {k : ℕ} (hk : ∀ σ ∈ K, σ.card ≤ k + 1)
    {z : K.relativeTopCycles R k}
    {y : (relativeOrderedSimplicialChainComplex A R K (K.pseudomanifoldBoundary k)).cycles k}
    (hy : (relativeOrderedSimplicialChainComplex A R K (K.pseudomanifoldBoundary k)).iCycles k y =
      relativeTopCyclesToRelativeChain hKA k z) :
    (relativeOrderedSimplicialChainComplex A R K (K.pseudomanifoldBoundary k)).homologyπ k y =
      relativeTopCyclesEquivHomology hKA hk z := by
  rw [relativeTopCyclesEquivHomology, LinearEquiv.trans_apply, eq_comm,
    LinearEquiv.symm_apply_eq]
  exact Subtype.ext ((HomologicalComplex.coe_homologyEquivOfIncomingDEqZero_homologyπ _ _ _ _ _
    _ y).trans hy).symm

open IntervalDiagram in
/-- **The connecting morphism of a triple on top-degree classes.** Let `K` and `L` be families of
faces in an abstract simplicial complex `A`, of dimensions `n` and `m` with `m + 1 = n` (no face of
`K` has more than `n + 1` vertices), and let `N` be a third family
with `N ≤ K.pseudomanifoldBoundary n`, `L ≤ K.pseudomanifoldBoundary n` and
`L.pseudomanifoldBoundary m ≤ N`, such that every face of `K.pseudomanifoldBoundary n` outside `L`
lies in `N`. Let `z` be an integral relative top cycle of `K` and `w` one of `L` whose function on
finite sets of vertices is that of `∂z`, computed by the face operator, restricted to the faces of
`L`. Then, with coefficients moved to any ring `S` by a ring isomorphism `e : ℤ ≃+* S`, the
connecting morphism `H_n(C(K, ∂K)) ⟶ H_m(C(∂K, N))` of the triple `N ≤ ∂K ≤ K` sends the class of
`z` (`relativeTopCyclesEquivHomology`) to the image of the class of `w` under the map
`H_m(C(L, ∂L)) ⟶ H_m(C(∂K, N))` of the inclusions.

On chains, `∂z` and `w` differ by the part of `∂z` on the faces outside `L`, which is supported
on `N`. -/
theorem triple_δ_relativeTopCyclesEquivHomology {S : Type v} [Ring S] (e : ℤ ≃+* S)
    {L N : PreAbstractSimplicialComplex ι} [DecidablePred (· ∈ L)]
    (hKA : K ≤ A.toPreAbstractSimplicialComplex)
    {n m : ℕ} (h : m + 1 = n) (hK : ∀ σ ∈ K, σ.card ≤ n + 1)
    (hNK : N ≤ K.pseudomanifoldBoundary n) (hLK : L ≤ K.pseudomanifoldBoundary n)
    (hLN : L.pseudomanifoldBoundary m ≤ N)
    (hN : ∀ σ ∈ K.pseudomanifoldBoundary n, σ ∉ L → σ ∈ N)
    (z : K.relativeTopCycles ℤ n) (w : L.relativeTopCycles ℤ m)
    (hzw : toFinsetFinsupp ℤ m (w : OrderedSimplicialChain (addSingletons ι L) ℤ m) =
      (flagFaceSum (toFinsetFinsupp ℤ n
        (z : OrderedSimplicialChain (addSingletons ι K) ℤ n))).filter (· ∈ L)) :
    ((relativeOrderedSimplicialChainComplexTripleShortComplex_shortExact (K := A) S hNK
        (K.pseudomanifoldBoundary_le n)).δ n m h).hom
        (relativeTopCyclesEquivHomology hKA hK (K.relativeTopCyclesAddEquiv e n z)) =
      (HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexMap S hLK hLN) m).hom
        (relativeTopCyclesEquivHomology (hLK.trans ((K.pseudomanifoldBoundary_le n).trans hKA))
          (fun _ hσ ↦ h ▸ card_le_of_mem_pseudomanifoldBoundary (hLK hσ))
          (L.relativeTopCyclesAddEquiv e m w)) := by
  subst h
  have hLA : L ≤ A.toPreAbstractSimplicialComplex :=
    hLK.trans ((K.pseudomanifoldBoundary_le (m + 1)).trans hKA)
  have hιK := addSingletons_le_iff.mpr hKA
  have hιL := addSingletons_le_iff.mpr hLA
  -- On integral chains, `w` and `∂z` differ by a chain supported on `N`.
  have hint : OrderedSimplicialChain.map ℤ (SimplicialMap.inclusion hιL) m w -
      boundary ℤ m (OrderedSimplicialChain.map ℤ (SimplicialMap.inclusion hιK) (m + 1) z) ∈
        supportedOn A ℤ N m := by
    refine mem_supportedOn_iff.mpr fun c hc ↦ ?_
    rw [Finsupp.mem_support_iff, ← toFinsetFinsupp_apply_val, map_sub,
      ← LinearMap.comp_apply (boundary ℤ m), boundary_comp_map, LinearMap.comp_apply,
      toFinsetFinsupp_map_inclusion, toFinsetFinsupp_map_inclusion,
      toFinsetFinsupp_boundary, hzw, FunLike.coe_sub, Pi.sub_apply,
      Finsupp.filter_apply] at hc
    split_ifs at hc with hcL
    · exact absurd (sub_self _) hc
    · refine hN _ ((mem_relativeTopCycles_iff_toFinsetFinsupp.mp z.property).2 _ ?_) hcL
      rw [Finsupp.mem_support_iff]
      simpa using hc
  -- The same with coefficients in `S`.
  have hintS : OrderedSimplicialChain.map S (SimplicialMap.inclusion hιL) m
        (L.relativeTopCyclesAddEquiv e m w) -
      boundary S m (OrderedSimplicialChain.map S (SimplicialMap.inclusion hιK) (m + 1)
        (K.relativeTopCyclesAddEquiv e (m + 1) z)) ∈ supportedOn A S N m := by
    have hS := (mapRange_mem_supportedOn_iff (f := (e : ℤ →+* S)) e.injective).mpr hint
    rw [Finsupp.mapRange_sub (map_sub _), ← map_mapRange, ← boundary_mapRange,
      ← map_mapRange] at hS
    rw [coe_relativeTopCyclesAddEquiv_apply, coe_relativeTopCyclesAddEquiv_apply]
    exact hS
  -- Cycles representing the two classes.
  set C₃ := relativeOrderedSimplicialChainComplex A S K (K.pseudomanifoldBoundary (m + 1))
  set C' := relativeOrderedSimplicialChainComplex A S L (L.pseudomanifoldBoundary m)
  set x₃ := relativeTopCyclesToRelativeChain hKA (m + 1) (K.relativeTopCyclesAddEquiv e (m + 1) z)
    with hx₃def
  set x' := relativeTopCyclesToRelativeChain hLA m (L.relativeTopCyclesAddEquiv e m w)
    with hx'def
  rw [← homologyπ_eq_relativeTopCyclesEquivHomology hKA hK
      (C₃.iCycles_moduleCatCyclesMk _ x₃ _ rfl (d_relativeTopCyclesToRelativeChain _ _ _)),
    ← homologyπ_eq_relativeTopCyclesEquivHomology hLA
      (fun _ hσ ↦ card_le_of_mem_pseudomanifoldBoundary (hLK hσ))
      (C'.iCycles_moduleCatCyclesMk _ x' _ rfl (d_relativeTopCyclesToRelativeChain _ _ _)),
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  refine ShortComplex.ShortExact.moduleCat_δ_homologyπ _ _ _ _ _
    (Submodule.Quotient.mk ⟨_, map_inclusion_mem_supportedOn_of_mem_relativeTopCycles hιK
      (K.relativeTopCyclesAddEquiv e (m + 1) z).property⟩)
    ?_ _ ?_
  · rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hx₃def,
      relativeTopCyclesToRelativeChain_apply]
    exact relativeOrderedSimplicialChainComplexMap_f_mk S le_rfl hNK _ _
  · rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk, hx'def, relativeTopCyclesToRelativeChain_apply]
    refine ((congrArg _ (relativeOrderedSimplicialChainComplexMap_f_mk S hLK hLN m _)).trans
      (relativeOrderedSimplicialChainComplexMap_f_mk S (K.pseudomanifoldBoundary_le _) le_rfl m
        _)).trans (Eq.trans ?_ (relativeOrderedSimplicialChainComplex_d_hom_apply S K N m _).symm)
    rw [relativeBoundary_mk]
    refine (Submodule.Quotient.eq _).mpr ?_
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_inclusion,
      Submodule.coe_inclusion, coe_boundaryOn_apply]
    exact hintS

end PreAbstractSimplicialComplex

end
