/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeChain
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.Algebra.Category.ModuleCat.Basic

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

## Main definitions

* `PreAbstractSimplicialComplex.relativeTopCyclesToRelativeChain`: the map sending a relative top
  cycle to its class as a relative `k`-chain of the pair `(K, K.pseudomanifoldBoundary k)` in `A`.
* `PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology`: the linear isomorphism between
  the relative top cycles and the homology in degree `k` of the relative ordered chain complex.

## Main results

* `PreAbstractSimplicialComplex.relativeTopCycles_le_supportedOn`: the relative top cycles are
  supported on `K`.
* `PreAbstractSimplicialComplex.eq_of_mk_map_inclusion_eq`: two chains of `addSingletons ι K`
  supported on `K` whose images in `A` have the same class as relative `k`-chains are equal.
* `PreAbstractSimplicialComplex.relativeTopCyclesToRelativeChain_injective`,
  `PreAbstractSimplicialComplex.mem_range_relativeTopCyclesToRelativeChain_iff`: a relative top
  cycle is determined by its class, and the classes of the relative top cycles are exactly the
  relative `k`-chains that are cycles.
* `PreAbstractSimplicialComplex.relativeOrderedSimplicialChainComplex_d_succ_eq_zero`: the
  differential into degree `k` vanishes, since `K` has no cells in degree `k + 1`.
* `PreAbstractSimplicialComplex.homologyπ_eq_relativeTopCyclesEquivHomology`: the image of a
  relative top cycle is the homology class of the cycle given by its class as a relative chain.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (relative groups).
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

/-- In dimension `0`, the relative top cycles of `K` are the `0`-chains of `addSingletons ι K`
supported on `K`. -/
theorem relativeTopCycles_zero_eq_supportedOn :
    K.relativeTopCycles R 0 = supportedOn (addSingletons ι K) R K 0 :=
  (relativeTopCycles_zero K R).trans
    (OrderedSimplicialChain.supportedOn_def (K := addSingletons ι K) K 0).symm

/-- The relative top cycles of `K` are chains of `addSingletons ι K` supported on `K`. In
positive dimension every cell of `addSingletons ι K` is a face of `K`. -/
theorem relativeTopCycles_le_supportedOn :
    (k : ℕ) → K.relativeTopCycles R k ≤ supportedOn (addSingletons ι K) R K k
  | 0 => (relativeTopCycles_zero_eq_supportedOn R).le
  | _ + 1 => fun _ _ ↦ mem_supportedOn_iff.mpr fun c _ ↦
      val_val_mem_of_realizationCell_addSingletons c

omit [LinearOrder ι] in
/-- In degree `k`, only the zero chain is supported on the boundary subcomplex of `K` as a
pseudomanifold of dimension `k`. -/
theorem supportedOn_pseudomanifoldBoundary_eq_bot (A : AbstractSimplicialComplex ι) (k : ℕ) :
    supportedOn A R (K.pseudomanifoldBoundary k) k = ⊥ :=
  supportedOn_eq_bot fun _ hσ hc ↦ by
    have := card_le_of_mem_pseudomanifoldBoundary hσ
    omega

variable {R}

/-- The class, as a relative `k`-chain of the pair `(K, K.pseudomanifoldBoundary k)` in an
abstract simplicial complex `A` containing `K`, of a relative top cycle of `K`: the cells of
`addSingletons ι K` are sent to the cells of `A` with the same vertices. -/
def relativeTopCyclesToRelativeChain (hKA : K ≤ A.toPreAbstractSimplicialComplex) (k : ℕ) :
    K.relativeTopCycles R k →ₗ[R]
      RelativeOrderedSimplicialChain A R K (K.pseudomanifoldBoundary k) k :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict (supportedOn A R K k)
    (OrderedSimplicialChain.map R (SimplicialMap.inclusion (addSingletons_le_iff.mpr hKA)) k ∘ₗ
      (K.relativeTopCycles R k).subtype)
    fun z ↦ (map_inclusion_mem_supportedOn_iff _).mpr
      (relativeTopCycles_le_supportedOn R k z.property)

/-- A relative top cycle goes to the class of its image under the inclusion
`addSingletons ι K ≤ A`. -/
theorem relativeTopCyclesToRelativeChain_apply (hKA : K ≤ A.toPreAbstractSimplicialComplex)
    {k : ℕ} (z : K.relativeTopCycles R k) :
    relativeTopCyclesToRelativeChain hKA k z = Submodule.Quotient.mk
      ⟨OrderedSimplicialChain.map R (SimplicialMap.inclusion (addSingletons_le_iff.mpr hKA)) k z,
        (map_inclusion_mem_supportedOn_iff _).mpr
          (relativeTopCycles_le_supportedOn R k z.property)⟩ :=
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
  have hinj := orderedSimplicialChainComplexMap_inclusion_f_injective R
    (addSingletons_le_iff.mpr hKA) k
  rw [orderedSimplicialChainComplexMap_f,
    ModuleCat.hom_eqToHom_comp_ofHom_comp_eqToHom_injective_iff] at hinj
  exact hinj h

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
    rw [← relativeTopCycles_zero_eq_supportedOn] at hz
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

/-- The relative ordered chain complex of the pair `(K, K.pseudomanifoldBoundary k)` has no
nonzero chain in degree `k + 1` when `K` has no face with more than `k + 1` vertices, so its
differential into degree `k` vanishes. -/
theorem relativeOrderedSimplicialChainComplex_d_succ_eq_zero {k : ℕ}
    (hk : ∀ σ ∈ K, σ.card ≤ k + 1) :
    (relativeOrderedSimplicialChainComplex A R K (K.pseudomanifoldBoundary k)).d (k + 1) k =
      0 := by
  rw [relativeOrderedSimplicialChainComplex_d]
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_))
  have hx : x = 0 := Subtype.ext <| (Submodule.mem_bot R).mp <|
    supportedOn_eq_bot (K := A) (R := R) (M := K) (n := k + 1)
      (fun σ hσ hc ↦ by have := hk σ hσ; omega) ▸ x.property
  simp [hx]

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
      (relativeOrderedSimplicialChainComplex_d_succ_eq_zero hk)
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

end PreAbstractSimplicialComplex

end
