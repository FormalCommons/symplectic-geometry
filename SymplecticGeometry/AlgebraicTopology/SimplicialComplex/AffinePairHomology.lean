/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineCellularClass

/-!
# The relative simplicial–singular comparison is induced by the affine chain map

Let `K` be an abstract simplicial complex on a linearly ordered vertex type and `L ≤ M` two
families of faces closed under nonempty subsets. The isomorphism
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology K R h n` of `PairHomology.lean`
identifies the homology of the relative ordered chains of `(M, L)` with the relative singular
homology of the pair of polyhedra `(|M|, |L|)`. It is built from cellular homology, through
Tau Ceti's `TauCeti.cellularSingularHomologyIso`. This file shows that it is the map on homology
of the relative affine singular chain map `TauCeti.relativeAffineSingularChainMap`, which sends a
cell to its affine singular simplex
(`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap`). So the class
of a relative cycle `z` goes to the class of the relative singular chain `∑ z(σ) • σ`, each cell
`σ` read as its affine singular simplex, with no unit left over.

Write `(C, D)` for the polyhedron of `M` as a CW complex relative to the polyhedron of `L`, and
`Cⁿ` for its `n`-skeleton. The proof follows the formula of Tau Ceti's comparison on cellular
cycles, `TauCeti.homologyπ_comp_cellularSingularHomologyIso_hom`: a cellular cycle is a class in
`Hₙ(Cⁿ, D)` (`TauCeti.cellularCyclesIso`), which then goes to `Hₙ(C, D)` by the inclusion.

* The closed simplex of each cell of `M` of dimension at most `n` lies in `Cⁿ`, and that of
  each cell of `L` lies in `D`. So the affine singular chain of a relative cycle `z` of `(M, L)`
  in degree `n` is a relative cycle of the pair `(Cⁿ, D)`, and has a class there.
* The map `Hₙ(Cⁿ, D) ⟶ Hₙ(Cⁿ, Cⁿ⁻¹)` is injective
  (`TauCeti.mono_singularHomologyMap_skeletonBasePairToSkeletonPair`). It sends the class of the
  affine chain of `z` to `∑ z(σ) • [σ]`, the classes of the affine simplices in the cellular
  chain group, which the identification of relative cellular chains with relative ordered chains
  sends to `z` (`cellularChainRealizationPairLinearEquiv_affineCellularClassOn` in the namespace
  `AbstractSimplicialComplex.RealizationCell`).
  So the class of the affine chain of `z` is the cellular cycle that corresponds to `z`.
* Its image in `Hₙ(C, D) = Hₙ(|M|, |L|)` is the class of the affine chain of `z` in the
  polyhedron of `M`, which is the value of `TauCeti.relativeAffineSingularChainMap` on `z`.

Along the way the file defines the affine singular chains in any subspace of `|K|` that contains
the closed simplices of the cells of `M` of a given dimension
(`TauCeti.affineSingularChainLinearMapIn`), with their boundary formula.

## Main results

* `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap`: the
  comparison is the homology map of the relative affine singular chain map.
* `TauCeti.affineSingularChainLinearMapIn`: the affine singular chains in a subspace, with
  `TauCeti.d_comp_affineSingularChainLinearMapIn`.
* `TauCeti.ιChainComplex_affineSingularSimplexOn_comp_singularChainComplexMap` and
  `TauCeti.singularChainComplexπ_affineSingularSimplexOn_eq_zero`: a map of pairs of subspaces
  of `|K|` that fixes points carries the relative class of an affine simplex to its relative
  class, and that class vanishes when the closed simplex lies in the smaller subspace.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, Theorem 2.27, and §2.2,
  the proof of Theorem 2.35, where the simplices of a `Δ`-complex represent the cellular
  generators.
-/

public section

noncomputable section

open CategoryTheory Finsupp Topology Topology.RelCWComplex

universe u

namespace TauCeti

open _root_.AbstractSimplicialComplex OrderedSimplicialChain

variable {ι : Type u} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}
  {R : Type u} [Ring R] {M : PreAbstractSimplicialComplex ι} {S T : Set (Realization K)}

variable (R M) in
/-- The **affine singular chains in a subspace**: for a subspace `S` of `|K|` that contains the
closed simplex of every `k`-cell of `M`, the linear map from the ordered `k`-chains supported on
`M` to the singular `k`-chains of `S` that sends a cell to its affine singular simplex in `S`.
For the polyhedron of `M` it is `TauCeti.affineSingularChainLinearMapOn`
(`TauCeti.affineSingularChainLinearMapOn_eq_affineSingularChainLinearMapIn`). -/
def affineSingularChainLinearMapIn (k : ℕ)
    (hS : ∀ c : RealizationCell K k, c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S) :
    supportedOn K R M k →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of S)).chainComplex (ModuleCat.of R R)).X k :=
  open scoped Classical in
  linearCombination R (fun c : RealizationCell K k ↦ if hc : c.val.val ∈ M then
      ((TopCat.toSSet.obj (TopCat.of S)).ιChainComplex
        (R := ModuleCat.of R R) (c.affineSingularSimplexOn (hS c hc))).hom 1
      else 0) ∘ₗ
    (supportedOn K R M k).subtype

/-- The affine singular chains in `S` send `a` times a cell `c` of `M` to the chain with
coefficient `a` at the affine singular simplex of `c` in `S`. -/
theorem affineSingularChainLinearMapIn_single {k : ℕ}
    (hS : ∀ c : RealizationCell K k, c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S)
    (c : RealizationCell K k) (hc : c.val.val ∈ M) (a : R) :
    affineSingularChainLinearMapIn R M k hS ⟨single c a, single_mem_supportedOn hc a⟩ =
      ((TopCat.toSSet.obj (TopCat.of S)).ιChainComplex
        (R := ModuleCat.of R R) (c.affineSingularSimplexOn (hS c hc))).hom a := by
  rw [affineSingularChainLinearMapIn, LinearMap.comp_apply, Submodule.subtype_apply,
    linearCombination_single, dite_eq_left_of_eq_true (eq_true hc), ← LinearMap.map_smul,
    smul_eq_mul, mul_one]

/-- For the polyhedron of `M`, the affine singular chains in a subspace are
`TauCeti.affineSingularChainLinearMapOn`. -/
theorem affineSingularChainLinearMapOn_eq_affineSingularChainLinearMapIn (k : ℕ) :
    affineSingularChainLinearMapOn K R M k = affineSingularChainLinearMapIn R M k
      (fun c hc ↦ c.affineSimplexMap_mem_realizationPolyhedron hc) :=
  supportedOn_hom_ext fun c hc a ↦ by
    rw [affineSingularChainLinearMapOn_single c hc,
      affineSingularChainLinearMapIn_single _ c hc]

/-- The inclusion of `S` into `|K|` carries the affine singular chain in `S` of a chain supported
on `M` to its affine singular chain in `|K|`. -/
theorem chainComplexMap_subtypeVal_comp_affineSingularChainLinearMapIn {k : ℕ}
    (hS : ∀ c : RealizationCell K k, c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S) :
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S)))
        (ModuleCat.of R R)).f k).hom ∘ₗ affineSingularChainLinearMapIn R M k hS =
      affineSingularChainLinearMap K R k ∘ₗ (supportedOn K R M k).subtype :=
  supportedOn_hom_ext fun c hc a ↦ by
    rw [LinearMap.comp_apply, affineSingularChainLinearMapIn_single hS c hc,
      ← ModuleCat.comp_apply,
      SSet.ι_chainComplexMap_f, RealizationCell.toSSet_map_subtypeVal_affineSingularSimplexOn]
    exact (affineSingularChainLinearMap_single c a).symm

/-- The affine singular chains in `S` commute with the boundaries, when `S` contains the closed
simplices of the cells of `M` in degrees `k + 1` and `k`. -/
theorem d_comp_affineSingularChainLinearMapIn {k : ℕ}
    (hS₁ : ∀ c : RealizationCell K (k + 1), c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S)
    (hS₀ : ∀ c : RealizationCell K k, c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S) :
    (((TopCat.toSSet.obj (TopCat.of S)).chainComplex (ModuleCat.of R R)).d (k + 1) k).hom ∘ₗ
        affineSingularChainLinearMapIn R M (k + 1) hS₁ =
      affineSingularChainLinearMapIn R M k hS₀ ∘ₗ boundaryOn M k := by
  have : Mono (TopCat.ofHom (ContinuousMap.subtypeVal S)) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  have hinj := (ModuleCat.mono_iff_injective ((SSet.chainComplexMap (TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.subtypeVal S))) (ModuleCat.of R R)).f k)).mp inferInstance
  refine LinearMap.ext fun x ↦ hinj ?_
  have h₁ := LinearMap.congr_fun
    (chainComplexMap_subtypeVal_comp_affineSingularChainLinearMapIn (R := R) hS₀)
    (boundaryOn M k x)
  have h₂ := LinearMap.congr_fun
    (chainComplexMap_subtypeVal_comp_affineSingularChainLinearMapIn (R := R) hS₁) x
  have h₃ := LinearMap.congr_fun (d_comp_affineSingularChainLinearMap K R k) x.val
  have h₄ := congrArg
    (fun f ↦ ModuleCat.Hom.hom f (affineSingularChainLinearMapIn R M (k + 1) hS₁ x))
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S)))
        (ModuleCat.of R R)).comm (k + 1) k)
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, coe_boundaryOn_apply,
    ModuleCat.hom_comp] at h₁ h₂ h₃ h₄ ⊢
  rw [← h₄, h₂, h₃, h₁]

/-- In the relative singular chains of a pair of nested subspaces `s ⊆ t` of `|K|`, the affine
singular simplex in `t` of a cell whose closed simplex lies in `s` vanishes. -/
theorem singularChainComplexπ_affineSingularSimplexOn_eq_zero {s t : Set (Realization K)}
    (hst : s ⊆ t) {k : ℕ} (c : RealizationCell K k) (hs : ∀ w, c.affineSimplexMap w ∈ s)
    (ht : ∀ w, c.affineSimplexMap w ∈ t) (a : R) :
    (((TopPair.ofInclusion (X := TopCat.of (Realization K)) hst).singularChainComplexπ
        (ModuleCat.of R R)).f k).hom
      (((TopCat.toSSet.obj (TopCat.of t)).ιChainComplex (R := ModuleCat.of R R)
        (c.affineSingularSimplexOn ht)).hom a) = 0 := by
  have e : c.affineSingularSimplexOn ht = (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion hst))).app _ (c.affineSingularSimplexOn hs) :=
    (RealizationCell.toSSet_map_inclusion_affineSingularSimplexOn hst c hs).symm
  have h0 := (TopPair.toSSetPair.obj
    (TopPair.ofInclusion (X := TopCat.of (Realization K)) hst)).chainComplex_condition_f
      (ModuleCat.of R R) k
  rw [e, ← SSet.ι_chainComplexMap_f, ModuleCat.comp_apply, ← ModuleCat.comp_apply]
  exact congrArg (fun f ↦ ModuleCat.Hom.hom f _) h0 |>.trans
    rfl

variable (R) in
/-- A map of pairs of nested subspaces of `|K|` that fixes every point carries the class of the
affine singular simplex of a cell in the first pair to its class in the second. -/
theorem ιChainComplex_affineSingularSimplexOn_comp_singularChainComplexMap
    {s t s' t' : Set (Realization K)} {hst : s ⊆ t} {hst' : s' ⊆ t'}
    (f : TopPair.ofInclusion (X := TopCat.of (Realization K)) hst ⟶
      TopPair.ofInclusion (X := TopCat.of (Realization K)) hst')
    (g : C(t, t')) (hfg : TopPair.Hom.fst f = TopCat.ofHom g) (hg : ∀ x, (g x).val = x.val)
    {k : ℕ} (c : RealizationCell K k)
    (ht : ∀ w, c.affineSimplexMap w ∈ t) (ht' : ∀ w, c.affineSimplexMap w ∈ t') :
    ((TopCat.toSSet.obj (TopCat.of t)).ιChainComplex (R := ModuleCat.of R R)
        (c.affineSingularSimplexOn ht) ≫
      ((TopPair.ofInclusion (X := TopCat.of (Realization K)) hst).singularChainComplexπ
        (ModuleCat.of R R)).f k) ≫ (TopPair.singularChainComplexMap f (ModuleCat.of R R)).f k =
    (TopCat.toSSet.obj (TopCat.of t')).ιChainComplex (R := ModuleCat.of R R)
        (c.affineSingularSimplexOn ht') ≫
      ((TopPair.ofInclusion (X := TopCat.of (Realization K)) hst').singularChainComplexπ
        (ModuleCat.of R R)).f k := by
  have hσ : (TopCat.toSSet.map (TopCat.ofHom g)).app _ (c.affineSingularSimplexOn ht) =
      c.affineSingularSimplexOn ht' := by
    rw [RealizationCell.affineSingularSimplexOn_def, RealizationCell.affineSingularSimplexOn_def,
      TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm]
    congr 1
    ext1 w
    apply Subtype.ext
    exact (hg _).trans ((ContinuousMap.coe_codRestrict_apply _ _ _ w).trans
      (ContinuousMap.coe_codRestrict_apply _ _ _ w).symm)
  have e := HomologicalComplex.congr_hom (TopPair.singularChainComplexπ_pair_naturality f
    (ModuleCat.of R R)) k
  rw [hfg] at e
  rw [← hσ, ← SSet.ι_chainComplexMap_f]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e.symm).trans (Category.assoc _ _ _).symm)

section Pair

variable (R) {L : PreAbstractSimplicialComplex ι} (h : L ≤ M)

/-- The closed simplex of a `k`-cell of `M` lies in the `n`-skeleton of the polyhedron of `M`
relative to that of `L`, for `k ≤ n`. -/
private theorem affineSimplexMap_mem_skeletonLT_of_le {k n : ℕ} (hk : k ≤ n)
    (c : RealizationCell K k) (hc : c.val.val ∈ M) (w : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    letI := realizationCWComplex K
    c.affineSimplexMap w ∈
      @skeletonLT _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) ((n + 1 : ℕ) : ℕ∞) :=
  letI := realizationCWComplex K
  letI := realizationSubcomplexRelCWComplex K h
  skeletonLT_mono (C := (realizationSubcomplex K M : Set (Realization K)))
    (by exact_mod_cast Nat.succ_le_succ hk)
    (c.affineSimplexMap_mem_skeletonLT_realizationSubcomplexRelCWComplex h hc w)

/-- The closed simplex of a cell of `L` lies in the base of the polyhedron of `M` relative to that
of `L`. -/
private theorem affineSimplexMap_mem_skeletonLT_zero {k : ℕ}
    (c : RealizationCell K k) (hc : c.val.val ∈ L) (w : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    letI := realizationCWComplex K
    c.affineSimplexMap w ∈
      @skeletonLT _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) ((0 : ℕ) : ℕ∞) := by
  let := realizationCWComplex K
  rw [← SetLike.mem_coe, Nat.cast_zero,
    @skeletonLT_zero_eq_base _ _ _ _ _ (realizationSubcomplexRelCWComplex K h),
    coe_realizationSubcomplex]
  exact c.affineSimplexMap_mem_realizationPolyhedron hc w

/-- The degree `k` map, for `k ≤ n`, from the relative chains of `(M, L)` to the relative singular
chains of the pair `(Cⁿ, D)` of the `n`-skeleton of the polyhedron of `M` relative to the polyhedron
of `L`, that sends the class of a cell to the class of its affine singular simplex. -/
private def relAffineChainSkeleton (n k : ℕ) (hk : k ≤ n) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    (relativeOrderedSimplicialChainComplex K R M L).X k ⟶
      ((skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplex
        (ModuleCat.of R R)).X k :=
  letI := realizationCWComplex K
  letI := realizationSubcomplexRelCWComplex K h
  ModuleCat.ofHom (Submodule.liftQ _ ((((skeletonBasePair
      (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplexπ
        (ModuleCat.of R R)).f k).hom ∘ₗ
      affineSingularChainLinearMapIn R M k
        (fun c hc w ↦ affineSimplexMap_mem_skeletonLT_of_le h hk c hc w)) <| by
    intro x hx
    rw [LinearMap.mem_ker]
    have hv : (((skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n
        ).singularChainComplexπ (ModuleCat.of R R)).f k).hom ∘ₗ
          affineSingularChainLinearMapIn R M k
            (fun c hc w ↦ affineSimplexMap_mem_skeletonLT_of_le h hk c hc w) ∘ₗ
            Submodule.inclusion (supportedOn_mono h k) = 0 :=
      supportedOn_hom_ext fun c hc a ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
        refine (congrArg _
          (affineSingularChainLinearMapIn_single _ c (mem_of_le_of_mem h hc) a)).trans ?_
        exact singularChainComplexπ_affineSingularSimplexOn_eq_zero _ c
          (affineSimplexMap_mem_skeletonLT_zero h c hc) _ a
    exact LinearMap.congr_fun hv ⟨x.val, hx⟩)

/-- `relAffineChainSkeleton` on the class of a chain supported on `M`. -/
private theorem relAffineChainSkeleton_mk (n k : ℕ) (hk : k ≤ n) (x : supportedOn K R M k) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    (relAffineChainSkeleton R h n k hk).hom (Submodule.Quotient.mk x) =
      (((skeletonBasePair (realizationSubcomplex K M : Set (Realization K))
        n).singularChainComplexπ (ModuleCat.of R R)).f k).hom
        (affineSingularChainLinearMapIn R M k
          (fun c hc w ↦ affineSimplexMap_mem_skeletonLT_of_le h hk c hc w) x) :=
  (rfl)

/-- `relAffineChainSkeleton` commutes with the differentials in degrees `k + 1 ≤ n`. -/
private theorem relAffineChainSkeleton_d (n k : ℕ) (hk : k + 1 ≤ n) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    relAffineChainSkeleton R h n (k + 1) hk ≫
        ((skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplex
          (ModuleCat.of R R)).d (k + 1) k =
      (relativeOrderedSimplicialChainComplex K R M L).d (k + 1) k ≫
        relAffineChainSkeleton R h n k (Nat.le_of_succ_le hk) := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_))
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, relAffineChainSkeleton_mk,
    relativeOrderedSimplicialChainComplex_d_hom_apply, relativeBoundary_mk,
    relAffineChainSkeleton_mk]
  refine (congrArg (fun f ↦ ModuleCat.Hom.hom f _)
    (((skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplexπ
      (ModuleCat.of R R)).comm (k + 1) k)).trans ?_
  exact congrArg (((skeletonBasePair (realizationSubcomplex K M : Set (Realization K))
    n).singularChainComplexπ (ModuleCat.of R R)).f k).hom
    (LinearMap.congr_fun (d_comp_affineSingularChainLinearMapIn (R := R) _ _) x)

/-- `relAffineChainSkeleton` sends relative cycles of `(M, L)` to relative cycles of `(Cⁿ, D)`.
-/
private theorem relAffineChainSkeleton_cycle (n j : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    (relativeOrderedSimplicialChainComplex K R M L).iCycles n ≫
        relAffineChainSkeleton R h n n le_rfl ≫
        ((skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplex
          (ModuleCat.of R R)).d n j = 0 := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  rcases eq_or_ne (j + 1) n with rfl | hj
  · rw [relAffineChainSkeleton_d R h (j + 1) j le_rfl, HomologicalComplex.iCycles_d_assoc,
      Limits.zero_comp]
  · rw [HomologicalComplex.shape _ _ _ (by simpa using hj), Limits.comp_zero, Limits.comp_zero]

/-- The class in `Hₙ(Cⁿ, D)` of the affine singular chain of a relative cycle of `(M, L)`. -/
private def relAffineCycleClass (n : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    (relativeOrderedSimplicialChainComplex K R M L).cycles n ⟶
      (skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n).singularHomology
        (ModuleCat.of R R) n :=
  letI := realizationCWComplex K
  letI := realizationSubcomplexRelCWComplex K h
  ((skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplex
      (ModuleCat.of R R)).liftCycles
    ((relativeOrderedSimplicialChainComplex K R M L).iCycles n ≫
      relAffineChainSkeleton R h n n le_rfl) (n - 1) (ChainComplex.next_nat n)
    (by rw [Category.assoc]; exact relAffineChainSkeleton_cycle R h n (n - 1)) ≫
  ((skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplex
      (ModuleCat.of R R)).homologyπ n

/-- In degree `j`, the affine chains in the `(j + 1)`-skeleton vanish in the relative chains of
`(Cʲ⁺¹, Cʲ)`. -/
private theorem relAffineChainSkeleton_comp_eq_zero (j : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    relAffineChainSkeleton R h (j + 1) j (Nat.le_succ j) ≫
      (TopPair.singularChainComplexMap (skeletonBasePairToSkeletonPair
        (realizationSubcomplex K M : Set (Realization K)) (j + 1)) (ModuleCat.of R R)).f j = 0 := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (supportedOn_hom_ext fun c hc a ↦ ?_))
  rw [ModuleCat.hom_zero, LinearMap.zero_comp, LinearMap.zero_apply]
  refine (congrArg (fun y ↦ ((TopPair.singularChainComplexMap (skeletonBasePairToSkeletonPair
      (realizationSubcomplex K M : Set (Realization K)) (j + 1)) (ModuleCat.of R R)).f j).hom
      ((((skeletonBasePair (realizationSubcomplex K M : Set (Realization K))
        (j + 1)).singularChainComplexπ (ModuleCat.of R R)).f j).hom y))
    (affineSingularChainLinearMapIn_single _ c hc a)).trans ?_
  refine (congrArg (fun f ↦ ModuleCat.Hom.hom f a)
    (ιChainComplex_affineSingularSimplexOn_comp_singularChainComplexMap R
      (skeletonBasePairToSkeletonPair (realizationSubcomplex K M : Set (Realization K))
        (j + 1)) (ContinuousMap.id _)
        (by rw [skeletonBasePairToSkeletonPair_fst]; rfl)
      (fun _ ↦ rfl) c _
      (fun w ↦ affineSimplexMap_mem_skeletonLT_of_le h (Nat.le_succ j) c hc w))).trans ?_
  exact singularChainComplexπ_affineSingularSimplexOn_eq_zero _ c
    (c.affineSimplexMap_mem_skeletonLT_realizationSubcomplexRelCWComplex h hc) _ a

/-- In the relative chains of `(Cⁿ, Cⁿ⁻¹)`, the affine chain of every relative chain of `(M, L)`
of degree `n` is a cycle. -/
private theorem relAffineChainSkeleton_comp_d_eq_zero (n j : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    relAffineChainSkeleton R h n n le_rfl ≫
      (TopPair.singularChainComplexMap (skeletonBasePairToSkeletonPair
        (realizationSubcomplex K M : Set (Realization K)) n) (ModuleCat.of R R)).f n ≫
      ((skeletonPair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplex
        (ModuleCat.of R R)).d n j = 0 := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  rcases eq_or_ne (j + 1) n with rfl | hj
  · rw [HomologicalComplex.Hom.comm, ← Category.assoc,
      relAffineChainSkeleton_d R h (j + 1) j le_rfl,
      Category.assoc, relAffineChainSkeleton_comp_eq_zero, Limits.comp_zero]
  · rw [HomologicalComplex.shape _ _ _ (by simpa using hj), Limits.comp_zero, Limits.comp_zero]

/-- The map from the relative chains of `(M, L)` in degree `n` to the cellular chain group
`Hₙ(Cⁿ, Cⁿ⁻¹)` that sends the class of a cell to the class of its affine singular simplex. -/
private def cellClassMap (n : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    (relativeOrderedSimplicialChainComplex K R M L).X n ⟶
      (skeletonPair (realizationSubcomplex K M : Set (Realization K)) n).singularHomology
        (ModuleCat.of R R) n :=
  letI := realizationCWComplex K
  letI := realizationSubcomplexRelCWComplex K h
  ((skeletonPair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplex
      (ModuleCat.of R R)).liftCycles
    (relAffineChainSkeleton R h n n le_rfl ≫
      (TopPair.singularChainComplexMap (skeletonBasePairToSkeletonPair
        (realizationSubcomplex K M : Set (Realization K)) n) (ModuleCat.of R R)).f n)
    (n - 1) (ChainComplex.next_nat n)
    (by rw [Category.assoc]; exact relAffineChainSkeleton_comp_d_eq_zero R h n (n - 1)) ≫
  ((skeletonPair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplex
      (ModuleCat.of R R)).homologyπ n

/-- `cellClassMap` sends `a` times a cell `c` of `M` to `a` times the class of its affine simplex.
-/
private theorem cellClassMap_mk_single (n : ℕ) (c : RealizationCell K n) (hc : c.val.val ∈ M)
    (a : R) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    (cellClassMap R h n).hom (Submodule.Quotient.mk ⟨single c a, single_mem_supportedOn hc a⟩) =
      a • @RealizationCell.affineCellularClassOn _ _ K n R _ _ _
        (realizationSubcomplexRelCWComplex K h) M
        (fun d hd ↦ d.affineSimplexMap_mem_skeletonLT_realizationSubcomplexRelCWComplex h hd)
        c hc := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  have hs : (Submodule.Quotient.mk ⟨single c a, single_mem_supportedOn hc a⟩ :
      (relativeOrderedSimplicialChainComplex K R M L).X n) =
        a • Submodule.Quotient.mk ⟨single c 1, single_mem_supportedOn hc 1⟩ := by
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    ext1
    simp
  have hF : ModuleCat.ofHom (LinearMap.toSpanSingleton R
      ((relativeOrderedSimplicialChainComplex K R M L).X n)
      (Submodule.Quotient.mk ⟨single c 1, single_mem_supportedOn hc 1⟩)) ≫
      relAffineChainSkeleton R h n n le_rfl ≫
      (TopPair.singularChainComplexMap (skeletonBasePairToSkeletonPair
        (realizationSubcomplex K M : Set (Realization K)) n) (ModuleCat.of R R)).f n =
      (TopCat.toSSet.obj (skeletonObj (realizationSubcomplex K M : Set (Realization K))
        (n + 1))).ιChainComplex (R := ModuleCat.of R R)
          (c.affineSingularSimplexOn
            (c.affineSimplexMap_mem_skeletonLT_realizationSubcomplexRelCWComplex h hc)) ≫
        ((skeletonPair (realizationSubcomplex K M : Set (Realization K)) n).singularChainComplexπ
          (ModuleCat.of R R)).f n := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    refine (congrArg (fun y ↦ ModuleCat.Hom.hom (relAffineChainSkeleton R h n n le_rfl ≫
      (TopPair.singularChainComplexMap (skeletonBasePairToSkeletonPair
        (realizationSubcomplex K M : Set (Realization K)) n) (ModuleCat.of R R)).f n) y)
      (LinearMap.toSpanSingleton_apply_one R _ _)).trans ?_
    refine (congrArg (fun y ↦ ((TopPair.singularChainComplexMap (skeletonBasePairToSkeletonPair
        (realizationSubcomplex K M : Set (Realization K)) n) (ModuleCat.of R R)).f n).hom
        ((((skeletonBasePair (realizationSubcomplex K M : Set (Realization K))
          n).singularChainComplexπ (ModuleCat.of R R)).f n).hom y))
      (affineSingularChainLinearMapIn_single _ c hc 1)).trans ?_
    exact congrArg (fun f ↦ ModuleCat.Hom.hom f (1 : R))
      (ιChainComplex_affineSingularSimplexOn_comp_singularChainComplexMap R
        (skeletonBasePairToSkeletonPair (realizationSubcomplex K M : Set (Realization K)) n)
        (ContinuousMap.id _) (by rw [skeletonBasePairToSkeletonPair_fst]; rfl)
        (fun _ ↦ rfl) c _ _)
  rw [RealizationCell.affineCellularClassOn_def, hs, map_smul]
  congr 1
  refine (congrArg (cellClassMap R h n).hom
    (LinearMap.toSpanSingleton_apply_one R _ _).symm).trans ?_
  -- Read the left side as the value at `1` of a composite of morphisms out of `R`.
  change (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ _) ≫ cellClassMap R h n).hom 1 = _
  rw [cellClassMap, HomologicalComplex.comp_liftCycles_assoc]
  simp only [hF]

/-- `cellClassMap` is inverse to the identification of relative cellular chains with relative
ordered chains. -/
private theorem cellularChainRealizationPairLinearEquiv_cellClassMap (n : ℕ)
    (y : (relativeOrderedSimplicialChainComplex K R M L).X n) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    cellularChainRealizationPairLinearEquiv K R h n ((cellClassMap R h n).hom y) = y := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  have key : (cellularChainRealizationPairLinearEquiv K R h n).toLinearMap ∘ₗ
      (cellClassMap R h n).hom ∘ₗ Submodule.mkQ _ = Submodule.mkQ _ :=
    supportedOn_hom_ext fun c hc a ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      refine (congrArg _ (cellClassMap_mk_single R h n c hc a)).trans ?_
      rw [map_smul,
        RealizationCell.cellularChainRealizationPairLinearEquiv_affineCellularClassOn,
        ← Submodule.Quotient.mk_smul]
      congr 1
      ext1
      simp
  induction y using Submodule.Quotient.induction_on with
  | H x => exact LinearMap.congr_fun key x

/-- The class of the affine chain of a relative cycle, read in the cellular chain group, is the
cellular chain that `TauCeti.cellularChainComplexRealizationPairIso` assigns to the cycle. -/
private theorem cyclesMap_comp_cellularCyclesIso_hom (n : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    HomologicalComplex.cyclesMap (cellularChainComplexRealizationPairIso K R h).inv n ≫
        (cellularCyclesIso (realizationSubcomplex K M : Set (Realization K))
          (ModuleCat.of R R) n).hom =
      relAffineCycleClass R h n := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  rw [← cancel_mono ((skeletonBasePair (realizationSubcomplex K M : Set (Realization K))
    n).singularHomologyMap (skeletonBasePairToSkeletonPair
      (realizationSubcomplex K M : Set (Realization K)) n) (ModuleCat.of R R) n)]
  have h1 := cellularCyclesIso_inv_comp_iCycles
    (realizationSubcomplex K M : Set (Realization K)) (ModuleCat.of R R) n =≫
      eqToHom (cellularChainComplex_X (realizationSubcomplex K M : Set (Realization K))
        (ModuleCat.of R R) n)
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h1
  rw [Category.assoc]
  conv_lhs => rw [← h1, Iso.hom_inv_id_assoc, HomologicalComplex.cyclesMap_i_assoc]
  dsimp only [TopPair.singularHomologyMap, SSetPair.homologyMap]
  rw [relAffineCycleClass, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc (HomologicalComplex.liftCycles _ _ _ _ _),
    HomologicalComplex.liftCycles_comp_cyclesMap]
  have hΓ : (cellularChainComplexRealizationPairIso K R h).inv.f n ≫
      eqToHom (cellularChainComplex_X (realizationSubcomplex K M : Set (Realization K))
        (ModuleCat.of R R) n) = cellClassMap R h n := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y ↦
      (cellularChainRealizationPairLinearEquiv K R h n).injective ?_)
    rw [cellularChainRealizationPairLinearEquiv_cellClassMap]
    simp [cellularChainComplexRealizationPairIso_inv_f]
  conv_lhs => rw [hΓ, cellClassMap, HomologicalComplex.comp_liftCycles_assoc]
  simp only [Category.assoc]

/-- The inclusion of the pair `(Cⁿ, D)` of the `n`-skeleton into the pair of polyhedra
`(|M|, |L|)`. -/
private def skeletonBasePairToPolyhedronPair (n : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n ⟶
      realizationPolyhedronPair K h :=
  letI := realizationCWComplex K
  letI := realizationSubcomplexRelCWComplex K h
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (by
      rw [← coe_realizationSubcomplex (K := K) M]
      exact (skeletonLT _ _).subset_complex))
    fun x hx ↦ by
      rw [Nat.cast_zero, skeletonLT_zero_eq_base] at hx
      exact (coe_realizationSubcomplex (K := K) L).subset hx

/-- The inclusion of `(Cⁿ, D)` into `(C, D)`, followed by the identification of `(C, D)` with
`(|M|, |L|)`, is the inclusion of `(Cⁿ, D)` into `(|M|, |L|)`. -/
private theorem singularHomologyMap_skeletonBasePairToComplex_comp_eqToHom (n : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    (skeletonBasePair (realizationSubcomplex K M : Set (Realization K)) n).singularHomologyMap
        (skeletonBasePairToComplex (realizationSubcomplex K M : Set (Realization K)) n)
        (ModuleCat.of R R) n ≫
      eqToHom (congrArg (fun P : TopPair ↦ P.singularHomology (ModuleCat.of R R) n)
        (K.complexBasePair_realizationSubcomplexRelCWComplex h)) =
    TopPair.singularHomologyMap (skeletonBasePairToPolyhedronPair h n) (ModuleCat.of R R) n := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  have := TopPair.singularHomologyMap_comp_eqToHom_of_eq (R := ModuleCat.of R R) rfl rfl
    ((@RelCWComplex.skeletonLT_zero_eq_base _ _ _ _ _
      (realizationSubcomplexRelCWComplex K h)).trans (coe_realizationSubcomplex (K := K) L))
    (coe_realizationSubcomplex (K := K) M)
    (skeletonBasePairToComplex (realizationSubcomplex K M : Set (Realization K)) n)
    (skeletonBasePairToPolyhedronPair h n)
    (fun x ↦ by
      rw [skeletonBasePairToComplex_fst, skeletonBasePairToPolyhedronPair,
        TopPair.ofInclusionMap_fst]
      rfl) n
  rw [eqToHom_refl, Category.id_comp] at this
  exact this

/-- In `Hₙ(|M|, |L|)`, the class of the affine chain of a relative cycle is the class of its image
under `TauCeti.relativeAffineSingularChainMap`. -/
private theorem relAffineCycleClass_comp_singularHomologyMap (n : ℕ) :
    letI := realizationCWComplex K
    letI := realizationSubcomplexRelCWComplex K h
    relAffineCycleClass R h n ≫
        TopPair.singularHomologyMap (skeletonBasePairToPolyhedronPair h n) (ModuleCat.of R R) n =
      HomologicalComplex.cyclesMap (relativeAffineSingularChainMap R h) n ≫
        ((realizationPolyhedronPair K h).singularChainComplex (ModuleCat.of R R)).homologyπ n := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  have hα : relAffineChainSkeleton (K := K) R h n n le_rfl ≫
      (TopPair.singularChainComplexMap (skeletonBasePairToPolyhedronPair h n)
        (ModuleCat.of R R)).f n = (relativeAffineSingularChainMap (K := K) R h).f n := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (supportedOn_hom_ext fun c hc a ↦ ?_))
    refine (congrArg (fun y ↦ ((TopPair.singularChainComplexMap
        (skeletonBasePairToPolyhedronPair h n) (ModuleCat.of R R)).f n).hom
        ((((skeletonBasePair (realizationSubcomplex K M : Set (Realization K))
          n).singularChainComplexπ (ModuleCat.of R R)).f n).hom y))
      (affineSingularChainLinearMapIn_single _ c hc a)).trans ?_
    refine (congrArg (fun f ↦ ModuleCat.Hom.hom f a)
      (ιChainComplex_affineSingularSimplexOn_comp_singularChainComplexMap R
        (skeletonBasePairToPolyhedronPair h n) _ (TopPair.ofInclusionMap_fst _ _)
        (fun _ ↦ rfl) c _ (c.affineSimplexMap_mem_realizationPolyhedron hc))).trans ?_
    exact (relativeAffineSingularChainMap_f_mk h c hc a).symm
  dsimp only [TopPair.singularHomologyMap, SSetPair.homologyMap]
  rw [relAffineCycleClass, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc (HomologicalComplex.liftCycles _ _ _ _ _),
    HomologicalComplex.liftCycles_comp_cyclesMap]
  congr 1
  rw [← cancel_mono (HomologicalComplex.iCycles _ n), HomologicalComplex.liftCycles_i,
    HomologicalComplex.cyclesMap_i, Category.assoc]
  exact congrArg (_ ≫ ·) hα

end Pair

/-- **The relative simplicial–singular comparison is induced by the affine chain map.** For
`L ≤ M`, the isomorphism `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` between
the homology of the relative ordered chains of `(M, L)` and the relative singular homology of the
pair of polyhedra `(|M|, |L|)` is the map on homology of the relative affine singular chain map
`TauCeti.relativeAffineSingularChainMap`: it sends the class of a relative cycle `z` to the class
of the relative singular chain `∑ z(σ) • σ`, where `σ` runs over the cells of `M`, each read as
its affine singular simplex. -/
theorem relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap
    {L : PreAbstractSimplicialComplex ι} (h : L ≤ M) (n : ℕ) :
    (relativeOrderedSimplicialHomologyIsoSingularHomology K R h n).hom =
      HomologicalComplex.homologyMap (relativeAffineSingularChainMap R h) n := by
  let := realizationCWComplex K
  let := realizationSubcomplexRelCWComplex K h
  rw [← cancel_epi ((relativeOrderedSimplicialChainComplex K R M L).homologyπ n),
    relativeOrderedSimplicialHomologyIsoSingularHomology_hom,
    HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_comp_cellularSingularHomologyIso_hom_assoc,
    singularHomologyMap_skeletonBasePairToComplex_comp_eqToHom, ← Category.assoc,
    cyclesMap_comp_cellularCyclesIso_hom, relAffineCycleClass_comp_singularHomologyMap,
    HomologicalComplex.homologyπ_naturality]

end TauCeti

end
