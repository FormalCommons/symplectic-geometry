/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Fredholm.Pi
import TauCeti.Analysis.Fredholm.SemiFredholm

/-!
# Fredholm operators: connected families, projections and products

## Main results

* `ContinuousOn.isFredholm_of_isPreconnected_of_continuousLinearEquiv`: Tau Ceti's
  `ContinuousOn.isFredholm_of_isPreconnected`, for operators into a normed space that is only
  isomorphic to a Hilbert space. Along a preconnected family of operators with closed range and
  finite-dimensional kernel, Fredholmness spreads from one member to all of them.
* `ContinuousLinearMap.isFredholm_fst`: the projection `E × S → E` is Fredholm for
  finite-dimensional `S`.
* `ContinuousLinearMap.isFredholm_of_apply_eq_piMap_fst_add`: an operator on a closed subspace of
  finite codimension of `(∀ i, X i) × E`, `E` finite-dimensional, that is a finite product of
  Fredholm operators on the first factor plus an operator of finite rank, is Fredholm, for
  topological vector spaces.
* `ContinuousLinearMap.isFredholm_of_apply_eq_piMap_prodMap_piMap_add`: the same for an operator
  on a closed subspace of finite codimension of `(∀ i, X i) × (∀ j, Y j) × S`, `S`
  finite-dimensional, that is two finite products of Fredholm operators on the first two factors
  plus an operator of finite rank; `ContinuousLinearMap.eq_prodMap_comp_subtypeL_add_of_apply_eq`
  writes such an operator as a composition plus the term of finite rank.
* `ContinuousLinearMap.index_fst`, `Submodule.index_subtypeL`: the projection `E × S → E` has
  index `dim S`, and the inclusion of a submodule `P` of `E` has index `-dim (E ⧸ P)`.
* `ContinuousLinearMap.IsFredholm.index_piMap`: the index of a finite product of Fredholm
  operators is the sum of their indices.
* `ContinuousLinearMap.index_of_apply_eq_piMap_prodMap_piMap_add`: the index of an operator on a
  closed subspace `P` of finite codimension of `(∀ i, X i) × (∀ j, Y j) × S`, `S`
  finite-dimensional, that is two finite products of Fredholm operators on the first two factors
  plus an operator of finite rank: the sum of their indices, plus `dim S`, minus the codimension
  of `P`.

## References

The proof of `ContinuousLinearMap.isFredholm_fst` is the step of the proof of Tau Ceti's
`ContinuousLinearMap.IsFredholm.coprod_of_finiteDimensional` that shows the projection is
Fredholm, there for normed spaces, here for topological vector spaces. `Submodule.index_subtypeL`
is a step of the proof of Tau Ceti's `ContinuousLinearMap.index_restrict`. The proof of
`ContinuousLinearMap.isFredholm_of_apply_eq_piMap_fst_add` follows the same proof: a composition
of Fredholm operators, plus an operator of finite rank (Mathlib's
`ContinuousLinearMap.IsFredholm.add_hasFiniteRange`), with Tau Ceti's
`ContinuousLinearMap.IsFredholm.piMap` for the product and Mathlib's
`Submodule.isFredholm_subtypeL` for the closed subspace.
`ContinuousLinearMap.isFredholm_of_apply_eq_piMap_prodMap_piMap_add` follows it with two products,
and `ContinuousLinearMap.index_of_apply_eq_piMap_prodMap_piMap_add` takes the index along the same
decomposition, with Tau Ceti's `ContinuousLinearMap.index_add_of_hasFiniteRange`,
`ContinuousLinearMap.IsFredholm.index_prodMap`, `ContinuousLinearMap.index_piMap` and
`ContinuousLinearMap.index_comp`.
-/

public section

open ContinuousLinearMap in
/-- **Fredholmness along a connected family, into a space isomorphic to a Hilbert space.** Let
`T x` be operators from a Banach space `E` to a normed space `F` isomorphic to a Hilbert space,
with closed range and finite-dimensional kernel, depending continuously on `x` in a preconnected
set `s`. If one member `T x₀` is Fredholm, then every member is. -/
theorem ContinuousOn.isFredholm_of_isPreconnected_of_continuousLinearEquiv
    {𝕜 E F H X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [TopologicalSpace X]
    (φ : F ≃L[𝕜] H) {s : Set X} {T : X → E →L[𝕜] F} (hT : ContinuousOn T s)
    (hker : ∀ x ∈ s, FiniteDimensional 𝕜 (T x).ker)
    (hrange : ∀ x ∈ s, IsClosed ((T x).range : Set F)) (hs : IsPreconnected s) {x₀ x : X}
    (hx₀ : x₀ ∈ s) (h₀ : IsFredholm (T x₀)) (hx : x ∈ s) : IsFredholm (T x) := by
  refine (isFredholm_equiv_comp (f' := φ)).1 <|
    (continuousOn_const.clm_comp hT).isFredholm_of_isPreconnected
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) hs hx₀ (isFredholm_equiv_comp (f' := φ).2 h₀) hx
  · have : ((φ : F →L[𝕜] H) ∘L T y).ker = (T y).ker := Submodule.ext fun w ↦ by simp
    exact this ▸ hker y hy
  · have : (((φ : F →L[𝕜] H) ∘L T y).range : Set H) = φ '' (T y).range := by
      rw [LinearMap.coe_range, LinearMap.coe_range, coe_coe, coe_coe, coe_comp,
        ContinuousLinearEquiv.coe_coe, Set.range_comp]
    exact this ▸ φ.toHomeomorph.isClosedMap _ (hrange y hy)

/-- The inclusion of a submodule `P` of `E` has index `-dim (E ⧸ P)`: it is injective, with
range `P`. -/
@[simp]
theorem Submodule.index_subtypeL {𝕜 E : Type*} [Ring 𝕜] [Nontrivial 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (P : Submodule 𝕜 E) :
    P.subtypeL.index = -(Module.finrank 𝕜 (E ⧸ P) : ℤ) := by
  rw [ContinuousLinearMap.index_of_injective _ Subtype.val_injective,
    toLinearMap_subtypeL, range_subtype]

namespace ContinuousLinearMap

/-- The projection `E × S → E` is a Fredholm operator when `S` is finite-dimensional: it is
surjective and open, and its kernel `0 × S` is finite-dimensional, with complement the image of
`inl`. -/
theorem isFredholm_fst {𝕜 E S : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup S] [Module 𝕜 S] [TopologicalSpace S] [IsTopologicalAddGroup S]
    [FiniteDimensional 𝕜 S] :
    IsFredholm (fst 𝕜 E S) := by
  have : FiniteDimensional 𝕜 (fst 𝕜 E S).ker := by
    rw [coe_fst, LinearMap.ker_fst]
    exact Module.Finite.equiv (Submodule.sndEquiv 𝕜 E S).symm
  exact isQuotientMap_fst.isFredholm
    (closedComplemented_ker_of_rightInverse _ (inl 𝕜 E S) fun _ ↦ rfl) this

/-- Let `D i : X i → Y i` be finitely many Fredholm operators between Hausdorff topological vector
spaces, `E` a finite-dimensional such space, `P` a closed subspace of finite codimension of
`(∀ i, X i) × E`, and `K : (∀ i, X i) × E → ∀ i, Y i` of finite rank. An operator `L` on `P`
that sends `x` to `(D i (x.1 i) + K x i)_i` is Fredholm. -/
theorem isFredholm_of_apply_eq_piMap_fst_add {𝕜 ι E : Type*} {X Y : ι → Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Finite ι]
    [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul 𝕜 (X i)] [∀ i, T2Space (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, IsTopologicalAddGroup (Y i)] [∀ i, ContinuousSMul 𝕜 (Y i)] [∀ i, T2Space (Y i)]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
    {P : Submodule 𝕜 ((∀ i, X i) × E)} (hP : IsClosed (P : Set ((∀ i, X i) × E))) [P.CoFG]
    {D : ∀ i, X i →L[𝕜] Y i} (hD : ∀ i, (D i).IsFredholm)
    {K : (∀ i, X i) × E →L[𝕜] ∀ i, Y i} (hK : K.toLinearMap.HasFiniteRange)
    {L : P →L[𝕜] ∀ i, Y i} (hL : ∀ x i, L x i = D i ((x : (∀ i, X i) × E).1 i) + K x i) :
    L.IsFredholm := by
  convert (((IsFredholm.piMap hD).comp isFredholm_fst).comp
    (Submodule.isFredholm_subtypeL hP)).add_hasFiniteRange (v := K ∘L P.subtypeL)
    (hK.comp_right P.subtype) using 1
  ext x i
  simp [hL]

section Index

variable {𝕜 : Type*} [Ring 𝕜] [Nontrivial 𝕜]

/-- The projection `E × S → E` has index `dim S`: it is surjective, with kernel `0 × S`. -/
@[simp]
theorem index_fst (E S : Type*) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup S] [Module 𝕜 S] [TopologicalSpace S] :
    (fst 𝕜 E S).index = Module.finrank 𝕜 S := by
  rw [index_of_surjective _ Prod.fst_surjective, coe_fst, LinearMap.ker_fst,
    (Submodule.sndEquiv 𝕜 E S).finrank_eq]

/-- The index of a finite product of Fredholm operators is the sum of their indices. -/
theorem IsFredholm.index_piMap {K ι : Type*} [NontriviallyNormedField K] [Fintype ι]
    {E F : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
    [∀ i, TopologicalSpace (F i)] {T : ∀ i, E i →L[K] F i} (hT : ∀ i, (T i).IsFredholm) :
    (piMap T).index = ∑ i, (T i).index := by
  have := fun i ↦ (hT i).finite_ker
  have := fun i ↦ (hT i).finite_coker
  exact ContinuousLinearMap.index_piMap T

end Index

section ProdPiMap

/-! ### Two products of operators on a subspace

Throughout, `D i : X i → Z i` and `D' j : Y j → W j` are two families of operators between
topological modules, `S` is another one, `P` is a subspace of `(∀ i, X i) × (∀ j, Y j) × S`, and
`R` is an operator on `P`. From the Fredholm results on, all these spaces are Hausdorff
topological vector spaces. -/

variable {K ι κ S : Type*} {X Z : ι → Type*} {Y W : κ → Type*} [NontriviallyNormedField K]
  [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [∀ i, TopologicalSpace (X i)]
  [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)] [∀ i, TopologicalSpace (Z i)]
  [∀ i, IsTopologicalAddGroup (Z i)]
  [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)] [∀ j, TopologicalSpace (Y j)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, TopologicalSpace (W j)]
  [∀ j, IsTopologicalAddGroup (W j)]
  [AddCommGroup S] [Module K S] [TopologicalSpace S]
  {P : Submodule K ((∀ i, X i) × (∀ j, Y j) × S)}
  {D : ∀ i, X i →L[K] Z i} {D' : ∀ j, Y j →L[K] W j} {R L : P →L[K] (∀ i, Z i) × ∀ j, W j}

/-- An operator `L` on `P` that sends `x` to `((D i (x.1 i))_i, (D' j (x.2.1 j))_j) + R x` is
the product of the `D i` and the `D' j`, after the projection that forgets `S` and the inclusion
of `P`, plus `R`. -/
theorem eq_prodMap_comp_subtypeL_add_of_apply_eq
    (hL : ∀ x, L x = ((fun i ↦ D i ((x : (∀ i, X i) × (∀ j, Y j) × S).1 i)),
      fun j ↦ D' j ((x : (∀ i, X i) × (∀ j, Y j) × S).2.1 j)) + R x) :
    L = (piMap D).prodMap (piMap D') ∘L
      (ContinuousLinearMap.id K (∀ i, X i)).prodMap (fst K (∀ j, Y j) S) ∘L P.subtypeL + R :=
  ext fun x ↦ by simp [hL, Prod.map, funext_iff]

variable [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul K (X i)] [∀ i, T2Space (X i)]
  [∀ i, ContinuousSMul K (Z i)] [∀ i, T2Space (Z i)]
  [∀ j, IsTopologicalAddGroup (Y j)] [∀ j, ContinuousSMul K (Y j)] [∀ j, T2Space (Y j)]
  [∀ j, ContinuousSMul K (W j)] [∀ j, T2Space (W j)]
  [IsTopologicalAddGroup S] [ContinuousSMul K S] [T2Space S]

/-- If the families are finite, the `D i` and `D' j` are Fredholm, `S` is finite-dimensional, `P`
is closed and of finite codimension, and `R` has finite rank, then an operator `L` on `P` that
sends `x` to `((D i (x.1 i))_i, (D' j (x.2.1 j))_j) + R x` is Fredholm. -/
theorem isFredholm_of_apply_eq_piMap_prodMap_piMap_add [CompleteSpace K] [Finite ι] [Finite κ]
    [FiniteDimensional K S] (hP : IsClosed (P : Set ((∀ i, X i) × (∀ j, Y j) × S))) [P.CoFG]
    (hD : ∀ i, (D i).IsFredholm) (hD' : ∀ j, (D' j).IsFredholm)
    (hR : R.toLinearMap.HasFiniteRange)
    (hL : ∀ x, L x = ((fun i ↦ D i ((x : (∀ i, X i) × (∀ j, Y j) × S).1 i)),
      fun j ↦ D' j ((x : (∀ i, X i) × (∀ j, Y j) × S).2.1 j)) + R x) :
    L.IsFredholm := by
  rw [eq_prodMap_comp_subtypeL_add_of_apply_eq hL]
  exact (((IsFredholm.piMap hD).prodMap (IsFredholm.piMap hD')).comp
    ((IsFredholm.id.prodMap isFredholm_fst).comp
      (Submodule.isFredholm_subtypeL hP))).add_hasFiniteRange hR

/-- Under the hypotheses of `isFredholm_of_apply_eq_piMap_prodMap_piMap_add`, an operator `L` on
`P` that sends `x` to `((D i (x.1 i))_i, (D' j (x.2.1 j))_j) + R x` has index
`∑ i, index (D i) + ∑ j, index (D' j) + dim S - codim P`. -/
theorem index_of_apply_eq_piMap_prodMap_piMap_add [CompleteSpace K] [Fintype ι] [Fintype κ]
    [FiniteDimensional K S] (hP : IsClosed (P : Set ((∀ i, X i) × (∀ j, Y j) × S))) [P.CoFG]
    (hD : ∀ i, (D i).IsFredholm) (hD' : ∀ j, (D' j).IsFredholm)
    (hR : R.toLinearMap.HasFiniteRange)
    (hL : ∀ x, L x = ((fun i ↦ D i ((x : (∀ i, X i) × (∀ j, Y j) × S).1 i)),
      fun j ↦ D' j ((x : (∀ i, X i) × (∀ j, Y j) × S).2.1 j)) + R x) :
    L.index = ∑ i, (D i).index + ∑ j, (D' j).index + Module.finrank K S -
      Module.finrank K (((∀ i, X i) × (∀ j, Y j) × S) ⧸ P) := by
  have hA := (IsFredholm.piMap hD).prodMap (IsFredholm.piMap hD')
  have hB : ((ContinuousLinearMap.id K (∀ i, X i)).prodMap (fst K (∀ j, Y j) S)).IsFredholm :=
    IsFredholm.id.prodMap isFredholm_fst
  have hι := Submodule.isFredholm_subtypeL hP
  rw [eq_prodMap_comp_subtypeL_add_of_apply_eq hL,
    index_add_of_hasFiniteRange (hA.comp (hB.comp hι)) hR, index_comp hA (hB.comp hι),
    index_comp hB hι, (IsFredholm.piMap hD).index_prodMap (IsFredholm.piMap hD'),
    IsFredholm.index_piMap hD, IsFredholm.index_piMap hD',
    IsFredholm.id.index_prodMap isFredholm_fst, index_id, index_fst, Submodule.index_subtypeL]
  ring

end ProdPiMap

end ContinuousLinearMap
