/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.AlgebraicTopology.Cellular.Map
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.AlgebraicTopology.Cellular.LocalDegree
import TauCeti.AlgebraicTopology.Cellular.Permutation

/-!
# From absolute to relative cellular chains along a subcomplex

Let `(C, D)` be a relative CW complex and `E` a subcomplex of it. Tau Ceti makes `C` a CW complex
relative to `E` (`Topology.RelCWComplex.Subcomplex.relCWComplex`), whose `n`-cells are the
`n`-cells of `C` outside `E`, with the characteristic maps of `C`. This file compares the cellular
chains of `(C, D)` with those of `(C, E)`.

The identity of `C` is cellular from the first structure to the second: each skeleton of `C`
relative to `D` lies in the skeleton of the same index relative to `E`. On cellular chains with
coefficients in a ring `R`, the induced map sends the basis vector of a cell outside `E` to the
basis vector of the same cell in the relative structure, and the basis vector of a cell of `E` to
zero. In coordinates, the coordinate of the image at a relative cell is the coordinate at the same
cell of `C`. Hence the chain map is surjective in each degree, an epimorphism of chain complexes,
and its kernel in degree `n` is spanned by the basis vectors of the `n`-cells of `E`. This is the
cellular form of the quotient map from the chains of `X` onto the chains of the pair `(X, A)`
(Hatcher, Section 2.2). As a consequence, the incidence coefficients of the relative structure
between two cells outside `E` are those of `C`.

The formula on the basis follows from Tau Ceti's `TauCeti.cellularChainGroupMap_cellularChainBasis`
(for a cell outside `E`, whose characteristic map is the same in both structures) and
`TauCeti.cellularChainGroupMap_cellularChainBasis_eq_zero` (for a cell of `E`, whose open cell
lies in `E`, hence in every relative skeleton).

## Main results

* `Topology.RelCWComplex.Subcomplex.isCellular_id_relCWComplex`: the identity of `C` is cellular
  from `(C, D)` to `(C, E)`.
* `Topology.RelCWComplex.Subcomplex.cellularChainGroupMap_cellularChainBasis_of_notMem` and
  `Topology.RelCWComplex.Subcomplex.cellularChainGroupMap_cellularChainBasis_of_mem`: the induced
  map on cellular chains on the basis vectors.
* `Topology.RelCWComplex.Subcomplex.cellularChainBasis_repr_cellularChainGroupMap`: the same in
  coordinates.
* `Topology.RelCWComplex.Subcomplex.surjective_cellularChainGroupMap`: the map is surjective in
  each degree, and `Topology.RelCWComplex.Subcomplex.epi_cellularChainComplexMap`: the chain map
  is an epimorphism.
* `Topology.RelCWComplex.Subcomplex.ker_cellularChainGroupMap`: its kernel in each degree is
  spanned by the basis vectors of the cells of `E`.
* `Topology.RelCWComplex.Subcomplex.cellularIncidence_relCWComplex`: the incidence coefficients
  of `(C, E)` are those of `C`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, cellular homology
  of a CW pair.
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe w

namespace Topology.RelCWComplex.Subcomplex

variable {X : Type w} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  (E : Subcomplex C)

/-- Each skeleton of `C` relative to `D` lies in the skeleton of the same index of `C` relative to
a subcomplex `E`. -/
theorem skeletonLT_subset_skeletonLT_relCWComplex (n : ℕ∞) :
    (skeletonLT C n : Set X) ⊆ @skeletonLT X _ _ C E E.relCWComplex n := by
  intro x hx
  rw [SetLike.mem_coe, mem_skeletonLT_iff] at hx
  rw [SetLike.mem_coe, @mem_skeletonLT_iff X _ C E _ E.relCWComplex]
  obtain hxD | ⟨m, hm, j, hxj⟩ := hx
  · exact Or.inl (E.base_subset hxD)
  · by_cases hj : j ∈ E.I m
    · exact Or.inl (E.openCell_subset_of_mem hj hxj)
    · refine Or.inr ⟨m, hm, (E.relCWComplexCellEquiv m).symm ⟨j, hj⟩, ?_⟩
      rwa [openCell_relCWComplex, Equiv.apply_symm_apply]

/-- The identity of `C` is cellular from the CW structure relative to `D` to the CW structure
relative to a subcomplex `E`. -/
theorem isCellular_id_relCWComplex :
    @IsCellular X X _ _ _ _ D E C _ C E.relCWComplex (𝟙 (TopCat.of C)) :=
  fun n _ hx ↦ skeletonLT_subset_skeletonLT_relCWComplex E n hx

variable (R : Type w) [Ring R]

/-- The map from the cellular chains of `C` relative to `D` to those relative to a subcomplex
`E`, induced by the identity, sends the basis vector of an `n`-cell outside `E` to the basis
vector of the same cell in the structure relative to `E`. -/
theorem cellularChainGroupMap_cellularChainBasis_of_notMem {n : ℕ} {i : cell C n}
    (hi : i ∉ E.I n) :
    @cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _ E.isCellular_id_relCWComplex
        _ _ _ _ (ModuleCat.of R R) n (cellularChainBasis C R n i) =
      @cellularChainBasis X _ _ E C E.relCWComplex R _ n
        ((E.relCWComplexCellEquiv n).symm ⟨i, hi⟩) :=
  @cellularChainGroupMap_cellularChainBasis X X _ _ _ _ D E C _ C E.relCWComplex _
    E.isCellular_id_relCWComplex R _ n i _ fun _ _ _ ↦ by simp

/-- The map from the cellular chains of `C` relative to `D` to those relative to a subcomplex
`E`, induced by the identity, sends the basis vector of an `n`-cell of `E` to zero. -/
theorem cellularChainGroupMap_cellularChainBasis_of_mem {n : ℕ} {i : cell C n}
    (hi : i ∈ E.I n) :
    @cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _ E.isCellular_id_relCWComplex
        _ _ _ _ (ModuleCat.of R R) n (cellularChainBasis C R n i) = 0 :=
  @cellularChainGroupMap_cellularChainBasis_eq_zero X _ _ D C _ X _ _ E C E.relCWComplex R _ _
    E.isCellular_id_relCWComplex n i fun _ hz ↦
      @base_subset X _ C E E.relCWComplex (@skeletonLT X _ _ C E E.relCWComplex n) _
        (E.openCell_subset_of_mem hi hz)

/-- In coordinates, the map from the cellular chains of `C` relative to `D` to those relative to a
subcomplex `E`, induced by the identity, keeps the coordinate of each cell outside `E`. -/
theorem cellularChainBasis_repr_cellularChainGroupMap {n : ℕ}
    (x : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R))
    (i : @cell X _ C E E.relCWComplex n) :
    (@cellularChainBasis X _ _ E C E.relCWComplex R _ n).repr
        (@cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
          E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R) n x) i =
      (cellularChainBasis C R n).repr x (E.relCWComplexCellEquiv n i) := by
  refine LinearMap.congr_fun ((cellularChainBasis C R n).ext
    (f₁ := FunLike.evalLinearMap R (@cell X _ C E E.relCWComplex n →₀ R) i ∘ₗ
      (@cellularChainBasis X _ _ E C E.relCWComplex R _ n).repr.toLinearMap ∘ₗ
      (@cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
        E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R) n).hom)
    (f₂ := FunLike.evalLinearMap R (cell C n →₀ R) (E.relCWComplexCellEquiv n i : cell C n) ∘ₗ
      (cellularChainBasis C R n).repr.toLinearMap) fun k ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply]
  by_cases hk : k ∈ E.I n
  · have hik : k ≠ (E.relCWComplexCellEquiv n i : cell C n) := fun h ↦
      (E.relCWComplexCellEquiv n i).property (h ▸ hk)
    rw [cellularChainGroupMap_cellularChainBasis_of_mem E R hk, map_zero,
      Module.Basis.repr_self]
    simp [hik]
  · rw [cellularChainGroupMap_cellularChainBasis_of_notMem E R hk, Module.Basis.repr_self,
      Module.Basis.repr_self]
    classical
    simp only [Finsupp.single_apply, Equiv.eq_symm_apply, Subtype.ext_iff]

/-- The map from the cellular chains of `C` relative to `D` to those relative to a subcomplex
`E`, induced by the identity, is surjective in each degree. -/
theorem surjective_cellularChainGroupMap (n : ℕ) :
    Function.Surjective (@cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
      E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R) n).hom := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← (@cellularChainBasis X _ _ E C E.relCWComplex R _ n).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine ⟨cellularChainBasis C R n (E.relCWComplexCellEquiv n i), ?_⟩
  rw [cellularChainGroupMap_cellularChainBasis_of_notMem E R (E.relCWComplexCellEquiv n i).property]
  simp

/-- The chain map from the cellular chains of `C` relative to `D` to those relative to a
subcomplex `E`, induced by the identity, is an epimorphism. -/
theorem epi_cellularChainComplexMap :
    Epi (@cellularChainComplexMap X X _ _ _ _ D E C _ C E.relCWComplex _
      E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R)) := by
  refine HomologicalComplex.epi_of_epi_f _ fun n ↦ ?_
  have : Epi (@cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
      E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R) n) :=
    (ModuleCat.epi_iff_surjective _).2 (E.surjective_cellularChainGroupMap R n)
  rw [cellularChainComplexMap_f]
  infer_instance

/-- The kernel in degree `n` of the map from the cellular chains of `C` relative to `D` to those
relative to a subcomplex `E`, induced by the identity, is spanned by the basis vectors of the
`n`-cells of `E`. -/
theorem ker_cellularChainGroupMap (n : ℕ) :
    LinearMap.ker (@cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
        E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R) n).hom =
      Submodule.span R (cellularChainBasis C R n '' E.I n) := by
  ext x
  rw [LinearMap.mem_ker, (cellularChainBasis C R n).mem_span_image,
    ← LinearEquiv.map_eq_zero_iff (@cellularChainBasis X _ _ E C E.relCWComplex R _ n).repr,
    Finsupp.ext_iff]
  simp only [cellularChainBasis_repr_cellularChainGroupMap, FunLike.coe_zero, Pi.zero_apply]
  refine ⟨fun h k hk ↦ by_contra fun hkE ↦ Finsupp.mem_support_iff.1 hk ?_, fun h i ↦ by_contra
    fun hi ↦ (E.relCWComplexCellEquiv n i).property (h (Finsupp.mem_support_iff.2 hi))⟩
  simpa using h ((E.relCWComplexCellEquiv n).symm ⟨k, hkE⟩)

/-- The incidence coefficients of the CW structure on `C` relative to a subcomplex `E` between two
cells outside `E` are their incidence coefficients in `C`. -/
theorem cellularIncidence_relCWComplex {n : ℕ} (i : @cell X _ C E E.relCWComplex n)
    (j : @cell X _ C E E.relCWComplex (n + 1)) :
    @cellularIncidence X _ _ E C E.relCWComplex R _ n i j =
      cellularIncidence C R n (E.relCWComplexCellEquiv n i)
        (E.relCWComplexCellEquiv (n + 1) j) := by
  have hj : (E.relCWComplexCellEquiv (n + 1)).symm
      ⟨E.relCWComplexCellEquiv (n + 1) j, (E.relCWComplexCellEquiv (n + 1) j).property⟩ = j := by
    simp
  rw [cellularIncidence_def, cellularIncidence_def,
    ← cellularChainBasis_repr_cellularChainGroupMap, ← ModuleCat.comp_apply,
    ← cellularChainGroupMap_comp_cellularDifferential, ModuleCat.comp_apply,
    cellularChainGroupMap_cellularChainBasis_of_notMem E R
      (E.relCWComplexCellEquiv (n + 1) j).property,
    hj]

end Topology.RelCWComplex.Subcomplex
