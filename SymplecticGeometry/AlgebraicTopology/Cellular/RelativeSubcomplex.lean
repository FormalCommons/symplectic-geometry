/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.AlgebraicTopology.Cellular.Map
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import SymplecticGeometry.AlgebraicTopology.Cellular.Subcomplex
public import SymplecticGeometry.Topology.CWComplex.Subcomplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.AlgebraicTopology.Cellular.LocalDegree
import TauCeti.AlgebraicTopology.Cellular.Permutation

/-!
# From absolute to relative cellular chains along a subcomplex

Let `(C, D)` be a relative CW complex and `E` a subcomplex of it. Tau Ceti makes `C` a CW complex
relative to `E` (`Topology.RelCWComplex.Subcomplex.relCWComplex`), whose `n`-cells are the
`n`-cells of `C` outside `E`, with the characteristic maps of `C`. This file compares the cellular
chains of `(C, D)` with those of `(C, E)`.

The identity of `C` is cellular from the first structure to the second
(`Topology.RelCWComplex.Subcomplex.isCellular_id_relCWComplex`, in
`SymplecticGeometry.Topology.CWComplex.Subcomplex`). On cellular chains with
coefficients in a ring `R`, the induced map sends the basis vector of a cell outside `E` to the
basis vector of the same cell in the relative structure, and the basis vector of a cell of `E` to
zero. In coordinates, the coordinate of the image at a relative cell is the coordinate at the same
cell of `C`. Hence the chain map is surjective in each degree, an epimorphism of chain complexes,
and its kernel in degree `n` is spanned by the basis vectors of the `n`-cells of `E`. This is the
cellular form of the quotient map from the chains of `X` onto the chains of the pair `(X, A)`
(Hatcher, Section 2.2). As a consequence, the incidence coefficients of the relative structure
between two cells outside `E` are those of `C`.

Together with the inclusion `E ⟶ C`, whose map on cellular chains is injective in each degree
with image spanned by the basis vectors of the cells of `E`
(`SymplecticGeometry.AlgebraicTopology.Cellular.Subcomplex`), this gives a short exact sequence
`0 ⟶ C(E, D) ⟶ C(C, D) ⟶ C(C, E) ⟶ 0` of cellular chain complexes: the cellular form of the
short exact sequence of singular chains of the triple `(C, E, D)` (Hatcher, Section 2.1). The
short complex is built from its zero composite as Tau Ceti builds
`TauCeti.TopTriple.singularChainComplexShortComplex` from
`TauCeti.TopTriple.singularChainComplexMap_innerToTotal_comp_totalToOuter`.

The formula on the basis follows from Tau Ceti's `TauCeti.cellularChainGroupMap_cellularChainBasis`
(for a cell outside `E`, whose characteristic map is the same in both structures) and
`TauCeti.cellularChainGroupMap_cellularChainBasis_eq_zero` (for a cell of `E`, whose open cell
lies in `E`, hence in every relative skeleton).

## Main results

* `Topology.RelCWComplex.Subcomplex.cellularChainGroupMap_cellularChainBasis_of_notMem` and
  `Topology.RelCWComplex.Subcomplex.cellularChainGroupMap_cellularChainBasis_of_mem`: the induced
  map on cellular chains on the basis vectors.
* `Topology.RelCWComplex.Subcomplex.cellularChainBasis_repr_cellularChainGroupMap`: the same in
  coordinates.
* `Topology.RelCWComplex.Subcomplex.surjective_cellularChainGroupMap`: the map is surjective in
  each degree; `Topology.RelCWComplex.Subcomplex.epi_cellularChainComplexMap_f` and
  `Topology.RelCWComplex.Subcomplex.epi_cellularChainComplexMap`: the chain map is an
  epimorphism in each degree, and so as a chain map.
* `Topology.RelCWComplex.Subcomplex.ker_cellularChainGroupMap`: its kernel in each degree is
  spanned by the basis vectors of the cells of `E`.
* `Topology.RelCWComplex.Subcomplex.cellularIncidence_relCWComplex`: the incidence coefficients
  of `(C, E)` are those of `C`.
* `Topology.RelCWComplex.Subcomplex.shortExact_cellularChainGroupMap`: in each degree, the
  cellular chain groups of `(E, D)`, `(C, D)` and `(C, E)` form a short exact sequence.
* `Topology.RelCWComplex.Subcomplex.cellularChainComplexMap_inclusion_comp_cellularChainComplexMap`:
  the maps of cellular chain complexes induced by the inclusion and by the identity compose to
  zero.
* `Topology.RelCWComplex.Subcomplex.cellularChainComplexShortComplex` and
  `Topology.RelCWComplex.Subcomplex.shortExact_cellularChainComplexShortComplex`: the short
  complex `C(E, D) ⟶ C(C, D) ⟶ C(C, E)` of cellular chain complexes, and its short exactness.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, cellular homology
  of a CW pair, and Section 2.1, the short exact sequence of chains of a triple.
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe w

namespace Topology.RelCWComplex.Subcomplex

variable {X : Type w} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  (E : Subcomplex C)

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
@[simp]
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

/-- In each degree `n`, the chain map from the cellular chains of `C` relative to `D` to those
relative to a subcomplex `E`, induced by the identity, is an epimorphism. -/
theorem epi_cellularChainComplexMap_f (n : ℕ) :
    Epi ((@cellularChainComplexMap X X _ _ _ _ D E C _ C E.relCWComplex _
      E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R)).f n) := by
  have : Epi (@cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
      E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R) n) :=
    (ModuleCat.epi_iff_surjective _).2 (E.surjective_cellularChainGroupMap R n)
  rw [cellularChainComplexMap_f]
  infer_instance

/-- The chain map from the cellular chains of `C` relative to `D` to those relative to a
subcomplex `E`, induced by the identity, is an epimorphism. -/
theorem epi_cellularChainComplexMap :
    Epi (@cellularChainComplexMap X X _ _ _ _ D E C _ C E.relCWComplex _
      E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R)) :=
  HomologicalComplex.epi_of_epi_f _ (E.epi_cellularChainComplexMap_f R)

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
@[simp]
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

/-- On the `n`-th cellular chain groups with coefficients in a ring `R`, the map induced by the
inclusion of a subcomplex `E` into `C`, followed by the map from the chains of `C` relative to
`D` to those relative to `E` induced by the identity, is zero. -/
@[reassoc (attr := simp)]
theorem cellularChainGroupMap_inclusion_comp_cellularChainGroupMap (n : ℕ) :
    cellularChainGroupMap (E : Set X) C E.isCellular_inclusion (ModuleCat.of R R) n ≫
        @cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
          E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R) n = 0 :=
  ModuleCat.hom_ext <| (cellularChainBasis (E : Set X) R n).ext fun i ↦ by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply,
      cellularChainGroupMap_inclusion_cellularChainBasis,
      cellularChainGroupMap_cellularChainBasis_of_mem E R i.property, ModuleCat.hom_zero,
      LinearMap.zero_apply]

/-- In each degree `n`, the cellular chain groups with coefficients in a ring `R` of a subcomplex
`E` relative to `D`, of `C` relative to `D` and of `C` relative to `E` form a short exact
sequence, whose maps are induced by the inclusion of `E` into `C` and by the identity of `C`. -/
theorem shortExact_cellularChainGroupMap (n : ℕ) :
    (ShortComplex.mk _ _ (E.cellularChainGroupMap_inclusion_comp_cellularChainGroupMap R n)
      ).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_iff.2 <| by
      rw [ker_cellularChainGroupMap, range_cellularChainGroupMap_inclusion])
    (E.injective_cellularChainGroupMap_inclusion R n) (E.surjective_cellularChainGroupMap R n)

/-- On cellular chain complexes with coefficients in a ring `R`, the map induced by the inclusion
of a subcomplex `E` into `C`, followed by the map from the chains of `C` relative to `D` to those
relative to `E` induced by the identity, is zero. -/
@[reassoc (attr := simp)]
theorem cellularChainComplexMap_inclusion_comp_cellularChainComplexMap :
    cellularChainComplexMap (E : Set X) C E.isCellular_inclusion (ModuleCat.of R R) ≫
        @cellularChainComplexMap X X _ _ _ _ D E C _ C E.relCWComplex _
          E.isCellular_id_relCWComplex _ _ _ _ (ModuleCat.of R R) = 0 := by
  ext n : 1
  simp [cellularChainComplexMap_f]

/-- The short complex `C(E, D) ⟶ C(C, D) ⟶ C(C, E)` of cellular chain complexes with
coefficients in a ring `R`, for a subcomplex `E` of `C`: its first map is induced by the
inclusion of `E` into `C`, and its second by the identity of `C`, from the structure relative to
`D` to the structure relative to `E`. -/
abbrev cellularChainComplexShortComplex : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ) :=
  ShortComplex.mk _ _ (E.cellularChainComplexMap_inclusion_comp_cellularChainComplexMap R)

/-- The short complex `C(E, D) ⟶ C(C, D) ⟶ C(C, E)` of cellular chain complexes of a subcomplex
`E` of `C`, with coefficients in a ring, is short exact. -/
theorem shortExact_cellularChainComplexShortComplex :
    (cellularChainComplexShortComplex E R).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (eqToIso (cellularChainComplex_X ..).symm)
        (eqToIso (cellularChainComplex_X ..).symm)
        (eqToIso (@cellularChainComplex_X _ _ _ _ C E.relCWComplex _ _ _ _ _ n).symm)
        (by simp [cellularChainComplexMap_f])
        (by simp [cellularChainComplexMap_f]))
      (E.shortExact_cellularChainGroupMap R n)

end Topology.RelCWComplex.Subcomplex
