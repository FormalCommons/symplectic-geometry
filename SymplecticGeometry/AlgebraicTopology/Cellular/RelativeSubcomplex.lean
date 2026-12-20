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
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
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
cell of `C`. Hence the map is surjective in each degree, and its kernel in degree `n` is spanned
by the basis vectors of the `n`-cells of `E`. This is the
cellular form of the quotient map from the chains of `X` onto the chains of the pair `(X, A)`
(Hatcher, Section 2.2). As a consequence, the incidence coefficients of the relative structure
between two cells outside `E` are those of `C`.

With coefficients `R` in an abelian category with coproducts, the inclusion `E ⟶ C` followed by
this map is zero on cellular chains: the composite map of skeletal pairs carries the skeleta of
`E` into `E`, which lies in every skeleton relative to `E`, so it factors through the subspace of
the target pair (`TopPair.singularHomologyMap_eq_zero_of_fac`). When coproducts indexed by the
cells are exact, read through `TauCeti.cellularChainGroupIso` the map sends the summand of a cell
outside `E` to the summand of the same cell (Tau Ceti's
`TauCeti.ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap`) and kills the summand of a cell
of `E`. Together with the description of the inclusion as the inclusion of the summands of the
cells of `E` (`SymplecticGeometry.AlgebraicTopology.Cellular.Subcomplex`), this splits the
sequence of cellular chain groups in each degree, so that the map induced by the identity is a
split epimorphism in each degree and an epimorphism of chain complexes, and gives a short exact
sequence
`0 ⟶ C(E, D) ⟶ C(C, D) ⟶ C(C, E) ⟶ 0` of cellular chain complexes: the cellular form of the
short exact sequence of singular chains of the triple `(C, E, D)` (Hatcher, Section 2.1), which
Tau Ceti proves short exact with coefficients in any abelian category with coproducts
(`TauCeti.TopTriple.shortExact_singularChainComplexShortComplex`). The short complex is built
from its zero composite as Tau Ceti builds
`TauCeti.TopTriple.singularChainComplexShortComplex` from
`TauCeti.TopTriple.singularChainComplexMap_innerToTotal_comp_totalToOuter`. With coefficients
`ModuleCat.of R R` over a ring `R`, Mathlib's instances that coproducts of modules are exact give
the case of a ring, as the `example` at the end of the file checks.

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
  each degree.
* `Topology.RelCWComplex.Subcomplex.ker_cellularChainGroupMap`: its kernel in each degree is
  spanned by the basis vectors of the cells of `E`.
* `Topology.RelCWComplex.Subcomplex.cellularIncidence_relCWComplex`: the incidence coefficients
  of `(C, E)` are those of `C`.
* `Topology.RelCWComplex.Subcomplex.cellularChainGroupMap_inclusion_comp_cellularChainGroupMap`:
  with coefficients in an abelian category, the maps on cellular chain groups induced by the
  inclusion and by the identity compose to zero.
* `ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap_of_notMem` and
  `ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap_of_mem`, in the same namespace: the
  map induced by the identity on the coproduct summands of the cells.
* `Topology.RelCWComplex.Subcomplex.cellularChainGroupSection` and
  `Topology.RelCWComplex.Subcomplex.cellularChainGroupSection_comp_cellularChainGroupMap`: a
  section of the map induced by the identity on each cellular chain group, which needs exact
  coproducts only over the cells of `C` and of the structure relative to `E`;
  `ι_cellularChainGroupIso_inv_comp_cellularChainGroupSection`, in the same namespace: the
  section on the coproduct summands of the cells.
* `Topology.RelCWComplex.Subcomplex.cellularChainGroupSplitting`: a splitting of the short
  complex of cellular chain groups of `(E, D)`, `(C, D)` and `(C, E)` in each degree.
* `Topology.RelCWComplex.Subcomplex.isSplitEpi_cellularChainGroupMap`: the map induced by the
  identity is a split epimorphism on each cellular chain group;
  `Topology.RelCWComplex.Subcomplex.epi_cellularChainComplexMap_f` and
  `Topology.RelCWComplex.Subcomplex.epi_cellularChainComplexMap`: its chain map is an
  epimorphism in each degree, and as a chain map.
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

open CategoryTheory Limits TauCeti

universe w v u

namespace Topology.RelCWComplex.Subcomplex

variable {X : Type w} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  (E : Subcomplex C)

section Ring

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

end Ring

section Abelian

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- On the `n`-th cellular chain groups with coefficients `R` in an abelian category, the map
induced by the inclusion of a subcomplex `E` into `C`, followed by the map from the chains of `C`
relative to `D` to those relative to `E` induced by the identity, is zero: the composite of the two
maps of skeletal pairs carries the `n`-skeleton of `E` into `E`, which lies in every skeleton of
`C` relative to `E`. -/
@[reassoc (attr := simp)]
theorem cellularChainGroupMap_inclusion_comp_cellularChainGroupMap (n : ℕ) :
    cellularChainGroupMap (E : Set X) C E.isCellular_inclusion R n ≫
        @cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
          E.isCellular_id_relCWComplex _ _ _ _ R n = 0 := by
  rw [← cellularChainGroupMap_comp, cellularChainGroupMap_def]
  refine TopPair.singularHomologyMap_eq_zero_of_fac _ R
    (TopCat.ofHom (Y := @skeletonObj X _ (E : Set X) C E.relCWComplex _ n)
      ⟨fun x ↦ ⟨x.val, @base_subset X _ C E E.relCWComplex
        (@skeletonLT X _ _ C E E.relCWComplex n) _
        ((skeletonLT (E : Set X) (n + 1 : ℕ)).subset_complex x.property)⟩, by fun_prop⟩) ?_ n
  rw [skeletonPairMap_fst]
  ext x
  -- The two sides send `x` to the same point of `C`; this holds by unfolding the inclusion
  -- `E ⟶ C` and the pair `skeletonPair C n`, which have no lemma stating their values.
  refine Eq.trans ?_ (@skeletonMap_apply X X _ _ _ _ D E E _ C E.relCWComplex _ _ (n + 1) x).symm
  rfl

/-- With coefficients `R` in an abelian category, and up to `TauCeti.cellularChainGroupIso` on both
sides, the map from the cellular chains of `C` relative to `D` to those relative to a subcomplex
`E`, induced by the identity, sends the summand of an `n`-cell outside `E` to the summand of the
same cell in the structure relative to `E`. -/
@[reassoc]
theorem ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap_of_notMem {n : ℕ}
    [HasExactColimitsOfShape (Discrete (cell C n)) A]
    [HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A]
    {i : cell C n} (hi : i ∉ E.I n) :
    Sigma.ι (fun _ : cell C n ↦ R) i ≫ (cellularChainGroupIso C R n).inv ≫
        @cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
          E.isCellular_id_relCWComplex _ _ _ _ R n =
      Sigma.ι (fun _ : @cell X _ C E E.relCWComplex n ↦ R)
          ((E.relCWComplexCellEquiv n).symm ⟨i, hi⟩) ≫
        (@cellularChainGroupIso X _ _ E C E.relCWComplex _ _ _ _ R n _).inv :=
  -- The characteristic map of a cell outside `E` is the same in both structures.
  @ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
    E.isCellular_id_relCWComplex _ _ _ _ R n _ _ i _ fun _ _ _ ↦ by simp

/-- With coefficients `R` in an abelian category, and up to `TauCeti.cellularChainGroupIso`, the
map from the cellular chains of `C` relative to `D` to those relative to a subcomplex `E`, induced
by the identity, is zero on the summand of an `n`-cell of `E`. -/
@[reassoc]
theorem ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap_of_mem {n : ℕ}
    [HasExactColimitsOfShape (Discrete (cell C n)) A]
    [HasExactColimitsOfShape (Discrete (cell (E : Set X) n)) A]
    {i : cell C n} (hi : i ∈ E.I n) :
    Sigma.ι (fun _ : cell C n ↦ R) i ≫ (cellularChainGroupIso C R n).inv ≫
        @cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
          E.isCellular_id_relCWComplex _ _ _ _ R n = 0 := by
  -- The summand of `i` is the image of the summand of the same cell of `E` under the inclusion.
  have h := Sigma.ι (fun _ : cell (E : Set X) n ↦ R) ⟨i, hi⟩ ≫=
    E.cellularChainGroupIso_inv_comp_cellularChainGroupMap_inclusion_assoc R n
      (@cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
          E.isCellular_id_relCWComplex _ _ _ _ R n)
  rw [cellularChainGroupMap_inclusion_comp_cellularChainGroupMap, comp_zero, comp_zero,
    Sigma.ι_comp_map'_assoc, Category.id_comp] at h
  exact h.symm

/-- With coefficients `R` in an abelian category, a section of the map from the `n`-th cellular
chain group of `C` relative to `D` to that relative to a subcomplex `E`, induced by the identity.
Read through `TauCeti.cellularChainGroupIso` on both sides, it sends the summand of a cell of the
structure relative to `E` to the summand of the same cell of `C`. -/
def cellularChainGroupSection (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C n)) A]
    [HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A] :
    @cellularChainGroup X _ _ E C E.relCWComplex _ _ _ _ R n ⟶ cellularChainGroup C R n :=
  (@cellularChainGroupIso X _ _ E C E.relCWComplex _ _ _ _ R n _).hom ≫
    Sigma.desc (fun i ↦ Sigma.ι (fun _ : cell C n ↦ R) (E.relCWComplexCellEquiv n i)) ≫
    (cellularChainGroupIso C R n).inv

/-- Read through `TauCeti.cellularChainGroupIso` on both sides,
`Topology.RelCWComplex.Subcomplex.cellularChainGroupSection` sends the summand of an `n`-cell of
the structure relative to `E` to the summand of the same cell of `C`. -/
@[reassoc (attr := simp)]
theorem ι_cellularChainGroupIso_inv_comp_cellularChainGroupSection {n : ℕ}
    [HasExactColimitsOfShape (Discrete (cell C n)) A]
    [HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A]
    (i : @cell X _ C E E.relCWComplex n) :
    Sigma.ι (fun _ : @cell X _ C E E.relCWComplex n ↦ R) i ≫
        (@cellularChainGroupIso X _ _ E C E.relCWComplex _ _ _ _ R n _).inv ≫
        E.cellularChainGroupSection R n =
      Sigma.ι (fun _ : cell C n ↦ R) (E.relCWComplexCellEquiv n i) ≫
        (cellularChainGroupIso C R n).inv := by
  simp [cellularChainGroupSection]

/-- `Topology.RelCWComplex.Subcomplex.cellularChainGroupSection` is a section of the map from the
`n`-th cellular chain group of `C` relative to `D` to that relative to a subcomplex `E`, induced by
the identity. -/
@[reassoc (attr := simp)]
theorem cellularChainGroupSection_comp_cellularChainGroupMap (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C n)) A]
    [HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A] :
    E.cellularChainGroupSection R n ≫
        @cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
          E.isCellular_id_relCWComplex _ _ _ _ R n = 𝟙 _ := by
  rw [← cancel_epi (@cellularChainGroupIso X _ _ E C E.relCWComplex _ _ _ _ R n _).inv]
  refine Sigma.hom_ext _ _ fun i ↦ ?_
  rw [ι_cellularChainGroupIso_inv_comp_cellularChainGroupSection_assoc,
    ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap_of_notMem E R
    (E.relCWComplexCellEquiv n i).property]
  simp

open scoped Classical in
/-- With coefficients `R` in an abelian category, the short complex of `n`-th cellular chain groups
`C(E, D) ⟶ C(C, D) ⟶ C(C, E)` of a subcomplex `E` of `C` is split. Read through
`TauCeti.cellularChainGroupIso`, the retraction keeps the summands of the cells of `E` and kills
the others, and the section sends the summand of a cell outside `E` to the summand of the same
cell of `C`. -/
def cellularChainGroupSplitting (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell (E : Set X) n)) A]
    [HasExactColimitsOfShape (Discrete (cell C n)) A]
    [HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A] :
    (ShortComplex.mk _ _
      (E.cellularChainGroupMap_inclusion_comp_cellularChainGroupMap R n)).Splitting where
  r := (cellularChainGroupIso C R n).hom ≫
    Sigma.desc (fun i ↦ if hi : i ∈ E.I n then
      Sigma.ι (fun _ : cell (E : Set X) n ↦ R) ⟨i, hi⟩ else 0) ≫
    (cellularChainGroupIso (E : Set X) R n).inv
  s := E.cellularChainGroupSection R n
  f_r := by
    rw [← cancel_epi (cellularChainGroupIso (E : Set X) R n).inv]
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    simp [E.cellularChainGroupIso_inv_comp_cellularChainGroupMap_inclusion_assoc]
  s_g := E.cellularChainGroupSection_comp_cellularChainGroupMap R n
  id := by
    rw [← cancel_epi (cellularChainGroupIso C R n).inv]
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    by_cases hi : i ∈ E.I n
    · simp only [Category.assoc, Preadditive.comp_add, Iso.inv_hom_id_assoc,
        Sigma.ι_comp_desc_assoc, dite_eq_left hi, zero_comp, add_zero,
        ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap_of_mem_assoc E R hi]
      rw [E.cellularChainGroupIso_inv_comp_cellularChainGroupMap_inclusion R n,
        Sigma.ι_comp_map'_assoc, Category.id_comp, Category.comp_id]
    · simp [hi, Preadditive.comp_add,
        ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap_of_notMem_assoc E R hi]

/-- In each degree `n`, the cellular chain groups with coefficients `R` in an abelian category of
a subcomplex `E` relative to `D`, of `C` relative to `D` and of `C` relative to `E` form a short
exact sequence, whose maps are induced by the inclusion of `E` into `C` and by the identity of
`C`. -/
theorem shortExact_cellularChainGroupMap (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell (E : Set X) n)) A]
    [HasExactColimitsOfShape (Discrete (cell C n)) A]
    [HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A] :
    (ShortComplex.mk _ _ (E.cellularChainGroupMap_inclusion_comp_cellularChainGroupMap R n)
      ).ShortExact :=
  (E.cellularChainGroupSplitting R n).shortExact

/-- With coefficients `R` in an abelian category in which coproducts indexed by the `n`-cells of
`C` and by those of the structure relative to `E` are exact, the map from the `n`-th cellular chain
group of `C` relative to `D` to that relative to a subcomplex `E`, induced by the identity, is a
split epimorphism. -/
theorem isSplitEpi_cellularChainGroupMap (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C n)) A]
    [HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A] :
    IsSplitEpi (@cellularChainGroupMap X X _ _ _ _ D E C _ C E.relCWComplex _
      E.isCellular_id_relCWComplex _ _ _ _ R n) :=
  ⟨⟨E.cellularChainGroupSection R n, E.cellularChainGroupSection_comp_cellularChainGroupMap R n⟩⟩

/-- In each degree `n`, the chain map from the cellular chains of `C` relative to `D` to those
relative to a subcomplex `E`, induced by the identity, is an epimorphism, with coefficients `R`
in an abelian category in which coproducts indexed by the `n`-cells of `C` and by those of the
structure relative to `E` are exact. -/
theorem epi_cellularChainComplexMap_f (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C n)) A]
    [HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A] :
    Epi ((@cellularChainComplexMap X X _ _ _ _ D E C _ C E.relCWComplex _
      E.isCellular_id_relCWComplex _ _ _ _ R).f n) := by
  have := E.isSplitEpi_cellularChainGroupMap R n
  rw [cellularChainComplexMap_f]
  infer_instance

/-- On cellular chain complexes with coefficients `R` in an abelian category, the map induced by
the inclusion of a subcomplex `E` into `C`, followed by the map from the chains of `C` relative to
`D` to those relative to `E` induced by the identity, is zero. -/
@[reassoc (attr := simp)]
theorem cellularChainComplexMap_inclusion_comp_cellularChainComplexMap :
    cellularChainComplexMap (E : Set X) C E.isCellular_inclusion R ≫
        @cellularChainComplexMap X X _ _ _ _ D E C _ C E.relCWComplex _
          E.isCellular_id_relCWComplex _ _ _ _ R = 0 := by
  ext n : 1
  simp [cellularChainComplexMap_f]

/-- The short complex `C(E, D) ⟶ C(C, D) ⟶ C(C, E)` of cellular chain complexes with
coefficients `R` in an abelian category, for a subcomplex `E` of `C`: its first map is induced by
the inclusion of `E` into `C`, and its second by the identity of `C`, from the structure relative
to `D` to the structure relative to `E`. -/
abbrev cellularChainComplexShortComplex : ShortComplex (ChainComplex A ℕ) :=
  ShortComplex.mk _ _ (E.cellularChainComplexMap_inclusion_comp_cellularChainComplexMap R)

/-- The short complex `C(E, D) ⟶ C(C, D) ⟶ C(C, E)` of cellular chain complexes of a subcomplex
`E` of `C`, with coefficients `R` in an abelian category in which coproducts indexed by the cells
are exact, is short exact. -/
theorem shortExact_cellularChainComplexShortComplex
    [∀ n, HasExactColimitsOfShape (Discrete (cell (E : Set X) n)) A]
    [∀ n, HasExactColimitsOfShape (Discrete (cell C n)) A]
    [∀ n, HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A] :
    (cellularChainComplexShortComplex E R).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (eqToIso (cellularChainComplex_X ..).symm)
        (eqToIso (cellularChainComplex_X ..).symm)
        (eqToIso (@cellularChainComplex_X _ _ _ _ C E.relCWComplex _ _ _ _ _ n).symm)
        (by simp [cellularChainComplexMap_f])
        (by simp [cellularChainComplexMap_f]))
      (E.shortExact_cellularChainGroupMap R n)

/-- The chain map from the cellular chains of `C` relative to `D` to those relative to a
subcomplex `E`, induced by the identity, is an epimorphism, with coefficients `R` in an abelian
category in which coproducts indexed by the cells of `C` and by those of the structure relative to
`E` are exact. -/
theorem epi_cellularChainComplexMap
    [∀ n, HasExactColimitsOfShape (Discrete (cell C n)) A]
    [∀ n, HasExactColimitsOfShape (Discrete (@cell X _ C E E.relCWComplex n)) A] :
    Epi (@cellularChainComplexMap X X _ _ _ _ D E C _ C E.relCWComplex _
      E.isCellular_id_relCWComplex _ _ _ _ R) :=
  HomologicalComplex.epi_of_epi_f _ fun n ↦ E.epi_cellularChainComplexMap_f R n

end Abelian

/-- The case of a ring: with coefficients `ModuleCat.of R R`, Mathlib's instances that
coproducts of modules are exact make the short complex of cellular chain complexes of a
subcomplex short exact. -/
example (R : Type w) [Ring R] :
    (cellularChainComplexShortComplex E (ModuleCat.of R R)).ShortExact :=
  E.shortExact_cellularChainComplexShortComplex _

end Topology.RelCWComplex.Subcomplex
