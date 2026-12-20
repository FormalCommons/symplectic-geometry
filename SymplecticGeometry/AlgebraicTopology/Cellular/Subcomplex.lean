/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.AlgebraicTopology.Cellular.Permutation
public import TauCeti.CategoryTheory.Limits.Shapes.Products
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
public import SymplecticGeometry.AlgebraicTopology.Cellular.Map

/-!
# Cellular chains of a subcomplex

Let `E` be a subcomplex of a relative CW complex `(C, D)`, with the CW structure relative to `D`
that Mathlib gives it (`Topology.RelCWComplex.Subcomplex.instRelCWComplex`): its cells are the
cells of `C` that lie in `E`, with the characteristic maps of `C`. This file shows that the
inclusion `E ⟶ C` is a cellular map. With coefficients `R` in an abelian category with coproducts,
read through `TauCeti.cellularChainGroupIso` its map on the `n`-th cellular chain group is the
inclusion of the summands of the cells of `E` into the coproduct over the cells of `C`. Such an
inclusion along an injective map of index sets is a split monomorphism (Tau Ceti's
`TauCeti.isSplitMono_sigmaMap'`), so the map on each cellular chain group is a split monomorphism
and the cellular chain map of the inclusion is a monomorphism of chain complexes. With
coefficients in a ring, the inclusion sends the basis vector of each cell of `E` to the basis
vector of the same cell of `C`, and so is injective in each degree, with image spanned by the
basis vectors of the cells of `E`.

A subcomplex `G` of `E` with the same points as a subcomplex `F` of `C` gives this set two CW
structures relative to `D`; the main example is Tau Ceti's `Topology.RelCWComplex.Subcomplex.ofLE`
for `F ≤ E`. Both structures have the cells of `C` that lie in the set, with the characteristic
maps of `C`, so the identity is cellular in both directions and induces an isomorphism of cellular
chain complexes.

## Main results

* `Topology.RelCWComplex.Subcomplex.isCellular_inclusion`: the inclusion of a subcomplex is
  cellular.
* `Topology.RelCWComplex.Subcomplex.cellularChainGroupMap_inclusion_cellularChainBasis`: with
  coefficients in a ring, the inclusion sends the cellular basis vector of a cell of `E` to that
  of the same cell of `C`.
* `Topology.RelCWComplex.Subcomplex.injective_cellularChainGroupMap_inclusion`: hence it is
  injective on each cellular chain group.
* `Topology.RelCWComplex.Subcomplex.range_cellularChainGroupMap_inclusion`: and its image is
  spanned by the basis vectors of the cells of `E`.
* `Topology.RelCWComplex.Subcomplex.cellularChainGroupIso_inv_comp_cellularChainGroupMap_inclusion`:
  with coefficients in an abelian category, the inclusion is the inclusion of a sub-coproduct.
* `Topology.RelCWComplex.Subcomplex.isSplitMono_cellularChainGroupMap_inclusion`: hence it is a
  split monomorphism on each cellular chain group,
* `Topology.RelCWComplex.Subcomplex.mono_cellularChainGroupMap_inclusion`: in particular a
  monomorphism,
* `Topology.RelCWComplex.Subcomplex.mono_cellularChainComplexMap_inclusion`: and its cellular
  chain map is a monomorphism.
* `Topology.RelCWComplex.Subcomplex.isCellular_inclusion_le_of_coe_eq` and
  `Topology.RelCWComplex.Subcomplex.isCellular_inclusion_ge_of_coe_eq`: for a subcomplex `G` of
  `E` and a subcomplex `F` of `C` with the same points, the identity is cellular from `G` to `F`
  and back.
* `Topology.RelCWComplex.Subcomplex.cellularChainComplexIsoOfCoeEq`: hence the cellular chain
  complexes of `G` and of `F` are isomorphic.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2, cellular maps and cellular chains.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

universe w v u

namespace Topology.RelCWComplex.Subcomplex

variable {X : Type w} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  (E : Subcomplex C)

/-- The inclusion of a subcomplex `E` into the relative CW complex `C` is cellular. -/
theorem isCellular_inclusion :
    IsCellular (E : Set X) C (TopCat.ofHom (ContinuousMap.inclusion E.subset_complex)) :=
  -- The characteristic maps of `E` are those of `C` by definition (as in Mathlib's
  -- `CWComplex.Subcomplex.map_def`), and the inclusion does not move points, so `rfl`.
  isCellular_of_map_eq _ _ (fun _ hx ↦ hx) fun _ i ↦ ⟨i.val, fun _ _ _ ↦ rfl⟩

/-- On cellular chains with coefficients in a ring `R`, the inclusion of a subcomplex `E` into
`C` sends the cellular basis vector of an `n`-cell of `E` to the cellular basis vector of the same
cell of `C`. -/
theorem cellularChainGroupMap_inclusion_cellularChainBasis (R : Type w) [Ring R] (n : ℕ)
    (i : E.I n) :
    cellularChainGroupMap (E : Set X) C E.isCellular_inclusion (ModuleCat.of R R) n
        (cellularChainBasis (E : Set X) R n i) =
      cellularChainBasis C R n (i : cell C n) :=
  -- As in `isCellular_inclusion`, the inclusion carries each characteristic map of `E` to the
  -- same characteristic map of `C` by definition.
  cellularChainGroupMap_cellularChainBasis _ _ _ R fun _ _ _ ↦ rfl

/-- On cellular chains with coefficients in a ring `R`, the inclusion of a subcomplex is injective
in each degree. -/
theorem injective_cellularChainGroupMap_inclusion (R : Type w) [Ring R] (n : ℕ) :
    Function.Injective
      (cellularChainGroupMap (E : Set X) C E.isCellular_inclusion (ModuleCat.of R R) n) := by
  -- The images of the basis of `E` are distinct basis vectors of `C`.
  refine LinearMap.injective_of_linearIndependent (cellularChainBasis (E : Set X) R n).span_eq ?_
  convert (cellularChainBasis C R n).linearIndependent.comp _ Subtype.val_injective using 1
  exact funext (E.cellularChainGroupMap_inclusion_cellularChainBasis R n)

/-- On cellular chains with coefficients in a ring `R`, the image of the map induced by the
inclusion of a subcomplex `E` on the `n`-th cellular chain group is spanned by the basis vectors
of the `n`-cells of `E`. -/
theorem range_cellularChainGroupMap_inclusion (R : Type w) [Ring R] (n : ℕ) :
    LinearMap.range (cellularChainGroupMap (E : Set X) C E.isCellular_inclusion
        (ModuleCat.of R R) n).hom =
      Submodule.span R (cellularChainBasis C R n '' E.I n) := by
  rw [LinearMap.range_eq_map, ← (cellularChainBasis (E : Set X) R n).span_eq, Submodule.map_span,
    ← Set.range_comp, Set.image_eq_range]
  exact congrArg _ (congrArg _ (funext (E.cellularChainGroupMap_inclusion_cellularChainBasis R n)))

section Abelian

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- With coefficients `R` in an abelian category, and up to `TauCeti.cellularChainGroupIso` on both
sides, the inclusion of a subcomplex `E` into `C` acts on the `n`-th cellular chain group as the
inclusion of the summands of the cells of `E` into the coproduct over the cells of `C`. -/
@[reassoc]
theorem cellularChainGroupIso_inv_comp_cellularChainGroupMap_inclusion (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell (E : Set X) n)) A]
    [HasExactColimitsOfShape (Discrete (cell C n)) A] :
    (cellularChainGroupIso (E : Set X) R n).inv ≫
        cellularChainGroupMap (E : Set X) C E.isCellular_inclusion R n =
      Sigma.map' (f := fun _ : cell C n ↦ R) (g := fun _ : cell (E : Set X) n ↦ R)
          Subtype.val (fun _ ↦ 𝟙 R) ≫ (cellularChainGroupIso C R n).inv := by
  refine Sigma.hom_ext _ _ fun i ↦ ?_
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp]
  -- As in `isCellular_inclusion`, the inclusion carries each characteristic map of `E` to the
  -- same characteristic map of `C` by definition.
  exact ι_cellularChainGroupIso_inv_comp_cellularChainGroupMap _ _ _ R fun _ _ _ ↦ rfl

/-- With coefficients `R` in an abelian category, the inclusion of a subcomplex is a split
monomorphism on each cellular chain group. -/
theorem isSplitMono_cellularChainGroupMap_inclusion (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell (E : Set X) n)) A]
    [HasExactColimitsOfShape (Discrete (cell C n)) A] :
    IsSplitMono (cellularChainGroupMap (E : Set X) C E.isCellular_inclusion R n) := by
  have := isSplitMono_sigmaMap' (fun _ : cell C n ↦ R)
    (Subtype.val : cell (E : Set X) n → cell C n) Subtype.val_injective
  rw [(Iso.inv_comp_eq _).1 (E.cellularChainGroupIso_inv_comp_cellularChainGroupMap_inclusion R n)]
  infer_instance

/-- With coefficients `R` in an abelian category, the inclusion of a subcomplex is a monomorphism
on each cellular chain group. -/
theorem mono_cellularChainGroupMap_inclusion (n : ℕ)
    [HasExactColimitsOfShape (Discrete (cell (E : Set X) n)) A]
    [HasExactColimitsOfShape (Discrete (cell C n)) A] :
    Mono (cellularChainGroupMap (E : Set X) C E.isCellular_inclusion R n) :=
  have := E.isSplitMono_cellularChainGroupMap_inclusion R n
  inferInstance

/-- With coefficients `R` in an abelian category, the cellular chain map of the inclusion of a
subcomplex is a monomorphism of chain complexes. -/
theorem mono_cellularChainComplexMap_inclusion
    [∀ n, HasExactColimitsOfShape (Discrete (cell (E : Set X) n)) A]
    [∀ n, HasExactColimitsOfShape (Discrete (cell C n)) A] :
    Mono (cellularChainComplexMap (E : Set X) C E.isCellular_inclusion R) := by
  refine HomologicalComplex.mono_of_mono_f _ fun n ↦ ?_
  have := E.mono_cellularChainGroupMap_inclusion R n
  rw [cellularChainComplexMap_f]
  infer_instance

end Abelian

section CoeEq

variable {E} {G : Subcomplex (E : Set X)} {F : Subcomplex C}

/-- Let `G` be a subcomplex of a subcomplex `E` of `C`, and `F` a subcomplex of `C`, with the same
points. Then the identity of this set, written as the inclusion of a set into an equal set, is
cellular from the CW structure of `G` to that of `F`: both have the cells of `C` that lie in the
set, with the characteristic maps of `C`. -/
theorem isCellular_inclusion_le_of_coe_eq (hG : (G : Set X) = F) :
    IsCellular (G : Set X) F (TopCat.ofHom (ContinuousMap.inclusion hG.le)) :=
  isCellular_of_map_eq _ _ (fun _ hx ↦ hx) fun n i ↦ by
    obtain ⟨x, hx⟩ := openCell_nonempty (C := C) n i.val.val
    refine ⟨⟨i.val.val, (F.mem_I_iff_of_mem_openCell hx).2 ?_⟩, fun _ _ _ ↦ rfl⟩
    rw [← SetLike.mem_coe, ← hG]
    exact (G.mem_I_iff_of_mem_openCell (E.openCell_eq n i.val ▸ hx)).1 i.property

/-- Let `G` be a subcomplex of a subcomplex `E` of `C`, and `F` a subcomplex of `C`, with the same
points. Then the identity of this set, written as the inclusion of a set into an equal set, is
cellular from the CW structure of `F` to that of `G`: both have the cells of `C` that lie in the
set, with the characteristic maps of `C`. -/
theorem isCellular_inclusion_ge_of_coe_eq (hG : (G : Set X) = F) :
    IsCellular (F : Set X) G (TopCat.ofHom (ContinuousMap.inclusion hG.ge)) :=
  isCellular_of_map_eq _ _ (fun _ hx ↦ hx) fun n i ↦ by
    obtain ⟨x, hx⟩ := openCell_nonempty (C := C) n i.val
    have hxG : x ∈ (G : Set X) := hG ▸ F.openCell_subset_of_mem i.property hx
    let j : E.I n := ⟨i.val, (E.mem_I_iff_of_mem_openCell hx).2 (G.subset_complex hxG)⟩
    exact ⟨⟨j, (G.mem_I_iff_of_mem_openCell (E.openCell_eq n j ▸ hx)).2 hxG⟩, fun _ _ _ ↦ rfl⟩

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]

/-- Let `G` be a subcomplex of a subcomplex `E` of `C`, and `F` a subcomplex of `C`, with the same
points, for instance `G = Topology.RelCWComplex.Subcomplex.ofLE h` for `h : F ≤ E`. Then the
cellular chain complexes of `G` and of `F` are isomorphic, by the cellular chain maps of the
identity of their common set in both directions. -/
noncomputable def cellularChainComplexIsoOfCoeEq (hG : (G : Set X) = F) (R : A) :
    cellularChainComplex (G : Set X) R ≅ cellularChainComplex (F : Set X) R :=
  cellularChainComplexMapIso (isCellular_inclusion_le_of_coe_eq hG)
    (isCellular_inclusion_ge_of_coe_eq hG) (by ext; rfl) (by ext; rfl) R

/-- The morphism of `cellularChainComplexIsoOfCoeEq hG R` is the cellular chain map of the
identity, from `G` to `F`. -/
@[simp]
theorem cellularChainComplexIsoOfCoeEq_hom (hG : (G : Set X) = F) (R : A) :
    (cellularChainComplexIsoOfCoeEq hG R).hom =
      cellularChainComplexMap _ _ (isCellular_inclusion_le_of_coe_eq hG) R :=
  cellularChainComplexMapIso_hom _ _ _ _ R

/-- The inverse of `cellularChainComplexIsoOfCoeEq hG R` is the cellular chain map of the
identity, from `F` to `G`. -/
@[simp]
theorem cellularChainComplexIsoOfCoeEq_inv (hG : (G : Set X) = F) (R : A) :
    (cellularChainComplexIsoOfCoeEq hG R).inv =
      cellularChainComplexMap _ _ (isCellular_inclusion_ge_of_coe_eq hG) R :=
  cellularChainComplexMapIso_inv _ _ _ _ R

end CoeEq

end Topology.RelCWComplex.Subcomplex
