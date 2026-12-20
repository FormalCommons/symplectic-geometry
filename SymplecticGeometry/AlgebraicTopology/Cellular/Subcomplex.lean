/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.AlgebraicTopology.Cellular.Permutation
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Cellular chains of a subcomplex

Let `E` be a subcomplex of a relative CW complex `(C, D)`, with the CW structure relative to `D`
that Mathlib gives it (`Topology.RelCWComplex.Subcomplex.instRelCWComplex`): its cells are the
cells of `C` that lie in `E`, with the characteristic maps of `C`. This file shows that the
inclusion `E ⟶ C` is a cellular map, and that on cellular chains with coefficients in a ring `R`
it sends the basis vector of each cell of `E` to the basis vector of the same cell of `C`. Hence
the cellular chain map of the inclusion is injective in each degree, and so a monomorphism of
chain complexes.

## Main results

* `Topology.RelCWComplex.Subcomplex.isCellular_inclusion`: the inclusion of a subcomplex is
  cellular.
* `Topology.RelCWComplex.Subcomplex.cellularChainGroupMap_inclusion_cellularChainBasis`: the
  inclusion sends the cellular basis vector of a cell of `E` to that of the same cell of `C`.
* `Topology.RelCWComplex.Subcomplex.injective_cellularChainGroupMap_inclusion`: hence it is
  injective on each cellular chain group.
* `Topology.RelCWComplex.Subcomplex.mono_cellularChainComplexMap_inclusion`: and its cellular
  chain map is a monomorphism.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2, cellular maps and cellular chains.
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe w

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

/-- With coefficients in a ring `R`, the cellular chain map of the inclusion of a subcomplex is a
monomorphism of chain complexes. -/
theorem mono_cellularChainComplexMap_inclusion (R : Type w) [Ring R] :
    Mono (cellularChainComplexMap (E : Set X) C E.isCellular_inclusion (ModuleCat.of R R)) := by
  refine HomologicalComplex.mono_of_mono_f _ fun n ↦ ?_
  have : Mono (cellularChainGroupMap (E : Set X) C E.isCellular_inclusion (ModuleCat.of R R) n) :=
    (ModuleCat.mono_iff_injective _).2 (E.injective_cellularChainGroupMap_inclusion R n)
  rw [cellularChainComplexMap_f]
  infer_instance

end Topology.RelCWComplex.Subcomplex
