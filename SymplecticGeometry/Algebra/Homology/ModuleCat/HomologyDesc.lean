/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Linear and bilinear maps out of the homology of complexes of modules

For a homological complex `K` of modules over a ring `R`, of any shape, the homology
`K.homology p` is the cokernel of the map from `K.X (c.prev p)` to the cycles `K.cycles p`. So a
linear map out of the cycles that kills boundaries descends to homology
(`HomologicalComplex.moduleCatDescHomology`), and so does a bilinear map out of the cycles of two
complexes that kills boundaries in each variable (`HomologicalComplex.moduleCatDescHomology₂`).

This is the step, shared by chain and cochain complexes, of the descent of products of
(co)chains to (co)homology: Tau Ceti's `TauCeti.CochainComplex.moduleCatHomologyMap₂` for cochain
complexes, and `ChainComplex.moduleCatHomologyMap₂` for chain complexes, which is built from it.
The construction follows the private steps `moduleCatHomologyMap₂Left` and
`moduleCatHomologyMap₂Cycles` of Tau Ceti's `TauCeti.CochainComplex.moduleCatHomologyMap₂`:
descend first in the second variable, then in the first.

## Main definitions

* `HomologicalComplex.moduleCatDescHomology`: a linear map out of cycles that kills boundaries,
  on homology.
* `HomologicalComplex.moduleCatDescHomology₂`: a bilinear map out of cycles that kills boundaries
  in each variable, on homology.

## Main results

* `HomologicalComplex.moduleCatDescHomology_homologyπ`,
  `HomologicalComplex.moduleCatDescHomology₂_homologyπ`: on classes of cycles, the maps on
  homology are the given maps on cycles.
* `HomologicalComplex.moduleCat_linearMap_ext₂_homologyπ`: two bilinear maps out of homology that
  agree on pairs of classes of cycles are equal.
-/

public section

noncomputable section

open CategoryTheory

universe u v w

namespace HomologicalComplex

section Linear

variable {R : Type u} [Ring R] {M : Type w} [AddCommGroup M] [Module R M]
  {ι : Type*} {c : ComplexShape ι} {K : HomologicalComplex (ModuleCat.{v} R) c} {p : ι}
  (g : K.cycles p →ₗ[R] M) (hg : ∀ y : K.X (c.prev p), g ((K.toCycles _ p).hom y) = 0)

/-- A linear map out of the degree-`p` cycles of a complex of modules which vanishes on the
boundaries, as a linear map out of the degree-`p` homology. -/
def moduleCatDescHomology : K.homology p →ₗ[R] M :=
  (LinearMap.ker (K.homologyπ p).hom).liftQ g (fun z hz ↦ by
      obtain ⟨y, rfl⟩ := (K.moduleCat_homologyπ_eq_zero_iff rfl z).1 hz
      exact hg y) ∘ₗ
    ((K.homologyπ p).hom.quotKerEquivOfSurjective
      (K.moduleCat_homologyπ_surjective p)).symm.toLinearMap

/-- On the class of a cycle, the map on homology is the given map on cycles. -/
@[simp]
theorem moduleCatDescHomology_homologyπ (a : K.cycles p) :
    moduleCatDescHomology g hg ((K.homologyπ p).hom a) = g a := by
  simp [moduleCatDescHomology]

end Linear

section Bilinear

variable {R : Type u} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
  {ι₁ ι₂ : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
  {K₁ : HomologicalComplex (ModuleCat.{v} R) c₁} {K₂ : HomologicalComplex (ModuleCat.{v} R) c₂}
  {p : ι₁} {q : ι₂}

/-- Two bilinear maps out of the homology of two complexes of modules agree once they agree on
pairs of classes of cycles. -/
theorem moduleCat_linearMap_ext₂_homologyπ {f f' : K₁.homology p →ₗ[R] K₂.homology q →ₗ[R] M}
    (h : ∀ a b, f ((K₁.homologyπ p).hom a) ((K₂.homologyπ q).hom b) =
      f' ((K₁.homologyπ p).hom a) ((K₂.homologyπ q).hom b)) : f = f' :=
  moduleCat_linearMap_ext_homologyπ fun a ↦ moduleCat_linearMap_ext_homologyπ fun b ↦ h a b

variable (g : K₁.cycles p →ₗ[R] K₂.cycles q →ₗ[R] M)
  (hl : ∀ (y : K₁.X (c₁.prev p)) (b : K₂.cycles q), g ((K₁.toCycles _ p).hom y) b = 0)
  (hr : ∀ (a : K₁.cycles p) (y : K₂.X (c₂.prev q)), g a ((K₂.toCycles _ q).hom y) = 0)

/-- A bilinear map out of the cycles of two complexes of modules which vanishes when either
argument is a boundary, as a bilinear map out of their homology. -/
def moduleCatDescHomology₂ : K₁.homology p →ₗ[R] K₂.homology q →ₗ[R] M :=
  moduleCatDescHomology
    { toFun a := moduleCatDescHomology (g a) (hr a)
      map_add' a a' := moduleCat_linearMap_ext_homologyπ fun b ↦ by simp
      map_smul' r a := moduleCat_linearMap_ext_homologyπ fun b ↦ by simp }
    (fun y ↦ moduleCat_linearMap_ext_homologyπ fun b ↦ by simp [hl])

/-- On classes of cycles, the bilinear map on homology is the given bilinear map on cycles. -/
@[simp]
theorem moduleCatDescHomology₂_homologyπ (a : K₁.cycles p) (b : K₂.cycles q) :
    moduleCatDescHomology₂ g hl hr ((K₁.homologyπ p).hom a) ((K₂.homologyπ q).hom b) = g a b := by
  simp [moduleCatDescHomology₂]

end Bilinear

end HomologicalComplex

end
