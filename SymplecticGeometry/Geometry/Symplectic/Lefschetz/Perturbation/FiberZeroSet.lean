/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.PencilMap

/-!
# Fibre closures of a pencil map as zero sets

Let `s = (s⁰, s¹)` be a pair of sections of `PowerBundle P k` whose common zero set is a finite
set `B`, and consider its pencil map on the complement of `B`. This file shows:

* `SymplecticGeometry.fiberClosure_pencilMap_mk_eq`: the closure of the fibre over `[α : β]`,
  the fibre together with `B`, is the zero set of the section `β • s⁰ - α • s¹`;
* `SymplecticGeometry.RescaledUnitaryCharts.contMDiff_smul_sub_smul_of_contDiffAt_reading`: if
  the readings of `s⁰` and `s¹` in rescaled unitary charts are `C^n` at the centre of each chart,
  then `β • s⁰ - α • s¹` is `C^n` as a map into the total space of the bundle.

Together they put each fibre closure of the pencils of
`SymplecticGeometry.RescaledUnitaryCharts.exists_isLefschetzPencil_pencilMap` in the form of the
zero set of a smooth section, as the zero-set criterion
`SymplecticGeometry.dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt` takes it.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle Projectivization TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

section FiberClosure

variable {M : Type*} [TopologicalSpace M] [T1Space M] {P : M → Type*}
  [TopologicalSpace (TotalSpace Circle P)] [∀ y, TopologicalSpace (P y)] [FiberBundle Circle P]
  [∀ y, MulAction Circleᵐᵒᵖ (P y)] [PrincipalBundle Circle P]
  {k : ℤ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {B : Finset M}

/-- **Fibre closures of a pencil map.** If the pair `s = (s⁰, s¹)` vanishes exactly on the
finite set `B`, the closure of the fibre over `[α : β]` of its pencil map on the complement of
`B` is the zero set of `β • s⁰ - α • s¹`. -/
theorem fiberClosure_pencilMap_mk_eq (hB : (B : Set M) = {y | s y = 0}) {α β : ℂ}
    (h : ![α, β] ≠ 0) :
    fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y) (mk ℂ ![α, β] h) =
      {y | β • (s y).1 - α • (s y).2 = 0} := by
  ext y
  rw [mem_fiberClosure_iff, Set.mem_ofPred_eq]
  by_cases hy : y ∈ B
  · have hs : s y = 0 := by simpa [hy] using (Set.ext_iff.1 hB y).1
    simp [hy, hs]
  · have hs : s y ≠ 0 := fun h' ↦ hy (by simpa [h'] using (Set.ext_iff.1 hB y).2)
    simp only [hy, false_or, Finset.mem_complOpens, not_false_eq_true, exists_true_left]
    exact pencilMap_eq_mk_iff hs h

end FiberClosure

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **Smoothness of a combination of the sections of a pair.** For `0 < ρ₀` and `k₀ ≤ k` with
`k ≠ 0`, if the readings at every point of both components of a pair `s = (s⁰, s¹)` of sections of
`PowerBundle P k` are `C^n` at the centre `0`, then for all `a b : ℂ` the section
`b • s⁰ - a • s¹` is `C^n` as a map into the total space of the bundle. -/
theorem contMDiff_smul_sub_smul_of_contDiffAt_reading (hρ₀ : 0 < ρ₀) {n : ℕ∞} {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (hs : ∀ y, ContDiffAt ℝ n (D.reading k y fun y ↦ (s y).1) 0 ∧
      ContDiffAt ℝ n (D.reading k y fun y ↦ (s y).2) 0) (a b : ℂ) :
    ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) n
      fun y ↦ TotalSpace.mk' (PowerModel k) y (b • (s y).1 - a • (s y).2) := by
  intro x
  have h : (fun y ↦ b • (s y).1 - a • (s y).2) =
      b • (fun y ↦ (s y).1) - a • fun y ↦ (s y).2 :=
    funext fun y ↦ by rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
  refine D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 (s := fun y ↦ b • (s y).1 - a • (s y).2) ?_
  rw [h, reading_sub, reading_smul, reading_smul]
  exact ((hs x).1.const_smul b).sub ((hs x).2.const_smul a)

end RescaledUnitaryCharts

end SymplecticGeometry

end
