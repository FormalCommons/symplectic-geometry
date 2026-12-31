/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic

/-!
# Finite bundle atlases: the part of a chart image over an open set

For a finite bundle atlas `A` of Tau Ceti (`TauCeti.FiniteBundleAtlas`) and an open set `U` of the
base, `TauCeti.FiniteBundleAtlas.imageOver A i hU` is the image under chart `i` of `A.dom i ∩ U`:
the open part of the chart image `A.image i` whose points are read from points of `U`. It grows
with `U` and is the whole chart image for `U = univ`, and two sections that agree on `U` have the
same chart reading on it.

## Main definitions

* `TauCeti.FiniteBundleAtlas.imageOver`: the part of a chart image that lies over an open set.

## Main results

* `TauCeti.FiniteBundleAtlas.imageOver_le_image`, `TauCeti.FiniteBundleAtlas.imageOver_mono`,
  `TauCeti.FiniteBundleAtlas.imageOver_univ`: its comparison with the chart image, and with the
  parts over other open sets.
* `TauCeti.FiniteBundleAtlas.coord_eqOn_imageOver`: sections that agree on `U` have the same
  chart reading over `U`.
-/

public section

open Bundle Set TopologicalSpace

namespace TauCeti

namespace FiniteBundleAtlas

variable {E : Type*} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (A : FiniteBundleAtlas E M F V)

/-- The part of the image of chart `i` that lies over an open set `U` of the base: the image under
the chart of `A.dom i ∩ U`. -/
def imageOver (i : Fin A.n) {U : Set M} (hU : IsOpen U) : Opens E :=
  ⟨A.chart i '' (A.dom i ∩ U), (A.chart i).isOpen_image_of_subset_source
    ((A.isOpen_dom i).inter hU) (inter_subset_left.trans (A.dom_subset_chart_source i))⟩

theorem mem_imageOver {i : Fin A.n} {U : Set M} {hU : IsOpen U} {y : E} :
    y ∈ A.imageOver i hU ↔ y ∈ A.chart i '' (A.dom i ∩ U) :=
  Iff.rfl

theorem imageOver_le_image (i : Fin A.n) {U : Set M} (hU : IsOpen U) :
    A.imageOver i hU ≤ A.image i := by
  rintro _ ⟨x, hx, rfl⟩
  exact A.mem_image.2 ⟨x, hx.1, rfl⟩

theorem imageOver_mono (i : Fin A.n) {U U' : Set M} {hU : IsOpen U} {hU' : IsOpen U'}
    (h : U ⊆ U') : A.imageOver i hU ≤ A.imageOver i hU' :=
  fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, ⟨hx.1, h hx.2⟩, hxy⟩

@[simp]
theorem imageOver_univ (i : Fin A.n) : A.imageOver i isOpen_univ = A.image i := by
  ext y
  simp [mem_imageOver, mem_image]

/-- The point of the base read at a point of `A.imageOver i hU` lies in `U`. -/
theorem chart_symm_mem_of_mem_imageOver {i : Fin A.n} {U : Set M} {hU : IsOpen U} {y : E}
    (hy : y ∈ A.imageOver i hU) : (A.chart i).symm y ∈ U := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [(A.chart i).left_inv (A.dom_subset_chart_source i hx.1)]
  exact hx.2

/-- Sections that agree on `U` have the same reading in chart `i` over `U`. -/
theorem coord_eqOn_imageOver {i : Fin A.n} {U : Set M} (hU : IsOpen U) {s t : ∀ x, V x}
    (h : ∀ x ∈ U, s x = t x) :
    EqOn (A.coord i s) (A.coord i t) (A.imageOver i hU) := fun y hy ↦ by
  rw [coord_def, coord_def, h _ (A.chart_symm_mem_of_mem_imageOver hy)]

end FiniteBundleAtlas

end TauCeti

end
