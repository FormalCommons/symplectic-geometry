/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Order.Interval.Set.IicSubtype
public import TauCeti.Data.Set.Restrict
public import TauCeti.Topology.Homeomorph.SetCongr

/-!
# A closed stratum inside a closed stratum

Let `f : X → S` be a map from a topological space to a preorder, such as a stratification, and
`a ≤ b` in `S`. The closed stratum `f ⁻¹' Iic b` is stratified by `Iic b` through
`(Iic b).restrictPreimage f`, and its closed stratum of `⟨a, h⟩ : Iic b` is a subspace of a
subspace of `X`. It is homeomorphic to the closed stratum `f ⁻¹' Iic a`, by the map that keeps
each point of `X` (`Homeomorph.Set.restrictPreimageIic`), and that homeomorphism carries the
stratification of one to that of the other through `OrderIso.IicIic h`
(`Homeomorph.Set.restrictPreimage_restrictPreimageIic_apply`). In particular it maps the points
of stratum other than the top onto the points of stratum other than the top
(`Homeomorph.Set.preimage_restrictPreimageIic_Iio`).

It is built from Tau Ceti's `Set.preimage_restrictPreimage_Iic` and `Homeomorph.Set.preimageVal`.
-/

public section

open Set

namespace Homeomorph.Set

variable {X S : Type*} [TopologicalSpace X] [Preorder S] (f : X → S) {a b : S} (h : a ≤ b)

/-- For a map `f : X → S` to a preorder and `a ≤ b`, the closed stratum of `⟨a, h⟩` in the closed
stratum `f ⁻¹' Iic b`, stratified by `(Iic b).restrictPreimage f`, is homeomorphic to the closed
stratum `f ⁻¹' Iic a`, by the map that keeps each point of `X`. -/
def restrictPreimageIic :
    ((Iic b).restrictPreimage f ⁻¹' Iic ⟨a, h⟩) ≃ₜ (f ⁻¹' Iic a) :=
  (Homeomorph.setCongr (preimage_restrictPreimage_Iic (Iic b) ⟨a, h⟩)).trans
    (Homeomorph.Set.preimageVal (preimage_mono (Iic_subset_Iic.2 h)))

/-- `Homeomorph.Set.restrictPreimageIic` keeps each point of `X`. -/
@[simp]
theorem coe_restrictPreimageIic_apply (x : (Iic b).restrictPreimage f ⁻¹' Iic ⟨a, h⟩) :
    (restrictPreimageIic f h x : X) = x.val.val := by
  simp [restrictPreimageIic]

/-- The inverse of `Homeomorph.Set.restrictPreimageIic` keeps each point of `X`. -/
@[simp]
theorem coe_coe_restrictPreimageIic_symm_apply (x : f ⁻¹' Iic a) :
    (((restrictPreimageIic f h).symm x : f ⁻¹' Iic b) : X) = x.val := by
  simp [restrictPreimageIic]

/-- `Homeomorph.Set.restrictPreimageIic` carries the stratification of the closed stratum of
`⟨a, h⟩` in `f ⁻¹' Iic b` to that of `f ⁻¹' Iic a`, through `OrderIso.IicIic h`. -/
theorem restrictPreimage_restrictPreimageIic_apply
    (x : (Iic b).restrictPreimage f ⁻¹' Iic ⟨a, h⟩) :
    (Iic a).restrictPreimage f (restrictPreimageIic f h x) =
      OrderIso.IicIic h ((Iic ⟨a, h⟩).restrictPreimage ((Iic b).restrictPreimage f) x) :=
  Subtype.ext (by simp)

/-- `Homeomorph.Set.restrictPreimageIic` maps the points of the closed stratum of `⟨a, h⟩` in
`f ⁻¹' Iic b` whose stratum is not the top `⟨a, h⟩` onto the points of `f ⁻¹' Iic a` whose
stratum is not `a`. -/
theorem preimage_restrictPreimageIic_Iio :
    restrictPreimageIic f h ⁻¹' ((Iic a).restrictPreimage f ⁻¹' Iio ⟨a, self_mem_Iic⟩) =
      (Iic ⟨a, h⟩).restrictPreimage ((Iic b).restrictPreimage f) ⁻¹'
        Iio ⟨⟨a, h⟩, self_mem_Iic⟩ := by
  ext x
  rw [mem_preimage, mem_preimage, restrictPreimage_restrictPreimageIic_apply]
  simp [← Subtype.coe_lt_coe]

end Homeomorph.Set

end
