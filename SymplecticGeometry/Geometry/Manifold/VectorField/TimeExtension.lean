/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.TimeExtension
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Time extension of families of vector fields

Let `Z : unitInterval → Π x : M, TangentSpace I x` be a family of vector fields on a manifold
`M`, possibly with boundary. The tangent space at `x` does not depend on the time, so Seeley's
extension operator from `[0, 1]` applies to `t ↦ Z t x` at each point `x`; this gives a family
`SymplecticGeometry.timeExtendVectorField Z` over `ℝ` that agrees with `Z` at the times of
`[0, 1]` and vanishes at every time at a point where `Z` vanishes at every time.

On the tangent bundle, this extension is the extension `SymplecticGeometry.timeExtendSection`
of a family of sections of a vector bundle, which reads the fibres in trivializations
(`SymplecticGeometry.timeExtendSection_eq_timeExtendVectorField`). The main result, that the
extension keeps joint smoothness, follows from that of `timeExtendSection`: if
`(r, x) ↦ (x, Z r x)` is smooth on `univ ×ˢ U` for an open `U ⊆ M`, then so is
`(t, x) ↦ (x, timeExtendVectorField Z t x)`, on `univ ×ˢ U ⊆ ℝ × M`.

## Main definitions

* `SymplecticGeometry.timeExtendVectorField`: the extension of a family of vector fields over
  `unitInterval` to a family over `ℝ`.

## Main results

* `SymplecticGeometry.timeExtendVectorField_coe`: the extension agrees with the family at the
  times of `unitInterval`.
* `SymplecticGeometry.timeExtendVectorField_congr`: the extension at a point depends only on
  the values of the family at that point.
* `SymplecticGeometry.timeExtendVectorField_eq_zero`: the extension vanishes at a point where
  the family vanishes at every time.
* `SymplecticGeometry.timeExtendSection_eq_timeExtendVectorField`: on the tangent bundle, the
  extension of a family of sections is that of the family of vector fields.
* `ContMDiffOn.timeExtendVectorField`, `ContMDiff.timeExtendVectorField`: the extension of a
  jointly smooth family is jointly smooth.

## References

* R. T. Seeley, *Extension of $C^\infty$ functions defined in a half space*,
  Proc. Amer. Math. Soc. 15 (1964), 625–626.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The extension of a family `Z` of vector fields on `M` over `unitInterval` to a family over
`ℝ`: at each point `x`, Seeley's extension of `t ↦ Z t x` from `[0, 1]` to `ℝ`. -/
noncomputable def timeExtendVectorField (Z : unitInterval → Π x : M, TangentSpace I x) (t : ℝ)
    (x : M) : TangentSpace I x :=
  timeExtend (F := E) (fun q : unitInterval × M ↦ Z q.1 q.2) (t, x)

theorem timeExtendVectorField_def (Z : unitInterval → Π x : M, TangentSpace I x) (t : ℝ) (x : M) :
    timeExtendVectorField Z t x =
      timeExtend (F := E) (fun q : unitInterval × M ↦ Z q.1 q.2) (t, x) := (rfl)

/-- The extension of a family of vector fields agrees with the family at the times of
`unitInterval`. -/
@[simp]
theorem timeExtendVectorField_coe (Z : unitInterval → Π x : M, TangentSpace I x)
    (t : unitInterval) (x : M) : timeExtendVectorField Z t x = Z t x := by
  exact timeExtend_apply_coe (F := E) _ t x

/-- The extension of a family of vector fields at a point depends only on the values of the family
at that point: two families that agree at `x` at every time have the same extension at `x`. -/
theorem timeExtendVectorField_congr {Z Y : unitInterval → Π x : M, TangentSpace I x} {x : M}
    (h : ∀ s, Z s x = Y s x) (t : ℝ) :
    timeExtendVectorField Z t x = timeExtendVectorField Y t x :=
  timeExtend_congr (F := E) h t

/-- The extension of a family of vector fields vanishes at every time at a point where the family
vanishes at every time. -/
theorem timeExtendVectorField_eq_zero {Z : unitInterval → Π x : M, TangentSpace I x} {x : M}
    (h : ∀ s, Z s x = 0) (t : ℝ) : timeExtendVectorField Z t x = 0 :=
  timeExtend_eq_zero (F := E) h t

@[simp]
theorem timeExtendVectorField_zero :
    timeExtendVectorField (0 : unitInterval → Π x : M, TangentSpace I x) = 0 := by
  funext t x
  exact timeExtendVectorField_eq_zero (fun _ ↦ rfl) t

theorem timeExtendVectorField_add (Z Y : unitInterval → Π x : M, TangentSpace I x) :
    timeExtendVectorField (Z + Y) = timeExtendVectorField Z + timeExtendVectorField Y := by
  funext t x
  exact congrFun (timeExtend_add (F := E) (fun q : unitInterval × M ↦ Z q.1 q.2)
    fun q : unitInterval × M ↦ Y q.1 q.2) (t, x)

theorem timeExtendVectorField_smul (c : ℝ) (Z : unitInterval → Π x : M, TangentSpace I x) :
    timeExtendVectorField (c • Z) = c • timeExtendVectorField Z := by
  funext t x
  exact congrFun (timeExtend_smul (F := E) c fun q : unitInterval × M ↦ Z q.1 q.2) (t, x)

section Tangent

variable [IsManifold I 1 M]

/-- On the tangent bundle, the extension of a family of sections is the extension
`timeExtendVectorField` of the family of vector fields. -/
theorem timeExtendSection_eq_timeExtendVectorField
    (Z : unitInterval → Π x : M, TangentSpace I x) :
    timeExtendSection E Z = timeExtendVectorField Z := by
  funext t x
  set e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hL (v : TangentSpace I x) : (e ⟨x, v⟩).2 = e.linearMapAt ℝ x v :=
    (congrFun (e.coe_linearMapAt_of_mem hx) v).symm
  rw [← e.symm_apply_apply_mk hx (timeExtendSection E Z t x), ← e.symm_apply_apply_mk hx
    (timeExtendVectorField Z t x), trivializationAt_timeExtendSection Z x hx,
    hL (timeExtendVectorField Z t x), timeExtendVectorField_def]
  exact congrArg _ ((LinearMap.map_timeExtend (F := E) (G := E) (e.linearMapAt ℝ x) _
    (t, x)).trans (timeExtend_congr (fun r ↦ (hL (Z r x)).symm) t)).symm

end Tangent

end SymplecticGeometry

section Smooth

open SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- If a family `Z` of vector fields over `unitInterval` is jointly smooth on `univ ×ˢ U`, for an
open `U ⊆ M`, then its extension `timeExtendVectorField Z` over `ℝ` is jointly smooth on
`univ ×ˢ U`. The manifold `M` may have boundary. -/
theorem ContMDiffOn.timeExtendVectorField {Z : unitInterval → Π x : M, TangentSpace I x}
    {U : Set M} (hU : IsOpen U)
    (hZ : ContMDiffOn ((𝓡∂ 1).prod I) I.tangent ∞
      (fun q : unitInterval × M ↦ (⟨q.2, Z q.1 q.2⟩ : TangentBundle I M)) (univ ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, timeExtendVectorField Z p.1 p.2⟩ : TangentBundle I M))
      (univ ×ˢ U) := by
  rw [← timeExtendSection_eq_timeExtendVectorField]
  exact hZ.timeExtendSection (F' := E) hU

/-- The extension `timeExtendVectorField Z` over `ℝ` of a jointly smooth family `Z` of vector
fields over `unitInterval` is jointly smooth. The manifold `M` may have boundary. -/
theorem ContMDiff.timeExtendVectorField {Z : unitInterval → Π x : M, TangentSpace I x}
    (hZ : ContMDiff ((𝓡∂ 1).prod I) I.tangent ∞
      (fun q : unitInterval × M ↦ (⟨q.2, Z q.1 q.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, timeExtendVectorField Z p.1 p.2⟩ : TangentBundle I M)) := by
  rw [← contMDiffOn_univ, ← univ_prod_univ] at hZ ⊢
  exact hZ.timeExtendVectorField isOpen_univ

end Smooth

end
