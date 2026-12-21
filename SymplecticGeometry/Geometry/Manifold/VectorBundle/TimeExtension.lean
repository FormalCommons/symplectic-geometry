/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.ContMDiff.TimeExtension

/-!
# Time extension of families of sections of a vector bundle

Let `E' → X` be a vector bundle with model fibre `F'` over a space `X`, and
`s : unitInterval → Π x, E' x` a family of sections over `[0, 1]`. The fibres `E' x` carry no
norm, so Seeley's extension operator cannot be applied to `t ↦ s t x` directly. Instead, at each
point `x`, the family is read in the trivialization `trivializationAt F' E' x`, whose coordinates
lie in the normed space `F'`, the coordinates are extended by `SymplecticGeometry.timeExtend`, and
the result is read back in the fibre. This gives a family
`SymplecticGeometry.timeExtendSection F' s` of sections over `ℝ` that agrees with `s` at the
times of `[0, 1]`.

Since the coordinate changes of the bundle are linear in the fibre and do not depend on the time,
the coordinates of the extension in any trivialization `trivializationAt F' E' x₀` are the time
extension of those of `s` over its base set
(`SymplecticGeometry.trivializationAt_timeExtendSection`). With
`ContMDiffOn.totalSpaceMk_timeExtend` this shows that the extension of a jointly smooth family is
jointly smooth, on a manifold `X` possibly with boundary.

The construction adapts `SymplecticGeometry.timeExtendVectorField`, which needs no trivialization
since the tangent spaces of a manifold are its model space; on the tangent bundle the two agree
(`SymplecticGeometry.timeExtendSection_eq_timeExtendVectorField`, in
`Geometry/Manifold/VectorField/TimeExtension.lean`).

## Main definitions

* `SymplecticGeometry.timeExtendSection`: the extension of a family of sections over
  `unitInterval` to a family over `ℝ`.

## Main results

* `SymplecticGeometry.timeExtendSection_coe`: the extension agrees with the family at the times
  of `unitInterval`.
* `SymplecticGeometry.trivializationAt_timeExtendSection`: in a trivialization, the coordinates
  of the extension are the time extension of those of the family.
* `SymplecticGeometry.timeExtendSection_eq_timeExtend`: for a bundle whose fibres are the model
  fibre, the extension is the time extension of the family in that fibre.
* `ContMDiffOn.timeExtendSection`, `ContMDiff.timeExtendSection`: the extension of a jointly
  smooth family is jointly smooth.

## References

* R. T. Seeley, *Extension of $C^\infty$ functions defined in a half space*,
  Proc. Amer. Math. Soc. 15 (1964), 625–626.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {X F' : Type*} [TopologicalSpace X] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : X → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, TopologicalSpace (E' x)]

section Def

variable [∀ x, Zero (E' x)] [FiberBundle F' E']

variable (F') in
/-- The extension of a family `s` of sections of a vector bundle `E'` over `unitInterval` to a
family over `ℝ`: at each point `x`, the coordinates of `t ↦ s t x` in the trivialization
`trivializationAt F' E' x` are extended from `[0, 1]` to `ℝ` by Seeley's operator, and read back
in the fibre `E' x`. It adapts `SymplecticGeometry.timeExtendVectorField`. -/
noncomputable def timeExtendSection (s : unitInterval → Π x, E' x) (t : ℝ) (x : X) : E' x :=
  (trivializationAt F' E' x).symm x
    (timeExtend (fun q : unitInterval × X ↦ (trivializationAt F' E' x ⟨q.2, s q.1 q.2⟩).2) (t, x))

variable (F') in
theorem timeExtendSection_def (s : unitInterval → Π x, E' x) (t : ℝ) (x : X) :
    timeExtendSection F' s t x = (trivializationAt F' E' x).symm x
      (timeExtend (fun q : unitInterval × X ↦ (trivializationAt F' E' x ⟨q.2, s q.1 q.2⟩).2)
        (t, x)) := (rfl)

/-- The extension of a family of sections agrees with the family at the times of
`unitInterval`. -/
@[simp]
theorem timeExtendSection_coe (s : unitInterval → Π x, E' x) (t : unitInterval) (x : X) :
    timeExtendSection F' s t x = s t x := by
  rw [timeExtendSection_def, timeExtend_apply_coe,
    (trivializationAt F' E' x).symm_apply_apply_mk (FiberBundle.mem_baseSet_trivializationAt' x)]

/-- The extension of a family of sections at a point depends only on the values of the family at
that point: two families that agree at `x` at every time have the same extension at `x`. -/
theorem timeExtendSection_congr {s s' : unitInterval → Π x, E' x} {x : X}
    (h : ∀ r, s r x = s' r x) (t : ℝ) :
    timeExtendSection F' s t x = timeExtendSection F' s' t x := by
  rw [timeExtendSection_def, timeExtendSection_def]
  exact congrArg _ (timeExtend_congr (fun r ↦ by simp only [h]) t)

end Def

section Linear

variable [∀ x, AddCommMonoid (E' x)] [∀ x, Module ℝ (E' x)] [FiberBundle F' E']
  [VectorBundle ℝ F' E']

/-- In the trivialization `trivializationAt F' E' x₀`, over its base set, the coordinates of the
extension of a family of sections are the time extension of the coordinates of the family. -/
theorem trivializationAt_timeExtendSection (s : unitInterval → Π x, E' x) (x₀ : X) {x : X}
    (hx : x ∈ (trivializationAt F' E' x₀).baseSet) (t : ℝ) :
    (trivializationAt F' E' x₀ ⟨x, timeExtendSection F' s t x⟩).2 =
      timeExtend (fun q : unitInterval × X ↦ (trivializationAt F' E' x₀ ⟨q.2, s q.1 q.2⟩).2)
        (t, x) := by
  rw [timeExtendSection_def]
  set e := trivializationAt F' E' x₀
  set e' := trivializationAt F' E' x
  have hx' : x ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  -- The coordinates in `e` of a point of `E' x` given in `e'` are its image by the coordinate
  -- change at `x`, a linear map that does not depend on the time.
  set L : F' →ₗ[ℝ] F' := (e'.coordChangeL ℝ e x : F' →L[ℝ] F').toLinearMap
  have hL (w : F') : (e ⟨x, e'.symm x w⟩).2 = L w := (e'.coordChangeL_apply e ⟨hx', hx⟩ w).symm
  rw [hL, LinearMap.map_timeExtend]
  exact timeExtend_congr (fun r ↦ by
    rw [Function.comp_apply, ← hL, e'.symm_apply_apply_mk hx']) t

/-- The extension of a family of sections vanishes at every time at a point where the family
vanishes at every time. -/
theorem timeExtendSection_eq_zero {s : unitInterval → Π x, E' x} {x : X} (h : ∀ r, s r x = 0)
    (t : ℝ) : timeExtendSection F' s t x = 0 := by
  rw [timeExtendSection_def]
  set e := trivializationAt F' E' x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hc : (e ⟨x, (0 : E' x)⟩).2 = 0 := by
    rw [← congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hx), map_zero]
  rw [timeExtend_eq_zero (fun r ↦ (congrArg (fun v ↦ (e ⟨x, v⟩).2) (h r)).trans hc) t,
    ← e.symmₗ_apply (R := ℝ) hx, map_zero]

@[simp]
theorem timeExtendSection_zero :
    timeExtendSection F' (0 : unitInterval → Π x, E' x) = 0 := by
  funext t x
  exact timeExtendSection_eq_zero (fun _ ↦ rfl) t

theorem timeExtendSection_add (s s' : unitInterval → Π x, E' x) :
    timeExtendSection F' (s + s') = timeExtendSection F' s + timeExtendSection F' s' := by
  funext t x
  rw [Pi.add_apply, Pi.add_apply, timeExtendSection_def, timeExtendSection_def,
    timeExtendSection_def]
  set e := trivializationAt F' E' x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hc (v : E' x) : (e ⟨x, v⟩).2 = e.linearMapAt ℝ x v :=
    (congrFun (e.coe_linearMapAt_of_mem hx) v).symm
  rw [timeExtend_congr (g := (fun q : unitInterval × X ↦ (e ⟨q.2, s q.1 q.2⟩).2) +
      fun q : unitInterval × X ↦ (e ⟨q.2, s' q.1 q.2⟩).2)
      (fun r ↦ by dsimp only; simp only [Pi.add_apply, hc, map_add]) t, timeExtend_add,
    Pi.add_apply, ← e.symmₗ_apply (R := ℝ) hx, ← e.symmₗ_apply (R := ℝ) hx,
    ← e.symmₗ_apply (R := ℝ) hx, map_add]

theorem timeExtendSection_smul (c : ℝ) (s : unitInterval → Π x, E' x) :
    timeExtendSection F' (c • s) = c • timeExtendSection F' s := by
  funext t x
  rw [Pi.smul_apply, Pi.smul_apply, timeExtendSection_def, timeExtendSection_def]
  set e := trivializationAt F' E' x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hc (v : E' x) : (e ⟨x, v⟩).2 = e.linearMapAt ℝ x v :=
    (congrFun (e.coe_linearMapAt_of_mem hx) v).symm
  rw [timeExtend_congr (g := c • fun q : unitInterval × X ↦ (e ⟨q.2, s q.1 q.2⟩).2)
      (fun r ↦ by dsimp only; simp only [Pi.smul_apply, hc, map_smul]) t, timeExtend_smul,
    Pi.smul_apply, ← e.symmₗ_apply (R := ℝ) hx, ← e.symmₗ_apply (R := ℝ) hx, map_smul]

end Linear

section ModelFiber

variable [tT : TopologicalSpace (TotalSpace F' fun _ : X ↦ F')]
  [hFB : FiberBundle F' fun _ : X ↦ F'] [hVB : VectorBundle ℝ F' fun _ : X ↦ F']

/-- For a vector bundle whose fibres are the model fibre `F'` itself, the extension of a family
of sections is the time extension, in `F'`, of the family.

The topology of the total space and the bundle structures are named instance arguments, which
can be given by hand (`tT`, `hFB`, `hVB`): this applies to bundles such as the tangent bundle
of a manifold modelled on `F'`, whose fibres are `F'` only after unfolding, and which instance
search does not find at this type. -/
theorem timeExtendSection_eq_timeExtend (s : unitInterval → X → F') (t : ℝ) (x : X) :
    timeExtendSection F' (E' := fun _ : X ↦ F') s t x =
      timeExtend (fun q : unitInterval × X ↦ s q.1 q.2) (t, x) := by
  set e := trivializationAt F' (fun _ : X ↦ F') x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hL (v : F') : (e ⟨x, v⟩).2 = e.linearMapAt ℝ x v :=
    (congrFun (e.coe_linearMapAt_of_mem hx) v).symm
  rw [← e.symm_apply_apply_mk hx (timeExtendSection F' s t x), ← e.symm_apply_apply_mk hx
    (timeExtend (fun q : unitInterval × X ↦ s q.1 q.2) (t, x)),
    trivializationAt_timeExtendSection s x hx, hL (timeExtend _ (t, x))]
  exact congrArg _ ((LinearMap.map_timeExtend (e.linearMapAt ℝ x) _ (t, x)).trans
    (timeExtend_congr (fun r ↦ (hL (s r x)).symm) t)).symm

end ModelFiber

end SymplecticGeometry

section Smooth

open SymplecticGeometry

variable {E H X F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type*}
  [TopologicalSpace (TotalSpace F' E')] [∀ x, AddCommMonoid (E' x)] [∀ x, Module ℝ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContMDiffVectorBundle ∞ F' E' I]

/-- If a family `s` of sections of a smooth vector bundle over `unitInterval` is jointly smooth,
as a map to the total space, on `univ ×ˢ U` for an open `U ⊆ X`, then its extension
`timeExtendSection F' s` over `ℝ` is jointly smooth on `univ ×ˢ U`. The manifold `X` may have
boundary. -/
theorem ContMDiffOn.timeExtendSection {s : unitInterval → Π x, E' x} {U : Set X} (hU : IsOpen U)
    (hs : ContMDiffOn ((𝓡∂ 1).prod I) (I.prod 𝓘(ℝ, F')) ∞
      (fun q : unitInterval × X ↦ TotalSpace.mk' F' q.2 (s q.1 q.2)) (univ ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F')) ∞
      (fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (timeExtendSection F' s p.1 p.2))
      (univ ×ˢ U) :=
  hs.totalSpaceMk_timeExtend hU fun x₀ _ hx t ↦ trivializationAt_timeExtendSection s x₀ hx t

/-- The extension `timeExtendSection s` over `ℝ` of a jointly smooth family `s` of sections of a
smooth vector bundle over `unitInterval` is jointly smooth. The manifold `X` may have
boundary. -/
theorem ContMDiff.timeExtendSection {s : unitInterval → Π x, E' x}
    (hs : ContMDiff ((𝓡∂ 1).prod I) (I.prod 𝓘(ℝ, F')) ∞
      (fun q : unitInterval × X ↦ TotalSpace.mk' F' q.2 (s q.1 q.2))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F')) ∞
      (fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (timeExtendSection F' s p.1 p.2)) :=
  hs.totalSpaceMk_timeExtend fun x₀ _ hx t ↦ trivializationAt_timeExtendSection s x₀ hx t

end Smooth

end
