/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve

/-!
# Points converging on levels of a tree of bubble levels

Let `T : BubbleLevelTree w₀` carry maps `U` on the spheres of its levels. Each `b` of a type `s`
comes with a level `l b` of `T`, points `y b ν` of the plane of `l b` with `y b ν → q b`, where
`q b` is not the bubbling point of a child of `l b`, and a value `v b`, that of the sphere
`U (l b)` at `q b`; for each `ν`, the points `y b ν` of the `b` on one level are pairwise
distinct. `SymplecticGeometry.Floer.BubbleLevelTree.IsLevelData` bundles these conditions. They
are what hanging trees of spheres on the levels `l b` at the limits `q b` needs
(`BubbleTreeHang/Basic.lean` for one level, `BubbleTreeHang/Levels.lean` for several).

The conditions are kept along a reindexing of the sequences that tends to `∞`
(`IsLevelData.comp`), along an injective map into `s` (`IsLevelData.comp_injective`), on the
`b` of one level, seen as data on that constant level (`IsLevelData.subtype_level_eq`), and along
an injective map of the levels of `T` into those of a tree that keeps their bubbling points and
spheres and gives the levels `l b` no new children (`IsLevelData.map`). On a constant level, the
first condition says that the points `y b ν` are pairwise distinct for each `ν`
(`IsLevelData.injective_of_const`).

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsLevelData`: points `y b` converging to `q b` on the
  levels `l b`, with the values `v b` of the spheres there at `q b`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Filter Function Topology
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {X : Type*} {T : BubbleLevelTree w₀} {U : T.ι → OnePoint ℂ → X}

/-- **Points on levels of a tree.** Each `b` of `s` lies on the level `l b` of `T`: for each `ν`,
two distinct `b` on one level have distinct points `y b ν`; the points `y b ν` tend to `q b`, which
is the bubbling point of no child of `l b`; and `v b` is the value of the sphere `U (l b)` at
`q b`. -/
structure IsLevelData (T : BubbleLevelTree w₀) (U : T.ι → OnePoint ℂ → X) {s : Type*}
    (l : s → T.ι) (y : s → ℕ → ℝ × ℝ) (q : s → ℝ × ℝ) (v : s → X) : Prop where
  injective : ∀ ν b b', l b = l b' → y b ν = y b' ν → b = b'
  tendsto : ∀ b, Tendsto (y b) atTop (𝓝 (q b))
  w_ne : ∀ b j, T.parent j = some (l b) → T.w j ≠ q b
  value : ∀ b, v b = U (l b) (equivRealProdCLM.symm (q b) : ℂ)

namespace IsLevelData

variable {s : Type*} {l : s → T.ι} {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ} {v : s → X}

/-- Level data stay level data along a reindexing `ψ` that tends to `∞`. -/
theorem comp (h : T.IsLevelData U l y q v) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    T.IsLevelData U l (fun b ν ↦ y b (ψ ν)) q v where
  injective ν := h.injective (ψ ν)
  tendsto b := (h.tendsto b).comp hψ
  w_ne := h.w_ne
  value := h.value

/-- Level data stay level data along an injective map `f` into their index type. -/
theorem comp_injective (h : T.IsLevelData U l y q v) {s' : Type*} {f : s' → s}
    (hf : Injective f) :
    T.IsLevelData U (fun b ↦ l (f b)) (fun b ↦ y (f b)) (fun b ↦ q (f b)) (fun b ↦ v (f b)) where
  injective ν b b' hl hy := hf (h.injective ν (f b) (f b') hl hy)
  tendsto b := h.tendsto (f b)
  w_ne b := h.w_ne (f b)
  value b := h.value (f b)

/-- The level data of the `b` on the level `a` are level data on the constant level `a`. -/
theorem subtype_level_eq (h : T.IsLevelData U l y q v) (a : T.ι) :
    T.IsLevelData U (fun _ : {b // l b = a} ↦ a) (fun b ↦ y b) (fun b ↦ q b) (fun b ↦ v b) where
  injective ν b b' _ hy := Subtype.ext (h.injective ν b b' (b.property.trans b'.property.symm) hy)
  tendsto b := h.tendsto b
  w_ne b j hj := h.w_ne b j (hj.trans (congrArg some b.property.symm))
  value b := (h.value b).trans (congrArg (fun a ↦ U a _) b.property)

/-- On a constant level, the points of level data are pairwise distinct for each `ν`. -/
theorem injective_of_const {i : T.ι} (h : T.IsLevelData U (fun _ ↦ i) y q v) (ν : ℕ) :
    Injective (y · ν) :=
  fun b b' hy ↦ h.injective ν b b' rfl hy

/-- Level data stay level data along an injective map `ι` of the levels of `T` into those of a
tree `R`, with spheres `U'`, that keeps the bubbling points and spheres of the levels of `T` and
in which the children of each level `ι (l b)` are images of children of `l b` in `T`. -/
theorem map (h : T.IsLevelData U l y q v) {w₁ : ℝ × ℝ} {R : BubbleLevelTree w₁}
    {U' : R.ι → OnePoint ℂ → X} {ι : T.ι → R.ι} (hι : Injective ι) (hw : ∀ a, R.w (ι a) = T.w a)
    (hU : ∀ a, U' (ι a) = U a)
    (hpar : ∀ b r, R.parent r = some (ι (l b)) → ∃ j, r = ι j ∧ T.parent j = some (l b)) :
    R.IsLevelData U' (fun b ↦ ι (l b)) y q v where
  injective ν b b' hl := h.injective ν b b' (hι hl)
  tendsto := h.tendsto
  w_ne b r hr := by
    obtain ⟨j, rfl, hj⟩ := hpar b r hr
    rw [hw]
    exact h.w_ne b j hj
  value b := by rw [hU]; exact h.value b

end IsLevelData

end SymplecticGeometry.Floer.BubbleLevelTree

end
