/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Gluing an orientation from a family of pieces

Let `f k : M k → X`, for `k` in a nonempty index type `κ`, be `C^n` local diffeomorphisms,
`n ≠ 0`, on a common model, whose ranges cover `X`, and let `o k` be an orientation of `M k`. If
at any `x : M k` and `y : M l` with `f k x = f l y` the derivatives of
`f k` and `f l` carry the tangent orientations of `o k` and `o l` to the same orientation of the
tangent space of `X`, then `X` has exactly one orientation that every `f k` preserves, from `o k`,
at every point.

Tau Ceti's `TauCeti.Manifold.Orientation.glue` does this for two pieces. Here the family is
arbitrary, as when a surface is capped with one disc for each boundary circle; neither Tau Ceti
nor Mathlib orients a sigma type, which would reduce this to two pieces.

Unlike `glue`, no piece need be injective: the hypothesis with `k = l` already says that the
orientation carried along `f k` depends only on the point of `X`.

The construction and its proofs follow those of `TauCeti.Manifold.Orientation.glue`,
`TauCeti.Manifold.Orientation.isOrientationPreservingAt_glue_left` and
`TauCeti.Manifold.Orientation.eq_glue_iff`: the tangent orientation at a point of `X` is carried
from a chosen preimage, the hypothesis makes it independent of the choice, and it is locally
constant by `IsLocalDiffeomorphAt.eventually_mapOrientation_eq`, so that
`TauCeti.Manifold.Orientation.ofVectorBundleOrientation` makes it an orientation.

A gluing often has one piece `f : A → X` and a family `g k : B → X` of pieces of one type, such
as the interior of a surface and its capping discs. `TauCeti.Manifold.Orientation.glueFamily`
glues these through `iGlue` over `Option κ`, so that its users need no family of types indexed
by the pieces, nor their manifold instances.

## Main definitions

* `TauCeti.Manifold.Orientation.iGlue`: the orientation glued from the orientations of the pieces.
* `TauCeti.Manifold.Orientation.glueFamily`: the orientation glued from one piece and a family of
  pieces of one type.

## Main results

* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_iGlue`: each `f k` preserves orientation
  from `o k` to the glued orientation.
* `TauCeti.Manifold.Orientation.eq_iGlue_iff`: this property characterizes the glued orientation.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_glueFamily_left`,
  `TauCeti.Manifold.Orientation.isOrientationPreservingAt_glueFamily_right`,
  `TauCeti.Manifold.Orientation.eq_glueFamily_iff`: the same for `glueFamily`.
* `TauCeti.Manifold.Orientation.map_orientationAt_eq_of_injective`,
  `TauCeti.Manifold.Orientation.map_orientationAt_eq_of_injective_of_pairwise_disjoint`: an
  injective piece, and a family of injective pieces with disjoint ranges, meet the hypotheses of
  `glueFamily` on pieces of the same kind.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in Mathematics
  218, Springer (2013), Chapter 15 (orientations, and their pullbacks along local
  diffeomorphisms).
-/

public section

noncomputable section

open Set Function Filter Module
open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [NeZero n]
  {κ : Type*} {M : κ → Type*} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I 1 (M k)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {ι : Type*} [Fintype ι] {f : ∀ k, M k → X}
  (hf : ∀ k, IsLocalDiffeomorph I I n (f k))
  (hcov : ⋃ k, range (f k) = univ) (o : ∀ k, Orientation I (M k) ι)

/-- The tangent orientation of `X` at `f k x`, carried from `o k` by the derivative of `f k`. -/
private def iCarry (k : κ) (x : M k) : _root_.Orientation ℝ (TangentSpace I (f k x)) ι :=
  _root_.Orientation.map ι ((hf k x).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
    ((o k).orientationAt x)

/-- The tangent orientation of `X` at `p`, carried from a chosen preimage of `p`. -/
private def iGlueAt (p : X) : _root_.Orientation ℝ (TangentSpace I p) ι :=
  -- The tangent spaces of `X` are all the model space, so the orientation at `f k x` is one at `p`.
  have hp := mem_iUnion.1 (hcov ▸ mem_univ p)
  iCarry hf o hp.choose (mem_range.1 hp.choose_spec).choose

variable {o}
  (h : ∀ k l (x : M k) (y : M l), f k x = f l y →
    _root_.Orientation.map ι ((hf k x).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        ((o k).orientationAt x) =
      _root_.Orientation.map ι ((hf l y).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        ((o l).orientationAt y))

omit [IsManifold I 1 X] in
include h in
private theorem iGlueAt_apply (k : κ) (x : M k) : iGlueAt hf hcov o (f k x) = iCarry hf o k x := by
  have hp := mem_iUnion.1 (hcov ▸ mem_univ (f k x))
  exact h _ _ _ _ (mem_range.1 hp.choose_spec).choose_spec

variable [Nonempty κ]

open Classical in
/-- **Gluing an orientation from a family of pieces.** Let `f k : M k → X`, `k : κ` with `κ`
nonempty, be `C^n` local diffeomorphisms, `n ≠ 0`, whose ranges cover `X`, and let `o k` orient
`M k`. If at any `x : M k` and `y : M l` with `f k x = f l y` the derivatives of `f k` and `f l`
carry the tangent orientations of `o k` and `o l` to the same orientation, then `X` carries the
orientation whose tangent orientation is carried from `o k` along `f k` for every `k`
(`TauCeti.Manifold.Orientation.isOrientationPreservingAt_iGlue`). -/
def iGlue : Orientation I X ι :=
  -- The model orientation only selects a representative lift, which the quotient forgets.
  have hι := (o (Classical.arbitrary κ)).card_eq
  ofVectorBundleOrientation
    (((finBasisOfFinrankEq ℝ E hι.symm).reindex (Fintype.equivFin ι).symm).orientation) hι
    ⟨iGlueAt hf hcov o, fun b ↦ by
      -- Near the image of a point of `M k`, the tangent orientations are carried from `o k` by a
      -- local diffeomorphism, so they are locally constant.
      obtain ⟨k, x, rfl⟩ := mem_iUnion.1 (hcov ▸ mem_univ b)
      exact (hf k x).eventually_mapOrientation_eq (o k) (iGlueAt hf hcov o)
        (.of_forall fun x' ↦ ⟨(hf k x').mfderivToContinuousLinearEquiv (NeZero.ne n), rfl,
          (iGlueAt_apply hf hcov h k x').symm⟩)⟩

/-- Each `f k` preserves orientation from `o k` to the glued orientation. -/
theorem isOrientationPreservingAt_iGlue (k : κ) (x : M k) :
    IsOrientationPreservingAt (o k) (iGlue hf hcov h) (f k) x := by
  refine (isOrientationPreservingAt_iff_of_coe_eq _ _ _ x
    ((hf k x).mfderivToContinuousLinearEquiv (NeZero.ne n))
    ((hf k x).mfderivToContinuousLinearEquiv_coe _)).2 ?_
  rw [iGlue, orientationAt_ofVectorBundleOrientation]
  exact (iGlueAt_apply hf hcov h k x).symm

/-- **The glued orientation is characterized by the pieces.** An orientation of `X` is the glued
orientation exactly when every `f k` preserves orientation from `o k` to it, at every point. -/
theorem eq_iGlue_iff {o' : Orientation I X ι} :
    o' = iGlue hf hcov h ↔ ∀ k x, IsOrientationPreservingAt (o k) o' (f k) x := by
  refine ⟨?_, fun ho ↦ ?_⟩
  · rintro rfl
    exact isOrientationPreservingAt_iGlue hf hcov h
  ext p
  obtain ⟨k, x, rfl⟩ := mem_iUnion.1 (hcov ▸ mem_univ p)
  exact (ho k x).orientationAt_eq (isOrientationPreservingAt_iGlue hf hcov h k x)

end TauCeti.Manifold.Orientation

/-! ### Injective pieces -/

namespace TauCeti.Manifold.Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [NeZero n] {κ : Type*}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- An injective local diffeomorphism `f` carries an orientation `o` of `M` to one tangent
orientation at each point of its range. This is the hypothesis of `glueFamily` on its single piece
taken twice. -/
theorem map_orientationAt_eq_of_injective {f : M → X} (hf : IsLocalDiffeomorph I I n f)
    (o : Orientation I M ι) (hinj : Injective f) (x y : M) (h : f x = f y) :
    _root_.Orientation.map ι ((hf x).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        (o.orientationAt x) =
      _root_.Orientation.map ι ((hf y).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        (o.orientationAt y) := by
  obtain rfl := hinj h
  rfl

/-- Injective local diffeomorphisms `g k` with pairwise disjoint ranges carry orientations `o k`
of `M` to one tangent orientation at each point of the union of their ranges. This is the
hypothesis of `glueFamily` on two pieces of its family. -/
theorem map_orientationAt_eq_of_injective_of_pairwise_disjoint {g : κ → M → X}
    (hg : ∀ k, IsLocalDiffeomorph I I n (g k)) (o : κ → Orientation I M ι)
    (hinj : ∀ k, Injective (g k))
    (hdisj : Pairwise fun k l ↦ Disjoint (range (g k)) (range (g l)))
    (k l : κ) (x y : M) (h : g k x = g l y) :
    _root_.Orientation.map ι ((hg k x).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        ((o k).orientationAt x) =
      _root_.Orientation.map ι ((hg l y).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        ((o l).orientationAt y) := by
  obtain rfl : k = l := by_contra fun hkl ↦ (hdisj hkl).ne_of_mem ⟨x, rfl⟩ ⟨y, rfl⟩ h
  exact map_orientationAt_eq_of_injective (hg k) (o k) (hinj k) x y h

end TauCeti.Manifold.Orientation

/-! ### One piece and a family of pieces of a common type -/

namespace TauCeti.Manifold.Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [NeZero n] {κ : Type*}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {ι : Type*} [Fintype ι]

universe u

variable {A B : Type u} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]

variable (A B κ) in
/-- The pieces of `glueFamily`, indexed by `Option κ`: `A` for `none`, and `B` for each `some k`. -/
private def familyPiece : Option κ → Type u
  | none => A
  | some _ => B

private instance instTopologicalSpaceFamilyPiece : ∀ k, TopologicalSpace (familyPiece κ A B k)
  | none => inferInstanceAs (TopologicalSpace A)
  | some _ => inferInstanceAs (TopologicalSpace B)

private instance instChartedSpaceFamilyPiece : ∀ k, ChartedSpace H (familyPiece κ A B k)
  | none => inferInstanceAs (ChartedSpace H A)
  | some _ => inferInstanceAs (ChartedSpace H B)

private instance instIsManifoldFamilyPiece : ∀ k, IsManifold I 1 (familyPiece κ A B k)
  | none => inferInstanceAs (IsManifold I 1 A)
  | some _ => inferInstanceAs (IsManifold I 1 B)

variable {f : A → X} {g : κ → B → X}

/-- The maps of the pieces of `glueFamily`. -/
private def familyMap (f : A → X) (g : κ → B → X) : ∀ k, familyPiece κ A B k → X
  | none => f
  | some k => g k

variable (hf : IsLocalDiffeomorph I I n f) (hg : ∀ k, IsLocalDiffeomorph I I n (g k))

omit [FiniteDimensional ℝ E] [NeZero n] [IsManifold I 1 X] [IsManifold I 1 A] [IsManifold I 1 B] in
include hf hg in
private theorem isLocalDiffeomorph_familyMap :
    ∀ k, IsLocalDiffeomorph I I n (familyMap (κ := κ) f g k)
  | none => hf
  | some k => hg k

variable (hcov : range f ∪ ⋃ k, range (g k) = univ)

omit [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] in
include hcov in
private theorem iUnion_range_familyMap : ⋃ k, range (familyMap f g k) = univ := by
  refine eq_univ_of_forall fun p ↦ mem_iUnion.2 ?_
  rcases (hcov ▸ mem_univ p : p ∈ range f ∪ ⋃ k, range (g k)) with hp | hp
  · exact ⟨none, hp⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    exact ⟨some k, hk⟩

/-- The orientations of the pieces of `glueFamily`. -/
private def familyOrientation (oA : Orientation I A ι) (oB : κ → Orientation I B ι) :
    ∀ k, Orientation I (familyPiece κ A B k) ι
  | none => oA
  | some k => oB k

variable {oA : Orientation I A ι} {oB : κ → Orientation I B ι}
  (hff : ∀ x y, f x = f y →
    _root_.Orientation.map ι ((hf x).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        (oA.orientationAt x) =
      _root_.Orientation.map ι ((hf y).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        (oA.orientationAt y))
  (hfg : ∀ k x y, f x = g k y →
    _root_.Orientation.map ι ((hf x).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        (oA.orientationAt x) =
      _root_.Orientation.map ι ((hg k y).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        ((oB k).orientationAt y))
  (hgg : ∀ k l x y, g k x = g l y →
    _root_.Orientation.map ι ((hg k x).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        ((oB k).orientationAt x) =
      _root_.Orientation.map ι ((hg l y).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        ((oB l).orientationAt y))

omit [IsManifold I 1 X] in
include hff hfg hgg in
private theorem map_orientationAt_familyMap (k l : Option κ) (x : familyPiece κ A B k)
    (y : familyPiece κ A B l) (h : familyMap f g k x = familyMap f g l y) :
    _root_.Orientation.map ι
        ((isLocalDiffeomorph_familyMap hf hg k x).mfderivToContinuousLinearEquiv
          (NeZero.ne n)).toLinearEquiv ((familyOrientation oA oB k).orientationAt x) =
      _root_.Orientation.map ι
        ((isLocalDiffeomorph_familyMap hf hg l y).mfderivToContinuousLinearEquiv
          (NeZero.ne n)).toLinearEquiv ((familyOrientation oA oB l).orientationAt y) := by
  rcases k with _ | k <;> rcases l with _ | l
  · exact hff x y h
  · exact hfg l x y h
  · exact (hfg k y x h.symm).symm
  · exact hgg k l x y h

/-- **Gluing an orientation from one piece and a family of pieces of a common type.** Let
`f : A → X` and `g k : B → X`, `k : κ`, be `C^n` local diffeomorphisms, `n ≠ 0`, whose ranges
cover `X`, and let `oA` orient `A` and `oB k` orient `B`. If any two of these maps, the same map
taken twice included, carry their orientations to the same tangent orientation wherever they
meet, then `X` carries the orientation for which `f` preserves orientation from `oA`
(`TauCeti.Manifold.Orientation.isOrientationPreservingAt_glueFamily_left`) and each `g k` from
`oB k` (`TauCeti.Manifold.Orientation.isOrientationPreservingAt_glueFamily_right`). It is `iGlue`
over `Option κ`, given without a family of types indexed by the pieces; `κ` may be empty. -/
def glueFamily : Orientation I X ι :=
  iGlue (isLocalDiffeomorph_familyMap hf hg) (iUnion_range_familyMap hcov)
    (o := familyOrientation oA oB) (map_orientationAt_familyMap hf hg hff hfg hgg)

private theorem glueFamily_def :
    glueFamily hf hg hcov hff hfg hgg =
      iGlue (isLocalDiffeomorph_familyMap hf hg) (iUnion_range_familyMap hcov)
        (o := familyOrientation oA oB) (map_orientationAt_familyMap hf hg hff hfg hgg) :=
  (rfl)

/-- The map `f` preserves orientation from `oA` to the glued orientation. -/
theorem isOrientationPreservingAt_glueFamily_left (x : A) :
    IsOrientationPreservingAt oA (glueFamily hf hg hcov hff hfg hgg) f x := by
  rw [glueFamily_def]
  exact isOrientationPreservingAt_iGlue (isLocalDiffeomorph_familyMap hf hg)
    (iUnion_range_familyMap hcov) (map_orientationAt_familyMap hf hg hff hfg hgg) none x

/-- Each map `g k` preserves orientation from `oB k` to the glued orientation. -/
theorem isOrientationPreservingAt_glueFamily_right (k : κ) (y : B) :
    IsOrientationPreservingAt (oB k) (glueFamily hf hg hcov hff hfg hgg) (g k) y := by
  rw [glueFamily_def]
  exact isOrientationPreservingAt_iGlue (isLocalDiffeomorph_familyMap hf hg)
    (iUnion_range_familyMap hcov) (map_orientationAt_familyMap hf hg hff hfg hgg) (some k) y

/-- **The orientation glued from one piece and a family is characterized by the pieces.** An
orientation of `X` is `glueFamily` exactly when `f` preserves orientation from `oA` and every
`g k` from `oB k`, at every point. -/
theorem eq_glueFamily_iff {o' : Orientation I X ι} :
    o' = glueFamily hf hg hcov hff hfg hgg ↔
      (∀ x, IsOrientationPreservingAt oA o' f x) ∧
        ∀ k y, IsOrientationPreservingAt (oB k) o' (g k) y := by
  rw [glueFamily_def, eq_iGlue_iff]
  exact ⟨fun h ↦ ⟨h none, fun k ↦ h (some k)⟩, fun ⟨hl, hr⟩ k ↦ k.rec hl hr⟩

end TauCeti.Manifold.Orientation
