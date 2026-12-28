/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Geometry.Manifold.Corners.Depth

/-!
# The corner ball as an open subset of the quadrant

Let `ι` be a finite type and `F` a finite-dimensional real normed space, with
`Nat.card ι + finrank ℝ F = n`. The corner ball `TauCeti.cornerBall ι F δ`, that is
`[0, δ)^ι × B(0, δ)`, is an open subset of the quadrant `EuclideanQuadrant n`, the model of
manifolds with corners, in a way that keeps the depth of its points.

* `SymplecticGeometry.cornerBallQuadrantHomeomorph`: an affine homeomorphism
  `(ι → ℝ) × F ≃ₜ ℝ^n` that keeps the coordinates in `ι` as they are, at the indices
  `cornerBallQuadrantIndex hn (.inl i)`, and reads the vector of `F` in the linear coordinates
  `toEuclidean`, shifted by a constant so that they are positive on the ball `B(0, δ)`.
* `SymplecticGeometry.cornerBallToQuadrant`: its restriction to the corner ball, a map into the
  quadrant, which is an open embedding (`SymplecticGeometry.isOpenEmbedding_cornerBallToQuadrant`).
* `SymplecticGeometry.natCard_coord_eq_zero_cornerBallToQuadrant`: the image of a point `p`
  has as many vanishing coordinates as `p` has vanishing coordinates in `ι`, so its depth in
  the quadrant model `𝓡c n` is that number (`SymplecticGeometry.depthAt_cornerBallToQuadrant`).

This lets a charted space modelled on the quadrant be built from charts onto corner balls,
such as those of `TauCeti.exists_homeomorph_cornerBall_of_injOn`.
-/

public section

open Set Metric Module

open scoped Manifold

namespace SymplecticGeometry

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ}

variable (ι F) in
/-- A numbering of the coordinates of `(ι → ℝ) × ℝ^(finrank ℝ F)` by `Fin n`, when
`Nat.card ι + finrank ℝ F = n`. -/
noncomputable def cornerBallQuadrantIndex (hn : Nat.card ι + finrank ℝ F = n) :
    ι ⊕ Fin (finrank ℝ F) ≃ Fin n :=
  Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hn)

variable (F) in
/-- The shift of the coordinates of `F` that makes them positive on the ball `B(0, δ)`. -/
noncomputable def cornerBallQuadrantShift (δ : ℝ) : ℝ :=
  ‖(toEuclidean (E := F) : F →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)))‖ * δ + 1

/-- The coordinates of `F`, shifted by `cornerBallQuadrantShift F δ`, are positive on the ball
`B(0, δ)`. -/
theorem toEuclidean_add_cornerBallQuadrantShift_pos {δ : ℝ} {v : F} (hv : ‖v‖ < δ)
    (k : Fin (finrank ℝ F)) : 0 < toEuclidean v k + cornerBallQuadrantShift F δ := by
  set L := (toEuclidean (E := F) : F →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)))
  have h1 : |toEuclidean v k| ≤ ‖toEuclidean v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (toEuclidean v) k
  have h2 : ‖toEuclidean v‖ ≤ ‖L‖ * δ :=
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))
  rw [cornerBallQuadrantShift]
  linarith [neg_abs_le (toEuclidean v k)]

variable (ι F) in
/-- The affine homeomorphism `(ι → ℝ) × F ≃ₜ ℝ^n` that keeps the coordinates in `ι` and reads
the vector of `F` in the coordinates `toEuclidean`, shifted by
`cornerBallQuadrantShift F δ`; the coordinates are numbered by `cornerBallQuadrantIndex ι F hn`. -/
noncomputable def cornerBallQuadrantHomeomorph (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ) :
    (ι → ℝ) × F ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun s := WithLp.toLp 2 fun j ↦ Sum.elim s.1
    (fun k ↦ toEuclidean s.2 k + cornerBallQuadrantShift F δ)
    ((cornerBallQuadrantIndex ι F hn).symm j)
  invFun y := (fun i ↦ y (cornerBallQuadrantIndex ι F hn (.inl i)),
    toEuclidean.symm (WithLp.toLp 2 fun k ↦
      y (cornerBallQuadrantIndex ι F hn (.inr k)) - cornerBallQuadrantShift F δ))
  left_inv s := by
    ext i
    · simp
    · simp
  right_inv y := by
    ext j
    obtain ⟨x, rfl⟩ := (cornerBallQuadrantIndex ι F hn).surjective j
    cases x <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    cases (cornerBallQuadrantIndex ι F hn).symm j with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr k => simp only [Sum.elim_inr]; fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem cornerBallQuadrantHomeomorph_apply_inl (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ)
    (s : (ι → ℝ) × F) (i : ι) :
    cornerBallQuadrantHomeomorph ι F hn δ s (cornerBallQuadrantIndex ι F hn (.inl i)) = s.1 i := by
  simp [cornerBallQuadrantHomeomorph]

@[simp]
theorem cornerBallQuadrantHomeomorph_apply_inr (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ)
    (s : (ι → ℝ) × F) (k : Fin (finrank ℝ F)) :
    cornerBallQuadrantHomeomorph ι F hn δ s (cornerBallQuadrantIndex ι F hn (.inr k)) =
      toEuclidean s.2 k + cornerBallQuadrantShift F δ := by
  simp [cornerBallQuadrantHomeomorph]

@[simp]
theorem cornerBallQuadrantHomeomorph_symm_apply_fst (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : ι) :
    ((cornerBallQuadrantHomeomorph ι F hn δ).symm y).1 i =
      y (cornerBallQuadrantIndex ι F hn (.inl i)) :=
  (rfl)

@[simp]
theorem cornerBallQuadrantHomeomorph_symm_apply_snd (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ((cornerBallQuadrantHomeomorph ι F hn δ).symm y).2 =
      toEuclidean.symm (WithLp.toLp 2 fun k ↦
        y (cornerBallQuadrantIndex ι F hn (.inr k)) - cornerBallQuadrantShift F δ) :=
  (rfl)

/-- On `(ι → ℝ) × B(0, δ)`, the coordinates of `cornerBallQuadrantHomeomorph` that come from `F`
are positive. -/
theorem cornerBallQuadrantHomeomorph_apply_inr_pos (hn : Nat.card ι + finrank ℝ F = n)
    {δ : ℝ} {s : (ι → ℝ) × F} (hs : ‖s.2‖ < δ) (k : Fin (finrank ℝ F)) :
    0 < cornerBallQuadrantHomeomorph ι F hn δ s (cornerBallQuadrantIndex ι F hn (.inr k)) := by
  simpa using toEuclidean_add_cornerBallQuadrantShift_pos hs k

/-- A point of `(ι → ℝ) × B(0, δ)` is sent into the quadrant by `cornerBallQuadrantHomeomorph`
exactly when its coordinates in `ι` are nonnegative. -/
theorem cornerBallQuadrantHomeomorph_nonneg_iff (hn : Nat.card ι + finrank ℝ F = n)
    {δ : ℝ} {s : (ι → ℝ) × F} (hs : ‖s.2‖ < δ) :
    (∀ j, 0 ≤ cornerBallQuadrantHomeomorph ι F hn δ s j) ↔ ∀ i, 0 ≤ s.1 i := by
  refine ⟨fun h i ↦ by simpa using h (cornerBallQuadrantIndex ι F hn (.inl i)), fun h j ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (cornerBallQuadrantIndex ι F hn).surjective j
  cases x with
  | inl i => simpa using h i
  | inr k => exact (cornerBallQuadrantHomeomorph_apply_inr_pos hn hs k).le

variable (ι F) in
/-- The corner ball `[0, δ)^ι × B(0, δ)` as a subset of the quadrant `EuclideanQuadrant n`,
through `cornerBallQuadrantHomeomorph`. -/
noncomputable def cornerBallToQuadrant (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ) :
    TauCeti.cornerBall ι F δ → EuclideanQuadrant n := fun p ↦
  ⟨cornerBallQuadrantHomeomorph ι F hn δ p, (cornerBallQuadrantHomeomorph_nonneg_iff hn
    (by simpa using (TauCeti.mem_cornerBall.1 p.property).2)).2
    fun i ↦ ((TauCeti.mem_cornerBall.1 p.property).1 i).1⟩

@[simp]
theorem coe_cornerBallToQuadrant (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ)
    (p : TauCeti.cornerBall ι F δ) :
    (cornerBallToQuadrant ι F hn δ p).val =
      cornerBallQuadrantHomeomorph ι F hn δ p :=
  (rfl)

/-- The image of the corner ball in the quadrant: the points of the quadrant whose preimage under
`cornerBallQuadrantHomeomorph` lies in `(-∞, δ)^ι × B(0, δ)`. -/
theorem range_cornerBallToQuadrant (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ) :
    range (cornerBallToQuadrant ι F hn δ) = Subtype.val ⁻¹'
      (cornerBallQuadrantHomeomorph ι F hn δ '' ((univ.pi fun _ ↦ Iio δ) ×ˢ ball 0 δ)) := by
  ext q
  simp only [mem_range, mem_preimage, Homeomorph.image_eq_preimage_symm, mem_prod, mem_pi,
    mem_univ, forall_const, mem_Iio, mem_ball_zero_iff]
  constructor
  · rintro ⟨p, rfl⟩
    have hp := TauCeti.mem_cornerBall.1 p.property
    simpa [cornerBallToQuadrant] using ⟨fun i ↦ (hp.1 i).2, by simpa using hp.2⟩
  · rintro ⟨h1, h2⟩
    set s := (cornerBallQuadrantHomeomorph ι F hn δ).symm q.val
    have hq : cornerBallQuadrantHomeomorph ι F hn δ s = q.val :=
      (cornerBallQuadrantHomeomorph ι F hn δ).apply_symm_apply _
    have h0 := (cornerBallQuadrantHomeomorph_nonneg_iff hn h2).1 (hq ▸ q.property)
    refine ⟨⟨s, TauCeti.mem_cornerBall.2 ⟨fun i ↦ ⟨h0 i, h1 i⟩, by simpa using h2⟩⟩, ?_⟩
    ext1
    exact hq

/-- The corner ball `[0, δ)^ι × B(0, δ)` is an open subset of the quadrant
`EuclideanQuadrant n`, through `cornerBallToQuadrant`. -/
theorem isOpenEmbedding_cornerBallToQuadrant (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ) :
    Topology.IsOpenEmbedding (cornerBallToQuadrant ι F hn δ) := by
  refine ⟨((cornerBallQuadrantHomeomorph ι F hn δ).isEmbedding.comp .subtypeVal).codRestrict
    {x | ∀ i, 0 ≤ x i} fun p ↦ (cornerBallToQuadrant ι F hn δ p).property, ?_⟩
  rw [range_cornerBallToQuadrant]
  exact ((cornerBallQuadrantHomeomorph ι F hn δ).isOpenMap _
    ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Iio).prod isOpen_ball)).preimage
    continuous_subtypeVal

/-- The image of a point `p` of the corner ball in the quadrant has as many vanishing coordinates
as `p` has vanishing coordinates in `ι`. -/
theorem natCard_coord_eq_zero_cornerBallToQuadrant (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ)
    (p : TauCeti.cornerBall ι F δ) :
    Nat.card {j // (cornerBallToQuadrant ι F hn δ p).val j = 0} =
      Nat.card {i // (p : (ι → ℝ) × F).1 i = 0} := by
  have hp : ‖(p : (ι → ℝ) × F).2‖ < δ := by simpa using (TauCeti.mem_cornerBall.1 p.property).2
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun i ↦ ⟨cornerBallQuadrantIndex ι F hn (.inl i), by simpa using i.property⟩) ⟨?_, ?_⟩)
  · intro i i' h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  · rintro ⟨j, hj⟩
    obtain ⟨x, rfl⟩ := (cornerBallQuadrantIndex ι F hn).surjective j
    cases x with
    | inl i => exact ⟨⟨i, by simpa using hj⟩, rfl⟩
    | inr k =>
      exact absurd hj (cornerBallQuadrantHomeomorph_apply_inr_pos hn hp k).ne'

/-- In the quadrant model `𝓡c n`, the depth of the image of a point `p` of the corner ball is the
number of vanishing coordinates of `p` in `ι`. -/
theorem depthAt_cornerBallToQuadrant (hn : Nat.card ι + finrank ℝ F = n) (δ : ℝ)
    (p : TauCeti.cornerBall ι F δ) :
    (𝓡c n).depthAt ((𝓡c n) (cornerBallToQuadrant ι F hn δ p)) =
      Nat.card {i // (p : (ι → ℝ) × F).1 i = 0} := by
  rw [ModelWithCorners.depthAt_modelWithCornersEuclideanQuadrant (mem_range_self _),
    modelWithCornersEuclideanQuadrant_apply, natCard_coord_eq_zero_cornerBallToQuadrant]

end SymplecticGeometry

end
