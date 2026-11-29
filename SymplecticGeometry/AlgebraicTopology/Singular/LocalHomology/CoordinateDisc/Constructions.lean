/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CoordinateDisc.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import SymplecticGeometry.Geometry.Manifold.Complex.FundamentalClass

/-!
# Constructions of coordinate discs

Smaller coordinate discs come from precomposing a coordinate disc
(`SymplecticGeometry.CoordinateDisc`) with the affine maps `z ↦ a + r z`, `r > 0`, of
the ball into itself, which preserve its canonical orientation since they are holomorphic
(`TauCeti.comap_complexHomologicalOrientation`). More generally, an orientation-preserving open
embedding into `M` of an open set of `ℂ`, precomposed with an orientation-preserving open
embedding of the ball into that set, such as an affine map, is a coordinate disc. A coordinate
disc whose image lies in an open set `U` is one of `U`, for the restriction of `o`
(`TauCeti.HomologicalOrientation.comap`).

When `M` is charted on `ℂ` itself, the orientation condition of a coordinate disc says that `o`
pulls back along it to the canonical orientation of the ball; the inclusion of the ball into `ℂ`
is an example.

## Main definitions

* `SymplecticGeometry.CoordinateDisc.affineBall`: the map `z ↦ a + r z` of the ball into an open
  set of `ℂ` that contains its image.
* `SymplecticGeometry.CoordinateDisc.ofComp`: the coordinate disc `g ∘ f`, for an
  orientation-preserving open embedding `g` of an open set `U` of `ℂ` into `M` and an
  orientation-preserving open embedding `f` of the ball into `U`.
* `SymplecticGeometry.CoordinateDisc.comp`: a coordinate disc precomposed with an
  orientation-preserving open embedding of the ball into itself, the case `U = ball` of `ofComp`.
* `SymplecticGeometry.CoordinateDisc.scale`: the coordinate disc `z ↦ φ (r z)`, `0 < r ≤ 1`.
* `SymplecticGeometry.CoordinateDisc.restrict`: a coordinate disc with image in an open set `U`,
  as a coordinate disc of `U`.
* `SymplecticGeometry.CoordinateDisc.ofComapEq`: for `M` charted on `ℂ`, an open embedding of the
  ball along which `o` pulls back to the canonical orientation of the ball.
* `SymplecticGeometry.CoordinateDisc.subtypeVal`: the inclusion of the ball into `ℂ`, a coordinate
  disc of `ℂ` for its canonical orientation.

## Main results

* `SymplecticGeometry.CoordinateDisc.comap_affineBall_complexHomologicalOrientation`: the maps
  `z ↦ a + r z`, `r ≠ 0`, pull the canonical orientation of their codomain back to that of the
  ball.
* `SymplecticGeometry.CoordinateDisc.disc_scale`,
  `SymplecticGeometry.CoordinateDisc.openDisc_scale`,
  `SymplecticGeometry.CoordinateDisc.disc_scale_subset_openDisc`: the discs of `scale`.
* `SymplecticGeometry.CoordinateDisc.comap_eq_complexHomologicalOrientation`: when `M` is charted
  on `ℂ`, the orientation condition says that `o` pulls back to the canonical orientation of the
  ball.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7,
  where the first Chern number of a bundle over a surface is computed from trivializations over a
  disc and over its complement.
-/

public section

noncomputable section

open Module Topology TauCeti ComplexConjugate
open scoped Manifold

namespace SymplecticGeometry

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

namespace CoordinateDisc

variable {o : HomologicalOrientation M E 2} (φ : CoordinateDisc o)

/-! ### Smaller discs and restriction to an open set -/

/-- A point `a + r z`, for `z` in the ball of radius `2`, `r > 0` and `‖a‖ + 2 r ≤ 2`, lies in
the ball. -/
theorem add_mul_mem_ball {a : ℂ} {r : ℝ} (hr : 0 < r) (h : ‖a‖ + 2 * r ≤ 2) (z : ball) :
    a + r * (z : ℂ) ∈ ball :=
  mem_ball_iff.2 <| by
    calc ‖a + r * (z : ℂ)‖ ≤ ‖a‖ + r * ‖(z : ℂ)‖ := by
          simpa [norm_mul, abs_of_pos hr] using norm_add_le a (r * (z : ℂ))
      _ < ‖a‖ + r * 2 := by gcongr; exact mem_ball_iff.1 z.property
      _ ≤ 2 := by linarith

/-- The affine map `z ↦ a + r z` of the ball of radius `2` into an open set `V` of `ℂ` that
contains its image. For `V = ball`, `add_mul_mem_ball` gives the condition on the image. -/
def affineBall {V : TopologicalSpace.Opens ℂ} (a : ℂ) {r : ℝ}
    (h : ∀ z : ball, a + r * (z : ℂ) ∈ V) : ball → V :=
  fun z ↦ ⟨a + r * z, h z⟩

@[simp]
theorem coe_affineBall_apply {V : TopologicalSpace.Opens ℂ} (a : ℂ) {r : ℝ}
    (h : ∀ z : ball, a + r * (z : ℂ) ∈ V) (z : ball) :
    (affineBall a h z : ℂ) = a + r * z :=
  (rfl)

private theorem subtypeVal_comp_affineBall {V : TopologicalSpace.Opens ℂ} (a : ℂ) {r : ℝ}
    (h : ∀ z : ball, a + r * (z : ℂ) ∈ V) (hr : r ≠ 0) :
    Subtype.val ∘ affineBall a h =
      Diffeomorph.smulAdd 1 (r : ℂ) a (Complex.ofReal_ne_zero.2 hr) ∘ Subtype.val := by
  ext z
  simp [add_comm]

theorem isOpenEmbedding_affineBall {V : TopologicalSpace.Opens ℂ} (a : ℂ) {r : ℝ}
    (h : ∀ z : ball, a + r * (z : ℂ) ∈ V) (hr : r ≠ 0) :
    IsOpenEmbedding (affineBall a h) :=
  (IsOpenEmbedding.of_comp_iff _ V.isOpenEmbedding').1 <| by
    rw [subtypeVal_comp_affineBall a h hr]
    exact (Diffeomorph.smulAdd 1 (r : ℂ) a
      (Complex.ofReal_ne_zero.2 hr)).toHomeomorph.isOpenEmbedding.comp ball.isOpenEmbedding'

/-- The affine map `z ↦ a + r z`, `r ≠ 0`, of the ball into an open set `V` of `ℂ` pulls the
canonical orientation of `V` back to that of the ball. -/
theorem comap_affineBall_complexHomologicalOrientation {V : TopologicalSpace.Opens ℂ} (a : ℂ)
    {r : ℝ} (h : ∀ z : ball, a + r * (z : ℂ) ∈ V) (hr : r ≠ 0) :
    (complexHomologicalOrientation V).comap (isOpenEmbedding_affineBall a h hr) =
      complexHomologicalOrientation ball :=
  let T := Diffeomorph.smulAdd 1 (r : ℂ) a (Complex.ofReal_ne_zero.2 hr)
  comap_complexHomologicalOrientation_of_comp_eq _ T.toHomeomorph.isOpenEmbedding
    T.isLocalDiffeomorph (subtypeVal_comp_affineBall a h hr)

/-- Let `g` be an open embedding of an open set `U` of `ℂ` into `M` that carries the canonical
orientation of `U` to `o` at every point, and `f` an open embedding of the ball into `U` that
pulls the canonical orientation of `U` back to that of the ball. Then `z ↦ g (f z)` is a
coordinate disc. -/
def ofComp {U : TopologicalSpace.Opens ℂ} (g : U → M) (hg : IsOpenEmbedding g)
    (hgo : ∀ w, hg.localOrientationEquiv w 2 (complexHomologicalOrientation U w) = o (g w))
    (f : ball → U) (hf : IsOpenEmbedding f)
    (h : (complexHomologicalOrientation U).comap hf = complexHomologicalOrientation ball) :
    CoordinateDisc o where
  toFun z := g (f z)
  isOpenEmbedding' := hg.comp hf
  localOrientationEquiv_apply' z := by
    have h' := HomologicalOrientation.localOrientationEquiv_comap_apply
      (complexHomologicalOrientation U) hf z
    rw [h] at h'
    rw [← IsOpenEmbedding.localOrientationEquiv_trans hf hg, Equiv.trans_apply, h', hgo]

@[simp]
theorem ofComp_apply {U : TopologicalSpace.Opens ℂ} (g : U → M) (hg : IsOpenEmbedding g)
    (hgo : ∀ w, hg.localOrientationEquiv w 2 (complexHomologicalOrientation U w) = o (g w))
    (f : ball → U) (hf : IsOpenEmbedding f)
    (h : (complexHomologicalOrientation U).comap hf = complexHomologicalOrientation ball)
    (z : ball) : ofComp g hg hgo f hf h z = g (f z) :=
  (rfl)

/-- Precomposing a coordinate disc with an open embedding of the ball into itself that preserves
its canonical orientation gives a coordinate disc. -/
def comp (f : ball → ball) (hf : IsOpenEmbedding f)
    (h : (complexHomologicalOrientation ball).comap hf = complexHomologicalOrientation ball) :
    CoordinateDisc o :=
  ofComp φ φ.isOpenEmbedding φ.localOrientationEquiv_apply f hf h

@[simp]
theorem comp_apply (f : ball → ball) (hf : IsOpenEmbedding f)
    (h : (complexHomologicalOrientation ball).comap hf = complexHomologicalOrientation ball)
    (z : ball) : φ.comp f hf h z = φ (f z) :=
  (rfl)

/-- A point `r z`, for `z` in the ball of radius `2` and `0 ≤ r ≤ 1`, lies in the ball. -/
theorem ofReal_mul_mem_ball {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (z : ball) :
    (r : ℂ) * z ∈ ball :=
  mem_ball_iff.2 <| by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    nlinarith [mem_ball_iff.1 z.property, norm_nonneg (z : ℂ)]

/-- The coordinate disc `z ↦ φ (r z)`, for `0 < r ≤ 1`: its closed and open discs are the images
under `φ` of those of radius `r` (`disc_scale`, `openDisc_scale`). -/
def scale (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : CoordinateDisc o :=
  φ.comp (affineBall 0 fun z ↦ by simpa using ofReal_mul_mem_ball hr.le hr1 z)
    (isOpenEmbedding_affineBall _ _ hr.ne')
    (comap_affineBall_complexHomologicalOrientation _ _ hr.ne')

@[simp]
theorem scale_apply (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (z : ball) :
    φ.scale r hr hr1 z = φ ⟨r * z, ofReal_mul_mem_ball hr.le hr1 z⟩ := by
  rw [scale, comp_apply]
  congr 1
  ext
  rw [coe_affineBall_apply, zero_add]

/-- For `ρ < 2`, the image under `φ.scale r` of the points of norm at most `ρ` is the image
under `φ` of the points of norm at most `r * ρ`. -/
theorem image_scale_setOf_norm_le (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) {ρ : ℝ} (hρ : ρ < 2) :
    φ.scale r hr hr1 '' {z | ‖(z : ℂ)‖ ≤ ρ} = φ '' {w | ‖(w : ℂ)‖ ≤ r * ρ} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ?_, (φ.scale_apply r hr hr1 z).symm⟩
    simpa [abs_of_pos hr] using mul_le_mul_of_nonneg_left hz hr.le
  · rintro ⟨w, hw, rfl⟩
    have h : ‖(w : ℂ) / r‖ ≤ ρ := by
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀' hr]
    refine ⟨⟨(w : ℂ) / r, mem_ball_iff.2 (h.trans_lt hρ)⟩, h, ?_⟩
    rw [scale_apply]
    congr 1
    ext
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')

/-- For `ρ ≤ 2`, the image under `φ.scale r` of the points of norm less than `ρ` is the image
under `φ` of the points of norm less than `r * ρ`. -/
theorem image_scale_setOf_norm_lt (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) {ρ : ℝ} (hρ : ρ ≤ 2) :
    φ.scale r hr hr1 '' {z | ‖(z : ℂ)‖ < ρ} = φ '' {w | ‖(w : ℂ)‖ < r * ρ} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ?_, (φ.scale_apply r hr hr1 z).symm⟩
    simpa [abs_of_pos hr] using mul_lt_mul_of_pos_left hz hr
  · rintro ⟨w, hw, rfl⟩
    have h : ‖(w : ℂ) / r‖ < ρ := by
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀' hr]
    refine ⟨⟨(w : ℂ) / r, mem_ball_iff.2 (h.trans_le hρ)⟩, h, ?_⟩
    rw [scale_apply]
    congr 1
    ext
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')

/-- The closed disc of `φ.scale r` is the image under `φ` of the closed disc of radius `r`. -/
theorem disc_scale (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (φ.scale r hr hr1).disc = φ '' {z | ‖(z : ℂ)‖ ≤ r} := by
  rw [disc_def, image_scale_setOf_norm_le φ r hr hr1 one_lt_two, mul_one]

/-- The open disc of `φ.scale r` is the image under `φ` of the open disc of radius `r`. -/
theorem openDisc_scale (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (φ.scale r hr hr1).openDisc = φ '' {z | ‖(z : ℂ)‖ < r} := by
  rw [openDisc_def, image_scale_setOf_norm_lt φ r hr hr1 one_le_two, mul_one]

/-- For `r < 1`, the closed disc of `φ.scale r` lies in the open disc of `φ`. -/
theorem disc_scale_subset_openDisc (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (φ.scale r hr hr1.le).disc ⊆ φ.openDisc := by
  rw [disc_scale, openDisc_def]
  exact Set.image_mono fun _ hz ↦ lt_of_le_of_lt hz hr1

/-- The angular coordinate of `φ` at the point `ζ` of the boundary circle of `φ.scale r` is
`ζ`. -/
@[simp]
theorem phase_boundaryCircle_scale (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (ζ : Circle) :
    φ.phase ((φ.scale r hr hr1).boundaryCircle ζ) = ζ := by
  rw [boundaryCircle_apply, scale_apply]
  exact φ.phase_apply_of_coe_eq_mul hr rfl

/-- A coordinate disc whose image lies in an open set `U`, as a coordinate disc of `U` for the
restriction of the orientation. -/
def restrict (U : TopologicalSpace.Opens M) (hU : Set.range φ ⊆ U) :
    CoordinateDisc (o.comap U.isOpenEmbedding') where
  toFun z := ⟨φ z, hU (Set.mem_range_self z)⟩
  isOpenEmbedding' := (IsOpenEmbedding.of_comp_iff _ U.isOpenEmbedding').1
    φ.isOpenEmbedding
  localOrientationEquiv_apply' z := by
    apply (U.isOpenEmbedding'.localOrientationEquiv _ 2).injective
    rw [HomologicalOrientation.localOrientationEquiv_comap_apply, ← Equiv.trans_apply,
      IsOpenEmbedding.localOrientationEquiv_trans]
    exact φ.localOrientationEquiv_apply z

@[simp]
theorem coe_restrict_apply (U : TopologicalSpace.Opens M) (hU : Set.range φ ⊆ U) (z : ball) :
    (φ.restrict U hU z : M) = φ z :=
  (rfl)
end CoordinateDisc

/-! ### Surfaces charted on `ℂ` -/

namespace CoordinateDisc

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  {o : HomologicalOrientation M ℂ 2}

/-- For a surface charted on `ℂ`, the orientation condition of a coordinate disc says that `o`
pulls back along it to the canonical orientation of the ball. -/
theorem comap_eq_complexHomologicalOrientation (φ : CoordinateDisc o) :
    o.comap φ.isOpenEmbedding = complexHomologicalOrientation ball := by
  ext z : 1
  rw [HomologicalOrientation.comap_apply, φ.complexHomologicalOrientation_apply]

/-- For a surface charted on `ℂ`, an open embedding of the ball along which `o` pulls back to the
canonical orientation of the ball is a coordinate disc. -/
def ofComapEq (f : ball → M) (hf : IsOpenEmbedding f)
    (h : o.comap hf = complexHomologicalOrientation ball) : CoordinateDisc o where
  toFun := f
  isOpenEmbedding' := hf
  localOrientationEquiv_apply' z := by
    rw [← h, HomologicalOrientation.localOrientationEquiv_comap_apply]

@[simp]
theorem coe_ofComapEq (f : ball → M) (hf : IsOpenEmbedding f)
    (h : o.comap hf = complexHomologicalOrientation ball) : ⇑(ofComapEq f hf h) = f :=
  (rfl)

/-- The inclusion of the ball of radius `2` into `ℂ`, a coordinate disc of `ℂ` for its canonical
orientation. -/
def subtypeVal : CoordinateDisc (complexHomologicalOrientation ℂ) :=
  ofComapEq Subtype.val ball.isOpen.isOpenEmbedding_subtypeVal
    (comap_subtypeVal_complexHomologicalOrientation _)

@[simp]
theorem coe_subtypeVal : ⇑subtypeVal = (Subtype.val : ball → ℂ) :=
  (rfl)

@[simp]
theorem disc_subtypeVal : subtypeVal.disc = Metric.closedBall 0 1 := by
  ext w
  simp only [mem_disc_iff, coe_subtypeVal, Subtype.exists, exists_and_left, exists_prop,
    exists_eq_right_right, mem_closedBall_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_ball_of_norm_le_one h⟩⟩

@[simp]
theorem openDisc_subtypeVal : subtypeVal.openDisc = Metric.ball 0 1 := by
  ext w
  simp only [mem_openDisc_iff, coe_subtypeVal, Subtype.exists, exists_and_left, exists_prop,
    exists_eq_right_right, mem_ball_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_ball_of_norm_le_one h.le⟩⟩

end CoordinateDisc
end SymplecticGeometry

end
