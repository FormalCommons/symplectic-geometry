/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Topology.Circle.Loop
import SymplecticGeometry.Geometry.Manifold.Complex.FundamentalClass
import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
import SymplecticGeometry.Analysis.Normed.Module.Ball.Shell
import SymplecticGeometry.Topology.Sets.Annulus
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Coordinate discs of homologically oriented surfaces

Let `M` be a Hausdorff space charted on a finite-dimensional real normed space `E`, with a
homological orientation `o : TauCeti.HomologicalOrientation M E 2`. A *coordinate disc* of `M` is
an open embedding `φ` of the open ball of radius `2` of `ℂ` into `M` that carries the standard
orientation of `ℂ` to `o`. The ball and `M` have different models (`ℂ` and `E`), so pulling `o`
back along `φ` with `TauCeti.HomologicalOrientation.comap` is not available; instead the
orientation condition is stated point by point. At every `z` the excision isomorphism of `φ`
(`Topology.IsOpenEmbedding.localOrientationEquiv`) carries the local orientation at `z` of the
canonical orientation `TauCeti.complexHomologicalOrientation` of the ball to the local orientation
of `o` at `φ z`.

A coordinate disc has a closed disc `φ.disc = φ(B̄₁)`, which is compact, inside it an open disc
`φ.openDisc = φ(B₁)`, which is open, and a boundary circle `t ↦ φ(e^{2πit})`, which runs
counterclockwise in the chart, so that it is oriented as the boundary of the closed disc.

Complex conjugation maps the ball to itself and reverses its canonical orientation
(`TauCeti.comap_conj_complexHomologicalOrientation`). So a coordinate disc `φ` for `o` gives a
coordinate disc `φ.reverse = φ ∘ conj` for `-o`, with the same discs and with the boundary loop
run backwards.

The sibling files of this folder construct coordinate discs: `Constructions.lean` by
precomposition, scaling and restriction, `Chart.lean` from charts, and `Existence.lean` proves
that they exist.

## Main definitions

* `SymplecticGeometry.CoordinateDisc o`: the coordinate discs of `M` for `o`.
* `SymplecticGeometry.CoordinateDisc.ball`: the open ball of radius `2` of `ℂ`, as an open set.
  Its centre is the point `0 : ball` (`SymplecticGeometry.CoordinateDisc.coe_zero`).
* `SymplecticGeometry.CoordinateDisc.disc`, `SymplecticGeometry.CoordinateDisc.openDisc`: the
  images of the closed and of the open unit ball.
* `SymplecticGeometry.CoordinateDisc.boundaryCircle`: the unit circle of the chart, as a map
  `C(Circle, M)`.
* `SymplecticGeometry.CoordinateDisc.boundaryLoop`: the loop `t ↦ φ(e^{2πit})`.
* `SymplecticGeometry.CoordinateDisc.discContraction`: the radial contraction
  `(s, t) ↦ φ((1 - s) e^{2πit})` of the boundary loop inside the closed disc.
* `SymplecticGeometry.CoordinateDisc.coord`: the inverse of a coordinate disc on its range, as a
  map to `ℂ`.
* `SymplecticGeometry.CoordinateDisc.phase`: the angular coordinate `w / ‖w‖` of a coordinate
  disc, as a map to `Circle`.
* `SymplecticGeometry.CoordinateDisc.reverse`: the coordinate disc `φ ∘ conj` for `-o`.

## Main results

* `SymplecticGeometry.CoordinateDisc.isCompact_disc`,
  `SymplecticGeometry.CoordinateDisc.isOpen_openDisc`,
  `SymplecticGeometry.CoordinateDisc.openDisc_subset_disc`.
* `SymplecticGeometry.CoordinateDisc.phase_boundaryCircle`,
  `SymplecticGeometry.CoordinateDisc.contMDiffOn_phase`,
  `SymplecticGeometry.CoordinateDisc.contMDiffOn_coe_phase`: the angular coordinate is `ζ` at the
  point `ζ` of the boundary circle, and it is `Cⁿ` off the centre where the coordinate is, as a
  map to `Circle` and as a map to `ℂ`.
* `SymplecticGeometry.CoordinateDisc.disc_diff_openDisc`: the closed disc minus the open disc is
  the boundary circle.
* `SymplecticGeometry.CoordinateDisc.exists_image_annulus_subset`: an open set around the boundary
  circle contains the image of a thin annulus `1 - ε < ‖z‖ < 1 + ε`.
* `SymplecticGeometry.CoordinateDisc.apply_boundaryCircle_eq_of_continuousOn`: a map continuous on
  the image of `ρ < ‖z‖ ≤ 1` and constant on the points of `ρ < ‖z‖ < 1` with angular coordinate
  `ζ` takes the same value at the point `ζ` of the boundary circle.
* `SymplecticGeometry.CoordinateDisc.disc_reverse`,
  `SymplecticGeometry.CoordinateDisc.openDisc_reverse`,
  `SymplecticGeometry.CoordinateDisc.boundaryLoop_reverse`: reversal keeps the discs and reverses
  the boundary loop (`Path.symm`).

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

namespace CoordinateDisc

/-- The open ball of radius `2` about `0` in `ℂ`, as an open set. Coordinate discs are defined on
it, and it carries the canonical orientation `TauCeti.complexHomologicalOrientation ball`. -/
def ball : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball 0 2, Metric.isOpen_ball⟩

@[simp]
theorem coe_ball : (ball : Set ℂ) = Metric.ball 0 2 :=
  (rfl)

/-- The ball of radius `2` of `ℂ` is connected. -/
instance : ConnectedSpace ball :=
  Subtype.connectedSpace (by simpa [coe_ball] using Metric.isConnected_ball (by norm_num))

@[simp]
theorem mem_ball_iff {z : ℂ} : z ∈ ball ↔ ‖z‖ < 2 := by
  rw [← SetLike.mem_coe, coe_ball, mem_ball_zero_iff]

theorem mem_ball_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : z ∈ ball :=
  mem_ball_iff.2 (hz.trans_lt one_lt_two)

/-- For `s ≤ 2`, the points of the ball of radius `2` of norm less than `s` form, in `ℂ`, the
ball of radius `s` about `0`. -/
theorem image_val_setOfPred_norm_lt {s : ℝ} (hs : s ≤ 2) :
    ((↑) : ball → ℂ) '' {z | ‖(z : ℂ)‖ < s} = Metric.ball 0 s := by
  ext w
  refine ⟨fun ⟨z, hz, h⟩ ↦ h ▸ mem_ball_zero_iff.2 hz, fun hw ↦ ?_⟩
  have hw := mem_ball_zero_iff.1 hw
  exact ⟨⟨w, mem_ball_iff.2 (hw.trans_le hs)⟩, hw, rfl⟩

/-- For `s < 2`, the points of the ball of radius `2` of norm at most `s` form, in `ℂ`, the
closed ball of radius `s` about `0`. -/
theorem image_val_setOfPred_norm_le {s : ℝ} (hs : s < 2) :
    ((↑) : ball → ℂ) '' {z | ‖(z : ℂ)‖ ≤ s} = Metric.closedBall 0 s := by
  ext w
  refine ⟨fun ⟨z, hz, h⟩ ↦ h ▸ mem_closedBall_zero_iff.2 hz, fun hw ↦ ?_⟩
  have hw := mem_closedBall_zero_iff.1 hw
  exact ⟨⟨w, mem_ball_iff.2 (hw.trans_lt hs)⟩, hw, rfl⟩

/-- The centre `0` of the ball of radius `2`, as a point of the ball. Coordinate discs are
centred at the image of this point. -/
instance : Zero ball :=
  ⟨⟨0, mem_ball_of_norm_le_one (by simp)⟩⟩

@[simp, norm_cast]
theorem coe_zero : ((0 : ball) : ℂ) = 0 :=
  (rfl)

@[simp]
theorem mk_zero (h : (0 : ℂ) ∈ ball) : (⟨0, h⟩ : ball) = 0 :=
  (rfl)

theorem conj_mem_ball {z : ℂ} (hz : z ∈ ball) : conj z ∈ ball := by
  simpa using hz

/-- Complex conjugation, as a homeomorphism of the ball of radius `2`. -/
def conjBall : ball ≃ₜ ball :=
  Complex.conjCLE.toHomeomorph.subtype fun z ↦ by simp

@[simp]
theorem coe_conjBall_apply (z : ball) : (conjBall z : ℂ) = conj (z : ℂ) :=
  (rfl)

@[simp]
theorem conjBall_zero : conjBall 0 = 0 :=
  Subtype.ext (by simp)

@[simp]
theorem conjBall_conjBall (z : ball) : conjBall (conjBall z) = z :=
  Subtype.ext (by simp)

@[simp]
theorem symm_conjBall : conjBall.symm = conjBall :=
  Homeomorph.ext fun z ↦ conjBall.symm_apply_eq.2 (conjBall_conjBall z).symm

end CoordinateDisc

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

open CoordinateDisc in
/-- A **coordinate disc** of a surface `M` with a homological orientation `o`: an open embedding
of the ball of radius `2` of `ℂ` into `M` that is orientation-preserving, in the sense that at
every point `z` of the ball it carries the canonical local orientation of the ball at `z`
(`TauCeti.complexHomologicalOrientation`) to the local orientation `o (toFun z)`. -/
structure CoordinateDisc (o : HomologicalOrientation M E 2) where
  /-- The map from the ball of radius `2` of `ℂ`. -/
  toFun : ball → M
  /-- The map is an open embedding. -/
  isOpenEmbedding' : IsOpenEmbedding toFun
  /-- The map carries the canonical local orientations of the ball to those of `o`. -/
  localOrientationEquiv_apply' (z : ball) :
    isOpenEmbedding'.localOrientationEquiv z 2 (complexHomologicalOrientation ball z) =
      o (toFun z)

namespace CoordinateDisc

variable {o : HomologicalOrientation M E 2}

instance : FunLike (CoordinateDisc o) ball M where
  coe := toFun
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr

variable (φ : CoordinateDisc o)

@[simp]
theorem toFun_eq_coe : φ.toFun = φ :=
  (rfl)

@[simp]
theorem coe_mk (f : ball → M) (hf : IsOpenEmbedding f) (h) :
    ((⟨f, hf, h⟩ : CoordinateDisc o) : ball → M) = f :=
  (rfl)

/-- Two coordinate discs are equal when their maps are. -/
@[ext]
theorem ext {φ ψ : CoordinateDisc o} (h : ∀ z, φ z = ψ z) : φ = ψ :=
  DFunLike.ext _ _ h

theorem isOpenEmbedding : IsOpenEmbedding φ :=
  φ.isOpenEmbedding'

@[fun_prop]
theorem continuous : Continuous φ :=
  φ.isOpenEmbedding.continuous

theorem injective : Function.Injective φ :=
  φ.isOpenEmbedding.injective

/-- The orientation condition of a coordinate disc: the excision isomorphism of `φ` at `z` carries
the canonical local orientation of the ball at `z` to the local orientation of `o` at `φ z`. -/
@[simp]
theorem localOrientationEquiv_apply (z : ball) :
    φ.isOpenEmbedding.localOrientationEquiv z 2 (complexHomologicalOrientation ball z) = o (φ z) :=
  φ.localOrientationEquiv_apply' z

/-- The orientation condition of a coordinate disc, read on the ball: the canonical local
orientation of the ball at `z` is the one that corresponds to `o (φ z)`. -/
theorem complexHomologicalOrientation_apply (z : ball) :
    complexHomologicalOrientation ball z =
      (φ.isOpenEmbedding.localOrientationEquiv z 2).symm (o (φ z)) :=
  (Equiv.eq_symm_apply _).2 (φ.localOrientationEquiv_apply z)

/-! ### The closed and the open disc -/

/-- The closed disc of a coordinate disc: the image of the closed unit ball. -/
def disc : Set M :=
  φ '' {z | ‖(z : ℂ)‖ ≤ 1}

/-- The open disc of a coordinate disc: the image of the open unit ball. -/
def openDisc : Set M :=
  φ '' {z | ‖(z : ℂ)‖ < 1}

theorem disc_def : φ.disc = φ '' {z | ‖(z : ℂ)‖ ≤ 1} :=
  (rfl)

theorem openDisc_def : φ.openDisc = φ '' {z | ‖(z : ℂ)‖ < 1} :=
  (rfl)

theorem mem_disc_iff {x : M} : x ∈ φ.disc ↔ ∃ z : ball, ‖(z : ℂ)‖ ≤ 1 ∧ φ z = x :=
  Iff.rfl

theorem mem_openDisc_iff {x : M} : x ∈ φ.openDisc ↔ ∃ z : ball, ‖(z : ℂ)‖ < 1 ∧ φ z = x :=
  Iff.rfl

@[simp]
theorem apply_mem_disc_iff {z : ball} : φ z ∈ φ.disc ↔ ‖(z : ℂ)‖ ≤ 1 :=
  φ.injective.mem_set_image

@[simp]
theorem apply_mem_openDisc_iff {z : ball} : φ z ∈ φ.openDisc ↔ ‖(z : ℂ)‖ < 1 :=
  φ.injective.mem_set_image

/-- The centre of a coordinate disc lies in its open disc. -/
theorem apply_zero_mem_openDisc : φ 0 ∈ φ.openDisc :=
  φ.apply_mem_openDisc_iff.2 (by simp [coe_zero])

/-- For `ρ < 1`, the image under `φ` of the closed disc of radius `ρ` lies in the open disc
of `φ`. -/
theorem image_norm_le_subset_openDisc {ρ : ℝ} (hρ : ρ < 1) :
    φ '' {z | ‖(z : ℂ)‖ ≤ ρ} ⊆ φ.openDisc :=
  Set.image_subset_iff.2 fun _ hz ↦ φ.apply_mem_openDisc_iff.2 (hz.trans_lt hρ)

/-- The image of a closed ball of radius `ρ < 2` about the centre is compact. -/
theorem isCompact_image_closedBall {ρ : ℝ} (hρ : ρ < 2) :
    IsCompact (φ '' {z | ‖(z : ℂ)‖ ≤ ρ}) := by
  refine IsCompact.image ?_ φ.continuous
  rw [Subtype.isCompact_iff]
  convert isCompact_closedBall (0 : ℂ) ρ using 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
    mem_closedBall_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨mem_ball_iff.2 (h.trans_lt hρ), h⟩⟩

theorem isCompact_disc : IsCompact φ.disc :=
  φ.isCompact_image_closedBall one_lt_two

/-- The image of an open ball of radius `ρ` about the centre is open. -/
theorem isOpen_image_ball (ρ : ℝ) : IsOpen (φ '' {z | ‖(z : ℂ)‖ < ρ}) :=
  φ.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_subtypeVal.norm continuous_const)

/-- The image of an open annulus `a < ‖z‖ < b` about the centre is open. -/
theorem isOpen_image_annulus (a b : ℝ) : IsOpen (φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}) :=
  φ.isOpenEmbedding.isOpenMap _ <| by
    simpa only [coe_annulus, Set.preimage_ofPred_eq] using
      (annulus ℂ a b).isOpen.preimage continuous_subtypeVal

theorem isOpen_openDisc : IsOpen φ.openDisc :=
  φ.isOpen_image_ball 1

theorem openDisc_subset_disc : φ.openDisc ⊆ φ.disc :=
  Set.image_mono fun z (hz : ‖(z : ℂ)‖ < 1) ↦ hz.le

theorem disc_subset_range : φ.disc ⊆ Set.range φ :=
  Set.image_subset_range _ _

/-! ### The coordinate of a coordinate disc -/

/-- The coordinate of a coordinate disc: the inverse of `φ` on its range, as a map to `ℂ`, so
that `φ.coord (φ z) = z` (`coord_apply`). Its values off the range of `φ` are unspecified. -/
def coord : M → ℂ :=
  fun x ↦ ((φ.isOpenEmbedding.toOpenPartialHomeomorph φ).symm x : ℂ)

@[simp]
theorem coord_apply (z : ball) : φ.coord (φ z) = z :=
  congrArg Subtype.val (φ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv φ)

/-- For `0 ≤ a`, the image of the open annulus `a < ‖z‖ < b` lies in the range of `φ`, and the
coordinate of `φ` does not vanish on it. -/
theorem image_annulus_subset_coord_ne_zero {a b : ℝ} (ha : 0 ≤ a) :
    φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b} ⊆ {x ∈ Set.range φ | φ.coord x ≠ 0} := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨Set.mem_range_self z, by
    rw [coord_apply]; exact ne_zero_of_mem_annulus ha (mem_annulus.2 hz)⟩

/-- The coordinate of a coordinate disc is continuous on the range of `φ`. -/
theorem continuousOn_coord : ContinuousOn φ.coord (Set.range φ) :=
  continuous_subtypeVal.comp_continuousOn
    ((φ.isOpenEmbedding.toOpenPartialHomeomorph φ).continuousOn_symm.mono
      (by simp [IsOpenEmbedding.toOpenPartialHomeomorph_target]))

/-- The angular coordinate of a coordinate disc, as a point of the circle: `e^{iθ}` at
`φ (r e^{iθ})`, that is `w / ‖w‖` for `w = φ.coord x` when `w ≠ 0` (`coe_phase`). -/
def phase (x : M) : Circle :=
  Circle.exp (Complex.arg (φ.coord x))

theorem phase_def (x : M) : φ.phase x = Circle.exp (Complex.arg (φ.coord x)) :=
  (rfl)

theorem coe_phase {x : M} (hx : φ.coord x ≠ 0) : (φ.phase x : ℂ) = φ.coord x / ‖φ.coord x‖ := by
  rw [phase_def, Circle.coe_exp]
  exact Complex.exp_arg_mul_I hx

/-- At `φ z`, the angular coordinate is `exp (i arg z)`. -/
@[simp]
theorem phase_apply_self (z : ball) : φ.phase (φ z) = Circle.exp (Complex.arg z) := by
  rw [phase_def, coord_apply]

/-- At `φ z`, the angular coordinate is `z / ‖z‖`. -/
theorem coe_phase_apply {z : ball} (hz : (z : ℂ) ≠ 0) : (φ.phase (φ z) : ℂ) = z / ‖(z : ℂ)‖ := by
  rw [coe_phase φ (by rwa [coord_apply]), coord_apply]

/-- At a point `φ z` with `z = r ζ`, where `r > 0` and `|ζ| = 1`, the angular coordinate is
`ζ`. -/
theorem phase_apply_of_coe_eq_mul {z : ball} {r : ℝ} (hr : 0 < r) {ζ : Circle}
    (hz : (z : ℂ) = r * ζ) : φ.phase (φ z) = ζ := by
  rw [phase_apply_self, hz, Complex.arg_ofReal_mul hr, Circle.exp_arg]

/-- If the coordinate of a coordinate disc is `Cⁿ` on the range of `φ`, then its angular
coordinate, as a map to the circle, is `Cⁿ` on the points of that range where the coordinate does
not vanish. -/
theorem contMDiffOn_phase {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
    {n : WithTop ℕ∞} (hφ : ContMDiffOn I 𝓘(ℝ, ℂ) n φ.coord (Set.range φ)) :
    ContMDiffOn I (𝓡 1) n φ.phase {x ∈ Set.range φ | φ.coord x ≠ 0} :=
  (Circle.contMDiffOn_exp_arg.comp (hφ.mono (Set.sep_subset _ _)) fun _ hx ↦ hx.2).congr
    fun x _ ↦ φ.phase_def x

/-- If the coordinate of a coordinate disc is `Cⁿ` on the range of `φ`, then its angular
coordinate is `Cⁿ` on the points of that range where the coordinate does not vanish. -/
theorem contMDiffOn_coe_phase {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
    {n : WithTop ℕ∞} (hφ : ContMDiffOn I 𝓘(ℝ, ℂ) n φ.coord (Set.range φ)) :
    ContMDiffOn I 𝓘(ℝ, ℂ) n (fun x ↦ (φ.phase x : ℂ))
      {x ∈ Set.range φ | φ.coord x ≠ 0} := by
  have := finrank_real_complex_fact'
  exact (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp_contMDiffOn (φ.contMDiffOn_phase hφ)

/-! ### The boundary circle -/

/-- The boundary circle of a coordinate disc: the unit circle of the chart, `z ↦ φ z`. -/
def boundaryCircle : C(Circle, M) where
  toFun z := φ ⟨z, mem_ball_of_norm_le_one (Circle.norm_coe z).le⟩
  continuous_toFun := by fun_prop

theorem boundaryCircle_apply (z : Circle) :
    φ.boundaryCircle z = φ ⟨z, mem_ball_of_norm_le_one (Circle.norm_coe z).le⟩ :=
  (rfl)

/-- The angular coordinate of the point `ζ` of the boundary circle is `ζ`. -/
@[simp]
theorem phase_boundaryCircle (ζ : Circle) : φ.phase (φ.boundaryCircle ζ) = ζ :=
  φ.phase_apply_of_coe_eq_mul one_pos (by simp)

@[simp]
theorem boundaryCircle_mem_disc (z : Circle) : φ.boundaryCircle z ∈ φ.disc := by
  simp [boundaryCircle_apply]

@[simp]
theorem boundaryCircle_notMem_openDisc (z : Circle) : φ.boundaryCircle z ∉ φ.openDisc := by
  simp [boundaryCircle_apply]

/-- The closed disc minus the open disc is the boundary circle. -/
theorem disc_diff_openDisc : φ.disc \ φ.openDisc = Set.range φ.boundaryCircle := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hx⟩
    have h1 : ‖(z : ℂ)‖ = 1 := le_antisymm hz (not_lt.1 fun h ↦ hx ⟨z, h, rfl⟩)
    obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    exact ⟨c, by rw [boundaryCircle_apply]; exact congrArg φ (Subtype.ext hc)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨φ.boundaryCircle_mem_disc z, φ.boundaryCircle_notMem_openDisc z⟩

/-- An open set that contains the boundary circle of a coordinate disc contains the image of an
annulus `1 - ε < ‖z‖ < 1 + ε` of the ball, for some `0 < ε ≤ 1 / 2`. -/
theorem exists_image_annulus_subset {O : Set M} (hO : IsOpen O)
    (hφO : ∀ ζ, φ.boundaryCircle ζ ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ z : ball, 1 - ε < ‖(z : ℂ)‖ → ‖(z : ℂ)‖ < 1 + ε → φ z ∈ O := by
  -- The points of the ball that `φ` sends into `O`, as an open set of `ℂ`, contain the circle.
  have hS : IsOpen (Subtype.val '' (φ ⁻¹' O) : Set ℂ) :=
    CoordinateDisc.ball.isOpen.isOpenMap_subtypeVal _ (hO.preimage φ.continuous)
  have hsph : Metric.sphere (0 : ℂ) 1 ⊆ Subtype.val '' (φ ⁻¹' O) := fun z hz ↦
    ⟨⟨z, mem_ball_of_norm_le_one (mem_sphere_zero_iff_norm.1 hz).le⟩,
      by have h := hφO (show Circle from ⟨z, hz⟩); rwa [boundaryCircle_apply] at h, rfl⟩
  obtain ⟨w, hw, -, hwS⟩ :=
    Metric.exists_abs_norm_sub_le_subset_of_sphere_subset one_pos hS hsph
  refine ⟨min w (1 / 2), lt_min hw one_half_pos, min_le_right _ _, fun z h₁ h₂ ↦ ?_⟩
  have := min_le_left w (1 / 2)
  have hz : (z : ℂ) ∈ {y : ℂ | |‖y‖ - 1| ≤ w} := by
    rw [Set.mem_ofPred_eq, abs_sub_le_iff]
    constructor <;> linarith
  obtain ⟨y, hy, hyz⟩ := hwS hz
  rwa [Subtype.val_injective hyz] at hy

/-- A map that is continuous on the image of the half-open annulus `ρ < ‖z‖ ≤ 1`, for `ρ < 1`,
and constant on the points of the open annulus `ρ < ‖z‖ < 1` with angular coordinate `ζ`, takes
the same value at the point `φ.boundaryCircle ζ` of the boundary circle: it is the limit along the
ray through `ζ`. -/
theorem apply_boundaryCircle_eq_of_continuousOn {X : Type*} [TopologicalSpace X] [T1Space X]
    {ρ : ℝ} (hρ : ρ < 1) {f : M → X}
    (hf : ContinuousOn f (φ '' {z | ρ < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1})) {ζ : Circle} {c : X}
    (h : ∀ z : ball, ρ < ‖(z : ℂ)‖ → ‖(z : ℂ)‖ < 1 → φ.phase (φ z) = ζ → f (φ z) = c) :
    f (φ.boundaryCircle ζ) = c := by
  -- The ray through `ζ`, as a map from `[0, 1]` to the ball.
  let γ : unitInterval → ball := fun t ↦
    ⟨(t : ℝ) * ζ, mem_ball_of_norm_le_one (by simp [abs_le.2 ⟨by
      linarith [unitInterval.nonneg t], unitInterval.le_one t⟩])⟩
  have hnorm : ∀ t : unitInterval, ‖((γ t : ball) : ℂ)‖ = t := fun t ↦ by
    simp [γ, abs_of_nonneg (unitInterval.nonneg t)]
  have hγ1 : φ (γ 1) = φ.boundaryCircle ζ := by
    rw [boundaryCircle_apply]
    congr 1
    ext
    simp [γ]
  -- The open part of the ray beyond `ρ`, which has `1` in its closure.
  let T : Set unitInterval := {t | max ρ 0 < t ∧ (t : ℝ) < 1}
  have hT : Subtype.val '' T = Set.Ioo (max ρ 0) 1 := by
    ext x
    refine ⟨fun ⟨_, ht, hx⟩ ↦ hx ▸ ht, fun hx ↦
      ⟨⟨x, (le_max_right ρ 0).trans hx.1.le, hx.2.le⟩, hx, rfl⟩⟩
  have hmem : (1 : unitInterval) ∈ closure T := by
    rw [closure_subtype, hT, closure_Ioo (max_lt hρ one_pos).ne]
    exact ⟨(max_lt hρ one_pos).le, le_rfl⟩
  have hmaps : Set.MapsTo (φ ∘ γ) (insert 1 T) (φ '' {z | ρ < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1}) :=
    fun t ht ↦ ⟨γ t, ⟨by
      rw [hnorm]
      rcases ht with rfl | ht
      · exact hρ
      · exact (le_max_left ρ 0).trans_lt ht.1, by rw [hnorm]; exact unitInterval.le_one t⟩, rfl⟩
  have hcont : ContinuousWithinAt (f ∘ φ ∘ γ) T 1 :=
    ((hf.comp (φ.continuous.comp (by fun_prop : Continuous γ)).continuousOn hmaps) 1
      (Set.mem_insert _ _)).mono (Set.subset_insert _ _)
  rw [← hγ1]
  refine hcont.eq_const_of_mem_closure hmem fun t ht ↦ h (γ t)
    (by rw [hnorm]; exact (le_max_left ρ 0).trans_lt ht.1) (by rw [hnorm]; exact ht.2)
    (φ.phase_apply_of_coe_eq_mul ((le_max_right ρ 0).trans_lt ht.1) (by simp [γ]))

/-- The boundary loop of a coordinate disc, `t ↦ φ(e^{2πit})`, based at `φ.boundaryCircle 1`.
It runs counterclockwise in the chart, so it is oriented as the boundary of the closed disc. -/
def boundaryLoop : Path (φ.boundaryCircle 1) (φ.boundaryCircle 1) :=
  φ.boundaryCircle.toBasedLoop

theorem boundaryLoop_def : φ.boundaryLoop = φ.boundaryCircle.toBasedLoop :=
  (rfl)

@[simp]
theorem boundaryLoop_apply (t : unitInterval) :
    φ.boundaryLoop t = φ.boundaryCircle (Circle.exp (2 * Real.pi * t)) := by
  rw [boundaryLoop_def, ContinuousMap.toBasedLoop_apply, unitToCircle_apply]

theorem boundaryLoop_mem_disc (t : unitInterval) : φ.boundaryLoop t ∈ φ.disc := by
  rw [boundaryLoop_apply]
  exact φ.boundaryCircle_mem_disc _

theorem boundaryLoop_notMem_openDisc (t : unitInterval) : φ.boundaryLoop t ∉ φ.openDisc := by
  rw [boundaryLoop_apply]
  exact φ.boundaryCircle_notMem_openDisc _

/-! ### Contraction of the boundary loop -/

private theorem norm_radialLoop_le_one (p : unitInterval × unitInterval) :
    ‖((1 - (p.1 : ℝ) : ℝ) : ℂ) * Circle.exp (2 * Real.pi * p.2)‖ ≤ 1 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 p.1.prop.2)]
  linarith [p.1.prop.1]

/-- The radial contraction of the boundary loop inside the closed disc: at time `s`, the loop
`t ↦ φ((1 - s) e^{2πit})`. It starts at the boundary loop (`discContraction_zero`), ends at the
constant loop at the centre (`discContraction_one`), and is a loop at every time
(`discContraction_apply_zero`). -/
def discContraction : C(unitInterval × unitInterval, φ.disc) where
  toFun p := ⟨φ ⟨_, mem_ball_of_norm_le_one (norm_radialLoop_le_one p)⟩,
    φ.apply_mem_disc_iff.2 (norm_radialLoop_le_one p)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (φ.continuous.comp (Continuous.subtype_mk ?_ _)) _
    fun_prop

/-- At time `0`, the radial contraction is the boundary loop. -/
theorem discContraction_zero (t : unitInterval) :
    φ.discContraction (0, t) = ⟨φ.boundaryLoop t, φ.boundaryLoop_mem_disc t⟩ := by
  refine Subtype.ext ?_
  simp only [discContraction, ContinuousMap.coe_mk, boundaryLoop_apply, boundaryCircle_apply]
  congr 2
  simp

/-- At time `1`, the radial contraction is the constant loop at the centre. -/
theorem discContraction_one (t : unitInterval) :
    φ.discContraction (1, t) = ⟨φ 0, φ.openDisc_subset_disc φ.apply_zero_mem_openDisc⟩ := by
  refine Subtype.ext ?_
  simp only [discContraction, ContinuousMap.coe_mk]
  congr 1
  ext
  simp [coe_zero]

/-- At every time, the radial contraction is a loop. -/
theorem discContraction_apply_zero (s : unitInterval) :
    φ.discContraction (s, 0) = φ.discContraction (s, 1) := by
  simp [discContraction]

/-! ### Reversal -/

/-- The **reverse** of a coordinate disc `φ` for `o`: the coordinate disc `φ ∘ conj` for the
opposite orientation `-o`. Conjugation maps the ball of radius `2` to itself and reverses its
canonical orientation (`TauCeti.comap_conj_complexHomologicalOrientation`). -/
def reverse : CoordinateDisc (-o) where
  toFun := φ ∘ conjBall
  isOpenEmbedding' := φ.isOpenEmbedding.comp conjBall.isOpenEmbedding
  localOrientationEquiv_apply' z := by
    have h := HomologicalOrientation.localOrientationEquiv_comap_apply
      (complexHomologicalOrientation ball) conjBall.isOpenEmbedding z
    rw [comap_conj_complexHomologicalOrientation _ coe_conjBall_apply,
      HomologicalOrientation.neg_apply, IsOpenEmbedding.localOrientationEquiv_neg,
      neg_eq_iff_eq_neg] at h
    rw [← IsOpenEmbedding.localOrientationEquiv_trans conjBall.isOpenEmbedding φ.isOpenEmbedding,
      Equiv.trans_apply, h, IsOpenEmbedding.localOrientationEquiv_neg,
      φ.localOrientationEquiv_apply, HomologicalOrientation.neg_apply]
    -- `(φ ∘ conjBall) z` is `φ (conjBall z)`; `rw [Function.comp_apply]` fails here, since the
    -- type of a local orientation depends on its point.
    rfl

theorem coe_reverse : ⇑φ.reverse = φ ∘ conjBall :=
  (rfl)

@[simp]
theorem reverse_apply (z : ball) : φ.reverse z = φ (conjBall z) :=
  (rfl)

/-- The reverse of a coordinate disc has the same centre. -/
theorem reverse_apply_zero : φ.reverse 0 = φ 0 := by
  simp

/-- Reversing a coordinate disc twice gives back its map. The discs themselves cannot be compared
by `=`, since they lie in `CoordinateDisc (-(-o))` and in `CoordinateDisc o`. -/
@[simp]
theorem coe_reverse_reverse : ⇑φ.reverse.reverse = φ := by
  ext z
  simp

/-- The reverse of a coordinate disc has the same image of every set of the ball that conjugation
maps to itself. -/
theorem image_reverse {s : Set ball} (hs : ∀ z, conjBall z ∈ s ↔ z ∈ s) :
    φ.reverse '' s = φ '' s := by
  rw [coe_reverse, Set.image_comp]
  congr 1
  ext z
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ (hs w).2 hw, fun hz ↦ ⟨conjBall z, (hs z).2 hz, by simp⟩⟩

@[simp]
theorem disc_reverse : φ.reverse.disc = φ.disc :=
  φ.image_reverse fun z ↦ by simp

@[simp]
theorem openDisc_reverse : φ.reverse.openDisc = φ.openDisc :=
  φ.image_reverse fun z ↦ by simp

/-- The boundary circle of the reverse of `φ` is that of `φ`, run through `z ↦ z⁻¹ = conj z`. -/
@[simp]
theorem boundaryCircle_reverse_apply (z : Circle) :
    φ.reverse.boundaryCircle z = φ.boundaryCircle z⁻¹ := by
  rw [boundaryCircle_apply, boundaryCircle_apply, reverse_apply]
  congr 1
  ext
  simp only [coe_conjBall_apply, Circle.coe_inv_eq_conj]

theorem boundaryCircle_reverse_one : φ.reverse.boundaryCircle 1 = φ.boundaryCircle 1 := by
  simp

/-- The boundary loop of the reverse of `φ` is `t ↦ φ(e^{-2πit})`, the boundary loop of `φ` run
backwards in time. -/
theorem boundaryLoop_reverse_apply (t : unitInterval) :
    φ.reverse.boundaryLoop t = φ.boundaryLoop (unitInterval.symm t) := by
  rw [boundaryLoop_apply, boundaryLoop_apply, boundaryCircle_reverse_apply,
    unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]

/-- The boundary loop of the reverse of `φ` is the reversal `Path.symm` of the boundary loop of `φ`,
up to the equality of their base points. -/
theorem boundaryLoop_reverse :
    φ.reverse.boundaryLoop =
      φ.boundaryLoop.symm.cast φ.boundaryCircle_reverse_one φ.boundaryCircle_reverse_one := by
  ext t
  exact φ.boundaryLoop_reverse_apply t

end CoordinateDisc

end SymplecticGeometry

end
