/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FollowedMarks
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackIso
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens

/-!
# The moving arrow and the moving pullback along an unfolding

Let `w` be an unfolding of a chart `c` of stable curves at `b`, `φ` an isomorphism of curves with
auxiliary marks from a marked curve `m` to the curve over `b`, and `D` a set of points of `m`
that follows the auxiliary marks (`SymplecticGeometry.CurveChart.Unfolding.FollowsMarks`). The
moving term of a thickening datum, for stable maps ([Pardon2016], §9.1 and Definition 9.2.5) as
for Floer trajectories ([Pardon2016], §10 and Appendix C), pulls the perturbation back along `φ`
with the auxiliary marks moved to the followed marks. This file has that construction once, for
a relative form `η` of the chart and a map `u` from `m` to the target, so that both families are
instances of it:

* `SymplecticGeometry.CurveChart.Unfolding.movingIso h`: for `h : w.FollowsMarks φ hS D`, the
  arrow `φ`, read with the auxiliary marks of `m` moved to the followed marks, followed by the
  arrow `iso` of `w` at their image to a curve of the chart. On a point it is that arrow of `w`
  at `φ z` (`CurveChart.Unfolding.movingIso_apply`), and its pullback is the pullback along that
  arrow, for a constant map, composed with the differential of `φ`
  (`CurveChart.Unfolding.pullback_movingIso_apply`), by the pullback along a composite
  (`SymplecticGeometry.CurveChart.pullback_trans_apply`). When the followed marks are the
  auxiliary marks, its pullback is the pullback along `φ`
  (`CurveChart.Unfolding.pullback_movingIso_of_followedMarks_eq`), by
  `SymplecticGeometry.CurveChart.Unfolding.pullback_withAuxiliary_trans_iso_of_mapPosition_eq`.
* `SymplecticGeometry.CurveChart.Unfolding.movingPullback w η φ hS D u`: the pullback of `η`, for
  the map `u`, along `movingIso h` when `D` follows the marks, and along `φ` otherwise. It is
  linear in `η`: the bundled moving pullback `CurveChart.Unfolding.movingPullbackₗ`, defined by
  the same cases from the bundled pullback `SymplecticGeometry.CurveChart.pullbackₗ`, sends `η`
  to it (`CurveChart.Unfolding.movingPullbackₗ_apply`), so its linearity
  (`CurveChart.Unfolding.movingPullback_add`, `CurveChart.Unfolding.movingPullback_smul`,
  `CurveChart.Unfolding.movingPullback_sum`) is that of the bundled map. After a linear map `P`
  into the perturbation forms, such as the perturbation of a thickening datum, it is
  `CurveChart.Unfolding.perturbationMovingPullbackₗ`, the moving counterpart of
  `SymplecticGeometry.CurveChart.perturbationPullbackₗ`. It is equal to the
  pullback along `φ` when the followed marks are the auxiliary marks
  (`CurveChart.Unfolding.movingPullback_of_followedMarks_eq`), and, when `D` follows the marks,
  the pullback along the arrow of `w` at the image of the followed marks composed with the
  differential of `φ` (`CurveChart.Unfolding.movingPullback_eq_comp_of_followsMarks`).
* `SymplecticGeometry.CurveChart.Unfolding.eventually_movingPullback_eq`: for sets `D τ` that
  follow the marks near `τ₀` for two unfoldings `w` and `w'`, with followed marks for `w` tending
  to the auxiliary marks, the moving pullbacks along `w` and along `w'` agree for `τ` near `τ₀`.
  The change of unfolding for stable maps and for Floer trajectories are instances of it.
* `SymplecticGeometry.CurveChart.Unfolding.exists_hasMFDerivAt_movingPullback_eq_comp`: for sets
  `D τ`, indexed by the points `τ` of a manifold, whose followed marks `ζ τ` are the auxiliary
  marks at `τ₀` and whose image `τ ↦ φ.mapPosition (ζ τ)` in the curve over `b` has a derivative
  `L` at `τ₀`, that image lifts to a map `y` into the open set of the unfolding, sending `τ₀` to
  its centre, with derivative `L` at `τ₀` (`HasMFDerivAt.exists_subtypeVal_comp_eventuallyEq`),
  and near `τ₀` the moving pullback is the pullback along the arrow of `w` at `y τ` composed with
  the differential of `φ`.
  The derivatives of the moving term along a family of stable maps and along a variation of a
  Floer trajectory both start from it.
* `SymplecticGeometry.CurveChart.Unfolding.exists_hasMFDerivAt_mapPosition_followedMarks`: when
  each auxiliary mark has a continuation that is differentiable at `τ₀` and is the followed mark
  near `τ₀`, the tuple of continuations is the tuple of followed marks near `τ₀`, and its image
  under `φ.mapPosition` has at `τ₀` the derivative whose `j`-th entry is the differential of `φ`
  at the mark `φ.perm.symm j` after the derivative of its continuation, by the chain rule
  `TauCeti.NodalGluing.AuxiliaryIso.hasMFDerivAt_mapPosition_comp`. It gives the derivative `L`
  that the lemma above asks for, for stable maps and for Floer trajectories.

For stable maps, `D` is the set of points that the map sends into the divisor of the datum and
`u` is the map itself; for Floer trajectories, `D` is the set of points that a pair of a map and
a simplex coordinate sends into the divisor, and `u` is the constant map at a target point,
since the pullback at a point depends on the map only through its value there
(`SymplecticGeometry.CurveChart.pullback_eq_pullback_const`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1, Definition 9.2.5, §10 and Appendix C.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace CurveChart

namespace Unfolding

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {g n r : ℕ} {c : CurveChart g n r} {b : c.B} (w : c.Unfolding b)
  (η : c.family.RelativeForms I M)
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  {d : FlagPairData ι Flag X} {m : Marking d (Fin n ⊕ Fin r)}
  (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
  {S : Set (Σ i, X i)} (hS : ∀ k, S ∈ 𝓝 (m.point (.inr k))) (D : Set (Σ i, X i))

/-! ### The moving arrow -/

section MovingIso

variable {w φ hS D}

/-- **The moving arrow**, for a set `D` that follows the auxiliary marks: the isomorphism `φ`,
from the curve `m` with its auxiliary marks moved to the followed marks to the curve over `b`
with its auxiliary marks moved to their image, followed by the arrow `iso` of the unfolding `w`
there to a curve of the chart. -/
def movingIso (h : w.FollowsMarks φ hS D) :
    AuxiliaryIso 𝓘(ℂ) ∞
      (m.withAuxiliary (followedMarks h) (followedMarks_mem_auxiliaryPositions h))
      (c.fibre (w.base ⟨_, mapPosition_followedMarks_mem h⟩)).marking :=
  (φ.withAuxiliary _ _).trans (w.iso ⟨_, mapPosition_followedMarks_mem h⟩)

theorem movingIso_def (h : w.FollowsMarks φ hS D) :
    movingIso h =
      (φ.withAuxiliary _ (followedMarks_mem_auxiliaryPositions h)).trans
        (w.iso ⟨_, mapPosition_followedMarks_mem h⟩) :=
  (rfl)

/-- The moving arrow sends `z` to the image of `φ z` under the arrow `iso` of the unfolding at
the image of the followed marks. -/
theorem movingIso_apply (h : w.FollowsMarks φ hS D) (z : Σ i, X i) :
    movingIso h z = (w.iso ⟨_, mapPosition_followedMarks_mem h⟩).toIso (φ z) := by
  rw [movingIso_def]
  refine (AuxiliaryIso.trans_apply _ _ z).trans ?_
  rw [AuxiliaryIso.coe_withAuxiliaryOfApplyEq]
  -- The arrow `iso` of the unfolding, a morphism of marked curves, is read as an
  -- `AuxiliaryIso` on the left and through `toIso` on the right; both act alike.
  rfl

/-- **The pullback along the moving arrow through the unfolding**, on a tangent vector: for a
set `D` that follows the auxiliary marks and any map `u`, the pullback of `η` along `movingIso h`
for `u` at `z`, on `v`, is the pullback along the arrow `iso` of the unfolding `w` at the image
of the followed marks, at `φ z` and for the constant map with value `u z`, on the image of `v`
under the differential of `φ` at `z`. -/
theorem pullback_movingIso_apply (h : w.FollowsMarks φ hS D) (u : (Σ i, X i) → M)
    (z : Σ i, X i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    c.pullback η (movingIso h) u z v =
      c.pullback η (w.iso ⟨_, mapPosition_followedMarks_mem h⟩) (fun _ ↦ u z) (φ z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) := by
  rw [movingIso_def]
  refine (c.pullback_trans_apply η _ _ u z v).trans ?_
  rw [AuxiliaryIso.coe_withAuxiliaryOfApplyEq]
  -- The two sides differ only in how the arrow of the unfolding, a morphism of marked curves, is
  -- read as an `AuxiliaryIso`.
  rfl

/-- **The moving arrow at the auxiliary marks**: if the followed marks are the auxiliary marks
of `m`, then for every map `u` the pullback of `η` along the moving arrow is the pullback along
`φ`, since the arrow of the unfolding at the present position of the marks is an identity of
the total space of the chart. -/
theorem pullback_movingIso_of_followedMarks_eq (h : w.FollowsMarks φ hS D)
    (hm : followedMarks h = m.point ∘ Sum.inr) (u : (Σ i, X i) → M) :
    c.pullback η (movingIso h) u = c.pullback η φ u := by
  rw [movingIso_def]
  exact w.pullback_withAuxiliary_trans_iso_of_mapPosition_eq η φ _ _
    ((congrArg φ.mapPosition hm).trans (AuxiliaryIso.mapPosition_point_comp_inr _)) u

end MovingIso

/-! ### The moving pullback -/

section MovingPullback

open scoped Classical in
/-- **The moving pullback** of a relative form `η` for a map `u`: when `D` follows the auxiliary
marks, the pullback of `η` along the moving arrow `CurveChart.Unfolding.movingIso`, from the
curve with its auxiliary marks moved to the followed marks to a curve of the chart; otherwise
the pullback along `φ`. -/
def movingPullback (u : (Σ i, X i) → M) (z : Σ i, X i) :
    TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) :=
  if h : w.FollowsMarks φ hS D then c.pullback η (movingIso h) u z else c.pullback η φ u z

open scoped Classical in
theorem movingPullback_def (u : (Σ i, X i) → M) (z : Σ i, X i) :
    w.movingPullback η φ hS D u z =
      if h : w.FollowsMarks φ hS D then c.pullback η (movingIso h) u z
      else c.pullback η φ u z :=
  (rfl)

variable {w φ hS D} in
/-- When `D` follows the auxiliary marks, the moving pullback is the pullback along the moving
arrow. -/
theorem movingPullback_of_followsMarks (h : w.FollowsMarks φ hS D) (u : (Σ i, X i) → M) :
    w.movingPullback η φ hS D u = c.pullback η (movingIso h) u :=
  funext fun z ↦ (w.movingPullback_def η φ hS D u z).trans (dite_eq_left h)

variable {w φ hS D} in
/-- When `D` does not follow the auxiliary marks, the moving pullback is the pullback along
`φ`. -/
theorem movingPullback_of_not_followsMarks (h : ¬w.FollowsMarks φ hS D) (u : (Σ i, X i) → M) :
    w.movingPullback η φ hS D u = c.pullback η φ u :=
  funext fun z ↦ (w.movingPullback_def η φ hS D u z).trans (dite_eq_right h)

open scoped Classical in
/-- **The bundled moving pullback**: the moving pullback at `z`, for a map `u`, as a linear map
of the relative form. When `D` follows the auxiliary marks it is the bundled pullback along the
moving arrow `CurveChart.Unfolding.movingIso`, and otherwise the bundled pullback along `φ`. -/
def movingPullbackₗ (u : (Σ i, X i) → M) (z : Σ i, X i) :
    c.family.RelativeForms I M →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) :=
  if h : w.FollowsMarks φ hS D then c.pullbackₗ (movingIso h) u z else c.pullbackₗ φ u z

open scoped Classical in
theorem movingPullbackₗ_def (u : (Σ i, X i) → M) (z : Σ i, X i) :
    w.movingPullbackₗ (I := I) φ hS D u z =
      if h : w.FollowsMarks φ hS D then c.pullbackₗ (I := I) (movingIso h) u z
      else c.pullbackₗ φ u z :=
  (rfl)

/-- The bundled moving pullback at `η` is the moving pullback of `η`. -/
@[simp]
theorem movingPullbackₗ_apply (u : (Σ i, X i) → M) (z : Σ i, X i) :
    w.movingPullbackₗ φ hS D u z η = w.movingPullback η φ hS D u z := by
  rw [movingPullbackₗ_def, movingPullback_def]
  split_ifs <;> exact c.pullbackₗ_apply _ _ _ η

section Perturbation

variable [IsManifold I ∞ M] {V : Type*} [AddCommGroup V] [Module ℝ V]
  (P : V →ₗ[ℝ] c.perturbationForms I M)

/-- **The moving pullback of a linear family of perturbation forms**: for a real linear map `P`
from `V` to the perturbation forms of the chart, such as the perturbation of a thickening datum,
the real linear map that sends `v` to the moving pullback of `P v`, for a map `u` and at a point
`z`. It is `P` followed by the bundled moving pullback `CurveChart.Unfolding.movingPullbackₗ`,
as `CurveChart.perturbationPullbackₗ` is `P` followed by the bundled pullback. -/
def perturbationMovingPullbackₗ (u : (Σ i, X i) → M) (z : Σ i, X i) :
    V →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) :=
  w.movingPullbackₗ φ hS D u z ∘ₗ (c.perturbationForms I M).subtype ∘ₗ P

theorem perturbationMovingPullbackₗ_def (u : (Σ i, X i) → M) (z : Σ i, X i) :
    w.perturbationMovingPullbackₗ φ hS D P u z =
      w.movingPullbackₗ φ hS D u z ∘ₗ (c.perturbationForms I M).subtype ∘ₗ P :=
  (rfl)

/-- The moving pullback of a linear family of perturbation forms, at `v`, is the moving pullback
of `P v`. -/
@[simp]
theorem perturbationMovingPullbackₗ_apply (u : (Σ i, X i) → M) (z : Σ i, X i) (v : V) :
    w.perturbationMovingPullbackₗ φ hS D P u z v = w.movingPullback (P v).val φ hS D u z := by
  rw [perturbationMovingPullbackₗ_def, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, movingPullbackₗ_apply]

end Perturbation

/-- The moving pullback of the zero form is zero. -/
@[simp]
theorem movingPullback_zero (u : (Σ i, X i) → M) (z : Σ i, X i) :
    w.movingPullback (0 : c.family.RelativeForms I M) φ hS D u z = 0 := by
  rw [← movingPullbackₗ_apply]
  exact map_zero (w.movingPullbackₗ φ hS D u z)

/-- The moving pullback is additive in the relative form. -/
theorem movingPullback_add (η' : c.family.RelativeForms I M) (u : (Σ i, X i) → M)
    (z : Σ i, X i) :
    w.movingPullback (η + η') φ hS D u z =
      w.movingPullback η φ hS D u z + w.movingPullback η' φ hS D u z := by
  simp only [← movingPullbackₗ_apply]
  exact map_add (w.movingPullbackₗ φ hS D u z) η η'

/-- The moving pullback of a finite sum of relative forms is the sum of the moving pullbacks. -/
theorem movingPullback_sum {κ : Type*} (s : Finset κ) (η : κ → c.family.RelativeForms I M)
    (u : (Σ i, X i) → M) (z : Σ i, X i) :
    w.movingPullback (∑ k ∈ s, η k) φ hS D u z = ∑ k ∈ s, w.movingPullback (η k) φ hS D u z := by
  simp only [← movingPullbackₗ_apply]
  exact map_sum (w.movingPullbackₗ φ hS D u z) η s

/-- The moving pullback is homogeneous in the relative form. -/
theorem movingPullback_smul (t : ℝ) (u : (Σ i, X i) → M) (z : Σ i, X i) :
    w.movingPullback (t • η) φ hS D u z = t • w.movingPullback η φ hS D u z := by
  simp only [← movingPullbackₗ_apply]
  exact map_smul (w.movingPullbackₗ φ hS D u z) t η

variable {w φ hS D} in
/-- **The moving pullback at the auxiliary marks**: if `D` follows the auxiliary marks and its
followed marks are the auxiliary marks, the moving pullback is the pullback along `φ`. -/
theorem movingPullback_of_followedMarks_eq (h : w.FollowsMarks φ hS D)
    (hm : followedMarks h = m.point ∘ Sum.inr) (u : (Σ i, X i) → M) :
    w.movingPullback η φ hS D u = c.pullback η φ u :=
  (movingPullback_of_followsMarks η h u).trans (pullback_movingIso_of_followedMarks_eq η h hm u)

variable {w φ hS D} in
/-- **The moving pullback through the unfolding**, on a tangent vector: when `D` follows the
auxiliary marks, the moving pullback at `z`, on `v`, is the pullback of `η` along the arrow `iso`
of the unfolding `w` at the image of the followed marks, at `φ z` and for the constant map with
value `u z`, on the image of `v` under the differential of `φ` at `z`. -/
theorem movingPullback_apply_of_followsMarks (h : w.FollowsMarks φ hS D) (u : (Σ i, X i) → M)
    (z : Σ i, X i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    w.movingPullback η φ hS D u z v =
      c.pullback η (w.iso ⟨_, mapPosition_followedMarks_mem h⟩) (fun _ ↦ u z) (φ z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) := by
  rw [movingPullback_of_followsMarks η h]
  exact pullback_movingIso_apply η h u z v

variable {w φ hS D} in
/-- **The moving pullback through the unfolding**, as linear maps: when `D` follows the
auxiliary marks, the moving pullback at `z` is the pullback of `η` along the arrow `iso` of the
unfolding `w` at the image of the followed marks, at `φ z` and for the constant map with value
`u z`, composed with the differential of `φ` at `z`. -/
theorem movingPullback_eq_comp_of_followsMarks (h : w.FollowsMarks φ hS D) (u : (Σ i, X i) → M)
    (z : Σ i, X i) :
    w.movingPullback η φ hS D u z =
      c.pullback η (w.iso ⟨_, mapPosition_followedMarks_mem h⟩) (fun _ ↦ u z) (φ z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z)) := by
  ext v
  exact movingPullback_apply_of_followsMarks η h u z v

end MovingPullback

/-! ### Change of unfolding -/

section ChangeOfUnfolding

variable {w φ hS} (w' : c.Unfolding b) {T : Type*} [TopologicalSpace T] {τ₀ : T}
  {D : T → Set (Σ i, X i)}

/-- **The moving pullbacks of two unfoldings agree near a family that follows the marks.** Let
`D τ` be sets of points of `m`, indexed by a topological space, that follow the auxiliary marks
for `w` near `τ₀`, with followed marks `ζ τ` that are the auxiliary marks at `τ₀` and continuous
at `τ₀`, and that also follow the marks for a second unfolding `w'` near `τ₀`. Then for `τ` near
`τ₀`, for every relative form `η` and every map `u`, the moving pullbacks of `η` for `u` along
`w` and along `w'` are equal.

Near `τ₀` the followed marks for `w` lie in the neighbourhoods of the marks for `w'`, where each
is the only point of `D τ`, so they are also the followed marks for `w'`. Carried to the curve
over `b`, they lie near the present position of the auxiliary marks, where the arrows of the two
unfoldings give the same pullback
(`SymplecticGeometry.CurveChart.eventually_pullback_unfolding_eq`). -/
theorem eventually_movingPullback_eq {ζ : T → Fin r → Σ i, X i}
    (hζ₀ : ζ τ₀ = m.point ∘ Sum.inr) (hζc : ContinuousAt ζ τ₀)
    (hζ : ∀ᶠ τ in 𝓝 τ₀, ∃ h : w.FollowsMarks φ hS (D τ), followedMarks h = ζ τ)
    (hf' : ∀ᶠ τ in 𝓝 τ₀, w'.FollowsMarks φ hS (D τ)) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ (η : c.family.RelativeForms I M) (u : (Σ i, X i) → M),
      w.movingPullback η φ hS (D τ) u = w'.movingPullback η φ hS (D τ) u := by
  -- The neighbourhoods of the auxiliary marks for `w'` form a neighbourhood of the tuple `ζ τ₀`.
  have hN : Set.univ.pi (w'.markNbhd φ hS) ∈ 𝓝 (ζ τ₀) := by
    rw [hζ₀]
    exact set_pi_mem_nhds Set.finite_univ fun k _ ↦
      (w'.isOpen_markNbhd φ hS k).mem_nhds (w'.point_inr_mem_markNbhd φ hS k)
  -- Carried to the curve over `b`, the tuple `ζ τ₀` is the present position of the marks.
  have hcen : φ.mapPosition (ζ τ₀) = (c.fibre b).marking.point ∘ Sum.inr := by
    rw [hζ₀]
    exact AuxiliaryIso.mapPosition_point_comp_inr _
  have hpos : ContinuousAt (fun τ ↦ φ.mapPosition (ζ τ)) τ₀ :=
    φ.continuous_mapPosition.continuousAt.comp hζc
  filter_upwards [hζ, hf', hζc.preimage_mem_nhds hN, hpos.preimage_mem_nhds
    (hcen ▸ c.eventually_pullback_unfolding_eq (I := I) (M := M) w w')]
    with τ ⟨h, hζτ⟩ h' hN' ⟨hy, hy', hpb⟩ η u
  -- The followed marks for `w'` are those for `w`: the only points of the neighbourhoods for `w'`
  -- that lie in `D τ`.
  have hζ' : followedMarks h' = ζ τ := funext fun k ↦
    (eq_followedMarks h' (hN' k trivial) (hζτ ▸ followedMarks_mem h k)).symm
  funext z
  ext v
  refine (movingPullback_apply_of_followsMarks η h u z v).trans
    (Eq.trans ?_ (movingPullback_apply_of_followsMarks η h' u z v).symm)
  -- Move both positions to `φ.mapPosition (ζ τ)`, where the two pullbacks agree.
  have h₁ : (⟨_, mapPosition_followedMarks_mem h⟩ : w.U) = ⟨_, hy⟩ :=
    Subtype.ext (congrArg φ.mapPosition hζτ)
  have h₂ : (⟨_, mapPosition_followedMarks_mem h'⟩ : w'.U) = ⟨_, hy'⟩ :=
    Subtype.ext (congrArg φ.mapPosition hζ')
  rw [h₁, h₂]
  exact LinearMap.congr_fun (hpb η _ _) _

end ChangeOfUnfolding

/-! ### Followed marks with a derivative -/

section Derivative

variable {w φ hS} {E' H' T : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace T] [ChartedSpace H' T]
  {τ₀ : T} {D : T → Set (Σ i, X i)}

/-- **The followed marks, lifted to the unfolding, and the moving pullback along them.** Let
`D τ` be sets of points of `m`, indexed by the points `τ` of a manifold `T`, whose followed marks
for `w` are `ζ τ` for `τ` near `τ₀` whenever `D τ` follows the marks, with `ζ τ₀` the auxiliary
marks of `m`, and such that the image `τ ↦ φ.mapPosition (ζ τ)` of the followed marks in the
curve over `b` has the derivative `L` at `τ₀`. Then there is a map `y` from `T` to the open set
`w.U` of the unfolding, with `y τ₀` its centre and with derivative `L` at `τ₀`, such that for `τ`
near `τ₀`, whenever `D τ` follows the marks, `y τ` is the image of the followed marks, and for
every relative form `η`, map `u` and point `z`, the moving pullback at `z` is the pullback along
the arrow `iso` of `w` at `y τ`, at `φ z` and for the constant map with value `u z`, composed with
the differential of `φ` at `z`. -/
theorem exists_hasMFDerivAt_movingPullback_eq_comp {ζ : T → Fin r → Σ i, X i}
    {L : TangentSpace I' τ₀ →L[ℝ]
      TangentSpace (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) (φ.mapPosition (ζ τ₀))}
    (hζ₀ : ζ τ₀ = m.point ∘ Sum.inr)
    (hζ : ∀ᶠ τ in 𝓝 τ₀, ∀ h : w.FollowsMarks φ hS (D τ), followedMarks h = ζ τ)
    (hL : HasMFDerivAt I' (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      (fun τ ↦ φ.mapPosition (ζ τ)) τ₀ L) :
    ∃ y : T → w.U, y τ₀ = ⟨_, w.center_mem⟩ ∧
      HasMFDerivAt I' (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) y τ₀ L ∧
      ∀ᶠ τ in 𝓝 τ₀, ∀ h : w.FollowsMarks φ hS (D τ),
        y τ = ⟨_, mapPosition_followedMarks_mem h⟩ ∧
        ∀ (η : c.family.RelativeForms I M) (u : (Σ i, X i) → M) (z : Σ i, X i),
          w.movingPullback η φ hS (D τ) u z =
            c.pullback η (w.iso (y τ)) (fun _ ↦ u z) (φ z) ∘ₗ
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z :
                TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z)) := by
  -- Carried to the curve over `b`, the tuple `ζ τ₀` is the present position of the marks.
  have hY0 : φ.mapPosition (ζ τ₀) = (c.fibre b).marking.point ∘ Sum.inr := by
    rw [hζ₀]
    exact AuxiliaryIso.mapPosition_point_comp_inr _
  obtain ⟨y, hy0, hyY, hyd⟩ :=
    hL.exists_subtypeVal_comp_eventuallyEq (U := w.U) (hY0 ▸ w.center_mem)
  refine ⟨y, hy0.trans (Subtype.ext hY0), hyd, ?_⟩
  filter_upwards [hζ, hyY] with τ hft hyt h
  have hyt' : y τ = ⟨_, mapPosition_followedMarks_mem h⟩ :=
    Subtype.ext (hyt.trans (congrArg φ.mapPosition (hft h).symm))
  refine ⟨hyt', fun η u z ↦ ?_⟩
  rw [hyt']
  exact movingPullback_eq_comp_of_followsMarks η h u z

/-- **The followed marks, carried to the curve over `b`, with a derivative.** Let `D τ` be sets
of points of `m`, indexed by the points `τ` of a manifold `T`, and suppose that each auxiliary
mark `k` has a continuation `ζ`: equal to the mark at `τ₀`, differentiable at `τ₀` with
derivative `a k` there, and for `τ` near `τ₀` the `k`-th followed mark of `D τ` whenever `D τ`
follows the marks. Let `L` be a linear map whose `j`-th entry at `v` is the differential of `φ`
at the auxiliary mark `φ.perm.symm j`, applied to `a (φ.perm.symm j) v`. Then the tuple `ζ τ` of
these continuations is the tuple of auxiliary marks at `τ₀`, is for `τ` near `τ₀` the tuple of
followed marks of `D τ` whenever `D τ` follows the marks, and its image
`τ ↦ φ.mapPosition (ζ τ)` in the curve over `b` has derivative `L` at `τ₀`. -/
theorem exists_hasMFDerivAt_mapPosition_followedMarks {a : Fin r → TangentSpace I' τ₀ → ℂ}
    {L : TangentSpace I' τ₀ →L[ℝ] (Fin r → ℂ)}
    (hζ : ∀ k, ∃ ζ : T → Σ i, X i, ζ τ₀ = m.point (.inr k) ∧
      MDifferentiableAt I' 𝓘(ℝ, ℂ) ζ τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, ∀ h : w.FollowsMarks φ hS (D τ), followedMarks h k = ζ τ) ∧
      ∀ v, mfderiv I' 𝓘(ℝ, ℂ) ζ τ₀ v = a k v)
    (hL : ∀ v j, L v j =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (m.point (.inr (φ.perm.symm j))) (a (φ.perm.symm j) v)) :
    ∃ ζ : T → Fin r → Σ i, X i, ζ τ₀ = m.point ∘ Sum.inr ∧
      (∀ᶠ τ in 𝓝 τ₀, ∀ h : w.FollowsMarks φ hS (D τ), followedMarks h = ζ τ) ∧
      HasMFDerivAt I' (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
        (fun τ ↦ φ.mapPosition (ζ τ)) τ₀ L := by
  choose ζ hζ₀ hζd hζf hζa using hζ
  refine ⟨fun τ k ↦ ζ k τ, funext hζ₀, ?_, ?_⟩
  · filter_upwards [Filter.eventually_all.2 hζf] with τ hτ h
    exact funext fun k ↦ hτ k h
  refine (φ.hasMFDerivAt_mapPosition_comp fun k ↦ (hζd k).hasMFDerivAt).congr_mfderiv
    (ContinuousLinearMap.ext fun v ↦ funext fun j ↦ ?_)
  rw [ContinuousLinearMap.pi_apply]
  exact (ContinuousLinearMap.comp_apply _ _ _).trans ((congrArg _ (hζa _ v)).trans
    ((DFunLike.congr_fun (mfderiv_congr_point (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (f := φ)
      (hζ₀ (φ.perm.symm j))) _).trans (hL v j).symm))

end Derivative

end Unfolding

end CurveChart

end SymplecticGeometry

end
