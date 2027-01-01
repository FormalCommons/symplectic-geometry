/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.LocalDiffeomorph
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import SymplecticGeometry.LinearAlgebra.Matrix.Notation
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars

/-!
# Coordinates centred at the flag points of a tree of spheres

The smoothing `TreeCurve.smoothing` of `Smoothing/Basic.lean` takes invertible coordinate
matrices `Z e` at the branches, vectors `y p` of homogeneous coordinates of the special points
with `y (.inl e) = Z e *ᵥ ![0, 1]`, of which two on one component are dependent only if they are
equal, and radii that fit the necks. This file gives one canonical such choice, read off the
positions of the special points.

For a tree of spheres `C`, `TreeCurve.centeredCoord C e` is the Möbius coordinate
`OnePoint.centeredMatrix` (of `Topology/Compactification/OnePoint/ProjectiveLine.lean`) centred
at the flag point of the branch `e`, and `TreeCurve.specialVector C p` the homogeneous coordinates
of the special point `p`. The point of the component of `e` at the value `w` of that coordinate
is `TreeCurve.centeredPoint C e w`; it is the flag point at `w = 0`
(`TreeCurve.centeredPoint_zero`), it moves smoothly with `w` on its component
(`TreeCurve.contMDiff_centeredPoint_snd`), the coordinate is a chart of the normalization
(`TreeCurve.contMDiffAt_comp_centeredPoint_iff`), and its class in the glued curve moves
continuously with `w` (`TreeCurve.continuous_mk_centeredPoint`). Two special points of one component
have dependent vectors only if they are equal (`TreeCurve.eq_of_det_specialVector_eq_zero`),
since the special points of a component are distinct
(`TreeCurve.eq_of_det_eq_zero_of_ofHomogeneous_eq` says this for any nonzero homogeneous
coordinates of the special points); so some radii fit all gluing parameters near `0`
(`TreeCurve.exists_eventually_neckDiscs_centeredCoord`, from
`TreeCurve.exists_eventually_neckDiscs`). In these coordinates the plumbing at a node with flag
points `a` and `a'` in `ℂ` identifies the points with `(z - a) * (z' - a') = τ f`, as in Pardon's
§C.1.

A point at a centred coordinate determines the coordinate (`TreeCurve.centeredPoint_injective`),
and in the coordinates of its branch it is a nonzero multiple of `![w, 1]`
(`TreeCurve.exists_adjugate_centeredCoord_mulVec_eq_smul`); conversely, a point of the source of
`e` whose coordinates `![a, b]` at `e` have `b ≠ 0` is the point at the centred coordinate
`a / b` (`TreeCurve.eq_centeredPoint_div`). So when radii `r` fit the necks in
these coordinates, a point of the normalization lies in the closed disc `‖w‖ ≤ r e.1` of at most
one branch `e`, at one coordinate (`TreeCurve.NeckDiscs.eq_of_centeredPoint_eq`), and a map on
the normalization may be defined disc by disc.

Moving the special points, by `TreeCurve.moveSpecialPoints` or along the stratum by
`TreeCurve.stratumDeform`, moves the centred coordinates and the special vectors with them
(`TreeCurve.centeredCoord_moveSpecialPoints`, `TreeCurve.specialVector_moveSpecialPoints`,
`TreeCurve.centeredCoord_stratumDeform`, `TreeCurve.specialVector_stratumDeform`).

With the vectors `TreeCurve.specialVector` and any invertible coordinate matrices, the position
`TreeCurve.smoothingPoint` of a special point on its class is the image of its point under the
Möbius transformation `TreeCurve.smoothingMoebius` of its component
(`TreeCurve.smoothingPoint_specialVector`). So `TreeCurve.smoothingNormalizationMap` sends the
marks of `C` to the marks of the smoothed tree
(`TreeCurve.smoothingNormalizationMap_marking_point`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.centeredCoord`: the coordinates centred at the flag
  points of a tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.specialVector`: the homogeneous coordinates of its
  special points.
* `SymplecticGeometry.StableCurve.TreeCurve.centeredPoint`: the point of the component of a
  branch at a given value of the coordinate centred at its flag point.
* `SymplecticGeometry.StableCurve.TreeCurve.centeredMoebius`: the centred coordinate as a Möbius
  transformation, which sends `w` to the point at the centred coordinate `w`
  (`TreeCurve.snd_centeredPoint`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_det_eq_zero_of_ofHomogeneous_eq`: the
  hypothesis `hy` of `TreeCurve.smoothing` for any nonzero homogeneous coordinates of the special
  points.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_det_specialVector_eq_zero`: the hypothesis `hy`
  of `TreeCurve.smoothing` for these vectors.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_eventually_neckDiscs_centeredCoord`: radii
  that fit the necks of all small gluing parameters in these coordinates.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingPoint_specialVector`: the position of a
  special point on its class.
* `SymplecticGeometry.StableCurve.TreeCurve.contMDiff_centeredPoint_snd`: the point at a centred
  coordinate is smooth in the coordinate.
* `SymplecticGeometry.StableCurve.TreeCurve.contMDiffAt_comp_centeredPoint_iff`: the centred
  coordinate is a chart of the normalization, so a map on it is smooth at a point of the
  coordinate exactly when it is smooth read in the coordinate.
* `SymplecticGeometry.StableCurve.TreeCurve.contMDiff_centeredPoint`: the point at a centred
  coordinate, as a point of the normalization, is smooth in the coordinate.
* `SymplecticGeometry.StableCurve.TreeCurve.isClosed_iUnion_centeredPoint_image_closedBall`:
  finitely many closed discs in centred coordinates have a closed union in the normalization.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.eq_of_centeredPoint_eq`: when the radii fit
  the necks in these coordinates, the closed neck discs of all branches are pairwise disjoint,
  and the centred coordinate of a point in one of them is unique.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.centeredPoint_ne_flagPoint`: such a disc
  contains no flag point of another branch.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Filter Topology TauCeti NodalGluing
open scoped Matrix Manifold OnePoint

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

/-- **The coordinates centred at the flag points.** The matrix of the branch `e` is the Möbius
coordinate centred at the flag point of `e` on the component of its source. -/
def centeredCoord (e : (serreGraph C.data).E) : Matrix (Fin 2) (Fin 2) ℂ :=
  OnePoint.centeredMatrix (flagPoint C.data e).2

theorem centeredCoord_def (e : (serreGraph C.data).E) :
    C.centeredCoord e = OnePoint.centeredMatrix (flagPoint C.data e).2 :=
  (rfl)

/-- The centred coordinates depend only on the gluing data, not on the marks. -/
@[simp]
theorem centeredCoord_withMarking {L' : Type*} (m : Marking C.data L') :
    (C.withMarking m).centeredCoord = C.centeredCoord :=
  (rfl)

variable {C} in
/-- The centred coordinates of the tree with moved special points are centred at the moved flag
points. -/
@[simp]
theorem centeredCoord_moveSpecialPoints {x : C.Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q) :
    (C.moveSpecialPoints x hx).centeredCoord = fun e ↦ OnePoint.centeredMatrix (x (.inl e)) :=
  funext fun e ↦ ((C.moveSpecialPoints x hx).centeredCoord_def e).trans <|
    congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦ OnePoint.centeredMatrix z.2)
      (flagPoint_data_moveSpecialPoints hx e)

variable {C} in
/-- The centred coordinates of the deformation along the stratum are centred at the moved flag
points. -/
@[simp]
theorem centeredCoord_stratumDeform [Finite L] (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) :
    (C.stratumDeform s hs).centeredCoord =
      fun e ↦ OnePoint.centeredMatrix (C.stratumPoint s (.inl e)) :=
  centeredCoord_moveSpecialPoints _

/-- The homogeneous coordinates `OnePoint.toHomogeneous` of the position of a special point. -/
def specialVector (p : C.Flag × Bool ⊕ L) : Fin 2 → ℂ :=
  OnePoint.toHomogeneous (C.marking.specialPoint p).2

theorem specialVector_def (p : C.Flag × Bool ⊕ L) :
    C.specialVector p = OnePoint.toHomogeneous (C.marking.specialPoint p).2 :=
  (rfl)

variable {C} in
/-- The special vectors of the tree with moved special points are the homogeneous coordinates of
the moved special points. -/
@[simp]
theorem specialVector_moveSpecialPoints {x : C.Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q) :
    (C.moveSpecialPoints x hx).specialVector = fun p ↦ OnePoint.toHomogeneous (x p) :=
  funext fun p ↦ ((C.moveSpecialPoints x hx).specialVector_def p).trans <|
    congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦ OnePoint.toHomogeneous z.2)
      (specialPoint_moveSpecialPoints hx p)

variable {C} in
/-- The special vectors of the deformation along the stratum are the homogeneous coordinates of
the moved special points. -/
@[simp]
theorem specialVector_stratumDeform [Finite L] (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) :
    (C.stratumDeform s hs).specialVector =
      fun p ↦ OnePoint.toHomogeneous (C.stratumPoint s p) :=
  specialVector_moveSpecialPoints _

/-- The homogeneous coordinates of a special point are nonzero. -/
theorem specialVector_ne_zero (p : C.Flag × Bool ⊕ L) : C.specialVector p ≠ 0 := by
  rw [specialVector_def]
  exact OnePoint.toHomogeneous_ne_zero _

/-- The homogeneous coordinates of a special point give back its position. -/
@[simp]
theorem ofHomogeneous_specialVector (p : C.Flag × Bool ⊕ L) :
    OnePoint.ofHomogeneous (C.specialVector p) = (C.marking.specialPoint p).2 := by
  rw [specialVector_def, OnePoint.ofHomogeneous_toHomogeneous]

/-- The centred coordinates are invertible. -/
theorem det_centeredCoord_ne_zero (e : (serreGraph C.data).E) :
    (C.centeredCoord e).det ≠ 0 := by
  rw [centeredCoord_def]
  exact OnePoint.det_centeredMatrix_ne_zero _

/-- The vector of a flag point is its centred coordinate applied to `![0, 1]`. -/
theorem specialVector_inl (e : (serreGraph C.data).E) :
    C.specialVector (.inl e) = C.centeredCoord e *ᵥ ![0, 1] := by
  rw [specialVector_def, centeredCoord_def, OnePoint.centeredMatrix_mulVec_zero_one]
  exact congrArg (fun x ↦ OnePoint.toHomogeneous x.2) (C.marking.specialPoint_inl e)

/-- **The point at a centred coordinate.** The point of the component of the branch `e` whose
coordinate centred at the flag point of `e`, `TreeCurve.centeredCoord`, is `w`: the point with
homogeneous coordinates `C.centeredCoord e *ᵥ ![w, 1]`. For a flag point `a ∈ ℂ` it is `w + a`,
and for a flag point at `∞` it is `1 / w`. -/
def centeredPoint (e : (serreGraph C.data).E) (w : ℂ) : Σ _ : C.V, OnePoint ℂ :=
  ⟨(flagPoint C.data e).1, OnePoint.ofHomogeneous (C.centeredCoord e *ᵥ ![w, 1])⟩

theorem centeredPoint_def (e : (serreGraph C.data).E) (w : ℂ) :
    C.centeredPoint e w =
      ⟨(flagPoint C.data e).1, OnePoint.ofHomogeneous (C.centeredCoord e *ᵥ ![w, 1])⟩ :=
  (rfl)

/-- The point at a centred coordinate lies on the component of the flag point. -/
@[simp]
theorem fst_centeredPoint (e : (serreGraph C.data).E) (w : ℂ) :
    (C.centeredPoint e w).1 = (flagPoint C.data e).1 :=
  (rfl)

/-- **The centred coordinate as a Möbius transformation**: the invertible matrix
`C.centeredCoord e` of the branch `e`, as an element of `GL (Fin 2) ℂ`. -/
def centeredMoebius (e : (serreGraph C.data).E) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero _ (C.det_centeredCoord_ne_zero e)

@[simp]
theorem coe_centeredMoebius (e : (serreGraph C.data).E) :
    (C.centeredMoebius e : Matrix (Fin 2) (Fin 2) ℂ) = C.centeredCoord e :=
  Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _

/-- The point at the centred coordinate `w` is the image of `w` under the Möbius transformation
`C.centeredMoebius e`. -/
theorem snd_centeredPoint (e : (serreGraph C.data).E) (w : ℂ) :
    (C.centeredPoint e w).2 = C.centeredMoebius e • (w : OnePoint ℂ) := by
  rw [centeredPoint_def, ← OnePoint.ofHomogeneous_mulVec_toHomogeneous, coe_centeredMoebius,
    OnePoint.toHomogeneous_coe]

/-- At a finite flag point `a`, the point at the centred coordinate `w` is `w + a`. -/
theorem snd_centeredPoint_of_eq_coe {e : (serreGraph C.data).E} {a : ℂ}
    (ha : (flagPoint C.data e).2 = a) (w : ℂ) :
    (C.centeredPoint e w).2 = ↑(w + a) := by
  have hv : !![(1 : ℂ), a; 0, 1] *ᵥ ![w, 1] = ![w + a, 1] := by
    ext i; fin_cases i <;> simp
  rw [centeredPoint_def, centeredCoord_def, ha, OnePoint.centeredMatrix_coe, hv,
    OnePoint.ofHomogeneous_vecCons_one]

/-- At a flag point at `∞`, the point at a nonzero centred coordinate `w` is `1 / w`. -/
theorem snd_centeredPoint_of_eq_infty {e : (serreGraph C.data).E}
    (ha : (flagPoint C.data e).2 = ∞) {w : ℂ} (hw : w ≠ 0) :
    (C.centeredPoint e w).2 = ↑(1 / w) := by
  have hv : !![(0 : ℂ), 1; 1, 0] *ᵥ ![w, 1] = ![1, w] := by
    ext i; fin_cases i <;> simp
  rw [centeredPoint_def, centeredCoord_def, ha, OnePoint.centeredMatrix_infty, hv,
    OnePoint.ofHomogeneous_eq_coe_div (by simpa using hw)]
  simp

/-- On the component of the branch `e`, distinct centred coordinates give distinct points. -/
theorem centeredPoint_injective (e : (serreGraph C.data).E) :
    Function.Injective (C.centeredPoint e) := fun w w' h ↦ by
  have h2 := congrArg Sigma.snd h
  simp only [snd_centeredPoint] at h2
  exact OnePoint.coe_injective (smul_left_cancel _ h2)

/-- The point at the centred coordinate `0` is the flag point. -/
@[simp]
theorem centeredPoint_zero (e : (serreGraph C.data).E) :
    C.centeredPoint e 0 = flagPoint C.data e := by
  rw [centeredPoint_def, centeredCoord_def, OnePoint.centeredMatrix_mulVec_zero_one,
    OnePoint.ofHomogeneous_toHomogeneous]

/-- The class in the glued curve of the point at the centred coordinate `0` is the node of the
branch. -/
theorem mk_centeredPoint_zero (e : (serreGraph C.data).E) :
    (Quotient.mk _ (C.centeredPoint e 0) : GluedCurve C.data) = nodeOfFlag C.data e.1 := by
  rw [centeredPoint_zero, mk_flagPoint]

/-- The class in the glued curve of the point at a centred coordinate moves continuously with
the coordinate. -/
theorem continuous_mk_centeredPoint (e : (serreGraph C.data).E) :
    Continuous fun w : ℂ ↦ (Quotient.mk _ (C.centeredPoint e w) : GluedCurve C.data) := by
  refine continuous_quot_mk.comp (continuous_sigmaMk.comp ?_)
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  have hw : C.centeredCoord e *ᵥ ![w, 1] ≠ 0 :=
    Matrix.mulVec_vecCons_one_ne_zero (C.det_centeredCoord_ne_zero e) w
  exact ContinuousAt.comp (g := OnePoint.ofHomogeneous)
    (f := fun w : ℂ ↦ C.centeredCoord e *ᵥ ![w, 1]) (OnePoint.continuousAt_ofHomogeneous hw)
    (by fun_prop)

/-- **The point at a centred coordinate is smooth in the coordinate.** On the component of the
branch `e`, the point `(C.centeredPoint e w).2` of the sphere `OnePoint ℂ` is `C^n` in `w`,
for `ℂ` and the sphere regarded as real surfaces, also where it passes through `∞`. -/
theorem contMDiff_centeredPoint_snd (e : (serreGraph C.data).E) {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n fun w ↦ (C.centeredPoint e w).2 := by
  refine ((contMDiff_const_smul (Matrix.GeneralLinearGroup.mkOfDetNeZero _
    (C.det_centeredCoord_ne_zero e))).comp OnePoint.contMDiff_coe_real).congr fun w ↦ ?_
  simp [centeredPoint_def, ← OnePoint.ofHomogeneous_mulVec_toHomogeneous,
    OnePoint.toHomogeneous_coe]

/-- **The centred coordinate is a chart of the normalization.** A map `F` on the normalization is
`C^n` at the point at the centred coordinate `w` of the branch `e` exactly when `F` read in that
coordinate, `F ∘ C.centeredPoint e`, is `C^n` at `w`. The point is the image of `w` under the
inclusion `ℂ → OnePoint ℂ` (`OnePoint.isLocalDiffeomorph_coe`, a local biholomorphism and so a
local diffeomorphism of the underlying real surfaces by `IsLocalDiffeomorph.restrictScalars`),
the Möbius transformation `C.centeredMoebius e`, and the inclusion of the component of `e`, each
a local diffeomorphism. -/
theorem contMDiffAt_comp_centeredPoint_iff {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {F : (Σ _ : C.V, OnePoint ℂ) → N} {e : (serreGraph C.data).E} {w : ℂ}
    {n : WithTop ℕ∞} :
    ContMDiffAt 𝓘(ℝ, ℂ) I' n (F ∘ C.centeredPoint e) w ↔
      ContMDiffAt 𝓘(ℝ, ℂ) I' n F (C.centeredPoint e w) := by
  let Φ : OnePoint ℂ ≃ₘ^(⊤ : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ :=
    Diffeomorph.constSmul 𝓘(ℝ, ℂ) ⊤ (C.centeredMoebius e)
  have hF : F ∘ C.centeredPoint e =
      ((F ∘ Sigma.mk (flagPoint C.data e).1) ∘ Φ) ∘ ((↑) : ℂ → OnePoint ℂ) :=
    funext fun w ↦ congrArg F
      (Sigma.ext (C.fst_centeredPoint e w) (heq_of_eq (C.snd_centeredPoint e w)))
  have hp : C.centeredPoint e w = ⟨(flagPoint C.data e).1, Φ w⟩ :=
    Sigma.ext (C.fst_centeredPoint e w) (heq_of_eq (C.snd_centeredPoint e w))
  rw [hF, hp, TauCeti.contMDiffAt_sigma_iff, ← Φ.contMDiffAt_comp_diffeomorph_iff le_top]
  exact ((OnePoint.isLocalDiffeomorph_coe (n := ⊤)).restrictScalars ℝ w).contMDiffAt_comp_iff
    le_top

/-- **The point at a centred coordinate is smooth in the coordinate.** The map
`C.centeredPoint e` from `ℂ` to the normalization is `C^n` for every `n`: read in the centred
coordinate, it is the identity (`TreeCurve.contMDiffAt_comp_centeredPoint_iff`). -/
theorem contMDiff_centeredPoint (e : (serreGraph C.data).E) {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (C.centeredPoint e) := fun _ ↦
  (C.contMDiffAt_comp_centeredPoint_iff (F := id)).2 contMDiffAt_id

/-- The point at a centred coordinate, as a point of the normalization, is continuous in the
coordinate. -/
theorem continuous_centeredPoint (e : (serreGraph C.data).E) : Continuous (C.centeredPoint e) :=
  (C.contMDiff_centeredPoint e (n := 0)).continuous

/-- **Closed discs in centred coordinates have a closed union.** For a set of branches `P` and
radii `r`, the union over the branches `e` in `P` of the images under `C.centeredPoint e` of the
closed disc of radius `r e` is closed in the normalization: the union is finite and each image is
compact. -/
theorem isClosed_iUnion_centeredPoint_image_closedBall
    (P : (serreGraph C.data).E → Prop) (r : (serreGraph C.data).E → ℝ) :
    IsClosed (⋃ (e) (_ : P e), C.centeredPoint e '' Metric.closedBall 0 (r e)) :=
  isClosed_iUnion_of_finite fun e ↦ isClosed_iUnion_of_finite fun _ ↦
    ((isCompact_closedBall _ _).image (C.continuous_centeredPoint e)).isClosed

/-- **Special points with dependent homogeneous coordinates are equal.** Let `y p` be nonzero
homogeneous coordinates of the position of each special point `p`. Two special points of one
component whose vectors `y` are linearly dependent are equal. -/
theorem eq_of_det_eq_zero_of_ofHomogeneous_eq {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ}
    (hy₀ : ∀ p, y p ≠ 0)
    (hy : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (p q : C.Flag × Bool ⊕ L)
    (hpq : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1)
    (h : (Matrix.of ![y p, y q]).det = 0) : p = q := by
  rw [← OnePoint.ofHomogeneous_eq_ofHomogeneous_iff (hy₀ p) (hy₀ q), hy, hy] at h
  exact C.marking.eq_of_specialPoint_snd_eq hpq h

/-- **Special points with dependent vectors are equal.** Two special points of one component
whose vectors `TreeCurve.specialVector` are linearly dependent are equal. -/
theorem eq_of_det_specialVector_eq_zero (p q : C.Flag × Bool ⊕ L)
    (hpq : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1)
    (h : (Matrix.of ![C.specialVector p, C.specialVector q]).det = 0) : p = q :=
  C.eq_of_det_eq_zero_of_ofHomogeneous_eq C.specialVector_ne_zero C.ofHomogeneous_specialVector
    p q hpq h

/-- **Radii for small gluing parameters in centred coordinates.** Some radii fit the coordinates
centred at the flag points, the homogeneous coordinates of the special points, and every gluing
parameter near `0`. -/
theorem exists_eventually_neckDiscs_centeredCoord [Finite L] :
    ∃ r : C.Flag → ℝ, ∀ᶠ τ in 𝓝 (0 : C.Flag → ℂ),
      C.NeckDiscs C.centeredCoord C.specialVector τ r :=
  C.exists_eventually_neckDiscs C.det_centeredCoord_ne_zero C.specialVector
    C.eq_of_det_specialVector_eq_zero C.specialVector_inl

/-- **The position of a special point on its class.** For invertible coordinate matrices `Z`
and the vectors `TreeCurve.specialVector`, the position of the special point `p` on its class is
the image of its point under the Möbius transformation of its component. -/
theorem smoothingPoint_specialVector {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : ∀ e, (Z e).det ≠ 0) (τ : C.Flag → ℂ) (p : C.Flag × Bool ⊕ L) :
    C.smoothingPoint Z C.specialVector τ p =
      C.smoothingMoebius Z τ (C.marking.specialPoint p).1 • (C.marking.specialPoint p).2 := by
  rw [← C.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ hZ (C.specialVector_ne_zero p),
    ofHomogeneous_specialVector]

/-- **The marks of the smoothed tree are the images of the marks.** The map
`TreeCurve.smoothingNormalizationMap` sends the mark of a label of `C` to the mark of the same
label of the smoothed tree, for gluing data with the vectors `C.specialVector`. -/
theorem smoothingNormalizationMap_marking_point
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (τ : C.Flag → ℂ)
    (h : ∃ r, C.NeckDiscs Z C.specialVector τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![C.specialVector p, C.specialVector q]).det = 0 → p = q) (l : L) :
    C.smoothingNormalizationMap τ h hy (C.marking.point l) =
      (C.smoothing τ h hy).marking.point l :=
  Sigma.ext (by rw [fst_smoothingNormalizationMap, fst_marking_point_smoothing]) <|
    heq_of_eq <| by
      rw [snd_smoothingNormalizationMap, snd_marking_point_smoothing,
        C.smoothingPoint_specialVector h.choose_spec.det_ne_zero, Marking.specialPoint_inr]

/-- **The point at a centred coordinate, in the coordinates of its branch.** The vector
`adjugate (C.centeredCoord e) *ᵥ toHomogeneous z` at the point `z` at the centred coordinate `w`
is a nonzero multiple of `![w, 1]`. -/
theorem exists_adjugate_centeredCoord_mulVec_eq_smul (e : (serreGraph C.data).E) (w : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ (C.centeredCoord e).adjugate *ᵥ
      OnePoint.toHomogeneous (C.centeredPoint e w).2 = c • ![w, 1] := by
  classical
  obtain ⟨a, ha, h⟩ := OnePoint.exists_toHomogeneous_smul_eq_smul_mulVec (C.centeredMoebius e)
    (w : OnePoint ℂ)
  refine ⟨a * (C.centeredCoord e).det, mul_ne_zero ha (C.det_centeredCoord_ne_zero e), ?_⟩
  rw [snd_centeredPoint, h, coe_centeredMoebius, OnePoint.toHomogeneous_coe, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]

/-- **A point in the centred coordinate of its branch.** A point `p` of the source of the branch
`e` whose coordinates `![a, b] = adjugate (C.centeredCoord e) *ᵥ OnePoint.toHomogeneous p.2` at
`e` have `b ≠ 0` is the point at the centred coordinate `a / b`. -/
theorem eq_centeredPoint_div {e : (serreGraph C.data).E} {p : Σ _ : C.V, OnePoint ℂ}
    (hs : (serreGraph C.data).src e = p.1)
    (hb : ((C.centeredCoord e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1 ≠ 0) :
    p = C.centeredPoint e (((C.centeredCoord e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0 /
      ((C.centeredCoord e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1) := by
  obtain ⟨v, z⟩ := p
  rw [centeredPoint_def]
  refine Sigma.ext (by rw [← serreGraph_src]; exact hs.symm) (heq_of_eq ?_)
  dsimp only at hb ⊢
  rw [← Matrix.inv_smul_eq_vec2_div_one hb, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
    OnePoint.ofHomogeneous_smul_of_ne_zero
      (mul_ne_zero (inv_ne_zero hb) (C.det_centeredCoord_ne_zero e)),
    OnePoint.ofHomogeneous_toHomogeneous]

variable {C} in
/-- **The closed neck discs are disjoint, with unique centred coordinates.** If the radii `r` fit
the necks in the centred coordinates, and the points at the centred coordinates `w` at `e` and
`w'` at `e'`, with `‖w‖ ≤ r e.1` and `‖w'‖ ≤ r e'.1`, are equal, then `e = e'` and `w = w'`. -/
theorem NeckDiscs.eq_of_centeredPoint_eq {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ}
    {r : C.Flag → ℝ} (h : C.NeckDiscs C.centeredCoord y τ r) {e e' : (serreGraph C.data).E}
    {w w' : ℂ} (hw : ‖w‖ ≤ r e.1) (hw' : ‖w'‖ ≤ r e'.1)
    (he : C.centeredPoint e w = C.centeredPoint e' w') : e = e' ∧ w = w' := by
  have hv : (flagPoint C.data e).1 = (flagPoint C.data e').1 := by
    rw [← fst_centeredPoint C e w, ← fst_centeredPoint C e' w', he]
  by_cases hf : e.1 = e'.1
  · have hee : e = e' := by
      by_contra hne
      have h2 : e' = (e.1, !e.2) := by
        obtain ⟨f, b⟩ := e
        obtain ⟨f', b'⟩ := e'
        simp only at hf
        subst hf
        cases b <;> cases b' <;> simp_all
      exact C.isTree.isAcyclic.src_ne_tgt e (by
        rw [SerreGraph.tgt_def, serreGraph_src, serreGraph_rev, serreGraph_src, ← h2]
        exact hv)
    subst hee
    exact ⟨rfl, C.centeredPoint_injective e he⟩
  · exfalso
    obtain ⟨c, -, hce⟩ := C.exists_adjugate_centeredCoord_mulVec_eq_smul e w
    obtain ⟨c', hc', hce'⟩ := C.exists_adjugate_centeredCoord_mulVec_eq_smul e' w'
    rw [← he] at hce'
    have hlt := h.lt_norm_of_norm_le e e' hf
      (by rw [C.marking.specialPoint_inl, C.marking.specialPoint_inl]; exact hv)
      _ (OnePoint.toHomogeneous_ne_zero _) (by
        rw [hce]
        simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          norm_mul, mul_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hw (norm_nonneg c))
    rw [hce'] at hlt
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, norm_mul,
      mul_one] at hlt
    have hc'' := norm_pos_iff.2 hc'
    nlinarith

variable {C} in
/-- **A closed neck disc misses the flag points of the other branches.** If the radii `r` fit
the necks in the centred coordinates, the point at the centred coordinate `w` at `e'`, with
`‖w‖ ≤ r e'.1`, is not the flag point of another branch `e`. -/
theorem NeckDiscs.centeredPoint_ne_flagPoint {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ}
    {τ : C.Flag → ℂ} {r : C.Flag → ℝ} (h : C.NeckDiscs C.centeredCoord y τ r)
    {e e' : (serreGraph C.data).E} (hee : e' ≠ e) {w : ℂ} (hw : ‖w‖ ≤ r e'.1) :
    C.centeredPoint e' w ≠ flagPoint C.data e := fun he ↦
  hee (h.eq_of_centeredPoint_eq hw (by rw [norm_zero]; exact (h.pos _).le)
    (he.trans (C.centeredPoint_zero e).symm)).1

end TreeCurve

end SymplecticGeometry.StableCurve

end
