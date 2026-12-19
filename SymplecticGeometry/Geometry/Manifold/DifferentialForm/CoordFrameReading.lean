/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Readings of forms on the coordinate frame of a chart

Let `M` be a manifold modelled on `I`, with model vector space `E`, `p` a point of `M`, and
`φ = extChartAt I p` the extended chart at `p`. Tau Ceti's `TauCeti.RoughForm.inChartAt` gives the
coordinate expression `α.inChartAt p` of a form `α` in `φ`, a form on `E`. Given a family `b` of
vectors of `E`, such as the vectors of a basis, this file reads a `1`-form `f` on the vectors `b k`,
and a `2`-form `h` on the pairs `(b i, b l)`:

* `TauCeti.RoughForm.coordFrameReading b p f z k = f.inChartAt p z ![b k]`;
* `TauCeti.RoughForm.coordFrameReading₂ b p h z i l = h.inChartAt p z ![b i, b l]`.

The coordinate expression is the pullback of the form along `φ.symm`, with the derivative taken
within `range I` (`TauCeti.RoughForm.inChartAt_eq_mpullbackWithin`). So the readings are values of
that pullback (`TauCeti.RoughForm.coordFrameReading_apply_eq_mpullbackWithin`), and values of the
form at `φ.symm z` on the images of the vectors `b k` under the derivative of `φ.symm`
(`TauCeti.RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin`, by
`TauCeti.mpullbackWithin_apply_one`; and the same for pairs, by
`TauCeti.mpullbackWithin_apply_pair`). On a manifold without boundary, the readings of a smooth
`1`-form are smooth on the chart target (`TauCeti.SmoothForm.contDiffOn_coordFrameReading`).

## Main definitions

* `TauCeti.RoughForm.coordFrameReading b p f`: the readings of a `1`-form `f` on the vectors
  `b k`, in the chart at `p`.
* `TauCeti.RoughForm.coordFrameReading₂ b p h`: the readings of a `2`-form `h` on the pairs
  `(b i, b l)`, in the chart at `p`.

## Main results

* `TauCeti.RoughForm.coordFrameReading_apply_eq_mpullbackWithin`,
  `TauCeti.RoughForm.coordFrameReading₂_apply_eq_mpullbackWithin`: the readings as values of the
  pullback along the inverse chart.
* `TauCeti.RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin`,
  `TauCeti.RoughForm.coordFrameReading₂_apply_eq_apply_mfderivWithin`: the readings as values of
  the form at `φ.symm z`.
* `TauCeti.SmoothForm.contDiffOn_coordFrameReading`: the readings of a smooth `1`-form are smooth
  on the chart target.
* `TauCeti.RoughForm.coordFrameReading_add`, `TauCeti.RoughForm.coordFrameReading_smul` and their
  neighbours: the readings are linear in the form.
* `TauCeti.RoughForm.coordFrameReading_congr`, `TauCeti.RoughForm.coordFrameReading₂_congr`: the
  readings at `z` depend only on the value of the form at `φ.symm z`.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Chapter 11.
-/

public section

noncomputable section

open Set
open scoped Manifold

namespace TauCeti.RoughForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (b : ι → E) (p : M)

/-! ### One-forms on a family of vectors -/

/-- The readings of a `1`-form `f` in the extended chart at `p` on a family `b` of vectors of the
model space: at a point `z` of the model, the vector whose entry `k` is the coordinate expression
`f.inChartAt p` of `f` at `z` evaluated on `b k`. -/
def coordFrameReading (f : RoughForm I M F 1) (z : E) : ι → F := fun k ↦
  f.inChartAt p z ![b k]

/-- The entry `k` of `coordFrameReading b p f z` is the coordinate expression of `f` at `z` on
`b k`. -/
@[simp]
theorem coordFrameReading_apply (f : RoughForm I M F 1) (z : E) (k : ι) :
    coordFrameReading b p f z k = f.inChartAt p z ![b k] :=
  (rfl)

/-- The entry `k` of `coordFrameReading b p f z` is the pullback of `f` along the inverse of the
extended chart at `p`, at `z`, evaluated on `b k`. -/
theorem coordFrameReading_apply_eq_mpullbackWithin (f : RoughForm I M F 1) (z : E) (k : ι) :
    coordFrameReading b p f z k =
      mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) f z ![b k] := by
  -- The two sides differ only in the type of `![b k]`: vectors of `E`, or tangent vectors.
  rw [coordFrameReading_apply, inChartAt_eq_mpullbackWithin]
  rfl

/-- The entry `k` of `coordFrameReading b p f z` is `f` at `φ.symm z`, for `φ = extChartAt I p`,
evaluated on the image of `b k` under the derivative of `φ.symm` within `range I` at `z`. -/
theorem coordFrameReading_apply_eq_apply_mfderivWithin (f : RoughForm I M F 1) (z : E)
    (k : ι) :
    coordFrameReading b p f z k =
      f ((extChartAt I p).symm z) ![mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z
        (b k)] := by
  rw [coordFrameReading_apply_eq_mpullbackWithin]
  -- `b k` is a vector of `E`; `mpullbackWithin_apply_one` reads it as a tangent vector at `z`.
  exact mpullbackWithin_apply_one _ _ _ _ _

@[simp]
theorem coordFrameReading_zero : coordFrameReading b p (0 : RoughForm I M F 1) = 0 := by
  ext z k
  simp

@[simp]
theorem coordFrameReading_add (f g : RoughForm I M F 1) :
    coordFrameReading b p (f + g) = coordFrameReading b p f + coordFrameReading b p g := by
  ext z k
  simp

@[simp]
theorem coordFrameReading_smul {S : Type*} [Monoid S] [DistribMulAction S F]
    [ContinuousConstSMul S F] [SMulCommClass ℝ S F] (c : S) (f : RoughForm I M F 1) :
    coordFrameReading b p (c • f) = c • coordFrameReading b p f := by
  ext z k
  simp

@[simp]
theorem coordFrameReading_neg (f : RoughForm I M F 1) :
    coordFrameReading b p (-f) = -coordFrameReading b p f := by
  ext z k
  simp

@[simp]
theorem coordFrameReading_sub (f g : RoughForm I M F 1) :
    coordFrameReading b p (f - g) = coordFrameReading b p f - coordFrameReading b p g := by
  ext z k
  simp

/-- The readings of a `1`-form at a point `z` of the model depend only on its value at
`φ.symm z`, for `φ = extChartAt I p`. -/
theorem coordFrameReading_congr {f g : RoughForm I M F 1} {z : E}
    (h : f ((extChartAt I p).symm z) = g ((extChartAt I p).symm z)) :
    coordFrameReading b p f z = coordFrameReading b p g z := by
  ext k
  rw [coordFrameReading_apply_eq_apply_mfderivWithin,
    coordFrameReading_apply_eq_apply_mfderivWithin, h]

/-! ### Two-forms on pairs of vectors of a family -/

/-- The readings of a `2`-form `h` in the extended chart at `p` on pairs of vectors of a family
`b` of vectors of the model space: at a point `z` of the model, the matrix whose entry `(i, l)` is
the coordinate expression `h.inChartAt p` of `h` at `z` evaluated on the pair `(b i, b l)`. -/
def coordFrameReading₂ (h : RoughForm I M F 2) (z : E) : ι → ι → F := fun i l ↦
  h.inChartAt p z ![b i, b l]

/-- The entry `(i, l)` of `coordFrameReading₂ b p h z` is the coordinate expression of `h` at `z`
on `(b i, b l)`. -/
@[simp]
theorem coordFrameReading₂_apply (h : RoughForm I M F 2) (z : E) (i l : ι) :
    coordFrameReading₂ b p h z i l = h.inChartAt p z ![b i, b l] :=
  (rfl)

/-- The entry `(i, l)` of `coordFrameReading₂ b p h z` is the pullback of `h` along the inverse
of the extended chart at `p`, at `z`, evaluated on `(b i, b l)`. -/
theorem coordFrameReading₂_apply_eq_mpullbackWithin (h : RoughForm I M F 2) (z : E) (i l : ι) :
    coordFrameReading₂ b p h z i l =
      mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) h z ![b i, b l] := by
  -- As for one-forms, the two sides differ only in the type of `![b i, b l]`.
  rw [coordFrameReading₂_apply, inChartAt_eq_mpullbackWithin]
  rfl

/-- The entry `(i, l)` of `coordFrameReading₂ b p h z` is `h` at `φ.symm z`, for
`φ = extChartAt I p`, evaluated on the images of `b i` and `b l` under the derivative of `φ.symm`
within `range I` at `z`. -/
theorem coordFrameReading₂_apply_eq_apply_mfderivWithin (h : RoughForm I M F 2) (z : E)
    (i l : ι) :
    coordFrameReading₂ b p h z i l =
      h ((extChartAt I p).symm z)
        ![mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z (b i),
          mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z (b l)] := by
  rw [coordFrameReading₂_apply_eq_mpullbackWithin]
  -- As for one-forms, `mpullbackWithin_apply_pair` reads `b i`, `b l` as tangent vectors.
  exact mpullbackWithin_apply_pair _ _ _ _ _ _

@[simp]
theorem coordFrameReading₂_zero : coordFrameReading₂ b p (0 : RoughForm I M F 2) = 0 := by
  ext z i l
  simp

@[simp]
theorem coordFrameReading₂_add (h h' : RoughForm I M F 2) :
    coordFrameReading₂ b p (h + h') = coordFrameReading₂ b p h + coordFrameReading₂ b p h' := by
  ext z i l
  simp

@[simp]
theorem coordFrameReading₂_smul {S : Type*} [Monoid S] [DistribMulAction S F]
    [ContinuousConstSMul S F] [SMulCommClass ℝ S F] (c : S) (h : RoughForm I M F 2) :
    coordFrameReading₂ b p (c • h) = c • coordFrameReading₂ b p h := by
  ext z i l
  simp

@[simp]
theorem coordFrameReading₂_neg (h : RoughForm I M F 2) :
    coordFrameReading₂ b p (-h) = -coordFrameReading₂ b p h := by
  ext z i l
  simp

@[simp]
theorem coordFrameReading₂_sub (h h' : RoughForm I M F 2) :
    coordFrameReading₂ b p (h - h') = coordFrameReading₂ b p h - coordFrameReading₂ b p h' := by
  ext z i l
  simp

/-- The readings of a `2`-form at a point `z` of the model depend only on its value at
`φ.symm z`, for `φ = extChartAt I p`. -/
theorem coordFrameReading₂_congr {h h' : RoughForm I M F 2} {z : E}
    (hh : h ((extChartAt I p).symm z) = h' ((extChartAt I p).symm z)) :
    coordFrameReading₂ b p h z = coordFrameReading₂ b p h' z := by
  ext i l
  rw [coordFrameReading₂_apply_eq_apply_mfderivWithin,
    coordFrameReading₂_apply_eq_apply_mfderivWithin, hh]

end TauCeti.RoughForm

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped ContDiff

/-- On a manifold without boundary, the readings `RoughForm.coordFrameReading b p f` of a smooth
`1`-form `f` on a finite family `b` are smooth on the target of the extended chart at `p`. -/
theorem contDiffOn_coordFrameReading [I.Boundaryless] [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
    (b : ι → E) (p : M) (f : SmoothForm I M F 1) :
    ContDiffOn ℝ ∞ (RoughForm.coordFrameReading b p f.val) (extChartAt I p).target :=
  contDiffOn_pi.2 fun k ↦ (contDiffOn_mpullbackWithin_extChartAt_symm_apply f p ![b k]).congr
    fun y _ ↦ RoughForm.coordFrameReading_apply_eq_mpullbackWithin b p f.val y k

end TauCeti.SmoothForm

end
