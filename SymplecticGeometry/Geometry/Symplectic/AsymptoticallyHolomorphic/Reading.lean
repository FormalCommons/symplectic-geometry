/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Unitary
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Connection
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart
public import SymplecticGeometry.Analysis.Normed.Operator.LinearIsometryEquiv
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionField
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Sections read in rescaled unitary charts, and their jet norms

Let `D` be rescaled unitary charts (`SymplecticGeometry.RescaledUnitaryCharts`) for a principal
`Circle`-bundle `P`. For a power `k` and a point `x`, the chart `D.chart k x` and the frame
`D.frame k x` turn a section `s` of the line bundle `PowerBundle P k` into a complex function on
`StdSpace ι`: its value at `z` is the coordinate of `s` at the point `(D.chart k x).symm z`, in the
unitary frame `[D.frame k x _, 1]` of that fibre. This is `D.reading k x s`, and
`SymplecticGeometry.RescaledUnitaryCharts.apply_chart_symm_eq_mk` recovers `s` from it. The
reading is complex linear in `s`. At each `z` it is the image of the value of `s` under the linear
isometry `D.fibreEquiv k x z` of the fibre onto `ℂ` given by the frame; the reading is also the
inner product of the vector of coordinate `1` with that value (the inner product being
conjugate-linear in its first argument). Over `ℝ`, the same coordinate is the continuous linear
equivalence `D.fibreEquivL k x z`, in which connection fields and trivializations read the fibre.

The `r`-jet norm `D.jetNorm k r s x` is the jet norm `SymplecticGeometry.jetNormAt ℝ r` of the
reading at the centre `0` of the chart: the sum, over the orders `j ≤ r`, of the norms of the
`j`-th derivatives (Mathlib's `iteratedFDeriv`) of the reading there. Its lemmas come from those
of `jetNormAt`. It is nonnegative and monotone in `r`; for `k₀ ≤ k` its order `0` is the norm of
`s x`, since the chart sends `x` to `0` (`SymplecticGeometry.RescaledUnitaryCharts.chart_symm_zero`)
and the frame is unitary; it vanishes on the zero section, is unchanged by negation, and scales
by `‖c‖` under multiplication by `c : ℂ`; and for sections whose readings are `C^r` at `0` it
satisfies the triangle inequality, also over finite sums.

The connection `powerConnection α k` is read in the same chart and frame as
`D.connectionReading k x s z = df_z + i A₀(z) f(z)`, for `f` the reading of `s` and
`A₀(z) v = -ω₀(z, v) / 2` the model connection form, `ω₀` being `stdForm ι`: it is
`SymplecticGeometry.modelConnection` of the reading. The `∂̄` reading is
`SymplecticGeometry.modelDbarWith` for the structure `J` pushed forward by the chart, so that its
linearity, Leibniz rules and smoothness come from the lemmas on that operator.
`SymplecticGeometry.RescaledUnitaryCharts.powerConnection_chart_symm_apply` shows that, at a
point `z` of the ball of radius `ρ₀ * √k` where the reading of `s` is differentiable, this is the
coordinate of `D_k s` in the frame, at the image of `z` and on the image of a vector under the
derivative of the inverse chart. It follows from the local
formula `SymplecticGeometry.powerConnection_apply_frame`, applied to the frame, which is smooth on
the image of that ball, and from `SymplecticGeometry.RescaledUnitaryCharts.connectionForm_eq_model`.
Since `A₀` is linear in `z`, the `r`-jet norm of the connection reading at `z` is at most a
constant, depending only on `r`, times `(1 + ‖z‖)` and the `(r + 1)`-jet norm of the reading
(`SymplecticGeometry.exists_jetNormAt_modelConnection_le`, from
`SymplecticGeometry.jetNormAt_bilinear_le`).
So in the coordinate of the frame the connection reads as `d + A`, for the model connection
field `A = SymplecticGeometry.modelConnectionField`
(`SymplecticGeometry.RescaledUnitaryCharts.fibreEquiv_powerConnection_chart_symm_apply`); in the
real-linear coordinates `D.fibreEquivL k x`, this says that `A` is a connection field of
`powerConnection α k` in the chart
(`SymplecticGeometry.RescaledUnitaryCharts.isConnectionFieldAt_powerConnection_chart`).
The `∂̄` reading `D.dbarReading k x s z` is Tau Ceti's complex-antilinear part
`TauCeti.complexAntilinearPart` of `D.connectionReading k x s z`, for the structure `J` pushed
forward by the chart at `z` and multiplication by `i` on `ℂ`. For `k₀ ≤ k`, at a point `z` of the
ball of radius `ρ₀ * √k` where the reading of `s` is differentiable, it is the `(0,1)`-part
`J.zeroOnePart (powerConnection α k s)` read in the chart and the frame
(`SymplecticGeometry.RescaledUnitaryCharts.zeroOnePart_powerConnection_chart_symm_apply`), since
the derivative of the inverse chart carries the pushed-forward structure to `J`
(`TauCeti.SmoothAlmostComplexStructure.mfderiv_symm_apply_chartPushforward_apply`). Both readings
commute with multiplication by `c : ℂ`, and are additive on sections whose readings are
differentiable at `z`.
The `r`-jet norm of the `∂̄` reading, `D.dbarJetNorm k r s x`, is its jet norm at `0`; it is
nonnegative and monotone in `r`, vanishes on the zero section, is unchanged by negation, scales by
`‖c‖` under multiplication by `c : ℂ`, and satisfies the triangle inequality for sections whose
readings are differentiable near `0` and whose `∂̄` readings are `C^r` at `0`, also over finite
sums. On a boundaryless manifold, at each point `z` of the ball of radius `ρ₀ * √k` where the
reading of `s` is `C^(r + 1)`, the `r`-jet norm at `z` of the `∂̄` reading is at most a constant,
depending only on `D` and `r`, times `(1 + ‖z‖)` and the `(r + 1)`-jet norm at `z` of the reading
(`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_dbarReading_le_jetNormAt`): this
combines `SymplecticGeometry.exists_jetNormAt_modelDbarWith_le` with the uniform bound on the jets
of the pushed-forward structure
(`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_chartPushforward_le`). At the centre,
for `0 < ρ₀` and `k₀ ≤ k` with `k ≠ 0`, it bounds `D.dbarJetNorm k r s x` by a constant times
the `(r + 1)`-jet norm of `s`
(`SymplecticGeometry.RescaledUnitaryCharts.exists_dbarJetNorm_le_jetNorm`).

These are the chart norms by which the estimates on asymptotically holomorphic sequences of
sections are stated, in the rescaled metrics `k ω(·, J ·)`.

For a complex function `f` on the chart, its `∂̄` is the flat `∂̄`
`SymplecticGeometry.flatDbarWith` for the same structure. The product of a section `s` with a
function `g : M → ℂ` reads as the product of the readings, and its connection and `∂̄` readings
obey the Leibniz rule
(`SymplecticGeometry.RescaledUnitaryCharts.dbarReading_fun_smul`). With the Leibniz bound
`SymplecticGeometry.jetNormAt_fun_smul_le`, this bounds the jet norms of `g • s` and of its `∂̄`
(`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_fun_smul_le`,
`SymplecticGeometry.RescaledUnitaryCharts.dbarJetNorm_fun_smul_le`).

The pairs of conditions "the reading and the `∂̄` reading are smooth at `0`" are kept by sums,
negatives and complex multiples
(`SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_and_dbarReading_add` and its
neighbours). Since the frame is smooth near the centre of its chart, the section `[frame, f]` is
`C^n` at the centre when `f` is
(`SymplecticGeometry.RescaledUnitaryCharts.contMDiffAt_totalSpaceMk_frame`); hence a section whose
reading at `x` is smooth at `0` is smooth at `x` as a map into the total space
(`SymplecticGeometry.RescaledUnitaryCharts.contMDiffAt_of_contDiffAt_reading`).
Conversely, the reading of a section that is smooth at `x` is smooth at `0`, since it is the
Hermitian product of the unit vector of the frame with the section, composed with the inverse
chart (`SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_zero_of_contMDiffAt`).

The reading near `z` depends only on the germ of the section at `(D.chart k x).symm z`
(`SymplecticGeometry.RescaledUnitaryCharts.reading_eventuallyEq`), so the jet norms at `x` depend
only on its germ at `x`
(`SymplecticGeometry.RescaledUnitaryCharts.jetNorm_congr_of_eventuallyEq`,
`SymplecticGeometry.RescaledUnitaryCharts.dbarJetNorm_congr_of_eventuallyEq`).

The asymptotically holomorphic sequences, stated with these norms, are in
`SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff
open TauCeti Bundle Metric
open scoped Topology

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- The coordinate of the fibre of `PowerBundle P k` at `(D.chart k x).symm z` in the unitary
frame `[D.frame k x _, 1]`: the complex linear isometry `SymplecticGeometry.PowerBundle.frameEquiv`
of that fibre onto `ℂ` for the frame. -/
noncomputable def fibreEquiv (k : ℕ) (x : M) (z : StdSpace ι) :
    PowerBundle P k ((D.chart k x).symm z) ≃ₗᵢ[ℂ] ℂ :=
  PowerBundle.frameEquiv (D.frame k x ((D.chart k x).symm z))

theorem fibreEquiv_def (k : ℕ) (x : M) (z : StdSpace ι) :
    D.fibreEquiv k x z = PowerBundle.frameEquiv (D.frame k x ((D.chart k x).symm z)) :=
  (rfl)

/-- The coordinate of the class of the frame and of `w` is `w`, as a complex number. -/
@[simp]
theorem fibreEquiv_mk (k : ℕ) (x : M) (z : StdSpace ι) (w : 𝕃 k) :
    D.fibreEquiv k x z (AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z)) w) =
      CharacterLine.toComplex _ w := by
  rw [fibreEquiv_def, PowerBundle.frameEquiv_mk]

/-- The vector of coordinate `w` is the class of the frame and of `w`, seen in the model fibre
`CharacterLine (ContinuousMonoidHom.id Circle ^ k)`. -/
theorem fibreEquiv_symm_apply (k : ℕ) (x : M) (z : StdSpace ι) (w : ℂ) :
    (D.fibreEquiv k x z).symm w =
      AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
        ((CharacterLine.toComplex _).symm w) := by
  rw [fibreEquiv_def, PowerBundle.frameEquiv_symm_apply]

/-- The coordinate `D.fibreEquiv k x z` of the fibre of `PowerBundle P k` at
`(D.chart k x).symm z`, seen as a continuous `ℝ`-linear equivalence onto `ℂ`, in the form in which
connection fields (`CovariantDerivative.IsConnectionFieldAt`) take a family of fibre coordinates. -/
noncomputable def fibreEquivL (k : ℕ) (x : M) (z : StdSpace ι) :
    PowerBundle P k ((D.chart k x).symm z) ≃L[ℝ] ℂ :=
  (LinearIsometryEquiv.restrictScalars ℝ (D.fibreEquiv k x z)).toContinuousLinearEquiv

theorem fibreEquivL_def (k : ℕ) (x : M) (z : StdSpace ι) :
    D.fibreEquivL k x z =
      (LinearIsometryEquiv.restrictScalars ℝ (D.fibreEquiv k x z)).toContinuousLinearEquiv :=
  (rfl)

@[simp]
theorem fibreEquivL_apply (k : ℕ) (x : M) (z : StdSpace ι)
    (v : PowerBundle P k ((D.chart k x).symm z)) :
    D.fibreEquivL k x z v = D.fibreEquiv k x z v := by
  rw [fibreEquivL_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_restrictScalars]

@[simp]
theorem fibreEquivL_symm_apply (k : ℕ) (x : M) (z : StdSpace ι) (w : ℂ) :
    (D.fibreEquivL k x z).symm w = (D.fibreEquiv k x z).symm w := by
  rw [fibreEquivL_def, LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_restrictScalars, LinearIsometryEquiv.coe_restrictScalars]

/-- The **reading of a section** `s` of `PowerBundle P k` in the chart `D.chart k x` and the
frame `D.frame k x`: the complex function on `StdSpace ι` whose value at `z` is the coordinate
`D.fibreEquiv k x z` of `s ((D.chart k x).symm z)` in the frame `[D.frame k x _, 1]` of its
fibre. -/
noncomputable def reading (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) : StdSpace ι → ℂ :=
  fun z ↦ D.fibreEquiv k x z (s ((D.chart k x).symm z))

theorem reading_def (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.reading k x s z = D.fibreEquiv k x z (s ((D.chart k x).symm z)) :=
  (rfl)

/-- The coordinate of the value of a section at `(D.chart k x).symm z` is its reading at `z`. -/
@[simp]
theorem fibreEquiv_apply (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.fibreEquiv k x z (s ((D.chart k x).symm z)) = D.reading k x s z :=
  (D.reading_def k x s z).symm

/-- A section is recovered from its reading: at the point `(D.chart k x).symm z`, it is the
class of the frame and of the reading at `z`. -/
theorem apply_chart_symm_eq_mk (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    s ((D.chart k x).symm z) = AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
      ((CharacterLine.toComplex _).symm (D.reading k x s z)) := by
  rw [← fibreEquiv_symm_apply, reading_def, LinearIsometryEquiv.symm_apply_apply]

/-- On the image of the ball of radius `ρ₀ * √k` under the inverse chart, a section is the class
of the frame and of its reading at the chart's value. -/
theorem apply_eq_mk_reading_chart {k : ℕ} (hk : k₀ ≤ k) (x : M) (s : Π y, PowerBundle P k y)
    {y : M} (hy : y ∈ (D.chart k x).symm '' ball 0 (ρ₀ * √k)) :
    s y = AssociatedBundle.mk Circle (D.frame k x y)
      ((CharacterLine.toComplex _).symm (D.reading k x s (D.chart k x y))) := by
  obtain ⟨z, hz, rfl⟩ := hy
  have h := D.apply_chart_symm_eq_mk k x s z
  rw [PartialDiffeomorph.symm_toPartialEquiv] at h
  rw [PartialDiffeomorph.symm_toPartialEquiv, (D.chart k x).right_inv
    (D.ball_subset_target hk x hz), h]

/-- The coordinate of a vector `v` of the fibre is the inner product of the vector of
coordinate `1` with `v`, the inner product being conjugate-linear in its first argument. -/
theorem inner_fibreEquiv_symm_one (k : ℕ) (x : M) (z : StdSpace ι)
    (v : PowerBundle P k ((D.chart k x).symm z)) :
    inner ℂ ((D.fibreEquiv k x z).symm 1) v = D.fibreEquiv k x z v :=
  (D.fibreEquiv k x z).inner_symm_one_left v

/-- The reading of a section at `z` is the inner product of the vector of coordinate `1` with
the value of the section at `(D.chart k x).symm z`. -/
theorem inner_fibreEquiv_symm_one_apply (k : ℕ) (x : M) (s : Π y, PowerBundle P k y)
    (z : StdSpace ι) :
    inner ℂ ((D.fibreEquiv k x z).symm 1) (s ((D.chart k x).symm z)) = D.reading k x s z := by
  rw [inner_fibreEquiv_symm_one, fibreEquiv_apply]

@[simp]
theorem reading_add (k : ℕ) (x : M) (s t : Π y, PowerBundle P k y) :
    D.reading k x (s + t) = D.reading k x s + D.reading k x t := by
  ext z
  simp only [reading_def, Pi.add_apply, map_add]

@[simp]
theorem reading_smul (k : ℕ) (x : M) (c : ℂ) (s : Π y, PowerBundle P k y) :
    D.reading k x (c • s) = c • D.reading k x s := by
  ext z
  simp only [reading_def, Pi.smul_apply, map_smul]

@[simp]
theorem reading_zero (k : ℕ) (x : M) : D.reading k x (0 : Π y, PowerBundle P k y) = 0 := by
  simpa using D.reading_smul k x 0 0

@[simp]
theorem reading_neg (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) :
    D.reading k x (-s) = -D.reading k x s := by
  ext z
  simp only [reading_def, Pi.neg_apply, map_neg]

@[simp]
theorem reading_sub (k : ℕ) (x : M) (s t : Π y, PowerBundle P k y) :
    D.reading k x (s - t) = D.reading k x s - D.reading k x t := by
  ext z
  simp only [reading_def, Pi.sub_apply, map_sub]

@[simp]
theorem reading_sum {κ : Type*} (k : ℕ) (x : M) (t : Finset κ) (s : κ → Π y, PowerBundle P k y) :
    D.reading k x (∑ i ∈ t, s i) = ∑ i ∈ t, D.reading k x (s i) := by
  ext z
  simp only [reading_def, Finset.sum_apply, map_sum]

/-- The reading has the norm of the section: at `z`, it is `‖s ((D.chart k x).symm z)‖`. -/
@[simp]
theorem norm_reading (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    ‖D.reading k x s z‖ = ‖s ((D.chart k x).symm z)‖ := by
  rw [reading_def, LinearIsometryEquiv.norm_map]

/-- The reading of `s` vanishes at `z` exactly where `s` vanishes at `(D.chart k x).symm z`. -/
@[simp]
theorem reading_eq_zero_iff (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.reading k x s z = 0 ↔ s ((D.chart k x).symm z) = 0 := by
  rw [← norm_eq_zero, norm_reading, norm_eq_zero]

/-- At the centre `0`, the reading has the norm of the section at `x`. -/
theorem norm_reading_apply_zero {k : ℕ} (hk : k₀ ≤ k) (x : M) (s : Π y, PowerBundle P k y) :
    ‖D.reading k x s 0‖ = ‖s x‖ :=
  (D.norm_reading k x s 0).trans <|
    congrArg (fun y ↦ ‖s y‖) (D.chart_symm_zero hk x)

/-- For a pair `s` of sections with `η / 2 ≤ ‖s x‖ ≤ 2 * ‖(s x).1‖`, the reading of the first
component at the centre `0` has norm at least `η / 4`. -/
theorem div_four_le_norm_reading_fst_apply_zero {k : ℕ} (hk : k₀ ≤ k) {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {η : ℝ} (hη : η / 2 ≤ ‖s x‖)
    (hs : ‖s x‖ ≤ 2 * ‖(s x).1‖) :
    η / 4 ≤ ‖D.reading k x (fun y ↦ (s y).1) 0‖ := by
  rw [D.norm_reading_apply_zero hk]
  linarith

/-- For `η > 0` and a pair `s` of sections with `η / 2 ≤ ‖s x‖ ≤ 2 * ‖(s x).1‖`, the reading of
the first component does not vanish at the centre `0`. -/
theorem reading_fst_apply_zero_ne_zero {k : ℕ} (hk : k₀ ≤ k) {x : M}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {η : ℝ} (hη₀ : 0 < η)
    (hη : η / 2 ≤ ‖s x‖) (hs : ‖s x‖ ≤ 2 * ‖(s x).1‖) :
    D.reading k x (fun y ↦ (s y).1) 0 ≠ 0 :=
  norm_pos_iff.1 <| (by positivity : 0 < η / 4).trans_le
    (D.div_four_le_norm_reading_fst_apply_zero hk hη hs)

/-- The reading preserves inner products: at `z`, the inner product of the readings of `s` and
`t` is that of the values of `s` and `t` at `(D.chart k x).symm z`. -/
theorem inner_reading (k : ℕ) (x : M) (s t : Π y, PowerBundle P k y) (z : StdSpace ι) :
    inner ℂ (D.reading k x s z) (D.reading k x t z) =
      inner ℂ (s ((D.chart k x).symm z)) (t ((D.chart k x).symm z)) := by
  simp only [reading_def, LinearIsometryEquiv.inner_map_map]

/-- The **`r`-jet norm at `x`** of a section `s` of `PowerBundle P k`: the jet norm
`SymplecticGeometry.jetNormAt ℝ r` at `0` of the reading of `s` in the chart and the frame
centred at `x`, that is, the sum over the orders `j ≤ r` of the norms of its `j`-th derivatives
at `0`. -/
noncomputable def jetNorm (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) : ℝ :=
  jetNormAt ℝ r (D.reading k x s) 0

theorem jetNorm_def (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    D.jetNorm k r s x = jetNormAt ℝ r (D.reading k x s) 0 :=
  (rfl)

theorem jetNorm_nonneg (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    0 ≤ D.jetNorm k r s x := by
  rw [jetNorm_def]
  exact jetNormAt_nonneg _ _ _

/-- The jet norm grows with the order. -/
theorem jetNorm_mono (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    Monotone fun r ↦ D.jetNorm k r s x := by
  simpa only [jetNorm_def] using jetNormAt_mono (D.reading k x s) 0

/-- The jet norm of order `0` is the norm of the section at the centre. -/
theorem jetNorm_zero {k : ℕ} (hk : k₀ ≤ k) (s : Π y, PowerBundle P k y) (x : M) :
    D.jetNorm k 0 s x = ‖s x‖ := by
  rw [jetNorm_def, jetNormAt_zero, D.norm_reading_apply_zero hk]

/-- The norm of a section at the centre is at most its jet norm there, of any order. -/
theorem norm_le_jetNorm {k : ℕ} (hk : k₀ ≤ k) (r : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    ‖s x‖ ≤ D.jetNorm k r s x :=
  (D.jetNorm_zero hk s x).ge.trans (D.jetNorm_mono k s x (Nat.zero_le r))

/-- The norm at the centre of a pair of sections, the larger of the norms of its components, is
at most the larger of the jet norms of the two components there, of any order. -/
theorem norm_le_max_jetNorm {k : ℕ} (hk : k₀ ≤ k) (r : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) :
    ‖s x‖ ≤ max (D.jetNorm k r (fun y ↦ (s y).1) x) (D.jetNorm k r (fun y ↦ (s y).2) x) :=
  max_le_max (D.norm_le_jetNorm hk r (fun y ↦ (s y).1) x)
    (D.norm_le_jetNorm hk r (fun y ↦ (s y).2) x)

/-- The zero section has jet norm `0`. -/
@[simp]
theorem jetNorm_zero_fun (k r : ℕ) (x : M) :
    D.jetNorm k r (0 : Π y, PowerBundle P k y) x = 0 := by
  rw [jetNorm_def, reading_zero, jetNormAt_zero_fun]

@[simp]
theorem jetNorm_neg (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    D.jetNorm k r (-s) x = D.jetNorm k r s x := by
  rw [jetNorm_def, jetNorm_def, reading_neg, jetNormAt_neg]

/-- The **triangle inequality for jet norms**, for sections whose readings are `C^r` at `0`. -/
theorem jetNorm_add_le {k r : ℕ} {s t : Π y, PowerBundle P k y} {x : M}
    (hs : ContDiffAt ℝ r (D.reading k x s) 0) (ht : ContDiffAt ℝ r (D.reading k x t) 0) :
    D.jetNorm k r (s + t) x ≤ D.jetNorm k r s x + D.jetNorm k r t x := by
  simpa only [jetNorm_def, reading_add] using jetNormAt_add_le hs ht

/-- The **triangle inequality for jet norms** over a finite sum of sections whose readings are
`C^r` at `0`. -/
theorem jetNorm_sum_le {κ : Type*} {k r : ℕ} {x : M} {t : Finset κ}
    {s : κ → Π y, PowerBundle P k y} (hs : ∀ i ∈ t, ContDiffAt ℝ r (D.reading k x (s i)) 0) :
    D.jetNorm k r (∑ i ∈ t, s i) x ≤ ∑ i ∈ t, D.jetNorm k r (s i) x := by
  simpa only [jetNorm_def, reading_sum] using jetNormAt_sum_le hs

/-- The **triangle inequality for jet norms** over a finite sum of sections whose readings are
smooth at `0`. -/
theorem jetNorm_sum_le_of_contDiffAt_infty {κ : Type*} {k r : ℕ} {x : M} {t : Finset κ}
    {s : κ → Π y, PowerBundle P k y} (hs : ∀ i ∈ t, ContDiffAt ℝ ∞ (D.reading k x (s i)) 0) :
    D.jetNorm k r (∑ i ∈ t, s i) x ≤ ∑ i ∈ t, D.jetNorm k r (s i) x :=
  D.jetNorm_sum_le fun i hi ↦ contDiffAt_infty.1 (hs i hi) r

/-- The jet norm of a complex multiple `c • s` is `‖c‖` times that of `s`. -/
@[simp]
theorem jetNorm_smul (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) (c : ℂ) :
    D.jetNorm k r (c • s) x = ‖c‖ * D.jetNorm k r s x := by
  rw [jetNorm_def, jetNorm_def, reading_smul, jetNormAt_smul]

/-! ### The connection and `∂̄` read in the chart -/

/-- The **connection read in the chart**: at `z`, the model connection
`SymplecticGeometry.modelConnection f z`, that is the real-linear map
`v ↦ df_z v - (ω₀(z, v) / 2) • (i f(z))` on `StdSpace ι`, for `f` the reading of `s` and `ω₀`
the standard symplectic form. It is `df_z + i A₀(z) f(z)`, with `A₀(z) v = -ω₀(z, v) / 2` the
model connection form of the rescaled unitary charts
(`SymplecticGeometry.RescaledUnitaryCharts.connectionForm_eq_model`). For `k₀ ≤ k`, at a point `z`
of the ball of radius `ρ₀ * √k` where `f` is differentiable, it is `powerConnection α k s` read in
the chart and the frame
(`SymplecticGeometry.RescaledUnitaryCharts.powerConnection_chart_symm_apply`). -/
noncomputable def connectionReading (k : ℕ) (x : M) (s : Π y, PowerBundle P k y)
    (z : StdSpace ι) : StdSpace ι →L[ℝ] ℂ :=
  modelConnection (D.reading k x s) z

theorem connectionReading_def (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.connectionReading k x s z = modelConnection (D.reading k x s) z :=
  (rfl)

theorem connectionReading_apply (k : ℕ) (x : M) (s : Π y, PowerBundle P k y)
    (z v : StdSpace ι) :
    D.connectionReading k x s z v = fderiv ℝ (D.reading k x s) z v -
      (2⁻¹ * stdForm ι z v : ℝ) • (Complex.I * D.reading k x s z) := by
  rw [connectionReading_def, modelConnection_apply]

/-- The connection read in the chart is additive on sections whose readings are differentiable
at `z`. -/
theorem connectionReading_add {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hs : DifferentiableAt ℝ (D.reading k x s) z) (ht : DifferentiableAt ℝ (D.reading k x t) z) :
    D.connectionReading k x (s + t) z =
      D.connectionReading k x s z + D.connectionReading k x t z := by
  simp only [connectionReading_def, reading_add, modelConnection_add hs ht]

@[simp]
theorem connectionReading_neg (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.connectionReading k x (-s) z = -D.connectionReading k x s z := by
  simp only [connectionReading_def, reading_neg, modelConnection_neg]

@[simp]
theorem connectionReading_smul (k : ℕ) (x : M) (c : ℂ) (s : Π y, PowerBundle P k y)
    (z : StdSpace ι) :
    D.connectionReading k x (c • s) z = c • D.connectionReading k x s z := by
  simp only [connectionReading_def, reading_smul, modelConnection_smul]

@[simp]
theorem connectionReading_zero (k : ℕ) (x : M) (z : StdSpace ι) :
    D.connectionReading k x (0 : Π y, PowerBundle P k y) z = 0 := by
  simp only [connectionReading_def, reading_zero, modelConnection_zero]

/-- **The connection in a rescaled unitary chart.** For `k₀ ≤ k`, at a point `z` of the ball of
radius `ρ₀ * √k` where the reading of `s` is differentiable, `D_k s` at `(D.chart k x).symm z`,
evaluated on the image of `v` under the derivative of the inverse chart, is the class of the frame
and of the connection read in the chart, `D.connectionReading k x s z v`. -/
theorem powerConnection_chart_symm_apply (hα : IsCircleConnectionForm α)
    {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z) (v : StdSpace ι) :
    powerConnection α k s ((D.chart k x).symm z)
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z v) =
      AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
        ((CharacterLine.toComplex _).symm (D.connectionReading k x s z v)) := by
  set ψ := D.chart k x
  have hzt : z ∈ ψ.target := D.ball_subset_target hk x hz
  have hψz : ψ (ψ.symm z) = z := ψ.right_inv hzt
  have hU : IsOpen (ψ.symm '' ball 0 (ρ₀ * √k)) := D.isOpen_image_symm_ball hk x le_rfl
  -- The coordinate of `s` in the frame, as a function on `M` with values in the model
  -- fibre, is
  -- `g ∘ ψ`, with `g` the reading followed by the real-linear equivalence `L`.
  set L : ℂ ≃L[ℝ] 𝕃 k := (CharacterLine.toComplexReal _).symm
  have hL (w : ℂ) : L w = (CharacterLine.toComplex _).symm w :=
    CharacterLine.toComplexReal_symm_apply _ w
  set g : StdSpace ι → 𝕃 k := L ∘ D.reading k x s
  have hgw (w : StdSpace ι) : g w = L (D.reading k x s w) := rfl
  have hg : HasFDerivAt g ((L : ℂ →L[ℝ] 𝕃 k).comp (fderiv ℝ (D.reading k x s) z)) z :=
    L.hasFDerivAt.comp z hs.hasFDerivAt
  have hψ : MDifferentiableAt I 𝓘(ℝ, StdSpace ι) ψ (ψ.symm z) :=
    ψ.mdifferentiableAt (by simp) (ψ.map_target hzt)
  have hgd : MDifferentiableAt 𝓘(ℝ, StdSpace ι) 𝓘(ℝ, 𝕃 k) g z :=
    hg.differentiableAt.mdifferentiableAt
  have hf : MDifferentiableAt I 𝓘(ℝ, 𝕃 k) (g ∘ ψ) (ψ.symm z) := (hψz ▸ hgd).comp _ hψ
  have hsf : ∀ y ∈ ψ.symm '' ball 0 (ρ₀ * √k),
      s y = AssociatedBundle.mk Circle (D.frame k x y) ((g ∘ ψ) y) := by
    intro y hy
    rw [Function.comp_apply, hgw, hL]
    exact D.apply_eq_mk_reading_chart hk x s hy
  -- The connection form in the frame, read in the chart, is the model.
  have hc : (k : ℝ) * mpullback I (I.prod (𝓡 1))
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, D.frame k x y⟩) α.val (ψ.symm z)
        ![mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm z v] = -(2⁻¹ * stdForm ι z v) := by
    have h0 := D.connectionForm_eq_model hk x z hz v
    rwa [mpullback_apply_one (v := (v : TangentSpace 𝓘(ℝ, StdSpace ι) z)),
      (stdForm ι).radialPrimitive_apply z v] at h0
  have hsm (c w : ℂ) : c • L w = L (c * w) := by
    rw [hL, hL, ← map_smul, smul_eq_mul]
  have hxU : ψ.symm z ∈ ψ.symm '' ball 0 (ρ₀ * √k) := ⟨z, hz, rfl⟩
  rw [powerConnection_apply_frame α k hα
      (((D.contMDiffOn_frame hk x).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)) hf
      (Filter.eventually_of_mem (hU.mem_nhds hxU) hsf),
    TauCeti.mvfderiv_comp_apply_of_differentiableAt (by rw [hψz]; exact hg.differentiableAt) hψ,
    mvfderiv_eq_mfderiv_apply,
    ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hzt v, hψz,
    hg.fderiv, Function.comp_apply, hψz, hgw, hsm,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← map_add, hL,
    connectionReading_apply]
  congr 2
  push_cast
  rw [mul_assoc Complex.I, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hc, Complex.real_smul]
  push_cast
  ring

/-- **The connection in the frame of a rescaled unitary chart.** For `k₀ ≤ k`, at a point `z` of
the ball of radius `ρ₀ * √k` where the reading `f` of `s` is differentiable, the coordinate in the
frame of `D_k s` at `(D.chart k x).symm z`, evaluated on the image of `v` under the derivative of
the inverse chart, is `Df(z)(v) + A₀(z)(v)(f z)`, for the model connection field
`A₀ = SymplecticGeometry.modelConnectionField`. -/
theorem fibreEquiv_powerConnection_chart_symm_apply (hα : IsCircleConnectionForm α)
    {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z) (v : StdSpace ι) :
    D.fibreEquiv k x z (powerConnection α k s ((D.chart k x).symm z)
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z v)) =
      fderiv ℝ (D.reading k x s) z v + modelConnectionField z v (D.reading k x s z) := by
  rw [D.powerConnection_chart_symm_apply hα hk hz hs v, fibreEquiv_mk,
    (CharacterLine.toComplex _).apply_symm_apply, connectionReading_def,
    modelConnection_apply_eq_fderiv_add]

/-- **The connection on `L^k` in the frame, as a connection field.** For `k₀ ≤ k` and a point
`y` of the ball of radius `ρ₀ * √k`, `powerConnection α k` reads at `y` as `d + A₀`, for the
model connection field `A₀ = SymplecticGeometry.modelConnectionField`, in the chart
`D.chart k x` and the real-linear coordinates `D.fibreEquivL k x` to `ℂ`, for
readings on any neighbourhood `U` of `y` (`CovariantDerivative.IsConnectionFieldAt`). -/
theorem isConnectionFieldAt_powerConnection_chart (hα : IsCircleConnectionForm α) {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {U : Set (StdSpace ι)} {y : StdSpace ι} (hy : y ∈ ball 0 (ρ₀ * √k))
    (hU : U ∈ 𝓝 y) :
    CovariantDerivative.IsConnectionFieldAt (powerConnection α k) (D.chart k x) U
      (fun y ↦ (D.fibreEquivL k x y : PowerBundle P k ((D.chart k x).symm y) →L[ℝ] ℂ))
      modelConnectionField y := by
  refine CovariantDerivative.isConnectionFieldAt_iff.2 fun τ g hg hgy v ↦ ?_
  simp only [ContinuousLinearEquiv.coe_coe, fibreEquivL_apply] at hg ⊢
  have hr : D.reading k x τ =ᶠ[𝓝 y] g :=
    Filter.eventually_of_mem hU fun y' hy' ↦ by rw [hg y' hy', reading_def]
  rw [D.fibreEquiv_powerConnection_chart_symm_apply hα hk hy (hgy.congr_of_eventuallyEq hr) v,
    hr.fderiv_eq, hr.eq_of_nhds]

/-- The **`∂̄` reading of a section** `s` of `PowerBundle P k` at `z`: the model `∂̄`
`SymplecticGeometry.modelDbarWith` of the reading of `s`, for the structure `J` pushed forward by
the chart, that is the complex-antilinear part (Tau Ceti's `TauCeti.complexAntilinearPart`) of the
connection read in the chart, `D.connectionReading k x s z`, for that structure at `z` and
multiplication by `i` on `ℂ`. For `k₀ ≤ k`, at a point `z` of the ball of radius `ρ₀ * √k` where
the reading of `s` is differentiable, it is the `(0,1)`-part `J.zeroOnePart` of `D_k s` read in
the chart and the frame
(`SymplecticGeometry.RescaledUnitaryCharts.zeroOnePart_powerConnection_chart_symm_apply`). -/
noncomputable def dbarReading (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    StdSpace ι →L[ℝ] ℂ :=
  modelDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (D.reading k x s) z

theorem dbarReading_def (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.dbarReading k x s z =
      modelDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
        (D.reading k x s) z :=
  (rfl)

/-- The `∂̄` reading of `s` at `z`, applied to `v`, is `½ (∇v + i ∇(J_z v))`, for `∇` the
connection read in the chart at `z` and `J_z` the structure `J` pushed forward by the chart
at `z`. -/
theorem dbarReading_apply (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z v : StdSpace ι) :
    D.dbarReading k x s z v = (2⁻¹ : ℝ) • (D.connectionReading k x s z v +
      Complex.I * D.connectionReading k x s z
        (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z v)) := by
  rw [dbarReading_def, modelDbarWith_apply, connectionReading_def]

/-- **The `∂̄` reading is `∂̄ s` read in the chart.** For `k₀ ≤ k`, at a point `z` of the ball of
radius `ρ₀ * √k` where the reading of `s` is differentiable, the `(0,1)`-part `J.zeroOnePart` of
`D_k s` at `(D.chart k x).symm z`, evaluated on the image of `v` under the derivative of the
inverse chart, is the class of the frame and of the `∂̄` reading, `D.dbarReading k x s z v`. -/
theorem zeroOnePart_powerConnection_chart_symm_apply
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    (v : StdSpace ι) :
    J.zeroOnePart (powerConnection α k s ((D.chart k x).symm z))
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z v) =
      AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
        ((CharacterLine.toComplex _).symm (D.dbarReading k x s z v)) := by
  have hJ := J.mfderiv_symm_apply_chartPushforward_apply (D.chart k x)
    (D.ball_subset_target hk x hz) v
  rw [J.zeroOnePart_apply, ← hJ, D.powerConnection_chart_symm_apply hα hk hz hs,
    D.powerConnection_chart_symm_apply hα hk hz hs, dbarReading_apply]
  simp only [← fibreEquiv_symm_apply,
    ← map_smul, ← map_add, smul_eq_mul, Complex.real_smul]
  rw [algebra_compatible_smul ℂ (2⁻¹ : ℝ), ← map_smul, smul_eq_mul,
    Complex.coe_algebraMap]

/-- **`∂ s` read in the chart.** For `k₀ ≤ k`, at a point `z` of the ball of radius `ρ₀ * √k`
where the reading of `s` is differentiable, the `(1,0)`-part `J.oneZeroPart` of `D_k s` at
`(D.chart k x).symm z`, evaluated on the image of `v` under the derivative of the inverse chart,
is the class of the frame and of the value at `v` of the complex-linear part
`TauCeti.complexLinearPart`, for `J_z` and multiplication by `i`, of the connection `∇` read in
the chart at `z`, where `J_z` is the structure `J` pushed forward by the chart at `z`. -/
theorem oneZeroPart_powerConnection_chart_symm_apply
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    (v : StdSpace ι) :
    J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z))
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z v) =
      AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
        ((CharacterLine.toComplex _).symm (complexLinearPart
          (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z :
            StdSpace ι →ₗ[ℝ] StdSpace ι)
          (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
          (D.connectionReading k x s z : StdSpace ι →ₗ[ℝ] ℂ) v)) := by
  have hJ := J.mfderiv_symm_apply_chartPushforward_apply (D.chart k x)
    (D.ball_subset_target hk x hz) v
  rw [J.oneZeroPart_apply, ← hJ, D.powerConnection_chart_symm_apply hα hk hz hs,
    D.powerConnection_chart_symm_apply hα hk hz hs]
  simp only [complexLinearPart_apply, ContinuousLinearMap.coe_coe,
    AlmostComplexStructure.ofComplexModule_apply, ← fibreEquiv_symm_apply,
    ← map_smul, ← map_sub, smul_eq_mul, Complex.real_smul]
  rw [algebra_compatible_smul ℂ (2⁻¹ : ℝ), ← map_smul, smul_eq_mul,
    Complex.coe_algebraMap]

/-- The norm of the `(1,0)`-part of `D_k s` at `(D.chart k x).symm z`, on the image of `v` under
the derivative of the inverse chart, is that of the value at `v` of the complex-linear part of
the connection read in the chart at `z`, for `J_z` and multiplication by `i`, under the hypotheses
of `SymplecticGeometry.RescaledUnitaryCharts.oneZeroPart_powerConnection_chart_symm_apply`. -/
theorem norm_oneZeroPart_powerConnection_chart_symm_apply
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    (v : StdSpace ι) :
    ‖J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z))
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z v)‖ =
      ‖complexLinearPart
          (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z :
            StdSpace ι →ₗ[ℝ] StdSpace ι)
          (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
          (D.connectionReading k x s z : StdSpace ι →ₗ[ℝ] ℂ) v‖ := by
  rw [D.oneZeroPart_powerConnection_chart_symm_apply hα hk hz hs,
    ← fibreEquiv_symm_apply, LinearIsometryEquiv.norm_map]

/-- The `∂̄` reading is additive on sections whose readings are differentiable at `z`. -/
theorem dbarReading_add {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hs : DifferentiableAt ℝ (D.reading k x s) z) (ht : DifferentiableAt ℝ (D.reading k x t) z) :
    D.dbarReading k x (s + t) z = D.dbarReading k x s z + D.dbarReading k x t z := by
  simp only [dbarReading_def, reading_add, modelDbarWith_add hs ht]

@[simp]
theorem dbarReading_neg (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.dbarReading k x (-s) z = -D.dbarReading k x s z := by
  simp only [dbarReading_def, reading_neg, modelDbarWith_neg]

@[simp]
theorem dbarReading_smul (k : ℕ) (x : M) (c : ℂ) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.dbarReading k x (c • s) z = c • D.dbarReading k x s z := by
  simp only [dbarReading_def, reading_smul, modelDbarWith_smul]

@[simp]
theorem dbarReading_zero (k : ℕ) (x : M) (z : StdSpace ι) :
    D.dbarReading k x (0 : Π y, PowerBundle P k y) z = 0 := by
  simp only [dbarReading_def, reading_zero, modelDbarWith_zero]

/-- The **`r`-jet norm of `∂̄ s` at `x`**: the jet norm `SymplecticGeometry.jetNormAt ℝ r` at `0`
of the `∂̄` reading of `s` in the chart and the frame centred at `x`, that is, the sum over the
orders `j ≤ r` of the norms of its `j`-th derivatives at `0`. -/
noncomputable def dbarJetNorm (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) : ℝ :=
  jetNormAt ℝ r (D.dbarReading k x s) 0

theorem dbarJetNorm_def (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    D.dbarJetNorm k r s x = jetNormAt ℝ r (D.dbarReading k x s) 0 :=
  (rfl)

/-- The `0`-jet norm of `∂̄ s` at `x` is the norm of the `∂̄` reading of `s` at the centre. -/
@[simp]
theorem dbarJetNorm_zero (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    D.dbarJetNorm k 0 s x = ‖D.dbarReading k x s 0‖ := by
  rw [dbarJetNorm_def, jetNormAt_zero]

theorem dbarJetNorm_nonneg (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    0 ≤ D.dbarJetNorm k r s x := by
  rw [dbarJetNorm_def]
  exact jetNormAt_nonneg _ _ _

/-- The jet norm of `∂̄ s` grows with the order. -/
theorem dbarJetNorm_mono (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    Monotone fun r ↦ D.dbarJetNorm k r s x := by
  simpa only [dbarJetNorm_def] using jetNormAt_mono (D.dbarReading k x s) 0

@[simp]
theorem dbarJetNorm_zero_fun (k r : ℕ) (x : M) :
    D.dbarJetNorm k r (0 : Π y, PowerBundle P k y) x = 0 := by
  rw [dbarJetNorm_def, funext (D.dbarReading_zero k x), ← Pi.zero_def, jetNormAt_zero_fun]

@[simp]
theorem dbarJetNorm_neg (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    D.dbarJetNorm k r (-s) x = D.dbarJetNorm k r s x := by
  rw [dbarJetNorm_def, dbarJetNorm_def, funext (D.dbarReading_neg k x s), ← Pi.neg_def,
    jetNormAt_neg]

@[simp]
theorem dbarJetNorm_smul (k r : ℕ) (s : Π y, PowerBundle P k y) (x : M) (c : ℂ) :
    D.dbarJetNorm k r (c • s) x = ‖c‖ * D.dbarJetNorm k r s x := by
  rw [dbarJetNorm_def, dbarJetNorm_def, funext (D.dbarReading_smul k x c s), ← Pi.smul_def,
    jetNormAt_smul]

/-- The `∂̄` reading is additive, as an equality of germs at `z₀`, on sections whose readings are
differentiable near `z₀`. -/
theorem dbarReading_add_eventuallyEq {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y}
    {z₀ : StdSpace ι} (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (D.reading k x s) z)
    (ht : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (D.reading k x t) z) :
    D.dbarReading k x (s + t) =ᶠ[𝓝 z₀] D.dbarReading k x s + D.dbarReading k x t :=
  (hs.and ht).mono fun _ hz ↦ D.dbarReading_add hz.1 hz.2

/-- The **triangle inequality for jet norms of `∂̄`**, for sections whose readings are
differentiable near `0` and whose `∂̄` readings are `C^r` at `0`. -/
theorem dbarJetNorm_add_le {k r : ℕ} {s t : Π y, PowerBundle P k y} {x : M}
    (hs : ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ (D.reading k x s) z)
    (ht : ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ (D.reading k x t) z)
    (hs' : ContDiffAt ℝ r (D.dbarReading k x s) 0) (ht' : ContDiffAt ℝ r (D.dbarReading k x t) 0) :
    D.dbarJetNorm k r (s + t) x ≤ D.dbarJetNorm k r s x + D.dbarJetNorm k r t x := by
  rw [dbarJetNorm_def, jetNormAt_congr_of_eventuallyEq r (D.dbarReading_add_eventuallyEq hs ht)]
  exact jetNormAt_add_le hs' ht'

/-- The jet bounds of `s + t` at `x`, for readings and `∂̄` readings smooth at `0`: `r`-jet norm
at most `A + B` and `r'`-jet norm of `∂̄` at most `(A + B) * k ^ (-1/2)`, if those of `s` are at
most `A`, `A * k ^ (-1/2)` and those of `t` at most `B`, `B * k ^ (-1/2)`. -/
theorem jetNorm_and_dbarJetNorm_add_le_add {k r r' : ℕ} {x : M} {s t : Π y, PowerBundle P k y}
    {A B : ℝ} (hs : ContDiffAt ℝ ∞ (D.reading k x s) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x s) 0)
    (ht : ContDiffAt ℝ ∞ (D.reading k x t) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x t) 0)
    (hA : D.jetNorm k r s x ≤ A ∧ D.dbarJetNorm k r' s x ≤ A * (k : ℝ) ^ (-1 / 2 : ℝ))
    (hB : D.jetNorm k r t x ≤ B ∧ D.dbarJetNorm k r' t x ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) :
    D.jetNorm k r (s + t) x ≤ A + B ∧
      D.dbarJetNorm k r' (s + t) x ≤ (A + B) * (k : ℝ) ^ (-1 / 2 : ℝ) :=
  ⟨(D.jetNorm_add_le (contDiffAt_infty.1 hs.1 r) (contDiffAt_infty.1 ht.1 r)).trans
    (add_le_add hA.1 hB.1), (D.dbarJetNorm_add_le (hs.1.eventually_differentiableAt (by simp))
    (ht.1.eventually_differentiableAt (by simp)) (contDiffAt_infty.1 hs.2 r')
    (contDiffAt_infty.1 ht.2 r')).trans (by rw [add_mul]; exact add_le_add hA.2 hB.2)⟩

/-- The **triangle inequality for jet norms of `∂̄`** over a finite sum of sections whose
readings are differentiable near `0` and whose `∂̄` readings are `C^r` at `0`. -/
theorem dbarJetNorm_sum_le {κ : Type*} {k r : ℕ} {x : M} {t : Finset κ}
    {s : κ → Π y, PowerBundle P k y}
    (hs : ∀ i ∈ t, ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ (D.reading k x (s i)) z)
    (hs' : ∀ i ∈ t, ContDiffAt ℝ r (D.dbarReading k x (s i)) 0) :
    D.dbarJetNorm k r (∑ i ∈ t, s i) x ≤ ∑ i ∈ t, D.dbarJetNorm k r (s i) x :=
  Finset.le_sum_of_subadditive_on_pred (fun u ↦ D.dbarJetNorm k r u x)
    (fun u ↦ (∀ᶠ z in 𝓝 0, DifferentiableAt ℝ (D.reading k x u) z) ∧
      ContDiffAt ℝ r (D.dbarReading k x u) 0)
    (D.dbarJetNorm_zero_fun k r x).le (fun _ _ hu hv ↦ D.dbarJetNorm_add_le hu.1 hv.1 hu.2 hv.2)
    (fun _ _ hu hv ↦ ⟨(hu.1.and hv.1).mono fun _ hz ↦ by
        rw [reading_add]; exact hz.1.add hz.2,
      (hu.2.add hv.2).congr_of_eventuallyEq (D.dbarReading_add_eventuallyEq hu.1 hv.1)⟩)
    s fun i hi ↦ ⟨hs i hi, hs' i hi⟩

/-- The **triangle inequality for jet norms of `∂̄`** over a finite sum of sections whose
readings and `∂̄` readings are smooth at `0`. -/
theorem dbarJetNorm_sum_le_of_contDiffAt_infty {κ : Type*} {k r : ℕ} {x : M} {t : Finset κ}
    {s : κ → Π y, PowerBundle P k y}
    (hs : ∀ i ∈ t, ContDiffAt ℝ ∞ (D.reading k x (s i)) 0 ∧
      ContDiffAt ℝ ∞ (D.dbarReading k x (s i)) 0) :
    D.dbarJetNorm k r (∑ i ∈ t, s i) x ≤ ∑ i ∈ t, D.dbarJetNorm k r (s i) x :=
  D.dbarJetNorm_sum_le (fun i hi ↦ (hs i hi).1.eventually_differentiableAt (by simp))
    fun i hi ↦ contDiffAt_infty.1 (hs i hi).2 r

/-! ### Smoothness and germs of the readings -/

/-- If the readings and the `∂̄` readings at `x` of two sections are smooth at `0`, so are those
of their sum. -/
theorem contDiffAt_reading_and_dbarReading_add {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y}
    (hs : ContDiffAt ℝ ∞ (D.reading k x s) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x s) 0)
    (ht : ContDiffAt ℝ ∞ (D.reading k x t) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x t) 0) :
    ContDiffAt ℝ ∞ (D.reading k x (s + t)) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x (s + t)) 0 := by
  rw [reading_add]
  exact ⟨hs.1.add ht.1, (hs.2.add ht.2).congr_of_eventuallyEq (D.dbarReading_add_eventuallyEq
    (hs.1.eventually_differentiableAt (by exact_mod_cast le_top))
    (ht.1.eventually_differentiableAt (by exact_mod_cast le_top)))⟩

/-- If the reading and the `∂̄` reading at `x` of a section are smooth at `0`, so are those of
its complex multiples. -/
theorem contDiffAt_reading_and_dbarReading_const_smul {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y}
    (hs : ContDiffAt ℝ ∞ (D.reading k x s) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x s) 0) (c : ℂ) :
    ContDiffAt ℝ ∞ (D.reading k x (c • s)) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x (c • s)) 0 := by
  rw [reading_smul, funext (D.dbarReading_smul k x c s)]
  exact ⟨hs.1.const_smul c, hs.2.const_smul c⟩

/-- If the reading and the `∂̄` reading at `x` of a section are smooth at `0`, so are those of
its negative. -/
theorem contDiffAt_reading_and_dbarReading_neg {k : ℕ} {x : M} {s : Π y, PowerBundle P k y}
    (hs : ContDiffAt ℝ ∞ (D.reading k x s) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x s) 0) :
    ContDiffAt ℝ ∞ (D.reading k x (-s)) 0 ∧ ContDiffAt ℝ ∞ (D.dbarReading k x (-s)) 0 := by
  rw [reading_neg, funext (D.dbarReading_neg k x s)]
  exact ⟨hs.1.neg, hs.2.neg⟩

/-- If the readings and the `∂̄` readings at `x` of finitely many sections are smooth at `0`, so
are those of their sum. -/
theorem contDiffAt_reading_and_dbarReading_sum {κ : Type*} {k : ℕ} {x : M} {t : Finset κ}
    {s : κ → Π y, PowerBundle P k y}
    (hs : ∀ i ∈ t, ContDiffAt ℝ ∞ (D.reading k x (s i)) 0 ∧
      ContDiffAt ℝ ∞ (D.dbarReading k x (s i)) 0) :
    ContDiffAt ℝ ∞ (D.reading k x (∑ i ∈ t, s i)) 0 ∧
      ContDiffAt ℝ ∞ (D.dbarReading k x (∑ i ∈ t, s i)) 0 := by
  refine Finset.sum_induction s (fun u ↦ ContDiffAt ℝ ∞ (D.reading k x u) 0 ∧
    ContDiffAt ℝ ∞ (D.dbarReading k x u) 0) (fun _ _ ↦ D.contDiffAt_reading_and_dbarReading_add)
    ?_ hs
  rw [reading_zero, funext (D.dbarReading_zero k x)]
  exact ⟨contDiffAt_const, contDiffAt_const⟩

/-- The connection read in the chart is `C^n` at `z` where the reading of the section is
`C^(n + 1)`. -/
theorem contDiffAt_connectionReading {n : ℕ∞} {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hs : ContDiffAt ℝ (n + 1) (D.reading k x s) z) :
    ContDiffAt ℝ n (D.connectionReading k x s) z :=
  contDiffAt_modelConnection hs

/-- On a boundaryless manifold, the `∂̄` reading is `C^n` at a point `z` of the target of the
chart where the reading of the section is `C^(n + 1)`. -/
theorem contDiffAt_dbarReading [I.Boundaryless] {n : ℕ∞} {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y} {z : StdSpace ι} (hz : z ∈ (D.chart k x).target)
    (hs : ContDiffAt ℝ (n + 1) (D.reading k x s) z) :
    ContDiffAt ℝ n (D.dbarReading k x s) z := by
  have hJ : ContDiffAt ℝ n (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) z :=
    (J.contDiffAt_chartPushforward (D.chart k x) hz).of_le (by exact_mod_cast le_top)
  exact contDiffAt_modelDbarWith hJ hs

/-- For `0 < ρ₀` and `k₀ ≤ k` with `k ≠ 0`, the section `y ↦ [D.frame k x y, f y]` of
`PowerBundle P k`, built from the frame of the chart centred at `x` and a map `f : M → 𝕃 k`, is
`C^n` at `x`, as a map into the total space of the bundle, when `f` is `C^n` at `x`. -/
theorem contMDiffAt_totalSpaceMk_frame (hρ₀ : 0 < ρ₀) {n : ℕ∞} {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) {x : M} {f : M → 𝕃 k} (hf : ContMDiffAt I 𝓘(ℝ, 𝕃 k) n f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, 𝕃 k)) n
      (fun y ↦ TotalSpace.mk' (𝕃 k) y
        (AssociatedBundle.mk Circle (D.frame k x y) (f y) : PowerBundle P k y)) x := by
  have hU : (D.chart k x).symm '' ball 0 (ρ₀ * √k) ∈ 𝓝 x := D.image_symm_ball_mem_nhds hk x
    (by have := Nat.pos_of_ne_zero hk0; positivity) le_rfl
  have hF : ContMDiffAt I (I.prod (𝓡 1)) n
      (fun y ↦ ManifoldTotalSpace.homeomorph Circle P ⟨y, D.frame k x y⟩) x :=
    ((D.contMDiffOn_frame hk x).contMDiffAt hU).of_le (by exact_mod_cast le_top)
  refine ((ManifoldTotalSpace.contMDiff_homeomorph_symm n (𝕃 k) (PowerBundle P k)
    I).contMDiffAt.comp x (hF.totalSpaceMk_associatedBundleMk hf)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]

/-- **A section is smooth where its reading is.** For `0 < ρ₀` and `k₀ ≤ k` with `k ≠ 0`, a
section of `PowerBundle P k` whose reading at `x` is `C^n` at the centre `0` is `C^n` at `x`, as a
map into the total space of the bundle. -/
theorem contMDiffAt_of_contDiffAt_reading (hρ₀ : 0 < ρ₀) {n : ℕ∞} {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) {x : M} {s : Π y, PowerBundle P k y}
    (hs : ContDiffAt ℝ n (D.reading k x s) 0) :
    ContMDiffAt I (I.prod 𝓘(ℝ, 𝕃 k)) n
      (fun y ↦ TotalSpace.mk' (𝕃 k) y (s y)) x := by
  set ψ := D.chart k x
  have hU : ψ.symm '' ball 0 (ρ₀ * √k) ∈ 𝓝 x := D.image_symm_ball_mem_nhds hk x
    (by have := Nat.pos_of_ne_zero hk0; positivity) le_rfl
  set L : ℂ ≃L[ℝ] 𝕃 k := (CharacterLine.toComplexReal _).symm
  have hL (w : ℂ) : L w = (CharacterLine.toComplex _).symm w :=
    CharacterLine.toComplexReal_symm_apply _ w
  have hψ : ContMDiffAt I 𝓘(ℝ, StdSpace ι) n ψ x :=
    (ψ.contMDiffAt (D.mem_source hk x)).of_le (by exact_mod_cast le_top)
  have hr0 : ContMDiffAt 𝓘(ℝ, StdSpace ι) 𝓘(ℝ, ℂ) n (D.reading k x s) (ψ x) := by
    rw [D.apply_self hk x]
    exact hs.contMDiffAt
  have hr : ContMDiffAt I 𝓘(ℝ, 𝕃 k) n (fun y ↦ L (D.reading k x s (ψ y))) x :=
    (L : ℂ →L[ℝ] 𝕃 k).contMDiff.contMDiffAt.comp x (hr0.comp x hψ)
  refine (D.contMDiffAt_totalSpaceMk_frame hρ₀ hk hk0 hr).congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  rw [D.apply_eq_mk_reading_chart hk x s hy, hL]

/-- **A reading is smooth where the section is.** For `0 < ρ₀` and `k₀ ≤ k` with `k ≠ 0`, if a
section `s` of `PowerBundle P k` is `C^n` at `x`, as a map into the total space of the bundle,
then its reading in the chart centred at `x` is `C^n` at `0`. -/
theorem contDiffAt_reading_zero_of_contMDiffAt (hρ₀ : 0 < ρ₀) {n : ℕ∞} {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) {x : M} {s : Π y, PowerBundle P k y}
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, 𝕃 k)) n (fun y ↦ TotalSpace.mk' (𝕃 k) y (s y)) x) :
    ContDiffAt ℝ n (D.reading k x s) 0 := by
  set ψ := D.chart k x
  -- The unit vector `[frame, 1]` of the frame is smooth at `x`.
  have he := D.contMDiffAt_totalSpaceMk_frame hρ₀ hk hk0 (n := n)
    (contMDiffAt_const (c := ((CharacterLine.toComplex _).symm 1 : 𝕃 k)) (x := x))
  have hi := he.inner_bundle_complex hs
  have hψ : ContMDiffAt 𝓘(ℝ, StdSpace ι) I n ψ.symm 0 :=
    ((ψ.symm.contMDiffOn.contMDiffAt
      (ψ.open_target.mem_nhds (D.zero_mem_chart_target hk x))).of_le
      (by exact_mod_cast le_top))
  refine (contMDiffAt_iff_contDiffAt.1
    (hi.comp_of_eq hψ (D.chart_symm_zero hk x))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Function.comp_apply, ← D.inner_fibreEquiv_symm_one_apply, D.fibreEquiv_symm_apply]

/-- The connection read in the chart at `z` depends only on the germ at `z` of the reading. -/
theorem connectionReading_congr_of_eventuallyEq {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y}
    {z : StdSpace ι} (h : D.reading k x s =ᶠ[𝓝 z] D.reading k x t) :
    D.connectionReading k x s z = D.connectionReading k x t z :=
  modelConnection_congr_of_eventuallyEq h

/-- The `∂̄` reading at `z` depends only on the germ at `z` of the reading. -/
theorem dbarReading_congr_of_eventuallyEq {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y}
    {z : StdSpace ι} (h : D.reading k x s =ᶠ[𝓝 z] D.reading k x t) :
    D.dbarReading k x s z = D.dbarReading k x t z :=
  modelDbarWith_congr_of_eventuallyEq h

/-- Sections whose readings have the same germ at `z` have `∂̄` readings with the same germ
at `z`. -/
theorem dbarReading_eventuallyEq {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y}
    {z : StdSpace ι} (h : D.reading k x s =ᶠ[𝓝 z] D.reading k x t) :
    D.dbarReading k x s =ᶠ[𝓝 z] D.dbarReading k x t :=
  modelDbarWith_eventuallyEq h

/-- The reading near `z`, for `z` in the target of the chart, depends only on the germ of the
section at `(D.chart k x).symm z`: sections with the same germ there have readings with the same
germ at `z`. -/
theorem reading_eventuallyEq {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ (D.chart k x).target) (h : ∀ᶠ y in 𝓝 ((D.chart k x).symm z), s y = t y) :
    D.reading k x s =ᶠ[𝓝 z] D.reading k x t := by
  have hc : ContinuousAt (D.chart k x).symm z :=
    (D.chart k x).toOpenPartialHomeomorph.continuousAt_symm hz
  filter_upwards [hc.eventually h] with w hw
  rw [reading_def, reading_def, hw]

/-- For `k₀ ≤ k`, the jet norm at `x` depends only on the germ of the section at `x`. -/
theorem jetNorm_congr_of_eventuallyEq {k : ℕ} (hk : k₀ ≤ k) (r : ℕ) {x : M}
    {s t : Π y, PowerBundle P k y} (h : ∀ᶠ y in 𝓝 x, s y = t y) :
    D.jetNorm k r s x = D.jetNorm k r t x := by
  rw [← D.chart_symm_zero hk x] at h
  rw [jetNorm_def, jetNorm_def,
    jetNormAt_congr_of_eventuallyEq r (D.reading_eventuallyEq (D.zero_mem_chart_target hk x) h)]

/-- For `k₀ ≤ k`, the jet norm of the `∂̄` reading at `x` depends only on the germ of the
section at `x`. -/
theorem dbarJetNorm_congr_of_eventuallyEq {k : ℕ} (hk : k₀ ≤ k) (r : ℕ) {x : M}
    {s t : Π y, PowerBundle P k y} (h : ∀ᶠ y in 𝓝 x, s y = t y) :
    D.dbarJetNorm k r s x = D.dbarJetNorm k r t x := by
  rw [← D.chart_symm_zero hk x] at h
  rw [dbarJetNorm_def, dbarJetNorm_def, jetNormAt_congr_of_eventuallyEq r
    (D.dbarReading_eventuallyEq (D.reading_eventuallyEq (D.zero_mem_chart_target hk x) h))]

/-- **The jets of `∂̄ s` on the chart ball.** On a boundaryless manifold, for every order `r`
there is a constant `C ≥ 0`, independent of `k ≥ k₀`, of the centre `x` and of the section `s`,
such that at every point `z` of the ball of radius `ρ₀ * √k` where the reading of `s` is
`C^(r + 1)`, the `r`-jet norm at `z` of the `∂̄` reading of `s` is at most `C * (1 + ‖z‖)` times
the `(r + 1)`-jet norm at `z` of the reading of `s`. -/
theorem exists_jetNormAt_dbarReading_le_jetNormAt [I.Boundaryless] (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → ∀ (x : M) (s : Π y, PowerBundle P k y)
      {z : StdSpace ι}, z ∈ ball 0 (ρ₀ * √k) → ContDiffAt ℝ (r + 1 : ℕ) (D.reading k x s) z →
        jetNormAt ℝ r (D.dbarReading k x s) z ≤
          C * (1 + ‖z‖) * jetNormAt ℝ (r + 1) (D.reading k x s) z := by
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_modelDbarWith_le (ι := ι) r
  obtain ⟨B, hB⟩ := D.exists_jetNormAt_chartPushforward_le r
  refine ⟨A * max 1 B, by positivity, fun {k} hk x s z hz hs ↦ ?_⟩
  set Jp := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  have hJ : ContDiffAt ℝ r Jp z :=
    (J.contDiffAt_chartPushforward (D.chart k x) (D.ball_subset_target hk x hz)).of_le
      (by exact_mod_cast le_top)
  rw [funext (D.dbarReading_def k x s)]
  refine (hA Jp _ hs hJ).trans ?_
  have := jetNormAt_nonneg (𝕜 := ℝ) (r + 1) (D.reading k x s) z
  have := hB hk x hz
  calc A * (1 + ‖z‖) * max 1 (jetNormAt ℝ r Jp z) * jetNormAt ℝ (r + 1) (D.reading k x s) z
      ≤ A * (1 + ‖z‖) * max 1 B * jetNormAt ℝ (r + 1) (D.reading k x s) z := by gcongr
    _ = A * max 1 B * (1 + ‖z‖) * jetNormAt ℝ (r + 1) (D.reading k x s) z := by ring

/-- **The jets of `∂̄ s` are bounded by those of `s`.** On a boundaryless manifold, for `0 < ρ₀`
and every order `r` there is a constant `C ≥ 0`, independent of `k ≥ k₀` with `k ≠ 0`, of the
centre `x` and of the section `s`, such that if the reading of `s` in the chart centred at `x` is
`C^(r + 1)` at `0`, the `r`-jet norm of `∂̄ s` at `x` is at most `C` times the `(r + 1)`-jet norm
of `s` at `x`. -/
theorem exists_dbarJetNorm_le_jetNorm [I.Boundaryless] (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → k ≠ 0 → ∀ (x : M) (s : Π y, PowerBundle P k y),
      ContDiffAt ℝ (r + 1 : ℕ) (D.reading k x s) 0 →
        D.dbarJetNorm k r s x ≤ C * D.jetNorm k (r + 1) s x := by
  obtain ⟨C, hC0, hC⟩ := D.exists_jetNormAt_dbarReading_le_jetNormAt r
  refine ⟨C, hC0, fun {k} hk hk0 x s hs ↦ ?_⟩
  simpa [dbarJetNorm_def, jetNorm_def] using hC hk x s (zero_mem_ball hρ₀ hk0) hs

/-! ### Products with complex functions -/

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- On a boundaryless manifold, the flat `∂̄` `SymplecticGeometry.flatDbarWith` of `f` for the
structure `J` pushed forward by the chart `D.chart k x` is `C^n` at a point `z` of the target
of the chart where `f` is `C^(n + 1)`. -/
theorem contDiffAt_flatDbarWith_chartPushforward [I.Boundaryless] {n : ℕ∞} {k : ℕ} {x : M}
    {f : StdSpace ι → ℂ} {z : StdSpace ι} (hz : z ∈ (D.chart k x).target)
    (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) f) z :=
  contDiffAt_flatDbarWith
    ((J.contDiffAt_chartPushforward (D.chart k x) hz).of_le (by exact_mod_cast le_top)) hf

/-- The reading of the product of a section `s` with a function `g : M → ℂ` is the product of
the reading of `s` with `g` read in the chart. -/
@[simp]
theorem reading_fun_smul (k : ℕ) (x : M) (g : M → ℂ) (s : Π y, PowerBundle P k y) :
    D.reading k x (fun y ↦ g y • s y) =
      fun z ↦ g ((D.chart k x).symm z) • D.reading k x s z := by
  ext z
  simp only [reading_def, map_smul]

/-- The **Leibniz rule for the connection read in the chart**: for `G` the function `g` read in
the chart and `f` the reading of `s`, both differentiable at `z`, the connection reading of
`g • s` at `z` is `G z • (df_z + i A₀(z) f(z)) + f z • dG_z`. -/
theorem connectionReading_fun_smul {k : ℕ} {x : M} {g : M → ℂ} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hg : DifferentiableAt ℝ (fun w ↦ g ((D.chart k x).symm w)) z)
    (hs : DifferentiableAt ℝ (D.reading k x s) z) :
    D.connectionReading k x (fun y ↦ g y • s y) z =
      g ((D.chart k x).symm z) • D.connectionReading k x s z +
        D.reading k x s z • fderiv ℝ (fun w ↦ g ((D.chart k x).symm w)) z := by
  simp only [connectionReading_def, reading_fun_smul, smul_eq_mul]
  exact modelConnection_mul hg hs

/-- The **Leibniz rule for `∂̄` read in the chart**: for `G` the function `g` read in the chart
and `f` the reading of `s`, both differentiable at `z`, the `∂̄` reading of `g • s` at `z` is
`G z • ∂̄ f (z) + f z • ∂̄ G (z)`. -/
theorem dbarReading_fun_smul {k : ℕ} {x : M} {g : M → ℂ} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hg : DifferentiableAt ℝ (fun w ↦ g ((D.chart k x).symm w)) z)
    (hs : DifferentiableAt ℝ (D.reading k x s) z) :
    D.dbarReading k x (fun y ↦ g y • s y) z =
      g ((D.chart k x).symm z) • D.dbarReading k x s z +
        D.reading k x s z •
          flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
            (fun w ↦ g ((D.chart k x).symm w)) z := by
  simp only [dbarReading_def, reading_fun_smul, smul_eq_mul]
  exact modelDbarWith_mul hg hs

/-- The Leibniz rule for `∂̄` read in the chart, as an equality of germs at `z₀`, where `g` read
in the chart and the reading of `s` are differentiable near `z₀`. -/
theorem dbarReading_fun_smul_eventuallyEq {k : ℕ} {x : M} {g : M → ℂ}
    {s : Π y, PowerBundle P k y} {z₀ : StdSpace ι}
    (hg : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (fun w ↦ g ((D.chart k x).symm w)) z)
    (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (D.reading k x s) z) :
    D.dbarReading k x (fun y ↦ g y • s y) =ᶠ[𝓝 z₀]
      fun z ↦ g ((D.chart k x).symm z) • D.dbarReading k x s z +
        D.reading k x s z •
          flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
            (fun w ↦ g ((D.chart k x).symm w)) z :=
  (hg.and hs).mono fun _ hz ↦ D.dbarReading_fun_smul hz.1 hz.2

/-- The **Leibniz bound for jet norms of sections**: for `G` the function `g` read in the chart
centred at `x`, if `G` and the reading of `s` are `C^r` at `0`, the `r`-jet norm of `g • s` at
`x` is at most `2 ^ r` times the product of the `r`-jet norms of `G` at `0` and of `s`
at `x`. -/
theorem jetNorm_fun_smul_le {k r : ℕ} {g : M → ℂ} {s : Π y, PowerBundle P k y} {x : M}
    (hg : ContDiffAt ℝ r (fun z ↦ g ((D.chart k x).symm z)) 0)
    (hs : ContDiffAt ℝ r (D.reading k x s) 0) :
    D.jetNorm k r (fun y ↦ g y • s y) x ≤
      2 ^ r * jetNormAt ℝ r (fun z ↦ g ((D.chart k x).symm z)) 0 * D.jetNorm k r s x := by
  rw [jetNorm_def, reading_fun_smul, jetNorm_def]
  exact jetNormAt_fun_smul_le hg hs

/-- The **Leibniz bound for jet norms of `∂̄`**: for `G` the function `g` read in the chart
centred at `x`, if `G` and the reading of `s` are differentiable near `0`, and `G`, the reading
of `s`, `∂̄ G` and the `∂̄` reading of `s` are `C^r` at `0`, then the `r`-jet norm of
`∂̄ (g • s)` at `x` is at most `2 ^ r` times
`J(G) * J(∂̄ s) + J(s) * J(∂̄ G)`, each `J` an `r`-jet norm at `0` or at `x`. -/
theorem dbarJetNorm_fun_smul_le {k r : ℕ} {g : M → ℂ} {s : Π y, PowerBundle P k y} {x : M}
    (hg : ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ (fun w ↦ g ((D.chart k x).symm w)) z)
    (hs : ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ (D.reading k x s) z)
    (hg' : ContDiffAt ℝ r (fun z ↦ g ((D.chart k x).symm z)) 0)
    (hs' : ContDiffAt ℝ r (D.reading k x s) 0)
    (hdg : ContDiffAt ℝ r (flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
      fun z ↦ g ((D.chart k x).symm z)) 0)
    (hds : ContDiffAt ℝ r (D.dbarReading k x s) 0) :
    D.dbarJetNorm k r (fun y ↦ g y • s y) x ≤
      2 ^ r * (jetNormAt ℝ r (fun z ↦ g ((D.chart k x).symm z)) 0 *
          D.dbarJetNorm k r s x +
        D.jetNorm k r s x * jetNormAt ℝ r
          (flatDbarWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
            fun z ↦ g ((D.chart k x).symm z)) 0) := by
  rw [dbarJetNorm_def, jetNormAt_congr_of_eventuallyEq r
    (D.dbarReading_fun_smul_eventuallyEq hg hs)]
  refine (jetNormAt_add_le (hg'.smul hds) (hs'.smul hdg)).trans ?_
  refine (add_le_add (jetNormAt_fun_smul_le hg' hds) (jetNormAt_fun_smul_le hs' hdg)).trans ?_
  rw [← dbarJetNorm_def, ← jetNorm_def]
  exact le_of_eq (by ring)

end RescaledUnitaryCharts

end SymplecticGeometry

end
