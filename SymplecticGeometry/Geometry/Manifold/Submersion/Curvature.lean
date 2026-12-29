/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.HorizontalLiftField
import SymplecticGeometry.Algebra.Order.Monoid.NatCast
import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Curvature
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import SymplecticGeometry.Geometry.Manifold.Distribution.Frame
import TauCeti.Geometry.Manifold.Distribution.Kernel

/-!
# The curvature of an Ehresmann connection

Let `D` be an Ehresmann connection on a map `f : P → B` (Tau Ceti's
`TauCeti.IsEhresmannConnection`). Lifting a vector field `v` on `B` horizontally gives a field
`v♯` on `P`. For two vector fields `v₁ v₂` of `B`, the curvature of `D` is the vector field
`[v₁♯, v₂♯] - [v₁, v₂]♯` on `P`, with Mathlib's Lie bracket `VectorField.mlieBracket`
(`TauCeti.IsEhresmannConnection.curvatureField`). Tau Ceti's
`TauCeti.IsEhresmannConnection.curvature` is its pointwise form: at each point of `P`, a
bilinear map into the vertical space, given by the Levi form of the horizontal distribution. Where
`f` is `C^2`, the two agree on fields differentiable at the base point
(`TauCeti.IsEhresmannConnection.curvatureField_apply_eq_curvature`, from Tau Ceti's
`TauCeti.IsEhresmannConnection.coe_curvature_eq_mlieBracket_horizontalLiftField_sub`); in
particular the curvature of such fields at `x` only depends on their values at `f x`, it is
vertical, and it vanishes exactly when the bracket of the lifts is horizontal there.

The lifts are `f`-related to the fields they lift, so by the naturality of the bracket
(`TauCeti.mfderiv_mlieBracket_of_eventually_related`) the bracket of two lifts projects to the
bracket on the base. The proof of
`TauCeti.IsEhresmannConnection.mfderiv_mlieBracket_horizontalLiftField` adapts that of Tau Ceti's
`TauCeti.IsRiemannianSubmersion.mfderiv_mlieBracket_horizontalLift` from the horizontal lifts of
a Riemannian submersion to those of an Ehresmann connection.

The curvature is local: two connections that agree near `x` have the same horizontal lifts near
`x` of fields that agree near `f x`
(`TauCeti.IsEhresmannConnection.horizontalLiftField_eventuallyEq`), and the bracket at a point
only depends on the fields near it (`Filter.EventuallyEq.mlieBracket_vectorField_eq`), so the
curvatures at `x` agree.

The curvature is natural. Let `Φ : P → P'` cover `ψ : B → B'` near `x`, with derivative carrying
`D` into the horizontal spaces `D'` of a connection on `f'`. The lifts of `ψ`-related fields are
then `Φ`-related near `x`
(`TauCeti.IsEhresmannConnection.eventually_mfderiv_horizontalLiftField_eq_of_related`), and
naturality of the bracket on `P` and on `B` (`TauCeti.mfderiv_mlieBracket_of_eventually_related`)
carries the curvature of `D` at `x` to that of `D'` at `Φ x`. No invertibility of `Φ` or `ψ` is
needed, unlike in Tau Ceti's `TauCeti.IsEhresmannConnectionHom.mfderiv_curvature`.

The curvature is alternating, additive in each argument, and linear over differentiable functions
on the base: `g • v₁` has curvature `(g ∘ f) • curvature v₁ v₂`, by the Leibniz rule for the
bracket (`VectorField.mlieBracket_smul_left`) on `B` and on `P`. These laws only ask the
varying field to be `C^1`, the other field being arbitrary. Over a vector space with a
finite basis, a field `C^1` at a point is a combination of the constant fields with `C^1`
coefficients, so its curvature there is the bilinear combination of the curvatures of the
constant fields.

The connection is flat, its curvature vanishing at every point `x` on all fields that are `C^1`
at `f x`, exactly when `D` is involutive in the sense of Tau Ceti's
`TauCeti.IsInvolutiveDistribution`. If `D` is involutive, Tau Ceti's pointwise curvature
vanishes (`TauCeti.IsEhresmannConnection.isInvolutiveDistribution_iff_curvature_eq_zero`), and
with it `curvatureField`. Conversely, near a point the lifts of a local frame of the tangent
bundle of `B` form a local frame of `D`
(`TauCeti.IsEhresmannConnection.isDistributionFrameOn_horizontalLiftField`). The brackets of
this frame are horizontal when the curvature vanishes, and then so are those of all fields
tangent to `D`, by the local frame criterion
`TauCeti.IsDistributionFrameOn.mlieBracket_mem_of_forall_mlieBracket_mem`.

On signs: Guillemin–Lerman–Sternberg (§1.3) bracket vector fields as Mathlib does, and their
curvature agrees with `curvatureField`. In McDuff–Salamon (§6.4, p. 277) the bracket is minus
Mathlib's, and their curvature is `-curvatureField`.

## Main definitions

* `TauCeti.IsEhresmannConnection.curvatureField`: the curvature of an Ehresmann connection on two
  vector fields of the base.

## Main results

* `TauCeti.IsEhresmannConnection.curvatureField_apply_eq_curvature`: where `f` is `C^2`, the
  curvature of fields differentiable at the base point is Tau Ceti's pointwise curvature on their
  values; `coe_curvature_eq_curvatureField` reads it the other way, at a point over `b`, on
  the values at `b` of the fields.
* `TauCeti.IsEhresmannConnection.mfderiv_mlieBracket_horizontalLiftField`: the bracket of two
  horizontal lifts projects to the bracket of the fields on the base.
* `TauCeti.IsEhresmannConnection.mlieBracket_horizontalLiftField_mem_ker`: the bracket of a
  horizontal lift with a vertical field is vertical.
* `TauCeti.IsEhresmannConnection.curvatureField_mem_ker`: the curvature is vertical.
* `TauCeti.IsEhresmannConnection.curvatureField_eq_zero_iff_mem`: the curvature vanishes at a point
  exactly when the bracket of the two lifts is horizontal there.
* `TauCeti.IsEhresmannConnection.curvatureField_apply_eq_of_eventuallyEq`: the curvature is local in
  the connection and in the fields.
* `TauCeti.IsEhresmannConnection.contMDiffAt_curvatureField` and
  `TauCeti.IsEhresmannConnection.contMDiff_curvatureField`: for a connection of class `C^k` on a
  `C^(k+1)` map, the curvature of `C^k` fields is `C^m` when `m + 1 ≤ k`.
* `TauCeti.IsEhresmannConnection.mfderiv_curvatureField_of_related`: a map covering another and
  carrying one connection into the other carries the curvature on related fields to the
  curvature.
* `TauCeti.IsEhresmannConnection.curvatureField_swap`,
  `TauCeti.IsEhresmannConnection.curvatureField_add_left` and
  `TauCeti.IsEhresmannConnection.curvatureField_smul_left`, with their right-hand versions: the
  curvature is alternating and linear over functions on the base.
* `TauCeti.IsEhresmannConnection.curvatureField_sum_left`, `curvatureField_sum_right` and
  `curvatureField_eq_sum_basis`: the curvature is additive over finite sums, and over a vector
  space it is the bilinear combination, in a basis, of the curvatures of the constant fields.
* `TauCeti.IsEhresmannConnection.curvatureField_eq_zero_iff_isInvolutiveDistribution`: the
  connection is flat exactly when its horizontal distribution is involutive.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.4.
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.3.
* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 8 (naturality of the Lie bracket).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.
-/

public section

noncomputable section

open Function Bundle Filter VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsEhresmannConnection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule 𝕜 (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D)

/-- The **curvature** of an Ehresmann connection `D` on `f : P → B`, on two vector fields
`v₁ v₂` of `B`: the vector field `[v₁♯, v₂♯] - [v₁, v₂]♯` on `P`, where `v♯` is the horizontal
lift of `v` and the bracket is `VectorField.mlieBracket`. -/
def curvatureField (v₁ v₂ : Π b : B, TangentSpace J b) : Π x : P, TangentSpace I x :=
  mlieBracket I (hD.horizontalLiftField v₁) (hD.horizontalLiftField v₂) -
    hD.horizontalLiftField (mlieBracket J v₁ v₂)

variable (v₁ v₂ : Π b : B, TangentSpace J b)

theorem curvatureField_def :
    hD.curvatureField v₁ v₂ =
      mlieBracket I (hD.horizontalLiftField v₁) (hD.horizontalLiftField v₂) -
        hD.horizontalLiftField (mlieBracket J v₁ v₂) :=
  (rfl)

theorem curvatureField_apply (x : P) :
    hD.curvatureField v₁ v₂ x =
      mlieBracket I (hD.horizontalLiftField v₁) (hD.horizontalLiftField v₂) x -
        hD.horizontalLiftField (mlieBracket J v₁ v₂) x :=
  (rfl)

/-- The curvature is alternating. -/
theorem curvatureField_swap : hD.curvatureField v₁ v₂ = -hD.curvatureField v₂ v₁ := by
  rw [curvatureField_def, curvatureField_def, mlieBracket_swap (V := hD.horizontalLiftField v₁),
    mlieBracket_swap (V := v₁), horizontalLiftField_neg]
  abel

theorem curvatureField_swap_apply (x : P) :
    hD.curvatureField v₁ v₂ x = -hD.curvatureField v₂ v₁ x := by
  rw [curvatureField_swap, Pi.neg_apply]

@[simp]
theorem curvatureField_self : hD.curvatureField v₁ v₁ = 0 := by
  simp [curvatureField_def, mlieBracket_self]

/-- The curvature does not depend on the smoothness index at which the connection is seen. -/
theorem curvatureField_of_le {m : ℕ∞ω} (hmn : m ≤ n) :
    (hD.of_le hmn).curvatureField = hD.curvatureField := by
  ext v₁ v₂ : 2
  rw [curvatureField_def, curvatureField_def, hD.horizontalLiftField_of_le hmn _,
    hD.horizontalLiftField_of_le hmn _, hD.horizontalLiftField_of_le hmn _]

@[simp]
theorem curvatureField_zero_left : hD.curvatureField 0 v₂ = 0 := by
  simp [curvatureField_def, horizontalLiftField_zero]

@[simp]
theorem curvatureField_zero_right : hD.curvatureField v₁ 0 = 0 := by
  simp [curvatureField_def, horizontalLiftField_zero]

section Locality

/-! ### Locality -/

variable {m : ℕ∞ω} {D' : Π x : P, Submodule 𝕜 (TangentSpace I x)}
  (hD' : IsEhresmannConnection I J m f D')

/-- **The curvature is local.** The curvature at `x` of two Ehresmann connections on `f` that
agree near `x`, on vector fields that agree near `f x`, is the same. -/
theorem curvatureField_apply_eq_of_eventuallyEq {x : P} (hDD' : ∀ᶠ y in 𝓝 x, D y = D' y)
    {v₁ v₁' v₂ v₂' : Π b : B, TangentSpace J b} (h₁ : v₁ =ᶠ[𝓝 (f x)] v₁')
    (h₂ : v₂ =ᶠ[𝓝 (f x)] v₂') :
    hD.curvatureField v₁ v₂ x = hD'.curvatureField v₁' v₂' x := by
  rw [curvatureField_apply, curvatureField_apply,
    (hD.horizontalLiftField_eventuallyEq hD' hDD' h₁).mlieBracket_vectorField_eq
      (hD.horizontalLiftField_eventuallyEq hD' hDD' h₂),
    hD.horizontalLiftField_apply_eq_of_eq hD' hDD'.self_of_nhds
      (h₁.mlieBracket_vectorField_eq h₂)]

end Locality

section Smoothness

/-! ### Smoothness -/

variable [IsRCLikeNormedField 𝕜] [CompleteSpace E] [CompleteSpace F] [IsManifold J 1 B]

/-- **The curvature of smooth fields is smooth.** For an Ehresmann connection `D` of class at
least `C^k` on `f`, with `f` of class `C^(k+1)` at `x` and `v₁ v₂` of class `C^k` at `f x`, the
curvature of `v₁ v₂` is of class `C^m` at `x` whenever `m + 1 ≤ k`. -/
theorem contMDiffAt_curvatureField {k m : ℕ∞} [IsManifold I (k + 1) P] [IsManifold J (k + 1) B]
    (hkn : (k : ℕ∞ω) ≤ n) (hmk : m + 1 ≤ k) {x : P} (hf : ContMDiffAt I J (k + 1) f x)
    {v₁ v₂ : Π b : B, TangentSpace J b} (hv₁ : ContMDiffAt J J.tangent k (T% v₁) (f x))
    (hv₂ : ContMDiffAt J J.tangent k (T% v₂) (f x)) :
    ContMDiffAt I I.tangent m (T% (hD.curvatureField v₁ v₂)) x := by
  have hmk' : minSmoothness 𝕜 ((m : ℕ∞ω) + 1) ≤ k := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact_mod_cast hmk
  have h2 : minSmoothness 𝕜 2 ≤ (k : ℕ∞ω) + 1 := by
    have h1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast le_add_self.trans hmk
    rw [minSmoothness_of_isRCLikeNormedField, ← one_add_one_eq_two]
    gcongr
  have hmn : (m : ℕ∞ω) ≤ n := by
    grw [← hkn]
    exact_mod_cast le_self_add.trans hmk
  have : IsManifold I (minSmoothness 𝕜 2) P := IsManifold.of_le h2
  have : IsManifold J (minSmoothness 𝕜 2) B := IsManifold.of_le h2
  rw [curvatureField_def]
  have h₁ := hD.contMDiffAt_horizontalLiftField_of_le hkn hf hv₁
  have h₂ := hD.contMDiffAt_horizontalLiftField_of_le hkn hf hv₂
  have h₃ := hD.contMDiffAt_horizontalLiftField_of_le hmn
    (hf.of_le (by gcongr; exact_mod_cast le_self_add.trans hmk))
    (hv₁.mlieBracket_vectorField hv₂ hmk')
  exact (h₁.mlieBracket_vectorField h₂ hmk').sub_section h₃

/-- **The curvature of smooth fields is smooth.** For an Ehresmann connection `D` of class at
least `C^k` on a `C^(k+1)` map `f`, the curvature of two `C^k` vector fields of the base is a
`C^m` vector field whenever `m + 1 ≤ k`. Over `ℝ` or `ℂ`, with `k = m = ∞`: the curvature of a
smooth connection on a smooth map, on smooth fields, is smooth. -/
theorem contMDiff_curvatureField {k m : ℕ∞} [IsManifold I (k + 1) P] [IsManifold J (k + 1) B]
    (hkn : (k : ℕ∞ω) ≤ n) (hmk : m + 1 ≤ k) (hf : ContMDiff I J (k + 1) f)
    {v₁ v₂ : Π b : B, TangentSpace J b} (hv₁ : ContMDiff J J.tangent k (T% v₁))
    (hv₂ : ContMDiff J J.tangent k (T% v₂)) :
    ContMDiff I I.tangent m (T% (hD.curvatureField v₁ v₂)) :=
  fun x ↦ hD.contMDiffAt_curvatureField hkn hmk (hf x) (hv₁ (f x)) (hv₂ (f x))

end Smoothness

section Smooth

/-! ### Verticality and linearity -/

variable [IsRCLikeNormedField 𝕜] [CompleteSpace E] [CompleteSpace F]
  [IsManifold I 2 P] [IsManifold J 2 B]

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField

/-- The derivative of `f` maps the bracket of the horizontal lifts of `v₁ v₂` at `x` to the
bracket of `v₁ v₂` at `f x`, for a `C^n` connection with `1 ≤ n`, `f` of class `C^2` at `x`
and `v₁ v₂` of class `C^1` at `f x`. -/
theorem mfderiv_mlieBracket_horizontalLiftField (hn : 1 ≤ n) {x : P}
    (hf : ContMDiffAt I J 2 f x) {v₁ v₂ : Π b : B, TangentSpace J b}
    (hv₁ : ContMDiffAt J J.tangent 1 (T% v₁) (f x))
    (hv₂ : ContMDiffAt J J.tangent 1 (T% v₂) (f x)) :
    mfderiv I J f x (mlieBracket I (hD.horizontalLiftField v₁) (hD.horizontalLiftField v₂) x) =
      mlieBracket J v₁ v₂ (f x) :=
  mfderiv_mlieBracket_of_eventually_related hf (by simp)
    (hD.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn hf hv₁)
    (hD.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn hf hv₂)
    (hv₁.mdifferentiableAt one_ne_zero) (hv₂.mdifferentiableAt one_ne_zero)
    (.of_forall fun y ↦ hD.mfderiv_horizontalLiftField v₁ y)
    (.of_forall fun y ↦ hD.mfderiv_horizontalLiftField v₂ y)

/-- The bracket of the horizontal lift of `v` with a field `W` that is vertical near `x` is
vertical at `x`, for a `C^n` connection with `1 ≤ n`, `f` of class `C^2` at `x`, `v` of class
`C^1` at `f x` and `W` differentiable at `x`. -/
theorem mlieBracket_horizontalLiftField_mem_ker (hn : 1 ≤ n) {x : P}
    (hf : ContMDiffAt I J 2 f x) {v : Π b : B, TangentSpace J b}
    (hv : ContMDiffAt J J.tangent 1 (T% v) (f x)) {W : Π y : P, TangentSpace I y}
    (hW : MDifferentiableAt I I.tangent (T% W) x)
    (hWv : ∀ᶠ y in 𝓝 x, W y ∈ (mfderiv I J f y).ker) :
    mlieBracket I (hD.horizontalLiftField v) W x ∈ (mfderiv I J f x).ker :=
  hf.mlieBracket_mem_ker_mfderiv_of_eventually_related (by simp)
    (hD.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn hf hv) hW
    (hv.mdifferentiableAt one_ne_zero)
    (.of_forall fun y ↦ hD.mfderiv_horizontalLiftField v y) hWv

omit [CompleteSpace F] in
/-- At a point `x` where `f` is `C^2`, the curvature of two fields differentiable at `f x` is
Tau Ceti's pointwise curvature `TauCeti.IsEhresmannConnection.curvature` at `x` on their values
at `f x`, for a `C^n` connection with `1 ≤ n`. -/
theorem curvatureField_apply_eq_curvature (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x)
    {v₁ v₂ : Π b : B, TangentSpace J b} (hv₁ : MDiffAt (T% v₁) (f x))
    (hv₂ : MDiffAt (T% v₂) (f x)) :
    hD.curvatureField v₁ v₂ x = hD.curvature x (v₁ (f x)) (v₂ (f x)) :=
  (hD.coe_curvature_eq_mlieBracket_horizontalLiftField_sub hn hf le_rfl hv₁ hv₂).symm

omit [CompleteSpace F] in
/-- Tau Ceti's pointwise curvature at a point `x` over `b`, where `f` is `C^2`, on two tangent
vectors `u₁ u₂` at `b`, is the curvature at `x` of any two fields differentiable at `b` with
values `u₁ u₂` there, for a `C^n` connection with `1 ≤ n`. -/
theorem coe_curvature_eq_curvatureField (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x)
    {b : B} (hx : f x = b) {v₁ v₂ : Π b : B, TangentSpace J b} (hv₁ : MDiffAt (T% v₁) b)
    (hv₂ : MDiffAt (T% v₂) b) {u₁ u₂ : TangentSpace J b} (h₁ : v₁ b = u₁) (h₂ : v₂ b = u₂) :
    (hD.curvature x u₁ u₂ : TangentSpace I x) = hD.curvatureField v₁ v₂ x := by
  subst hx h₁ h₂
  exact (hD.curvatureField_apply_eq_curvature hn hf hv₁ hv₂).symm

omit [CompleteSpace F] in
/-- The curvature is **vertical**: for a `C^n` connection with `1 ≤ n`, `f` of class `C^2` at
`x` and `v₁ v₂` of class `C^1` at `f x`, the curvature at `x` lies in the kernel of the
derivative of `f`. -/
theorem curvatureField_mem_ker (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x)
    {v₁ v₂ : Π b : B, TangentSpace J b} (hv₁ : ContMDiffAt J J.tangent 1 (T% v₁) (f x))
    (hv₂ : ContMDiffAt J J.tangent 1 (T% v₂) (f x)) :
    hD.curvatureField v₁ v₂ x ∈ (mfderiv I J f x).ker := by
  rw [hD.curvatureField_apply_eq_curvature hn hf (hv₁.mdifferentiableAt one_ne_zero)
    (hv₂.mdifferentiableAt one_ne_zero)]
  exact Submodule.coe_mem _

omit [CompleteSpace F] in
/-- The curvature vanishes at `x` exactly when the bracket of the horizontal lifts of `v₁ v₂` is
horizontal at `x`, for a `C^n` connection with `1 ≤ n`, `f` of class `C^2` at `x` and
`v₁ v₂` of class `C^1` at `f x`. -/
theorem curvatureField_eq_zero_iff_mem (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x)
    {v₁ v₂ : Π b : B, TangentSpace J b} (hv₁ : ContMDiffAt J J.tangent 1 (T% v₁) (f x))
    (hv₂ : ContMDiffAt J J.tangent 1 (T% v₂) (f x)) :
    hD.curvatureField v₁ v₂ x = 0 ↔
      mlieBracket I (hD.horizontalLiftField v₁) (hD.horizontalLiftField v₂) x ∈ D x := by
  rw [hD.curvatureField_apply_eq_curvature hn hf (hv₁.mdifferentiableAt one_ne_zero)
    (hv₂.mdifferentiableAt one_ne_zero), ZeroMemClass.coe_eq_zero]
  exact hD.curvature_eq_zero_iff_mlieBracket_horizontalLiftField_mem hn hf le_rfl
    (hv₁.mdifferentiableAt one_ne_zero) (hv₂.mdifferentiableAt one_ne_zero)

/-- The curvature is additive in its first argument, at a point `x` where the fields are
`C^1` at `f x`, for a `C^n` connection with `1 ≤ n` and `f` of class `C^2` at `x`. -/
theorem curvatureField_add_left (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x)
    {v₁ v₁' : Π b : B, TangentSpace J b} (v₂ : Π b : B, TangentSpace J b)
    (hv₁ : ContMDiffAt J J.tangent 1 (T% v₁) (f x))
    (hv₁' : ContMDiffAt J J.tangent 1 (T% v₁') (f x)) :
    hD.curvatureField (v₁ + v₁') v₂ x = hD.curvatureField v₁ v₂ x + hD.curvatureField v₁' v₂ x := by
  simp only [curvatureField_apply, horizontalLiftField_add,
    mlieBracket_add_left (hD.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn hf hv₁)
      (hD.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn hf hv₁'),
    horizontalLiftField_apply,
    mlieBracket_add_left (hv₁.mdifferentiableAt one_ne_zero)
      (hv₁'.mdifferentiableAt one_ne_zero), map_add, Submodule.coe_add]
  abel

/-- The curvature is additive in its second argument, at a point `x` where the fields are
`C^1` at `f x`, for a `C^n` connection with `1 ≤ n` and `f` of class `C^2` at `x`. -/
theorem curvatureField_add_right (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x)
    (v₁ : Π b : B, TangentSpace J b) {v₂ v₂' : Π b : B, TangentSpace J b}
    (hv₂ : ContMDiffAt J J.tangent 1 (T% v₂) (f x))
    (hv₂' : ContMDiffAt J J.tangent 1 (T% v₂') (f x)) :
    hD.curvatureField v₁ (v₂ + v₂') x = hD.curvatureField v₁ v₂ x + hD.curvatureField v₁ v₂' x := by
  rw [curvatureField_swap_apply, hD.curvatureField_add_left hn hf v₁ hv₂ hv₂', neg_add,
    ← curvatureField_swap_apply, ← curvatureField_swap_apply]

/-- The curvature is linear over functions on the base in its first argument: for a function
`g` on `B` differentiable at `f x`, `g • v₁` has curvature `g (f x) • curvature v₁ v₂` at `x`,
for a `C^n` connection with `1 ≤ n`, `f` of class `C^2` at `x` and `v₁` of class `C^1` at
`f x`. -/
theorem curvatureField_smul_left (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x)
    {g : B → 𝕜} (hg : MDifferentiableAt J 𝓘(𝕜) g (f x)) {v₁ : Π b : B, TangentSpace J b}
    (v₂ : Π b : B, TangentSpace J b) (hv₁ : ContMDiffAt J J.tangent 1 (T% v₁) (f x)) :
    hD.curvatureField (g • v₁) v₂ x = g (f x) • hD.curvatureField v₁ v₂ x := by
  have hfx : MDifferentiableAt I J f x := hf.mdifferentiableAt (by simp)
  have hP := mlieBracket_smul_left (W := hD.horizontalLiftField v₂) (hg.comp x hfx)
    (hD.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn hf hv₁)
  have hB := mlieBracket_smul_left (W := v₂) hg (hv₁.mdifferentiableAt one_ne_zero)
  rw [mvfderiv_comp_apply x hg hfx, mfderiv_horizontalLiftField] at hP
  simp [curvatureField_apply, horizontalLiftField_apply _ (mlieBracket J (g • v₁) v₂),
    horizontalLiftField_apply _ v₁ x, horizontalLiftField_apply _ (mlieBracket J v₁ v₂) x, hP, hB,
    smul_sub]

/-- The curvature is linear over functions on the base in its second argument: for a function
`g` on `B` differentiable at `f x`, `g • v₂` has curvature `g (f x) • curvature v₁ v₂` at `x`,
for a `C^n` connection with `1 ≤ n`, `f` of class `C^2` at `x` and `v₂` of class `C^1` at
`f x`. -/
theorem curvatureField_smul_right (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x)
    {g : B → 𝕜} (hg : MDifferentiableAt J 𝓘(𝕜) g (f x)) (v₁ : Π b : B, TangentSpace J b)
    {v₂ : Π b : B, TangentSpace J b} (hv₂ : ContMDiffAt J J.tangent 1 (T% v₂) (f x)) :
    hD.curvatureField v₁ (g • v₂) x = g (f x) • hD.curvatureField v₁ v₂ x := by
  rw [curvatureField_swap_apply, hD.curvatureField_smul_left hn hf hg v₁ hv₂, ← smul_neg,
    ← curvatureField_swap_apply]

/-- The curvature is additive over finite sums in its first argument, at a point `x` where the
summands are `C^1` at `f x`, for a `C^n` connection with `1 ≤ n` and `f` of class `C^2` at
`x`. -/
theorem curvatureField_sum_left (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x) {ι : Type*}
    (s : Finset ι) {w : ι → Π b : B, TangentSpace J b} (v₂ : Π b : B, TangentSpace J b)
    (hw : ∀ i ∈ s, ContMDiffAt J J.tangent 1 (T% (w i)) (f x)) :
    hD.curvatureField (∑ i ∈ s, w i) v₂ x = ∑ i ∈ s, hD.curvatureField (w i) v₂ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ContMDiffAt J J.tangent 1 (T% (∑ j ∈ s, w j)) (f x) := by
      simpa only [Finset.sum_apply] using
        ContMDiffAt.sum_section (t := fun j b ↦ w j b) fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hD.curvatureField_add_left hn hf v₂ (hw i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)]

/-- The curvature is additive over finite sums in its second argument, at a point `x` where the
summands are `C^1` at `f x`, for a `C^n` connection with `1 ≤ n` and `f` of class `C^2` at
`x`. -/
theorem curvatureField_sum_right (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J 2 f x) {ι : Type*}
    (s : Finset ι) (v₁ : Π b : B, TangentSpace J b) {w : ι → Π b : B, TangentSpace J b}
    (hw : ∀ i ∈ s, ContMDiffAt J J.tangent 1 (T% (w i)) (f x)) :
    hD.curvatureField v₁ (∑ i ∈ s, w i) x = ∑ i ∈ s, hD.curvatureField v₁ (w i) x := by
  rw [curvatureField_swap_apply, hD.curvatureField_sum_left hn hf s v₁ hw, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (curvatureField_swap_apply hD _ _ x).symm

/-! ### Flatness and involutivity -/

omit [CompleteSpace F] in
/-- If the horizontal distribution of a `C^n` connection, with `1 ≤ n`, is involutive, then its
curvature vanishes at every point `x` where `f` is `C^2`, on fields that are `C^1` at `f x`. -/
theorem curvatureField_eq_zero_of_isInvolutiveDistribution (hn : 1 ≤ n) {x : P}
    (hf : ContMDiffAt I J 2 f x) (hDi : IsInvolutiveDistribution I D)
    {v₁ v₂ : Π b : B, TangentSpace J b} (hv₁ : ContMDiffAt J J.tangent 1 (T% v₁) (f x))
    (hv₂ : ContMDiffAt J J.tangent 1 (T% v₂) (f x)) :
    hD.curvatureField v₁ v₂ x = 0 := by
  rw [hD.curvatureField_apply_eq_curvature hn hf (hv₁.mdifferentiableAt one_ne_zero)
    (hv₂.mdifferentiableAt one_ne_zero),
    (hD.isInvolutiveDistribution_iff_curvature_eq_zero hn).1 hDi, Pi.zero_apply,
    LinearMap.zero_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]

omit [CompleteSpace F] in
/-- If the curvature of a `C^n` connection on a `C^(n+1)` map `f`, with `1 ≤ n`, vanishes at
every point `x` on all fields that are `C^n` at `f x`, then the horizontal distribution is
involutive. -/
theorem isInvolutiveDistribution_of_curvatureField_eq_zero [FiniteDimensional 𝕜 F]
    [IsManifold J (n + 1) B] (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (h : ∀ ⦃x : P⦄ ⦃v₁ v₂ : Π b : B, TangentSpace J b⦄,
      ContMDiffAt J J.tangent n (T% v₁) (f x) → ContMDiffAt J J.tangent n (T% v₂) (f x) →
        hD.curvatureField v₁ v₂ x = 0) :
    IsInvolutiveDistribution I D := by
  rw [isInvolutiveDistribution_iff]
  intro U hU V W hV hW hVD hWD x hx
  -- Near `f x`, take a frame `v` of the tangent bundle of `B`; its lifts are a frame of `D`.
  obtain ⟨O, hO, hxO, v, hv⟩ := isContMDiffDistribution_iff.1
    (isContMDiffDistribution_top (I := J) (M := B) (n := n)) (f x)
  have hX := hD.isDistributionFrameOn_horizontalLiftField hO hv hf
  have hOx : f ⁻¹' O ∈ nhds x := hf.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO)
  have hUx := hU.mem_nhds hx
  have hvx (i : Fin (Module.finrank 𝕜 F)) : ContMDiffAt J J.tangent n (T% (v i)) (f x) :=
    (hv.contMDiffOn i).contMDiffAt (hO.mem_nhds hxO)
  -- The brackets of the frame are horizontal, since the curvature vanishes.
  exact hX.mlieBracket_mem_of_forall_mlieBracket_mem hn hOx
    (fun i j ↦ (hD.curvatureField_eq_zero_iff_mem hn
      ((hf x).of_le (SymplecticGeometry.two_le_add_one_of_one_le hn))
      ((hvx i).of_le hn) ((hvx j).of_le hn)).1 (h (hvx i) (hvx j)))
    (hV.mdifferentiableAt hUx) (hW.mdifferentiableAt hUx) (eventually_of_mem hUx hVD)
    (eventually_of_mem hUx hWD)

omit [CompleteSpace F] in
/-- **A connection is flat exactly when it is involutive.** For a `C^n` Ehresmann connection
`D` on a `C^(n+1)` map `f`, with `1 ≤ n`, the curvature vanishes at every point `x` on all
fields that are `C^1` at `f x` if and only if `D` is an involutive distribution. -/
theorem curvatureField_eq_zero_iff_isInvolutiveDistribution [FiniteDimensional 𝕜 F]
    [IsManifold J (n + 1) B] (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f) :
    (∀ ⦃x : P⦄ ⦃v₁ v₂ : Π b : B, TangentSpace J b⦄,
      ContMDiffAt J J.tangent 1 (T% v₁) (f x) → ContMDiffAt J J.tangent 1 (T% v₂) (f x) →
        hD.curvatureField v₁ v₂ x = 0) ↔ IsInvolutiveDistribution I D :=
  ⟨fun h ↦ hD.isInvolutiveDistribution_of_curvatureField_eq_zero hn hf
      fun _ _ _ hv₁ hv₂ ↦ h (hv₁.of_le hn) (hv₂.of_le hn),
    fun hDi _ _ _ hv₁ hv₂ ↦ hD.curvatureField_eq_zero_of_isInvolutiveDistribution hn
      ((hf _).of_le (SymplecticGeometry.two_le_add_one_of_one_le hn)) hDi hv₁ hv₂⟩

end Smooth

section VectorSpace

/-! ### Connections over a vector space -/

variable [IsRCLikeNormedField 𝕜] [CompleteSpace E] [CompleteSpace F] [IsManifold I 2 P]

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField

/-- **The curvature over a vector space, in a basis.** For a `C^n` Ehresmann connection, with
`1 ≤ n`, on a map `g : P → F` to a vector space, `C^2` at `x`, and a finite basis `bs` of `F`,
the curvature at `x` of vector fields `v₁ v₂` on `F` that are `C^1` at `g x` is the bilinear
combination, with the coordinates of `v₁ (g x)` and `v₂ (g x)` in `bs`, of the curvatures of
the constant fields `bs i`. -/
theorem curvatureField_eq_sum_basis [CompleteSpace 𝕜] {g : P → F}
    (hD : IsEhresmannConnection I 𝓘(𝕜, F) n g D)
    (hn : 1 ≤ n) {x : P} (hg : ContMDiffAt I 𝓘(𝕜, F) 2 g x) {ι : Type*} [Fintype ι]
    (bs : Module.Basis ι 𝕜 F) {v₁ v₂ : Π z : F, TangentSpace 𝓘(𝕜, F) z}
    (hv₁ : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, F).tangent 1 (T% v₁) (g x))
    (hv₂ : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, F).tangent 1 (T% v₂) (g x)) :
    hD.curvatureField v₁ v₂ x = ∑ i, ∑ j, (bs.repr (v₁ (g x)) i * bs.repr (v₂ (g x)) j) •
      hD.curvatureField (fun _ ↦ bs i) (fun _ ↦ bs j) x := by
  have : FiniteDimensional 𝕜 F := bs.finiteDimensional_of_finite
  -- The constant fields `bs i`, named so that `T%` reads them as fields on `F`.
  obtain ⟨K, hKdef⟩ : ∃ K : ι → Π z : F, TangentSpace 𝓘(𝕜, F) z, K = fun i _ ↦ bs i :=
    ⟨_, rfl⟩
  -- Each field is the sum of its coordinate functions times the constant fields `bs i`.
  have hexp (v : Π z : F, TangentSpace 𝓘(𝕜, F) z) :
      v = ∑ i, (fun z ↦ bs.repr (v z) i) • K i :=
    funext fun z ↦ by
      simp only [hKdef, Finset.sum_apply]
      exact (bs.sum_repr (v z)).symm
  have hK (i : ι) : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, F).tangent 1 (T% (K i)) (g x) := by
    rw [contMDiffAt_vectorSpace_iff_contDiffAt, hKdef]
    exact contDiffAt_const
  have hc {v : Π z : F, TangentSpace 𝓘(𝕜, F) z}
      (hv : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, F).tangent 1 (T% v) (g x)) (i : ι) :
      ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜) 1 (fun z ↦ bs.repr (v z) i) (g x) :=
    ((LinearMap.toContinuousLinearMap (bs.coord i)).contDiff.contDiffAt.comp _
      (contMDiffAt_vectorSpace_iff_contDiffAt.1 hv)).contMDiffAt
  have hcK {v : Π z : F, TangentSpace 𝓘(𝕜, F) z}
      (hv : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, F).tangent 1 (T% v) (g x)) (i : ι) :=
    (hc hv i).smul_section (hK i)
  conv_lhs => rw [hexp v₁, hexp v₂]
  rw [hD.curvatureField_sum_left hn hg _ _ fun i _ ↦ hcK hv₁ i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hD.curvatureField_smul_left hn hg ((hc hv₁ i).mdifferentiableAt one_ne_zero) _ (hK i),
    hD.curvatureField_sum_right hn hg _ _ fun j _ ↦ hcK hv₂ j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hD.curvatureField_smul_right hn hg ((hc hv₂ j).mdifferentiableAt one_ne_zero) _ (hK j),
    smul_smul, hKdef]

end VectorSpace

section NaturalitySmooth

/-! ### Naturality of the curvature -/

variable [IsRCLikeNormedField 𝕜] [CompleteSpace E] [CompleteSpace F]
  [IsManifold I 2 P] [IsManifold J 2 B]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P' : Type*} [TopologicalSpace P'] [ChartedSpace H' P'] [IsManifold I' 2 P']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [CompleteSpace F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 F' G'}
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace G' B'] [IsManifold J' 2 B']
  {n' : ℕ∞ω} {f' : P' → B'} {D' : Π x : P', Submodule 𝕜 (TangentSpace I' x)}
  (hD' : IsEhresmannConnection I' J' n' f' D') {Φ : P → P'} {ψ : B → B'}

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField

/-- **Naturality of the curvature.** Let `D` and `D'` be `C^n` and `C^n'` Ehresmann connections,
with `1 ≤ n` and `1 ≤ n'`, on maps `f : P → B` and `f' : P' → B'` that are `C^2` at `x` and at
`Φ x`. Let `Φ : P → P'`, of class `C^2` at `x`, cover `ψ : B → B'`, of class `C^2` at `f x`,
near `x` (`f' ∘ Φ = ψ ∘ f` near `x`), with the derivative of `Φ` mapping `D` into `D'` near
`x`. If the vector fields `v₁ v₂` on `B`, `C^1` at `f x`, are `ψ`-related near `f x` to the
vector fields `v₁' v₂'` on `B'`, `C^1` at `f' (Φ x)`, then the derivative of `Φ` at `x` maps the
curvature of `D` on `v₁ v₂` at `x` to the curvature of `D'` on `v₁' v₂'` at `Φ x`. -/
theorem mfderiv_curvatureField_of_related (hn : 1 ≤ n) (hn' : 1 ≤ n') {x : P}
    (hf : ContMDiffAt I J 2 f x) (hf' : ContMDiffAt I' J' 2 f' (Φ x))
    (hΦ : ContMDiffAt I I' 2 Φ x) (hψ : ContMDiffAt J J' 2 ψ (f x))
    (hfΦ : f' ∘ Φ =ᶠ[𝓝 x] ψ ∘ f)
    (hΦD : ∀ᶠ y in 𝓝 x, ∀ w ∈ D y, mfderiv I I' Φ y w ∈ D' (Φ y))
    {v₁ v₂ : Π b : B, TangentSpace J b} {v₁' v₂' : Π b : B', TangentSpace J' b}
    (hv₁ : ContMDiffAt J J.tangent 1 (T% v₁) (f x))
    (hv₂ : ContMDiffAt J J.tangent 1 (T% v₂) (f x))
    (hv₁' : ContMDiffAt J' J'.tangent 1 (T% v₁') (f' (Φ x)))
    (hv₂' : ContMDiffAt J' J'.tangent 1 (T% v₂') (f' (Φ x)))
    (h₁ : ∀ᶠ b in 𝓝 (f x), mfderiv J J' ψ b (v₁ b) = v₁' (ψ b))
    (h₂ : ∀ᶠ b in 𝓝 (f x), mfderiv J J' ψ b (v₂ b) = v₂' (ψ b)) :
    mfderiv I I' Φ x (hD.curvatureField v₁ v₂ x) = hD'.curvatureField v₁' v₂' (Φ x) := by
  have hx : f' (Φ x) = ψ (f x) := hfΦ.self_of_nhds
  have hrel {v : Π b : B, TangentSpace J b} {v' : Π b : B', TangentSpace J' b}
      (h : ∀ᶠ b in 𝓝 (f x), mfderiv J J' ψ b (v b) = v' (ψ b)) :=
    hD.eventually_mfderiv_horizontalLiftField_eq_of_related hD'
      (hΦ.eventually_mdifferentiableAt two_ne_zero) (hψ.eventually_mdifferentiableAt two_ne_zero)
      hfΦ hΦD h
  -- The brackets on the base are `ψ`-related at `f x`.
  have hbr : mfderiv J J' ψ (f x) (mlieBracket J v₁ v₂ (f x)) =
      mlieBracket J' v₁' v₂' (f' (Φ x)) := by
    rw [hx]
    rw [hx] at hv₁' hv₂'
    exact mfderiv_mlieBracket_of_eventually_related hψ (by simp)
      (hv₁.mdifferentiableAt one_ne_zero) (hv₂.mdifferentiableAt one_ne_zero)
      (hv₁'.mdifferentiableAt one_ne_zero) (hv₂'.mdifferentiableAt one_ne_zero) h₁ h₂
  rw [curvatureField_apply, curvatureField_apply, map_sub,
    mfderiv_mlieBracket_of_eventually_related hΦ (by simp)
      (hD.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn hf hv₁)
      (hD.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn hf hv₂)
      (hD'.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn' hf' hv₁')
      (hD'.mdifferentiableAt_horizontalLiftField_of_contMDiffAt hn' hf' hv₂') (hrel h₁) (hrel h₂),
    hD.mfderiv_horizontalLiftField_eq_of_related hD' (hΦ.mdifferentiableAt two_ne_zero)
      (hψ.mdifferentiableAt two_ne_zero) hfΦ hΦD.self_of_nhds hbr]

end NaturalitySmooth

end IsEhresmannConnection

end TauCeti
