/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.End
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Filling
public import TauCeti.Geometry.Manifold.VectorField.ModelChart
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Boundary.Orientation
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorField.Prod
import TauCeti.Topology.FiberBundle.Separation
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm

/-!
# The completion of a strong filling: its symplectic form, primitive and Liouville field

Let `(W, σ, U, Y)` be a strong filling (`SymplecticGeometry.IsStrongFilling`) with compact
boundary `∂W`, with Liouville primitive `λ = -ι_Y σ` near `∂W` and boundary contact form
`α = fillingContactForm σ Y`. Following McDuff–Salamon (the completion on p. 148), its completion
`Ŵ` is `W` with the half-cylinder `[0, ∞) × ∂W` attached along the boundary, carrying the
two-form `ω̂` equal to `σ` on `W` and to the symplectization form `-d(e^s α)` on the end, the
one-form `λ̂` equal to `λ` on `W` and to `e^s α` on the end, and the vector field `Ŷ` equal to `Y`
on `W` and to `∂_s` on the end.

The end is attached by the Liouville collar of `IsStrongFilling.exists_liouvilleCollar`, chosen
once: its width `ε`, its map `Φ : ℝ × ∂W → W`, whose lines `s ↦ Φ (s, x)` are the integral curves
of `Y` on `(-ε, 0]` ending at the boundary points, and its smooth collar `c`. The completion is the
manifold `c.WithEnd` of `Boundary/Collar/End.lean`, and the end is parametrized by the Liouville
time: `completionEnd (s, x)` is the point of the end at time `s / ε` of `c.WithEnd`, so that for
`s ∈ (-ε, 0]` it is the point `Φ (s, x)` of `W`.

The form `ω̂` is defined pointwise: on the image of `(-ε, ∞) × ∂W`, where the end map is an
injective local diffeomorphism, it is `-d(e^s α)` read through the inverse of its differential;
elsewhere, on the image of the interior of `W`, it is `σ` read through the inverse of the
differential of the inclusion (the library's two-piece gluing `TauCeti.RoughForm.glue`). The
two descriptions agree on the overlap, the image of `(-ε, 0) × ∂W`, because `Φ` pulls `σ`
back to `-d(e^s α)` there; so `ω̂` pulls back to `σ` at interior points of `W` and to
`-d(e^s α)` on `(-ε, ∞) × ∂W`. Its smoothness follows from these pullbacks along local
diffeomorphisms (`TauCeti.RoughForm.isSmoothForm_glue`), and the pullback
to all of `W` from the density of the interior
(`TauCeti.SmoothBundleForm.eq_of_forall_mem_dense`). The primitive `λ̂` is built in the same way,
and the field `Ŷ` likewise from `∂_s` and `Y`, which agree on the overlap because the lines of `Φ`
are integral curves of `Y`. Reading a form through the inverse of a differential is what Tau
Ceti's `TauCeti.RoughForm.descendedForm` does through a right inverse; the field is identified
along the boundary of `W` by the argument of `TauCeti.SmoothBundleForm.eq_of_forall_mem_dense`,
applied to continuous maps into the tangent bundle.

Each point of the completion is on the end `(-ε, ∞) × ∂W` or is an interior point of `W`, and
both maps are local diffeomorphisms there. Closedness, nondegeneracy, the Liouville equation
`L_Ŷ ω̂ = ω̂`, the identity `ι_Ŷ ω̂ = -λ̂` and, for a Liouville domain, `dλ̂ = -ω̂` are therefore
checked on the two pieces, through the pointwise transfer lemmas of
`SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph`
(`IsLocalDiffeomorphAt.mextDeriv_apply_eq_iff` and its neighbours). On the end they are Tau
Ceti's results on the symplectization
(`TauCeti.SmoothForm.IsContactForm.isSymplectic_mextDerivₗ_symplectization`,
`TauCeti.SmoothForm.isLiouvilleVectorField_symplectization`,
`TauCeti.SmoothForm.interior_mextDeriv_symplectization`); on `W` they are the hypotheses on
`(σ, Y)`.

## Main definitions

* `SymplecticGeometry.IsStrongFilling.collarWidth`, `collarFlow`, `collar`: the chosen Liouville
  collar.
* `SymplecticGeometry.IsStrongFilling.Completion`: the completion, a boundaryless manifold over
  `EuclideanSpace ℝ (Fin (n + 1))`, with `toCompletion : W → h.Completion` and the end map
  `completionEnd : ℝ × ∂W → h.Completion`, and the retraction `completionRetraction` onto `W`.
* `SymplecticGeometry.IsStrongFilling.completionForm`, `completionPrimitive`, `completionField`:
  the form `ω̂`, the primitive `λ̂` and the field `Ŷ` of the completion.

## Main results

* `completionEnd_zero`, `completionEnd_eq_toCompletion`: the end is attached along `∂W` by `Φ`.
* `completionEnd_eq_toCompletion_iff`: on `(-ε, ∞) × ∂W`, the end meets `W` exactly in
  `(-ε, 0] × ∂W`, where it is `Φ`.
* `contMDiff_completionEnd_mk`, `injective_mfderiv_completionEnd_mk`,
  `injective_completionEnd_mk`: for `T > -ε`, the slice `x ↦ (T, x)` of the end is a smooth
  injective immersion of `∂W`.
* `exists_mem_interior_toCompletion_eq_of_notMem`: a point off the image of `[0, ∞) × ∂W` is the
  image of an interior point of `W`; `exists_mem_interior_toCompletion_eq_of_lt` applies this to
  a point where a function is below a lower bound `c` of it on `[0, ∞) × ∂W`.
* `exists_eventuallyEq_of_notMem`, `exists_eventuallyEq_interior_of_notMem`,
  `eventuallyEq_interior_of_notMem`: a function on the completion that agrees with `f` on `W`
  off the image of `(-δ, 0] × ∂W` agrees with `f` near each point of `W` sent off the image of
  `(-2δ, ∞) × ∂W`, on `W` and on its interior.
* `isCompact_completionEnd_image_Icc`: the image of `[a, b] × ∂W` is compact for `a > -ε`.
* `mpullback_toCompletion_completionForm`, `mpullback_completionEnd_completionForm`: `ω̂` is `σ`
  on `W` and `-d(e^s α)` on `(-ε, ∞) × ∂W`.
* `mpullback_toCompletion_completionPrimitive`, `mpullback_completionEnd_completionPrimitive`:
  `λ̂` is `-ι_Y σ` on `W` and `e^s α` on `(-ε, ∞) × ∂W`.
* `contMDiff_completionField`, `mfderiv_toCompletion_apply`, `mfderiv_completionEnd_apply`: `Ŷ`
  is smooth, and is the image of `Y` under the inclusion and of `∂_s` under the end map.
* `isSymplectic_completionForm`: `ω̂` is symplectic.
* `mlieDerivForm_completionField_of_mem`: `L_Ŷ ω̂ = ω̂` at each point of the image of `U` and
  of the end; `interior_completionField_completionForm`: `ι_Ŷ ω̂ = -λ̂`.
* `mextDerivₗ_completionPrimitive`, `isLiouvilleVectorField_completionField`: for a Liouville
  domain, `dλ̂ = -ω̂` and `Ŷ` is a Liouville field of `ω̂` everywhere.
* `isSymplectic_completionForm_and_extends`: the completion of a strong filling, collected in one
  statement.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  the completion on p. 148.
-/

public section

open Bundle Set Function TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W}
  {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsStrongFilling

/-- The width `ε` of the Liouville collar of a strong filling chosen for its completion. -/
noncomputable def collarWidth (h : IsStrongFilling σ U Y) : ℝ :=
  h.exists_liouvilleCollar.choose

/-- The map `Φ : ℝ × ∂W → W` of the Liouville collar chosen for the completion: `s ↦ Φ (s, x)`
is the integral curve of `Y` on `(-ε, 0]` that ends at the boundary point `x`. -/
noncomputable def collarFlow (h : IsStrongFilling σ U Y) : ℝ × (𝓡∂ (n + 1)).boundary W → W :=
  h.exists_liouvilleCollar.choose_spec.choose

/-- The smooth collar chosen for the completion, whose normal lines are the lines of
`h.collarFlow` run at speed `h.collarWidth`. -/
noncomputable def collar (h : IsStrongFilling σ U Y) : SmoothCollar n ∞ W :=
  h.exists_liouvilleCollar.choose_spec.choose_spec.choose

private theorem collar_spec (h : IsStrongFilling σ U Y) :
    0 < h.collarWidth ∧ (∀ x, h.collarFlow (0, x) = x) ∧
      (∀ x, IsMIntegralCurveOn (fun s ↦ h.collarFlow (s, x)) Y (Ioc (-h.collarWidth) 0)) ∧
      (∀ q, h.collar q =
        h.collarFlow (-h.collarWidth * (q.2 : EuclideanHalfSpace 1).val 0, q.1)) ∧
      range h.collar ⊆ U ∧
      (∀ p ∈ Ioo (-h.collarWidth) 0 ×ˢ univ,
        mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow
          (-σ.interiorₗ h.fieldSection).val p =
        (fillingContactForm σ h.fieldSection).symplectization.val p) ∧
      ∀ p ∈ Ioo (-h.collarWidth) 0 ×ˢ univ,
        mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow σ.val p =
          (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1
            (-fillingContactForm σ h.fieldSection).symplectization).val
              p :=
  h.exists_liouvilleCollar.choose_spec.choose_spec.choose_spec

/-- The width of the chosen collar is positive. -/
theorem collarWidth_pos (h : IsStrongFilling σ U Y) : 0 < h.collarWidth := h.collar_spec.1

/-- The lines of the chosen collar end on the boundary: `Φ (0, x) = x`. -/
@[simp] theorem collarFlow_zero (h : IsStrongFilling σ U Y) (x : (𝓡∂ (n + 1)).boundary W) :
    h.collarFlow (0, x) = x :=
  h.collar_spec.2.1 x

/-- The lines `s ↦ Φ (s, x)` of the chosen collar are integral curves of `Y` on `(-ε, 0]`. -/
theorem isMIntegralCurveOn_collarFlow (h : IsStrongFilling σ U Y)
    (x : (𝓡∂ (n + 1)).boundary W) :
    IsMIntegralCurveOn (fun s ↦ h.collarFlow (s, x)) Y (Ioc (-h.collarWidth) 0) :=
  h.collar_spec.2.2.1 x

/-- The normal lines of the chosen collar are the lines of `Φ` run at speed `ε`:
`c (x, t) = Φ (-ε t, x)`. -/
theorem collar_apply (h : IsStrongFilling σ U Y)
    (q : (𝓡∂ (n + 1)).boundary W × EuclideanHalfSpace.normalIioOpens 1) :
    h.collar q = h.collarFlow (-h.collarWidth * (q.2 : EuclideanHalfSpace 1).val 0, q.1) :=
  h.collar_spec.2.2.2.1 q

/-- The chosen collar lies in the set on which `Y` is Liouville. -/
theorem range_collar_subset (h : IsStrongFilling σ U Y) : range h.collar ⊆ U :=
  h.collar_spec.2.2.2.2.1

/-- On `(-ε, 0) × ∂W`, the chosen collar map pulls the Liouville primitive `λ = -ι_Y σ` back to
`e^s α`. -/
theorem mpullback_collarFlow_neg_interiorₗ (h : IsStrongFilling σ U Y) :
    ∀ p ∈ Ioo (-h.collarWidth) 0 ×ˢ univ,
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow
          (-σ.interiorₗ h.fieldSection).val p =
        (fillingContactForm σ h.fieldSection).symplectization.val p :=
  h.collar_spec.2.2.2.2.2.1

/-- On `(-ε, 0) × ∂W`, the chosen collar map pulls `σ` back to `-d(e^s α)`. -/
theorem mpullback_collarFlow (h : IsStrongFilling σ U Y) :
    ∀ p ∈ Ioo (-h.collarWidth) 0 ×ˢ univ,
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow σ.val p =
        (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1
          (-fillingContactForm σ h.fieldSection).symplectization).val
            p :=
  h.collar_spec.2.2.2.2.2.2

/-- The collar map is smooth on `(-ε, 0) × ∂W`. -/
theorem contMDiffOn_collarFlow (h : IsStrongFilling σ U Y) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ h.collarFlow
      (Ioo (-h.collarWidth) 0 ×ˢ univ) :=
  SmoothCollar.contMDiffOn_of_forall_apply_eq h.collarWidth_pos h.collar_apply

/-- At times in `(-ε, 0)` the lines of the collar map lie in the interior of `W`. -/
theorem collarFlow_mem_interior (h : IsStrongFilling σ U Y) {s : ℝ}
    (hs : s ∈ Ioo (-h.collarWidth) 0) (x : (𝓡∂ (n + 1)).boundary W) :
    h.collarFlow (s, x) ∈ (𝓡∂ (n + 1)).interior W := by
  -- Run backwards, the line is an integral curve of the inward field `-Y`.
  have hmem : Neg.neg ⁻¹' Ioc (-h.collarWidth) 0 ∈ 𝓝 (-s) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by
      rw [neg_neg]; exact Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Ioc_self)
  simpa using (IsMIntegralCurveOn.comp_neg (h.isMIntegralCurveOn_collarFlow x))
    |>.apply_mem_interior_of_isOutwardPointing_neg (nhdsWithin_le_nhds hmem)
      fun _ hy ↦ by simpa using h.isOutwardPointingField.isOutwardPointing hy

/-- The collar map sends `{0} × ∂W` to the boundary of `W`, so a point `q` whose image is an
interior point of `W` has `q.1 ≠ 0`. -/
theorem fst_ne_zero_of_collarFlow_mem_interior (h : IsStrongFilling σ U Y)
    {q : ℝ × (𝓡∂ (n + 1)).boundary W} (hq : h.collarFlow q ∈ (𝓡∂ (n + 1)).interior W) :
    q.1 ≠ 0 := by
  obtain ⟨s, x⟩ := q
  rintro (rfl : s = 0)
  rw [collarFlow_zero] at hq
  exact Set.disjoint_left.1 (𝓡∂ (n + 1)).disjoint_interior_boundary hq x.property

/-! ### The completion as a manifold -/

/-- The **completion** `Ŵ` of a strong filling: `W` with the end `[0, ∞) × ∂W` attached along
its boundary by the chosen collar, a boundaryless manifold over `EuclideanSpace ℝ (Fin (n + 1))`.
-/
-- Exposed so that `toCompletion_def` and `completionEnd_def` can state the bodies of those maps,
-- which land in `h.collar.WithEnd`.
@[expose] noncomputable def Completion (h : IsStrongFilling σ U Y) : Type _ := h.collar.WithEnd

variable (h : IsStrongFilling σ U Y)

noncomputable instance : TopologicalSpace h.Completion :=
  inferInstanceAs (TopologicalSpace h.collar.WithEnd)

noncomputable instance : T2Space h.Completion := inferInstanceAs (T2Space h.collar.WithEnd)

noncomputable instance : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) h.Completion :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) h.collar.WithEnd)

noncomputable instance : IsManifold (𝓡 (n + 1)) ∞ h.Completion :=
  inferInstanceAs (IsManifold (𝓡 (n + 1)) ∞ h.collar.WithEnd)

/-- The inclusion of `W` in its completion. -/
noncomputable def toCompletion : W → h.Completion := SmoothCollar.WithEnd.inclusion h.collar

theorem toCompletion_def : h.toCompletion = SmoothCollar.WithEnd.inclusion h.collar := (rfl)

/-- The end of the completion in the Liouville time `s`: the point `(s, x)` of the end, for
`s > -ε`; its values for `s ≤ -ε` are junk. -/
noncomputable def completionEnd (p : ℝ × (𝓡∂ (n + 1)).boundary W) : h.Completion :=
  SmoothCollar.WithEnd.endMap h.collar (p.1 / h.collarWidth, p.2)

theorem completionEnd_def (p : ℝ × (𝓡∂ (n + 1)).boundary W) :
    h.completionEnd p = SmoothCollar.WithEnd.endMap h.collar (p.1 / h.collarWidth, p.2) := (rfl)

/-- The inclusion of `W` in its completion is smooth. -/
theorem contMDiff_toCompletion : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ h.toCompletion := by
  rw [toCompletion_def]
  exact SmoothCollar.WithEnd.contMDiff_inclusion h.collar

/-- The inclusion of `W` in its completion is injective. -/
theorem injective_toCompletion : Injective h.toCompletion := by
  rw [toCompletion_def]
  exact Function.LeftInverse.injective (SmoothCollar.WithEnd.retraction_inclusion h.collar)

/-- At interior points of `W`, the inclusion in the completion is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_toCompletion {p : W} (hp : p ∈ (𝓡∂ (n + 1)).interior W) :
    IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ h.toCompletion p := by
  rw [toCompletion_def]
  exact SmoothCollar.WithEnd.isLocalDiffeomorphAt_inclusion h.collar hp

/-- The end starts at the boundary: `(0, x)` is the boundary point `x` of `W`. -/
@[simp] theorem completionEnd_zero (x : (𝓡∂ (n + 1)).boundary W) :
    h.completionEnd (0, x) = h.toCompletion x := by
  rw [completionEnd_def, zero_div, toCompletion_def, SmoothCollar.WithEnd.endMap_zero]

/-- For `s ∈ (-ε, 0]`, the point `(s, x)` of the end is the point `Φ (s, x)` of `W`. -/
theorem completionEnd_eq_toCompletion {s : ℝ} (hs : s ∈ Ioc (-h.collarWidth) 0)
    (x : (𝓡∂ (n + 1)).boundary W) :
    h.completionEnd (s, x) = h.toCompletion (h.collarFlow (s, x)) := by
  have hε := h.collarWidth_pos
  have hr : -s / h.collarWidth < 1 := by rw [div_lt_one hε]; linarith [hs.1]
  have h1 := SmoothCollar.WithEnd.endMap_neg_eq_inclusion h.collar x
    (EuclideanHalfSpace.normalIioRay ⟨-s / h.collarWidth, hr⟩)
  have hval : ((EuclideanHalfSpace.normalIioRay ⟨-s / h.collarWidth, hr⟩ :
      EuclideanHalfSpace.normalIioOpens 1) : EuclideanHalfSpace 1).val 0 = -s / h.collarWidth := by
    exact EuclideanHalfSpace.normalIioRay_coe_apply_of_nonneg hr
      (div_nonneg (neg_nonneg.2 hs.2) hε.le)
  rw [hval, show -(-s / h.collarWidth) = s / h.collarWidth by ring,
    SmoothCollar.apply_normalIioRay_eq hε h.collar_apply hs] at h1
  rw [completionEnd_def, h1, toCompletion_def]

/-- The rescaling `(s, x) ↦ (s / ε, x)` from the Liouville time to the time of the end. -/
private theorem isLocalDiffeomorph_scale :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦ (p.1 / h.collarWidth, p.2)) := by
  have hε := h.collarWidth_pos.ne'
  let e : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ h.collarWidth⁻¹ (inv_ne_zero hε)).toContinuousLinearEquiv
  have he : ⇑e.toDiffeomorph = fun s ↦ s / h.collarWidth := by
    funext s
    simp [e, div_eq_inv_mul]
  have := e.toDiffeomorph.isLocalDiffeomorph.prodMap
    (isLocalDiffeomorph_id (I := 𝓡 n) (M := (𝓡∂ (n + 1)).boundary W))
  rwa [he, Prod.map_def] at this

/-- On `(-ε, ∞) × ∂W`, the end map is a local diffeomorphism. -/
theorem isLocalDiffeomorphOn_completionEnd :
    IsLocalDiffeomorphOn (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ h.completionEnd
      (Ioi (-h.collarWidth) ×ˢ univ) := by
  rintro ⟨⟨s, x⟩, hs, -⟩
  have hε := h.collarWidth_pos
  have hs' : s / h.collarWidth ∈ Ioi (-1 : ℝ) := by
    rw [mem_Ioi, lt_div_iff₀ hε]; simpa using hs
  have hend : h.completionEnd = SmoothCollar.WithEnd.endMap h.collar ∘
      fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦ (p.1 / h.collarWidth, p.2) :=
    funext h.completionEnd_def
  rw [hend]
  exact (h.isLocalDiffeomorph_scale (s, x)).comp
    (hg := SmoothCollar.WithEnd.isLocalDiffeomorphOn_endMap
    h.collar ⟨(s / h.collarWidth, x), hs', trivial⟩)

/-- On `(-ε, ∞) × ∂W`, the end map is smooth. -/
theorem contMDiffOn_completionEnd :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ h.completionEnd
      (Ioi (-h.collarWidth) ×ˢ univ) :=
  h.isLocalDiffeomorphOn_completionEnd.contMDiffOn

/-- For `a > -ε`, the image of `[a, b] × ∂W` under the end map is compact. -/
theorem isCompact_completionEnd_image_Icc {a b : ℝ} (ha : -h.collarWidth < a) :
    IsCompact (h.completionEnd '' (Icc a b ×ˢ univ)) :=
  (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (h.contMDiffOn_completionEnd.continuousOn.mono
      (prod_mono (fun _ hs ↦ ha.trans_le hs.1) subset_rfl))

/-- On `(-ε, ∞) × ∂W`, the end map is injective. -/
theorem injOn_completionEnd : InjOn h.completionEnd (Ioi (-h.collarWidth) ×ˢ univ) := by
  rintro ⟨s, x⟩ ⟨hs, -⟩ ⟨s', x'⟩ ⟨hs', -⟩ heq
  have hε := h.collarWidth_pos
  have hm : ∀ {r : ℝ}, r ∈ Ioi (-h.collarWidth) → r / h.collarWidth ∈ Ioi (-1 : ℝ) :=
    fun hr ↦ by rw [mem_Ioi, lt_div_iff₀ hε]; simpa using hr
  rw [completionEnd_def, completionEnd_def] at heq
  have := SmoothCollar.WithEnd.injOn_endMap h.collar ⟨hm hs, trivial⟩ ⟨hm hs', trivial⟩ heq
  simp only [Prod.mk.injEq] at this
  rw [div_left_inj₀ hε.ne'] at this
  rw [this.1, this.2]

/-- For `T > -ε`, the slice `x ↦ (T, x)` of the end is smooth. -/
theorem contMDiff_completionEnd_mk {T : ℝ} (hT : -h.collarWidth < T) :
    ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ fun x : (𝓡∂ (n + 1)).boundary W ↦ h.completionEnd (T, x) :=
  h.contMDiffOn_completionEnd.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    fun x ↦ ⟨hT, mem_univ x⟩

/-- For `T > -ε`, the slice `x ↦ (T, x)` of the end is an immersion: its differential is
injective at every point. -/
theorem injective_mfderiv_completionEnd_mk {T : ℝ} (hT : -h.collarWidth < T)
    (x : (𝓡∂ (n + 1)).boundary W) :
    Injective (mfderiv (𝓡 n) (𝓡 (n + 1))
      (fun x : (𝓡∂ (n + 1)).boundary W ↦ h.completionEnd (T, x)) x) :=
  ((h.isLocalDiffeomorphOn_completionEnd ⟨(T, x), hT, mem_univ x⟩).isDiffImmersionAt
    (by simp)).comp_prodMk_right.mfderiv_injective

/-- For `T > -ε`, the slice `x ↦ (T, x)` of the end is injective. -/
theorem injective_completionEnd_mk {T : ℝ} (hT : -h.collarWidth < T) :
    Injective fun x : (𝓡∂ (n + 1)).boundary W ↦ h.completionEnd (T, x) := fun x y hxy ↦
  congrArg Prod.snd
    (h.injOn_completionEnd ⟨mem_Ioi.2 hT, mem_univ x⟩ ⟨mem_Ioi.2 hT, mem_univ y⟩ hxy)

/-- The completion is the union of `W` and of the open end `(0, ∞) × ∂W`. -/
theorem range_toCompletion_union :
    range h.toCompletion ∪ h.completionEnd '' (Ioi 0 ×ˢ univ) = univ := by
  have hε := h.collarWidth_pos
  refine eq_univ_of_forall fun z ↦ ?_
  rcases SmoothCollar.WithEnd.exists_eq_inclusion_or_endMap h.collar z with
    ⟨p, rfl⟩ | ⟨s, x, hs, rfl⟩
  · exact Or.inl ⟨p, by rw [toCompletion_def]⟩
  · refine Or.inr ⟨(s * h.collarWidth, x), ⟨mul_pos hs hε, trivial⟩, ?_⟩
    rw [completionEnd_def, mul_div_cancel_right₀ _ hε.ne']

/-- `W` and the open end `(0, ∞) × ∂W` are disjoint in the completion. -/
theorem disjoint_range_toCompletion_completionEnd_image :
    Disjoint (range h.toCompletion) (h.completionEnd '' (Ioi 0 ×ˢ univ)) := by
  rw [toCompletion_def]
  refine (SmoothCollar.WithEnd.disjoint_range_inclusion_endMap_image h.collar).mono_right ?_
  rintro _ ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩
  exact ⟨(s / h.collarWidth, x), ⟨div_pos hs h.collarWidth_pos, trivial⟩,
    (h.completionEnd_def (s, x)).symm⟩

/-- For `q.1 > -ε`, the point `q` of the end is the point `p` of `W` exactly when `q.1 ≤ 0`
and `p = Φ q`. -/
theorem completionEnd_eq_toCompletion_iff {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : -h.collarWidth < q.1) {p : W} :
    h.completionEnd q = h.toCompletion p ↔ q.1 ≤ 0 ∧ p = h.collarFlow q := by
  refine ⟨fun hpq ↦ ?_, fun ⟨hq0, hp⟩ ↦ hp ▸ h.completionEnd_eq_toCompletion ⟨hq, hq0⟩ q.2⟩
  have hq0 : q.1 ≤ 0 := le_of_not_gt fun hq0 ↦ disjoint_left.1
    h.disjoint_range_toCompletion_completionEnd_image ⟨p, rfl⟩ ⟨q, ⟨hq0, trivial⟩, hpq⟩
  exact ⟨hq0, h.injective_toCompletion
    (hpq.symm.trans (h.completionEnd_eq_toCompletion ⟨hq, hq0⟩ q.2))⟩

/-- The retraction of the completion onto `W`: the identity on `W`, and `(s, x) ↦ x` at the
points `(s, x)` of the end with `s ≥ 0`. -/
noncomputable def completionRetraction : C(h.Completion, W) :=
  SmoothCollar.WithEnd.retraction h.collar

theorem completionRetraction_def :
    h.completionRetraction = SmoothCollar.WithEnd.retraction h.collar :=
  (rfl)

/-- The retraction is a left inverse of the inclusion of `W`. -/
@[simp] theorem completionRetraction_toCompletion (p : W) :
    h.completionRetraction (h.toCompletion p) = p := by
  -- `h.Completion` is `h.collar.WithEnd`, but `rw` does not see through the coercions of the
  -- continuous maps on the two types, so the lemma on `h.collar.WithEnd` is applied directly.
  exact SmoothCollar.WithEnd.retraction_inclusion h.collar p

/-- The retraction sends the point `(s, x)` of the end with `s ≥ 0` to the boundary point `x`. -/
theorem completionRetraction_completionEnd {s : ℝ} (hs : 0 ≤ s) (x : (𝓡∂ (n + 1)).boundary W) :
    h.completionRetraction (h.completionEnd (s, x)) = x := by
  -- As for `completionRetraction_toCompletion`.
  exact SmoothCollar.WithEnd.retraction_endMap h.collar (div_nonneg hs h.collarWidth_pos.le) x

/-! ### The collar in the completion -/

/-- On `(-ε, 0) × ∂W`, the end map is the collar map followed by the inclusion of `W`. -/
private theorem completionEnd_eventuallyEq {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ) :
    h.completionEnd =ᶠ[𝓝 q] h.toCompletion ∘ h.collarFlow :=
  Filter.eventually_of_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq) fun r hr ↦
    h.completionEnd_eq_toCompletion ⟨hr.1.1, hr.1.2.le⟩ r.2

private theorem mdifferentiableAt_collarFlow {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ) :
    MDifferentiableAt (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow q :=
  (h.contMDiffOn_collarFlow.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq))
    |>.mdifferentiableAt (by simp)

private theorem mfderiv_completionEnd_eq_comp {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ) :
    mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd q =
      (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion (h.collarFlow q)).comp
        (mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow q) := by
  rw [(h.completionEnd_eventuallyEq hq).mfderiv_eq]
  exact mfderiv_comp q ((h.contMDiff_toCompletion _).mdifferentiableAt (by simp))
    (h.mdifferentiableAt_collarFlow hq)

private theorem mem_Ioi_of_mem_Ioo {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ) : q ∈ Ioi (-h.collarWidth) ×ˢ univ :=
  ⟨hq.1.1, trivial⟩

/-- On `(-ε, 0) × ∂W`, the differential of the collar map is surjective. -/
private theorem surjective_mfderiv_collarFlow {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ) :
    Surjective (mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow q) := by
  intro v
  have hinc := (h.isLocalDiffeomorphAt_toCompletion
    (h.collarFlow_mem_interior hq.1 q.2)).isInvertible_mfderiv (by simp)
  have hend : (mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd q).IsInvertible :=
    (h.isLocalDiffeomorphOn_completionEnd ⟨q, h.mem_Ioi_of_mem_Ioo hq⟩).isInvertible_mfderiv
      (by simp)
  rw [h.mfderiv_completionEnd_eq_comp hq] at hend
  obtain ⟨w, hw⟩ := hend.surjective
    (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion (h.collarFlow q) v)
  exact ⟨w, hinc.injective hw⟩

/-! ### Gluing forms over the two pieces -/

section Glue

variable {k : ℕ} {αW : RoughForm (𝓡∂ (n + 1)) W ℝ k}
  {αE : RoughForm (𝓘(ℝ).prod (𝓡 n)) (ℝ × (𝓡∂ (n + 1)).boundary W) ℝ k}

/-- The form glued from `αE` on the end and `αW` on `W` pulls back to `αE` on `(-ε, ∞) × ∂W`. -/
private theorem mpullback_completionEnd_glue {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioi (-h.collarWidth) ×ˢ univ) :
    mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd
      (RoughForm.glue (𝓡 (n + 1)) h.completionEnd (Ioi (-h.collarWidth) ×ˢ univ)
        h.toCompletion αE αW) q = αE q :=
  RoughForm.mpullback_glue_apply_of_mem h.injOn_completionEnd hq
    ((h.isLocalDiffeomorphOn_completionEnd ⟨q, hq⟩).isInvertible_mfderiv (by simp))

private theorem mpullback_toCompletion_glue_of_mem_interior
    (hc : ∀ q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ,
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow αW q = αE q)
    {p : W} (hp : p ∈ (𝓡∂ (n + 1)).interior W) :
    mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion
      (RoughForm.glue (𝓡 (n + 1)) h.completionEnd (Ioi (-h.collarWidth) ×ˢ univ)
        h.toCompletion αE αW) p = αW p := by
  by_cases hz : h.toCompletion p ∈ h.completionEnd '' (Ioi (-h.collarWidth) ×ˢ univ)
  · obtain ⟨q, hq, hpq⟩ := hz
    obtain ⟨hq0, rfl⟩ := (h.completionEnd_eq_toCompletion_iff hq.1).1 hpq
    have hq' : q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ :=
      ⟨⟨hq.1, hq0.lt_of_ne (h.fst_ne_zero_of_collarFlow_mem_interior hp)⟩, trivial⟩
    rw [mpullback_apply_eq_iff_of_comp_eventuallyEq (h.mdifferentiableAt_collarFlow hq')
      (h.surjective_mfderiv_collarFlow hq')
      ((h.contMDiff_toCompletion _).mdifferentiableAt (by simp))
      (h.completionEnd_eventuallyEq hq').symm, h.mpullback_completionEnd_glue hq, hc q hq']
  · exact RoughForm.mpullback_glue_apply_of_notMem h.injective_toCompletion hz
      ((h.isLocalDiffeomorphAt_toCompletion hp).isInvertible_mfderiv (by simp))

/-- Every point of the completion is on the end `(-ε, ∞) × ∂W` or is an interior point of `W`. -/
theorem exists_completionEnd_or_toCompletion (z : h.Completion) :
    (∃ q ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q = z) ∨
      ∃ p ∈ (𝓡∂ (n + 1)).interior W, h.toCompletion p = z := by
  refine or_iff_not_imp_left.2 fun hz ↦ ?_
  have hε := h.collarWidth_pos
  rcases (h.range_toCompletion_union ▸ mem_univ z :
      z ∈ range h.toCompletion ∪ h.completionEnd '' (Ioi 0 ×ˢ univ)) with ⟨p, rfl⟩ | ⟨q, hq, rfl⟩
  · refine ⟨p, ?_, rfl⟩
    rw [← (𝓡∂ (n + 1)).compl_boundary]
    intro hb
    exact hz ⟨(0, ⟨p, hb⟩), ⟨neg_lt_zero.2 hε, trivial⟩, h.completionEnd_zero _⟩
  · exact absurd ⟨q, ⟨lt_trans (neg_lt_zero.2 hε) hq.1, trivial⟩, rfl⟩ hz

/-- A point of the completion outside the image of `[0, ∞) × ∂W` under the end map is the image
of an interior point of `W`. -/
theorem exists_mem_interior_toCompletion_eq_of_notMem {z : h.Completion}
    (hz : z ∉ h.completionEnd '' (Ici 0 ×ˢ univ)) :
    ∃ p ∈ (𝓡∂ (n + 1)).interior W, h.toCompletion p = z := by
  rcases h.exists_completionEnd_or_toCompletion z with ⟨q, hq, rfl⟩ | hp
  · have hq0 : q.1 < 0 := lt_of_not_ge fun hq0 ↦ hz ⟨q, ⟨hq0, trivial⟩, rfl⟩
    exact ⟨h.collarFlow q, h.collarFlow_mem_interior ⟨hq.1, hq0⟩ q.2,
      (h.completionEnd_eq_toCompletion ⟨hq.1, hq0.le⟩ q.2).symm⟩
  · exact hp

/-- For `r > 0`, a point of the completion outside the image of `(-r, ∞) × ∂W` under the end map
is the image of an interior point of `W`. -/
theorem exists_mem_interior_toCompletion_eq {r : ℝ} (hr : 0 < r) {z : h.Completion}
    (hz : z ∉ h.completionEnd '' (Ioi (-r) ×ˢ univ)) :
    ∃ p ∈ (𝓡∂ (n + 1)).interior W, h.toCompletion p = z :=
  h.exists_mem_interior_toCompletion_eq_of_notMem fun ⟨q, hq, hqz⟩ ↦
    hz ⟨q, ⟨(neg_lt_zero.2 hr).trans_le hq.1, trivial⟩, hqz⟩

/-- Let `F` be a function on the completion with `c ≤ F` on the image of `[0, ∞) × ∂W` under the
end map. A point of the completion where `F < c` is the image of an interior point of `W`. -/
theorem exists_mem_interior_toCompletion_eq_of_lt {F : h.Completion → ℝ} {c : ℝ}
    (hF : ∀ s ≥ 0, ∀ x, c ≤ F (h.completionEnd (s, x))) {z : h.Completion} (hz : F z < c) :
    ∃ p ∈ (𝓡∂ (n + 1)).interior W, h.toCompletion p = z :=
  h.exists_mem_interior_toCompletion_eq_of_notMem fun ⟨q, hq, hqz⟩ ↦
    (hF q.1 hq.1 q.2).not_gt (hqz ▸ hz)

/-- Let `F` be a function on the completion that is `f` on `W` off the image of `(-δ, 0] × ∂W`
under the collar map. Off the image of `(-2δ, ∞) × ∂W` under the end map, a point of the
completion is the image of an interior point `p` of `W`, near which `F`, read through the
inclusion of `W`, is `f`. -/
theorem exists_eventuallyEq_of_notMem {f : W → ℝ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : 2 * δ < h.collarWidth)
    {F : h.Completion → ℝ}
    (hFf : ∀ p ∉ h.collarFlow '' (Ioc (-δ) 0 ×ˢ univ), F (h.toCompletion p) = f p)
    {z : h.Completion} (hz : z ∉ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ)) :
    ∃ p ∈ (𝓡∂ (n + 1)).interior W, h.toCompletion p = z ∧ F ∘ h.toCompletion =ᶠ[𝓝 p] f := by
  obtain ⟨p, hp, rfl⟩ := h.exists_mem_interior_toCompletion_eq (by positivity) hz
  -- Off the compact image `K` of `[-δ, 0] × ∂W`, `F` is `f` read through the inclusion.
  set K := h.completionEnd '' (Icc (-δ) 0 ×ˢ univ)
  have hKc : IsClosed K := (h.isCompact_completionEnd_image_Icc (by linarith)).isClosed
  have hpK : h.toCompletion p ∉ K := fun ⟨r, hr, hrp⟩ ↦
    hz ⟨r, ⟨by simp only [mem_Ioi]; linarith [hr.1.1], trivial⟩, hrp⟩
  refine ⟨p, hp, rfl, ?_⟩
  filter_upwards [h.contMDiff_toCompletion.continuous.continuousAt.preimage_mem_nhds
    (hKc.isOpen_compl.mem_nhds hpK)] with p' hp'
  refine hFf p' fun ⟨r, hr, hrp⟩ ↦ hp' ?_
  rw [← hrp, ← h.completionEnd_eq_toCompletion ⟨by linarith [hr.1.1], hr.1.2⟩ r.2]
  exact ⟨r, ⟨⟨hr.1.1.le, hr.1.2⟩, trivial⟩, rfl⟩

/-- Let `0 < δ` with `2δ` less than the width of the collar, and `F` a function on the completion
that is `f` on `W` off the image of `(-δ, 0] × ∂W` under the collar map. Then every point of the
completion off the image of `(-2δ, ∞) × ∂W` under the end map is the image of a point `p` of the
interior of `W`, and near `p` the function `F ∘ toCompletion ∘ Subtype.val` on the interior is
`f`. -/
theorem exists_eventuallyEq_interior_of_notMem {f : W → ℝ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : 2 * δ < h.collarWidth) {F : h.Completion → ℝ}
    (hFf : ∀ p ∉ h.collarFlow '' (Ioc (-δ) 0 ×ˢ univ), F (h.toCompletion p) = f p)
    {z : h.Completion} (hz : z ∉ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ)) :
    ∃ p : (𝓡∂ (n + 1)).interior W, h.toCompletion p.val = z ∧
      F ∘ (h.toCompletion ∘ Subtype.val) =ᶠ[𝓝 p] fun p' ↦ f p'.val := by
  obtain ⟨p, hp, rfl, heq⟩ := h.exists_eventuallyEq_of_notMem hδ0 hδ hFf hz
  exact ⟨⟨p, hp⟩, rfl, heq.comp_tendsto continuous_subtypeVal.continuousAt⟩

/-- Let `0 < δ` with `2δ` less than the width of the collar, and `F` a function on the completion
that is `f` on `W` off the image of `(-δ, 0] × ∂W` under the collar map. If a point `p` of the
interior of `W` is sent off the image of `(-2δ, ∞) × ∂W` under the end map, then near `p` the
function `F ∘ toCompletion ∘ Subtype.val` on the interior is `f`. -/
theorem eventuallyEq_interior_of_notMem {f : W → ℝ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : 2 * δ < h.collarWidth)
    {F : h.Completion → ℝ}
    (hFf : ∀ p ∉ h.collarFlow '' (Ioc (-δ) 0 ×ˢ univ), F (h.toCompletion p) = f p)
    {p : (𝓡∂ (n + 1)).interior W}
    (hp : h.toCompletion p.val ∉ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ)) :
    F ∘ (h.toCompletion ∘ Subtype.val) =ᶠ[𝓝 p] fun p' ↦ f p'.val := by
  obtain ⟨p', hp', heq⟩ := h.exists_eventuallyEq_interior_of_notMem hδ0 hδ hFf hp
  rwa [← Subtype.ext (h.injective_toCompletion hp')]

private theorem isSmoothForm_glue (hW : IsSmoothForm (𝓡∂ (n + 1)) ∞ αW)
    (hE : IsSmoothForm (𝓘(ℝ).prod (𝓡 n)) ∞ αE)
    (hc : ∀ q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ,
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow αW q = αE q) :
    IsSmoothForm (𝓡 (n + 1)) ∞
      (RoughForm.glue (𝓡 (n + 1)) h.completionEnd (Ioi (-h.collarWidth) ×ˢ univ)
        h.toCompletion αE αW) := by
  refine RoughForm.isSmoothForm_glue (by simp) (isOpen_Ioi.prod isOpen_univ)
    h.injOn_completionEnd
    h.isLocalDiffeomorphOn_completionEnd hE hW fun z hz ↦ ?_
  obtain ⟨p, hp, rfl⟩ := (h.exists_completionEnd_or_toCompletion z).resolve_left hz
  refine ⟨p, rfl, h.isLocalDiffeomorphAt_toCompletion hp, ?_⟩
  filter_upwards [((𝓡∂ (n + 1)).isOpen_interior one_ne_zero).mem_nhds hp] with r hr
  exact h.mpullback_toCompletion_glue_of_mem_interior hc hr

end Glue

/-! ### The form and the primitive of the completion -/

/-- The **form of the completion** `ω̂`: the two-form that is `σ` on `W` and the symplectization
form `-d(e^s α)` of the contact form `α = fillingContactForm σ Y` on the end. -/
noncomputable def completionForm : SmoothTwoForm (𝓡 (n + 1)) h.Completion :=
  ⟨RoughForm.glue (𝓡 (n + 1)) h.completionEnd (Ioi (-h.collarWidth) ×ˢ univ) h.toCompletion
      (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1
        (-fillingContactForm σ h.fieldSection).symplectization).val
      σ.val,
    (h.isSmoothForm_glue σ.isSmoothForm (SmoothForm.isSmoothForm _)
      h.mpullback_collarFlow).mem_smoothBundleForms⟩

/-- The **primitive of the completion** `λ̂`: the one-form that is the Liouville primitive
`λ = -ι_Y σ` on `W` and `e^s α` on the end. -/
noncomputable def completionPrimitive : SmoothForm (𝓡 (n + 1)) h.Completion ℝ 1 :=
  ⟨RoughForm.glue (𝓡 (n + 1)) h.completionEnd (Ioi (-h.collarWidth) ×ˢ univ) h.toCompletion
      (fillingContactForm σ h.fieldSection).symplectization.val
      (-σ.interiorₗ h.fieldSection).val,
    (h.isSmoothForm_glue (SmoothForm.isSmoothForm _) (SmoothForm.isSmoothForm _)
      h.mpullback_collarFlow_neg_interiorₗ).mem_smoothBundleForms⟩

private theorem coe_completionForm :
    (h.completionForm : RoughForm (𝓡 (n + 1)) h.Completion ℝ 2) =
      RoughForm.glue (𝓡 (n + 1)) h.completionEnd (Ioi (-h.collarWidth) ×ˢ univ) h.toCompletion
        (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1
          (-fillingContactForm σ h.fieldSection).symplectization).val
        σ.val :=
  (rfl)

private theorem coe_completionPrimitive :
    (h.completionPrimitive : RoughForm (𝓡 (n + 1)) h.Completion ℝ 1) =
      RoughForm.glue (𝓡 (n + 1)) h.completionEnd (Ioi (-h.collarWidth) ×ˢ univ) h.toCompletion
        (fillingContactForm σ h.fieldSection).symplectization.val
        (-σ.interiorₗ h.fieldSection).val :=
  (rfl)

/-- The form of the completion restricts to `σ` on `W`. -/
theorem mpullback_toCompletion_completionForm :
    SmoothForm.mpullback h.toCompletion h.contMDiff_toCompletion h.completionForm = σ :=
  SmoothBundleForm.eq_of_forall_mem_dense ((𝓡∂ (n + 1)).dense_interior (n := ∞) (by simp))
    fun p hp ↦ by
      rw [SmoothForm.coe_mpullback, coe_completionForm]
      exact h.mpullback_toCompletion_glue_of_mem_interior h.mpullback_collarFlow hp

/-- On the end `(-ε, ∞) × ∂W`, the form of the completion is the symplectization form
`-d(e^s α)`. -/
theorem mpullback_completionEnd_completionForm :
    ∀ p ∈ Ioi (-h.collarWidth) ×ˢ univ,
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd h.completionForm.val p =
        (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1
          (-fillingContactForm σ h.fieldSection).symplectization).val
            p := fun p hp ↦ by
  rw [coe_completionForm]
  exact h.mpullback_completionEnd_glue hp

/-- The primitive of the completion restricts to the Liouville primitive `-ι_Y σ` on `W`. -/
theorem mpullback_toCompletion_completionPrimitive :
    SmoothForm.mpullback h.toCompletion h.contMDiff_toCompletion h.completionPrimitive =
      -σ.interiorₗ h.fieldSection :=
  SmoothBundleForm.eq_of_forall_mem_dense ((𝓡∂ (n + 1)).dense_interior (n := ∞) (by simp))
    fun p hp ↦ by
      rw [SmoothForm.coe_mpullback, coe_completionPrimitive]
      exact h.mpullback_toCompletion_glue_of_mem_interior h.mpullback_collarFlow_neg_interiorₗ hp

/-- On the end `(-ε, ∞) × ∂W`, the primitive of the completion is `e^s α`. -/
theorem mpullback_completionEnd_completionPrimitive :
    ∀ p ∈ Ioi (-h.collarWidth) ×ˢ univ,
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd h.completionPrimitive.val p =
        (fillingContactForm σ h.fieldSection).symplectization.val p :=
  fun p hp ↦ by
    rw [coe_completionPrimitive]
    exact h.mpullback_completionEnd_glue hp

/-! ### The Liouville field of the completion -/

open Classical in
/-- The **Liouville field of the completion** `Ŷ`: the vector field that is `Y` on `W` and the
unit field `∂_s` along the end. -/
noncomputable def completionField (z : h.Completion) : TangentSpace (𝓡 (n + 1)) z :=
  if hz : ∃ q ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q = z then
    tangentSpaceCast (𝓡 (n + 1)) (h.completionEnd hz.choose) z
      (mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd hz.choose
        (Manifold.prodVectorField (constVectorField (1 : ℝ))
          (0 : (x : (𝓡∂ (n + 1)).boundary W) → TangentSpace (𝓡 n) x) hz.choose))
  else if hz' : ∃ p, h.toCompletion p = z then
    tangentSpaceCast (𝓡 (n + 1)) (h.toCompletion hz'.choose) z
      (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion hz'.choose (Y hz'.choose))
  else 0

/-- On the end `(-ε, ∞) × ∂W`, the end map sends the unit field `∂_s` to the Liouville field of
the completion. -/
theorem mfderiv_completionEnd_apply {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioi (-h.collarWidth) ×ˢ univ) :
    mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd q
        (Manifold.prodVectorField (constVectorField (1 : ℝ))
          (0 : (x : (𝓡∂ (n + 1)).boundary W) → TangentSpace (𝓡 n) x) q) =
      h.completionField (h.completionEnd q) := by
  have hz : ∃ q' ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q' = h.completionEnd q :=
    ⟨q, hq, rfl⟩
  unfold completionField
  simp only [dite_eq_left hz]
  rw [h.injOn_completionEnd hz.choose_spec.1 hq hz.choose_spec.2, tangentSpaceCast_self]

/-- On `(-ε, 0) × ∂W`, the differential of the collar map sends `∂_s` to `Y`, since its lines are
integral curves of `Y`. -/
private theorem mfderiv_collarFlow_apply {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ) :
    mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow q
        (Manifold.prodVectorField (constVectorField (1 : ℝ))
          (0 : (x : (𝓡∂ (n + 1)).boundary W) → TangentSpace (𝓡 n) x) q) =
      Y (h.collarFlow q) := by
  obtain ⟨s, x⟩ := q
  have hs : s ∈ Ioo (-h.collarWidth) 0 := hq.1
  have := MDifferentiableAt.mfderiv_apply_inl_eq_of_eventuallyEq
    (h.mdifferentiableAt_collarFlow hq) .rfl (1 : ℝ)
  rw [(((h.isMIntegralCurveOn_collarFlow x) s (Ioo_subset_Ioc_self hs)).hasMFDerivAt
    (Ioc_mem_nhds hs.1 hs.2)).mfderiv] at this
  rw [Manifold.prodVectorField_constVectorField_zero_apply]
  exact this.trans (one_smul ℝ _)

/-- At interior points of `W`, the inclusion sends `Y` to the Liouville field of the completion. -/
private theorem mfderiv_toCompletion_apply_of_mem_interior {p : W}
    (hp : p ∈ (𝓡∂ (n + 1)).interior W) :
    mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion p (Y p) =
      h.completionField (h.toCompletion p) := by
  by_cases hz : ∃ q ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q = h.toCompletion p
  · obtain ⟨q, hq, hpq⟩ := hz
    obtain ⟨hq0, rfl⟩ := (h.completionEnd_eq_toCompletion_iff hq.1).1 hpq
    have hq' : q ∈ Ioo (-h.collarWidth) 0 ×ˢ univ :=
      ⟨⟨hq.1, hq0.lt_of_ne (h.fst_ne_zero_of_collarFlow_mem_interior hp)⟩, trivial⟩
    have key := h.mfderiv_completionEnd_apply hq
    rw [hpq, h.mfderiv_completionEnd_eq_comp hq', ContinuousLinearMap.comp_apply,
      h.mfderiv_collarFlow_apply hq'] at key
    exact key
  · have hz' : ∃ p', h.toCompletion p' = h.toCompletion p := ⟨p, rfl⟩
    unfold completionField
    simp only [dite_eq_right hz, dite_eq_left hz']
    rw [h.injective_toCompletion hz'.choose_spec, tangentSpaceCast_self]

/-- The Liouville field of the completion is smooth. -/
theorem contMDiff_completionField :
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% h.completionField) := by
  intro z
  by_cases hz : ∃ q ∈ Ioi (-h.collarWidth) ×ˢ univ, h.completionEnd q = z
  · obtain ⟨q, hq, rfl⟩ := hz
    exact (h.isLocalDiffeomorphOn_completionEnd ⟨q, hq⟩).contMDiffAt_of_related
      (by simp) (Manifold.contMDiff_prodVectorField_constVectorField_zero 1 q)
      (Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq) fun r hr ↦
        h.mfderiv_completionEnd_apply hr)
  · obtain ⟨p, hp, rfl⟩ := (h.exists_completionEnd_or_toCompletion _).resolve_left hz
    exact (h.isLocalDiffeomorphAt_toCompletion hp).contMDiffAt_of_related
      (by simp) (h.isOutwardPointingField.contMDiff p)
      (Filter.eventually_of_mem (((𝓡∂ (n + 1)).isOpen_interior one_ne_zero).mem_nhds hp)
        fun r hr ↦ h.mfderiv_toCompletion_apply_of_mem_interior hr)

/-- The inclusion of `W` sends `Y` to the Liouville field of the completion. -/
theorem mfderiv_toCompletion_apply (p : W) :
    mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion p (Y p) =
      h.completionField (h.toCompletion p) := by
  have h1 : Continuous fun p ↦ (⟨h.toCompletion p,
      mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion p (Y p)⟩ :
        TangentBundle (𝓡 (n + 1)) h.Completion) :=
    (h.contMDiff_toCompletion.continuous_tangentMap (by simp)).comp
      h.isOutwardPointingField.contMDiff.continuous
  have h2 : Continuous fun p ↦ (⟨h.toCompletion p, h.completionField (h.toCompletion p)⟩ :
      TangentBundle (𝓡 (n + 1)) h.Completion) :=
    h.contMDiff_completionField.continuous.comp h.contMDiff_toCompletion.continuous
  have heq := h1.ext_on ((𝓡∂ (n + 1)).dense_interior (n := ∞) (by simp)) h2 fun p hp ↦ by
    simp only [h.mfderiv_toCompletion_apply_of_mem_interior hp]
  exact Bundle.TotalSpace.mk_inj.1 (congrFun heq p)

/-! ### Symplecticity and the Liouville property -/

/-- Near each point of the end `(-ε, ∞) × ∂W`, the form of the completion is `-d(e^s α)`. -/
theorem eventually_mpullback_completionEnd_completionForm
    {q : ℝ × (𝓡∂ (n + 1)).boundary W} (hq : q ∈ Ioi (-h.collarWidth) ×ˢ univ) :
    ∀ᶠ r in 𝓝 q,
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd h.completionForm.val r =
        (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1
          (-fillingContactForm σ h.fieldSection).symplectization).val
            r :=
  Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq)
    h.mpullback_completionEnd_completionForm

private theorem eventually_mfderiv_completionEnd_apply
    {q : ℝ × (𝓡∂ (n + 1)).boundary W} (hq : q ∈ Ioi (-h.collarWidth) ×ˢ univ) :
    ∀ᶠ r in 𝓝 q, mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd r
        (Manifold.prodVectorField (constVectorField (1 : ℝ))
          (0 : (x : (𝓡∂ (n + 1)).boundary W) → TangentSpace (𝓡 n) x) r) =
      h.completionField (h.completionEnd r) :=
  Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq) fun _ hr ↦
    h.mfderiv_completionEnd_apply hr

/-- At each point of `W`, the form of the completion restricts to `σ`. -/
theorem mpullback_toCompletion_completionForm_apply (p : W) :
    mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion h.completionForm.val p = σ.val p := by
  rw [← SmoothForm.coe_mpullback _ h.contMDiff_toCompletion,
    h.mpullback_toCompletion_completionForm]

/-- Near each point of the end `(-ε, ∞) × ∂W`, the primitive of the completion is `e^s α`. -/
theorem eventually_mpullback_completionEnd_completionPrimitive
    {q : ℝ × (𝓡∂ (n + 1)).boundary W} (hq : q ∈ Ioi (-h.collarWidth) ×ˢ univ) :
    ∀ᶠ r in 𝓝 q,
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd h.completionPrimitive.val r =
        (fillingContactForm σ h.fieldSection).symplectization.val r :=
  Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq)
    h.mpullback_completionEnd_completionPrimitive

/-- At each point of `W`, the primitive of the completion restricts to `-ι_Y σ`. -/
theorem mpullback_toCompletion_completionPrimitive_apply (p : W) :
    mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion h.completionPrimitive.val p =
      -RoughForm.interior Y σ.val p := by
  have := congrFun
    ((SmoothForm.mpullback_eq_iff _).1 h.mpullback_toCompletion_completionPrimitive) p
  simpa only [SmoothBundleForm.neg_apply, SmoothTwoForm.coe_interiorₗ,
    IsStrongFilling.coe_fieldSection] using this

private theorem isClosed_completionForm : h.completionForm.IsClosed := by
  rw [SmoothForm.isClosed_def]
  funext z
  rcases h.exists_completionEnd_or_toCompletion z with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ((h.isLocalDiffeomorphOn_completionEnd ⟨q, hq⟩).mextDeriv_apply_eq_iff (by simp)
      ((h.completionForm.contMDiff _).of_le (by simp)) (ψ := 0)).2 (by
        rw [mextDeriv_congr_of_eventuallyEq
          (h.eventually_mpullback_completionEnd_completionForm hq), map_zero]
        exact congrFun ((SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_mextDerivₗ _)) q)
  · exact ((h.isLocalDiffeomorphAt_toCompletion hp).mextDeriv_apply_eq_iff (by simp)
      ((h.completionForm.contMDiff _).of_le (by simp)) (ψ := 0)).2 (by
        rw [mextDeriv_congr_of_eventuallyEq
          (Filter.Eventually.of_forall h.mpullback_toCompletion_completionForm_apply),
          map_zero]
        exact congrFun ((SmoothForm.isClosed_def _).1 h.isSymplectic.isClosed) p)

private theorem isNondegenerate_completionForm : h.completionForm.IsNondegenerate := by
  refine SmoothTwoForm.isNondegenerate_def.2 fun z ↦ ?_
  rcases h.exists_completionEnd_or_toCompletion z with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_isInvertible_mfderiv
      ((h.isLocalDiffeomorphOn_completionEnd ⟨q, hq⟩).isInvertible_mfderiv (by simp))
      (h.mpullback_completionEnd_completionForm q hq)).2
      ((SmoothForm.isContactForm_neg_iff.2 h.isContactForm_fillingContactForm
        ).isSymplectic_mextDerivₗ_symplectization.isNondegenerate.nondegenerate_bilinFormAt q)
  · exact (SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_isInvertible_mfderiv
      ((h.isLocalDiffeomorphAt_toCompletion hp).isInvertible_mfderiv (by simp))
      (h.mpullback_toCompletion_completionForm_apply p)).2
      (h.isSymplectic.isNondegenerate.nondegenerate_bilinFormAt p)

/-- The form `ω̂` of the completion is symplectic. -/
theorem isSymplectic_completionForm : h.completionForm.IsSymplectic :=
  ⟨h.isClosed_completionForm, h.isNondegenerate_completionForm⟩

/-- On the end `(-ε, ∞) × ∂W`, the field `Ŷ` is a Liouville field of `ω̂`. -/
theorem mlieDerivForm_completionField_completionEnd {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : q ∈ Ioi (-h.collarWidth) ×ˢ univ) :
    mlieDerivForm h.completionField h.completionForm.val (h.completionEnd q) =
      h.completionForm.val (h.completionEnd q) := by
  have hL := congrFun (isLiouvilleVectorField_iff.1
    (SmoothForm.isLiouvilleVectorField_symplectization
      (-fillingContactForm σ h.fieldSection))) q
  rw [← mextDerivₗ_apply] at hL
  exact ((h.isLocalDiffeomorphOn_completionEnd ⟨q, hq⟩).mlieDerivForm_apply_eq_iff
    (by simp) ((h.completionForm.contMDiff _).of_le (by simp))
    (SmoothForm.mdifferentiableAt _ q) (h.eventually_mpullback_completionEnd_completionForm hq)
    (Manifold.contMDiff_prodVectorField_constVectorField_zero 1 q)
    ((h.contMDiff_completionField _).of_le (by simp))
    (h.eventually_mfderiv_completionEnd_apply hq)).2
    (by rw [h.mpullback_completionEnd_completionForm q hq]; exact hL)

/-- The field `Ŷ` of the completion satisfies `L_Ŷ ω̂ = ω̂` at each point of the image of the set
`U` on which `Y` is Liouville and of the end `(0, ∞) × ∂W`. -/
theorem mlieDerivForm_completionField_of_mem {z : h.Completion}
    (hz : z ∈ h.toCompletion '' U ∪ h.completionEnd '' (Ioi 0 ×ˢ univ)) :
    mlieDerivForm h.completionField h.completionForm.val z = h.completionForm.val z := by
  rcases h.exists_completionEnd_or_toCompletion z with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
  · exact h.mlieDerivForm_completionField_completionEnd hq
  obtain ⟨p', hp', hpp'⟩ | hpE := hz
  · rw [h.injective_toCompletion hpp'] at hp'
    exact ((h.isLocalDiffeomorphAt_toCompletion hp).mlieDerivForm_apply_eq_iff
      (by simp) ((h.completionForm.contMDiff _).of_le (by simp)) (σ.mdifferentiableAt p)
      (Filter.Eventually.of_forall h.mpullback_toCompletion_completionForm_apply)
      ((h.isOutwardPointingField.contMDiff p).of_le (by simp))
      ((h.contMDiff_completionField _).of_le (by simp))
      (Filter.Eventually.of_forall h.mfderiv_toCompletion_apply)).2
      (by rw [h.mpullback_toCompletion_completionForm_apply]; exact h.mlieDerivForm_eq p hp')
  · exact absurd hpE (Set.disjoint_left.1 h.disjoint_range_toCompletion_completionEnd_image
      ⟨p, rfl⟩)

/-- The field `Ŷ` and the primitive `λ̂` of the completion satisfy `ι_Ŷ ω̂ = -λ̂`. -/
theorem interior_completionField_completionForm :
    RoughForm.interior h.completionField h.completionForm.val = (-h.completionPrimitive).val := by
  funext z
  rcases h.exists_completionEnd_or_toCompletion z with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [(h.isLocalDiffeomorphOn_completionEnd ⟨q, hq⟩).interior_apply_eq_iff (by simp)
      (h.mfderiv_completionEnd_apply hq)]
    have hι := congrFun (SmoothForm.interior_mextDeriv_symplectization
      (-fillingContactForm σ h.fieldSection)) q
    ext v
    rw [RoughForm.interior_apply, h.mpullback_completionEnd_completionForm q hq,
      mextDerivₗ_apply, ← RoughForm.interior_apply, hι, NegMemClass.coe_neg, map_neg,
      Pi.neg_apply, h.mpullback_completionEnd_completionPrimitive q hq,
      SmoothForm.symplectization_neg]
    simp
  · rw [(h.isLocalDiffeomorphAt_toCompletion hp).interior_apply_eq_iff (by simp)
      (h.mfderiv_toCompletion_apply p)]
    ext v
    rw [RoughForm.interior_apply, h.mpullback_toCompletion_completionForm_apply,
      NegMemClass.coe_neg, map_neg, Pi.neg_apply,
      h.mpullback_toCompletion_completionPrimitive_apply]
    simp [RoughForm.interior_apply]

/-! ### The completion of a Liouville domain -/

/-- For a Liouville domain, the primitive `λ̂` of the completion satisfies `dλ̂ = -ω̂`. -/
theorem mextDerivₗ_completionPrimitive (h : IsStrongFilling σ univ Y) :
    mextDerivₗ (𝓡 (n + 1)) 1 h.completionPrimitive = -h.completionForm := by
  refine SmoothForm.mextDerivₗ_eq_iff.2 (funext fun z ↦ ?_)
  rw [NegMemClass.coe_neg]
  rcases h.exists_completionEnd_or_toCompletion z with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [(h.isLocalDiffeomorphOn_completionEnd ⟨q, hq⟩).mextDeriv_apply_eq_iff (by simp)
      ((h.completionPrimitive.contMDiff _).of_le (by simp)),
      map_neg, Pi.neg_apply,
      mextDeriv_congr_of_eventuallyEq (h.eventually_mpullback_completionEnd_completionPrimitive hq),
      h.mpullback_completionEnd_completionForm q hq, mextDerivₗ_apply,
      SmoothForm.symplectization_neg, NegMemClass.coe_neg, mextDeriv_neg, Pi.neg_apply, neg_neg]
  · have hprim : mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) h.toCompletion h.completionPrimitive.val =
        -RoughForm.interior Y σ.val :=
      funext h.mpullback_toCompletion_completionPrimitive_apply
    rw [(h.isLocalDiffeomorphAt_toCompletion hp).mextDeriv_apply_eq_iff (by simp)
      ((h.completionPrimitive.contMDiff _).of_le (by simp)),
      map_neg, Pi.neg_apply, hprim, mextDeriv_neg,
      Pi.neg_apply, h.mpullback_toCompletion_completionForm_apply,
      ← mlieDerivForm_eq_mextDeriv_interior_apply (σ.mdifferentiableAt p)
        ((h.isOutwardPointingField.contMDiff p).mdifferentiableAt (by simp))
        (congrFun ((SmoothForm.isClosed_def _).1 h.isSymplectic.isClosed) p),
      h.mlieDerivForm_eq p trivial]

/-- For a Liouville domain, the field `Ŷ` of the completion is a Liouville field of `ω̂`. -/
theorem isLiouvilleVectorField_completionField (h : IsStrongFilling σ univ Y) :
    IsLiouvilleVectorField h.completionForm.val h.completionField :=
  isLiouvilleVectorField_iff.2 <| funext fun z ↦
    h.mlieDerivForm_completionField_of_mem (by
      rw [image_univ, h.range_toCompletion_union]
      exact mem_univ z)

/-! ### The milestone -/

/-- **Completion of a strong filling.** The completion `Ŵ` of a strong filling `(W, σ, U, Y)`,
with the boundary contact form `α`, has the following properties.

* Its form `ω̂` is symplectic, restricts to `σ` on `W`, and is `-d(e^s α)` on the end
  `[0, ∞) × ∂W`.
* `Ŵ` is the disjoint union of `W` and of the open end `(0, ∞) × ∂W`.
* The end is attached along the Liouville collar: for some `ε > 0`, the lines
  `s ↦ Φ (s, x)` are the integral curves of `Y` on `(-ε, 0]` ending at the boundary points,
  the point `(s, x)` of the end is `Φ (s, x)` for `s ∈ (-ε, 0]`, and `Φ` pulls `σ` back to
  `-d(e^s α)` on `(-ε, 0) × ∂W`.
* On the end `[0, ∞) × ∂W`, the field `Ŷ` is the image of `∂_s` and is a Liouville field of
  `ω̂`.
* The field `Ŷ` and the primitive `λ̂` satisfy `ι_Ŷ ω̂ = -λ̂` on all of `Ŵ`.
* If `U` is all of `W` (a Liouville domain), the primitive `λ̂` restricts to `λ = -ι_Y σ` on `W`
  and is `e^s α` on the end, and `dλ̂ = -ω̂`.

Milestone: *Completion of a strong filling*. -/
theorem isSymplectic_completionForm_and_extends :
    h.completionForm.IsSymplectic ∧
      SmoothForm.mpullback h.toCompletion h.contMDiff_toCompletion h.completionForm = σ ∧
      (∀ p ∈ Ici 0 ×ˢ univ,
        mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd h.completionForm.val p =
          (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1
            (-fillingContactForm σ h.fieldSection).symplectization).val
              p) ∧
      range h.toCompletion ∪ h.completionEnd '' (Ioi 0 ×ˢ univ) = univ ∧
      Disjoint (range h.toCompletion) (h.completionEnd '' (Ioi 0 ×ˢ univ)) ∧
      0 < h.collarWidth ∧
      (∀ x, IsMIntegralCurveOn (fun s ↦ h.collarFlow (s, x)) Y (Ioc (-h.collarWidth) 0)) ∧
      (∀ x, h.collarFlow (0, x) = x) ∧
      (∀ s ∈ Ioc (-h.collarWidth) 0, ∀ x,
        h.completionEnd (s, x) = h.toCompletion (h.collarFlow (s, x))) ∧
      (∀ p ∈ Ioo (-h.collarWidth) 0 ×ˢ univ,
        mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) h.collarFlow σ.val p =
          (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1
            (-fillingContactForm σ h.fieldSection).symplectization).val
              p) ∧
      (∀ q ∈ Ici 0 ×ˢ univ,
        mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd q
            (Manifold.prodVectorField (constVectorField (1 : ℝ))
              (0 : (x : (𝓡∂ (n + 1)).boundary W) → TangentSpace (𝓡 n) x) q) =
          h.completionField (h.completionEnd q) ∧
        mlieDerivForm h.completionField h.completionForm.val (h.completionEnd q) =
          h.completionForm.val (h.completionEnd q)) ∧
      RoughForm.interior h.completionField h.completionForm.val = (-h.completionPrimitive).val ∧
      (U = univ →
        SmoothForm.mpullback h.toCompletion h.contMDiff_toCompletion h.completionPrimitive =
            -σ.interiorₗ h.fieldSection ∧
          (∀ p ∈ Ici 0 ×ˢ univ,
            mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd h.completionPrimitive.val p =
              (fillingContactForm σ h.fieldSection).symplectization.val
                p) ∧
          mextDerivₗ (𝓡 (n + 1)) 1 h.completionPrimitive = -h.completionForm) := by
  have hend {p : ℝ × (𝓡∂ (n + 1)).boundary W} (hp : p ∈ Ici 0 ×ˢ univ) :
      p ∈ Ioi (-h.collarWidth) ×ˢ univ :=
    ⟨lt_of_lt_of_le (neg_lt_zero.2 h.collarWidth_pos) hp.1, trivial⟩
  refine ⟨h.isSymplectic_completionForm, h.mpullback_toCompletion_completionForm,
    fun p hp ↦ h.mpullback_completionEnd_completionForm p (hend hp), h.range_toCompletion_union,
    h.disjoint_range_toCompletion_completionEnd_image, h.collarWidth_pos,
    h.isMIntegralCurveOn_collarFlow, h.collarFlow_zero,
    fun s hs x ↦ h.completionEnd_eq_toCompletion hs x, h.mpullback_collarFlow,
    fun q hq ↦ ⟨h.mfderiv_completionEnd_apply (hend hq),
      h.mlieDerivForm_completionField_completionEnd (hend hq)⟩,
    h.interior_completionField_completionForm, fun hU ↦ ?_⟩
  subst hU
  exact ⟨h.mpullback_toCompletion_completionPrimitive,
    fun p hp ↦ h.mpullback_completionEnd_completionPrimitive p (hend hp),
    h.mextDerivₗ_completionPrimitive⟩

end IsStrongFilling

end SymplecticGeometry

end
