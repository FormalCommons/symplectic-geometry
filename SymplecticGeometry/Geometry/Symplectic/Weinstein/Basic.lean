/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Local
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Filling
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.IntegralCurve.Interior
public import TauCeti.Geometry.Manifold.RegularValue.NormSq
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import SymplecticGeometry.Topology.Order.Sublevel
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Symplectic.Liouville.Sublevel
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Geometry.Manifold.Flow.Complete
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelInterior
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.LieDeriv
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Topology.Maps.Proper
import SymplecticGeometry.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Morse.NormSq
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Topology.Maps.Proper.Metric
import TauCeti.Geometry.Manifold.Morse.Interior
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Weinstein structures

A *Weinstein structure* on a boundaryless manifold `M` is a triple `(ω, X, f)`: a symplectic
form `ω`, a smooth complete Liouville vector field `X` of `ω` (so `L_X ω = ω`), and a proper
generalized Morse function `f : M → ℝ`, bounded below, for which `X` is gradient-like in the
quantitative sense of `IsGradientLike`. The primitive `λ = ι_X ω` is not part of the data:
it satisfies `dλ = ω` (`SymplecticGeometry.IsWeinsteinStructure.mextDeriv_interior`).

A *Weinstein domain* `(W, σ, Y, f)` lives on a manifold `W` with boundary over the
half-space `𝓡∂ (n + 1)`: `(σ, Y)` is a Liouville domain (`SymplecticGeometry.IsStrongFilling` with
the field Liouville on all of `W`), and `f` is smooth, constant equal to `c` on `∂W`, below `c`
elsewhere, and increasing along `Y` at the boundary; on the interior of `W`, as a boundaryless
manifold over `ℝⁿ⁺¹`, `f` is generalized Morse and `Y` gradient-like for it. A Weinstein
domain is compact; the predicate leaves that to the instance `CompactSpace W`, which the
results that need it take.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure`: the predicate on a triple `(ω, X, f)`, with
  `SymplecticGeometry.isWeinsteinStructure_iff`.
* `SymplecticGeometry.IsWeinsteinStructure.sublevelOpens`: the open sublevel `{f < c}` of a
  Weinstein structure, monotone in `c`, with `sublevelOpens_mem_nhds` and
  `sublevelOpens_mem_nhdsSet`.
* `SymplecticGeometry.IsWeinsteinStructure.fieldSection`: the field `X`, as a smooth section of
  the tangent bundle.
* `SymplecticGeometry.IsWeinsteinStructure.mextDeriv_interior`: `d(ι_X ω) = ω`; and
  `SymplecticGeometry.IsWeinsteinStructure.mextDerivₗ_eq_of_val_eq_interior`: the same for a
  smooth one-form equal to `ι_X ω` at every point, and
  `SymplecticGeometry.IsWeinsteinStructure.mextDerivₗ_interiorₗ_fieldSection`: the same for the
  bundled `ι_X ω`.
* `SymplecticGeometry.IsWeinsteinStructure.isSmoothForm_interior`: `ι_X ω` is a smooth form.
* `SymplecticGeometry.IsWeinsteinStructure.comp`: `(ω, X, h ∘ f)` is a Weinstein structure for a
  smooth `h` with `h' > 0` on the values of `f`, as long as `h ∘ f` stays proper and bounded
  below.
* `SymplecticGeometry.IsWeinsteinStructure.comp_of_tendsto_atTop`: the case of an `h` with
  `h' > 0` everywhere that tends to infinity at infinity, where both conditions hold.
* `SymplecticGeometry.isWeinsteinStructure_add_const_iff`: `(ω, X, f + c)` is a Weinstein
  structure exactly when `(ω, X, f)` is one, by the case `h = (· + c)` of the previous item, and
  `SymplecticGeometry.isWeinsteinStructure_sub_const_iff`, the same for `f - c`.
* `SymplecticGeometry.IsWeinsteinStructure.smul`: `(a • ω, X, f)` is a Weinstein structure for
  every real constant `a ≠ 0`.
* `SymplecticGeometry.IsWeinsteinStructure.of_eqOn_compl`: `(ω, Y, g)` is a Weinstein structure
  for a smooth Liouville field `Y` that equals `X` off a compact set and a smooth `g` that equals
  `f` off a compact set, for which `Y` is gradient-like, and whose critical points in that set are
  nondegenerate or birth–death; properness off the compact set is `IsProperMap.congr_cocompact`,
  and completeness is `TauCeti.IsCompleteVectorField.of_eqOn_compl`.
* `SymplecticGeometry.IsWeinsteinStructure.of_eqOn_compl_of_eventuallyEq_comp`: the case of the
  field `X` and a `g` that equals, near each of its critical points, a Weinstein function `h ∘ f`
  with `h` strictly monotone and the identity off `(a, b)`; then the regular values of `f` outside
  `(a, b)` are regular for `g`.
* `SymplecticGeometry.IsWeinsteinStructure.of_forall_eventuallyEq`: a complete field and a
  function, within a uniform distance of `f`, that agree near each point with a Weinstein
  structure with the form `ω` make one with `ω`; each condition but completeness is local or
  follows from the bound (`IsProperMap.of_dist_le`).
* `SymplecticGeometry.IsWeinsteinStructure.pullback`: a diffeomorphism `Φ : M' → M`, where `M'`
  may have another model, pulls a Weinstein structure `(ω, X, f)` back to `(Φ^* ω, Φ^* X, f ∘ Φ)`.
* `SymplecticGeometry.IsWeinsteinStructure.of_subsingleton` and
  `SymplecticGeometry.IsWeinsteinStructure.of_subsingleton_of_finite`: on a manifold modelled on a
  zero-dimensional space, any form and any field, with a proper function bounded below, or with
  any function when the manifold is finite, form a Weinstein structure.
* `SymplecticGeometry.isWeinsteinStructure_constSmooth_norm_sq`: a linear symplectic form on a real
  inner product space of finite dimension, with the radial field `x ↦ x / 2` and the function
  `x ↦ ‖x‖ ^ 2`, is a Weinstein structure; for instance `ℂⁿ` with its standard form and `|z|²`.
  The function is Morse by `SymplecticGeometry.isMorse_modelSpace_norm_sq`.
* `SymplecticGeometry.IsWeinsteinDomain`: the predicate on `(σ, Y, f, c)`, with
  `SymplecticGeometry.isWeinsteinDomain_iff`.
* `SymplecticGeometry.IsWeinsteinDomain.le`,
  `SymplecticGeometry.IsWeinsteinDomain.preimage_singleton_eq_boundary` and
  `SymplecticGeometry.IsWeinsteinDomain.level_unique`: `f ≤ c`, the boundary is the level
  `f ⁻¹' {c}`, and `f` determines `c` when the boundary is nonempty.
* `SymplecticGeometry.IsWeinsteinDomain.criticalPoints_subset_interior`,
  `SymplecticGeometry.IsWeinsteinDomain.finite_criticalPoints` and
  `SymplecticGeometry.IsWeinsteinDomain.finite_criticalPoints_interior`: the critical points of
  `f` are interior points, and there are finitely many of them, also for `f` on the interior.
* `SymplecticGeometry.IsWeinsteinStructure.isCompact_preimage_Iic`,
  `SymplecticGeometry.IsWeinsteinStructure.isCompact_preimage_Icc` and
  `SymplecticGeometry.IsWeinsteinStructure.compactSpace_sublevel`: the sets `f ⁻¹' Iic c` and
  `f ⁻¹' Icc a b` of a Weinstein structure are compact, for all values `a`, `b`, `c`.
* `SymplecticGeometry.isWeinsteinDomain_scalarRegularSublevel_of_subset`: at a regular value `c`
  of a smooth `f`, the sublevel `{f ≤ c}` with the pulled-back form and field is a Weinstein
  domain when the conditions of a Weinstein structure, other than completeness of the field and
  properness and boundedness of the function, hold on an open set that contains the sublevel.
* `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel`: the case of a
  Weinstein structure, with the open set `M`.
* `SymplecticGeometry.isWeinsteinDomain_norm_sq_le_one`: the closed unit ball of a symplectic
  inner product space is a Weinstein domain.

## Implementation notes

As in Cieliebak–Eliashberg, the field is part of the data, and not an existential, since the
gradient-like condition and Weinstein homotopies both mention it. The function is a plain
`M → ℝ`, the representation that `SymplecticGeometry.IsSteinFunction` uses.

For the pull-back, the form stays symplectic by
`TauCeti.SmoothTwoForm.IsSymplectic.isSymplectic_mpullback_of_isLocalDiffeomorph`, and the field
stays Liouville by `TauCeti.IsLiouvilleVectorField.mpullback`, since `dΦ` carries it to `X`.
The field stays complete because `Φ⁻¹` carries `X` to it
(`Diffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`,
`MDifferentiable.isCompleteVectorField_of_surjective`); the function and the field remain
generalized Morse and gradient-like by
`SymplecticGeometry.IsGeneralizedMorse.comp_isLocalDiffeomorph` and `IsGradientLike.mpullback`.

In the example, the radial field `x / 2` is Liouville for the constant form by
`TauCeti.SymplecticForm.isLiouvilleVectorField_constSmooth` with `A = 2⁻¹ • id`, which satisfies
`ω (A u) v + ω u (A v) = ω u v`. The origin is the only critical point of `‖x‖ ^ 2`, and it is
nondegenerate, by `TauCeti.fderiv_norm_sq_eq_zero_iff` and
`TauCeti.isNondegenerateCriticalPoint_norm_sq`. The
field `x / 2` is a quarter of the gradient `2 x` of `‖x‖ ^ 2` for the flat metric
`riemannianMetricVectorSpace` (`TauCeti.Manifold.fromTangentSpace_mgradient_norm_sq_model_space`),
so it is gradient-like by `isGradientLike_mgradient` and `IsGradientLike.smul`.

For a Weinstein domain the interior of `W` is Tau Ceti's charted interior
`(𝓡∂ (n + 1)).interior W` (`ModelWithCorners.instChartedSpaceInterior`), whose charts are the
extended charts of `W`; its tangent spaces and those of `W` are both `ℝⁿ⁺¹`, so `Y` restricts
to it without change. Compactness of `W` is an instance argument rather than a field, as in
`SymplecticGeometry.IsStrongFilling.isLiouvilleCompletion_completion`. The derivative of
`f` along `Y` is positive on `∂W`, so the critical points of `f` are interior points; they form a
closed, hence compact, subset of `W`. The inclusion of the interior is a local diffeomorphism
(`ModelWithCorners.isLocalDiffeomorph_subtypeVal_interior`), so they are critical points of the
restriction of `f`, in a compact subset of the interior, and so finitely many by
`SymplecticGeometry.IsGeneralizedMorse.finite_criticalPoints_inter`.

A regular sublevel `W = {f ≤ c}` is a Weinstein domain as soon as the conditions hold on an open
set `U` that contains it, the field being gradient-like for `f` on the open submanifold `U`.
Tau Ceti's `TauCeti.boundary_scalarRegularSublevel` and `TauCeti.interior_scalarRegularSublevel`
identify `∂W` with the level and the interior with `{f < c}`. The value `c` stays regular for the
restriction of `f` to `U` (`IsRegularValue.restrict`), so the field increases `f` along the level
(`IsGradientLike.mvfderiv_apply_pos_of_isRegularValue`), and the field on `U` and on `M` agree
there. This gives the boundary condition and, through
`SymplecticGeometry.isStrongFilling_scalarRegularSublevel_of_subset`, the Liouville domain. On the
interior, the inclusion `Φ` into `M` is a local diffeomorphism
(`TauCeti.isLocalDiffeomorph_coe_interior_scalarRegularSublevel`), whose differential is that of
the inclusion of `W` (`ModelWithCorners.mfderiv_comp_subtypeVal_interior`). It factors through a
map `Ψ` into `U`, again a local diffeomorphism (`IsLocalDiffeomorph.subtypeVal_comp_iff`) with
the same differential (`TauCeti.Manifold.mfderiv_subtype_val_comp_apply`). So the restricted
function is generalized Morse by `SymplecticGeometry.isGeneralizedMorse_comp_of_isLocalDiffeomorph`
along `Φ`, and the restricted field is gradient-like by `IsGradientLike.mpullback` along `Ψ`. For a
Weinstein structure, `U` is all of `M`, and `IsGradientLike.restrict` gives the field on it.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Definition 7.4.5 (Weinstein manifolds and domains)
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Definition 11.10, for Weinstein manifolds and domains, with a Morse function and a field
  gradient-like in the sense of (9.9) in §9.3. The book admits birth-death critical points only
  inside homotopies (Remark 11.11 (ii), Definition 11.19); `IsGeneralizedMorse` admits them in
  every structure. In (9.9) `δ` is a constant, while `IsGradientLike` lets it be a positive
  continuous function; the two agree on compact sets and differ only near infinitely many zeros of
  the field (entry *Cieliebak–Eliashberg's gradient-like condition with a constant* in
  `ERRATA.md`). The paragraph after Definition 11.10 exhausts a Weinstein manifold by its
  regular sublevels, which are Weinstein domains. Example 11.12 (1) is the radial structure on
  `ℂⁿ`, with the function `|z|² / 4` in place of `|z|²`
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]

/-- A **Weinstein structure** on `M` is a triple `(ω, X, f)` of a symplectic form `ω`, a smooth
complete Liouville vector field `X` of `ω`, and a proper generalized Morse function `f`, bounded
below, for which `X` is gradient-like. -/
structure IsWeinsteinStructure (ω : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) : Prop where
  /-- The form is symplectic. -/
  isSymplectic : ω.IsSymplectic
  /-- The vector field is smooth. -/
  contMDiff_field : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X)
  /-- The vector field is a Liouville field of the form: `L_X ω = ω`. -/
  isLiouvilleVectorField : IsLiouvilleVectorField ω.val X
  /-- The vector field is complete. -/
  isCompleteVectorField : IsCompleteVectorField X
  /-- The function is proper. -/
  isProperMap : IsProperMap f
  /-- The function is bounded below. -/
  bddBelow : BddBelow (range f)
  /-- The function is a generalized Morse function. -/
  isGeneralizedMorse : IsGeneralizedMorse E f
  /-- The vector field is gradient-like for the function. -/
  isGradientLike : IsGradientLike f X

variable {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

/-- The conditions of `SymplecticGeometry.IsWeinsteinStructure`, as a conjunction. -/
theorem isWeinsteinStructure_iff :
    IsWeinsteinStructure ω X f ↔
      ω.IsSymplectic ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X) ∧
        IsLiouvilleVectorField ω.val X ∧ IsCompleteVectorField X ∧ IsProperMap f ∧
          BddBelow (range f) ∧ IsGeneralizedMorse E f ∧ IsGradientLike f X :=
  ⟨fun h ↦ ⟨h.isSymplectic, h.contMDiff_field, h.isLiouvilleVectorField, h.isCompleteVectorField,
      h.isProperMap, h.bddBelow, h.isGeneralizedMorse, h.isGradientLike⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩

namespace IsWeinsteinStructure

/-- The open sublevel `{f < c}` of the function `f` of a Weinstein structure `(ω, X, f)`. -/
noncomputable def sublevelOpens (hW : IsWeinsteinStructure ω X f) (c : ℝ) :
    TopologicalSpace.Opens M :=
  hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c

theorem sublevelOpens_def (hW : IsWeinsteinStructure ω X f) (c : ℝ) :
    hW.sublevelOpens c = hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c :=
  (rfl)

@[simp]
theorem coe_sublevelOpens (hW : IsWeinsteinStructure ω X f) (c : ℝ) :
    (hW.sublevelOpens c : Set M) = f ⁻¹' Iio c := by
  rw [sublevelOpens_def, Continuous.coe_sublevelOpens]

@[simp]
theorem mem_sublevelOpens (hW : IsWeinsteinStructure ω X f) {c : ℝ} {x : M} :
    x ∈ hW.sublevelOpens c ↔ f x < c := by
  rw [sublevelOpens_def, Continuous.mem_sublevelOpens]

/-- The open sublevel `{f < c}` of a Weinstein structure grows with the level `c`. -/
theorem sublevelOpens_mono (hW : IsWeinsteinStructure ω X f) : Monotone hW.sublevelOpens :=
  fun _ _ hcd ↦ by
    rw [hW.sublevelOpens_def, hW.sublevelOpens_def]
    exact hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens_mono hcd

open scoped Topology in
/-- The open sublevel `{f < c}` of a Weinstein structure is a neighbourhood of each point where
`f < c`. -/
theorem sublevelOpens_mem_nhds (hW : IsWeinsteinStructure ω X f) {c : ℝ} {x : M}
    (hx : f x < c) : (hW.sublevelOpens c : Set M) ∈ 𝓝 x := by
  rw [sublevelOpens_def]
  exact hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens_mem_nhds hx

open scoped Topology in
/-- The open sublevel `{f < c}` of a Weinstein structure is a neighbourhood of each set on which
`f < c`. -/
theorem sublevelOpens_mem_nhdsSet (hW : IsWeinsteinStructure ω X f) {c : ℝ} {s : Set M}
    (hs : ∀ x ∈ s, f x < c) : (hW.sublevelOpens c : Set M) ∈ 𝓝ˢ s := by
  rw [sublevelOpens_def]
  exact hW.isGeneralizedMorse.contMDiff.continuous.sublevelOpens_mem_nhdsSet hs

/-- The vector field `X` of a Weinstein structure `(ω, X, f)`, as a smooth section of the
tangent bundle. -/
def fieldSection (hW : IsWeinsteinStructure ω X f) :
    Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯ :=
  ⟨X, hW.contMDiff_field⟩

@[simp]
theorem coe_fieldSection (hW : IsWeinsteinStructure ω X f) : ⇑hW.fieldSection = X :=
  (rfl)

/-- The vector field of a Weinstein structure, as a section of the tangent bundle, is
differentiable at every point. -/
theorem mdifferentiableAt_field (hW : IsWeinsteinStructure ω X f) (p : M) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p :=
  (hW.contMDiff_field p).mdifferentiableAt (by simp)

/-- The one-form `λ = ι_X ω` of a Weinstein structure is a primitive of `ω`: `dλ = ω`. -/
theorem mextDeriv_interior (hW : IsWeinsteinStructure ω X f) :
    mextDeriv (RoughForm.interior X ω.val) = ω.val :=
  (isLiouvilleVectorField_iff_mextDeriv_interior_eq ω.mdifferentiable
    (hW.contMDiff_field.mdifferentiable (by simp))
    ((SmoothForm.isClosed_def _).1 hW.isSymplectic.isClosed)).1
    hW.isLiouvilleVectorField

/-- The one-form `λ = ι_X ω` of a Weinstein structure is smooth. -/
theorem isSmoothForm_interior (hW : IsWeinsteinStructure ω X f) :
    IsSmoothForm 𝓘(ℝ, E) (⊤ : ℕ∞) (RoughForm.interior X ω.val) :=
  (ω.isSmoothForm.of_le (by simp)).interior hW.contMDiff_field

/-- For a Weinstein structure `(ω, X, f)`, a smooth one-form equal to `ι_X ω` at every point is
a primitive of `ω`: its exterior derivative is `ω`. -/
theorem mextDerivₗ_eq_of_val_eq_interior (hW : IsWeinsteinStructure ω X f)
    {α : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hα : ∀ x, α.val x = RoughForm.interior X ω.val x) :
    mextDerivₗ 𝓘(ℝ, E) 1 α = ω :=
  SmoothForm.mextDerivₗ_eq_iff.2 <| by rw [funext hα, hW.mextDeriv_interior]

/-- The interior product `ι_X ω` of a Weinstein structure `(ω, X, f)`, a smooth one-form, is a
primitive of `ω`. -/
theorem mextDerivₗ_interiorₗ_fieldSection (hW : IsWeinsteinStructure ω X f) :
    mextDerivₗ 𝓘(ℝ, E) 1 (ω.interiorₗ hW.fieldSection) = ω :=
  hW.mextDerivₗ_eq_of_val_eq_interior fun _ ↦ by
    rw [SmoothTwoForm.coe_interiorₗ, coe_fieldSection]

/-- Reparametrizing the function of a Weinstein structure `(ω, X, f)` by a smooth `h : ℝ → ℝ`
with `h' > 0` at every value of `f` gives a Weinstein structure `(ω, X, h ∘ f)`, as long as
`h ∘ f` is proper and bounded below. -/
theorem comp (hW : IsWeinsteinStructure ω X f) {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hpos : ∀ x, 0 < deriv h (f x)) (hp : IsProperMap (h ∘ f)) (hb : BddBelow (range (h ∘ f))) :
    IsWeinsteinStructure ω X (h ∘ f) where
  isSymplectic := hW.isSymplectic
  contMDiff_field := hW.contMDiff_field
  isLiouvilleVectorField := hW.isLiouvilleVectorField
  isCompleteVectorField := hW.isCompleteVectorField
  isProperMap := hp
  bddBelow := hb
  isGeneralizedMorse := hW.isGeneralizedMorse.comp hh hpos
  isGradientLike := hW.isGradientLike.comp (hW.isGeneralizedMorse.contMDiff.mdifferentiable
    (by simp)) (hh.of_le (by simp)) hpos

/-- **Reparametrizing the function by an unbounded map.** If `(ω, X, f)` is a Weinstein structure
and `h : ℝ → ℝ` is smooth with positive derivative and tends to infinity at infinity, then
`(ω, X, h ∘ f)` is a Weinstein structure. -/
theorem comp_of_tendsto_atTop (hW : IsWeinsteinStructure ω X f) {h : ℝ → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hh' : ∀ y, 0 < deriv h y)
    (hht : Filter.Tendsto h Filter.atTop Filter.atTop) : IsWeinsteinStructure ω X (h ∘ f) :=
  hW.comp hh (fun x ↦ hh' (f x))
    (hW.isProperMap.comp_of_tendsto_atTop hW.bddBelow hh.continuous hht)
    (hW.bddBelow.range_comp_left (strictMono_of_deriv_pos hh').monotone)

/-- **Changing the field and the function of a Weinstein structure on compact sets.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold. Let `Y` be a smooth Liouville field
of `ω` equal to `X` off a compact set `L`, and `g` a smooth function equal to `f` off a compact
set `K`, for which `Y` is gradient-like, and whose critical points in `K` are nondegenerate or
centres of birth–death charts. Then `(ω, Y, g)` is a Weinstein structure. -/
theorem of_eqOn_compl [T2Space M] (hW : IsWeinsteinStructure ω X f)
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {g : M → ℝ} {K L : Set M} (hK : IsCompact K)
    (hL : IsCompact L) (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% Y))
    (hYω : IsLiouvilleVectorField ω.val Y) (hYX : EqOn Y X Lᶜ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) g) (hgY : IsGradientLike g Y) (hfg : EqOn g f Kᶜ)
    (hcrit : ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) g →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) g x ∨ Nonempty (BirthDeathChart E g x)) :
    IsWeinsteinStructure ω Y g := by
  refine ⟨hW.isSymplectic, hY, hYω,
    hW.isCompleteVectorField.of_eqOn_compl (hW.contMDiff_field.of_le (by simp))
      (hY.of_le (by simp)) hL hYX, ?_, ?_,
    hW.isGeneralizedMorse.of_eqOn_compl hK.isClosed hg hfg hcrit, hgY⟩
  · exact hW.isProperMap.congr_cocompact hg.continuous
      (Filter.eventuallyEq_of_mem hK.compl_mem_cocompact hfg)
  · exact hW.bddBelow.range_of_eqOn_compl hK hg.continuous.continuousOn hfg

open scoped Topology in
/-- **Changing the function on a compact set, by reparametrizations near the critical points.**
Let `(ω, X, f)` and `(ω, X, f₀)` be Weinstein structures on a Hausdorff manifold, and `g` a smooth
function equal to `f₀` off a compact set, with `X` gradient-like for `g`. Suppose that near each
critical point of `g`, `g = h ∘ f` for a strictly monotone `h` that is the identity off `(a, b)`
and such that `(ω, X, h ∘ f)` is a Weinstein structure. Then `(ω, X, g)` is a Weinstein
structure, and every regular value of `f` outside `(a, b)` is a regular value of `g`. -/
theorem of_eqOn_compl_of_eventuallyEq_comp [T2Space M] (hW : IsWeinsteinStructure ω X f)
    {f₀ : M → ℝ} (hW₀ : IsWeinsteinStructure ω X f₀) {g : M → ℝ} {K : Set M} (hK : IsCompact K)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) g) (hgX : IsGradientLike g X) (hgf₀ : EqOn g f₀ Kᶜ)
    {a b : ℝ} (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) g, ∃ h : ℝ → ℝ, StrictMono h ∧
      (∀ y ∉ Ioo a b, h y = y) ∧ IsWeinsteinStructure ω X (h ∘ f) ∧ g =ᶠ[𝓝 x] h ∘ f) :
    IsWeinsteinStructure ω X g ∧ ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo a b →
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g c := by
  refine ⟨hW₀.of_eqOn_compl hK isCompact_empty hW.contMDiff_field hW.isLiouvilleVectorField
    (eqOn_refl _ _) hg hgX hgf₀ fun x _ hx ↦ ?_, fun c hc hcab ↦ ?_⟩
  · -- Near a critical point, `g` is the Weinstein function `h ∘ f`.
    obtain ⟨h, -, -, hWh, hgh⟩ := hcrit x hx
    exact hWh.isGeneralizedMorse.isManifoldNondegenerateCriticalPoint_or_nonempty_of_eventuallyEq
      hgh hx
  · -- A critical point of `g` with value `c` is one of `f` with value `h⁻¹ c = c`.
    rw [isRegularValue_iff_notMem_image_criticalPoints]
    rintro ⟨x, hxc, hx⟩
    obtain ⟨h, hhm, hhid, hWh, hgh⟩ := hcrit x hxc
    have hcf : f x = c := hhm.injective <| by
      rw [hhid c hcab, ← hx, hgh.eq_of_nhds, Function.comp_apply]
    have hxf : x ∈ criticalPoints 𝓘(ℝ, E) f :=
      (hWh.isGradientLike.criticalPoints_eq hW.isGradientLike).subset
        (hgh.mem_criticalPoints_iff.1 hxc)
    exact (isRegularPoint_iff_notMem_criticalPoints.1 (hc.isRegularPoint hcf)) hxf

/-- **Weinstein structures pull back along diffeomorphisms.** If `(ω, X, f)` is a Weinstein
structure on `M` and `Φ : M' → M` is a diffeomorphism from a manifold `M'` modelled on a
possibly different finite-dimensional real space `E'`, then the pulled-back form `Φ^* ω`, the
pulled-back field `VectorField.mpullback Φ X x = (dΦ_x)⁻¹ (X (Φ x))` and the function `f ∘ Φ` form
a Weinstein structure on `M'`. -/
theorem pullback (hW : IsWeinsteinStructure ω X f)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') (⊤ : ℕ∞) M']
    (Φ : Diffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) M' M (⊤ : ℕ∞)) :
    IsWeinsteinStructure (SmoothForm.mpullback Φ Φ.contMDiff ω)
      (VectorField.mpullback 𝓘(ℝ, E') 𝓘(ℝ, E) Φ X) (f ∘ Φ) := by
  have hsymp : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback Φ Φ.contMDiff ω) :=
    hW.isSymplectic.isSymplectic_mpullback_of_isLocalDiffeomorph Φ.isLocalDiffeomorph
  have hX : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E').tangent (⊤ : ℕ∞)
      (T% (VectorField.mpullback 𝓘(ℝ, E') 𝓘(ℝ, E) Φ X)) :=
    Φ.isLocalDiffeomorph.contMDiff_mpullback hW.contMDiff_field le_rfl
  have hΦX := Φ.mfderiv_apply_mpullback (by simp) X
  refine ⟨hsymp, hX, ?_, ?_, hW.isProperMap.comp Φ.toHomeomorph.isProperMap, ?_,
    hW.isGeneralizedMorse.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph,
    hW.isGradientLike.mpullback Φ.contMDiff fun _ ↦ Φ.isInvertible_mfderiv (by simp)⟩
  · exact hW.isLiouvilleVectorField.mpullback Φ.contMDiff (hW.contMDiff_field.of_le (by simp))
      (hX.mdifferentiable (by simp)) hΦX
  · -- `Φ⁻¹` carries `X` to the pulled-back field, so it carries integral curves to integral curves.
    exact MDifferentiable.isCompleteVectorField_of_surjective
      (Φ.symm.contMDiff.mdifferentiable (by simp)) Φ.symm.surjective
      (Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp) hΦX) hW.isCompleteVectorField
  · simpa [range_comp] using hW.bddBelow

open scoped Topology in
/-- **Weinstein structures from local ones.** Let `(ω, X, f)` be a Weinstein structure on a
Hausdorff manifold, and `(Y, g)` a field and a function that agree near each point with the field
and the function of some Weinstein structure with the form `ω`. If `Y` is complete and `g` lies
within a uniform distance `C` of `f`, then `(ω, Y, g)` is a Weinstein structure. -/
theorem of_forall_eventuallyEq [T2Space M] (hW : IsWeinsteinStructure ω X f)
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {g : M → ℝ}
    (hloc : ∀ x, ∃ (Z : (x : M) → TangentSpace 𝓘(ℝ, E) x) (h : M → ℝ),
      IsWeinsteinStructure ω Z h ∧ Y =ᶠ[𝓝 x] Z ∧ g =ᶠ[𝓝 x] h)
    (hY : IsCompleteVectorField Y) {C : ℝ} (hg : ∀ x, |g x - f x| ≤ C) :
    IsWeinsteinStructure ω Y g := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hYd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% Y) := fun x ↦ by
    obtain ⟨Z, h, hZ, hYZ, -⟩ := hloc x
    exact (hZ.contMDiff_field x).congr_of_eventuallyEq (hYZ.mono fun y hy ↦ by simp only [hy])
  have hgd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) g := fun x ↦ by
    obtain ⟨Z, h, hZ, -, hgh⟩ := hloc x
    exact ((isGeneralizedMorse_iff.1 hZ.isGeneralizedMorse).1 x).congr_of_eventuallyEq hgh
  refine ⟨hW.isSymplectic, hYd, ?_, hY, ?_, ?_, ?_, ?_⟩
  · exact .of_forall_exists_eventuallyEq fun x ↦
      let ⟨Z, _, hZ, hYZ, _⟩ := hloc x
      ⟨ω.val, Z, hZ.isLiouvilleVectorField, .of_forall fun _ ↦ rfl, hYZ⟩
  · exact hW.isProperMap.of_dist_le hgd.continuous fun x ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact hg x
  · obtain ⟨m, hm⟩ := hW.bddBelow
    refine ⟨m - C, ?_⟩
    rintro _ ⟨x, rfl⟩
    linarith [hm (mem_range_self x), (abs_le.1 (hg x)).1]
  · refine .of_forall_exists_eventuallyEq hgd fun x _ ↦ ?_
    obtain ⟨Z, h, hZ, -, hgh⟩ := hloc x
    exact ⟨h, hZ.isGeneralizedMorse, hgh⟩
  · exact .of_forall_exists_eventuallyEq fun x ↦
      let ⟨Z, h, hZ, hYZ, hgh⟩ := hloc x
      ⟨h, Z, hZ.isGradientLike, hgh, hYZ⟩

/-- **Dimension zero.** On a manifold modelled on a zero-dimensional space, every two-form `ω`,
every vector field `X` and every proper function `f` bounded below form a Weinstein structure
`(ω, X, f)`, for instance the zero form and the zero field. -/
theorem of_subsingleton [Subsingleton E] (ω : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hf : IsProperMap f) (hb : BddBelow (range f)) :
    IsWeinsteinStructure ω X f :=
  have : DiscreteTopology M := ChartedSpace.discreteTopology E M
  { isSymplectic := ω.isSymplectic_of_subsingleton
    contMDiff_field := contMDiff_of_discreteTopology
    isLiouvilleVectorField := isLiouvilleVectorField_of_subsingleton ω.val X
    isCompleteVectorField := isCompleteVectorField_of_subsingleton X
    isProperMap := hf
    bddBelow := hb
    isGeneralizedMorse := .of_subsingleton E f
    isGradientLike := .of_subsingleton f X }

/-- On a finite manifold modelled on a zero-dimensional space, every two-form `ω`, every vector
field `X` and every function `f` form a Weinstein structure `(ω, X, f)`: `M` is discrete, so `f` is
continuous, and proper since `M` is compact, and its range is finite. -/
theorem of_subsingleton_of_finite [Subsingleton E] [Finite M] (ω : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) : IsWeinsteinStructure ω X f :=
  have : DiscreteTopology M := ChartedSpace.discreteTopology E M
  of_subsingleton ω X continuous_of_discreteTopology.isProperMap (finite_range f).bddBelow

end IsWeinsteinStructure

/-- **Adding a constant to the function.** For a real constant `c`, `(ω, X, f + c)` is a
Weinstein structure exactly when `(ω, X, f)` is one. -/
@[simp]
theorem isWeinsteinStructure_add_const_iff (c : ℝ) :
    IsWeinsteinStructure ω X (fun x ↦ f x + c) ↔ IsWeinsteinStructure ω X f := by
  have key {g : M → ℝ} (a : ℝ) (hg : IsWeinsteinStructure ω X g) :
      IsWeinsteinStructure ω X (fun x ↦ g x + a) :=
    hg.comp_of_tendsto_atTop (h := (· + a)) (contDiff_id.add contDiff_const) (fun _ ↦ by simp)
      (Filter.tendsto_atTop_add_const_right _ a Filter.tendsto_id)
  exact ⟨fun h ↦ by simpa using key (-c) h, key c⟩

/-- For a real constant `c`, `(ω, X, f - c)` is a Weinstein structure exactly when `(ω, X, f)` is
one. -/
@[simp]
theorem isWeinsteinStructure_sub_const_iff (c : ℝ) :
    IsWeinsteinStructure ω X (fun x ↦ f x - c) ↔ IsWeinsteinStructure ω X f := by
  simp only [sub_eq_add_neg, isWeinsteinStructure_add_const_iff]

/-- **Scaling the form.** If `(ω, X, f)` is a Weinstein structure, then so is `(a • ω, X, f)` for
every real constant `a ≠ 0`, with the same field and function: `a • ω` is symplectic
(`TauCeti.SmoothTwoForm.IsSymplectic.smul`) and `X` is a Liouville field of it
(`TauCeti.IsLiouvilleVectorField.smul`); the other conditions do not involve the form. -/
theorem IsWeinsteinStructure.smul (hW : IsWeinsteinStructure ω X f) {a : ℝ} (ha : a ≠ 0) :
    IsWeinsteinStructure (a • ω) X f :=
  ⟨hW.isSymplectic.smul a ha, hW.contMDiff_field, hW.isLiouvilleVectorField.smul a,
    hW.isCompleteVectorField, hW.isProperMap, hW.bddBelow, hW.isGeneralizedMorse,
    hW.isGradientLike⟩

/-! ### The radial Weinstein structure of a symplectic vector space -/

section Radial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The function `x ↦ ‖x‖²` on a real inner product space of finite dimension is Morse. -/
theorem isMorse_modelSpace_norm_sq : IsMorse 𝓘(ℝ, V) fun x : V ↦ ‖x‖ ^ 2 :=
  isMorse_modelSpace_iff.2 ⟨contDiff_norm_sq ℝ, hasNondegenerateCriticalPointsOn_iff.2
    fun _ _ hx ↦ fderiv_norm_sq_eq_zero_iff.1 hx ▸ isNondegenerateCriticalPoint_norm_sq⟩

/-- **The radial Weinstein structure.** Let `V` be a real inner product space of finite
dimension, with a linear symplectic form `ω`. Then the constant form `ω`, the radial field
`x ↦ x / 2` and the function `x ↦ ‖x‖ ^ 2` form a Weinstein structure. -/
theorem isWeinsteinStructure_constSmooth_norm_sq (ω : SymplecticForm V) :
    IsWeinsteinStructure ω.constSmooth (fun x : V ↦ (2⁻¹ : ℝ) • x) (fun x ↦ ‖x‖ ^ 2) where
  isSymplectic := ω.isSymplectic_constSmooth
  contMDiff_field := contMDiff_dilation _ _
  isLiouvilleVectorField := by
    have h := ω.isLiouvilleVectorField_constSmooth (A := (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ V)
      fun u v ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply,
        map_smul, LinearMap.smul_apply]; ring
    simpa only [smul_apply, ContinuousLinearMap.id_apply] using h
  isCompleteVectorField := isCompleteVectorField_dilation _
  isProperMap := by simpa using isProperMap_norm_sq_sub (0 : V)
  bddBelow := ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
  isGeneralizedMorse := isMorse_modelSpace_norm_sq.isGeneralizedMorse
  isGradientLike := by
    have hg := (isGradientLike_mgradient ((riemannianMetricVectorSpace V).ofLE le_top)
      (fun x : V ↦ ‖x‖ ^ 2)).smul (a := fun _ ↦ (4 : ℝ)⁻¹) continuous_const
      (fun _ ↦ by norm_num)
    refine (congrArg (IsGradientLike _) (funext fun x ↦ ?_)).mpr hg
    rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofLE,
      ← NormedSpace.fromTangentSpace_apply x (mgradient _ _ x),
      fromTangentSpace_mgradient_norm_sq_model_space]
    -- The two sides live in `TangentSpace 𝓘(ℝ, V) x`, which is `V` only up to unfolding, so
    -- `smul_smul` is applied to the statement in `V`.
    exact (by rw [smul_smul]; norm_num : (2⁻¹ : ℝ) • x = (4⁻¹ : ℝ) • (2 : ℝ) • x)

end Radial

/-! ### Weinstein domains -/

section Domain

open scoped ContDiff

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]

/-- A **Weinstein domain** `(W, σ, Y, f)` with top level `c`, on a manifold `W` with
boundary (compact in the definition; results that need it take `CompactSpace W`): `(σ, Y)`
makes it a Liouville domain (a strong filling whose field is Liouville everywhere), and
`f : W → ℝ` is smooth, equal to `c` on the boundary and less than `c` at interior points, with
`df(Y) > 0` along the boundary. On the interior of `W`, a boundaryless manifold over
`ℝⁿ⁺¹` (Tau Ceti's `ModelWithCorners.instChartedSpaceInterior`), `f` is generalized Morse and `Y`
is gradient-like for `f`.

The level `c` is a parameter, although `f` determines it as soon as the boundary is nonempty. -/
structure IsWeinsteinDomain (σ : SmoothTwoForm (𝓡∂ (n + 1)) W)
    (Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (f : W → ℝ) (c : ℝ) : Prop where
  /-- The form and the field make `W` a Liouville domain. -/
  isStrongFilling : IsStrongFilling σ univ Y
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f
  /-- The function is `c` on the boundary. -/
  eq_of_mem_boundary : ∀ x ∈ (𝓡∂ (n + 1)).boundary W, f x = c
  /-- The function is less than `c` at interior points. -/
  lt_of_mem_interior : ∀ x ∈ (𝓡∂ (n + 1)).interior W, f x < c
  /-- The field increases the function along the boundary. -/
  mvfderiv_pos : ∀ x ∈ (𝓡∂ (n + 1)).boundary W, 0 < mvfderiv (𝓡∂ (n + 1)) f x (Y x)
  /-- On the interior, the function is generalized Morse. -/
  isGeneralizedMorse :
    IsGeneralizedMorse (EuclideanSpace ℝ (Fin (n + 1))) fun x : (𝓡∂ (n + 1)).interior W ↦ f x
  /-- On the interior, the field is gradient-like for the function. -/
  isGradientLike : IsGradientLike (fun x : (𝓡∂ (n + 1)).interior W ↦ f x)
    ((𝓡∂ (n + 1)).restrictInterior Y)

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
  {f : W → ℝ} {c : ℝ}

/-- The conditions of `SymplecticGeometry.IsWeinsteinDomain`, as a conjunction. -/
theorem isWeinsteinDomain_iff :
    IsWeinsteinDomain σ Y f c ↔
      IsStrongFilling σ univ Y ∧ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f ∧
        (∀ x ∈ (𝓡∂ (n + 1)).boundary W, f x = c) ∧
        (∀ x ∈ (𝓡∂ (n + 1)).interior W, f x < c) ∧
        (∀ x ∈ (𝓡∂ (n + 1)).boundary W, 0 < mvfderiv (𝓡∂ (n + 1)) f x (Y x)) ∧
        IsGeneralizedMorse (EuclideanSpace ℝ (Fin (n + 1)))
          (fun x : (𝓡∂ (n + 1)).interior W ↦ f x) ∧
        IsGradientLike (fun x : (𝓡∂ (n + 1)).interior W ↦ f x)
          ((𝓡∂ (n + 1)).restrictInterior Y) :=
  ⟨fun h ↦ ⟨h.isStrongFilling, h.contMDiff, h.eq_of_mem_boundary, h.lt_of_mem_interior,
      h.mvfderiv_pos, h.isGeneralizedMorse, h.isGradientLike⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

namespace IsWeinsteinDomain

/-- On an empty manifold, every form, field, function and level make a Weinstein domain. -/
theorem of_isEmpty [IsEmpty W] : IsWeinsteinDomain σ Y f c where
  isStrongFilling := .of_isEmpty
  contMDiff := isEmptyElim
  eq_of_mem_boundary x := isEmptyElim x
  lt_of_mem_interior x := isEmptyElim x
  mvfderiv_pos x := isEmptyElim x
  isGeneralizedMorse := .of_isEmpty _ _
  isGradientLike := .of_isEmpty _ _

/-- The function of a Weinstein domain is at most its top level. -/
theorem le (h : IsWeinsteinDomain σ Y f c) (x : W) : f x ≤ c := by
  by_cases hx : x ∈ (𝓡∂ (n + 1)).interior W
  · exact (h.lt_of_mem_interior x hx).le
  · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hx
    exact (h.eq_of_mem_boundary x hx).le

/-- The boundary of a Weinstein domain is the level set of its function at the top level. -/
theorem preimage_singleton_eq_boundary (h : IsWeinsteinDomain σ Y f c) :
    f ⁻¹' {c} = (𝓡∂ (n + 1)).boundary W := by
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ h.eq_of_mem_boundary x hx
  rw [← ModelWithCorners.compl_interior]
  exact fun hxi ↦ (h.lt_of_mem_interior x hxi).ne hx

/-- The top level of a Weinstein domain with nonempty boundary is determined by the function. -/
theorem level_unique {c' : ℝ} (h : IsWeinsteinDomain σ Y f c) (h' : IsWeinsteinDomain σ Y f c')
    (hb : ((𝓡∂ (n + 1)).boundary W).Nonempty) : c = c' := by
  obtain ⟨x, hx⟩ := hb
  rw [← h.eq_of_mem_boundary x hx, h'.eq_of_mem_boundary x hx]

/-- The critical points of the function of a Weinstein domain are interior points. -/
theorem criticalPoints_subset_interior (h : IsWeinsteinDomain σ Y f c) :
    criticalPoints (𝓡∂ (n + 1)) f ⊆ (𝓡∂ (n + 1)).interior W := by
  intro x hx
  by_contra hxi
  rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hxi
  exact notMem_criticalPoints_of_mvfderiv_apply_pos (h.mvfderiv_pos x hxi) hx

/-- The function of a Weinstein domain on a compact manifold has only finitely many critical
points. -/
theorem finite_criticalPoints [CompactSpace W] (h : IsWeinsteinDomain σ Y f c) :
    (criticalPoints (𝓡∂ (n + 1)) f).Finite := by
  have hsub := h.criticalPoints_subset_interior
  -- The critical set is closed in the compact `W`, and lies in the open interior.
  have hK : IsCompact (Subtype.val ⁻¹' criticalPoints (𝓡∂ (n + 1)) f :
      Set ((𝓡∂ (n + 1)).interior W)) :=
    (((𝓡∂ (n + 1)).isOpenEmbedding_subtypeVal_interior W).isCompact_preimage_iff
      (by simpa using hsub)).2
      (isClosed_criticalPoints (h.contMDiff.of_le (by simp))).isCompact
  -- The inclusion of the interior preserves critical points.
  have hcrit : (Subtype.val ⁻¹' criticalPoints (𝓡∂ (n + 1)) f : Set ((𝓡∂ (n + 1)).interior W)) ⊆
      criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : (𝓡∂ (n + 1)).interior W ↦ f x) :=
    (TauCeti.criticalPoints_comp_subtypeVal_interior f).ge
  have hfin := (h.isGeneralizedMorse.finite_criticalPoints_inter hK).image Subtype.val
  rwa [inter_eq_right.2 hcrit, image_preimage_eq_of_subset (by simpa using hsub)] at hfin

/-- The restriction of the function of a Weinstein domain on a compact manifold to the interior
has only finitely many critical points. -/
theorem finite_criticalPoints_interior [CompactSpace W] (h : IsWeinsteinDomain σ Y f c) :
    (criticalPoints (𝓡 (n + 1)) fun x : (𝓡∂ (n + 1)).interior W ↦ f x).Finite :=
  (h.finite_criticalPoints.preimage Subtype.val_injective.injOn).subset
    (TauCeti.criticalPoints_comp_subtypeVal_interior f).le

end IsWeinsteinDomain

end Domain

/-! ### Regular sublevels of Weinstein structures -/

section Sublevel

open Module

namespace IsWeinsteinStructure

/-- The sublevel `f ⁻¹' Iic c` of the function of a Weinstein structure is compact, since the
function is proper and bounded below. -/
theorem isCompact_preimage_Iic (hW : IsWeinsteinStructure ω X f) (c : ℝ) :
    IsCompact (f ⁻¹' Iic c) :=
  hW.isProperMap.isCompact_preimage_Iic hW.bddBelow c

/-- The region `f ⁻¹' Icc a b` of the function of a Weinstein structure is compact, since the
function is proper. -/
theorem isCompact_preimage_Icc (hW : IsWeinsteinStructure ω X f) (a b : ℝ) :
    IsCompact (f ⁻¹' Icc a b) :=
  hW.isProperMap.isCompact_preimage isCompact_Icc

/-- The sublevel `{x | f x ≤ c}` of the function of a Weinstein structure, as a subtype, is a
compact space. -/
theorem compactSpace_sublevel (hW : IsWeinsteinStructure ω X f) (c : ℝ) :
    CompactSpace {x | f x ≤ c} :=
  isCompact_iff_compactSpace.1 (hW.isCompact_preimage_Iic c)

end IsWeinsteinStructure

/-- **A regular sublevel is a Weinstein domain when the Weinstein conditions hold near it.** Let
`M` be an `(n + 1)`-dimensional manifold with a symplectic form `ω`, `f : M → ℝ` a smooth
function, `c` a regular value of `f`, and `U` an open set that contains the sublevel
`{x | f x ≤ c}`. Suppose that on `U` the field `X` is smooth and satisfies `L_X ω = ω`, the
critical points of `f` are nondegenerate or birth–death, and `X` is gradient-like for `f` (on
the open submanifold `U`).
Then the sublevel `W = {x | f x ≤ c}`, a manifold with boundary for Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace`, with the pull-back of `ω` along the inclusion
`ι : W → M`, the pull-back `x ↦ (dι_x)⁻¹ (X x)` of `X`, the restriction of `f` and the level `c`,
is a Weinstein domain. Neither completeness of `X` nor properness of `f` is needed; `W` is compact
when `{x | f x ≤ c}` is. -/
theorem isWeinsteinDomain_scalarRegularSublevel_of_subset {n : ℕ} (hn : finrank ℝ E = n + 1)
    (hω : ω.IsSymplectic) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f) {c : ℝ}
    (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) {U : TopologicalSpace.Opens M}
    (hfU : f ⁻¹' Iic c ⊆ U) (hX : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X) U)
    (hXω : ∀ x ∈ U, mlieDerivForm X ω.val x = ω.val x)
    (hcrit : ∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) f →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x ∨ Nonempty (BirthDeathChart E f x))
    (hXf : IsGradientLike (fun x : U ↦ f x) fun x ↦ X x) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hc hn
    haveI := isManifold_scalarRegularSublevel hc hn (by simp) hf
    IsWeinsteinDomain
      (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel hc hn
        (by simp) hf) ω)
      (VectorField.mpullback (𝓡∂ (n + 1)) 𝓘(ℝ, E) Subtype.val X)
      (fun x : {x | f x ≤ c} ↦ f x) c := by
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hc hn
  have := isManifold_scalarRegularSublevel hc hn (by simp) hf
  have hι := contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hf
  have hinv := isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hf.of_le (by simp)) hc hn
  -- On the level `f⁻¹(c)`, inside `U`, the differential of `f` is nonzero, so `X` increases `f`.
  have hpos (x : M) (hx : f x = c) : 0 < mvfderiv 𝓘(ℝ, E) f x (X x) := by
    have hxU : x ∈ U := hfU (le_of_eq hx)
    have h := hXf.mvfderiv_apply_pos_of_isRegularValue (hc.restrict U) (x := ⟨x, hxU⟩) hx
    rw [← VectorField.mpullback_subtypeVal_apply X ⟨x, hxU⟩, ← Function.comp_def f Subtype.val,
      VectorField.mvfderiv_comp_apply_mpullback ((hf x).mdifferentiableAt (by simp))
        (isInvertible_mfderiv_subtype_val _)] at h
    exact h
  have hbd := boundary_scalarRegularSublevel hc hn (by simp) hf
  -- The inclusion `Φ` of the interior of the sublevel into `M`; its differential is that of `ι`.
  set Φ : (𝓡∂ (n + 1)).interior {x | f x ≤ c} → M := fun x ↦ ((x : {x | f x ≤ c}) : M)
  have hΦ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, E) (⊤ : ℕ∞) Φ :=
    isLocalDiffeomorph_coe_interior_scalarRegularSublevel hc hn (by simp) hf
  have hdΦ (x) : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, E) Φ x =
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) Subtype.val (x : {x | f x ≤ c}) := by
    exact ModelWithCorners.mfderiv_comp_subtypeVal_interior x ((hι _).mdifferentiableAt (by simp))
  -- The same map `Ψ`, into the open set `U`; its differential is that of `Φ`.
  have hΦU (x) : Φ x ∈ U := hfU (x : {x | f x ≤ c}).property
  set Ψ : (𝓡∂ (n + 1)).interior {x | f x ≤ c} → U := fun x ↦ ⟨Φ x, hΦU x⟩
  have hΨl : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, E) (⊤ : ℕ∞) Ψ :=
    IsLocalDiffeomorph.subtypeVal_comp_iff.1 hΦ
  have hΨ := hΨl.contMDiff
  have hΨinv (x) := (hΨl x).isInvertible_mfderiv (by simp)
  have hdΨ (x) (v) : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, E) Ψ x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, E) Φ x v :=
    (TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := Ψ) v).symm
  refine ⟨isStrongFilling_scalarRegularSublevel_of_subset hn hω hf hc U.isOpen hfU hX hXω hpos,
    hf.comp hι, fun x hx ↦ by rwa [hbd] at hx, fun x hx ↦ ?_, fun x hx ↦ ?_,
    isGeneralizedMorse_comp_of_isLocalDiffeomorph hf hΦ fun x ↦ hcrit _ (hΦU x), ?_⟩
  · rwa [interior_scalarRegularSublevel hc hn (by simp) hf] at hx
  · rw [hbd] at hx
    rw [← Function.comp_def f Subtype.val, VectorField.mvfderiv_comp_apply_mpullback
      ((hf x).mdifferentiableAt (by simp)) (hinv x)]
    exact hpos x hx
  · refine (congrArg (IsGradientLike _) (funext fun x ↦ ?_)).mpr (hXf.mpullback hΨ hΨinv)
    rw [ModelWithCorners.restrictInterior_apply]
    -- Both fields are sent by the injective `dΦ_x` to `X (Φ x)`.
    refine ((hΦ x).isInvertible_mfderiv (by simp)).injective ?_
    have h := VectorField.mfderiv_apply_mpullback (hΨinv x) fun y : U ↦ X y
    rw [hdΨ] at h
    rw [h, hdΦ]
    exact VectorField.mfderiv_apply_mpullback (hinv x) X

namespace IsWeinsteinStructure

/-- **A regular sublevel of a Weinstein structure is a Weinstein domain.** Let `(ω, X, f)` be a
Weinstein structure on a manifold `M` of dimension `n + 1` and `c` a regular value of `f`. Then the
sublevel `W = {x | f x ≤ c}`, a manifold with boundary for Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace`, with the pull-back of `ω` along the inclusion
`ι : W → M`, the pull-back `x ↦ (dι_x)⁻¹ (X x)` of `X`, the restriction of `f` and the level `c`,
is a Weinstein domain. It is compact by `IsWeinsteinStructure.compactSpace_sublevel`. -/
theorem isWeinsteinDomain_scalarRegularSublevel {n : ℕ} (hn : finrank ℝ E = n + 1)
    (hW : IsWeinsteinStructure ω X f) {c : ℝ} (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) :
    letI := scalarRegularSublevelChartedSpace
      (hW.isGeneralizedMorse.contMDiff.of_le (by simp)) hc hn
    haveI := isManifold_scalarRegularSublevel hc hn (by simp) hW.isGeneralizedMorse.contMDiff
    IsWeinsteinDomain
      (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel hc hn
        (by simp) hW.isGeneralizedMorse.contMDiff) ω)
      (VectorField.mpullback (𝓡∂ (n + 1)) 𝓘(ℝ, E) Subtype.val X)
      (fun x : {x | f x ≤ c} ↦ f x) c := by
  -- The conditions hold on `U = M`.
  exact isWeinsteinDomain_scalarRegularSublevel_of_subset hn hW.isSymplectic
    hW.isGeneralizedMorse.contMDiff hc (U := ⊤) (subset_univ _) hW.contMDiff_field.contMDiffOn
    (fun x _ ↦ congrFun (isLiouvilleVectorField_iff.1 hW.isLiouvilleVectorField) x)
    (fun x _ ↦ (isGeneralizedMorse_iff.1 hW.isGeneralizedMorse).2 x)
    (hW.isGradientLike.restrict ⊤)

end IsWeinsteinStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The closed unit ball is a Weinstein domain.** Let `V` be a real inner product space of
dimension `n + 1` with a linear symplectic form `ω`. The closed unit ball `{x | ‖x‖ ^ 2 ≤ 1}`, a
manifold with boundary for Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace` of the
squared norm, with the pull-back of the constant form `ω`, the pull-back of the radial field
`x ↦ x / 2`, the function `x ↦ ‖x‖ ^ 2` and the level `1`, is a Weinstein domain; for instance
the unit ball of `ℂⁿ`. -/
theorem isWeinsteinDomain_norm_sq_le_one {n : ℕ} (hn : finrank ℝ V = n + 1)
    (ω : SymplecticForm V) :
    letI := scalarRegularSublevelChartedSpace (contDiff_norm_sq ℝ).contMDiff
      (isRegularValue_norm_sq (E := V) one_ne_zero) hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_norm_sq (E := V) one_ne_zero) hn
      (m := (⊤ : ℕ∞)) (by simp) (contDiff_norm_sq ℝ).contMDiff
    IsWeinsteinDomain
      (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
        (isRegularValue_norm_sq one_ne_zero) hn (m := (⊤ : ℕ∞)) (by simp)
        (contDiff_norm_sq ℝ).contMDiff) ω.constSmooth)
      (VectorField.mpullback (𝓡∂ (n + 1)) 𝓘(ℝ, V) Subtype.val fun x : V ↦ (2⁻¹ : ℝ) • x)
      (fun x : {x : V | ‖x‖ ^ 2 ≤ 1} ↦ ‖(x : V)‖ ^ 2) 1 :=
  (isWeinsteinStructure_constSmooth_norm_sq ω).isWeinsteinDomain_scalarRegularSublevel hn
    (isRegularValue_norm_sq one_ne_zero)

end Sublevel

end SymplecticGeometry

end
