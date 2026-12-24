/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Tangent

/-!
# The one-form metrically dual to a smooth vector field

On a manifold `M` whose tangent bundle carries a smooth Riemannian metric `g`, a smooth vector
field `X` defines the smooth real one-form `X♭ = g(X, ·)`, the musical "flat" of `X`
(`TauCeti.SmoothForm.flat`). It is built as the smooth section `x ↦ g_x(X x, ·)` of the bundle
of linear maps from the tangent bundle to `ℝ` (Tau Ceti's `ContMDiffWithinAt.innerSL_bundle`),
read as a one-form through Tau Ceti's `TauCeti.SmoothForm.degreeOneEquiv`. Neither a
finite-dimensional model nor a boundaryless one is needed.

The sharp `TauCeti.SmoothForm.sharp` of `OneForm/Sharp.lean`, built from Tau Ceti's pointwise
`TauCeti.RoughForm.metricDual`, goes the other way, from smooth one-forms to smooth vector
fields, and is inverse to the flat. `TauCeti.ContMDiffNondegenerateMetric.flat` is the pointwise
linear map, not a smooth form.

## Main results

* `TauCeti.SmoothForm.flat`: the smooth one-form `g(X, ·)` of a smooth vector field `X`.
* `TauCeti.SmoothForm.flat_apply`: `X♭_x(v) = g_x(X x, v)`.
* `TauCeti.SmoothForm.flat_val_apply`: `X♭_x` is the covector `g_x(X x, ·)`, seen as an
  alternating map in one variable.
* `TauCeti.SmoothForm.flat_add`, `TauCeti.SmoothForm.flat_smul`, `TauCeti.SmoothForm.flat_zero`,
  `TauCeti.SmoothForm.flat_neg`, `TauCeti.SmoothForm.flat_sub`: the flat is `ℝ`-linear in the
  field. For bundled fields `X Y : Cₛ^∞⟮I; E, TangentSpace I⟯`, `simp` splits the flat of
  `X + Y`, `X - Y` and `c • X`, and of nested combinations such as `c • X - Y`, only where
  `SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Tangent` is imported: its simp
  lemmas `ContMDiffSection.contMDiff_tangentBundle` and
  `ContMDiff.const_smul_section_tangentBundle`, with the others of that file for sums,
  differences and negations, prove the smoothness of the parts. This file
  imports it privately, so a file that imports this one must import it too.
* `TauCeti.SmoothForm.mpullback_flat`: a map that preserves the metrics and carries `X` to `Y`
  pulls `Y♭` back to `X♭`.

## References

* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Graduate Texts in
  Mathematics 176, Springer, 2018, Chapter 2 (the musical isomorphisms).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The smooth one-form `g(X, ·)` metrically dual to a smooth vector field `X`: its value at `x`
sends `v` to the inner product `g_x(X x, v)`. -/
def flat (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    SmoothForm I M ℝ 1 :=
  degreeOneEquiv.symm ⟨fun x ↦ innerSL ℝ (X x), fun x ↦
    contMDiffWithinAt_univ.1 <| ContMDiffWithinAt.innerSL_bundle (I := I) (F := E)
      (V := fun x : M ↦ TangentSpace I x) (contMDiffWithinAt_univ.2 (hX x))⟩

variable {X : (x : M) → TangentSpace I x}
  {hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))}

/-- The flat of `X` sends a tangent vector `v` at `x` to `g_x(X x, v)`. -/
@[simp]
theorem flat_apply (x : M) (v : TangentSpace I x) : (flat X hX).val x ![v] = inner ℝ (X x) v := by
  rw [flat, degreeOneEquiv_symm_apply_apply]
  exact innerSL_apply_apply ℝ (X x) v

/-- At each point `x`, the flat of `X` is the covector `g_x(X x, ·)`, seen as an alternating map
in one variable. -/
theorem flat_val_apply (x : M) :
    (flat X hX).val x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (X x)) := by
  ext v
  simp only [flat, degreeOneEquiv_symm_apply_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (v 0))
    (congrFun (ContMDiffSection.coeFn_mk (fun y ↦ innerSL ℝ (X y)) _) x)

/-- The section of the flat of `X` sends a tangent vector `v` at `x` to `g_x(X x, v)`. -/
theorem degreeOneEquiv_flat_apply (x : M) (v : TangentSpace I x) :
    degreeOneEquiv (flat X hX) x v = inner ℝ (X x) v := by
  rw [degreeOneEquiv_apply_apply_vec, flat_apply]

/-- The flat of `X` evaluated on `X` itself is the squared length of `X`. -/
theorem flat_apply_self (x : M) : (flat X hX).val x ![X x] = ‖X x‖ ^ 2 := by
  rw [flat_apply, real_inner_self_eq_norm_sq]

section Linear

/- The smoothness proofs `hX` and `hY` of the parts occur only on the right-hand sides of the
linearity lemmas, so unification cannot find them: they are explicit arguments. -/
variable (hX) {Y : (x : M) → TangentSpace I x}
  (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))

/-- The flat of a sum of smooth vector fields is the sum of their flats. -/
@[simp]
theorem flat_add {hXY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, (X + Y) x⟩ : TangentBundle I M))} :
    flat (X + Y) hXY = flat X hX + flat Y hY :=
  degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp [inner_add_left]

/-- The flat of `c • X` is `c` times the flat of `X`. -/
@[simp]
theorem flat_smul (c : ℝ)
    {hcX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, (c • X) x⟩ : TangentBundle I M))} :
    flat (c • X) hcX = c • flat X hX :=
  degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp [real_inner_smul_left]

/-- The flat of the zero vector field is the zero one-form. -/
@[simp]
theorem flat_zero
    {h0 : ContMDiff I I.tangent ∞
      (fun x ↦ (⟨x, (0 : (x : M) → TangentSpace I x) x⟩ : TangentBundle I M))} :
    flat 0 h0 = 0 :=
  degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp

/-- The flat of `-X` is minus the flat of `X`. -/
@[simp]
theorem flat_neg {hnX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, (-X) x⟩ : TangentBundle I M))} :
    flat (-X) hnX = -flat X hX :=
  degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp [inner_neg_left]

/-- The flat of `X - Y` is the difference of the flats of `X` and `Y`. -/
@[simp]
theorem flat_sub {hXY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, (X - Y) x⟩ : TangentBundle I M))} :
    flat (X - Y) hXY = flat X hX - flat Y hY :=
  degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp [inner_sub_left]

/-- `simp` splits the flat of a sum of bundled vector fields: it discharges the smoothness of the
parts with `ContMDiffSection.contMDiff_tangentBundle`. This file does not pass that lemma on, so
elsewhere this needs `import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Tangent`. -/
example (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    flat ⇑(X + Y) (X + Y).contMDiff = flat X X.contMDiff + flat Y Y.contMDiff := by
  simp

/-- `simp` splits the flat of a difference of bundled vector fields. -/
example (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    flat ⇑(X - Y) (X - Y).contMDiff = flat X X.contMDiff - flat Y Y.contMDiff := by
  simp

/-- `simp` takes a scalar out of the flat of a bundled vector field. -/
example (c : ℝ) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    flat ⇑(c • X) (c • X).contMDiff = c • flat X X.contMDiff := by
  simp

/-- `simp` splits the flat of a nested combination of bundled vector fields: the smoothness of
`c • ⇑X` comes from `ContMDiff.const_smul_section_tangentBundle`. -/
example (c : ℝ) (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    flat ⇑(c • X - Y) (c • X - Y).contMDiff = c • flat X X.contMDiff - flat Y Y.contMDiff := by
  simp

end Linear

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)]

/- The smoothness proof `hX` occurs only on the right-hand side, so unification cannot find it:
it is an explicit argument. -/
variable (hX) in
/-- If a smooth map `f` preserves the Riemannian metrics and its differential carries `X` to
`Y`, then `f` pulls the flat of `Y` back to the flat of `X`. -/
theorem mpullback_flat {f : M → M'} (hf : ContMDiff I I' ∞ f)
    {Y : (y : M') → TangentSpace I' y}
    {hY : ContMDiff I' I'.tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M'))}
    (hinner : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I' f x v) (mfderiv I I' f x w) = inner ℝ v w)
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) :
    mpullback f hf (flat Y hY) = flat X hX :=
  degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    rw [degreeOneEquiv_mpullback_apply, degreeOneEquiv_flat_apply, degreeOneEquiv_flat_apply,
      ← hXY, hinner]

end TauCeti.SmoothForm

end
