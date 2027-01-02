/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.OfIntegrable
public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
public import SymplecticGeometry.Geometry.Symplectic.Liouville.OfPrimitive
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Rescale
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Analysis.SpecialFunctions.ExpDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField

/-!
# The Liouville field and the Weinstein structure of a Stein function

Let `M` be a complex manifold modelled on `E`, seen as a real manifold, with complex structure
`J = ofComplexManifold E M`. For a smooth real function `φ`, write `λ_φ = -dφ ∘ J`, Tau Ceti's
`J.covectorComplexStructure (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))`, and
`ω_φ = dλ_φ`. The vector field `dCLiouvilleField φ` is `(ω_φ♭)⁻¹ λ_φ`, the vector field `X`
with `ι_X ω_φ = λ_φ` wherever `ω_φ` is nondegenerate, and zero at the points where the flat
map of `ω_φ` is not invertible.

For `φ` strictly plurisubharmonic at every point, as a Stein function is, `ω_φ` is a Kähler
form, so `X` is smooth, it is a Liouville field of `ω_φ` (`L_X ω_φ = dλ_φ = ω_φ`), and it
is the gradient of `φ` for the Kähler metric `g(u, w) = ω_φ(u, J w)`: indeed
`g(X, w) = ω_φ(X, J w) = λ_φ(J w) = -dφ(J J w) = dφ(w)`. Hence it is
gradient-like for `φ`, with `δ = 1 / 2`. This is the Weinstein manifold of a Stein function of
Cieliebak–Eliashberg, §11.5.

The field need not be complete, but it becomes complete after a convex reparametrization of `φ`
(Cieliebak–Eliashberg, Remark 11.16), and `h = exp` serves for every Stein function. For
`ψ = h ∘ φ` the composition formulas give `λ_ψ = h'(φ) λ_φ` and
`ω_ψ = h'(φ) ω_φ + h''(φ) dφ ∧ λ_φ`, and evaluating `ι_X ω_ψ = λ_ψ` on `J X` for the field `X`
of `ψ` gives `h'(φ) dφ(X) = h'(φ) ω_φ(X, J X) + h''(φ) (dφ(X)² + dφ(J X)²)`. For `h = exp`
this forces `0 ≤ dφ(X) ≤ 1`, so the proper function `φ` changes at a bounded rate along `X`,
and Tau Ceti's `TauCeti.isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le` makes `X`
complete.

The last section works on a real manifold `M` with an almost complex structure `J` that need
only be integrable on an open set `O`. There `O` carries the complex manifold
`N = (J.restrictOpen O).IntegrableModel _`, with `e : N → M` its identification with `O`
followed by the inclusion (`TauCeti.SmoothAlmostComplexStructure.IntegrableModel.val`), and a
form `σ`, a field `X` and a function `f` on `M` make a Stein structure on `O` when they are,
through `e`, the form `ω_φ`, the Liouville field and the function `φ` of a strictly
plurisubharmonic `φ = f ∘ e` on `N`.

## Main declarations

* `SymplecticGeometry.dCLiouvilleField`: the field `(ω_φ♭)⁻¹ λ_φ`, with
  `SymplecticGeometry.dCLiouvilleField_def`: it is `TauCeti.SmoothForm.liouvilleField` of `λ_φ`.
* `SymplecticGeometry.apply_dCLiouvilleField_of_isInvertible`: `ω_φ(X, w) = λ_φ(w)` at a point
  where the flat map of `ω_φ` is invertible.
* `SymplecticGeometry.apply_dCLiouvilleField_toEndomorphism`: `ω_φ(X, J w) = dφ(w)` at such a
  point.
* `SymplecticGeometry.dCLiouvilleField_eq_of_forall`: at a point where `φ` is strictly
  plurisubharmonic, a vector `v` with `ω_φ(v, J w) = dφ(w)` for every `w` is the field.
* `SymplecticGeometry.four_mul_re_manifoldLeviForm_dCLiouvilleField`: at such a point,
  `4 Re L_φ(X, w) = dφ(w)` for the Liouville field `X` and the Levi form `L_φ` of `φ`.
* `SymplecticGeometry.dCLiouvilleField_eq_of_eq_mul_add`: `A * φ + c₀`, for `A ≠ 0`, has the
  same Liouville field as `φ`, by `TauCeti.SmoothForm.liouvilleField_smul`.
* `SymplecticGeometry.interior_dCLiouvilleField`: `ι_X ω_φ = λ_φ` when `ω_φ` is nondegenerate,
  as it is for a Stein function by `SymplecticGeometry.IsSteinFunction.isSymplectic`.
* `SymplecticGeometry.contMDiff_dCLiouvilleField`: the field is smooth when `ω_φ` is
  nondegenerate.
* `SymplecticGeometry.isLiouvilleVectorField_dCLiouvilleField`: when `ω_φ` is nondegenerate,
  the field is a Liouville field of `ω_φ`, by
  `TauCeti.SmoothForm.isLiouvilleVectorField_liouvilleField`.
* `SymplecticGeometry.dCLiouvilleField_mem_of_codisjoint`: at a point where `φ` is strictly
  plurisubharmonic, the field lies in a subspace `T` with `T + N` the whole tangent space,
  for some subspace `N` on which `dφ` vanishes and with `ω_φ(T, J N) = 0`.
* `SymplecticGeometry.contMDiffAt_dCLiouvilleField` and
  `SymplecticGeometry.mvfderiv_eq_zero_of_dCLiouvilleField_eq_zero`: at a single point where the
  flat map of `ω_φ` is invertible, the field is smooth, and it vanishes only at critical points
  of `φ`.
* `SymplecticGeometry.mvfderiv_dCLiouvilleField_pos`: at a single point where `φ` is strictly
  plurisubharmonic, `φ` increases along the field where it does not vanish.
* `SymplecticGeometry.dCLiouvilleField_eq_mgradient`: for `φ` strictly plurisubharmonic at
  every point, the field is the gradient of `φ` for the metric of the compatible pair `(ω_φ, J)`.
* `SymplecticGeometry.isGradientLike_dCLiouvilleField`: for `φ` strictly plurisubharmonic at
  every point, the field is gradient-like for `φ`, by `isGradientLike_mgradient`.
* `SymplecticGeometry.mul_mvfderiv_dCLiouvilleField_comp`: the identity above, for any
  `ψ = g ∘ φ`.
* `SymplecticGeometry.funSMulₗ_interiorₗ_dCLiouvilleField_comp`,
  `SymplecticGeometry.rescaledForm_dCLiouvilleField_comp` and
  `SymplecticGeometry.dCLiouvilleField_comp_eq_rescaledField`: for `ψ = g ∘ φ` and `a = g' ∘ φ`,
  with `X` the Liouville field of `φ`, `λ_ψ = a ι_X ω_φ`, so `ω_ψ` is the rescaled form
  `d(a ι_X ω_φ)` of `Liouville/Rescale.lean`; if moreover `φ` is strictly plurisubharmonic,
  `g' > 0` and `g'' ≥ 0` at the values of `φ`, the Liouville field of `ψ` is the rescaled field
  `(a / (a + da(X))) X`.
* `SymplecticGeometry.mvfderiv_dCLiouvilleField_exp_comp_mem_Icc`: `0 ≤ dφ(X) ≤ 1` for the
  field `X` of `exp ∘ φ`.
* `SymplecticGeometry.isCompleteVectorField_dCLiouvilleField_exp_comp`: the field of `exp ∘ φ`
  is complete for a Stein function `φ`.
* `SymplecticGeometry.IsSteinFunction.exists_comp_isCompleteVectorField`: a smooth `h` with
  `h' > 0` and `h'' ≥ 0` for which the field of `h ∘ φ` is complete.
* `SymplecticGeometry.IsSteinFunction.isWeinsteinStructure`: a generalized Morse Stein function
  `ψ` whose Liouville field `X` is complete gives the Weinstein structure `(ω_ψ, X, ψ)`.
* `SymplecticGeometry.IsSteinFunction.isWeinsteinStructure_comp`: for a Stein function `φ` that
  is generalized Morse, `ψ = exp ∘ φ` is a Stein function, and the previous result applies to it:
  `(ω_ψ, X, ψ)`, with `X` the Liouville field of `ψ`, is a Weinstein structure.
* `SymplecticGeometry.IsSteinFunction.exists_isWeinsteinStructure`: every Stein function has a
  Morse perturbation `φ'` such that `ψ = exp ∘ φ'` is a Morse Stein function with the
  Weinstein structure `(ω_ψ, X, ψ)`; the perturbation is
  `SymplecticGeometry.IsSteinFunction.exists_isMorse`. This is the direction from Stein to
  Weinstein of Cieliebak–Eliashberg, §11.5 and Definition 11.15.
* `SymplecticGeometry.mpullback_mextDerivₗ_covectorComplexStructure_of_eq_comp`: for a
  pseudoholomorphic map `h` and `φ = ψ ∘ h`, `h` pulls the form `ω_ψ` back to `ω_φ`.
* `SymplecticGeometry.mfderiv_dCLiouvilleField_of_eq_comp`: for a holomorphic map `h` and
  `φ = ψ ∘ h`, at a point where the complex derivative of `h` is bijective and `ψ` is strictly
  plurisubharmonic, `dh` carries the Liouville field of `φ` to that of `ψ`. That `φ` is then
  strictly plurisubharmonic is Tau Ceti's `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp`.
* `SymplecticGeometry.IsSteinStructureOn`: `(J, σ, X, f)` is a Stein structure on the open set
  `O`, with `SymplecticGeometry.IsSteinStructureOn.congr` (it depends only on the data on `O`),
  `SymplecticGeometry.IsSteinStructureOn.eq_of_eqOn` (for a fixed `J`, the function on `O`
  determines the form and the field on `O`), `SymplecticGeometry.IsSteinStructureOn.mono`
  (it restricts to smaller open sets) and
  `SymplecticGeometry.IsSteinStructureOn.isManifoldStrictlyPlurisubharmonicAt_compVal_and_of_le`
  (on a larger open set where `J` is integrable and `f` smooth, the pointwise conditions hold
  at the points of the complex manifold of `J` that lie over `O`).
* `SymplecticGeometry.isSteinStructureOn_add_const_iff` and
  `SymplecticGeometry.isSteinStructureOn_sub_const_iff`: adding a constant to `f`, or subtracting
  one, keeps a Stein structure, since it changes neither `ω_φ` nor the Liouville field nor
  plurisubharmonicity.
* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_compVal_map_iff` and
  `SymplecticGeometry.mfderiv_val_dCLiouvilleField_compVal_map`: along the holomorphic map
  `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.map` that a local diffeomorphism `q`
  induces, the reading of `f` is strictly plurisubharmonic at the image of a point exactly when
  that of `f ∘ q` is at the point, by Tau Ceti's `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp`
  and its converse `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.of_comp`; where it is, the two
  Liouville fields have the same image in `M`, by `mfderiv_dCLiouvilleField_of_eq_comp`.
* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_map_and_iff`: the three pointwise
  conditions of a Stein structure hold at the image of a point under the holomorphic map
  `TauCeti.SmoothAlmostComplexStructure.IntegrableModel.map` that a local diffeomorphism `q`
  induces between complex manifolds of integrable structures exactly when they hold at the point
  for the composite with `q`. It gives `IsSteinStructureOn.mono`, along the identity, and
  `IsSteinStructureOn.pullback`; strict plurisubharmonicity and the field move by the two
  results above, and the form by `mpullback_mextDerivₗ_covectorComplexStructure_of_eq_comp`.
* `SymplecticGeometry.isSteinStructureOn_top`: on a complex manifold, a smooth strictly
  plurisubharmonic function with its form and its Liouville field is a Stein structure on `⊤`.
* `SymplecticGeometry.IsSteinStructureOn.compatible`: for nondegenerate `σ`, `σ` is compatible
  with `J` at every point of `O`, since `ω_φ` is a Kähler form for the complex structure of `N`
  (`SymplecticGeometry.isKahler_mextDerivₗ_covectorComplexStructure`).
* `SymplecticGeometry.IsSteinStructureOn.apply_eq_neg_mvfderiv_toEndomorphism`: on `O`,
  `σ(X, v) = -df(J v)`, read off `ω_φ(X_φ, u) = λ_φ(u)` on `N` through `e`.
* `SymplecticGeometry.IsSteinStructureOn.pullback`: a smooth local diffeomorphism `q : M' → M`
  pulls a Stein structure on `O` back to one on the preimage of `O`.
* `SymplecticGeometry.IsSteinStructureOn.of_pullback`: conversely, when `O` lies in the range of
  `q`, a pulled-back Stein structure on the preimage of `O` makes `(J, σ, X, f)` a Stein
  structure on `O`; integrability descends by
  `TauCeti.SmoothAlmostComplexStructure.IsIntegrable.of_localPullback_restrictOpen`.
* `SymplecticGeometry.IsSteinStructureOn.of_restrictOpen`: a Stein structure on all of an open
  set `V`, seen as a manifold, gives one on an open `U ≤ V` of `M` for data that agree with it
  over `U`.
* `SymplecticGeometry.IsSteinStructureOn.eq_of_eqOn_restrictOpen`: a Stein structure on all of an
  open set `W`, seen as a manifold, has the form and the field of a Stein structure on an open `U`
  of `M` at the points of `W` in `U`, if their functions agree on `U`.
* `SymplecticGeometry.IsSteinStructureOn.contMDiffAt_tangent` and
  `SymplecticGeometry.IsSteinStructureOn.isGradientLikeAt`: the field of a Stein structure on `O`
  is smooth, and gradient-like for the function, at every point of `O`.
* `SymplecticGeometry.IsSteinStructureOn.mpullback_valDiffeomorph` and
  `SymplecticGeometry.IsSteinStructureOn.vectorField_mpullback_valDiffeomorph`: for a Stein
  structure on all of `M`, `e` is a diffeomorphism
  (`TauCeti.SmoothAlmostComplexStructure.IntegrableModel.valDiffeomorph`) that pulls `σ` back to
  `ω_φ` and `X` back to the Liouville field of `φ`.
* `SymplecticGeometry.IsSteinStructureOn.isSymplectic`,
  `SymplecticGeometry.IsSteinStructureOn.isLiouvilleVectorField`,
  `SymplecticGeometry.IsSteinStructureOn.contMDiff`,
  `SymplecticGeometry.IsSteinStructureOn.contMDiff_tangent` and
  `SymplecticGeometry.IsSteinStructureOn.isGradientLike`: a Stein structure on all of `M` has a
  symplectic form, a smooth Liouville field of it and a smooth function for which the field is
  gradient-like.
* `SymplecticGeometry.exists_isSteinStructureOn_restrictOpen_top`: on an open set `U` where `J`
  is integrable, a function whose reading on `N` is strictly plurisubharmonic gives a Stein
  structure on all of the manifold `U`, by pulling back that of `isSteinStructureOn_top` along
  the inverse of `IntegrableModel.diffeomorph`.
* `SymplecticGeometry.exists_isSteinStructureOn_restrictOpen_of_le`: the same for a function
  on a larger integrable open set `O ⊇ U` that is strictly plurisubharmonic over `U` when read on
  the complex manifold of `J` on `O`; the field of the structure on `U` is then the image of the
  Liouville field read on that manifold.

## Implementation notes

The field is the Liouville field `TauCeti.SmoothForm.liouvilleField` of the one-form `λ_φ`
(`Liouville/OfPrimitive.lean`), defined pointwise with `ContinuousLinearMap.inverse`, so that
it needs no nondegeneracy to be stated. The contraction identity, the smoothness and the
Liouville property of the field are those of that general field.

The form of `IsSteinStructureOn` is named `σ` rather than `ω`, which the scoped notation of
`ContDiff` takes for analytic smoothness in this file.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.5, Definition 11.15, Remark 11.16
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open Module TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The **Liouville field of a function** `φ` on a complex manifold: the vector field
`X = (ω_φ♭)⁻¹ λ_φ`, where `λ_φ = -dφ ∘ J` and `ω_φ = dλ_φ`, that is the Liouville field
`TauCeti.SmoothForm.liouvilleField` of the one-form `λ_φ`. Where the flat map of `ω_φ` is
invertible, `X` is the vector with `ι_X ω_φ = λ_φ`; elsewhere it is `0`. -/
def dCLiouvilleField (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : (x : M) → TangentSpace 𝓘(ℝ, E) x :=
  ((ofComplexManifold E M).covectorComplexStructure
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).liouvilleField

/-- The Liouville field of `φ` is the Liouville field of the one-form `λ_φ`. -/
theorem dCLiouvilleField_def (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    dCLiouvilleField φ = ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).liouvilleField :=
  (rfl)

/-- **The Liouville field depends only on the germ of the function.** If `ψ` agrees with `φ`
near `x`, then `ψ` and `φ` have the same Liouville field at `x`. -/
theorem dCLiouvilleField_congr_of_eventuallyEq {φ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M}
    (h : (ψ : M → ℝ) =ᶠ[nhds x] φ) :
    dCLiouvilleField ψ x = dCLiouvilleField φ x := by
  have hflat : SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) x =
      SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x := by
    ext v w
    rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
      SmoothBundleForm.eval₂_apply,
      mextDerivₗ_covectorComplexStructure_val_eq_of_manifoldLeviForm_eq
        (manifoldLeviForm_congr_of_eventuallyEq h)]
  have hlam : SmoothForm.degreeOneEquiv ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))) x =
      SmoothForm.degreeOneEquiv ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))) x := by
    ext v
    simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, covectorComplexStructure_apply_vec,
      SmoothForm.mextDerivₗ_ofFunction_apply, h.mvfderiv_eq]
  rw [dCLiouvilleField_def, dCLiouvilleField_def, SmoothForm.liouvilleField_def,
    SmoothForm.liouvilleField_def, hflat, hlam]

/-- At a point where the flat map of `ω_φ` is invertible, `ω_φ(X, w) = λ_φ(w)` for the
Liouville field `X` of `φ`. -/
theorem apply_dCLiouvilleField_of_isInvertible (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).IsInvertible)
    (w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x ![dCLiouvilleField φ x, w] =
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x ![w] := by
  rw [← SmoothBundleForm.eval₂_apply, dCLiouvilleField_def, SmoothForm.eval₂_liouvilleField hx]

/-- **The Liouville field paired with `J w`.** At a point where the flat map of `ω_φ` is
invertible, `ω_φ(X, J w) = dφ(w)` for the Liouville field `X` of `φ`. -/
theorem apply_dCLiouvilleField_toEndomorphism (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).IsInvertible)
    (w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
        ![dCLiouvilleField φ x, (ofComplexManifold E M).toEndomorphism x w] =
      mvfderiv 𝓘(ℝ, E) φ x w := by
  -- `λ_φ(J w) = -dφ(J (J w)) = dφ(w)`
  rw [apply_dCLiouvilleField_of_isInvertible φ hx, covectorComplexStructure_apply_vec,
    SmoothAlmostComplexStructure.apply_apply, SmoothForm.mextDerivₗ_ofFunction_apply, map_neg,
    _root_.neg_neg]

/-- **The Liouville field is unchanged by an affine change of the function.** If
`ψ = A * φ + c₀` with `A ≠ 0`, then `ψ` and `φ` have the same Liouville field: `λ_ψ = A λ_φ`, and
scaling a one-form by a nonzero constant leaves its Liouville field unchanged. -/
theorem dCLiouvilleField_eq_of_eq_mul_add {φ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {A c₀ : ℝ} (hA : A ≠ 0)
    (hψ : ∀ x, ψ x = A * φ x + c₀) : dCLiouvilleField ψ = dCLiouvilleField φ := by
  have hg (x : M) : HasDerivAt (fun t ↦ A * t + c₀) A (φ x) := by
    simpa using ((hasDerivAt_id (φ x)).const_mul A).add_const c₀
  -- `λ_ψ = A λ_φ`.
  have hl := covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt
    (J := ofComplexManifold E M) (g' := ContMDiffMap.const A) hψ hg
  rw [SmoothForm.funSMulₗ_const] at hl
  rw [dCLiouvilleField_def, dCLiouvilleField_def, hl, SmoothForm.liouvilleField_smul hA]

/-- **The rate of change of `φ` along the Liouville field of `g ∘ φ`.** Let `ψ = g ∘ φ`, where the
derivative of `g` at `φ x` is `g' (φ x)` and that of `g'` is `g'' (φ x)`, and let the smooth
functions `a` and `b` be `g' ∘ φ` and `g'' ∘ φ`. At a point where the flat map of `ω_ψ` is
invertible, the Liouville field `X` of `ψ` satisfies
`a dφ(X) = a ω_φ(X, J X) + b (dφ(X)² + dφ(J X)²)`. -/
theorem mul_mvfderiv_dCLiouvilleField_comp {g g' g'' : ℝ → ℝ} {φ ψ a b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hψ : ∀ x, ψ x = g (φ x)) (ha : ∀ x, a x = g' (φ x)) (hb : ∀ x, b x = g'' (φ x))
    (hg : ∀ x, HasDerivAt g (g' (φ x)) (φ x)) (hg' : ∀ x, HasDerivAt g' (g'' (φ x)) (φ x))
    {x : M} (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) x).IsInvertible) :
    a x * mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField ψ x) =
      a x * (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
          ![dCLiouvilleField ψ x, (ofComplexManifold E M).toEndomorphism x (dCLiouvilleField ψ x)] +
      b x * (mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField ψ x) ^ 2 +
        mvfderiv 𝓘(ℝ, E) φ x
          ((ofComplexManifold E M).toEndomorphism x (dCLiouvilleField ψ x)) ^ 2) := by
  -- The wedge is read in degree `0 + 1 + 1`, which is `2` by definition.
  have hcast (u w : TangentSpace 𝓘(ℝ, E) x) :
      ![u, w] ∘ Fin.cast (show 0 + 1 + 1 = 1 + 1 by omega) = ![u, w] := rfl
  -- Evaluate `ι_X ω_ψ = λ_ψ` on `J X`, with `ω_ψ = a ω_φ + b (dφ ∧ λ_φ)` and `λ_ψ = a λ_φ`.
  have key := apply_dCLiouvilleField_of_isInvertible ψ hx
    ((ofComplexManifold E M).toEndomorphism x (dCLiouvilleField ψ x))
  rw [mextDerivₗ_covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt hψ ha hb hg hg',
    covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt (g' := a) hψ
      fun y ↦ ha y ▸ hg y] at key
  simp only [SmoothBundleForm.add_apply, add_apply,
    SmoothForm.coe_funSMulₗ, smul_apply, smul_eq_mul,
    SmoothForm.extDerivWedgeₗ_apply, hcast, RoughForm.wedge_apply_one_one,
    mextDeriv_ofFunction_apply, covectorComplexStructure_apply_vec,
    SmoothForm.mextDerivₗ_ofFunction_apply, SmoothAlmostComplexStructure.apply_apply, map_neg,
    ← mvfderiv_eq_mfderiv_apply] at key
  linear_combination -key

variable [FiniteDimensional ℂ E]

/-- **The Liouville field is the gradient of `φ` for `ω_φ(·, J ·)`.** At a point `x` where `φ` is
strictly plurisubharmonic, a tangent vector `v` with `ω_φ(v, J w) = dφ(w)` for every `w` is the
Liouville field of `φ` at `x`. -/
theorem dCLiouvilleField_eq_of_forall {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M}
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : ∀ w, (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
        ![v, (ofComplexManifold E M).toEndomorphism x w] = mvfderiv 𝓘(ℝ, E) φ x w) :
    dCLiouvilleField φ x = v := by
  have hinv := isInvertible_flat_mextDerivₗ_covectorComplexStructure hφ
  -- The flat map of `ω_φ` at `x` is injective, and takes the same value at both vectors.
  refine hinv.injective (ContinuousLinearMap.ext fun u ↦ ?_)
  obtain ⟨w, rfl⟩ := (ofComplexManifold E M).surjective x u
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
    SmoothBundleForm.eval₂_apply, apply_dCLiouvilleField_toEndomorphism φ hinv, hv]

/-- **The Liouville field through the Levi form.** At a point `x` where `φ` is strictly
plurisubharmonic, `4 Re L_φ(X, w) = dφ(w)` for the Liouville field `X` of `φ` and every tangent
vector `w`. -/
theorem four_mul_re_manifoldLeviForm_dCLiouvilleField {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M}
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) (w : TangentSpace 𝓘(ℝ, E) x) :
    4 * (manifoldLeviForm E φ x (dCLiouvilleField φ x) w).re = mvfderiv 𝓘(ℝ, E) φ x w := by
  rw [← mextDerivₗ_covectorComplexStructure_apply_toEndomorphism,
    apply_dCLiouvilleField_toEndomorphism φ
      (isInvertible_flat_mextDerivₗ_covectorComplexStructure hφ)]

/-- Where `ω_φ` is nondegenerate, the Liouville field `X` of `φ` satisfies `ι_X ω_φ = λ_φ`. -/
theorem interior_dCLiouvilleField (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hω : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))) :
    RoughForm.interior (dCLiouvilleField φ) (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val =
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val := by
  rw [dCLiouvilleField_def, SmoothForm.interior_liouvilleField hω]

/-- Where `ω_φ` is nondegenerate, the Liouville field of `φ` is smooth. -/
theorem contMDiff_dCLiouvilleField (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hω : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (dCLiouvilleField φ)) := by
  rw [dCLiouvilleField_def]
  exact SmoothForm.contMDiff_liouvilleField hω

variable {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- **The Liouville field of `φ` is a Liouville field** where `ω_φ` is nondegenerate:
`L_X ω_φ = ω_φ`. -/
theorem isLiouvilleVectorField_dCLiouvilleField
    (hω : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))) :
    IsLiouvilleVectorField (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val (dCLiouvilleField φ) := by
  rw [dCLiouvilleField_def]
  exact SmoothForm.isLiouvilleVectorField_liouvilleField hω

/-- **A criterion for the Liouville field to lie in a subspace.** Let `φ` be strictly
plurisubharmonic at `x`, and let `T` and `N` be real subspaces of the tangent space at `x` with
`T + N` the whole tangent space, such that `dφ` vanishes on `N` at `x` and `ω_φ(u, J n) = 0`
for `u ∈ T` and `n ∈ N`. Then the Liouville field of `φ` at `x` lies in `T`. -/
theorem dCLiouvilleField_mem_of_codisjoint {x : M}
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x)
    {T N : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} (hTN : Codisjoint T N)
    (hdφ : ∀ n ∈ N, mvfderiv 𝓘(ℝ, E) φ x n = 0)
    (hω : ∀ u ∈ T, ∀ n ∈ N, (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
        ![u, (ofComplexManifold E M).toEndomorphism x n] = 0) :
    dCLiouvilleField φ x ∈ T := by
  obtain ⟨u, n, hu, hn, hX⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hTN (dCLiouvilleField φ x)
  -- `ω_φ(X, J n) = dφ(n) = 0`, and `ω_φ(u, J n) = 0`, so `ω_φ(n, J n) = 0`.
  have key := apply_dCLiouvilleField_toEndomorphism φ
    (isInvertible_flat_mextDerivₗ_covectorComplexStructure hφ) n
  rw [← hX, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_add_left,
    SmoothBundleForm.eval₂_apply, hω u hu n hn, zero_add, hdφ n hn] at key
  -- So `g_φ(n, n) = 0`, and strict plurisubharmonicity at `x` forces `n = 0`.
  obtain rfl : n = 0 := by
    by_contra hn0
    exact (leviMetric_apply_self_pos hφ hn0).ne' (leviMetric_apply φ x n n ▸ key)
  simpa [← hX] using hu

/-- **The Liouville field is smooth where `ω_φ` is nondegenerate.** If the flat map of `ω_φ` is
invertible at `x`, as it is where `φ` is strictly plurisubharmonic
(`isInvertible_flat_mextDerivₗ_covectorComplexStructure`), the Liouville field of `φ` is smooth
at `x`, as a map into the tangent bundle. -/
theorem contMDiffAt_dCLiouvilleField {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).IsInvertible) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (dCLiouvilleField φ)) x := by
  rw [dCLiouvilleField_def]
  exact SmoothForm.contMDiffAt_liouvilleField hx

/-- **`φ` increases along its Liouville field.** At a point `x` where `φ` is strictly
plurisubharmonic and the Liouville field `X` of `φ` does not vanish, `dφ(X) = ω_φ(X, J X) > 0`.
-/
theorem mvfderiv_dCLiouvilleField_pos {x : M} (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (h : dCLiouvilleField φ x ≠ 0) : 0 < mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField φ x) := by
  rw [← apply_dCLiouvilleField_toEndomorphism φ
    (isInvertible_flat_mextDerivₗ_covectorComplexStructure hφ), ← SmoothBundleForm.eval₂_apply]
  exact leviMetric_apply φ x _ _ ▸ leviMetric_apply_self_pos hφ h

omit [FiniteDimensional ℂ E] in
/-- **The zeros of the Liouville field are critical points.** At a point `x` where the flat map
of `ω_φ` is invertible and the Liouville field of `φ` vanishes, the differential of `φ`
vanishes: `dφ(w) = ω_φ(X, J w)` for every `w`. -/
theorem mvfderiv_eq_zero_of_dCLiouvilleField_eq_zero {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x).IsInvertible)
    (h : dCLiouvilleField φ x = 0) :
    mvfderiv 𝓘(ℝ, E) φ x = 0 := by
  ext w
  rw [zero_apply, ← apply_dCLiouvilleField_toEndomorphism φ hx w, h]
  exact ContinuousAlternatingMap.map_coord_zero _ 0 rfl

/-- **The Liouville field of a strictly plurisubharmonic function is a gradient.** If `φ` is
strictly plurisubharmonic at every point, the Liouville field of `φ` is the gradient of `φ` for
the Kähler metric `g(u, w) = ω_φ(u, J w)` of the compatible pair `(ω_φ, J)`. -/
theorem dCLiouvilleField_eq_mgradient (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    letI := (isKahler_mextDerivₗ_covectorComplexStructure hφ).compatible.riemannianBundle
    dCLiouvilleField φ = mgradient 𝓘(ℝ, E) φ := by
  have hK := isKahler_mextDerivₗ_covectorComplexStructure hφ
  let := hK.compatible.riemannianBundle
  funext x
  refine eq_mgradient_iff.2 fun v ↦ ?_
  -- `g(X, v) = ω_φ(X, J v) = λ_φ(J v) = -dφ(J J v) = dφ(v)`
  rw [hK.compatible.inner_eq_eval₂, SmoothBundleForm.eval₂_apply,
    apply_dCLiouvilleField_toEndomorphism φ (hK.isSymplectic.isNondegenerate.isInvertible_flat x)]

/-- **The Liouville field of a strictly plurisubharmonic function is gradient-like** for the
function. -/
theorem isGradientLike_dCLiouvilleField (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    IsGradientLike φ (dCLiouvilleField φ) := by
  rw [dCLiouvilleField_eq_mgradient hφ, SmoothTwoForm.Compatible.riemannianBundle_def]
  exact isGradientLike_mgradient _ _

/-- **The primitive of `g ∘ φ` through the Liouville field of `φ`.** Let `ψ = g ∘ φ` and
`a = g' ∘ φ`, where `g'` is the derivative of `g` at the values of `φ`, and let the smooth field
`X` be the Liouville field of `φ`. If `ω_φ` is nondegenerate, then `λ_ψ = a ι_X ω_φ`. -/
theorem funSMulₗ_interiorₗ_dCLiouvilleField_comp {g g' : ℝ → ℝ} {ψ a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hψ : ∀ x, ψ x = g (φ x)) (ha : ∀ x, a x = g' (φ x))
    (hg : ∀ x, HasDerivAt g (g' (φ x)) (φ x))
    (hω : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))))
    {X : Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯} (hX : ⇑X = dCLiouvilleField φ) :
    SmoothForm.funSMulₗ a (SmoothTwoForm.interiorₗ (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) X) =
      (ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)) := by
  have hl : SmoothTwoForm.interiorₗ (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) X =
      (ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)) :=
    Subtype.ext ((SmoothTwoForm.coe_interiorₗ _).trans (hX ▸ interior_dCLiouvilleField φ hω))
  rw [hl, covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt (g' := a) hψ
    fun x ↦ ha x ▸ hg x]

/-- **The form of `g ∘ φ` is a rescaled form.** Let `ψ = g ∘ φ` and `a = g' ∘ φ`, where `g'` is
the derivative of `g` at the values of `φ`, and let the smooth field `X` be the Liouville field
of `φ`. If `ω_φ` is nondegenerate, then `ω_ψ` is the rescaled form `d(a ι_X ω_φ)`. -/
theorem rescaledForm_dCLiouvilleField_comp {g g' : ℝ → ℝ} {ψ a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hψ : ∀ x, ψ x = g (φ x)) (ha : ∀ x, a x = g' (φ x))
    (hg : ∀ x, HasDerivAt g (g' (φ x)) (φ x))
    (hω : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))))
    {X : Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯} (hX : ⇑X = dCLiouvilleField φ) :
    rescaledForm (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) X a =
      mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ))) := by
  rw [rescaledForm_def, funSMulₗ_interiorₗ_dCLiouvilleField_comp hψ ha hg hω hX]

/-- **The Liouville field of `g ∘ φ` is a rescaled field.** Let `φ` be strictly plurisubharmonic
at every point, `ψ = g ∘ φ` and `a = g' ∘ φ`, where `g'` is the derivative of `g` and `g''` that
of `g'` at the values of `φ`, with `g' > 0` and `g'' ≥ 0` there, and let the smooth field `X` be
the Liouville field of `φ`. Then the Liouville field of `ψ` is the rescaled field
`(a / (a + da(X))) X`. -/
theorem dCLiouvilleField_comp_eq_rescaledField {g g' g'' : ℝ → ℝ} {ψ a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) (hψ : ∀ x, ψ x = g (φ x))
    (ha : ∀ x, a x = g' (φ x)) (hg : ∀ x, HasDerivAt g (g' (φ x)) (φ x))
    (hg' : ∀ x, HasDerivAt g' (g'' (φ x)) (φ x)) (hg'₀ : ∀ x, 0 < g' (φ x))
    (hg''₀ : ∀ x, 0 ≤ g'' (φ x))
    {X : Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯} (hX : ⇑X = dCLiouvilleField φ) :
    dCLiouvilleField ψ = rescaledField X a := by
  have hnd := (isKahler_mextDerivₗ_covectorComplexStructure hφ).isNondegenerate
  -- `a + da(X) = g'(φ) + g''(φ) dφ(X) > 0`, as `dφ(X) ≥ 0`.
  have hne (x : M) : a x + mvfderiv 𝓘(ℝ, E) a x (X x) ≠ 0 := by
    have hd := (isGradientLike_dCLiouvilleField hφ).mvfderiv_apply_nonneg x
    rw [show ⇑a = g' ∘ ⇑φ from funext ha, mvfderiv_comp_apply_of_differentiableAt
      (hg' x).differentiableAt (φ.contMDiff.mdifferentiableAt (by simp)),
      (hg' x).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Function.comp_apply, hX]
    exact (add_pos_of_pos_of_nonneg (hg'₀ x) (mul_nonneg hd (hg''₀ x))).ne'
  funext x
  have hl := covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt
    (J := ofComplexManifold E M) (g' := a) hψ fun y ↦ ha y ▸ hg y
  have hXx : X x = SmoothForm.liouvilleField ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))) x := by
    rw [hX, dCLiouvilleField_def]
  rw [dCLiouvilleField_def, hl, rescaledField_apply, hXx]
  exact SmoothForm.liouvilleField_funSMulₗ (hnd.nondegenerate_bilinFormAt x)
    (ha x ▸ hg'₀ x).ne' (hXx ▸ hne x)

/-- **The Liouville field of `exp ∘ φ` moves `φ` at a bounded rate.** If `φ` is strictly
plurisubharmonic at every point and `ψ = exp ∘ φ`, then
`0 ≤ dφ(X) ≤ 1` for the Liouville field `X` of `ψ`. -/
theorem mvfderiv_dCLiouvilleField_exp_comp_mem_Icc {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) (hψ : ⇑ψ = Real.exp ∘ φ)
    (x : M) : mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField ψ x) ∈ Set.Icc 0 1 := by
  have hψφ : ∀ y, IsManifoldStrictlyPlurisubharmonicAt E ψ y := fun y ↦
    hψ ▸ (hφ y).exp_comp (φ.contMDiff.contMDiffAt.of_le (by simp))
  have hω := (isKahler_mextDerivₗ_covectorComplexStructure hψφ).isSymplectic.isNondegenerate
  have hψx (y : M) : ψ y = Real.exp (φ y) := congrFun hψ y
  have key := mul_mvfderiv_dCLiouvilleField_comp (a := ψ) (b := ψ) hψx hψx hψx
    (fun _ ↦ Real.hasDerivAt_exp _) (fun _ ↦ Real.hasDerivAt_exp _) (hω.isInvertible_flat x)
  set X := dCLiouvilleField ψ x
  have hpos : 0 < ψ x := hψx x ▸ Real.exp_pos _
  -- `ω_φ(X, J X) ≥ 0`, since `ω_φ` tames `J`.
  have hωX : 0 ≤ (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))).val x
        ![X, (ofComplexManifold E M).toEndomorphism x X] := by
    have hK := isKahler_mextDerivₗ_covectorComplexStructure hφ
    simpa only [SmoothBundleForm.eval₂_apply] using hK.compatible.tames.eval₂_nonneg x X
  -- `dφ(X) = ω_φ(X, J X) + dφ(X)² + dφ(J X)²`
  have e := mul_left_cancel₀ hpos.ne' (key.trans (mul_add _ _ _).symm)
  constructor <;>
    nlinarith [sq_nonneg (mvfderiv 𝓘(ℝ, E) φ x ((ofComplexManifold E M).toEndomorphism x X))]

/-- **The Liouville field of `exp ∘ φ` is complete** for a Stein function `φ` on a Hausdorff
complex manifold: `φ` is proper, and changes at a rate in `[0, 1]` along the field. -/
theorem isCompleteVectorField_dCLiouvilleField_exp_comp [T2Space M] {φ : M → ℝ}
    {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hφ : IsSteinFunction E φ) (hψ : ⇑ψ = Real.exp ∘ φ) :
    IsCompleteVectorField (dCLiouvilleField ψ) := by
  have hω := (isKahler_mextDerivₗ_covectorComplexStructure fun y ↦
    hψ ▸ hφ.exp_comp.isStrictlyPlurisubharmonic y).isSymplectic.isNondegenerate
  refine isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le
    ((contMDiff_dCLiouvilleField ψ hω).of_le (by simp)) hφ.isProperMap
    (hφ.contMDiff.mdifferentiable (by simp)) (C := 1) fun x ↦ ?_
  obtain ⟨h0, h1⟩ : mvfderiv 𝓘(ℝ, E) φ x (dCLiouvilleField ψ x) ∈ Set.Icc 0 1 :=
    mvfderiv_dCLiouvilleField_exp_comp_mem_Icc (φ := ⟨φ, hφ.contMDiff⟩)
      hφ.isStrictlyPlurisubharmonic hψ x
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **A convex reparametrization makes the Liouville field of a Stein function complete.** For a
Stein function `φ` on a Hausdorff complex manifold there is a smooth `h : ℝ → ℝ` with `h' > 0`
and `h'' ≥ 0` such that the Liouville field of the Stein function `h ∘ φ`
(`SymplecticGeometry.IsSteinFunction.comp`) is complete; `h = exp` works. -/
theorem IsSteinFunction.exists_comp_isCompleteVectorField [T2Space M] {φ : M → ℝ}
    (hφ : IsSteinFunction E φ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t, 0 ≤ iteratedDeriv 2 h t) ∧
      ∃ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ⇑ψ = h ∘ φ ∧ IsCompleteVectorField (dCLiouvilleField ψ) :=
  ⟨Real.exp, Real.contDiff_exp,
    fun t ↦ by simp [Real.exp_pos], fun t ↦ by simp [(Real.exp_pos t).le],
    ⟨Real.exp ∘ φ, hφ.exp_comp.contMDiff⟩, rfl,
    isCompleteVectorField_dCLiouvilleField_exp_comp hφ rfl⟩

/-! ### The Weinstein structure of a Stein function -/

/-- **The Weinstein structure of a Stein function with complete Liouville field.** If `ψ` is a
generalized Morse Stein function whose Liouville field `X` is complete, then `(ω_ψ, X, ψ)` is a
Weinstein structure, where `ω_ψ = d(-dψ ∘ J)`. -/
theorem IsSteinFunction.isWeinsteinStructure {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hS : IsSteinFunction E ψ) (hm : IsGeneralizedMorse E ψ)
    (hc : IsCompleteVectorField (dCLiouvilleField ψ)) :
    IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) (dCLiouvilleField ψ) ψ :=
  have hω := hS.isSymplectic
  { isSymplectic := hω
    contMDiff_field := contMDiff_dCLiouvilleField ψ hω.isNondegenerate
    isLiouvilleVectorField := isLiouvilleVectorField_dCLiouvilleField hω.isNondegenerate
    isCompleteVectorField := hc
    isProperMap := hS.isProperMap
    bddBelow := hS.bddBelow
    isGeneralizedMorse := hm
    isGradientLike := isGradientLike_dCLiouvilleField hS.isStrictlyPlurisubharmonic }

/-- **The Weinstein structure of `exp ∘ φ`.** If `φ` is a Stein function on a Hausdorff complex
manifold that is generalized Morse, and `ψ = exp ∘ φ`, then `ψ` is a Stein function and
`(ω_ψ, X, ψ)` is a Weinstein structure, where `ω_ψ = d(-dψ ∘ J)` and `X` is the Liouville field
of `ψ`. -/
theorem IsSteinFunction.isWeinsteinStructure_comp [T2Space M] {φ : M → ℝ}
    {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hφ : IsSteinFunction E φ) (hm : IsGeneralizedMorse E φ)
    (hψ : ⇑ψ = Real.exp ∘ φ) :
    IsSteinFunction E ψ ∧
      IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) (dCLiouvilleField ψ) ψ := by
  have hS : IsSteinFunction E ψ := hψ ▸ hφ.exp_comp
  exact ⟨hS, hS.isWeinsteinStructure
    (hψ ▸ hm.comp Real.contDiff_exp fun x ↦ by simp [Real.exp_pos])
    (isCompleteVectorField_dCLiouvilleField_exp_comp hφ hψ)⟩

/-- **From Stein to Weinstein.** For a Stein function `φ` on a Hausdorff complex manifold there
is a Morse Stein function `φ'` within `C⁰` distance `1` of `φ`, whose critical points have real
Morse index at most `dim_ℂ E`, such that `ψ = exp ∘ φ'` is a Morse Stein function and
`(ω_ψ, X, ψ)` is a Weinstein structure, where `ω_ψ = d(-dψ ∘ J)` and `X` is the Liouville field
of `ψ`. -/
theorem IsSteinFunction.exists_isWeinsteinStructure [T2Space M] {φ : M → ℝ}
    (hφ : IsSteinFunction E φ) :
    ∃ φ' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, IsMorse 𝓘(ℝ, E) φ' ∧ IsSteinFunction E φ' ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) φ', manifoldMorseIndex 𝓘(ℝ, E) φ' x ≤ finrank ℂ E) ∧
      (∀ x, |φ' x - φ x| < 1) ∧
      ∃ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ⇑ψ = Real.exp ∘ φ' ∧ IsMorse 𝓘(ℝ, E) ψ ∧
        IsSteinFunction E ψ ∧
        IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
          ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) (dCLiouvilleField ψ) ψ := by
  obtain ⟨φ', hm, hS, hi, hd⟩ := hφ.exists_isMorse
  let ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨Real.exp ∘ φ', hS.exp_comp.contMDiff⟩
  have hψ : ⇑ψ = Real.exp ∘ φ' := rfl
  obtain ⟨hSψ, hW⟩ := hS.isWeinsteinStructure_comp hm.isGeneralizedMorse hψ
  refine ⟨φ', hm, hS, hi, hd, ψ, hψ, ?_, hSψ, hW⟩
  rw [hψ]
  exact hm.scalar_comp (fun _ ↦ Real.contDiff_exp.contDiffAt) fun _ ↦ by
    simp [(Real.exp_pos _).ne']

/-! ### Naturality under holomorphic maps -/

section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N] {h : M → N}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ E'] in
/-- **The form `ω_φ` is natural under holomorphic maps.** For a smooth pseudoholomorphic map
`h : M → N` of complex manifolds and `φ = ψ ∘ h`, the pullback by `h` of the form
`ω_ψ = d(-dψ ∘ J)` of `ψ` is the form `ω_φ` of `φ`. -/
theorem mpullback_mextDerivₗ_covectorComplexStructure_of_eq_comp
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ h)
    (hhol : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' N) h)
    {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {ψ : C^∞⟮𝓘(ℝ, E'), N; ℝ⟯} (hφ : ⇑φ = ψ ∘ h) :
    SmoothForm.mpullback h hh (mextDerivₗ 𝓘(ℝ, E') 1
      ((ofComplexManifold E' N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E') 0 (SmoothForm.ofFunction ψ)))) =
      mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))) := by
  -- `h^* ψ = φ` as `0`-forms, so `h^* ω_ψ = ω_φ` by the naturality of `potentialForm`.
  have hψφ : SmoothForm.mpullback h hh (SmoothForm.ofFunction ψ) = SmoothForm.ofFunction φ := by
    ext1
    simp [TauCeti.mpullback_ofFunction, hφ]
  rw [← four_smul_potentialForm, ← four_smul_potentialForm, SmoothForm.mpullback_smul,
    mpullback_potentialForm hh hhol, hψφ]

/-- **The Liouville field is natural under local biholomorphisms.** Let `h : M → N` be a
holomorphic map of complex manifolds, and `φ = ψ ∘ h`. At a point `x` where `ψ` is strictly
plurisubharmonic at `h x` and the complex derivative of `h` is bijective, the differential of `h`
carries the Liouville field of `φ` at `x` to that of `ψ` at `h x`. There `φ` is strictly
plurisubharmonic too, by Tau Ceti's `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp`. -/
theorem mfderiv_dCLiouvilleField_of_eq_comp (hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') h)
    {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {ψ : C^∞⟮𝓘(ℝ, E'), N; ℝ⟯} (hφ : ⇑φ = ψ ∘ h) {x : M}
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E' ψ (h x))
    (hbij : Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') h x)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x (dCLiouvilleField φ x) = dCLiouvilleField ψ (h x) := by
  have hc : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ h := hhol.contMDiff
  have hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ h := hhol.contMDiff_real
  -- `φ = ψ ∘ h` is strictly plurisubharmonic at `x`, so the flat map of `ω_φ` is invertible.
  have hφx : IsManifoldStrictlyPlurisubharmonicAt E φ x := by
    rw [hφ]
    exact hψ.comp (ψ.contMDiff.contMDiffAt.of_le (by simp)) (hc.contMDiffAt.of_le (by simp))
      hbij.1
  -- The real derivative of `h` at `x` agrees with the complex one, so it is onto as well.
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x) := fun w' ↦
    (hbij.2 w').imp fun w hw ↦
      ((hhol x).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ w).trans hw
  -- It suffices that `ω_ψ(dh X, J (dh w)) = dψ(dh w)` for every `w`, `X` the field of `φ`.
  refine (dCLiouvilleField_eq_of_forall hψ fun w' ↦ ?_).symm
  obtain ⟨w, rfl⟩ := hsurj w'
  -- `J x v` is notation for `J.toEndomorphism x v`, by the coercion of Tau Ceti's structure.
  have hJ : (ofComplexManifold E' N).toEndomorphism (h x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x w) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x ((ofComplexManifold E M).toEndomorphism x w) :=
    ((hhol x).mfderiv_ofComplexManifold_apply w).symm
  -- `h^* ω_ψ = ω_φ`, evaluated on `X` and `J w`.
  have hω := congrArg (fun α : SmoothForm 𝓘(ℝ, E) M ℝ 2 ↦
      α.val x ![dCLiouvilleField φ x, (ofComplexManifold E M).toEndomorphism x w])
    (mpullback_mextDerivₗ_covectorComplexStructure_of_eq_comp hh
      (isPseudoholomorphic_ofComplexManifold_iff.2 hhol) hφ)
  simp only [SmoothForm.coe_mpullback, TauCeti.mpullback_apply_pair] at hω
  rw [hJ, hω, apply_dCLiouvilleField_toEndomorphism φ
      (isInvertible_flat_mextDerivₗ_covectorComplexStructure hφx), hφ,
    mvfderiv_comp_apply x (ψ.contMDiff.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp))]

end Naturality
end SymplecticGeometry

/-! ### Stein structures on an open set -/

namespace SymplecticGeometry

open TopologicalSpace Module TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure

section SteinStructureOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {O : Opens M}

variable [FiniteDimensional ℂ E]

/-- **A Stein structure on an open set.** For an almost complex structure `J` on the real
manifold `M`, a two-form `σ`, a vector field `X` and a function `f` on `M`, and an open set `O`
of `M`, `(J, σ, X, f)` is a Stein structure on `O` when `J` is integrable on `O`, so that `O`
is a complex manifold `N` through `e : N → M` (`IntegrableModel.val`), `f` is smooth on `O`,
and, writing `φ = f ∘ e`, `φ` is strictly plurisubharmonic on `N`, `σ` pulls back along `e` to
`ω_φ = d(-dφ ∘ i)`, the form of `IsSteinFunction.isWeinsteinStructure`, and `de` carries the
Liouville field of `φ` (`dCLiouvilleField`) to `X`. -/
structure IsSteinStructureOn (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ)
    (O : Opens M) : Prop where
  /-- The almost complex structure is integrable on `O`. -/
  isIntegrable : (J.restrictOpen O).IsIntegrable
  /-- The function is smooth on `O`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O
  /-- The function, read on the complex manifold of `J` on `O`, is strictly plurisubharmonic. -/
  isStrictlyPlurisubharmonic :
    ∀ p, IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal isIntegrable contMDiffOn) p
  /-- The two-form pulls back to the form `d(-dφ ∘ i)` of the function `φ` read on the complex
  manifold of `J` on `O`. -/
  mpullback_eq :
    SmoothForm.mpullback (IntegrableModel.val isIntegrable)
        (IntegrableModel.contMDiff_val isIntegrable) σ =
      mextDerivₗ 𝓘(ℝ, E) 1
        (covectorComplexStructure
          (ofComplexManifold E ((J.restrictOpen O).IntegrableModel isIntegrable))
          (mextDerivₗ 𝓘(ℝ, E) 0
            (SmoothForm.ofFunction (IntegrableModel.compVal isIntegrable contMDiffOn))))
  /-- The vector field is the image of the Liouville field of the function read on the complex
  manifold of `J` on `O`. -/
  mfderiv_dCLiouvilleField (p) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (IntegrableModel.val isIntegrable) p
        (dCLiouvilleField (IntegrableModel.compVal isIntegrable contMDiffOn) p) =
      X (IntegrableModel.val isIntegrable p)

variable {J J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {σ σ' : SmoothTwoForm 𝓘(ℝ, E) M}
  {X X' : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f f' : M → ℝ}

/-- A Stein structure on `O` depends only on the data on `O`: if `J'`, `σ'`, `X'` and `f'` agree
with `J`, `σ`, `X` and `f` at every point of `O`, then they form a Stein structure on `O` too. -/
theorem IsSteinStructureOn.congr (h : IsSteinStructureOn J σ X f O)
    (hJ : ∀ x ∈ O, J'.toEndomorphism x = J.toEndomorphism x)
    (hσ : ∀ x ∈ O, σ'.val x = σ.val x) (hX : ∀ x ∈ O, X' x = X x) (hf : Set.EqOn f' f O) :
    IsSteinStructureOn J' σ' X' f' O := by
  have hR : J'.restrictOpen O = J.restrictOpen O := by
    ext x v
    simp only [restrictOpen_apply, hJ x x.property]
  obtain ⟨hK, hc, hpsh, hpull, hfield⟩ := h
  have hc' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' O := hc.congr hf
  rw [← IntegrableModel.compVal_congr hK hc hc' hf] at hpsh hpull hfield
  -- The structure sees `J` only through `J.restrictOpen O`, which is that of `J'`.
  generalize hL : J.restrictOpen O = L at hK hpsh hpull hfield
  obtain rfl : J'.restrictOpen O = L := hR.trans hL
  refine ⟨hK, hc', hpsh, ?_, fun p ↦ ?_⟩
  · rw [← hpull]
    ext p v
    rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply, hσ _ (IntegrableModel.val_mem hK p)]
  · rw [hfield p, hX _ (IntegrableModel.val_mem hK p)]

/-- **A Stein structure is determined by its function.** If `(J, σ, X, f)` and `(J, σ', X', f')`
are Stein structures on `O` with the same almost complex structure `J`, and `f'` agrees with `f`
on `O`, then `σ'` agrees with `σ` and `X'` with `X` at every point of `O`. -/
theorem IsSteinStructureOn.eq_of_eqOn (h : IsSteinStructureOn J σ X f O)
    (h' : IsSteinStructureOn J σ' X' f' O) (hf : Set.EqOn f' f O) {x : M} (hx : x ∈ O) :
    σ'.val x = σ.val x ∧ X' x = X x := by
  obtain ⟨hK, hc, -, hpull, hfield⟩ := h
  obtain ⟨_, hc', -, hpull', hfield'⟩ := h'
  rw [IntegrableModel.compVal_congr hK hc hc' hf, ← hpull] at hpull'
  rw [IntegrableModel.compVal_congr hK hc hc' hf] at hfield'
  -- Both structures are read at the point `p` of the complex manifold of `J` on `O` over `x`.
  obtain ⟨p, rfl⟩ : x ∈ Set.range (IntegrableModel.val hK) := by
    rwa [IntegrableModel.range_val]
  refine ⟨?_, by rw [← hfield p, ← hfield' p]⟩
  have H := congrFun (congrArg Subtype.val hpull') p
  rwa [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    TauCeti.mpullback_apply_eq_mpullback_apply_iff
      (IntegrableModel.bijective_mfderiv_val hK p).2] at H

/-- **Adding a constant to the function.** For a real constant `c`, `(J, σ, X, f + c)` is a Stein
structure on `O` exactly when `(J, σ, X, f)` is one. -/
@[simp]
theorem isSteinStructureOn_add_const_iff (c : ℝ) :
    IsSteinStructureOn J σ X (fun x ↦ f x + c) O ↔ IsSteinStructureOn J σ X f O := by
  have key {g : M → ℝ} (a : ℝ) (h : IsSteinStructureOn J σ X g O) :
      IsSteinStructureOn J σ X (fun x ↦ g x + a) O := by
    obtain ⟨hK, hc, hpsh, hpull, hfield⟩ := h
    have hc' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x ↦ g x + a) O := hc.add contMDiffOn_const
    have happ (p) : IntegrableModel.compVal hK hc' p = IntegrableModel.compVal hK hc p + a := by
      simp
    -- The one-form `-dφ ∘ i` does not see the constant.
    have hl := covectorComplexStructure_mextDerivₗ_ofFunction_comp_of_hasDerivAt
      (J := ofComplexManifold E ((J.restrictOpen O).IntegrableModel hK)) (g := (· + a))
      (g' := ContMDiffMap.const 1) happ fun _ ↦ (hasDerivAt_id _).add_const a
    rw [SmoothForm.funSMulₗ_const, one_smul] at hl
    refine ⟨hK, hc', fun p ↦ ?_, by rw [hpull, hl], fun p ↦ ?_⟩
    · rw [show ⇑(IntegrableModel.compVal hK hc') = fun y ↦ 1 * IntegrableModel.compVal hK hc y + a
        from funext fun y ↦ by rw [happ, one_mul]]
      exact (hpsh p).const_mul_add a one_pos
    · rw [dCLiouvilleField_eq_of_eq_mul_add (φ := IntegrableModel.compVal hK hc) one_ne_zero
        fun y ↦ by rw [happ, one_mul], hfield p]
  exact ⟨fun h ↦ by simpa using key (-c) h, key c⟩

/-- For a real constant `c`, `(J, σ, X, f - c)` is a Stein structure on `O` exactly when
`(J, σ, X, f)` is one. -/
@[simp]
theorem isSteinStructureOn_sub_const_iff (c : ℝ) :
    IsSteinStructureOn J σ X (fun x ↦ f x - c) O ↔ IsSteinStructureOn J σ X f O := by
  simp only [sub_eq_add_neg, isSteinStructureOn_add_const_iff]

open IntegrableModel in
/-- **Strict plurisubharmonicity moves along the induced map.** Let `K'` and `K` be integrable
structures on open sets `O'` of `M'` and `O` of `M`, with complex manifolds `N'` and `N` and
maps `e' : N' → M'`, `e : N → M` (`IntegrableModel.val`), and let `q : M' → M` be a local
diffeomorphism on `O'` that sends `O'` into `O` and whose restriction `O' → O` is
pseudoholomorphic, with induced local biholomorphism `g : N' → N` (`IntegrableModel.map`). For
`f` smooth on `O` and `f' = f ∘ q` smooth on `O'`, write `φ = f ∘ e` and `φ' = f' ∘ e'`, so that
`φ' = φ ∘ g`. Then `φ` is strictly plurisubharmonic at `g p` exactly when `φ'` is strictly
plurisubharmonic at `p`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_compVal_map_iff {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M'] {O' : Opens M'}
    {K : SmoothAlmostComplexStructure 𝓘(ℝ, E) O} {K' : SmoothAlmostComplexStructure 𝓘(ℝ, E) O'}
    (hK' : K'.IsIntegrable) (hK : K.IsIntegrable) {q : M' → M} (hqO : Set.MapsTo q O' O)
    (hq : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q O')
    (hqK : IsPseudoholomorphic K' K (hqO.restrict q O' O)) {f : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) {f' : M' → ℝ} (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' O')
    (hff' : f ∘ q = f') (p : K'.IntegrableModel hK') :
    IsManifoldStrictlyPlurisubharmonicAt E (compVal hK hf) (map hK' hK hqO p) ↔
      IsManifoldStrictlyPlurisubharmonicAt E (compVal hK' hf') p := by
  have hc : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (map hK' hK hqO) :=
    (mdifferentiable_map hK' hK hqO hqK).contMDiff
  have hbij := bijective_mfderiv_map hK' hK hqO hq hqK p
  have hφc := (compVal hK hf).contMDiff.contMDiffAt.of_le (m := 2) (x := map hK' hK hqO p)
    (by simp)
  rw [← compVal_comp_map hK' hK hqO hf hf' hff']
  exact ⟨fun h ↦ h.comp hφc (hc.contMDiffAt.of_le (by simp)) hbij.1,
    fun h ↦ h.of_comp hφc (hc.contMDiffAt.of_le (by simp)) hbij.2⟩

open IntegrableModel in
/-- **The Liouville field moves along the induced map.** In the setting of
`isManifoldStrictlyPlurisubharmonicAt_compVal_map_iff`, with its `N'`, `N`, `e'`, `e`, `g`, `φ`
and `φ'`, let `ε : N' → M` be any map equal to `q ∘ e'`. If `φ` is strictly plurisubharmonic at
`g p`, then the derivative `de` of `e` at `g p` sends the Liouville field of `φ` at `g p` to the
image under the derivative `dε` of `ε` at `p` of the Liouville field of `φ'` at `p`. -/
theorem mfderiv_val_dCLiouvilleField_compVal_map {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M'] {O' : Opens M'}
    {K : SmoothAlmostComplexStructure 𝓘(ℝ, E) O} {K' : SmoothAlmostComplexStructure 𝓘(ℝ, E) O'}
    (hK' : K'.IsIntegrable) (hK : K.IsIntegrable) {q : M' → M} (hqO : Set.MapsTo q O' O)
    (hq : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q O')
    (hqK : IsPseudoholomorphic K' K (hqO.restrict q O' O)) {f : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) {f' : M' → ℝ} (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' O')
    (hff' : f ∘ q = f') {ε : K'.IntegrableModel hK' → M} (hqε : q ∘ val hK' = ε)
    {p : K'.IntegrableModel hK'}
    (h : IsManifoldStrictlyPlurisubharmonicAt E (compVal hK hf) (map hK' hK hqO p)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) (map hK' hK hqO p)
        (dCLiouvilleField (compVal hK hf) (map hK' hK hqO p)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ε p (dCLiouvilleField (compVal hK' hf') p) := by
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (map hK' hK hqO) :=
    contMDiff_map hK' hK hqO hq.contMDiffOn
  rw [← hqε, ← val_comp_map hK' hK hqO, mfderiv_comp_apply p
      ((contMDiff_val hK).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    mfderiv_dCLiouvilleField_of_eq_comp (mdifferentiable_map hK' hK hqO hqK)
      (compVal_comp_map hK' hK hqO hf hf' hff').symm h
      (bijective_mfderiv_map hK' hK hqO hq hqK p)]

open IntegrableModel in
/-- **The pointwise conditions of a Stein structure move along the induced map.** Let `K'` and
`K` be integrable structures on open sets `O'` of `M'` and `O` of `M`, with complex manifolds
`N'` and `N` and maps `e' : N' → M'`, `e : N → M`, and let `q : M' → M` be a local
diffeomorphism on `O'` that sends `O'` into `O` and whose restriction `O' → O` is
pseudoholomorphic, so that the map `g : N' → N` it induces (`IntegrableModel.map`) is a local
biholomorphism. For `f` smooth on `O` and `f' = f ∘ q` smooth on `O'`, write `φ = f ∘ e` and
`φ' = f' ∘ e'`, so that `φ' = φ ∘ g`. At a point `p` of `N'`, the function `φ` is strictly
plurisubharmonic at `g p`, `e^* σ` agrees with `ω_φ` at `g p`, and `de` carries the Liouville
field of `φ` at `g p` to `Y`, exactly when `φ'` is strictly plurisubharmonic at `p`, the pullback
of `σ` by `q ∘ e'` (written as any smooth map `ε` equal to it) agrees with `ω_{φ'}` at `p`, and
`dε` carries the Liouville field of `φ'` at `p` to `Y`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_map_and_iff {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M'] {O' : Opens M'}
    {K : SmoothAlmostComplexStructure 𝓘(ℝ, E) O} {K' : SmoothAlmostComplexStructure 𝓘(ℝ, E) O'}
    (hK' : K'.IsIntegrable) (hK : K.IsIntegrable) {q : M' → M} (hqO : Set.MapsTo q O' O)
    (hq : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q O')
    (hqK : IsPseudoholomorphic K' K (hqO.restrict q O' O)) {f : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) {f' : M' → ℝ} (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' O')
    (hff' : f ∘ q = f') {ε : K'.IntegrableModel hK' → M} (hε : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ε)
    (hqε : q ∘ val hK' = ε) (σ : SmoothTwoForm 𝓘(ℝ, E) M) (p : K'.IntegrableModel hK')
    (Y : TangentSpace 𝓘(ℝ, E) (ε p)) :
    (IsManifoldStrictlyPlurisubharmonicAt E (compVal hK hf) (map hK' hK hqO p) ∧
      (SmoothForm.mpullback (val hK) (contMDiff_val hK) σ).val (map hK' hK hqO p) =
        (mextDerivₗ 𝓘(ℝ, E) 1
          (covectorComplexStructure (ofComplexManifold E (K.IntegrableModel hK))
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (compVal hK hf))))).val
          (map hK' hK hqO p) ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) (map hK' hK hqO p)
          (dCLiouvilleField (compVal hK hf) (map hK' hK hqO p)) = Y) ↔
    (IsManifoldStrictlyPlurisubharmonicAt E (compVal hK' hf') p ∧
      (SmoothForm.mpullback ε hε σ).val p =
        (mextDerivₗ 𝓘(ℝ, E) 1
          (covectorComplexStructure (ofComplexManifold E (K'.IntegrableModel hK'))
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (compVal hK' hf'))))).val p ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ε p (dCLiouvilleField (compVal hK' hf') p) = Y) := by
  set g := map hK' hK hqO
  have hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) g := mdifferentiable_map hK' hK hqO hqK
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g := contMDiff_map hK' hK hqO hq.contMDiffOn
  have hbij := bijective_mfderiv_map hK' hK hqO hq hqK p
  have he := contMDiff_val hK
  have hge : val hK ∘ g = ε := by rw [val_comp_map, hqε]
  have hφ : ⇑(compVal hK' hf') = compVal hK hf ∘ g :=
    (compVal_comp_map hK' hK hqO hf hf' hff').symm
  have hpsh :=
    isManifoldStrictlyPlurisubharmonicAt_compVal_map_iff hK' hK hqO hq hqK hf hf' hff' p
  -- `ε^* σ = g^* e^* σ` and `ω_{φ'} = g^* ω_φ`, and the real derivative of `g` at `p` is onto.
  have hform : (SmoothForm.mpullback (val hK) he σ).val (g p) =
        (mextDerivₗ 𝓘(ℝ, E) 1
          (covectorComplexStructure (ofComplexManifold E (K.IntegrableModel hK))
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (compVal hK hf))))).val (g p) ↔
      (SmoothForm.mpullback ε hε σ).val p =
        (mextDerivₗ 𝓘(ℝ, E) 1
          (covectorComplexStructure (ofComplexManifold E (K'.IntegrableModel hK'))
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (compVal hK' hf'))))).val p := by
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g p) := fun w' ↦
      (hbij.2 w').imp fun w hw ↦
        ((hhol p).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ w).trans hw
    rw [SmoothForm.mpullback_congr hε (he.comp hg) hge.symm,
      ← SmoothForm.mpullback_mpullback _ _ hg he,
      ← mpullback_mextDerivₗ_covectorComplexStructure_of_eq_comp hg
        (isPseudoholomorphic_map hK' hK hqO hqK) hφ,
      SmoothForm.coe_mpullback g hg, SmoothForm.coe_mpullback g hg]
    exact (TauCeti.mpullback_apply_eq_mpullback_apply_iff hsurj).symm
  have hfield := mfderiv_val_dCLiouvilleField_compVal_map hK' hK hqO hq hqK hf hf' hff' hqε (p := p)
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨hpsh.1 h₁, hform.1 h₂, (hfield h₁).symm.trans h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨hpsh.2 h₁, hform.2 h₂, (hfield (hpsh.2 h₁)).trans h₃⟩⟩

/-- **Stein structures restrict to smaller open sets.** A Stein structure on `O` is a Stein
structure on every open set `O' ≤ O`. -/
theorem IsSteinStructureOn.mono (h : IsSteinStructureOn J σ X f O) {O' : Opens M}
    (hO : O' ≤ O) : IsSteinStructureOn J σ X f O' := by
  obtain ⟨hK, hc, hpsh, hpull, hfield⟩ := h
  have hK' : (J.restrictOpen O').IsIntegrable := hK.restrictOpen_of_le hO
  have hc' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O' := hc.mono hO
  -- The conditions at a point `p` of the complex manifold of `J` on `O'` follow from those at
  -- its image on that on `O`, under the map that the identity induces.
  have hid : Set.MapsTo id (O' : Set M) O := fun _ hx ↦ hO hx
  have H (p : (J.restrictOpen O').IntegrableModel hK') :=
    (isManifoldStrictlyPlurisubharmonicAt_map_and_iff hK' hK hid
      ((isLocalDiffeomorph_id (I := 𝓘(ℝ, E)) (n := ∞)).isLocalDiffeomorphOn _)
      (((isPseudoholomorphic_id J).isPseudoholomorphicOn _).mapsToRestrict hid) hc hc'
      (Function.comp_id f) (IntegrableModel.contMDiff_val hK') (Function.id_comp _) σ p
      (X (IntegrableModel.val hK' p))).1
    ⟨hpsh _, congrFun (congrArg Subtype.val hpull) _,
      (hfield _).trans (by rw [IntegrableModel.val_map, id_eq])⟩
  exact ⟨hK', hc', fun p ↦ (H p).1, Subtype.ext (funext fun p ↦ (H p).2.1), fun p ↦ (H p).2.2⟩

/-- **The data of a Stein structure, read on a larger integrable open set.** Let `(J, σ, X, f)` be
a Stein structure on `O`, and let `J` be integrable on an open set `O' ⊇ O` on which `f` is
smooth, with complex manifold `N'` and map `e' : N' → M`. Then at every point `q` of `N'` with
`e' q ∈ O`, the function `φ = f ∘ e'` is strictly plurisubharmonic, `e'^* σ` agrees with
`ω_φ = d(-dφ ∘ i)`, and `de'` carries the Liouville field of `φ` at `q` to `X (e' q)`. -/
theorem IsSteinStructureOn.isManifoldStrictlyPlurisubharmonicAt_compVal_and_of_le
    {O O' : Opens M} (h : IsSteinStructureOn J σ X f O) (hO : O ≤ O')
    (hK : (J.restrictOpen O').IsIntegrable)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O') {q : (J.restrictOpen O').IntegrableModel hK}
    (hq : IntegrableModel.val hK q ∈ O) :
    IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal hK hf) q ∧
      (SmoothForm.mpullback (IntegrableModel.val hK) (IntegrableModel.contMDiff_val hK) σ).val q =
        (mextDerivₗ 𝓘(ℝ, E) 1
          (covectorComplexStructure
            (ofComplexManifold E ((J.restrictOpen O').IntegrableModel hK))
            (mextDerivₗ 𝓘(ℝ, E) 0
              (SmoothForm.ofFunction (IntegrableModel.compVal hK hf))))).val q ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (IntegrableModel.val hK) q
          (dCLiouvilleField (IntegrableModel.compVal hK hf) q) =
        X (IntegrableModel.val hK q) := by
  obtain ⟨hK₀, hc, hpsh, hpull, hfield⟩ := h
  have hid : Set.MapsTo id (O : Set M) O' := fun _ hx ↦ hO hx
  obtain ⟨q', rfl⟩ := IntegrableModel.exists_map_eq hK₀ hK hid (p := q) (by simpa using hq)
  have H := (isManifoldStrictlyPlurisubharmonicAt_map_and_iff hK₀ hK hid
    ((isLocalDiffeomorph_id (I := 𝓘(ℝ, E)) (n := ∞)).isLocalDiffeomorphOn _)
    (((isPseudoholomorphic_id J).isPseudoholomorphicOn _).mapsToRestrict hid) hf hc
    (Function.comp_id f) (IntegrableModel.contMDiff_val hK₀) (Function.id_comp _) σ q'
    (X (IntegrableModel.val hK₀ q'))).2
    ⟨hpsh q', congrFun (congrArg Subtype.val hpull) q', hfield q'⟩
  exact ⟨H.1, H.2.1, H.2.2.trans (by rw [IntegrableModel.val_map, id_eq])⟩

/-- **The form of a Stein structure is compatible with its almost complex structure.** If
`(J, σ, X, f)` is a Stein structure on `O` and `σ` is nondegenerate, then at every point of `O`
the linear symplectic form of `σ` is compatible with `J`. -/
theorem IsSteinStructureOn.compatible (h : IsSteinStructureOn J σ X f O)
    (hσ : σ.IsNondegenerate) {x : M} (hx : x ∈ O) :
    (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x) := by
  set hK := h.isIntegrable
  set e := IntegrableModel.val hK
  obtain ⟨p, rfl⟩ : ∃ p, e p = x := ⟨_, IntegrableModel.val_ofModel hK ⟨x, hx⟩⟩
  -- `e^* σ` is the Kähler form `ω_φ` of `N` for `φ = f ∘ e`, and `de` at `p` is a complex linear
  -- isomorphism onto the tangent space at `e p`, so the compatibility of `ω_φ` at `p` passes to
  -- `σ` at `e p`.
  have hk := (isKahler_mextDerivₗ_covectorComplexStructure h.isStrictlyPlurisubharmonic).compatible
  rw [← h.mpullback_eq] at hk
  have hJe (w : TangentSpace 𝓘(ℝ, E) p) :
      J.toEndomorphism (e p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p w) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p
          ((ofComplexManifold E ((J.restrictOpen O).IntegrableModel hK)).toEndomorphism p w) :=
    (IntegrableModel.mfderiv_val_toEndomorphism hK p w).symm
  have hev (u w : TangentSpace 𝓘(ℝ, E) p) :
      SmoothBundleForm.eval₂ σ (e p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p u)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p w) =
        SmoothBundleForm.eval₂ (SmoothForm.mpullback e (IntegrableModel.contMDiff_val hK) σ)
          p u w :=
    (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
  have hsurj := (IntegrableModel.bijective_mfderiv_val hK p).2
  refine SymplecticForm.Compatible.of_tames ((SymplecticForm.invariant_iff _ _).2 fun v w ↦ ?_)
    fun v hv ↦ ?_
  · obtain ⟨u, rfl⟩ := hsurj v
    obtain ⟨u', rfl⟩ := hsurj w
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    rw [hJe, hJe, hev, hev]
    exact hk.invariant.apply p u u'
  · obtain ⟨u, rfl⟩ := hsurj v
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    rw [hJe, hev]
    exact SmoothTwoForm.tames_iff.1 hk.tames p u fun hu ↦ hv (by rw [hu, map_zero])

/-- **The Liouville form of a Stein structure.** If `(J, σ, X, f)` is a Stein structure on `O`,
then at every point `x` of `O` the form `ι_X σ` is `-df ∘ J`: `σ(X x, v) = -df(J v)` for every
tangent vector `v` at `x`. -/
theorem IsSteinStructureOn.apply_eq_neg_mvfderiv_toEndomorphism
    (h : IsSteinStructureOn J σ X f O) {x : M} (hx : x ∈ O) (v : TangentSpace 𝓘(ℝ, E) x) :
    σ.val x ![X x, v] = -mvfderiv 𝓘(ℝ, E) f x (J.toEndomorphism x v) := by
  set hK := h.isIntegrable
  set e := IntegrableModel.val hK
  obtain ⟨p, rfl⟩ : ∃ p, e p = x := ⟨_, IntegrableModel.val_ofModel hK ⟨x, hx⟩⟩
  obtain ⟨u, rfl⟩ := (IntegrableModel.bijective_mfderiv_val hK p).2 v
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (e p) :=
    ((h.contMDiffOn _ hx).contMDiffAt (O.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  -- Read at `p`, `σ(X, de u) = ω_φ(X_φ, u) = λ_φ(u) = -dφ(J u)`, and `dφ = df ∘ de` with
  -- `de ∘ J = J ∘ de`.
  rw [← h.mfderiv_dCLiouvilleField p, ← SmoothBundleForm.eval₂_apply,
    ← SmoothForm.eval₂_mpullback _ (IntegrableModel.contMDiff_val hK), h.mpullback_eq,
    SmoothBundleForm.eval₂_apply, apply_dCLiouvilleField_of_isInvertible _
      (isInvertible_flat_mextDerivₗ_covectorComplexStructure (h.isStrictlyPlurisubharmonic p)),
    covectorComplexStructure_apply_vec, SmoothForm.mextDerivₗ_ofFunction_apply,
    IntegrableModel.coe_compVal, IntegrableModel.mvfderiv_comp_val_toEndomorphism hK hfd]

open IntegrableModel in
/-- **Stein structures pull back along local diffeomorphisms.** If `(J, σ, X, f)` is a Stein
structure on `O` and `q : M' → M` is a smooth local diffeomorphism, then the pulled-back
structure `q^* J` (`TauCeti.SmoothAlmostComplexStructure.localPullback`), form `q^* σ`, field
`VectorField.mpullback q X`, with value `(dq_x)⁻¹ (X (q x))` at `x`, and function `f ∘ q` form a
Stein structure on the preimage of `O`. This applies in particular to a diffeomorphism `Ψ` from
`M'` onto an open set `U` of `M`, followed by the inclusion of `U`
(`Diffeomorph.isLocalDiffeomorph_subtypeVal_comp`). -/
theorem IsSteinStructureOn.pullback (h : IsSteinStructureOn J σ X f O) {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M'] {q : M' → M}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q) :
    IsSteinStructureOn (localPullback hq J) (SmoothForm.mpullback q hq.contMDiff σ)
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q X) (f ∘ q)
      (O.comap ⟨q, hq.contMDiff.continuous⟩) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hK, hc, hpsh, hpull, hfield⟩ := h
  set hK' := hK.localPullback_restrictOpen hq
  have hc' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f ∘ q) (O.comap ⟨q, hq.contMDiff.continuous⟩) :=
    hc.comp hq.contMDiff.contMDiffOn fun _ hy ↦ hy
  have he' := contMDiff_val hK'
  -- The conditions at a point `p` of the complex manifold of `q^* J` on the preimage of `O`
  -- follow from those at its image on that of `J` on `O`, under the map that `q` induces.
  have hqO : Set.MapsTo q (O.comap ⟨q, hq.contMDiff.continuous⟩ : Set M') O := fun _ hy ↦ hy
  have H (p : ((localPullback hq J).restrictOpen _).IntegrableModel hK') :=
    (isManifoldStrictlyPlurisubharmonicAt_map_and_iff hK' hK hqO (hq.isLocalDiffeomorphOn _)
      (((isPseudoholomorphic_localPullback hq J).isPseudoholomorphicOn _).mapsToRestrict hqO)
      hc hc' rfl (hq.contMDiff.comp he') rfl σ p (X (q (val hK' p)))).1
    ⟨hpsh _, congrFun (congrArg Subtype.val hpull) _, (hfield _).trans (by rw [val_map])⟩
  refine ⟨hK', hc', fun p ↦ (H p).1, ?_, fun p ↦ ?_⟩
  · rw [SmoothForm.mpullback_mpullback]
    exact Subtype.ext (funext fun p ↦ (H p).2.1)
  · -- `dq (de' X') = d(q ∘ e') X' = X (q (e' p))`, for `X'` the field of `f ∘ q` read on `N'`.
    refine ((VectorField.mpullback_apply_eq_iff (hq.isInvertible_mfderiv hn (val hK' p)) X
      _).2 ?_).symm
    rw [← mfderiv_comp_apply p ((hq (val hK' p)).mdifferentiableAt hn) (he'.mdifferentiableAt hn)]
    exact (H p).2.2

open IntegrableModel in
/-- **Stein structures descend along local diffeomorphisms.** Let `q : M' → M` be a smooth local
diffeomorphism and `O` an open set of `M` inside the range of `q`. If the pulled-back structure
`q^* J` (`TauCeti.SmoothAlmostComplexStructure.localPullback`), form `q^* σ`, field
`VectorField.mpullback q X` and function `f ∘ q` form a Stein structure on the preimage of `O`,
then `(J, σ, X, f)` is a Stein structure on `O`. This is the converse of
`IsSteinStructureOn.pullback` over the range of `q`; for an open set `W` of `M` and
`q = Subtype.val : W → M`, a Stein structure on `W` read as a manifold is one on `M` on every open
set inside `W`. -/
theorem IsSteinStructureOn.of_pullback {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']
    [IsManifold 𝓘(ℝ, E) ∞ M'] {q : M' → M} (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q)
    (hO : (O : Set M) ⊆ Set.range q)
    (h : IsSteinStructureOn (localPullback hq J) (SmoothForm.mpullback q hq.contMDiff σ)
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q X) (f ∘ q)
      (O.comap ⟨q, hq.contMDiff.continuous⟩)) :
    IsSteinStructureOn J σ X f O := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hK', hc', hpsh, hpull, hfield⟩ := h
  set U := O.comap ⟨q, hq.contMDiff.continuous⟩
  have hK : (J.restrictOpen O).IsIntegrable := hK'.of_localPullback_restrictOpen hq hO
  -- Near a point `q y` of `O`, `f` is `f ∘ q` read through a local inverse of `q`.
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O := by
    intro x hx
    obtain ⟨y, rfl⟩ := hO hx
    have hy : y ∈ U := hx
    exact (((hq y).contMDiffAt_comp_iff le_rfl).1
      ((hc' y hy).contMDiffAt (U.isOpen.mem_nhds hy))).contMDiffWithinAt
  have he' := contMDiff_val hK'
  have hqO : Set.MapsTo q (U : Set M') O := fun _ hy ↦ hy
  -- The conditions at the image of a point `p` of the complex manifold of `q^* J` on `U`, under
  -- the map that `q` induces, follow from those at `p`.
  have H (p : ((localPullback hq J).restrictOpen U).IntegrableModel hK') :=
    (isManifoldStrictlyPlurisubharmonicAt_map_and_iff hK' hK hqO (hq.isLocalDiffeomorphOn _)
      (((isPseudoholomorphic_localPullback hq J).isPseudoholomorphicOn _).mapsToRestrict hqO)
      hc hc' rfl (hq.contMDiff.comp he') rfl σ p (X (q (val hK' p)))).2
    ⟨hpsh p, by rw [← hpull, SmoothForm.mpullback_mpullback],
      by rw [mfderiv_comp_apply p ((hq (val hK' p)).mdifferentiableAt hn)
        (he'.mdifferentiableAt hn), hfield p,
        VectorField.mfderiv_apply_mpullback (hq.isInvertible_mfderiv hn (val hK' p))]⟩
  -- Every point of the complex manifold of `J` on `O` is such an image, as `O` lies in the range
  -- of `q`.
  have hmem (p : (J.restrictOpen O).IntegrableModel hK) : val hK p ∈ q '' U := by
    obtain ⟨y, hy⟩ := hO (val_mem hK p)
    exact ⟨y, show q y ∈ O from hy ▸ val_mem hK p, hy⟩
  refine ⟨hK, hc, fun p ↦ ?_, Subtype.ext (funext fun p ↦ ?_), fun p ↦ ?_⟩ <;>
    obtain ⟨p, rfl⟩ := exists_map_eq hK' hK hqO (hmem p)
  · exact (H p).1
  · exact (H p).2.1
  · rw [val_map]
    exact (H p).2.2

/-- **A Stein structure on an open set, read on a smaller one of `M`.** Let `V` be an open set of
`M`, seen as a manifold, and let `(J', σ', X', f')` be a Stein structure on all of `V`. If at the
points of an open set `U ≤ V` of `M` the restriction of `J` to `V` agrees with `J'`, and `σ`, `X`
and `f` agree with `σ'`, `X'` and `f'`, then `(J, σ, X, f)` is a Stein structure on `U`. This is
`IsSteinStructureOn.of_pullback` for the inclusion of `V`. -/
theorem IsSteinStructureOn.of_restrictOpen {U V : Opens M} (hUV : U ≤ V)
    {J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) V} {σ' : SmoothTwoForm 𝓘(ℝ, E) V}
    {X' : (x : V) → TangentSpace 𝓘(ℝ, E) x} {f' : V → ℝ} (h : IsSteinStructureOn J' σ' X' f' ⊤)
    (hJ : ∀ x : V, (x : M) ∈ U → (J.restrictOpen V).toEndomorphism x = J'.toEndomorphism x)
    (hσ : ∀ x : V, (x : M) ∈ U → σ.val x = σ'.val x) (hX : ∀ x : V, (x : M) ∈ U → X x = X' x)
    (hf : ∀ x : V, (x : M) ∈ U → f x = f' x) :
    IsSteinStructureOn J σ X f U := by
  refine IsSteinStructureOn.of_pullback TauCeti.isLocalDiffeomorph_subtype_val
    (fun x hx ↦ ⟨⟨x, hUV hx⟩, rfl⟩) ?_
  refine (h.mono le_top).congr (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ hf x hx
  · rw [localPullback_subtype_val]
    exact hJ x hx
  · rw [SmoothForm.coe_mpullback_subtype_val_apply]
    exact hσ x hx
  · rw [VectorField.mpullback_subtypeVal_apply]
    exact hX x hx

/-- **A Stein structure on an open set and one on all of another agree where both are.** Let
`(J, σ, X, f)` be a Stein structure on an open set `U` of `M`, and `(J|_W, σS, XS, ψ ∘ val)` a
Stein structure on all of an open set `W`, seen as a manifold. If `ψ = f` on `U`, then `σS = σ`
and `XS = X` at every point of `W` in `U`. This is `IsSteinStructureOn.eq_of_eqOn` for the
pullback of `(J, σ, X, f)` along the inclusion of `W`. -/
theorem IsSteinStructureOn.eq_of_eqOn_restrictOpen {U W : Opens M}
    (h : IsSteinStructureOn J σ X f U) {σS : SmoothTwoForm 𝓘(ℝ, E) W}
    {XS : (x : W) → TangentSpace 𝓘(ℝ, E) x} {ψ : M → ℝ}
    (hS : IsSteinStructureOn (J.restrictOpen W) σS XS (ψ ∘ Subtype.val) ⊤) (hf : Set.EqOn ψ f U)
    {x : W} (hx : (x : M) ∈ U) :
    σS.val x = σ.val x ∧ XS x = X x := by
  have h' := h.pullback (TauCeti.isLocalDiffeomorph_subtype_val (U := W))
  rw [localPullback_subtype_val] at h'
  have H := h'.eq_of_eqOn (hS.mono le_top) (fun y hy ↦ hf hy) (x := x) hx
  rwa [SmoothForm.coe_mpullback_subtype_val_apply, VectorField.mpullback_subtypeVal_apply] at H

/-- **The field of a Stein structure is smooth on its open set.** If `(J, σ, X, f)` is a Stein
structure on `O`, then `X` is smooth at every point of `O`, as a map into the tangent bundle: near
such a point it is the image of the Liouville field of `φ = f ∘ e` under the local diffeomorphism
`e`. -/
theorem IsSteinStructureOn.contMDiffAt_tangent (h : IsSteinStructureOn J σ X f O) {x : M}
    (hx : x ∈ O) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X) x := by
  obtain ⟨p, rfl⟩ : ∃ p, IntegrableModel.val h.isIntegrable p = x :=
    ⟨_, IntegrableModel.val_ofModel h.isIntegrable ⟨x, hx⟩⟩
  have hnd :=
    (isKahler_mextDerivₗ_covectorComplexStructure h.isStrictlyPlurisubharmonic).isNondegenerate
  exact (IntegrableModel.isLocalDiffeomorph_val h.isIntegrable
    p).contMDiffAt_of_related
    (by simp) (contMDiff_dCLiouvilleField _ hnd).contMDiffAt
    (Filter.Eventually.of_forall h.mfderiv_dCLiouvilleField)

/-- **The field of a Stein structure is gradient-like for its function** at every point of its
open set. -/
theorem IsSteinStructureOn.isGradientLikeAt [T2Space M] [SigmaCompactSpace M]
    (h : IsSteinStructureOn J σ X f O) {x : M} (hx : x ∈ O) : IsGradientLikeAt f X x := by
  obtain ⟨p, rfl⟩ : ∃ p, IntegrableModel.val h.isIntegrable p = x :=
    ⟨_, IntegrableModel.val_ofModel h.isIntegrable ⟨x, hx⟩⟩
  exact ((isGradientLike_dCLiouvilleField h.isStrictlyPlurisubharmonic).isGradientLikeAt
    p).of_isLocalDiffeomorphAt (IntegrableModel.isLocalDiffeomorph_val h.isIntegrable p)
    (Filter.Eventually.of_forall fun q ↦
      (congrFun (IntegrableModel.coe_compVal h.isIntegrable h.contMDiffOn) q).symm)
    (Filter.Eventually.of_forall h.mfderiv_dCLiouvilleField)

/-- The function of a Stein structure on all of `M` is smooth. -/
theorem IsSteinStructureOn.contMDiff (h : IsSteinStructureOn J σ X f ⊤) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f :=
  contMDiffOn_univ.1 (by simpa using h.contMDiffOn)

/-- The field of a Stein structure on all of `M` is smooth, as a map into the tangent bundle. -/
theorem IsSteinStructureOn.contMDiff_tangent (h : IsSteinStructureOn J σ X f ⊤) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X) :=
  fun x ↦ h.contMDiffAt_tangent (Set.mem_univ x)

/-- The field of a Stein structure on all of `M` is gradient-like for its function. -/
theorem IsSteinStructureOn.isGradientLike [T2Space M] [SigmaCompactSpace M]
    (h : IsSteinStructureOn J σ X f ⊤) : IsGradientLike f X :=
  isGradientLike_of_forall_isGradientLikeAt fun x ↦ h.isGradientLikeAt (Set.mem_univ x)

/-- The diffeomorphism `e : N ≃ M` of a Stein structure on all of `M` pulls its form back to the
form `ω_φ = d(-dφ ∘ i)` of `φ = f ∘ e` on the complex manifold `N`. -/
theorem IsSteinStructureOn.mpullback_valDiffeomorph (h : IsSteinStructureOn J σ X f ⊤) :
    SmoothForm.mpullback (IntegrableModel.valDiffeomorph h.isIntegrable)
        (IntegrableModel.valDiffeomorph h.isIntegrable).contMDiff σ =
      mextDerivₗ 𝓘(ℝ, E) 1
        (covectorComplexStructure
          (ofComplexManifold E ((J.restrictOpen ⊤).IntegrableModel h.isIntegrable))
          (mextDerivₗ 𝓘(ℝ, E) 0
            (SmoothForm.ofFunction (IntegrableModel.compVal h.isIntegrable h.contMDiffOn)))) := by
  rw [SmoothForm.mpullback_congr _ (IntegrableModel.contMDiff_val h.isIntegrable)
    (IntegrableModel.coe_valDiffeomorph h.isIntegrable), h.mpullback_eq]

/-- The diffeomorphism `e : N ≃ M` of a Stein structure on all of `M` pulls its field back to the
Liouville field of `φ = f ∘ e` on the complex manifold `N`. -/
theorem IsSteinStructureOn.vectorField_mpullback_valDiffeomorph
    (h : IsSteinStructureOn J σ X f ⊤) :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (IntegrableModel.valDiffeomorph h.isIntegrable) X =
      dCLiouvilleField (IntegrableModel.compVal h.isIntegrable h.contMDiffOn) := by
  funext p
  rw [VectorField.mpullback_apply_eq_iff
    ((IntegrableModel.valDiffeomorph h.isIntegrable).isInvertible_mfderiv (by simp)),
    IntegrableModel.coe_valDiffeomorph]
  exact h.mfderiv_dCLiouvilleField p

/-- **The form of a Stein structure on all of `M` is symplectic**: it pulls back along the
diffeomorphism `e` to the symplectic form `ω_φ`. -/
theorem IsSteinStructureOn.isSymplectic (h : IsSteinStructureOn J σ X f ⊤) : σ.IsSymplectic := by
  let Φ := IntegrableModel.valDiffeomorph h.isIntegrable
  rw [← Φ.isLocalDiffeomorph.isSymplectic_mpullback_iff Φ.surjective,
    h.mpullback_valDiffeomorph]
  exact (isKahler_mextDerivₗ_covectorComplexStructure h.isStrictlyPlurisubharmonic).isSymplectic

/-- **The field of a Stein structure on all of `M` is a Liouville field of its form.** Along the
inverse of the diffeomorphism `e`, `σ` is the pullback of `ω_φ`, and `X` is related to the
Liouville field of `φ`. -/
theorem IsSteinStructureOn.isLiouvilleVectorField (h : IsSteinStructureOn J σ X f ⊤) :
    IsLiouvilleVectorField σ.val X := by
  let Φ := IntegrableModel.valDiffeomorph h.isIntegrable
  have hnd :=
    (isKahler_mextDerivₗ_covectorComplexStructure h.isStrictlyPlurisubharmonic).isNondegenerate
  have hΦX := Φ.mfderiv_apply_mpullback (by simp) X
  rw [h.vectorField_mpullback_valDiffeomorph] at hΦX
  rw [← SmoothForm.mpullback_symm_mpullback Φ σ, h.mpullback_valDiffeomorph]
  exact (isLiouvilleVectorField_dCLiouvilleField hnd).mpullback Φ.symm.contMDiff
    ((contMDiff_dCLiouvilleField _ hnd).of_le (by simp))
    (h.contMDiff_tangent.mdifferentiable (by simp))
    (Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp) hΦX)

end SteinStructureOn

section Top

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **The Stein structure of a strictly plurisubharmonic function.** On a complex manifold `M`
with its complex structure `J`, a smooth function `f` that is strictly plurisubharmonic at every
point, with its form `ω_f = d(-df ∘ J)` and its Liouville field, is a Stein structure on all of
`M`. -/
theorem isSteinStructureOn_top {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hf : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E f x) :
    IsSteinStructureOn (ofComplexManifold E M) (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))) (dCLiouvilleField f) f ⊤ := by
  have hK : ((ofComplexManifold E M).restrictOpen ⊤).IsIntegrable :=
    isIntegrable_ofComplexManifold.restrictOpen ⊤
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f (⊤ : Opens M) := f.contMDiff.contMDiffOn
  set e := IntegrableModel.val hK
  have he := IntegrableModel.contMDiff_val hK
  have hpe := IntegrableModel.isPseudoholomorphic_val hK
  have hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) e := isPseudoholomorphic_ofComplexManifold_iff.1 hpe
  have hφ : ⇑(IntegrableModel.compVal hK hc) = f ∘ e := IntegrableModel.coe_compVal hK hc
  -- The complex derivative of `e` is its real derivative, which is bijective.
  have hbij (p) : Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e p) := by
    have heq : ⇑(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e p) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p :=
      funext fun v ↦ ((hhol p).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm
    rw [heq]
    exact IntegrableModel.bijective_mfderiv_val hK p
  refine ⟨hK, hc, fun p ↦ ?_, ?_, fun p ↦ ?_⟩
  · rw [hφ]
    exact (hf (e p)).comp (f.contMDiff.contMDiffAt.of_le (by simp))
      ((hhol.contMDiff (n := ∞)).contMDiffAt.of_le (by simp)) (hbij p).1
  · exact mpullback_mextDerivₗ_covectorComplexStructure_of_eq_comp he hpe hφ
  · exact mfderiv_dCLiouvilleField_of_eq_comp hhol hφ (hf (e p)) (hbij p)

end Top

section RestrictOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

open IntegrableModel in
/-- **The Stein structure of a function on an open set where `J` is integrable.** Let `J` be a
smooth almost complex structure on the real manifold `M` that is integrable on an open set `U`,
and let `f` be smooth on `U`, with `φ = f ∘ e`, its reading on the complex manifold `N` of `J` on
`U`, strictly plurisubharmonic at every point. Then some two-form `σ` and some vector field `X` on
the manifold `U` make `(J|_U, σ, X, f|_U)` a Stein structure on all of `U`. By
`IsSteinStructureOn.isSymplectic`, `IsSteinStructureOn.isLiouvilleVectorField` and
`IsSteinStructureOn.contMDiff_tangent`, `σ` is then symplectic and `X` is a smooth Liouville field
of `σ`, and by `IsSteinStructureOn.isGradientLike`, when `U` is Hausdorff and σ-compact, `X` is
gradient-like for `f|_U`. -/
theorem exists_isSteinStructureOn_restrictOpen_top {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {U : Opens M} (hK : (J.restrictOpen U).IsIntegrable) {f : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f U)
    (hpsh : ∀ p, IsManifoldStrictlyPlurisubharmonicAt E (compVal hK hf) p) :
    ∃ (σ : SmoothTwoForm 𝓘(ℝ, E) U) (X : (x : U) → TangentSpace 𝓘(ℝ, E) x),
      IsSteinStructureOn (J.restrictOpen U) σ X (f ∘ Subtype.val) ⊤ := by
  have hΨ := (diffeomorph hK).symm.isLocalDiffeomorph
  have h := (isSteinStructureOn_top hpsh).pullback hΨ
  -- The pullback of the complex structure of `N` along `e⁻¹ : U → N` is `J` on `U`, and
  -- `φ ∘ e⁻¹` is `f` on `U`.
  have hJ : localPullback hΨ (ofComplexManifold E _) = J.restrictOpen U :=
    ((eq_localPullback_iff_isPseudoholomorphic hΨ _ (J.restrictOpen U)).2 (by
      rw [coe_diffeomorph_symm]
      exact isPseudoholomorphic_homeomorph_symm hK)).symm
  have hφ : ⇑(compVal hK hf) ∘ (diffeomorph hK).symm = f ∘ Subtype.val := by
    ext x
    simp
  rw [hJ, hφ, map_top] at h
  exact ⟨_, _, h⟩

open IntegrableModel in
/-- **The Stein structure of a function on a smaller open set, with its field read on the larger
one.** Let `J` be a smooth almost complex structure on the real manifold `M` that is integrable on
an open set `O`, with complex manifold `N` and map `e : N → M`, let `f` be smooth on `O`, and let
`U ≤ O` be open with `φ = f ∘ e` strictly plurisubharmonic at every point of `N` over `U`. Then
`J` is integrable on `U`, and some two-form `σ` and vector field `X` on the manifold `U` make
`(J|_U, σ, X, f|_U)` a Stein structure on all of `U`, as in
`exists_isSteinStructureOn_restrictOpen_top`, whose field `X` at each point `x` of `U` is the
image under `de` of the Liouville field of `φ` at the point `q` of `N` with `e q = x`. -/
theorem exists_isSteinStructureOn_restrictOpen_of_le
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O : Opens M}
    (hK : (J.restrictOpen O).IsIntegrable) {f : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O) {U : Opens M} (hU : U ≤ O)
    (hpsh : ∀ q, val hK q ∈ U → IsManifoldStrictlyPlurisubharmonicAt E (compVal hK hf) q) :
    ∃ (_ : (J.restrictOpen U).IsIntegrable)
      (σ : SmoothTwoForm 𝓘(ℝ, E) U) (X : (x : U) → TangentSpace 𝓘(ℝ, E) x),
      IsSteinStructureOn (J.restrictOpen U) σ X (f ∘ Subtype.val) ⊤ ∧
      ∀ (x : U) q, val hK q = x →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hK) q (dCLiouvilleField (compVal hK hf) q) = X x := by
  have hKU : (J.restrictOpen U).IsIntegrable := hK.restrictOpen_of_le hU
  have hfU : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f U := hf.mono hU
  -- The reading of `f` on the complex manifold of `J` on `U` is that on `O` composed with the
  -- local biholomorphism that the identity induces, so it is strictly plurisubharmonic.
  have hid : Set.MapsTo id (U : Set M) O := fun _ hx ↦ hU hx
  have hidK := ((isPseudoholomorphic_id J).isPseudoholomorphicOn U).mapsToRestrict hid
  have hpshU (p) : IsManifoldStrictlyPlurisubharmonicAt E (compVal hKU hfU) p :=
    (isManifoldStrictlyPlurisubharmonicAt_compVal_map_iff hKU hK hid
      ((isLocalDiffeomorph_id (I := 𝓘(ℝ, E)) (n := ∞)).isLocalDiffeomorphOn _) hidK hf hfU
      (Function.comp_id f) p).1 (hpsh _ (by simpa using val_mem hKU p))
  obtain ⟨σ, X, h⟩ := exists_isSteinStructureOn_restrictOpen_top hKU hfU hpshU
  refine ⟨hKU, σ, X, h, fun x q hq ↦ ?_⟩
  -- Read the structure on the complex manifold `N'` of `J|_U` on all of `U`, and compare it with
  -- `N` through the local biholomorphism `g : N' → N` that the inclusion of `U` induces.
  set hK' := h.isIntegrable
  have hS : Set.MapsTo (Subtype.val : U → M) ((⊤ : Opens U) : Set U) O := fun y _ ↦ hU y.property
  have hSK := ((J.isPseudoholomorphic_subtype_val U).isPseudoholomorphicOn _).mapsToRestrict hS
  set g := map hK' hK hS
  obtain ⟨p, rfl⟩ : ∃ p, val hK' p = x := ⟨_, val_ofModel hK' ⟨x, trivial⟩⟩
  obtain rfl : g p = q := val_injective hK (by rw [val_map, hq])
  rw [mfderiv_val_dCLiouvilleField_compVal_map hK' hK hS
      (isLocalDiffeomorph_subtype_val.isLocalDiffeomorphOn _) hSK hf h.contMDiffOn rfl rfl
      (hpsh _ (by simp)), Manifold.mfderiv_subtype_val_comp_apply, h.mfderiv_dCLiouvilleField p]

end RestrictOpen

end SymplecticGeometry

end
