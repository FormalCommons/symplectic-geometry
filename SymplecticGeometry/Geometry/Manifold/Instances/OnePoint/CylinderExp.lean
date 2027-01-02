/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.MoebiusLog
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Smoothness of the cylinder and neck coordinates on the Riemann sphere

The map `(s, t) ↦ e^{2π(s + i t)}` from the plane `ℝ × ℝ` to the punctured plane, read in the
Riemann sphere `OnePoint ℂ` regarded as a real surface, is smooth, even real-analytic, and its
derivative at `(s, t)` is `(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)`. This makes the differential of
the coordinates `(s, t)` on the cylinders of the domains of Floer trajectories the honest one.

In the same way, the neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` (`Complex.neckExp`), in which
the necks of the nodes of glued curves are read, have derivative
`(a, b) ↦ -ρ₀ e^{-s - 2π i t} (a + 2π i b)` in the sphere, by the plane statement
`Complex.hasFDerivAt_neckExp`. These coordinates are not conformal, but `(s, 2π t)` are.

## Main definitions

* `OnePoint.cylinderExpDeriv`: this derivative at `(s, t)`, as a continuous linear map from the
  model space `ℝ × ℝ` to the tangent space of the sphere at `e^{2π(s + i t)}`. Unlike the
  `mfderiv`, whose domain is the tangent space of `ℝ × ℝ` at `(s, t)`, its composites with maps on
  that tangent space of the sphere are maps on `ℝ × ℝ`, which the lemmas about such maps rewrite.
* `OnePoint.neckExpDeriv`: in the same way, the derivative at `(s, t)` of the neck coordinates
  `Complex.neckExp ρ₀`.

## Main results

* `OnePoint.apply_eq_apply_tangentSpaceCastModel_symm`: a linear map on a tangent space of the
  sphere, applied to a complex number, is applied to that number read as a tangent vector; as a
  `simp` lemma it keeps the values of `OnePoint.cylinderExpDeriv` and `OnePoint.neckExpDeriv`,
  which `simp` writes as complex numbers, in reach of lemmas about tangent vectors.
* `OnePoint.hasMFDerivAt_coe_cylinderExp_mk`, `OnePoint.contMDiff_coe_cylinderExp_mk`,
  `OnePoint.mfderiv_coe_cylinderExp_mk`, `OnePoint.mfderiv_coe_cylinderExp_mk_apply`: the map into
  the Riemann sphere is `C^n` for every `n`, with derivative `OnePoint.cylinderExpDeriv`. They
  follow from the plane statements
  `Complex.hasFDerivAt_cylinderExp_mk` and `Complex.contDiff_cylinderExp_mk` of
  `SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord`, through Tau Ceti's
  `OnePoint.contMDiff_coe_real` and `OnePoint.hasMFDerivAt_coe`, which say that the inclusion
  `ℂ → OnePoint ℂ` is smooth with the identity as derivative.
* `OnePoint.contMDiff_cylinderExpDeriv_tangentBundle`: for a fixed `w`, the tangent vectors
  `OnePoint.cylinderExpDeriv q w` form a `C^n` map into the tangent bundle of the sphere, by
  Tau Ceti's `ContMDiffAt.mfderiv_apply_modelSpace`.
* `OnePoint.almostComplexStructure_cylinderExpDeriv_one_zero`: the almost complex structure of the
  sphere sends the image of `(1, 0)` under this derivative to that of `(0, 1)`; and
  `OnePoint.apply_cylinderExpDeriv_zero_one_of_isZeroOneForm`: hence a `(0,1)`-form at
  `e^{2π(s + i t)}` takes the image of `(0, 1)` to `-i` times its value on that of `(1, 0)`.
* `OnePoint.cylinderExpDeriv_apply_eq_mul`, `OnePoint.apply_cylinderExpDeriv_of_isZeroOneForm`:
  the image of `v = (a, b)` is `a + b i` times that of `(1, 0)`, so a `(0,1)`-form takes it to
  `a - b i` times its value on the image of `(1, 0)`.
* `OnePoint.hasMFDerivAt_coe_neckExp`, `OnePoint.neckExpDeriv_zero_one`,
  `OnePoint.apply_neckExpDeriv_zero_one_of_isZeroOneForm`: the same for the neck coordinates
  `ρ₀ e^{-s - 2π i t}`, where a `(0,1)`-form takes the image of `(0, 1)` to `-2π i` times its
  value on that of `(1, 0)`.
* `Matrix.GeneralLinearGroup.mfderiv_smul_coe_eq_cylinderExpDeriv`: on a closed disc that a
  Möbius transformation `A` sends into `ℂ \ {0}`, the derivative of `z ↦ A • z` on the sphere is
  `OnePoint.cylinderExpDeriv` at the cylinder chart `A.cylinderChart w` of
  `Analysis/SpecialFunctions/Complex/MoebiusLog.lean`, composed with the derivative of that
  chart: the chain rule for `A • w = e^{2π(s + i t)}`. It is checked on the formula
  `det A / (c w + d)²` of Tau Ceti's `OnePoint.mfderiv_smul_coe_apply`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer trajectory domains carry cylindrical
  coordinates on their cylinders.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6, for the coordinates on the
  necks of glued curves.
-/

public section

open Real
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace OnePoint

open Complex

/-- The differential at `q = (s, t)` of the map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the
Riemann sphere, regarded as a real surface: the real linear map
`(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)` from `ℝ × ℝ` to the tangent space of the sphere at
`e^{2π(s + i t)}` (`OnePoint.hasMFDerivAt_coe_cylinderExp_mk`). Unlike the `mfderiv` of the map,
it is typed on the model space `ℝ × ℝ` rather than on the tangent space of `ℝ × ℝ` at `q`, so that
its composites with maps on the tangent space of the sphere are maps on `ℝ × ℝ`. -/
noncomputable def cylinderExpDeriv (q : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ)
      ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) :=
  ((2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ)))) •
    (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ)

theorem cylinderExpDeriv_def (q : ℝ × ℝ) :
    cylinderExpDeriv q = ((2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ)))) •
      (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ) :=
  (rfl)

/-- **A tangent vector of the sphere written as a complex number.** A real linear map `f` on the
tangent space of the Riemann sphere at `z`, applied to a complex number `a`, which is a tangent
vector there only because that tangent space is `ℂ` by definition, is `f` applied to `a` read
as a tangent vector at `z` through Mathlib's `tangentSpaceCastModel`.

As a `simp` lemma it restores the type of such a vector: `cylinderExpDeriv_apply` and
`neckExpDeriv_apply` write one as a complex number, and lemmas whose argument is a tangent vector,
such as Tau Ceti's `TauCeti.formPullback_apply`, then match it again. It does not apply to its own
right-hand side, whose argument is typed as a tangent vector. -/
@[simp]
theorem apply_eq_apply_tangentSpaceCastModel_symm {z : OnePoint ℂ} {F : Type*} [AddCommMonoid F]
    [Module ℝ F] [TopologicalSpace F] (f : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] F) (a : ℂ) :
    f a = f ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm a) :=
  -- the inverse of `tangentSpaceCastModel` sends each vector to itself
  congrArg f (tangentSpaceCastModel_symm_apply z a).symm

/-- The differential of the cylinder coordinates at `(s, t)` sends `(a, b)` to
`2π e^{2π(s + i t)} (a + i b)`. -/
-- How `simp` handles the complex number on the right: it stays a complex number, so that the
-- lemmas about complex numbers apply to it, and `apply_eq_apply_tangentSpaceCastModel_symm`
-- retypes it as a tangent vector wherever a linear map on the tangent space is applied to it,
-- so that lemmas about such maps, such as `TauCeti.formPullback_apply`, still apply. The same
-- holds for `neckExpDeriv_apply`.
@[simp]
theorem cylinderExpDeriv_apply (q v : ℝ × ℝ) :
    cylinderExpDeriv q v =
      (2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) * (v.1 + v.2 * I) : ℂ) := by
  -- `rw [cylinderExpDeriv_def]` would leave the map into `ℂ` typed as a map into the tangent
  -- space, on which `smul_apply` does not fire; restate it as a map into `ℂ` first
  have h (L : (ℝ × ℝ) →L[ℝ] ℂ) (hL : cylinderExpDeriv q = L) : cylinderExpDeriv q v = L v :=
    DFunLike.congr_fun hL v
  rw [h _ (cylinderExpDeriv_def q), smul_apply, ContinuousLinearEquiv.coe_coe,
    equivRealProdCLM_symm_apply, smul_eq_mul]

/-- The differential of the cylinder coordinates at `q` depends on `q` only through the point
`(q.1, q.2 mod 1)` of the cylinder. -/
theorem cylinderExpDeriv_congr {q q' : ℝ × ℝ} (h1 : q.1 = q'.1)
    (h2 : (q.2 : AddCircle (1 : ℝ)) = q'.2) :
    cylinderExpDeriv q = cylinderExpDeriv q' := by
  rw [cylinderExpDeriv_def, cylinderExpDeriv_def, h1, h2]

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann sphere, regarded as a real
surface, has derivative `OnePoint.cylinderExpDeriv q`, that is
`(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)`, at `q = (s, t)`. -/
theorem hasMFDerivAt_coe_cylinderExp_mk (q : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q
      (cylinderExpDeriv q) :=
  (hasMFDerivAt_coe _).comp q (hasFDerivAt_cylinderExp_mk q).hasMFDerivAt

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann sphere, regarded as a real
surface, is `C^n` for every `n`, including real-analytic. -/
theorem contMDiff_coe_cylinderExp_mk {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) n
      (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) :=
  contMDiff_coe_real.comp contDiff_cylinderExp_mk.contMDiff

/-- The derivative at `q` of the map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann
sphere, regarded as a real surface, is `OnePoint.cylinderExpDeriv q`. -/
theorem mfderiv_coe_cylinderExp_mk (q : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q =
      cylinderExpDeriv q :=
  (hasMFDerivAt_coe_cylinderExp_mk q).mfderiv

/-- The derivative at `(s, t)` of the map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann
sphere, regarded as a real surface, sends `(a, b)` to `2π e^{2π(s + i t)} (a + i b)`. -/
theorem mfderiv_coe_cylinderExp_mk_apply (q v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q v =
      (2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) * (v.1 + v.2 * I) : ℂ) :=
  -- `rw` with `mfderiv_coe_cylinderExp_mk` does not apply: the two sides are typed on the
  -- tangent space of `ℝ × ℝ` at `q` and on `ℝ × ℝ`
  (DFunLike.congr_fun (mfderiv_coe_cylinderExp_mk q) v).trans (cylinderExpDeriv_apply q v)


/-- **The differential of the cylinder coordinates on a fixed vector is smooth.** For a fixed
`w ∈ ℝ × ℝ`, the map sending `q` to the tangent vector `OnePoint.cylinderExpDeriv q w` of the
Riemann sphere at `e^{2π(s + i t)}`, `q = (s, t)`, is `C^n` from `ℝ × ℝ` to the tangent bundle of
the sphere, for every `n`, by Tau Ceti's `ContMDiffAt.mfderiv_apply_modelSpace` applied to the
cylinder coordinates and the constant vector `w`. -/
theorem contMDiff_cylinderExpDeriv_tangentBundle {n : WithTop ℕ∞} (w : ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ).tangent n fun q : ℝ × ℝ ↦
      (⟨((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ),
        cylinderExpDeriv q w⟩ : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ)) :=
  fun q ↦ ((contMDiff_coe_cylinderExp_mk (n := n + 1) _).mfderiv_apply_modelSpace (b := id)
      (s := fun _ ↦ w) contDiffAt_id contDiffAt_const le_rfl).congr_of_eventuallyEq
    -- after `simp` the two sides print alike and differ only in how the fibre type is written
    (.of_forall fun q ↦ by simp only [mfderiv_coe_cylinderExp_mk, id]; rfl)

/-- **The cylinder coordinates are holomorphic**: the almost complex structure of the sphere,
multiplication by `i`, sends the image of `(1, 0)` under the differential of the cylinder
coordinates at `(s, t)` to the image of `(0, 1)`, that is `j ∂_s = ∂_t`. -/
theorem almostComplexStructure_cylinderExpDeriv_one_zero (q : ℝ × ℝ) :
    almostComplexStructure ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
      (cylinderExpDeriv q (1, 0)) = cylinderExpDeriv q (0, 1) := by
  refine (almostComplexStructure_apply _ _).trans ?_
  rw [cylinderExpDeriv_apply, cylinderExpDeriv_apply, smul_eq_mul]
  push_cast
  ring_nf
  -- The two sides differ only in their multiplication: one is that of `ℂ`, the other that of
  -- the tangent space `TangentSpace 𝓘(ℝ, ℂ) _`, which is `ℂ` by definition.
  rfl

/-- **A `(0,1)`-form in the cylinder coordinates**: a `(0,1)`-form `η` of the sphere at
`e^{2π(s + i t)}`, for its almost complex structure and a complex structure of the fibre, takes the
image of `(0, 1)` under the differential of the cylinder coordinates to `-i` times its value on
the image of `(1, 0)`, that is `η (∂_t) = -i η (∂_s)`. -/
theorem apply_cylinderExpDeriv_zero_one_of_isZeroOneForm {V : OnePoint ℂ → Type*}
    [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)] [∀ z, TopologicalSpace (V z)]
    [∀ z, Module ℂ (V z)] {q : ℝ × ℝ}
    {η : TangentSpace 𝓘(ℝ, ℂ) ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
      →L[ℝ] V ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)}
    (hη : almostComplexStructure.IsZeroOneForm η) :
    η (cylinderExpDeriv q (0, 1)) = -(I • η (cylinderExpDeriv q (1, 0))) := by
  rw [← almostComplexStructure_cylinderExpDeriv_one_zero]
  exact TauCeti.SmoothAlmostComplexStructure.isZeroOneForm_iff.mp hη _

/-- The differential of the cylinder coordinates at `q` sends `v = (a, b)` to `a + b i` times the
image of `(1, 0)`, the product being that of `ℂ`. -/
theorem cylinderExpDeriv_apply_eq_mul (q v : ℝ × ℝ) :
    cylinderExpDeriv q v = @HMul.hMul ℂ ℂ ℂ _
      (equivRealProdCLM.symm v) (cylinderExpDeriv q (1, 0)) := by
  -- `ring` needs the equation typed in `ℂ`, not in the tangent space, whose ring structure is
  -- the same only up to unfolding.
  change (_ : ℂ) = _
  rw [cylinderExpDeriv_apply, cylinderExpDeriv_apply]
  simp only [equivRealProdCLM_symm_apply, ofReal_zero, ofReal_one]
  ring

/-- **A `(0,1)`-form in the cylinder coordinates**, on any vector: a `(0,1)`-form `η` of the sphere
at `e^{2π(s + i t)}` takes the image of `v = (a, b)` under the differential of the cylinder
coordinates to `a - b i` times its value on the image of `(1, 0)`. -/
theorem apply_cylinderExpDeriv_of_isZeroOneForm {V : OnePoint ℂ → Type*}
    [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)] [∀ z, TopologicalSpace (V z)]
    [∀ z, Module ℂ (V z)] [∀ z, IsScalarTower ℝ ℂ (V z)] {q : ℝ × ℝ}
    {η : TangentSpace 𝓘(ℝ, ℂ) ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
      →L[ℝ] V ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)}
    (hη : almostComplexStructure.IsZeroOneForm η) (v : ℝ × ℝ) :
    η (cylinderExpDeriv q v) =
      starRingEnd ℂ (equivRealProdCLM.symm v) • η (cylinderExpDeriv q (1, 0)) := by
  rw [cylinderExpDeriv_apply_eq_mul]
  exact hη.apply_mul _ _

/-! ### The neck coordinates `w = ρ₀ e^{-s - 2π i t}` -/

/-- The differential at `q = (s, t)` of the neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}`
(`Complex.neckExp`) from `ℝ × ℝ` to the Riemann sphere, regarded as a real surface: the real
linear map `(a, b) ↦ -ρ₀ e^{-s - 2π i t} (a + 2π i b)` from `ℝ × ℝ` to the tangent space of the
sphere at `ρ₀ e^{-s - 2π i t}` (`OnePoint.hasMFDerivAt_coe_neckExp`). As
`OnePoint.cylinderExpDeriv`, it is typed on the model space `ℝ × ℝ`. -/
noncomputable def neckExpDeriv (ρ₀ : ℝ) (q : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) ((neckExp ρ₀ q : ℂ) : OnePoint ℂ) :=
  ((-neckExp ρ₀ q) • (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) : (ℝ × ℝ) →L[ℝ] ℂ)

theorem neckExpDeriv_def (ρ₀ : ℝ) (q : ℝ × ℝ) :
    neckExpDeriv ρ₀ q = ((-neckExp ρ₀ q) • (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) : (ℝ × ℝ) →L[ℝ] ℂ) :=
  (rfl)

/-- The differential of the neck coordinates at `(s, t)` sends `(a, b)` to
`-ρ₀ e^{-s - 2π i t} (a + 2π i b)`. -/
-- As for `cylinderExpDeriv_apply`, `apply_eq_apply_tangentSpaceCastModel_symm` retypes the
-- right-hand side as a tangent vector where a linear map on the tangent space is applied to it.
@[simp]
theorem neckExpDeriv_apply (ρ₀ : ℝ) (q v : ℝ × ℝ) :
    neckExpDeriv ρ₀ q v = (-neckExp ρ₀ q * (v.1 + 2 * π * I * v.2) : ℂ) := by
  -- As in `cylinderExpDeriv_apply`, restate the map as a map into `ℂ` before evaluating it.
  have h (L : (ℝ × ℝ) →L[ℝ] ℂ) (hL : neckExpDeriv ρ₀ q = L) : neckExpDeriv ρ₀ q v = L v :=
    DFunLike.congr_fun hL v
  rw [h _ (neckExpDeriv_def ρ₀ q)]
  rw [smul_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, ofRealCLM_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, smul_eq_mul]

/-- The neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` into the Riemann sphere, regarded as a
real surface, have derivative `OnePoint.neckExpDeriv ρ₀ q`, that is
`(a, b) ↦ -ρ₀ e^{-s - 2π i t} (a + 2π i b)`, at `q = (s, t)`. -/
theorem hasMFDerivAt_coe_neckExp (ρ₀ : ℝ) (q : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun p : ℝ × ℝ ↦ ((neckExp ρ₀ p : ℂ) : OnePoint ℂ)) q
      (neckExpDeriv ρ₀ q) :=
  (hasMFDerivAt_coe _).comp q (hasFDerivAt_neckExp ρ₀ q).hasMFDerivAt

/-- **The coordinates `(s, 2π t)` are holomorphic**: the image of `(0, 1)` under the differential
of the neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` is `2π` times the image of `(1, 0)` under
the almost complex structure of the sphere, that is `∂_t = 2π j ∂_s`. -/
theorem neckExpDeriv_zero_one (ρ₀ : ℝ) (q : ℝ × ℝ) :
    neckExpDeriv ρ₀ q (0, 1) = (2 * π : ℝ) •
      almostComplexStructure ((neckExp ρ₀ q : ℂ) : OnePoint ℂ) (neckExpDeriv ρ₀ q (1, 0)) := by
  rw [almostComplexStructure_apply _ (neckExpDeriv ρ₀ q (1, 0)), neckExpDeriv_apply,
    neckExpDeriv_apply]
  -- The tangent space `TangentSpace 𝓘(ℝ, ℂ) _` is `ℂ` by definition, with its scalar actions.
  change _ = ((2 * π : ℝ) : ℂ) * (I * _)
  push_cast
  ring

/-- **A `(0,1)`-form in the neck coordinates `w = ρ₀ e^{-s - 2π i t}`**: a `(0,1)`-form `η` of
the sphere at `ρ₀ e^{-s - 2π i t}`, for its almost complex structure and a complex structure of
the fibre, takes the image of `(0, 1)` under the differential of these coordinates to `-2π i`
times its value on the image of `(1, 0)`, that is `η (∂_t) = -2π (i η (∂_s))`. -/
theorem apply_neckExpDeriv_zero_one_of_isZeroOneForm {V : OnePoint ℂ → Type*}
    [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)] [∀ z, TopologicalSpace (V z)]
    [∀ z, Module ℂ (V z)] {ρ₀ : ℝ} {q : ℝ × ℝ}
    {η : TangentSpace 𝓘(ℝ, ℂ) ((neckExp ρ₀ q : ℂ) : OnePoint ℂ)
      →L[ℝ] V ((neckExp ρ₀ q : ℂ) : OnePoint ℂ)}
    (hη : almostComplexStructure.IsZeroOneForm η) :
    η (neckExpDeriv ρ₀ q (0, 1)) = -((2 * π : ℝ) • (I • η (neckExpDeriv ρ₀ q (1, 0)))) := by
  rw [neckExpDeriv_zero_one, _root_.map_smul, ← smul_neg,
    TauCeti.SmoothAlmostComplexStructure.isZeroOneForm_iff.mp hη]

end OnePoint

namespace Matrix.GeneralLinearGroup

open Metric

/-- **The derivative of a Möbius transformation in cylinder coordinates**: on the closed disc that
`A` sends into `ℂ \ {0}`, the derivative of `z ↦ A • z` on the Riemann sphere at `w`, on a vector
`u`, is the derivative `OnePoint.cylinderExpDeriv` of the cylinder coordinates at
`A.cylinderChart w`, on the image of `u` under the derivative `A.cylinderChartDeriv w` of the
chart. This is the chain rule for `A • w = exp (2π (s + i t))`,
`(s, t) = A.cylinderChart w` (`Matrix.GeneralLinearGroup.smul_coe_eq_cylinderExp_cylinderChart`). -/
theorem mfderiv_smul_coe_eq_cylinderExpDeriv {A : GL (Fin 2) ℂ} {ρ : ℝ}
    (hA : ∀ w ∈ closedBall (0 : ℂ) ρ,
      A • (w : OnePoint ℂ) ≠ OnePoint.infty ∧ A • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) (u : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (A • · : OnePoint ℂ → OnePoint ℂ) w u : ℂ) =
      OnePoint.cylinderExpDeriv (A.cylinderChart w) (A.cylinderChartDeriv w u) := by
  have hnum := num_ne_zero_of_mem_closedBall hA hw
  have hden := denom_ne_zero_of_mem_closedBall hA hw
  rw [OnePoint.mfderiv_smul_coe_apply A hden u, OnePoint.cylinderExpDeriv_apply,
    cylinderChartDeriv_apply, cylinderChart_fst, cylinderChart_snd,
    Complex.cylinderExp_re_div_im_div, exp_moebiusLog hA hw, moebiusLogDeriv_eq_det_div hA hw]
  simp only [Complex.equivRealProdCLM_apply]
  rw [Complex.re_add_im]
  -- Name the numerator and the denominator, so that `field_simp` sees them as the nonzero atoms
  -- of the hypotheses.
  generalize A 0 0 * w + A 0 1 = N at hnum ⊢
  generalize A 1 0 * w + A 1 1 = D at hden ⊢
  field_simp

end Matrix.GeneralLinearGroup

end
