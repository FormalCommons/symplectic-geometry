/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Iso
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The real derivative of an isomorphism of nodal curves

Let `e : TauCeti.NodalGluing.Iso 𝓘(ℂ) ∞ d d'` be an isomorphism of nodal curves presented by
flag-pair data `d` on `C : ι → Type*` and `d'` on `C' : ι' → Type*`: a biholomorphism
`Σ i, C i ≃ Σ j, C' j` of the normalizations that matches the nodes. This file studies its
derivative when the components are read as real surfaces modelled on `𝓘(ℝ, ℂ)`, each with the
almost complex structure `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold` of a complex
curve.

## Main definitions

* `TauCeti.NodalGluing.Iso.toRealDiffeomorph e`: `e` as a smooth diffeomorphism of the
  normalizations for the real models `𝓘(ℝ, ℂ)`, the restriction of scalars
  `Diffeomorph.restrictScalars'` of the biholomorphism underlying `e`.
* `TauCeti.NodalGluing.Iso.realMFDeriv e z`: the derivative of `e` at `z`, as a real-linear map
  from the tangent space of the component of `z` to that of the component of `e z`.

## Main results

* `TauCeti.NodalGluing.Iso.realMFDeriv_congr_point` and
  `TauCeti.NodalGluing.Iso.realMFDeriv_congr_point_apply`: the derivatives at equal
  points agree as maps `ℂ →L[ℝ] ℂ`, which lets a proof change the point of the derivative although
  the tangent vectors are typed through it;
* `TauCeti.NodalGluing.Iso.contMDiff_real`: `e` is smooth when the components are read as real
  surfaces;
* `TauCeti.NodalGluing.Iso.contMDiff_restrictScalars`: when the components are complex
  manifolds, `e` is `C^n` for the models `𝓘(𝕜, ℂ)`, for every field `𝕜` over which `ℂ` is a
  normed algebra and every `n`;
* `TauCeti.NodalGluing.Iso.isLocalDiffeomorph_real`: `e` is a local diffeomorphism at each point
  when the components are read as real surfaces;
* `TauCeti.NodalGluing.Iso.isPseudoholomorphicAt`: `e` is pseudoholomorphic for the structures of
  the normalizations as complex manifolds;
* `TauCeti.NodalGluing.Iso.contMDiff_componentDiffeomorph_real`,
  `TauCeti.NodalGluing.Iso.isLocalDiffeomorph_componentDiffeomorph_real` and
  `TauCeti.NodalGluing.Iso.isPseudoholomorphicAt_componentDiffeomorph`: the same three facts for
  the restriction `TauCeti.NodalGluing.Iso.componentDiffeomorph` of `e` to a component;
* `TauCeti.NodalGluing.Iso.realMFDeriv_mk`: on a component, its derivative is that of its
  restriction `TauCeti.NodalGluing.Iso.componentDiffeomorph` to that component;
* `TauCeti.NodalGluing.Iso.realMFDeriv_trans` and `TauCeti.NodalGluing.Iso.realMFDeriv_refl`:
  the chain rule for a composition of isomorphisms, and the derivative of the identity;
* `TauCeti.NodalGluing.Iso.isComplexLinear_realMFDeriv`: its derivative is complex linear for the
  almost complex structures of the two components;
* `TauCeti.NodalGluing.Iso.realMFDeriv_symm_apply_realMFDeriv` and
  `TauCeti.NodalGluing.Iso.realMFDeriv_realMFDeriv_symm_apply`: the derivative of `e.symm` at `e z`
  is its inverse (`TauCeti.NodalGluing.Iso.realMFDeriv_symm_comp_realMFDeriv`, as an equality of
  linear maps), and `TauCeti.NodalGluing.Iso.apply_realMFDeriv_symm_apply_realMFDeriv` carries
  the first across the propositional equality `e.symm (e z) = z` for a family of linear maps;
* `TauCeti.NodalGluing.Iso.isInvertible_realMFDeriv`: the derivative of `e` is invertible at each
  point, so that precomposition with it is injective
  (`TauCeti.NodalGluing.Iso.comp_realMFDeriv_injective`);
* `TauCeti.NodalGluing.Iso.isComplexAntilinear_comp_realMFDeriv`: precomposition with the
  derivative at `z` carries maps antilinear for the structure of the component of `e z` to maps
  antilinear for that of the component of `z`;
* `TauCeti.NodalGluing.Iso.isComplexAntilinear_comp_realMFDeriv_of_eq`: for maps `u₀` and `v`
  into an almost complex manifold with `u₀ = v ∘ e`, a section along `v` with antilinear values,
  precomposed with `e` and its derivative, has antilinear values along `u₀`.

The two inverse lemmas are Tau Ceti's `Diffeomorph.mfderiv_symm_apply_mfderiv_apply` for the real
diffeomorphism `TauCeti.NodalGluing.Iso.toRealDiffeomorph e`, and the commutation with `i` is
Tau Ceti's `MDifferentiableAt.mfderiv_modelWithCornersSelf_smul`. Invertibility is Mathlib's
`Diffeomorph.isInvertible_mfderiv` for the same real diffeomorphism.

## References

* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for isomorphisms of nodal curves.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

open TauCeti

variable {ι ι' Flag Flag' : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)]
  [∀ i, ChartedSpace ℂ (C i)] {C' : ι' → Type*} [∀ i, TopologicalSpace (C' i)]
  [∀ i, ChartedSpace ℂ (C' i)] {d : NodalGluing.FlagPairData ι Flag C}
  {d' : NodalGluing.FlagPairData ι' Flag' C'}

namespace TauCeti.NodalGluing.Iso

variable (e : Iso 𝓘(ℂ) ∞ d d')

/-- An isomorphism of nodal curves as a smooth diffeomorphism of the normalizations, the
components being read as real surfaces modelled on `𝓘(ℝ, ℂ)`. -/
def toRealDiffeomorph : (Σ i, C i) ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (Σ j, C' j) :=
  e.toDiffeomorph.restrictScalars' ℝ

/-- The definition of the real diffeomorphism of an isomorphism of nodal curves. -/
theorem toRealDiffeomorph_def : e.toRealDiffeomorph = e.toDiffeomorph.restrictScalars' ℝ :=
  (rfl)

/-- The real diffeomorphism of an isomorphism of nodal curves has the same underlying map. -/
@[simp]
theorem coe_toRealDiffeomorph : ⇑e.toRealDiffeomorph = e := by
  rw [toRealDiffeomorph_def, Diffeomorph.coe_restrictScalars', coe_toDiffeomorph]

/-- The real diffeomorphism of the inverse of an isomorphism of nodal curves is the inverse of
its real diffeomorphism. -/
@[simp]
theorem symm_toRealDiffeomorph : e.symm.toRealDiffeomorph = e.toRealDiffeomorph.symm := by
  rw [toRealDiffeomorph_def, toRealDiffeomorph_def, Diffeomorph.restrictScalars'_symm,
    symm_toDiffeomorph]

/-- The inverse of the real diffeomorphism of an isomorphism of nodal curves has the same
underlying map as the inverse isomorphism. -/
@[simp]
theorem coe_toRealDiffeomorph_symm : ⇑e.toRealDiffeomorph.symm = e.symm := by
  rw [← symm_toRealDiffeomorph, coe_toRealDiffeomorph]

/-- The real diffeomorphism of the identity isomorphism is the identity. -/
@[simp]
theorem refl_toRealDiffeomorph :
    (Iso.refl 𝓘(ℂ) ∞ d).toRealDiffeomorph = Diffeomorph.refl 𝓘(ℝ, ℂ) (Σ i, C i) ∞ := by
  rw [toRealDiffeomorph_def, refl_toDiffeomorph, Diffeomorph.restrictScalars'_refl]

/-- The real diffeomorphism of a composition of isomorphisms of nodal curves is the composition
of their real diffeomorphisms. -/
@[simp]
theorem trans_toRealDiffeomorph {ι'' Flag'' : Type*} {C'' : ι'' → Type*}
    [∀ i, TopologicalSpace (C'' i)] [∀ i, ChartedSpace ℂ (C'' i)]
    {d'' : NodalGluing.FlagPairData ι'' Flag'' C''} (e' : Iso 𝓘(ℂ) ∞ d' d'') :
    (e.trans e').toRealDiffeomorph = e.toRealDiffeomorph.trans e'.toRealDiffeomorph := by
  rw [toRealDiffeomorph_def, toRealDiffeomorph_def, toRealDiffeomorph_def, trans_toDiffeomorph,
    Diffeomorph.restrictScalars'_trans]

/-- The derivative of an isomorphism of nodal curves `e` at a point `z` of the normalization, as a
real-linear map from the tangent space of the component of `z` to that of the component of `e z`,
the components being read as real surfaces. It is the real manifold derivative of `e` on the
normalizations, whose tangent spaces at `z` and at `z.2` are both `ℂ`. -/
def realMFDeriv (z : Σ i, C i) :
    TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (e z).2 :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z

/-- The definition of the real derivative of an isomorphism of nodal curves. -/
theorem realMFDeriv_def (z : Σ i, C i) :
    e.realMFDeriv z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z :=
  (rfl)

/-- **The real derivative at equal points.** For `z = z'`, the real derivatives of an isomorphism
of nodal curves at `z` and at `z'` are the same map `ℂ →L[ℝ] ℂ`. The point cannot be rewritten
directly, since the tangent spaces of the source and target are typed through it. This is
Mathlib's `mfderiv_congr_point` for the map underlying `e`. -/
theorem realMFDeriv_congr_point {z z' : Σ i, C i} (h : z = z') :
    @Eq (ℂ →L[ℝ] ℂ) (e.realMFDeriv z) (e.realMFDeriv z') := by
  rw [realMFDeriv_def, realMFDeriv_def]
  exact mfderiv_congr_point h

/-- **The real derivative at equal points, at a vector.** For `z = z'`, the real derivatives of
an isomorphism of nodal curves at `z` and at `z'` send each `v : ℂ` to the same value. -/
theorem realMFDeriv_congr_point_apply {z z' : Σ i, C i} (h : z = z') (v : ℂ) :
    @Eq ℂ (e.realMFDeriv z v) (e.realMFDeriv z' v) :=
  DFunLike.congr_fun (e.realMFDeriv_congr_point h) v

/-- An isomorphism of nodal curves is smooth on the normalizations, the components being read as
real surfaces. -/
theorem contMDiff_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e := by
  simpa using e.toRealDiffeomorph.contMDiff

/-- **An isomorphism of nodal curves is `C^n` over every subfield.** If the components are complex
manifolds, an isomorphism of nodal curves, a biholomorphism of the normalizations, is `C^n` for
the models `𝓘(𝕜, ℂ)`, for every field `𝕜` over which `ℂ` is a normed algebra and every `n`,
`n = ω` included. Unlike `TauCeti.NodalGluing.Iso.contMDiff_real`, which needs no manifold
structure on the components, this uses that a holomorphic map is analytic. -/
theorem contMDiff_restrictScalars [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]
    [∀ i, IsManifold 𝓘(ℂ) ∞ (C' i)] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {n : WithTop ℕ∞} : ContMDiff 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n e := by
  have hc := e.toDiffeomorph.contMDiff
  rw [coe_toDiffeomorph] at hc
  exact ((hc.mdifferentiable (by simp)).contMDiff (n := n)).restrictScalars' 𝕜

/-- An isomorphism of nodal curves is a local diffeomorphism at each point of the normalization,
the components being read as real surfaces. -/
theorem isLocalDiffeomorph_real : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e := by
  simpa using e.toRealDiffeomorph.isLocalDiffeomorph

/-- An isomorphism of nodal curves is real differentiable on the normalizations. -/
theorem mdifferentiableAt_real (z : Σ i, C i) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z :=
  e.contMDiff_real.mdifferentiableAt (by simp)

section Component

variable [∀ i, ConnectedSpace (C i)] [∀ i, ConnectedSpace (C' i)]

/-- The restriction of an isomorphism of nodal curves to a component is smooth, the components
being read as real surfaces. -/
theorem contMDiff_componentDiffeomorph_real (i : ι) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e.componentDiffeomorph i) :=
  (e.componentDiffeomorph i).contMDiff.restrictScalars' ℝ

/-- The restriction of an isomorphism of nodal curves to a component is real differentiable. -/
theorem mdifferentiableAt_componentDiffeomorph_real (i : ι) (z : C i) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.componentDiffeomorph i) z :=
  (e.contMDiff_componentDiffeomorph_real i).mdifferentiableAt (by simp)

/-- The restriction of an isomorphism of nodal curves to a component is a local diffeomorphism at
each point, the components being read as real surfaces. -/
theorem isLocalDiffeomorph_componentDiffeomorph_real (i : ι) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e.componentDiffeomorph i) := by
  simpa using ((e.componentDiffeomorph i).restrictScalars' ℝ).isLocalDiffeomorph

end Component

/-- **The real derivative on a component**: at the point `z` of the component `i`, the real
derivative of `e` is that of its restriction `e.componentDiffeomorph i` to that component. -/
theorem realMFDeriv_mk [∀ i, ConnectedSpace (C i)] [∀ i, ConnectedSpace (C' i)] (i : ι)
    (z : C i) :
    e.realMFDeriv ⟨i, z⟩ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.componentDiffeomorph i) z := by
  have hc : ⇑e ∘ Sigma.mk i = Sigma.mk (e.vertexEquiv i) ∘ e.componentDiffeomorph i :=
    funext fun z' ↦ (e.mk_componentDiffeomorph_apply i z').symm
  rw [realMFDeriv_def, mfderiv_sigma, hc,
    mfderiv_comp z ((contMDiff_sigmaMk (n := 1) _).mdifferentiableAt one_ne_zero)
      (e.mdifferentiableAt_componentDiffeomorph_real i z),
    mfderiv_sigmaMk]
  exact ContinuousLinearMap.id_comp _

/-- **The chain rule for isomorphisms of nodal curves**: the real derivative of `e.trans e'` at
`z` is the real derivative of `e'` at `e z` composed with that of `e` at `z`. -/
theorem realMFDeriv_trans {ι'' Flag'' : Type*} {C'' : ι'' → Type*}
    [∀ i, TopologicalSpace (C'' i)] [∀ i, ChartedSpace ℂ (C'' i)]
    {d'' : NodalGluing.FlagPairData ι'' Flag'' C''} (e' : Iso 𝓘(ℂ) ∞ d' d'') (z : Σ i, C i) :
    (e.trans e').realMFDeriv z = (e'.realMFDeriv (e z)).comp (e.realMFDeriv z) := by
  have hc : ⇑(e.trans e') = e' ∘ e := funext fun w ↦ trans_apply e e' w
  rw [realMFDeriv_def, realMFDeriv_def, realMFDeriv_def, hc]
  exact mfderiv_comp z (e'.mdifferentiableAt_real (e z)) (e.mdifferentiableAt_real z)

/-- The real derivative of the identity isomorphism of nodal curves is the identity. -/
@[simp]
theorem realMFDeriv_refl (z : Σ i, C i) :
    (Iso.refl 𝓘(ℂ) ∞ d).realMFDeriv z = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z.2) := by
  have hc : ⇑(Iso.refl 𝓘(ℂ) ∞ d) = id := funext fun w ↦ refl_apply w
  rw [realMFDeriv_def, hc]
  exact mfderiv_id

/-- The real derivative of an isomorphism of nodal curves commutes with multiplication by `i`. -/
theorem realMFDeriv_I_smul (z : Σ i, C i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    e.realMFDeriv z (Complex.I • (show ℂ from v)) =
      Complex.I • (show ℂ from e.realMFDeriv z v) := by
  have h := e.toDiffeomorph.mdifferentiable (by simp) z
  rw [coe_toDiffeomorph] at h
  rw [realMFDeriv_def]
  exact h.mfderiv_modelWithCornersSelf_smul ℝ _ v

/-- The derivative of the inverse of an isomorphism of nodal curves at `e z` undoes the derivative
of the isomorphism at `z`. -/
@[simp]
theorem realMFDeriv_symm_apply_realMFDeriv (z : Σ i, C i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    e.symm.realMFDeriv (e z) (e.realMFDeriv z v) = v := by
  have h := e.toRealDiffeomorph.mfderiv_symm_apply_mfderiv_apply (by simp) z v
  rwa [coe_toRealDiffeomorph_symm, coe_toRealDiffeomorph, ← realMFDeriv_def,
    ← realMFDeriv_def] at h

/-- The derivative of the inverse of an isomorphism of nodal curves at `e z`, composed with the
derivative of the isomorphism at `z`, is the identity. -/
theorem realMFDeriv_symm_comp_realMFDeriv (z : Σ i, C i) :
    (e.symm.realMFDeriv (e z)).comp (e.realMFDeriv z) = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext (e.realMFDeriv_symm_apply_realMFDeriv z)

/-- The derivative of an isomorphism of nodal curves at `e.symm w` undoes the derivative of its
inverse at `w`. -/
@[simp]
theorem realMFDeriv_realMFDeriv_symm_apply (w : Σ i, C' i) (v : TangentSpace 𝓘(ℝ, ℂ) w.2) :
    e.realMFDeriv (e.symm w) (e.symm.realMFDeriv w v) = v := by
  have h := e.toRealDiffeomorph.symm.mfderiv_symm_apply_mfderiv_apply (by simp) w v
  rwa [Diffeomorph.symm_symm, coe_toRealDiffeomorph_symm, coe_toRealDiffeomorph,
    ← realMFDeriv_def, ← realMFDeriv_def] at h

/-- A family `A` of real-linear maps out of the tangent spaces of the normalization, with values
in the tangent spaces of a manifold `M` along a map `f`, takes the same value at `e.symm (e z)` on
the vector `de⁻¹ (de v)` as at `z` on `v`. The point `e.symm (e z)` is `z` only propositionally, so
this is not a plain rewrite by `realMFDeriv_symm_apply_realMFDeriv`. -/
theorem apply_realMFDeriv_symm_apply_realMFDeriv {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] {f : (Σ i, C i) → M}
    (A : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (f z)) (z : Σ i, C i)
    (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    A (e.symm (e z)) (e.symm.realMFDeriv (e z) (e.realMFDeriv z v)) = A z v := by
  have key : ∀ z', z' = z → ∀ v' : TangentSpace 𝓘(ℝ, ℂ) z'.2, A z' v' = A z v' := by
    rintro _ rfl v'
    rfl
  exact (key _ (e.symm_apply_apply z) _).trans
    (congrArg (A z) (e.realMFDeriv_symm_apply_realMFDeriv z v))

/-- The real derivative of an isomorphism of nodal curves at any point is invertible. -/
theorem isInvertible_realMFDeriv (z : Σ i, C i) : (e.realMFDeriv z).IsInvertible := by
  have h := e.toRealDiffeomorph.isInvertible_mfderiv (by simp) (x := z)
  rwa [coe_toRealDiffeomorph, ← realMFDeriv_def] at h

/-- Precomposition with the derivative of an isomorphism of nodal curves at `z` is injective,
since that derivative is onto. -/
theorem comp_realMFDeriv_injective {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (z : Σ i, C i) :
    Function.Injective fun A : TangentSpace 𝓘(ℝ, ℂ) (e z).2 →L[ℝ] W ↦
      A.comp (e.realMFDeriv z) := by
  intro A B h
  ext v
  obtain ⟨w, rfl⟩ := (e.isInvertible_realMFDeriv z).surjective v
  simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h w

variable [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C' i)]

/-- An isomorphism of nodal curves is pseudoholomorphic for the almost complex structures of the
normalizations as complex manifolds. -/
theorem isPseudoholomorphicAt (z : Σ i, C i) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ (Σ i, C i))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (Σ i, C' i)) e z :=
  isPseudoholomorphicAt_ofComplexManifold_iff.2 <|
    e.toDiffeomorph.mdifferentiable (by simp) z

/-- The restriction of an isomorphism of nodal curves to a component is pseudoholomorphic for the
almost complex structures of the two components as complex curves. -/
theorem isPseudoholomorphicAt_componentDiffeomorph [∀ i, ConnectedSpace (C i)]
    [∀ i, ConnectedSpace (C' i)] (i : ι) (z : C i) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C' (e.vertexEquiv i)))
      (e.componentDiffeomorph i) z :=
  isPseudoholomorphicAt_ofComplexManifold_iff.2 <|
    (e.componentDiffeomorph i).mdifferentiable (by simp) z

/-- The real derivative of an isomorphism of nodal curves is complex linear for the almost complex
structures of the components of `z` and of `e z` as complex curves. -/
theorem isComplexLinear_realMFDeriv (z : Σ i, C i) :
    IsComplexLinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C' (e z).1)).almostComplexStructureAt
        (e z).2).toLinearMap
      (e.realMFDeriv z).toLinearMap := by
  rw [← isComplexLinearMap_iff_isComplexLinear, isComplexLinearMap_iff_apply]
  intro v
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
  exact e.realMFDeriv_I_smul z v

/-- Precomposition with the derivative of an isomorphism of nodal curves at `z` carries a map
antilinear for the structure of the component of `e z` as a complex curve to one antilinear for
that of the component of `z`. -/
theorem isComplexAntilinear_comp_realMFDeriv {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {J' : W →ₗ[ℝ] W} {z : Σ i, C i}
    {A : TangentSpace 𝓘(ℝ, ℂ) (e z).2 →L[ℝ] W}
    (hA : IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C' (e z).1)).almostComplexStructureAt
        (e z).2).toLinearMap J' A.toLinearMap) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap J' (A.comp (e.realMFDeriv z)).toLinearMap :=
  hA.comp_isComplexLinear (e.isComplexLinear_realMFDeriv z)

/-- **Antilinear sections under an isomorphism of nodal curves.** Let `s` be a section along a
map `v` out of the normalization of the target of an isomorphism `e` of nodal curves, whose value
at each `w` is antilinear for the complex structure of the component of `w` and `J (v w)`. For a
map `u₀` with `u₀ z = v (e z)` for every `z`, the section `z ↦ s (e z) ∘ de_z` along `u₀` has
values antilinear for the complex structure of the component of `z` and `J (u₀ z)`.

Applied to `e.symm`, with `u' ∘ e` in place of `v` and `u'` in place of `u₀`, this carries
antilinear sections along `u' ∘ e` back to antilinear sections along `u'`. -/
theorem isComplexAntilinear_comp_realMFDeriv_of_eq {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold I ∞ M] {J : SmoothAlmostComplexStructure I M}
    {v : (Σ j, C' j) → M} {u₀ : (Σ i, C i) → M} (h : ∀ z, u₀ z = v (e z))
    {s : ∀ w : Σ j, C' j, TangentSpace 𝓘(ℝ, ℂ) w.2 →L[ℝ] TangentSpace I (v w)}
    (hs : ∀ w, IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C' w.1)).almostComplexStructureAt
        w.2).toLinearMap
      (J.almostComplexStructureAt (v w)).toLinearMap (s w).toLinearMap)
    (z : Σ i, C i) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt (u₀ z)).toLinearMap
      ((s (e z)).comp (e.realMFDeriv z)).toLinearMap := by
  rw [h z]
  exact e.isComplexAntilinear_comp_realMFDeriv (hs (e z))

end TauCeti.NodalGluing.Iso

end
