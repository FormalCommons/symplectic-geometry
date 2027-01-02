/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Family
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousLinearMapAt
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The Floer linearization of a field read through a map, and its coefficient in a frame

Let `κ : ℝ × W → M` be a map from the product of the `t`-line with a finite-dimensional real
normed space `W`, and `X` a field along `κ`. A map `w : ℝ × ℝ → W` from the `(s, t)`-plane reads
the map `u z = κ (z.2, w z)` and the field `ξ z = X (z.2, w z)` along it. For Floer data that
depend on `t` only, `J z = J' z.2`, `K_s z = K'_s z.2`, `K_t z = K'_t z.2`, this file writes
Tau Ceti's covariant linearization `D_u ξ` (`TauCeti.SmoothTwoForm.floerLinearization`) at `z` as
the value of one expression at the point `(z.2, w z)` and the derivative `Dw` of the reading at
`z`. With `∇^κ` the covariant derivative along `κ` and `dκ` the derivative of `κ`, it is

`∇^κ_{(0, Dw ∂_s)} X - ∇_X X_{K'_s} + (∇_X J') (dκ (1, Dw ∂_t) - X_{K'_t})`
`  + J' (∇^κ_{(1, Dw ∂_t)} X - ∇_X X_{K'_t})`,

the field `TauCeti.SmoothTwoForm.floerLinearizationAlong` on `(ℝ × W) × (ℝ × ℝ →L[ℝ] W)`.

## Proof

Tau Ceti's `TauCeti.SmoothTwoForm.floerLinearization_eq_alongMap` writes `D_u ξ` through the
covariant derivative of `ξ` along `u`. With `g z = (z.2, w z)`, the map `u` is `κ ∘ g` and `ξ` is
`X ∘ g`, so Tau Ceti's `CovariantDerivative.alongMap_comp` turns that derivative into the one along
`κ` in the directions `dg_z ∂_s = (0, Dw ∂_s)` and `dg_z ∂_t = (1, Dw ∂_t)`, and the chain rule
gives `∂_t u = dκ (1, Dw ∂_t)`.

## Regularity

The field `floerLinearizationAlong` is `C^n` jointly in the point and the derivative, for a `C^n`
connection, a field `p ↦ (κ p, X p)` of class `C^(n+1)` and data of class `C^(n+1)`. Its two
covariant derivatives along `κ` are those of `CovariantDerivative.contMDiffAt_alongMap_uncurry`
composed with affine maps of `(p, L)`, the term `dκ_p (1, L (0, 1))` is smooth by Tau Ceti's
`ContMDiffAt.mfderiv_apply_modelSpace`, and the other terms are treated as in the proof of
`TauCeti.SmoothTwoForm.contMDiff_floerLinearization_tangentBundle`, at a point.

## The coefficient in a frame

For a family `G p : F →L[ℝ] T_{κ p} M` of linear maps from a finite-dimensional space `F`, the
frame `Φ z = G (z.2, w z)` along `u` reads the same way. Tau Ceti's zeroth-order coefficient
`TauCeti.SmoothTwoForm.floerFrameCoeff` of `D_u` in `Φ` sends each vector `b i` of the basis
`Module.finBasis ℝ F` to `(Φ z)⁻¹ (D_u (Φ (b i)) z)`. By the identity above, at `z` this is the
value at `((z.2, w z), Dw_z)` of `TauCeti.SmoothTwoForm.floerFrameCoeffAlong`, the map that sends
`b i` to `(G p)⁻¹` of `floerLinearizationAlong` for the field `p ↦ G p (b i)`. So the coefficient
is a function of the point and the derivative of the reading. Reading through an affine map
with a given point and derivative, Tau Ceti's
`TauCeti.SmoothTwoForm.apply_floerFrameCoeff_of_mdifferentiableAt` gives the value of that
function on any vector, not only on the basis. Where `G` is invertible, the function is `C^n`:
each of its values on the basis is the reading, through the inverse of `G`, of
a field that is `C^n` by the previous section, and such a reading is `C^n` by
`Bundle.contDiffAt_inverse_apply_of_contMDiffAt`, as `CylinderFrame.contDiff_toEquiv_symm_apply`
reads vector fields in a cylinder frame. It is periodic in the point when `κ`, `G` and the data
are, since translating all of them translates the covariant derivatives along `κ`
(`CovariantDerivative.alongMap_comp_add_right`); the argument for that follows the one of
Tau Ceti's `TauCeti.SmoothTwoForm.floerFrameCoeff_add_of_forall_eq`.

## Main results

* `TauCeti.SmoothTwoForm.floerLinearizationAlong`: the expression above, with its `_def` lemma.
* `TauCeti.SmoothTwoForm.floerLinearization_eq_floerLinearizationAlong`: `D_u ξ` at `z` is its
  value at `((z.2, w z), Dw_z)`.
* `TauCeti.SmoothTwoForm.contMDiffAt_floerLinearizationAlong`,
  `TauCeti.SmoothTwoForm.contMDiffOn_floerLinearizationAlong`: it is `C^n` in `(p, L)`.
* `TauCeti.SmoothTwoForm.floerFrameCoeffAlong`: the coefficient in a frame as a function of
  `(p, L)`, with `floerFrameCoeff_eq_floerFrameCoeffAlong`, its agreement with Tau Ceti's
  `floerFrameCoeff` in the frame read through `w`.
* `TauCeti.SmoothTwoForm.apply_floerFrameCoeffAlong`: `G p` sends its value on any vector `v`
  to `floerLinearizationAlong` for the field `p ↦ G p v`.
* `TauCeti.SmoothTwoForm.contDiffAt_floerFrameCoeffAlong`,
  `TauCeti.SmoothTwoForm.contDiffOn_floerFrameCoeffAlong`: it is `C^n` in `(p, L)` where `G` is
  invertible.
* `TauCeti.SmoothTwoForm.floerFrameCoeffAlong_add_of_forall_eq`: it is periodic when `κ`, `G` and
  the data are.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1.
-/

public section

open Bundle CovariantDerivative
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (J' : ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (K's K' : ℝ → M → ℝ)
  (κ : ℝ × W → M) (X : ∀ p, TangentSpace I (κ p))

/-- **The Floer linearization along a map, as a function of the point and the derivative.** For a
map `κ : ℝ × W → M`, a field `X` along `κ` and Floer data `J'`, `K's`, `K'` that depend on `t`
only, the field along `κ ∘ Prod.fst` whose value at `(p, L)` is
`∇^κ_{(0, L (1, 0))} X - ∇_{X p} X_{K's p.1} + (∇_{X p} J' p.1) (dκ_p (1, L (0, 1)) - X_{K' p.1})`
`+ J' p.1 (∇^κ_{(1, L (0, 1))} X - ∇_{X p} X_{K' p.1})`, with `∇^κ` the covariant derivative along
`κ`. It is the linearization of a field read through a map `w` at the point `(z.2, w z)` and the
derivative of `w` at `z` (`floerLinearization_eq_floerLinearizationAlong`). -/
noncomputable def floerLinearizationAlong (q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) :
    TangentSpace I (κ q.1) :=
  cov.alongMap 𝓘(ℝ, ℝ × W) κ X q.1 ((0, q.2 (1, 0)) : ℝ × W) -
      cov (ω.hamiltonianVectorField (K's q.1.1)) (κ q.1) (X q.1) +
    cov.hom cov (J' q.1.1) (κ q.1) (X q.1)
      (mfderiv 𝓘(ℝ, ℝ × W) I κ q.1 ((1, q.2 (0, 1)) : ℝ × W) -
        ω.hamiltonianVectorField (K' q.1.1) (κ q.1)) +
    J' q.1.1 (κ q.1) (cov.alongMap 𝓘(ℝ, ℝ × W) κ X q.1 ((1, q.2 (0, 1)) : ℝ × W) -
      cov (ω.hamiltonianVectorField (K' q.1.1)) (κ q.1) (X q.1))

/-- The value of `floerLinearizationAlong`, term by term. -/
theorem floerLinearizationAlong_def (q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) :
    ω.floerLinearizationAlong cov J' K's K' κ X q =
      cov.alongMap 𝓘(ℝ, ℝ × W) κ X q.1 ((0, q.2 (1, 0)) : ℝ × W) -
          cov (ω.hamiltonianVectorField (K's q.1.1)) (κ q.1) (X q.1) +
        cov.hom cov (J' q.1.1) (κ q.1) (X q.1)
          (mfderiv 𝓘(ℝ, ℝ × W) I κ q.1 ((1, q.2 (0, 1)) : ℝ × W) -
            ω.hamiltonianVectorField (K' q.1.1) (κ q.1)) +
        J' q.1.1 (κ q.1) (cov.alongMap 𝓘(ℝ, ℝ × W) κ X q.1 ((1, q.2 (0, 1)) : ℝ × W) -
          cov (ω.hamiltonianVectorField (K' q.1.1)) (κ q.1) (X q.1)) :=
  (rfl)

/-- **The Floer linearization of a field read through a map.** Let `w : ℝ × ℝ → W` be
differentiable at `z`, and let `p ↦ (κ p, X p)` be differentiable at `(z.2, w z)` as a map into
the tangent bundle. Then the covariant linearization of `ξ z = X (z.2, w z)` along
`u z = κ (z.2, w z)`, for the data `J z = J' z.2`, `K_s z = K's z.2`, `K_t z = K' z.2`, is
`floerLinearizationAlong` at the point `(z.2, w z)` and the derivative of `w` at `z`. -/
theorem floerLinearization_eq_floerLinearizationAlong {w : ℝ × ℝ → W} {z : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w z)
    (hX : MDifferentiableAt 𝓘(ℝ, ℝ × W) I.tangent
      (fun p ↦ (⟨κ p, X p⟩ : TangentBundle I M)) (z.2, w z)) :
    ω.floerLinearization cov (fun z ↦ J' z.2) (fun z ↦ K's z.2) (fun z ↦ K' z.2)
        (fun z ↦ κ (z.2, w z)) (fun z ↦ X (z.2, w z)) z =
      ω.floerLinearizationAlong cov J' K's K' κ X ((z.2, w z), fderiv ℝ w z) := by
  let g : ℝ × ℝ → ℝ × W := fun z ↦ (z.2, w z)
  have hκ : MDifferentiableAt 𝓘(ℝ, ℝ × W) I κ (z.2, w z) :=
    ((mdifferentiableAt_totalSpace_iff _ _).1 hX).1
  have hgd : HasFDerivAt g ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ w z)) z :=
    hasFDerivAt_snd.prodMk hw.hasFDerivAt
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × W) g z :=
    hgd.differentiableAt.mdifferentiableAt
  have hXc := (TauCeti.Manifold.mdifferentiableAt_sectionCoord_iff κ X hκ
    (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (κ (g z)))).2 hX
  -- The map `u` is `κ ∘ g` and the field `ξ` is `X ∘ g`, up to unfolding `g` and the composition.
  have hcomp : cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z ↦ κ (z.2, w z)) (fun z ↦ X (z.2, w z)) z =
      (cov.alongMap 𝓘(ℝ, ℝ × W) κ X (g z)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × W) g z) :=
    cov.alongMap_comp κ X hg hκ hXc
  have hu : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ κ (z.2, w z)) z =
      (mfderiv 𝓘(ℝ, ℝ × W) I κ (g z)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × W) g z) :=
    mfderiv_comp z hκ hg
  have hdg (v : ℝ × ℝ) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × W) g z v = ((v.2, fderiv ℝ w z v) : ℝ × W) :=
    -- The identifications of the tangent spaces of `ℝ × ℝ` and `ℝ × W` with the spaces themselves
    -- are the identity (`NormedSpace.fromTangentSpace_apply`); `rw` cannot use them, since `v`
    -- would have to be read as a tangent vector in the motive.
    hgd.mfderiv_apply v
  have hs : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × W) g z stdComplexLineReal =
      ((0, fderiv ℝ w z (1, 0)) : ℝ × W) :=
    (hdg _).trans (by rw [stdComplexLineReal_eq])
  have ht : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × W) g z stdComplexLineImag =
      ((1, fderiv ℝ w z (0, 1)) : ℝ × W) :=
    (hdg _).trans (by rw [stdComplexLineImag_eq])
  have h₁ : cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z ↦ κ (z.2, w z)) (fun z ↦ X (z.2, w z)) z
      stdComplexLineReal =
        cov.alongMap 𝓘(ℝ, ℝ × W) κ X (g z) ((0, fderiv ℝ w z (1, 0)) : ℝ × W) := by
    rw [hcomp]
    exact (ContinuousLinearMap.comp_apply _ _ _).trans (congrArg _ hs)
  have h₂ : cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z ↦ κ (z.2, w z)) (fun z ↦ X (z.2, w z)) z
      stdComplexLineImag =
        cov.alongMap 𝓘(ℝ, ℝ × W) κ X (g z) ((1, fderiv ℝ w z (0, 1)) : ℝ × W) := by
    rw [hcomp]
    exact (ContinuousLinearMap.comp_apply _ _ _).trans (congrArg _ ht)
  have h₃ : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ κ (z.2, w z)) z stdComplexLineImag =
      mfderiv 𝓘(ℝ, ℝ × W) I κ (g z) ((1, fderiv ℝ w z (0, 1)) : ℝ × W) := by
    rw [hu]
    exact (ContinuousLinearMap.comp_apply _ _ _).trans (congrArg _ ht)
  have hξ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z ↦ (⟨κ (z.2, w z), X (z.2, w z)⟩ : TangentBundle I M)) z :=
    hX.comp z hg
  rw [ω.floerLinearization_eq_alongMap cov hξ, floerLinearizationAlong_def,
    perturbedMFDeriv_apply_stdComplexLineImag, h₁, h₂, h₃]

/-- **Translating the Floer linearization along a map.** For the translates `p ↦ κ (p + τ)` and
`p ↦ X (p + τ)` and the data translated by `τ.1` in `t`, `floerLinearizationAlong` at `(p, L)` is
its value for `κ`, `X` and the data at `(p + τ, L)`. No regularity is needed. -/
theorem floerLinearizationAlong_comp_add_right (τ : ℝ × W) (q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) :
    ω.floerLinearizationAlong cov (fun t ↦ J' (t + τ.1)) (fun t ↦ K's (t + τ.1))
        (fun t ↦ K' (t + τ.1)) (fun p ↦ κ (p + τ)) (fun p ↦ X (p + τ)) q =
      ω.floerLinearizationAlong cov J' K's K' κ X (q.1 + τ, q.2) := by
  simp only [floerLinearizationAlong_def, cov.alongMap_comp_add_right κ X τ,
    TauCeti.mfderiv_comp_add_right, Prod.fst_add]
  -- The directions `(0, L (1, 0))` and `(1, L (0, 1))` are read as tangent vectors at `q.1` on
  -- one side and at `q.1 + τ` on the other; both tangent spaces are `ℝ × W`.
  rfl

section Regularity

variable [T2Space M] {n : WithTop ℕ∞} [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]
  {J' K's K' κ X}

/-- The space of the points `p` and the derivatives `L` of a reading. -/
local notation "𝒬" => (ℝ × W) × (ℝ × ℝ →L[ℝ] W)

/-- **Regularity of the Floer linearization along a map, at a point.** Let `∇` be a `C^n`
connection on `TM`, and let `q ↦ (κ q, X q)` be `C^(n+1)` at `p` as a map into the tangent bundle.
Let `(t, y) ↦ J' t y` be `C^(n+1)` into the endomorphism bundle, and the Hamiltonian vector fields
`(t, y) ↦ X_{K's t}(y)` and `(t, y) ↦ X_{K' t}(y)` of `ω` be `C^(n+1)` into the tangent bundle,
each at `(p.1, κ p)`. Then for every `L`, the map `q ↦ (κ q.1, floerLinearizationAlong q)` is
`C^n` at `(p, L)` as a map into the tangent bundle. -/
theorem contMDiffAt_floerLinearizationAlong {p : ℝ × W}
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (n + 1)
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2 (J' q.1 q.2)) (p.1, κ p))
    (hKs : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (n + 1)
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (K's q.1) q.2⟩ : TangentBundle I M))
      (p.1, κ p))
    (hKt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (n + 1)
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (K' q.1) q.2⟩ : TangentBundle I M))
      (p.1, κ p))
    (hX : ContMDiffAt 𝓘(ℝ, ℝ × W) I.tangent (n + 1) (fun p ↦ TotalSpace.mk' E (κ p) (X p)) p)
    (L : ℝ × ℝ →L[ℝ] W) :
    ContMDiffAt 𝓘(ℝ, (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) I.tangent n
      (fun q ↦ (⟨κ q.1, ω.floerLinearizationAlong cov J' K's K' κ X q⟩ : TangentBundle I M))
      (p, L) := by
  have hκ : ContMDiffAt 𝓘(ℝ, ℝ × W) I (n + 1) κ p := (contMDiffAt_proj (TangentSpace I)).comp p hX
  have hfst : ContMDiffAt 𝓘(ℝ, 𝒬) 𝓘(ℝ, ℝ × W) n Prod.fst (p, L) :=
    contMDiffAt_iff_contDiffAt.2 contDiffAt_fst
  -- The map `q ↦ (q.1.1, κ q.1)`, along which the data are read.
  have hgraph : ContMDiffAt 𝓘(ℝ, 𝒬) (𝓘(ℝ, ℝ).prod I) n (fun q : 𝒬 ↦ (q.1.1, κ q.1)) (p, L) :=
    (contMDiffAt_iff_contDiffAt.2 (by fun_prop)).prodMk ((hκ.of_le le_self_add).comp (p, L) hfst)
  -- The map `(q, y) ↦ (q.1.1, y)`, through which the data become families over `𝒬`.
  have hpar : ContMDiff (𝓘(ℝ, 𝒬).prod I) (𝓘(ℝ, ℝ).prod I) (n + 1)
      (fun q : 𝒬 × M ↦ (q.1.1.1, q.2)) :=
    ((contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ (n + 1) fun q : 𝒬 ↦ q.1.1)).comp
      contMDiff_fst).prodMk contMDiff_snd
  have hXq : ContMDiffAt 𝓘(ℝ, 𝒬) I.tangent n
      (fun q : 𝒬 ↦ TotalSpace.mk' E (κ q.1) (X q.1)) (p, L) :=
    (hX.of_le le_self_add).comp (p, L) hfst
  -- The two covariant derivatives along `κ`.
  have hAs : ContMDiffAt 𝓘(ℝ, 𝒬) I.tangent n (fun q : 𝒬 ↦ TotalSpace.mk' E (κ q.1)
      (cov.alongMap 𝓘(ℝ, ℝ × W) κ X q.1 ((0, q.2 (1, 0)) : ℝ × W))) (p, L) :=
    (cov.contMDiffAt_alongMap_uncurry hX _).comp (p, L)
      (contMDiffAt_iff_contDiffAt.2 (by fun_prop) :
        ContMDiffAt 𝓘(ℝ, 𝒬) 𝓘(ℝ, (ℝ × W) × (ℝ × W)) n
          (fun q : 𝒬 ↦ (q.1, ((0, q.2 (1, 0)) : ℝ × W))) (p, L))
  have hAt : ContMDiffAt 𝓘(ℝ, 𝒬) I.tangent n (fun q : 𝒬 ↦ TotalSpace.mk' E (κ q.1)
      (cov.alongMap 𝓘(ℝ, ℝ × W) κ X q.1 ((1, q.2 (0, 1)) : ℝ × W))) (p, L) :=
    (cov.contMDiffAt_alongMap_uncurry hX _).comp (p, L)
      (contMDiffAt_iff_contDiffAt.2 (by fun_prop) :
        ContMDiffAt 𝓘(ℝ, 𝒬) 𝓘(ℝ, (ℝ × W) × (ℝ × W)) n
          (fun q : 𝒬 ↦ (q.1, ((1, q.2 (0, 1)) : ℝ × W))) (p, L))
  -- The term `dκ_p (1, L (0, 1))`.
  have hvel : ContMDiffAt 𝓘(ℝ, 𝒬) I.tangent n (fun q : 𝒬 ↦ TotalSpace.mk' E (κ q.1)
      (mfderiv 𝓘(ℝ, ℝ × W) I κ q.1 ((1, q.2 (0, 1)) : ℝ × W))) (p, L) :=
    hκ.mfderiv_apply_modelSpace (b := Prod.fst) (s := fun q : 𝒬 ↦ ((1, q.2 (0, 1)) : ℝ × W))
      contDiffAt_fst (by fun_prop) le_rfl
  -- The terms `∇_X X_K` and `∇_X J'`.
  have hXs := cov.contMDiffAt_family_apply
    (X := fun q : 𝒬 ↦ ω.hamiltonianVectorField (K's q.1.1)) (hKs.comp ((p, L), κ p) (hpar _)) hXq
  have hXt := cov.contMDiffAt_family_apply
    (X := fun q : 𝒬 ↦ ω.hamiltonianVectorField (K' q.1.1)) (hKt.comp ((p, L), κ p) (hpar _)) hXq
  have hDJ := (cov.hom cov).contMDiffAt_family_apply (X := fun q : 𝒬 ↦ J' q.1.1)
    (hJ.comp ((p, L), κ p) (hpar _)) hXq
  have hJκ : ContMDiffAt 𝓘(ℝ, 𝒬) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun q : 𝒬 ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (κ q.1)
        (J' q.1.1 (κ q.1))) (p, L) :=
    (hJ.of_le le_self_add).comp (p, L) hgraph
  have hKtκ : ContMDiffAt 𝓘(ℝ, 𝒬) I.tangent n (fun q : 𝒬 ↦
      (⟨κ q.1, ω.hamiltonianVectorField (K' q.1.1) (κ q.1)⟩ : TangentBundle I M)) (p, L) :=
    (hKt.of_le le_self_add).comp (p, L) hgraph
  simp only [floerLinearizationAlong_def]
  exact ((hAs.sub_sectionAlong hXs).add_sectionAlong
    (hDJ.clm_bundle_apply (hvel.sub_sectionAlong hKtκ))).add_sectionAlong
    (hJκ.clm_bundle_apply (hAt.sub_sectionAlong hXt))

/-- **Regularity of the Floer linearization along a map.** Let `∇` be a `C^n` connection on `TM`,
`O ⊆ ℝ × W` an open set, and `p ↦ (κ p, X p)` of class `C^(n+1)` on `O` as a map into the tangent
bundle. Let `(t, y) ↦ J' t y` be `C^(n+1)` into the endomorphism bundle, and the Hamiltonian
vector fields `(t, y) ↦ X_{K's t}(y)` and `(t, y) ↦ X_{K' t}(y)` of `ω` be `C^(n+1)` into the
tangent bundle. Then `q ↦ (κ q.1, floerLinearizationAlong q)` is `C^n` on `O ×ˢ univ` as a map
into the tangent bundle. -/
theorem contMDiffOn_floerLinearizationAlong {O : Set (ℝ × W)} (hO : IsOpen O)
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (n + 1)
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2 (J' q.1 q.2)))
    (hKs : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (n + 1)
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (K's q.1) q.2⟩ : TangentBundle I M)))
    (hKt : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (n + 1)
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (K' q.1) q.2⟩ : TangentBundle I M)))
    (hX : ContMDiffOn 𝓘(ℝ, ℝ × W) I.tangent (n + 1) (fun p ↦ TotalSpace.mk' E (κ p) (X p)) O) :
    ContMDiffOn 𝓘(ℝ, (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) I.tangent n
      (fun q ↦ (⟨κ q.1, ω.floerLinearizationAlong cov J' K's K' κ X q⟩ : TangentBundle I M))
      (O ×ˢ Set.univ) := fun q hq ↦
  (ω.contMDiffAt_floerLinearizationAlong cov (hJ _) (hKs _) (hKt _)
    (hX.contMDiffAt (hO.mem_nhds hq.1)) q.2).contMDiffWithinAt

end Regularity

section FrameCoeff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (G : ∀ p, F →L[ℝ] TangentSpace I (κ p))

/-- **The coefficient in a frame read through a map, as a function of the point and the
derivative.** For a map `κ : ℝ × W → M`, a family `G p : F →L[ℝ] T_{κ p} M` of linear maps from a
finite-dimensional space and Floer data `J'`, `K's`, `K'` that depend on `t` only, the linear map
`F → F` at `(p, L)` that sends each vector `b i` of the basis `Module.finBasis ℝ F` to
`(G p).inverse` of `floerLinearizationAlong` at `(p, L)` for the field `p ↦ G p (b i)`. Read
through a differentiable map `w`, where `G` is invertible and differentiable, it is Tau Ceti's
coefficient `TauCeti.SmoothTwoForm.floerFrameCoeff` in the frame `z ↦ G (z.2, w z)`
(`floerFrameCoeff_eq_floerFrameCoeffAlong`). -/
noncomputable def floerFrameCoeffAlong (q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) : F →L[ℝ] F :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).constr ℝ fun i ↦
    (G q.1).inverse
      (ω.floerLinearizationAlong cov J' K's K' κ (fun p ↦ G p (Module.finBasis ℝ F i)) q))

theorem floerFrameCoeffAlong_def (q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) :
    ω.floerFrameCoeffAlong cov J' K's K' κ G q =
      LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).constr ℝ fun i ↦
        (G q.1).inverse
          (ω.floerLinearizationAlong cov J' K's K' κ (fun p ↦ G p (Module.finBasis ℝ F i)) q)) :=
  (rfl)

/-- The value of `floerFrameCoeffAlong` on a vector of the basis `Module.finBasis ℝ F`. -/
theorem floerFrameCoeffAlong_finBasis (q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W))
    (i : Fin (Module.finrank ℝ F)) :
    ω.floerFrameCoeffAlong cov J' K's K' κ G q (Module.finBasis ℝ F i) =
      (G q.1).inverse
        (ω.floerLinearizationAlong cov J' K's K' κ (fun p ↦ G p (Module.finBasis ℝ F i)) q) := by
  rw [floerFrameCoeffAlong_def, LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_basis]

/-- The value of `floerFrameCoeffAlong` on any vector, through its coordinates in the basis
`Module.finBasis ℝ F`. -/
theorem floerFrameCoeffAlong_apply (q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) (v : F) :
    ω.floerFrameCoeffAlong cov J' K's K' κ G q v =
      ∑ i, (Module.finBasis ℝ F).equivFun v i • (G q.1).inverse
        (ω.floerLinearizationAlong cov J' K's K' κ (fun p ↦ G p (Module.finBasis ℝ F i)) q) := by
  rw [floerFrameCoeffAlong_def, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.constr_apply_fintype]

/-- **The coefficient in a frame read through a map.** Let `w : ℝ × ℝ → W` be differentiable at
`z`, let `G (z.2, w z)` be invertible, and let each `p ↦ (κ p, G p a)` be differentiable at
`(z.2, w z)` as a map into the tangent bundle. Then Tau Ceti's zeroth-order coefficient at `z` of
the covariant linearization along `u z = κ (z.2, w z)`, in the frame `Φ z = G (z.2, w z)`, for the
data `J z = J' z.2`, `K_s z = K's z.2`, `K_t z = K' z.2`, is `floerFrameCoeffAlong` at the point
`(z.2, w z)` and the derivative of `w` at `z`. -/
theorem floerFrameCoeff_eq_floerFrameCoeffAlong {w : ℝ × ℝ → W} {z : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w z) (hGi : (G (z.2, w z)).IsInvertible)
    (hG : ∀ a, MDifferentiableAt 𝓘(ℝ, ℝ × W) I.tangent
      (fun p ↦ (⟨κ p, G p a⟩ : TangentBundle I M)) (z.2, w z)) :
    ω.floerFrameCoeff cov (fun z ↦ J' z.2) (fun z ↦ K's z.2) (fun z ↦ K' z.2)
        (fun z ↦ κ (z.2, w z)) (fun z ↦ G (z.2, w z)) z =
      ω.floerFrameCoeffAlong cov J' K's K' κ G ((z.2, w z), fderiv ℝ w z) := by
  refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ F).ext fun i ↦ hGi.injective ?_)
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, floerFrameCoeffAlong_finBasis,
    hGi.self_apply_inverse]
  exact (ω.apply_floerFrameCoeff_finBasis cov _ _ _ _ (Φ := fun z ↦ G (z.2, w z)) hGi i).trans
    (ω.floerLinearization_eq_floerLinearizationAlong cov J' K's K' κ _ hw (hG _))

/-- **The coefficient in a frame read through a map, on any vector.** Let `G q.1` be invertible,
and let each `p ↦ (κ p, G p a)` be differentiable at `q.1` as a map into the tangent bundle. Then
for every `v`, `G q.1` sends the value of `floerFrameCoeffAlong` at `q` on `v` to
`floerLinearizationAlong` at `q` for the field `p ↦ G p v`. -/
theorem apply_floerFrameCoeffAlong {q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W)} (hGi : (G q.1).IsInvertible)
    (hG : ∀ a, MDifferentiableAt 𝓘(ℝ, ℝ × W) I.tangent
      (fun p ↦ (⟨κ p, G p a⟩ : TangentBundle I M)) q.1) (v : F) :
    G q.1 (ω.floerFrameCoeffAlong cov J' K's K' κ G q v) =
      ω.floerLinearizationAlong cov J' K's K' κ (fun p ↦ G p v) q := by
  -- Read through the affine map `w` with `w (0, t) = y` and derivative `L`.
  obtain ⟨⟨t, y⟩, L⟩ := q
  let w : ℝ × ℝ → W := fun x ↦ y + L (x - (0, t))
  have hw : HasFDerivAt w L (0, t) := by
    exact ((L.hasFDerivAt.comp (0, t) ((hasFDerivAt_id (0, t)).sub_const (0, t))).const_add
      y).congr_fderiv (L.comp_id)
  have hwz : w (0, t) = y := by simp [w]
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × W) (fun z : ℝ × ℝ ↦ (z.2, w z)) (0, t) :=
    (differentiableAt_snd.prodMk hw.differentiableAt).mdifferentiableAt
  have hG' (a : F) : MDifferentiableAt 𝓘(ℝ, ℝ × W) I.tangent
      (fun p ↦ (⟨κ p, G p a⟩ : TangentBundle I M)) (((0, t) : ℝ × ℝ).2, w (0, t)) := by
    rw [hwz]; exact hG a
  have hGi' : (G (((0, t) : ℝ × ℝ).2, w (0, t))).IsInvertible := by rw [hwz]; exact hGi
  have h1 := ω.floerFrameCoeff_eq_floerFrameCoeffAlong cov J' K's K' κ G hw.differentiableAt
    hGi' hG'
  have h2 := ω.floerLinearization_eq_floerLinearizationAlong cov J' K's K' κ (fun p ↦ G p v)
    hw.differentiableAt (hG' v)
  have h3 := ω.apply_floerFrameCoeff_of_mdifferentiableAt cov (J := fun z ↦ J' z.2)
    (Ks := fun z ↦ K's z.2) (Kt := fun z ↦ K' z.2) (u := fun z ↦ κ (z.2, w z))
    (Φ := fun z ↦ G (z.2, w z)) hGi' (fun a ↦ (hG' a).comp (0, t) hg) v
  rw [h1, h2, hw.fderiv] at h3
  rwa [hwz] at h3

/-- **Translating the coefficient in a frame read through a map.** For the translates
`p ↦ κ (p + τ)` and `p ↦ G (p + τ)` and the data translated by `τ.1` in `t`,
`floerFrameCoeffAlong` at `(p, L)` is its value for `κ`, `G` and the data at `(p + τ, L)`. -/
theorem floerFrameCoeffAlong_comp_add_right (τ : ℝ × W) (q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) :
    ω.floerFrameCoeffAlong cov (fun t ↦ J' (t + τ.1)) (fun t ↦ K's (t + τ.1))
        (fun t ↦ K' (t + τ.1)) (fun p ↦ κ (p + τ)) (fun p ↦ G (p + τ)) q =
      ω.floerFrameCoeffAlong cov J' K's K' κ G (q.1 + τ, q.2) := by
  simp only [floerFrameCoeffAlong_def, fun i : Fin (Module.finrank ℝ F) ↦
    ω.floerLinearizationAlong_comp_add_right cov J' K's K' κ
      (fun p ↦ G p (Module.finBasis ℝ F i)) τ q]

variable {J' K's K' κ G} in
/-- **The coefficient in a periodic frame read through a map is periodic.** If the data `J'`,
`K's`, `K'` are invariant under translation by `τ.1` in `t`, and the map `κ` and the family `G`
under translation by `τ`, then so is `floerFrameCoeffAlong` in the point. With `τ = (1, 0)`, this
is the period one in `t`. -/
theorem floerFrameCoeffAlong_add_of_forall_eq {τ : ℝ × W} (hJ : ∀ t, J' (t + τ.1) = J' t)
    (hKs : ∀ t, K's (t + τ.1) = K's t) (hKt : ∀ t, K' (t + τ.1) = K' t)
    (hG : ∀ p a, (⟨κ (p + τ), G (p + τ) a⟩ : TangentBundle I M) = ⟨κ p, G p a⟩)
    (q : (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) :
    ω.floerFrameCoeffAlong cov J' K's K' κ G (q.1 + τ, q.2) =
      ω.floerFrameCoeffAlong cov J' K's K' κ G q := by
  have key : ∀ (κ' : ℝ × W → M) (G' : ∀ p, F →L[ℝ] TangentSpace I (κ' p)),
      (∀ p a, (⟨κ' p, G' p a⟩ : TangentBundle I M) = ⟨κ p, G p a⟩) →
        ω.floerFrameCoeffAlong cov J' K's K' κ' G' q =
          ω.floerFrameCoeffAlong cov J' K's K' κ G q := by
    intro κ' G' h
    obtain rfl : κ' = κ := funext fun p ↦ congrArg Bundle.TotalSpace.proj (h p 0)
    obtain rfl : G' = G := funext fun p ↦ ContinuousLinearMap.ext fun a ↦
      eq_of_heq (Bundle.TotalSpace.mk.inj (h p a)).2
    rfl
  rw [← floerFrameCoeffAlong_comp_add_right]
  simp only [hJ, hKs, hKt]
  exact key _ _ hG

variable [T2Space M] {n : WithTop ℕ∞} [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]
  {J' K's K' κ G}

/-- **Regularity of the coefficient in a frame read through a map, at a point.** Let `∇` be a
`C^n` connection on `TM`, let `G p` be invertible, and let each `q ↦ (κ q, G q a)` be `C^(n+1)`
at `p` as a map into the tangent bundle. Let `(t, y) ↦ J' t y` be `C^(n+1)` into the endomorphism
bundle, and `(t, y) ↦ X_{K's t}(y)` and `(t, y) ↦ X_{K' t}(y)` be `C^(n+1)` into the tangent
bundle, each at `(p.1, κ p)`. Then for every `L`, `floerFrameCoeffAlong` is `C^n` at `(p, L)` in
the operator norm. -/
theorem contDiffAt_floerFrameCoeffAlong {p : ℝ × W} (hGi : (G p).IsInvertible)
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (n + 1)
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2 (J' q.1 q.2)) (p.1, κ p))
    (hKs : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (n + 1)
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (K's q.1) q.2⟩ : TangentBundle I M))
      (p.1, κ p))
    (hKt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent (n + 1)
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (K' q.1) q.2⟩ : TangentBundle I M))
      (p.1, κ p))
    (hG : ∀ a, ContMDiffAt 𝓘(ℝ, ℝ × W) I.tangent (n + 1)
      (fun p ↦ TotalSpace.mk' E (κ p) (G p a)) p)
    (L : ℝ × ℝ →L[ℝ] W) :
    ContDiffAt ℝ n (ω.floerFrameCoeffAlong cov J' K's K' κ G) (p, L) := by
  have hfst : ContMDiffAt 𝓘(ℝ, (ℝ × W) × (ℝ × ℝ →L[ℝ] W)) 𝓘(ℝ, ℝ × W) n Prod.fst (p, L) :=
    contMDiffAt_iff_contDiffAt.2 contDiffAt_fst
  refine contMDiffAt_iff_contDiffAt.1 (TauCeti.contMDiffAt_clm_apply.2 fun v ↦
    contMDiffAt_iff_contDiffAt.2 ?_)
  simp only [floerFrameCoeffAlong_apply]
  refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.smul ?_
  exact Bundle.contDiffAt_inverse_apply_of_contMDiffAt (f := fun q : (ℝ × W) × _ ↦ κ q.1)
    (A := fun q ↦ G q.1) hGi (fun a ↦ ((hG a).of_le le_self_add).comp (p, L) hfst)
    (ω.contMDiffAt_floerLinearizationAlong cov hJ hKs hKt (hG _) L)

/-- **Regularity of the coefficient in a frame read through a map.** Let `∇` be a `C^n`
connection on `TM`, `O ⊆ ℝ × W` an open set on which every `G p` is invertible, and each
`p ↦ (κ p, G p a)` of class `C^(n+1)` on `O` as a map into the tangent bundle. Let
`(t, y) ↦ J' t y` be `C^(n+1)` into the endomorphism bundle, and `(t, y) ↦ X_{K's t}(y)` and
`(t, y) ↦ X_{K' t}(y)` be `C^(n+1)` into the tangent bundle. Then `floerFrameCoeffAlong` is `C^n`
on `O ×ˢ univ` in the operator norm. -/
theorem contDiffOn_floerFrameCoeffAlong {O : Set (ℝ × W)} (hO : IsOpen O)
    (hGi : ∀ p ∈ O, (G p).IsInvertible)
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (n + 1)
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2 (J' q.1 q.2)))
    (hKs : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (n + 1)
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (K's q.1) q.2⟩ : TangentBundle I M)))
    (hKt : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (n + 1)
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (K' q.1) q.2⟩ : TangentBundle I M)))
    (hG : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × W) I.tangent (n + 1)
      (fun p ↦ TotalSpace.mk' E (κ p) (G p a)) O) :
    ContDiffOn ℝ n (ω.floerFrameCoeffAlong cov J' K's K' κ G) (O ×ˢ Set.univ) := fun q hq ↦
  (ω.contDiffAt_floerFrameCoeffAlong cov (hGi _ hq.1) (hJ _) (hKs _) (hKt _)
    (fun a ↦ (hG a).contMDiffAt (hO.mem_nhds hq.1)) q.2).contDiffWithinAt

end FrameCoeff

end TauCeti.SmoothTwoForm

end
