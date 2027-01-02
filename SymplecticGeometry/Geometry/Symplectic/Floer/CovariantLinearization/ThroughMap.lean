/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Family
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The Floer linearization of a field read through a map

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

## Main results

* `TauCeti.SmoothTwoForm.floerLinearizationAlong`: the expression above, with its `_def` lemma.
* `TauCeti.SmoothTwoForm.floerLinearization_eq_floerLinearizationAlong`: `D_u ξ` at `z` is its
  value at `((z.2, w z), Dw_z)`.
* `TauCeti.SmoothTwoForm.contMDiffAt_floerLinearizationAlong`,
  `TauCeti.SmoothTwoForm.contMDiffOn_floerLinearizationAlong`: it is `C^n` in `(p, L)`.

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

end TauCeti.SmoothTwoForm

end
