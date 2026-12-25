/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Symplectic.Manifold.Moser
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import SymplecticGeometry.Geometry.Symplectic.Manifold.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.Family
import TauCeti.Geometry.Symplectic.Hamiltonian.CanonicalTransformation
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import SymplecticGeometry.Analysis.Asymptotics.IsInvertible
import TauCeti.Analysis.Calculus.FDeriv.Basic
import SymplecticGeometry.Topology.VectorBundle.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.TimeDependent

/-!
# The cut-off Moser field of a family of two-forms

Let `σ` be a smooth two-form and `β` a smooth one-form on `N × M`, with slices
`σ_t = ι_t^* σ` and `β_t = ι_t^* β` along `ι_t : x ↦ (t, x)`, and let `ρ : N × M → ℝ`.
`SymplecticGeometry.moserField σ β ρ` is the field `X_t = ρ(t, ·) (σ_t♭)⁻¹(-β_t)` on `M`,
depending on `t : N`, where `σ_t♭` is the flat map `v ↦ ι_v σ_t`. Where `σ_t` is nondegenerate it
is the field with `ι_{X_t} σ_t = -ρ(t, ·) β_t`.

For `N = ℝ`, suppose that `σ_t` is closed at a point `y`, that the time derivative of `σ` at
`(t, y)` is `dβ_t`, and that near `y` we have `ρ(t, ·) = 1` and `σ_t` nondegenerate. Then
Cartan's formula gives Moser's equation `∂_t σ_t + L_{X_t} σ_t = dβ_t - dβ_t = 0` at `y`, which
is the hypothesis of Tau Ceti's Moser principle along trajectories
(`TauCeti.mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_of_forall_mem_uIcc`).
The segment `σ_t = σ₀ + t (σ₁ - σ₀)` with a primitive `β` constant in time is the family
`TauCeti.SmoothForm.lineMapFamily σ₀ σ₁ contDiff_id` with `β` pulled back along `Prod.snd`.

If a diffeomorphism `g` of `M` preserves every slice `σ_t` and `β_t` and every function
`ρ(t, ·)`, then the field `X_t` is `g`-related to itself at every time: inverse flat maps are
natural under symplectic maps with invertible differential, and `g` is one from `g^* σ_t` to `σ_t`
(`TauCeti.SmoothTwoForm.IsSymplecticMap.mfderiv_inverse_flat_comp`).

For `N = ℝ` and a field that is jointly `C¹` on `ℝ × M`, combining `mfderiv_moserField` with
the naturality of time-dependent flows (`Diffeomorph.apply_timeDependentFlowOf`) shows that the
flow commutes with `g`, so invariant data give an equivariant isotopy
([GuilleminSternberg1990], Theorem 22.1; [McDuffSalamon2017], §3.2). This file does not state
that flow result: `IsCouplingForm.timeDependentFlowOf_prodIccMoserField_smul`
(`Coupling/Uniqueness.lean`) combines the two lemmas where it is needed.

## Main definitions and results

* `SymplecticGeometry.moserField`: the cut-off Moser field of a family of two-forms.
* `SymplecticGeometry.moserField_congr`: the field at time `t` depends only on the slices of
  `σ` and `β` at `t` and on `ρ (t, ·)`.
* `SymplecticGeometry.moserField_eq_smul_moserVectorField`, `SymplecticGeometry.moserField_one`:
  over `ℝ`, the field is `ρ` times Tau Ceti's `TauCeti.SmoothTwoForm.moserVectorField`, and is
  that field for the cutoff `1`.
* `SymplecticGeometry.interior_moserField`, `SymplecticGeometry.interior_moserField_eq`:
  the identity `ι_{X_t} σ_t = -ρ(t, ·) β_t`, and `SymplecticGeometry.bilinFormAt_moserField`:
  its form `σ_t (X_t(x), v) = -ρ(t, x) β_t(x)(v)` at one point; and
  `SymplecticGeometry.bilinFormAt_mextDeriv_mpullback_moserField_neg`: for `σ = d Λ`, the
  one-form `-β` and cut-off `1`, the field pairs with `d Λ_t` as `β_t`, and
  `SymplecticGeometry.mpullback_apply_moserField_neg_self`: hence `β_t` vanishes on it, and
  `SymplecticGeometry.moserField_neg_apply_of_val_eq_interior`: it is `Y` where `β_t = ι_Y d Λ_t`.
* `SymplecticGeometry.hasFDerivAt_mpullbackWithin_moserField`: where the slice `β_t` vanishes
  to first order and `σ_t` is nondegenerate, the coordinate expression of the field in the chart
  at that point has zero derivative there.
* `SymplecticGeometry.mfderiv_moserField`: a diffeomorphism preserving the slices of `σ` and `β`
  and the cutoff carries the Moser field to itself.
* `SymplecticGeometry.exists_isCompact_moserField_eq_zero`: for a cutoff with compact support,
  the field vanishes at every time outside one compact subset of `M`.
* `SymplecticGeometry.isCompleteVectorField_timeDependentSuspensionField_moserField`: for a cutoff
  with compact support, the suspension of a jointly `C¹` field is complete.
* `SymplecticGeometry.contMDiffAt_moserField`, `SymplecticGeometry.contMDiff_moserField`: the
  field is jointly smooth on `N × M` where `ρ` is smooth and `σ_t` is nondegenerate at every
  point `(t, x)` of the support of `ρ`.
* `SymplecticGeometry.contMDiff_moserField_lineMapFamily`: for the segment `s ↦ W + s • D`, the
  field is jointly smooth where `ρ` is smooth and `W + s • D` is nondegenerate on the support
  of `ρ`.
* `SymplecticGeometry.contMDiff_moserField_param`: for forms on `(P × ℝ) × N`, the fields over
  a parameter `p` and a time `s` are jointly smooth in `(p, s, x)`.
* `SymplecticGeometry.exists_contMDiff_diffeomorph_eq_timeDependentFlowOf_moserField`: when
  their suspensions are complete, their time-one maps are diffeomorphisms of `N` that depend
  smoothly on the parameter.
* `SymplecticGeometry.moserField_rate_eq_zero`: Moser's equation at a point `y` near which
  `ρ(t, ·) = 1` and `σ_t` is nondegenerate, where `σ_t` is closed and `∂_t σ_t = dβ_t`.
* `TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_moserField_lineMapFamily_apply_of_contDiff`:
  Moser's argument at one point along a segment run with a smooth clock `c`, with the primitives
  `c'(s) γ`.
* `TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_moserField_lineMapFamily_apply`: its case
  `c = id`, with a primitive constant in the Moser time.

The definition and the proofs adapt Tau Ceti's private `moserField`, `moserField_eq_zero`,
`interior_moserField`, `interior_moserField_eq`, `contMDiff_moserField`, `moserRate_eq_zero` and
`hasFDerivAt_mpullbackWithin_moserField`
(`TauCeti/Geometry/Symplectic/Manifold/RelativeMoser.lean`) from the segment
reparametrized by `Real.smoothTransition`, a fixed primitive and a cutoff on `M` to a general
family, a primitive depending on the parameter and a cutoff on `N × M`. The proof of joint
smoothness follows Tau Ceti's
`TauCeti.SmoothTwoForm.contMDiff_interiorEquiv_symm_mpullback_prodMk`. The proof of
`TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_moserField_lineMapFamily_apply_of_contDiff`
adapts the trajectory argument of Tau Ceti's
`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub`
(`TauCeti/Geometry/Symplectic/Manifold/RelativeMoser.lean`) from a segment reparametrized by
`Real.smoothTransition` and a cutoff on `N` to a segment run with any smooth clock and a cutoff on
`ℝ × N`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.2.
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*][CannasdaSilva2001Lectures], Lectures 6–7.
* [V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*][GuilleminSternberg1990],
  Theorem 22.1.
* J. Moser, *On the volume elements on a manifold*, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
-/

public section

noncomputable section

open Bundle Set Filter TauCeti
open scoped Manifold Topology ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  {σ : SmoothForm (J.prod I) (N × M) ℝ 2} {β : SmoothForm (J.prod I) (N × M) ℝ 1}
  {ρ : N × M → ℝ}

/-- The **cut-off Moser field** of a family of two-forms, given as a two-form `σ` on `N × M`,
and of a family of one-forms, given as a one-form `β` on `N × M`, cut off by `ρ : N × M → ℝ`:
`X_t(x) = ρ(t, x) (σ_t♭)⁻¹(-β_t)(x)`, where `σ_t` and `β_t` are the slices of `σ` and `β` at
`t : N` and `σ_t♭` is the flat map of `σ_t` at `x`. Where the flat map is not invertible,
`ContinuousLinearMap.inverse` gives `0`. -/
def moserField (σ : SmoothForm (J.prod I) (N × M) ℝ 2) (β : SmoothForm (J.prod I) (N × M) ℝ 1)
    (ρ : N × M → ℝ) (t : N) (x : M) : TangentSpace I x :=
  ρ (t, x) • (SmoothTwoForm.flat
    (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) x).inverse
      (-SmoothForm.degreeOneEquiv
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β) x)

theorem moserField_def (σ : SmoothForm (J.prod I) (N × M) ℝ 2)
    (β : SmoothForm (J.prod I) (N × M) ℝ 1) (ρ : N × M → ℝ) (t : N) (x : M) :
    moserField σ β ρ t x =
      ρ (t, x) • (SmoothTwoForm.flat
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) x).inverse
          (-SmoothForm.degreeOneEquiv
            (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β) x) :=
  (rfl)

/-- Over the parameter manifold `ℝ`, the cut-off Moser field is the cutoff times Tau Ceti's Moser
vector field `TauCeti.SmoothTwoForm.moserVectorField` of the same families. -/
theorem moserField_eq_smul_moserVectorField (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (ρ : ℝ × M → ℝ) (t : ℝ) (x : M) :
    moserField σ β ρ t x = ρ (t, x) • SmoothTwoForm.moserVectorField σ β t x := by
  rw [moserField_def, SmoothTwoForm.moserVectorField_def]

/-- Over the parameter manifold `ℝ` and with the constant cutoff `1`, the Moser field is Tau
Ceti's Moser vector field `TauCeti.SmoothTwoForm.moserVectorField`. -/
theorem moserField_one (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) :
    moserField σ β (fun _ ↦ 1) = SmoothTwoForm.moserVectorField σ β := by
  funext t x
  rw [moserField_eq_smul_moserVectorField, one_smul]

/-- The Moser field at time `t` depends only on the slices of `σ` and `β` at `t` and on
`ρ (t, ·)`: families over two parameter manifolds `N` and `N'` whose slices at `t` and `t'`
agree, with cutoffs that agree there, have the same Moser fields at `t` and `t'`. -/
theorem moserField_congr {EN' HN' N' : Type*} [NormedAddCommGroup EN'] [NormedSpace ℝ EN']
    [TopologicalSpace HN'] {J' : ModelWithCorners ℝ EN' HN'} [TopologicalSpace N']
    [ChartedSpace HN' N'] [IsManifold J' ∞ N']
    {σ' : SmoothForm (J'.prod I) (N' × M) ℝ 2} {β' : SmoothForm (J'.prod I) (N' × M) ℝ 1}
    {ρ' : N' × M → ℝ} {t : N} {t' : N'}
    (hσ : SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ =
      SmoothForm.mpullback (Prod.mk t') (contMDiff_const.prodMk contMDiff_id) σ')
    (hβ : SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β =
      SmoothForm.mpullback (Prod.mk t') (contMDiff_const.prodMk contMDiff_id) β')
    (hρ : ∀ x, ρ (t, x) = ρ' (t', x)) :
    moserField σ β ρ t = moserField σ' β' ρ' t' := by
  funext x
  rw [moserField_def, moserField_def, hσ, hβ, hρ]

/-- The Moser field vanishes where the slice of the one-form `β` does. -/
theorem moserField_eq_zero_of_apply_eq_zero {t : N} {x : M}
    (hx : (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val x = 0) :
    moserField σ β ρ t x = 0 := by
  have h : SmoothForm.degreeOneEquiv
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β) x = 0 :=
    SmoothForm.degreeOneEquiv_apply_eq_zero_iff.2 hx
  rw [moserField_def, h, neg_zero, map_zero, smul_zero]

/-- The Moser field vanishes outside the support of the cutoff `ρ`. -/
theorem moserField_eq_zero_of_notMem_tsupport {t : N} {x : M} (h : (t, x) ∉ tsupport ρ) :
    moserField σ β ρ t x = 0 := by
  rw [moserField_def, image_eq_zero_of_notMem_tsupport h, zero_smul]

/-- When the cutoff `ρ` has compact support, the cut-off Moser field vanishes, at every time,
outside a compact subset of `M`: the projection of the support of `ρ`. -/
theorem exists_isCompact_moserField_eq_zero (hρ : HasCompactSupport ρ) :
    ∃ K : Set M, IsCompact K ∧ ∀ t, ∀ x ∉ K, moserField σ β ρ t x = 0 :=
  ⟨Prod.snd '' tsupport ρ, hρ.isCompact.image continuous_snd, fun _ _ hx ↦
    moserField_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨_, h, rfl⟩⟩

/-- **The suspension of the cut-off Moser field is complete** when the cutoff has compact support
and the field is jointly `C¹`: the field then vanishes, at every time, outside a fixed compact
set, so its time-dependent flow is defined between any two times. -/
theorem isCompleteVectorField_timeDependentSuspensionField_moserField [CompleteSpace E]
    [T2Space M] [BoundarylessManifold I M] {σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2}
    {β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1} {ρ : ℝ × M → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, moserField σ β ρ p.1 p.2⟩ : TangentBundle I M)))
    (hρ : HasCompactSupport ρ) :
    IsCompleteVectorField (timeDependentSuspensionField (moserField σ β ρ)) := by
  obtain ⟨K, hK, hXK⟩ := exists_isCompact_moserField_eq_zero (J := 𝓘(ℝ, ℝ)) (σ := σ) (β := β) hρ
  exact isCompleteVectorField_timeDependentSuspensionField hX hK hXK

/-- Where the flat map of the slice `σ_t` at `x` is invertible, the Moser field satisfies
`ι_{X_t} σ_t = -ρ(t, x) β_t` at `x`. -/
theorem interior_moserField (σ : SmoothForm (J.prod I) (N × M) ℝ 2)
    (β : SmoothForm (J.prod I) (N × M) ℝ 1) (ρ : N × M → ℝ) {t : N} {x : M}
    (hx : (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) x).IsInvertible) :
    RoughForm.interior (moserField σ β ρ t)
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val x =
      -ρ (t, x) •
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val x := by
  rw [SmoothTwoForm.interior_apply_eq_ofSubsingleton_flat, moserField_def, map_smul,
    hx.self_apply_inverse]
  ext w
  simp

/-- **The Moser field pairs with the slice of `σ` as `-ρ β`.** Where the flat map of the slice
`σ_t` at `x` is invertible, `σ_t (X_t(x), v) = -ρ(t, x) β_t(x)(v)` for every tangent vector
`v` at `x`. -/
theorem bilinFormAt_moserField (σ : SmoothForm (J.prod I) (N × M) ℝ 2)
    (β : SmoothForm (J.prod I) (N × M) ℝ 1) (ρ : N × M → ℝ) {t : N} {x : M}
    (hx : (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) x).IsInvertible)
    (v : TangentSpace I x) :
    (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).bilinFormAt x
        (moserField σ β ρ t x) v =
      -ρ (t, x) *
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val x ![v] := by
  rw [moserField_def, map_smul, LinearMap.smul_apply, SmoothForm.bilinFormAt_apply,
    SmoothTwoForm.eval₂_flat_inverse_apply hx]
  simp

/-- **The Moser field of an exterior derivative is dual to the slice of `β`.** For one-forms `Λ`
and `β` on `N × M`, where the flat map of `d Λ_t`, the exterior derivative of the slice of `Λ`
at `t`, is invertible at `x`, the Moser field of `d Λ` with `-β` and cut-off `1` satisfies
`d Λ_t (X_t(x), v) = β_t(x)(v)` for every tangent vector `v` at `x`. -/
theorem bilinFormAt_mextDeriv_mpullback_moserField_neg (Λ β : SmoothForm (J.prod I) (N × M) ℝ 1)
    {t : N} {x : M} (hx : (SmoothTwoForm.flat (mextDerivₗ I 1
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (v : TangentSpace I x) :
    (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        Λ)).bilinFormAt x (moserField (mextDerivₗ _ 1 Λ) (-β) 1 t x) v =
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val x ![v] := by
  rw [SmoothForm.mextDerivₗ_mpullback] at hx ⊢
  rw [bilinFormAt_moserField _ _ _ hx]
  simp

/-- **The slice of `β` vanishes on the Moser field.** Where the flat map of `d Λ_t` at `x` is
invertible, the slice `β_t` at `x` vanishes on the Moser field of `d Λ` with `-β` and cut-off
`1`, as `β_t(x)(X_t(x)) = d Λ_t (X_t(x), X_t(x))` and `d Λ_t` is alternating. -/
theorem mpullback_apply_moserField_neg_self (Λ β : SmoothForm (J.prod I) (N × M) ℝ 1)
    {t : N} {x : M} (hx : (SmoothTwoForm.flat (mextDerivₗ I 1
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible) :
    (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val x
      ![moserField (mextDerivₗ _ 1 Λ) (-β) 1 t x] = 0 := by
  rw [← bilinFormAt_mextDeriv_mpullback_moserField_neg Λ β hx]
  exact (SmoothForm.isAlt_bilinFormAt _ x).self_eq_zero _

/-- **The Moser field of an exterior derivative, from its dual vector field.** For one-forms `Λ`
and `β` on `N × M`, where the flat map of `d Λ_t` is invertible at `x` and `β_t = ι_Y d Λ_t` at
`x` for a vector field `Y`, the Moser field of `d Λ` with `-β` and cut-off `1` is `Y x` at `x`. -/
theorem moserField_neg_apply_of_val_eq_interior (Λ β : SmoothForm (J.prod I) (N × M) ℝ 1)
    {t : N} {x : M} {Y : (x : M) → TangentSpace I x}
    (hx : (SmoothTwoForm.flat (mextDerivₗ I 1
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (hY : (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val x =
      RoughForm.interior Y (mextDerivₗ I 1
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Λ)).val x) :
    moserField (mextDerivₗ _ 1 Λ) (-β) 1 t x = Y x := by
  refine hx.injective (ContinuousLinearMap.ext fun v ↦ ?_)
  have h := bilinFormAt_mextDeriv_mpullback_moserField_neg Λ β hx v
  rw [SmoothForm.bilinFormAt_apply] at h
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, h, hY,
    SmoothTwoForm.interior_apply_eq_ofSubsingleton_flat]
  simp

/-- When the flat map of the slice `σ_t` at `x` is invertible at every point `(t, x)` of the
support of `ρ`, the Moser field satisfies `ι_{X_t} σ_t = -ρ(t, ·) β_t` everywhere: off the
support of `ρ` both sides vanish. -/
theorem interior_moserField_eq
    (hinv : ∀ p ∈ tsupport ρ, (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) σ)
        p.2).IsInvertible) (t : N) :
    RoughForm.interior (moserField σ β ρ t)
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val =
      fun y ↦ -ρ (t, y) •
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val y := by
  funext y
  by_cases hy : (t, y) ∈ tsupport ρ
  · exact interior_moserField σ β ρ (hinv _ hy)
  · rw [SmoothTwoForm.interior_apply_eq_ofSubsingleton_flat,
      moserField_eq_zero_of_notMem_tsupport hy, map_zero, image_eq_zero_of_notMem_tsupport hy,
      neg_zero, zero_smul]
    ext v
    simp

/-- **The Moser field inherits a zero first jet from the one-form.** Let `t : N` and `x : M` be
such that the flat map of the slice `σ_t` at `x` is invertible, the cutoff `ρ(t, ·)` is
continuous at `x`, and the slice `β_t` vanishes at `x` and its coordinate expression in the chart
at `x` has zero derivative at the chart point of `x`. Then the coordinate expression of the Moser
field `X_t` in the chart at `x` also has zero derivative there.

In the chart, `ι_{X_t} σ_t = -ρ(t, ·) β_t` expresses the coordinate field near the chart point as
the image of the coordinate expression of `β_t` under the inverse flat maps of `σ_t`, which stay
bounded there; so the coordinate field is `O(β_t) = o(z - z₀)`. -/
theorem hasFDerivAt_mpullbackWithin_moserField [CompleteSpace E] [I.Boundaryless] {t : N} {x : M}
    (hρ : ContinuousAt (fun y ↦ ρ (t, y)) x)
    (hx : (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) x).IsInvertible)
    (hβx : (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val x = 0)
    (hβ : HasFDerivAt (RoughForm.inChartAt
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val x)
        (0 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) (extChartAt I x x)) :
    HasFDerivAt (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
      (moserField σ β ρ t) (range I)) (0 : E →L[ℝ] E) (extChartAt I x x) := by
  set z₀ := extChartAt I x x
  set σt := SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ
  set βt := SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β
  set V : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
    (moserField σ β ρ t) (range I)
  -- The flat maps of the coordinate expression of the slice `σ_t`, and the coefficient `-ρ`.
  set F : E → E →L[ℝ] E →L[ℝ] ℝ := fun z ↦ ContinuousAlternatingMap.flatL ℝ E ℝ
    (RoughForm.inChartAt σt.val x z)
  set κ : E → ℝ := fun z ↦ -ρ (t, (extChartAt I x).symm z)
  have hFc : ContinuousAt F z₀ := by
    have h := (σt.isSmoothForm.contDiffWithinAt_inChartAt_self x).continuousWithinAt
    rw [I.range_eq_univ, continuousWithinAt_univ] at h
    exact (ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.continuousAt.comp h
  have hF₀ : (F z₀).IsInvertible := by
    simp only [F, z₀, RoughForm.inChartAt_extChartAt_self, ← SmoothTwoForm.flat_def]
    exact hx
  have hκc : ContinuousAt κ z₀ :=
    (hρ.comp_of_eq (continuousAt_extChartAt_symm x) (extChartAt_to_inv x)).neg
  -- Near `x` the flat maps of `σ_t` stay invertible.
  have hinv : ∀ᶠ z in 𝓝 z₀, (SmoothTwoForm.flat σt ((extChartAt I x).symm z)).IsInvertible := by
    have hO := (SmoothTwoForm.isOpen_setOfPred_isInvertible_flat_mpullback_prodMk σ).preimage
      (Continuous.prodMk_right t)
    have h : ∀ᶠ y in 𝓝 x, (SmoothTwoForm.flat σt y).IsInvertible := hO.mem_nhds hx
    rw [← extChartAt_to_inv (I := I) x] at h
    exact (continuousAt_extChartAt_symm x).eventually h
  -- In the chart, `σ'_t♭(z) (X'_t(z)) = -ρ β'_t(z)`.
  have hkey : ∀ᶠ z in 𝓝 z₀, ‖F z (V z)‖ = ‖κ z‖ * ‖RoughForm.inChartAt βt.val x z‖ := by
    filter_upwards [extChartAt_target_mem_nhds x, hinv] with z hz hzinv
    have h := RoughForm.inChartAt_interior (moserField σ β ρ t) σt.val hz
    have h' : (RoughForm.interior (moserField σ β ρ t) σt.val).inChartAt x z =
        κ z • RoughForm.inChartAt βt.val x z := by
      ext v
      rw [smul_apply, RoughForm.inChartAt_apply,
        RoughForm.inChartAt_apply, interior_moserField σ β ρ hzinv,
        smul_apply]
    rw [h'] at h
    refine (ContinuousAlternatingMap.norm_ofSubsingleton (ι := Fin 1) 0 _).symm.trans ?_
    exact (congrArg norm (ContinuousAlternatingMap.ofSubsingleton_flatL_apply _ _)).trans
      ((congrArg norm h.symm).trans (norm_smul _ _))
  -- The inverses of `σ'_t♭(z)` are bounded near `z₀`, so `X'_t = O(β'_t)`.
  have hbig : V =O[𝓝 z₀] RoughForm.inChartAt βt.val x :=
    (Asymptotics.isBigO_apply_of_continuousAt_of_isInvertible hFc hF₀ V).trans
      (Asymptotics.IsBigO.of_bound (‖κ z₀‖ + 1) (by
        filter_upwards [hkey, hκc.norm.eventually_le_const (lt_add_one ‖κ z₀‖)] with z hzk hzκ
        rw [hzk]
        exact mul_le_mul_of_nonneg_right hzκ (norm_nonneg _)))
  -- The one-form vanishes to first order at `z₀`, hence so does `X'_t`.
  exact hbig.hasFDerivAt_zero hβ ((RoughForm.inChartAt_extChartAt_self _ x).trans hβx)

/-- **The Moser field of invariant data is invariant.** If a diffeomorphism `g` of `M` preserves
the slice `σ_t` of the two-form `σ`, the slice `β_t` of the one-form `β` and the cutoff
`ρ(t, ·)`, then its differential carries the cut-off Moser field `X_t` at `x` to `X_t` at
`g x`. -/
theorem mfderiv_moserField (g : M ≃ₘ⟮I, I⟯ M) {t : N}
    (hσ : SmoothForm.mpullback g g.contMDiff
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) =
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ)
    (hβ : SmoothForm.mpullback g g.contMDiff
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β) =
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β)
    (hρ : ∀ x, ρ (t, g x) = ρ (t, x)) (x : M) :
    mfderiv I I g x (moserField σ β ρ t x) = moserField σ β ρ t (g x) := by
  set σt := SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ
  set βt := SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β
  -- The covector `-β_t` at `x` is the one at `g x` composed with the differential of `g`.
  have hc : -SmoothForm.degreeOneEquiv βt x =
      (-SmoothForm.degreeOneEquiv βt (g x)) ∘L mfderiv I I g x := by
    ext v
    conv_lhs => rw [← hβ]
    rw [neg_apply, ContinuousLinearMap.comp_apply, neg_apply,
      SmoothForm.degreeOneEquiv_mpullback_apply]
  have key : mfderiv I I g x ((SmoothTwoForm.flat σt x).inverse (-SmoothForm.degreeOneEquiv βt x)) =
      (SmoothTwoForm.flat σt (g x)).inverse (-SmoothForm.degreeOneEquiv βt (g x)) := by
    conv_lhs => rw [← hσ]
    rw [hc, (SmoothTwoForm.isSymplecticMap_mpullback σt g.contMDiff).mfderiv_inverse_flat_comp
      (g.isInvertible_mfderiv (by simp))]
  rw [moserField_def, moserField_def, map_smul, hρ]
  exact congrArg _ key

variable [FiniteDimensional ℝ E]

/-- The cut-off Moser field `(t, x) ↦ X_t(x)` is smooth at `p₀ = (t₀, x₀)` when `ρ` is smooth at
`p₀` and, if `p₀` lies in the support of `ρ`, the flat map of the slice `σ_{t₀}` at `x₀` is
invertible. -/
theorem contMDiffAt_moserField (σ : SmoothForm (J.prod I) (N × M) ℝ 2)
    (β : SmoothForm (J.prod I) (N × M) ℝ 1) {p₀ : N × M}
    (hρ : ContMDiffAt (J.prod I) 𝓘(ℝ) ∞ ρ p₀)
    (hinv : p₀ ∈ tsupport ρ → (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk p₀.1) (contMDiff_const.prodMk contMDiff_id) σ)
        p₀.2).IsInvertible) :
    ContMDiffAt (J.prod I) I.tangent ∞
      (fun p : N × M ↦ (⟨p.2, moserField σ β ρ p.1 p.2⟩ : TangentBundle I M)) p₀ := by
  by_cases hp₀ : p₀ ∈ tsupport ρ
  · -- The slices of `σ` and of `-β` are smooth sections along `Prod.snd`.
    have hσ := SmoothForm.contMDiff_mpullback_prodMk σ p₀
    have hβ := (SmoothForm.contMDiffAt_sectionAlong_degreeOneEquiv_iff (b := Prod.snd)
      (α := fun q : N × M ↦
        SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) (-β))).2
      (SmoothForm.contMDiff_mpullback_prodMk (-β) p₀)
    simp only [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply] at hβ
    exact hρ.smul_totalSpace
      (SmoothTwoForm.contMDiffAt_sectionAlong_flat_inverse_apply hσ (hinv hp₀) hβ)
  · -- Away from the support of `ρ` the field vanishes identically.
    refine ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd).contMDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp₀] with p hp
    rw [Function.comp_apply, moserField_def, hp, Pi.zero_apply, zero_smul, zeroSection_def]

/-- The cut-off Moser field `(t, x) ↦ X_t(x)` is jointly smooth on `N × M` when `ρ` is smooth and
the flat map of the slice `σ_t` at `x` is invertible at every point `(t, x)` of the support of
`ρ`. -/
theorem contMDiff_moserField (σ : SmoothForm (J.prod I) (N × M) ℝ 2)
    (β : SmoothForm (J.prod I) (N × M) ℝ 1)
    (hρ : ContMDiff (J.prod I) 𝓘(ℝ) ∞ ρ)
    (hinv : ∀ p ∈ tsupport ρ, (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) σ)
        p.2).IsInvertible) :
    ContMDiff (J.prod I) I.tangent ∞
      (fun p : N × M ↦ (⟨p.2, moserField σ β ρ p.1 p.2⟩ : TangentBundle I M)) :=
  fun p ↦ contMDiffAt_moserField σ β (hρ p) (hinv p)

/-- The cut-off Moser field of the segment `s ↦ W + s • D` of two-forms on `M`
(`TauCeti.SmoothForm.lineMapFamily W (W + D) contDiff_id`) is jointly smooth on `ℝ × M` when `ρ`
is smooth and `W + s • D` is nondegenerate at `x` for every point `(s, x)` of the support of
`ρ`. -/
theorem contMDiff_moserField_lineMapFamily (W D : SmoothForm I M ℝ 2)
    (β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) {ρ : ℝ × M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ ρ)
    (hnd : ∀ p ∈ tsupport ρ, ((W + p.1 • D).bilinFormAt p.2).Nondegenerate) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞ (fun p : ℝ × M ↦ (⟨p.2, moserField
      (SmoothForm.lineMapFamily W (W + D) (contDiff_id (E := ℝ))) β ρ p.1 p.2⟩ :
        TangentBundle I M)) :=
  contMDiff_moserField _ _ hρ fun p hp ↦ by
    rw [SmoothForm.mpullback_prodMk_lineMapFamily, add_sub_cancel_left, id]
    exact SmoothTwoForm.isInvertible_flat_iff.mpr (hnd p hp)

/-- **Moser's equation for the cut-off Moser field.** Let `σ` and `β` be forms on `ℝ × M`. At a
point `y` where the slice `σ_t` is closed and the slice of the time derivative `∂_t σ` is `dβ_t`,
if `ρ (t, z) = 1` and the flat map of `σ_t` at `z` is invertible at every point `z` near `y`,
then the rate `∂_t σ_t + L_{X_t} σ_t` of `σ` along the cut-off Moser field vanishes at `y`:
Cartan's formula gives `L_{X_t} σ_t = d (ι_{X_t} σ_t) = -dβ_t` at `y`. -/
theorem moserField_rate_eq_zero {σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2}
    {β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1} {ρ : ℝ × M → ℝ} {t : ℝ} {y : M}
    (hσ : mextDeriv
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val y = 0)
    (hρ : ∀ᶠ z in 𝓝 y, ρ (t, z) = 1 ∧ (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ)
        z).IsInvertible)
    (hβ : (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        σ.timeDeriv).val y =
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val
        y) :
    (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) +
      mlieDerivForm (moserField σ β ρ t) (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) σ.val))
        y = 0 := by
  -- The cutoff `(s, z) ↦ ρ (t, z)` gives the same field at time `t` and is constant near
  -- `(t, y)`, so smoothness of the field at `y` needs `hρ` only on the slice at `t`.
  have hXt : MDifferentiableAt I I.tangent
      (fun z ↦ (⟨z, moserField σ β ρ t z⟩ : TangentBundle I M)) y :=
    have hρ' : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M ↦ ρ (t, p.2)) (t, y) :=
      contMDiffAt_const.congr_of_eventuallyEq
        ((continuous_snd.continuousAt.eventually hρ).mono fun _ hp ↦ hp.1)
    ((contMDiffAt_moserField σ β hρ' fun _ ↦ hρ.self_of_nhds.2).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  -- Near `y` the contraction `ι_{X_t} σ_t` is `-β_t`, whose exterior derivative at `y` is
  -- `-(∂_t σ)_t`.
  have hL : mlieDerivForm (moserField σ β ρ t)
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val y =
      -(SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        σ.timeDeriv).val y := by
    rw [mlieDerivForm_eq_mextDeriv_interior_apply (SmoothForm.mdifferentiableAt _ y) hXt hσ]
    have hev : ∀ᶠ z in 𝓝 y, RoughForm.interior (moserField σ β ρ t)
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val z =
        ((-1 : ℝ) •
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β).val) z := by
      filter_upwards [hρ] with z hz
      rw [interior_moserField σ β ρ hz.2, hz.1, Pi.smul_apply]
    rw [mextDeriv_congr_of_eventuallyEq hev, mextDeriv_smul, Pi.smul_apply, ← hβ, neg_one_smul]
  have hs : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (Prod.mk t : M → ℝ × M) :=
    contMDiff_const.prodMk contMDiff_id
  rw [Pi.add_apply, ← SmoothForm.coe_timeDeriv, ← SmoothForm.coe_mpullback _ hs,
    ← SmoothForm.coe_mpullback _ hs, hL, add_neg_cancel]

end SymplecticGeometry

namespace SymplecticGeometry

section TimeOne

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  {Ω : SmoothForm ((IP.prod 𝓘(ℝ, ℝ)).prod I) ((P × ℝ) × N) ℝ 2}
  {B : SmoothForm ((IP.prod 𝓘(ℝ, ℝ)).prod I) ((P × ℝ) × N) ℝ 1} {ρ : (P × ℝ) × N → ℝ}

/-- For families `Ω` and `B` of forms on `N` over the points `(p, s)` of `P × ℝ` and a smooth
cutoff `ρ` such that the slice `Ω_{p,s}` is nondegenerate at `x` at every point `((p, s), x)` of
the support of `ρ`, the cut-off Moser fields `X_{p,s} = moserField Ω B ρ (p, s)` are jointly
smooth in `(p, s, x)`. -/
theorem contMDiff_moserField_param (hρ : ContMDiff ((IP.prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ) ∞ ρ)
    (hinv : ∀ q ∈ tsupport ρ, (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) Ω)
        q.2).IsInvertible) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ).prod I)) I.tangent ∞
      (fun q : P × ℝ × N ↦ (⟨q.2.2, moserField Ω B ρ (q.1, q.2.1) q.2.2⟩ : TangentBundle I N)) :=
  (contMDiff_moserField Ω B hρ hinv).comp
    ((contMDiff_fst.prodMk contMDiff_snd.fst).prodMk contMDiff_snd.snd)

/-- **The time-one maps of a family of Moser fields over a parameter.** Let the model
space of the boundaryless Hausdorff manifold `N` be finite-dimensional, and that of the
boundaryless Hausdorff manifold `P` complete. For families `Ω` and `B` of forms on `N` over
the points `(p, s)` of `P × ℝ` and a smooth cutoff `ρ` such that the slice `Ω_{p,s}` is
nondegenerate at `x` at every point `((p, s), x)` of the support of `ρ`, if the suspension of
every field `s ↦ moserField Ω B ρ (p, s)` is complete, then the time-one maps of these fields,
from time `0`, are diffeomorphisms `χ_p` of `N` and `(p, x) ↦ χ_p x` is smooth. -/
theorem exists_contMDiff_diffeomorph_eq_timeDependentFlowOf_moserField [I.Boundaryless]
    [T2Space N] [CompleteSpace EP] [T2Space P] [BoundarylessManifold IP P]
    (hρ : ContMDiff ((IP.prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ) ∞ ρ)
    (hinv : ∀ q ∈ tsupport ρ, (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) Ω)
        q.2).IsInvertible)
    (hc : ∀ p, IsCompleteVectorField
      (timeDependentSuspensionField fun s ↦ moserField Ω B ρ (p, s))) :
    ∃ χ : P → N ≃ₘ⟮I, I⟯ N, ContMDiff (IP.prod I) I ∞ (fun q : P × N ↦ χ q.1 q.2) ∧
      ∀ p x, χ p x = timeDependentFlowOf (fun s ↦ moserField Ω B ρ (p, s)) 0 1 x := by
  have hY := contMDiff_moserField_param (B := B) hρ hinv
  exact ⟨fun p ↦ timeDependentFlowDiffeomorph (hc p) le_top
      (hY.comp (contMDiff_const.prodMk contMDiff_id)) 0 1,
    (contMDiff_timeDependentFlowDiffeomorph_param le_top hY hc 0).comp
      (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)),
    fun _ _ ↦ timeDependentFlowDiffeomorph_apply ..⟩

end TimeOne

end SymplecticGeometry

namespace TauCeti.SmoothTwoForm

open SymplecticGeometry

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- **Moser's argument along a reparametrized segment, at one point.** Let `ω₀` be a closed
two-form and `α` a two-form on `N` with `α - ω₀ = dγ`, and let `c : ℝ → ℝ` be smooth with
`c 0 = 0` and `c 1 = 1`. Let `X` be the Moser field of the family `ω₀ + c(s) (α - ω₀)` with the
primitives `c'(s) γ`, cut off by `ρ`, and suppose it is jointly `C²` with complete suspension. If,
for every `s ∈ [0, 1]`, the point reached at time `s` by the trajectory of `x` from time `0` has a
neighbourhood on which `ρ (s, ·) = 1` and the flat map of `ω₀ + c(s) (α - ω₀)` is invertible,
then the time-one map pulls `α` back to `ω₀` at `x`. -/
theorem mpullback_timeDependentFlowOf_moserField_lineMapFamily_apply_of_contDiff
    {ω₀ α : SmoothTwoForm I N} (hω₀ : ω₀.IsClosed) {γ : SmoothForm I N ℝ 1}
    (hγ : α - ω₀ = mextDerivₗ I 1 γ) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc0 : c 0 = 0) (hc1 : c 1 = 1) {ρ : ℝ × N → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun p : ℝ × N ↦
      (⟨p.2, moserField (SmoothForm.lineMapFamily ω₀ α hc)
        (SmoothForm.lineMapFamily 0 γ (contDiff_infty_iff_deriv.mp hc).2) ρ p.1 p.2⟩ :
          TangentBundle I N)))
    (hcX : IsCompleteVectorField (timeDependentSuspensionField
      (moserField (SmoothForm.lineMapFamily ω₀ α hc)
        (SmoothForm.lineMapFamily 0 γ (contDiff_infty_iff_deriv.mp hc).2) ρ)))
    {x : N} (hx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (timeDependentFlowOf
      (moserField (SmoothForm.lineMapFamily ω₀ α hc)
        (SmoothForm.lineMapFamily 0 γ (contDiff_infty_iff_deriv.mp hc).2) ρ) 0 s x),
      ρ (s, z) = 1 ∧ (SmoothTwoForm.flat (ω₀ + c s • (α - ω₀)) z).IsInvertible) :
    TauCeti.mpullback I I (timeDependentFlowOf
      (moserField (SmoothForm.lineMapFamily ω₀ α hc)
        (SmoothForm.lineMapFamily 0 γ (contDiff_infty_iff_deriv.mp hc).2) ρ) 0 1) α.val x =
      ω₀.val x := by
  set Λ := SmoothForm.lineMapFamily ω₀ α hc
  set Γ := SmoothForm.lineMapFamily 0 γ (contDiff_infty_iff_deriv.mp hc).2
  -- Moser's equation holds along the trajectory of `x` up to time `1`.
  have hrate (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      (TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk s)
          (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) Λ.val) +
        mlieDerivForm (moserField Λ Γ ρ s)
          (TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk s) Λ.val))
        (timeDependentFlowOf (moserField Λ Γ ρ) 0 s x) = 0 := by
    have hcl : (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id)
        Λ).IsClosed := by
      rw [SmoothForm.mpullback_prodMk_lineMapFamily, hγ]
      exact hω₀.add ((SmoothForm.isClosed_mextDerivₗ _).smul _)
    refine moserField_rate_eq_zero (congrFun ((SmoothForm.isClosed_def _).1 hcl) _)
      (by simpa only [Λ, SmoothForm.mpullback_prodMk_lineMapFamily] using
        hx s (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)) ?_
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_timeDeriv,
      SmoothForm.mpullback_prodMk_mlieDerivForm_lineMapFamily_eq_mextDeriv (β := γ)
        (by rw [hγ, mextDerivₗ_apply]) hc]
  have h := mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_of_forall_mem_uIcc
    hX hcX (fun _ _ ↦ (Λ.contMDiff.of_le (by simp)).contMDiffAt)
    (s := 0) (t := 1) (x := x) hrate
  have h1 : SmoothForm.mpullback (Prod.mk 1) (contMDiff_const.prodMk contMDiff_id) Λ = α := by
    rw [SmoothForm.mpullback_prodMk_lineMapFamily, hc1, one_smul, add_sub_cancel]
  have h0 : SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ = ω₀ := by
    rw [SmoothForm.mpullback_prodMk_lineMapFamily, hc0, zero_smul, add_zero]
  rw [← h1, SmoothForm.coe_mpullback, ← h0, SmoothForm.coe_mpullback]
  exact h

/-- **Moser's argument at one point along a segment.** Let `ω₀` be a closed two-form and `α` a
two-form on `N` with `α - ω₀ = dγ`, and let the cut-off Moser field of the segment
`s ↦ ω₀ + s (α - ω₀)`, with the primitive `γ` constant in `s` and a cutoff `ρ` on `ℝ × N`, be
jointly `C²` with complete suspension. If, for every `s ∈ [0, 1]`, the point reached at time `s`
by the trajectory of `x` from time `0` has a neighbourhood on which `ρ (s, ·) = 1` and the flat
map of `ω₀ + s (α - ω₀)` is invertible, then the time-one map pulls `α` back to `ω₀` at `x`. -/
theorem mpullback_timeDependentFlowOf_moserField_lineMapFamily_apply
    {ω₀ α : SmoothTwoForm I N} (hω₀ : ω₀.IsClosed) {γ : SmoothForm I N ℝ 1}
    (hγ : α - ω₀ = mextDerivₗ I 1 γ) {ρ : ℝ × N → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun p : ℝ × N ↦
      (⟨p.2, moserField (SmoothForm.lineMapFamily ω₀ α contDiff_id)
        (SmoothForm.mpullback Prod.snd contMDiff_snd γ) ρ p.1 p.2⟩ : TangentBundle I N)))
    (hc : IsCompleteVectorField (timeDependentSuspensionField
      (moserField (SmoothForm.lineMapFamily ω₀ α contDiff_id)
        (SmoothForm.mpullback Prod.snd contMDiff_snd γ) ρ)))
    {x : N} (hx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (timeDependentFlowOf
      (moserField (SmoothForm.lineMapFamily ω₀ α contDiff_id)
        (SmoothForm.mpullback Prod.snd contMDiff_snd γ) ρ) 0 s x),
      ρ (s, z) = 1 ∧ (SmoothTwoForm.flat (ω₀ + s • (α - ω₀)) z).IsInvertible) :
    TauCeti.mpullback I I (timeDependentFlowOf
      (moserField (SmoothForm.lineMapFamily ω₀ α contDiff_id)
        (SmoothForm.mpullback Prod.snd contMDiff_snd γ) ρ) 0 1) α.val x = ω₀.val x := by
  -- The primitive `γ`, constant in `s`, is the family `0 + id'(s) (γ - 0)`.
  have hc' : ContDiff ℝ ∞ (deriv (id : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp contDiff_id).2
  have hX' : moserField (SmoothForm.lineMapFamily ω₀ α contDiff_id)
      (SmoothForm.mpullback Prod.snd contMDiff_snd γ) ρ =
      moserField (SmoothForm.lineMapFamily ω₀ α contDiff_id)
        (SmoothForm.lineMapFamily 0 γ hc') ρ := by
    funext s
    exact moserField_congr rfl (by
      rw [SmoothForm.mpullback_prodMk_mpullback_snd,
        SmoothForm.mpullback_prodMk_lineMapFamily 0 γ hc', deriv_id, one_smul, sub_zero,
        zero_add]) fun _ ↦ rfl
  rw [hX'] at hX hc hx ⊢
  exact mpullback_timeDependentFlowOf_moserField_lineMapFamily_apply_of_contDiff hω₀ hγ
    contDiff_id rfl rfl hX hc hx

end TauCeti.SmoothTwoForm
