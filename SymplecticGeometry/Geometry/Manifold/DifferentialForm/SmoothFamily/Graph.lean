/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.Family
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Vertical
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.VectorField.Prod
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# The slice of a smooth family along a smooth function of the point

For a smooth family `α : N → SmoothForm I M F k` (`SymplecticGeometry.IsSmoothFamily`) and a
smooth map `χ : M → N`, `SymplecticGeometry.IsSmoothFamily.sliceAlong` is the smooth form on `M`
whose value at `x` is the value of `α (χ x)` at `x`. It reads each member of the family only on
vectors tangent to `M`: it is not the pullback of a form on `N × M` with slices `α t` along the
graph map `x ↦ (χ x, x)`, which would also see the derivative of `χ`. It is the pullback along the
graph map of the vertical form `TauCeti.verticalForm J` of the family, which has no component
along `N`; its smoothness is that of the slice section of `α`
(`SymplecticGeometry.isSmoothFamily_iff_contMDiff`) composed with the graph map.

## Main definitions

* `SymplecticGeometry.IsSmoothFamily.sliceAlong hα χ hχ`: the smooth form
  `x ↦ (α (χ x)) x`.

## Main results

* `SymplecticGeometry.IsSmoothFamily.sliceAlong_val`: its value at `x` is that of `α (χ x)`.
* `SymplecticGeometry.IsSmoothFamily.coe_sliceAlong`: it is the pullback of the vertical form of
  the family along the graph map.
* `SymplecticGeometry.IsSmoothFamily.sliceAlong_const`: along a constant map `t`, it is `α t`.
* `SymplecticGeometry.IsSmoothFamily.mpullback_sliceAlong`: its pullback along a smooth map `f`
  is the slice of the pulled-back family along `χ ∘ f`.
* `SymplecticGeometry.IsSmoothFamily.sliceAlong_comp`: the slice of the reparametrized family
  `fun s ↦ α (φ s)` along `χ` is the slice of `α` along `φ ∘ χ`.
* `SymplecticGeometry.IsSmoothFamily.sliceAlong_family`: the slices along the maps `σ (t, ·)`
  of a jointly smooth `σ` form a smooth family in `t`.
* `SymplecticGeometry.IsSmoothFamily.mpullback_subtypeVal_sliceAlong`: on an open set where `χ`
  is constantly `t`, its restriction is that of `α t`.
* `SymplecticGeometry.IsSmoothFamily.isNondegenerate_sliceAlong_iff`: a family of two-forms
  gives a nondegenerate form exactly when each `α (χ x)` is nondegenerate at `x`; and
  `SymplecticGeometry.IsSmoothFamily.isNondegenerate_sliceAlong`: it is nondegenerate when `χ`
  takes values in a set `s` on which every `α t` is nondegenerate.
* `SymplecticGeometry.IsSmoothFamily.sliceAlong_eq_mpullback_sub_funSMulₗ`: for the family of
  slices `α t` of a one-form `Λ` on `ℝ × M` and a smooth function `σ`, the slice along `σ` is
  `g^* Λ - (f ∘ g) dσ`, for the graph map `g = (σ, id)` and `f = Λ (∂ₜ)`.
* `SymplecticGeometry.IsSmoothFamily.mextDeriv_sliceAlong_apply`: for such a family, the
  exterior derivative of the slice along `σ` is `(dα) ∘ σ + dσ ∧ (μ ∘ σ)`, where `μ t` is the
  slice at `t` of the time derivative `TauCeti.SmoothForm.timeDeriv Λ`.

## Implementation notes

For `sliceAlong_eq_mpullback_sub_funSMulₗ`, `Λ` at `(σ x, x)` on `(dσ v, v)` is its slice on
`v` plus `dσ (v) f (σ x, x)`. The exterior derivative of `g^* Λ - (f ∘ g) dσ` is then computed
by naturality of `d` (`TauCeti.SmoothForm.mextDerivₗ_mpullback`), Tau Ceti's
`TauCeti.SmoothForm.mextDerivₗ_funSMulₗ_mextDerivₗ_ofFunction_apply` for `d ((f ∘ g) dσ)`, the
chain rule for `f ∘ g`, and Cartan's formula for the time derivative,
`μ t (u) = dΛ (∂ₜ, (0, u)) + df (0, u)` on vectors `u` tangent to `M`
(`TauCeti.SmoothForm.mpullback_prodMk_timeDeriv_apply_one`); the terms in `df` cancel.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.2
  (the symplectic connected sum: Exercise 7.2.1 and Lemma 7.2.2).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012, Chapter 14
  (naturality of the exterior derivative, the Leibniz rule and Cartan's formula, used for
  `mextDeriv_sliceAlong_apply`).
-/

public section

noncomputable section

open Bundle TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M EN HN N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [TopologicalSpace N] [ChartedSpace HN N] {J : ModelWithCorners ℝ EN HN} [IsManifold J 1 N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace IsSmoothFamily

section

variable [IsManifold I 1 M] {α : N → SmoothForm I M F k}

/-- **The slice of a smooth family along a smooth map.** For a smooth family `α` of forms on `M`
over `N` and a smooth map `χ : M → N`, the smooth form on `M` whose value at `x` is the value
of `α (χ x)` at `x` (`SymplecticGeometry.IsSmoothFamily.sliceAlong_val`). -/
def sliceAlong (hα : IsSmoothFamily J α) (χ : M → N) (hχ : ContMDiff I J ∞ χ) :
    SmoothForm I M F k :=
  ⟨fun x ↦ (α (χ x)).val x, IsSmoothForm.mem_smoothBundleForms <|
    isSmoothForm_of_contMDiff_sliceSection (isSmoothFamily_iff_contMDiff.mp hα) hχ⟩

/-- The value of `SymplecticGeometry.IsSmoothFamily.sliceAlong hα χ hχ` at `x` is the value of
`α (χ x)` at `x`. -/
@[simp]
theorem sliceAlong_val (hα : IsSmoothFamily J α) (χ : M → N) (hχ : ContMDiff I J ∞ χ) (x : M) :
    (hα.sliceAlong χ hχ).val x = (α (χ x)).val x :=
  (rfl)

/-- The slice of `α` along `χ` is the pullback, along the graph map `x ↦ (χ x, x)`, of the
vertical form `TauCeti.verticalForm J` of the family, which has no component along `N`. -/
theorem coe_sliceAlong (hα : IsSmoothFamily J α) (χ : M → N) (hχ : ContMDiff I J ∞ χ) :
    (hα.sliceAlong χ hχ).val =
      mpullback I (J.prod I) (fun x ↦ (χ x, x)) (verticalForm J fun t ↦ (α t).val) := by
  funext x
  rw [mpullback_verticalForm_apply _
    ((hχ.mdifferentiableAt (by simp)).prodMk mdifferentiableAt_id :
      MDifferentiableAt I (J.prod I) (fun x ↦ (χ x, x)) x)]
  -- `Prod.snd ∘ (fun x ↦ (χ x, x))` is the identity of `M`.
  rw [sliceAlong_val]
  exact (congrFun (mpullback_id (I := I) (F := F) (k := k) (α (χ x)).val) x).symm

/-- Along a constant map `t`, the slice of `α` is `α t`. -/
@[simp]
theorem sliceAlong_const (hα : IsSmoothFamily J α) (t : N) :
    hα.sliceAlong (fun _ ↦ t) contMDiff_const = α t :=
  Subtype.ext (funext fun x ↦ sliceAlong_val hα _ _ x)

/-- The pullback of the slice of `α` along `χ` by a smooth map `f : M' → M` is the slice of the
pulled-back family `fun t ↦ f^* (α t)` along `χ ∘ f`. -/
theorem mpullback_sliceAlong {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    {I' : ModelWithCorners ℝ E' H'} [IsManifold I' 1 M'] (hα : IsSmoothFamily J α) {χ : M → N}
    (hχ : ContMDiff I J ∞ χ) (f : M' → M) (hf : ContMDiff I' I ∞ f) :
    SmoothForm.mpullback f hf (hα.sliceAlong χ hχ) =
      (hα.mpullback f hf).sliceAlong (χ ∘ f) (hχ.comp hf) :=
  Subtype.ext <| funext fun x ↦ by ext v; simp

/-- The slice of the reparametrized family `fun s ↦ α (φ s)` along `χ` is the slice of `α`
along `φ ∘ χ`. -/
theorem sliceAlong_comp {EN' HN' N' : Type*} [NormedAddCommGroup EN'] [NormedSpace ℝ EN']
    [TopologicalSpace HN'] [TopologicalSpace N'] [ChartedSpace HN' N']
    {J' : ModelWithCorners ℝ EN' HN'} [IsManifold J' 1 N'] (hα : IsSmoothFamily J α)
    (φ : N' → N) (hφ : ContMDiff J' J ∞ φ) {χ : M → N'} (hχ : ContMDiff I J' ∞ χ) :
    (hα.comp φ hφ).sliceAlong χ hχ = hα.sliceAlong (φ ∘ χ) (hφ.comp hχ) :=
  Subtype.ext (funext fun x ↦ by simp)

/-- **Locality.** On an open set `U` where `χ` is constantly `t`, the restriction of the slice of
`α` along `χ` is the restriction of `α t`. -/
theorem mpullback_subtypeVal_sliceAlong (hα : IsSmoothFamily J α) {χ : M → N}
    (hχ : ContMDiff I J ∞ χ) {U : Opens M} {t : N} (hU : ∀ x ∈ U, χ x = t) :
    SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal (hα.sliceAlong χ hχ) =
      SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal (α t) := by
  rw [hα.mpullback_sliceAlong]
  have : χ ∘ (Subtype.val : U → M) = fun _ ↦ t := funext fun x ↦ hU x x.property
  simp only [this, sliceAlong_const]

/-- **Slices along a smooth family of maps.** For a smooth family `α` over `N` and a jointly
smooth map `σ : N' × M → N`, the slices of `α` along the maps `σ (t, ·)` form a smooth family
over `N'`. -/
protected theorem sliceAlong_family {EN' HN' N' : Type*} [NormedAddCommGroup EN']
    [NormedSpace ℝ EN'] [TopologicalSpace HN'] [TopologicalSpace N'] [ChartedSpace HN' N']
    {J' : ModelWithCorners ℝ EN' HN'} [IsManifold J' 1 N'] (hα : IsSmoothFamily J α)
    {σ : N' × M → N} (hσ : ContMDiff (J'.prod I) J ∞ σ) :
    IsSmoothFamily J' fun t ↦
      hα.sliceAlong (fun x ↦ σ (t, x)) (hσ.comp (contMDiff_const.prodMk contMDiff_id)) := by
  rw [isSmoothFamily_iff_contMDiff] at hα ⊢
  have h := hα.comp (hσ.prodMk contMDiff_snd)
  rw [sliceSection_def] at h ⊢
  simpa only [sliceAlong_val, Function.comp_def] using h

end

section TwoForm

variable [IsManifold I ∞ M] {α : N → SmoothTwoForm I M}

/-- The bilinear form of the slice of a smooth family of two-forms along `χ` at `x` is that of
`α (χ x)` at `x`. -/
@[simp]
theorem bilinFormAt_sliceAlong (hα : IsSmoothFamily J α) {χ : M → N} (hχ : ContMDiff I J ∞ χ)
    (x : M) : (hα.sliceAlong χ hχ).bilinFormAt x = (α (χ x)).bilinFormAt x :=
  LinearMap.ext₂ fun v w ↦ by
    rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
      SmoothBundleForm.eval₂_apply, sliceAlong_val]

/-- The slice of a smooth family of two-forms along `χ` is nondegenerate exactly when, at each
point `x`, the form `α (χ x)` is nondegenerate at `x`. -/
theorem isNondegenerate_sliceAlong_iff (hα : IsSmoothFamily J α) {χ : M → N}
    (hχ : ContMDiff I J ∞ χ) :
    SmoothTwoForm.IsNondegenerate (hα.sliceAlong χ hχ) ↔
      ∀ x, ((α (χ x)).bilinFormAt x).Nondegenerate := by
  simp only [SmoothTwoForm.isNondegenerate_def, bilinFormAt_sliceAlong hα hχ]

/-- The slice of a smooth family of two-forms along a map `χ` with values in a set `s` is
nondegenerate when every `α t` with `t ∈ s` is. -/
theorem isNondegenerate_sliceAlong (hα : IsSmoothFamily J α) {χ : M → N}
    (hχ : ContMDiff I J ∞ χ) {s : Set N} (hχs : ∀ x, χ x ∈ s)
    (hs : ∀ t ∈ s, (α t).IsNondegenerate) :
    SmoothTwoForm.IsNondegenerate (hα.sliceAlong χ hχ) :=
  (hα.isNondegenerate_sliceAlong_iff hχ).mpr fun x ↦
    (hs (χ x) (hχs x)).nondegenerate_bilinFormAt x

end TwoForm

section ExtDeriv

variable [IsManifold I 2 M]

/-- For the family of slices `α t = ι_t^* Λ` of a smooth one-form `Λ` on `ℝ × M` and a smooth
`σ : M → ℝ`, the slice of `α` along `σ` is `g^* Λ - h dσ`. Here `g = (σ, id)` is the graph map
of `σ`, and `h` is any smooth function with `h = f ∘ g`, for the contraction `f = Λ (∂_t)` of `Λ`
with the time field `∂_t = (1, 0)`. -/
theorem sliceAlong_eq_mpullback_sub_funSMulₗ {α : ℝ → SmoothForm I M ℝ 1}
    (hα : IsSmoothFamily 𝓘(ℝ, ℝ) α) {Λ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1}
    (hΛ : ∀ t, α t = SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Λ)
    {σ : M → ℝ} (hσ : ContMDiff I 𝓘(ℝ, ℝ) ∞ σ) (h : C^∞⟮I, M; ℝ⟯)
    (hh : ∀ y, h y = Λ.val (σ y, y) ![((1 : ℝ), (0 : E))]) :
    hα.sliceAlong σ hσ =
      SmoothForm.mpullback (fun y ↦ (σ y, y)) (hσ.prodMk contMDiff_id) Λ -
        SmoothForm.funSMulₗ h (mextDerivₗ I 0 (SmoothForm.ofFunction ⟨σ, hσ⟩)) := by
  refine SmoothBundleForm.ext_eval₁ fun y u ↦ ?_
  rw [sliceAlong_val, hΛ, SmoothForm.mpullback_prodMk_apply, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, SmoothForm.mextDerivₗ_ofFunction_apply ⟨σ, hσ⟩,
    ContMDiffMap.coeFn_mk, hh, smul_eq_mul, SmoothForm.mpullback_apply_one,
    Manifold.mfderiv_graph_swap_apply (hσ.mdifferentiableAt (by simp)),
    ← mvfderiv_apply_eq_mfderiv_apply, eq_sub_iff_add_eq]
  -- Expand `(a, u) = (0, u) + a • ∂ₜ` for `a = dσ (u)`, by linearity of `Λ` at `(σ y, y)`.
  have hlin : ∀ (a : ℝ) (z : E),
      Λ.val (σ y, y) ![((a, z) : TangentSpace (𝓘(ℝ, ℝ).prod I) (σ y, y))] =
        Λ.val (σ y, y) ![((0 : ℝ), z)] + a * Λ.val (σ y, y) ![((1 : ℝ), (0 : E))] := fun a z ↦ by
    rw [show ((a, z) : TangentSpace (𝓘(ℝ, ℝ).prod I) (σ y, y)) =
        ((0 : ℝ), z) + a • (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ, ℝ).prod I) (σ y, y)) by simp]
    exact ((Λ.val _).vecCons_add _ _ _).trans
      (congrArg _ (((Λ.val _).vecCons_smul _ _ _).trans (smul_eq_mul _ _)))
  rw [show (fun i ↦ (((0 : ℝ), ![u] i) : TangentSpace (𝓘(ℝ, ℝ).prod I) (σ y, y))) =
      ![((0 : ℝ), u)] from funext (Fin.forall_fin_one.2 rfl), mul_comm]
  exact (hlin _ u).symm

/-- **The exterior derivative of the slice of a family of one-forms along a function.** Let `α` be
the family of slices `α t = ι_t^* Λ` of a smooth one-form `Λ` on `ℝ × M`, and `σ : M → ℝ` smooth.
Writing `μ t = ι_t^* (∂_t Λ)` for the slices of the time derivative `TauCeti.SmoothForm.timeDeriv`
of `Λ`, the velocities of the `α t`, the slice of `α` along `σ` has the exterior derivative
`d (α ∘ σ) = (dα) ∘ σ + dσ ∧ (μ ∘ σ)`: at `x`, on `v` and `w`, it is
`dα_{σ x} (v, w) + dσ (v) μ_{σ x} (w) - dσ (w) μ_{σ x} (v)`. -/
theorem mextDeriv_sliceAlong_apply {α : ℝ → SmoothForm I M ℝ 1} (hα : IsSmoothFamily 𝓘(ℝ, ℝ) α)
    {Λ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1}
    (hΛ : ∀ t, α t = SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Λ)
    {σ : M → ℝ} (hσ : ContMDiff I 𝓘(ℝ, ℝ) ∞ σ) (x : M) (v w : TangentSpace I x) :
    mextDeriv (hα.sliceAlong σ hσ).val x ![v, w] =
      (mextDerivₗ I 1 (α (σ x))).val x ![v, w] +
        mvfderiv I σ x v *
          (SmoothForm.mpullback (Prod.mk (σ x)) (contMDiff_const.prodMk contMDiff_id)
            Λ.timeDeriv).val x ![w] -
        mvfderiv I σ x w *
          (SmoothForm.mpullback (Prod.mk (σ x)) (contMDiff_const.prodMk contMDiff_id)
            Λ.timeDeriv).val x ![v] := by
  -- Write `g = (σ, id)` for the graph map of `σ`, `f = Λ (∂ₜ)` and `Ω = dΛ`. By
  -- `sliceAlong_eq_mpullback_sub_funSMulₗ`, naturality and Leibniz' rule, the left side is
  -- `g^* Ω (v, w) - (d (f ∘ g) ∧ dσ) (v, w)`; Cartan's formula gives the slices of `∂ₜ Λ`.
  set g : M → ℝ × M := fun y ↦ (σ y, y)
  have hg : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ g := hσ.prodMk contMDiff_id
  set f : ℝ × M → ℝ := fun p ↦ Λ.val p ![((1 : ℝ), (0 : E))]
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ f :=
    Λ.contMDiff_apply_vectorField
      (V := fun p : ℝ × M ↦ (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ, ℝ).prod I) p))
      contMDiff_timeField
  let h : C^∞⟮I, M; ℝ⟯ := ⟨f ∘ g, hf.comp hg⟩
  have hh : ∀ y, h y = f (g y) := fun y ↦ by
    rw [show ⇑h = f ∘ g from ContMDiffMap.coeFn_mk _ _, Function.comp_apply]
  have hdg : ∀ u : TangentSpace I x, mfderiv I (𝓘(ℝ, ℝ).prod I) g x u =
      ((mvfderiv I σ x u, u) : TangentSpace (𝓘(ℝ, ℝ).prod I) (g x)) := fun u ↦ by
    rw [Manifold.mfderiv_graph_swap_apply (hσ.mdifferentiableAt (by simp)),
      mvfderiv_apply_eq_mfderiv_apply]
  -- Naturality of `d` and Leibniz' rule.
  have hd : mextDeriv (hα.sliceAlong σ hσ).val x ![v, w] =
      (SmoothForm.mpullback g hg (mextDerivₗ _ 1 Λ)).val x ![v, w] -
        (mvfderiv I h x v * mvfderiv I σ x w - mvfderiv I h x w * mvfderiv I σ x v) := by
    rw [sliceAlong_eq_mpullback_sub_funSMulₗ hα hΛ hσ h hh, ← mextDerivₗ_apply, map_sub,
      Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      SmoothForm.mextDerivₗ_mpullback,
      SmoothForm.mextDerivₗ_funSMulₗ_mextDerivₗ_ofFunction_apply h ⟨σ, hσ⟩,
      ContMDiffMap.coeFn_mk σ hσ]
  -- The chain rule for `f ∘ g`.
  have hdh : ∀ u : TangentSpace I x, mvfderiv I h x u =
      mvfderiv I σ x u * mvfderiv (𝓘(ℝ, ℝ).prod I) f (g x) ((1 : ℝ), (0 : E)) +
        mvfderiv (𝓘(ℝ, ℝ).prod I) f (g x) ((0 : ℝ), u) := fun u ↦ by
    have hlin : ∀ (L : ℝ × E →L[ℝ] ℝ) (a : ℝ) (u : E), L (a, u) = a * L (1, 0) + L (0, u) :=
      fun L a u ↦ by
        rw [show ((a, u) : ℝ × E) = a • (1, 0) + (0, u) by simp, map_add, map_smul, smul_eq_mul]
    rw [ContMDiffMap.coeFn_mk,
      mvfderiv_comp x (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hdg]
    exact hlin _ _ _
  -- `Ω` on `(a, u), (b, u')` expanded along `ℝ ∂ₜ ⊕ T M`.
  have hlin2 : ∀ (B : (ℝ × E) [⋀^Fin 2]→L[ℝ] ℝ) (a b : ℝ) (u u' : E),
      B ![(a, u), (b, u')] = B ![(0, u), (0, u')] + a * B ![(1, 0), (0, u')] -
        b * B ![(1, 0), (0, u)] := fun B a b u u' ↦ by
    have h1 : ∀ (c : ℝ) (z : E), ((c, z) : ℝ × E) = (0, z) + c • (1, 0) := by simp
    rw [h1 a u, h1 b u', B.apply_vecCons_add_smul_add_smul, B.apply_vecCons_swap (1, 0) (0, u)]
    simp only [smul_eq_mul]
    ring
  have hΩ : (mextDerivₗ I 1 (α (σ x))).val x ![v, w] =
      (mextDerivₗ _ 1 Λ).val (g x) ![((0 : ℝ), v), ((0 : ℝ), w)] := by
    rw [hΛ, SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_prodMk_apply]
    exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have hP : (SmoothForm.mpullback g hg (mextDerivₗ _ 1 Λ)).val x ![v, w] =
      (mextDerivₗ _ 1 Λ).val (g x) ![((0 : ℝ), v), ((0 : ℝ), w)] +
        mvfderiv I σ x v * (mextDerivₗ _ 1 Λ).val (g x) ![((1 : ℝ), (0 : E)), ((0 : ℝ), w)] -
        mvfderiv I σ x w * (mextDerivₗ _ 1 Λ).val (g x) ![((1 : ℝ), (0 : E)), ((0 : ℝ), v)] := by
    rw [SmoothForm.coe_mpullback, mpullback_apply_pair, hdg, hdg]
    exact hlin2 _ _ _ v w
  rw [hd, hP, hΩ, SmoothForm.mpullback_prodMk_timeDeriv_apply_one,
    SmoothForm.mpullback_prodMk_timeDeriv_apply_one, hdh, hdh]
  ring

end ExtDeriv

end IsSmoothFamily

end SymplecticGeometry

end
