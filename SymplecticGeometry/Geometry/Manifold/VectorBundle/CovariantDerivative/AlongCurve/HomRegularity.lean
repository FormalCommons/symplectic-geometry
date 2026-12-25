/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.ComplexLinearTerm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Continuous
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Regularity of the covariant derivative of endomorphisms along the lines of a family

Let `γ t`, for `t ∈ ℝ`, be smooth curves in `M`, so that `u (s, t) = γ t s` is a two-parameter
family of points, typically the lines `s ↦ u (s, t)` of a smooth map `u : ℝ × ℝ → M`. Let `cov`
be a smooth covariant derivative on `TM` and `J t s` an endomorphism of `T_(γ t s) M`, smooth in
`(s, t)` as a map into the bundle of endomorphisms of `TM`. For fixed `t`, the endomorphisms
`J t s` along `γ t` have a covariant derivative `D_s J t s`: the derivative of `J t` for the
connection that Tau Ceti's pullback connection `CovariantDerivative.pullback` of `cov` along
`γ t` induces on endomorphisms (`CovariantDerivative.hom`), in the direction `1`. This is the
term that enters `CovariantDerivative.transportAlongCurve_apply_complexStructure`.

This file shows that `D_s J` is again smooth in `(s, t)` as a map into the endomorphism bundle
(`CovariantDerivative.contMDiff_hom_pullback_fst`), and hence so is the zero-order term
`-½ J ∘ D_s J`, `CovariantDerivative.complexLinearTermAlongCurve`
(`CovariantDerivative.contMDiff_complexLinearTermAlongCurve_fst`), which is the
hypothesis on the zero-order term of `CovariantDerivative.contMDiff_transportAlongCurve_prod`.

The proof tests `D_s J` on smooth sections `σ` of the pullback of `TM` along `u`, by Tau Ceti's
`TauCeti.Manifold.contMDiffOn_hom_of_forall_contMDiff`. By Tau Ceti's
`CovariantDerivative.hom_apply`, `(D_s J) σ = D_s (J σ) - J (D_s σ)`, where `D_s` on fields of
`TM` is Tau Ceti's `CovariantDerivative.alongCurve` (`CovariantDerivative.pullback_apply_one`),
and both terms are smooth by `CovariantDerivative.contMDiff_alongCurve_fst`. This is the argument
of Tau Ceti's `CovariantDerivative.contMDiff_hom`, read along the lines of `u`.

## Main results

* `CovariantDerivative.contMDiff_hom_pullback_fst`: `D_s J` is smooth in `(s, t)`.
* `CovariantDerivative.contMDiff_complexLinearTermAlongCurve_fst`: `-½ J ∘ D_s J` is smooth in
  `(s, t)`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  2nd ed., AMS Colloquium Publications 52 (2012), §3.1.
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176
  (2018), Ch. 4.
-/

public section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]
  (γ : ℝ → C^∞⟮𝓘(ℝ), ℝ; I, M⟯)
  {J : ∀ t s, TangentSpace I (γ t s) →L[ℝ] TangentSpace I (γ t s)}

/-- **The covariant derivative of endomorphisms along the lines of a family is smooth.** Let
`γ t` be smooth curves in `M` and `J t s` endomorphisms of `T_(γ t s) M` such that
`(s, t) ↦ J t s` is smooth as a map into the endomorphism bundle. Let `D_s J t s` be the
derivative at `s` of `J t`, in the direction `1`, for the connection that the pullback connection
of `cov` along `γ t` induces on endomorphisms. Then `(s, t) ↦ D_s J t s` is smooth as a map into
the endomorphism bundle. -/
theorem contMDiff_hom_pullback_fst
    (hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun z : ℝ × ℝ ↦
      TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ z.2 z.1) (J z.2 z.1))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun z : ℝ × ℝ ↦
      TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ z.2 z.1)
        ((cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass (γ z.2))).hom
          (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass (γ z.2))) (J z.2) z.1 (1 : ℝ))) := by
  let u : ℝ × ℝ → M := fun z ↦ γ z.2 z.1
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u := (contMDiff_proj _).comp hJ
  let f : C(ℝ × ℝ, M) := ⟨u, hu.continuous⟩
  let V := (f : ℝ × ℝ → M) *ᵖ fun x : M ↦ TangentSpace I x
  have : ContMDiffVectorBundle ∞ E V 𝓘(ℝ, ℝ × ℝ) :=
    Bundle.Pullback.contMDiffVectorBundle (f := f) hu
  refine (Bundle.Pullback.contMDiff_hom_section_iff (V := fun x : M ↦ TangentSpace I x)
    (W := fun x : M ↦ TangentSpace I x) f hu _).1 ?_
  refine contMDiffOn_univ.1 (contMDiffOn_hom_of_forall_contMDiff (V := V) (W := V) le_rfl le_rfl
    fun σ hσ ↦ contMDiffOn_univ.2 ?_)
  refine (Bundle.Pullback.contMDiff_mk_iff (F := E) (E := fun x : M ↦ TangentSpace I x) f hu
    (s := fun z ↦ (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass (γ z.2))).hom
      (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass (γ z.2))) (J z.2) z.1 (1 : ℝ) (σ z))).2 ?_
  have hσ' :=
    (Bundle.Pullback.contMDiff_mk_iff (F := E) (E := fun x : M ↦ TangentSpace I x) f hu
      (s := σ)).1 hσ
  have hJσ := hJ.clm_bundle_apply hσ'
  have h₁ := cov.contMDiff_alongCurve_fst (n := ∞) (u := u) (ξ := fun z ↦ J z.2 z.1 (σ z))
    (by simpa using hJσ)
  have h₂ := cov.contMDiff_alongCurve_fst (n := ∞) (u := u) (ξ := σ) hσ'
  refine (h₁.sub_sectionAlong (hJ.clm_bundle_apply h₂)).congr fun z ↦ ?_
  obtain ⟨s, t⟩ := z
  have hι : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun r : ℝ ↦ (r, t) :=
    contMDiff_id.prodMk_space contMDiff_const
  have hγt : MDifferentiableAt 𝓘(ℝ) I (ContinuousMap.ofClass (γ t)) s :=
    ((γ t).contMDiff s).mdifferentiableAt (by simp)
  have hJt : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ t r) (J t r)) s :=
    ((hJ.comp hι) s).mdifferentiableAt (by simp)
  have hσt := ((hσ'.comp hι) s).mdifferentiableAt (by simp)
  have hJσt := ((hJσ.comp hι) s).mdifferentiableAt (by simp)
  have h := hom_apply (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass (γ t)))
    (cov.pullback (J := 𝓘(ℝ)) (ContinuousMap.ofClass (γ t)))
    ((Bundle.Pullback.mdifferentiableAt_hom_section_iff (V := fun x : M ↦ TangentSpace I x)
      (W := fun x : M ↦ TangentSpace I x) _ hγt (J t)).2 hJt)
    (mdifferentiableAt_pullback_of_mdifferentiableAt (B := fun x : M ↦ TangentSpace I x)
      (ContinuousMap.ofClass (γ t)) hσt) (1 : ℝ)
  refine congrArg (TotalSpace.mk' E (u (s, t))) (h.trans ?_)
  exact congrArg₂ (fun a b ↦ a - J t s b) (pullback_apply_one cov _ hJσt)
    (pullback_apply_one cov _ hσt)

/-- **The zero-order term `-½ J ∘ D_s J` along the lines of a family is smooth.** With `γ`, `J`
and `D_s J` as in `CovariantDerivative.contMDiff_hom_pullback_fst`, the endomorphisms
`-½ J t s ∘ D_s J t s` are smooth in `(s, t)` as a map into the endomorphism bundle. -/
theorem contMDiff_complexLinearTermAlongCurve_fst
    (hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun z : ℝ × ℝ ↦
      TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ z.2 z.1) (J z.2 z.1))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun z : ℝ × ℝ ↦
      TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ z.2 z.1)
        (cov.complexLinearTermAlongCurve (γ z.2) (J z.2) z.1)) := by
  simp only [complexLinearTermAlongCurve_def]
  exact contMDiff_const.smul_totalSpace (hJ.clm_bundle_comp (contMDiff_hom_pullback_fst cov γ hJ))

end CovariantDerivative

end
