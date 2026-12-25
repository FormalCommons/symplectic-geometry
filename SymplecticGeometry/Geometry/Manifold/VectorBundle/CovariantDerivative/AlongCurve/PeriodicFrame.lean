/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.ComplexLinearTerm
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Transport
import SymplecticGeometry.Geometry.Manifold.Complex.LoopFrame
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.ComplexStructure
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.HomRegularity
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Parametric

/-!
# Transporting a periodic complex frame along the lines of a two-parameter family

Let `u : ℝ × ℝ → M` be a smooth two-parameter family of points of `M`, of period one in the second
variable, and let `J z` be complex structures on `T_(u z) M`, smooth in `z` as a map into the
endomorphism bundle of `TM` and of period one in the second variable. Given a complex frame
`ψ t : F →L[ℝ] E` of `T_(u (0, t)) M` for `J (0, t)` along the loop `t ↦ u (0, t)`, smooth and of
period one, this file extends it to a frame `Φ₀ z` of `T_(u z) M` over all of `ℝ × ℝ` with the same
properties (`SymplecticGeometry.exists_contMDiff_periodic_complexFrame_prod`).

The frame `Φ₀ (s, t)` is the transport of `ψ t` from `0` to `s` along the line `r ↦ u (r, t)`,
by `CovariantDerivative.transportAlongCurve`, for a smooth covariant derivative `cov` on `TM`,
given as an argument (one exists by
`CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree`), and the zero-order term
`A = -½ J ∘ D_s J` (`CovariantDerivative.complexLinearTermAlongCurve`), where `D_s J` is the
covariant derivative of `J` along the line. The operator `D / ds + A` is the complex-linear part
of the pullback of `cov` along the line, which preserves
`J`; this is the `J`-preserving connection `∇ - ½ J (∇ J)` of McDuff and Salamon
[McDuffSalamon2012], §3.1, read along each line, since `J` need not come from a structure on `M`.

* The term `A` is smooth in `(s, t)` by
  `CovariantDerivative.contMDiff_complexLinearTermAlongCurve_fst`, so the frame is smooth in
  `(s, t)` by `CovariantDerivative.contMDiff_transportAlongCurve_prod`.
* It is complex linear by `CovariantDerivative.transportAlongCurve_apply_complexStructure`.
* It is invertible since transport is a linear equivalence of fibres.
* It solves the linear equation `D_s V + A V = 0` along each line, by
  `CovariantDerivative.alongCurve_transportAlongCurve_add_eq_zero`; both theorems state this, so
  that the frame is known as a transport and not only by the properties above.
* It has period one in `t` since the lines at `t` and `t + 1`, the structures along them and the
  initial frames agree, so that the zero-order terms agree
  (`CovariantDerivative.complexLinearTermAlongCurve_congr`) and so do the transports
  (`CovariantDerivative.transportAlongCurve_congr`).

When `F` is finite dimensional with `dim_ℝ E = 2 dim_ℂ F`, such a frame `ψ` along the loop at
`s = 0` exists (`SymplecticGeometry.exists_contMDiff_periodic_complexFrame_of_contMDiff_hom`), so
that a smooth complex frame along `u` of period one in `t` exists
(`SymplecticGeometry.exists_contMDiff_periodic_complexFrame_prod_of_finrank_eq`).

## Main results

* `SymplecticGeometry.exists_contMDiff_periodic_complexFrame_prod`: a smooth periodic complex
  frame along the loop `t ↦ u (0, t)` extends to a smooth complex frame along `u`, of period one
  in `t`, that solves the transport equation along each line of fixed `t`.
* `SymplecticGeometry.exists_contMDiff_periodic_complexFrame_prod_of_finrank_eq`: a smooth complex
  frame along `u`, of period one in `t` and solving the transport equation along each line of
  fixed `t`, exists when `dim_ℝ E = 2 dim_ℂ F`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  2nd ed., AMS Colloquium Publications 52 (2012), §3.1.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A periodic complex frame along a loop, transported along the lines of a family.** Let
`u : ℝ × ℝ → M` and complex structures `J z` on `T_(u z) M`, `J z ∘ J z = -1`, be such that
`z ↦ (u z, J z)` is smooth into the endomorphism bundle of `TM`, with `u (s, t + 1) = u (s, t)`
and `J (s, t + 1) = J (s, t)`. Let `F` be a complex normed space and `ψ t : F →L[ℝ] E` invertible
maps, of period one in `t`, such that `t ↦ (u (0, t), ψ t v)` is smooth into `TM` for each `v`
and `ψ t (i • v) = J (0, t) (ψ t v)`. Let `cov` be a smooth covariant derivative on `TM`. Then
there are invertible maps `Φ₀ z : F →L[ℝ] E` with `Φ₀ (0, t) = ψ t`, such that
`z ↦ (u z, Φ₀ z v)` is smooth into `TM` for each `v`, `Φ₀ (s, t + 1) = Φ₀ (s, t)` and
`Φ₀ z (i • v) = J z (Φ₀ z v)`, and such that along each line `r ↦ u (r, t)` the field
`r ↦ Φ₀ (r, t) v` solves `D_s V + A V = 0`, where `D_s` is `cov.alongCurve` and `A = -½ J ∘ D_s J`
is `cov.complexLinearTermAlongCurve`. So `Φ₀ (s, t)` is the transport of `ψ t` from `0` to `s`
along that line (`CovariantDerivative.transportAlongCurve_apply_of_alongCurve_add_eq_zero`). The
manifold may have boundary or corners. -/
theorem exists_contMDiff_periodic_complexFrame_prod [T2Space M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {u : ℝ × ℝ → M} (hu : ∀ s t, u (s, t + 1) = u (s, t))
    {J : ∀ z, TangentSpace I (u z) →L[ℝ] TangentSpace I (u z)}
    (hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (u z) (J z)))
    (hJJ : ∀ z, (J z).comp (J z) = -ContinuousLinearMap.id ℝ (TangentSpace I (u z)))
    (hJp : ∀ s t, J (s, t + 1) = J (s, t))
    {ψ : ℝ → F →L[ℝ] E} (hψ : ∀ t, (ψ t).IsInvertible)
    (hψs : ∀ v, ContMDiff 𝓘(ℝ) I.tangent ∞ fun t ↦ (⟨u (0, t), ψ t v⟩ : TangentBundle I M))
    (hψp : Function.Periodic ψ 1) (hψJ : ∀ t v, ψ t (Complex.I • v) = J (0, t) (ψ t v)) :
    ∃ Φ₀ : ℝ × ℝ → F →L[ℝ] E, (∀ t, Φ₀ (0, t) = ψ t) ∧ (∀ z, (Φ₀ z).IsInvertible) ∧
      (∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun z ↦ (⟨u z, Φ₀ z v⟩ : TangentBundle I M)) ∧
      (∀ s t, Φ₀ (s, t + 1) = Φ₀ (s, t)) ∧ (∀ z v, Φ₀ z (Complex.I • v) = J z (Φ₀ z v)) ∧
      ∀ t v s, cov.alongCurve (fun r ↦ u (r, t)) (fun r ↦ Φ₀ (r, t) v) s +
        cov.complexLinearTermAlongCurve ⟨fun r ↦ u (r, t),
          ((contMDiff_proj _).comp hJ).comp (contMDiff_id.prodMk_space contMDiff_const)⟩
          (fun r ↦ J (r, t)) s (Φ₀ (s, t) v) = 0 := by
  have hu' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u := (contMDiff_proj _).comp hJ
  have hι (t : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun r : ℝ ↦ (r, t) :=
    contMDiff_id.prodMk_space contMDiff_const
  -- The lines `s ↦ u (s, t)`, the structures along them, and the zero-order term.
  let γ : ℝ → C^∞⟮𝓘(ℝ), ℝ; I, M⟯ := fun t ↦ ⟨fun s ↦ u (s, t), hu'.comp (hι t)⟩
  let A : ∀ z, TangentSpace I (u z) →L[ℝ] TangentSpace I (u z) := fun z ↦
    cov.complexLinearTermAlongCurve (γ z.2) (fun s ↦ J (s, z.2)) z.1
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun z ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (u z) (A z)) :=
    CovariantDerivative.contMDiff_complexLinearTermAlongCurve_fst cov γ (J := fun t s ↦ J (s, t)) hJ
  have hAt (t : ℝ) : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (γ t s) (A (s, t))) :=
    hA.comp (hι t)
  -- The transport from `0` to `s` along the line at `t`.
  let T : ∀ z : ℝ × ℝ, TangentSpace I (u (0, z.2)) ≃L[ℝ] TangentSpace I (u z) := fun z ↦
    cov.transportAlongCurve (γ z.2).contMDiff (hAt z.2) 0 z.1
  refine ⟨fun z ↦ (T z : TangentSpace I (u (0, z.2)) →L[ℝ] TangentSpace I (u z)).comp (ψ z.2),
    fun t ↦ ?_, fun z ↦ ?_, fun v ↦ ?_, fun s t ↦ ?_, fun ⟨s, t⟩ v ↦ ?_, fun t v s ↦ ?_⟩
  · ext v
    exact CovariantDerivative.transportAlongCurve_apply_self cov (γ t).contMDiff (hAt t) 0 (ψ t v)
  · exact ContinuousLinearMap.isInvertible_equiv_comp.2 (hψ z.2)
  · exact CovariantDerivative.contMDiff_transportAlongCurve_prod cov hu' hA 0 (hψs v)
  · ext v
    -- The middle space of the composite is `TangentSpace I _`, which is `E` only up to unfolding,
    -- so `ContinuousLinearMap.comp_apply` does not rewrite it; `change` unfolds it.
    change T (s, t + 1) (ψ (t + 1) v) = T (s, t) (ψ t v)
    rw [hψp t]
    exact CovariantDerivative.transportAlongCurve_congr cov _ _ (hAt (t + 1)) (hAt t)
      (funext fun r ↦ hu r t)
      (CovariantDerivative.complexLinearTermAlongCurve_congr cov (c₁ := γ (t + 1)) (c₂ := γ t)
        (ContMDiffMap.ext fun r ↦ hu r t) (funext fun r ↦ hJp r t)) 0 s (ψ t v)
  · have hJt (r : ℝ) : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E))
        (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ t r) (J (r, t))) r :=
      ((hJ.comp (hι t)) r).mdifferentiableAt (by simp)
    -- The middle space of the composite is `TangentSpace I _`, which is `E` only up to unfolding,
    -- so `ContinuousLinearMap.comp_apply` does not rewrite it; `change` unfolds it.
    change T (s, t) (ψ t (Complex.I • v)) = J (s, t) (T (s, t) (ψ t v))
    rw [hψJ]
    exact CovariantDerivative.transportAlongCurve_apply_complexStructure cov (γ t) (hAt t)
      (J := fun r ↦ J (r, t)) hJt (fun r ↦ hJJ (r, t)) (fun _ ↦ rfl) 0 s (ψ t v)
  · exact CovariantDerivative.alongCurve_transportAlongCurve_add_eq_zero cov (γ t).contMDiff
      (hAt t) 0 (ψ t v) s

/-- **Smooth periodic complex frames along a two-parameter family.** Let `u : ℝ × ℝ → M` and
complex structures `J z` on `T_(u z) M`, `J z ∘ J z = -1`, be such that `z ↦ (u z, J z)` is smooth
into the endomorphism bundle of `TM`, with `u (s, t + 1) = u (s, t)` and
`J (s, t + 1) = J (s, t)`. Let `F` be a finite-dimensional complex normed space with
`dim_ℝ E = 2 dim_ℂ F`, and `cov` a smooth covariant derivative on `TM`. Then there are invertible
maps `Φ₀ z : F →L[ℝ] E` such that `z ↦ (u z, Φ₀ z v)` is smooth into `TM` for each `v`,
`Φ₀ (s, t + 1) = Φ₀ (s, t)` and `Φ₀ z (i • v) = J z (Φ₀ z v)`, and such that along each line
`r ↦ u (r, t)` the field `r ↦ Φ₀ (r, t) v` solves `D_s V + A V = 0`, for `D_s = cov.alongCurve`
and `A = -½ J ∘ D_s J = cov.complexLinearTermAlongCurve`. The manifold may have boundary or
corners. -/
theorem exists_contMDiff_periodic_complexFrame_prod_of_finrank_eq [T2Space M]
    [FiniteDimensional ℂ F] (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {u : ℝ × ℝ → M} (hu : ∀ s t, u (s, t + 1) = u (s, t))
    {J : ∀ z, TangentSpace I (u z) →L[ℝ] TangentSpace I (u z)}
    (hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (u z) (J z)))
    (hJJ : ∀ z, (J z).comp (J z) = -ContinuousLinearMap.id ℝ (TangentSpace I (u z)))
    (hJp : ∀ s t, J (s, t + 1) = J (s, t)) :
    ∃ Φ₀ : ℝ × ℝ → F →L[ℝ] E, (∀ z, (Φ₀ z).IsInvertible) ∧
      (∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun z ↦ (⟨u z, Φ₀ z v⟩ : TangentBundle I M)) ∧
      (∀ s t, Φ₀ (s, t + 1) = Φ₀ (s, t)) ∧ (∀ z v, Φ₀ z (Complex.I • v) = J z (Φ₀ z v)) ∧
      ∀ t v s, cov.alongCurve (fun r ↦ u (r, t)) (fun r ↦ Φ₀ (r, t) v) s +
        cov.complexLinearTermAlongCurve ⟨fun r ↦ u (r, t),
          ((contMDiff_proj _).comp hJ).comp (contMDiff_id.prodMk_space contMDiff_const)⟩
          (fun r ↦ J (r, t)) s (Φ₀ (s, t) v) = 0 := by
  obtain ⟨ψ, hψ, hψp, hψs, hψJ⟩ := exists_contMDiff_periodic_complexFrame_of_contMDiff_hom
    (F := F) hdim (γ := fun t ↦ u (0, t)) (fun t ↦ hu 0 t) (J := fun t ↦ J (0, t))
    (hJ.comp (contMDiff_const.prodMk_space contMDiff_id)) (fun t ↦ hJp 0 t) (fun t ↦ hJJ (0, t))
  obtain ⟨Φ₀, -, hΦ⟩ :=
    exists_contMDiff_periodic_complexFrame_prod cov hu hJ hJJ hJp hψ hψs hψp hψJ
  exact ⟨Φ₀, hΦ⟩

end SymplecticGeometry

end
