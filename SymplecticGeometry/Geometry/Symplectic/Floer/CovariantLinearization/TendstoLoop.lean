/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Family
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AlongCurve
import SymplecticGeometry.Topology.VectorBundle.Tendsto
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# The covariant linearization under `C¹` convergence of loops

Tau Ceti's `TauCeti.SmoothTwoForm.floerLinearization` is the covariant linearization

`D_u ξ = ∇_s ξ - ∇_ξ X_Ks + (∇_ξ J)(∂_t u - X_Kt) + J (∇_t ξ - ∇_ξ X_Kt)`

of the Floer operator at a map `u : ℝ × ℝ → M`, applied to a vector field `ξ` along `u`, for a
connection `∇` on `TM`. This file shows that it passes to `C¹` limits of loops: if the loops of
the cylinder `z ↦ (u z, ξ z)` in `TM` converge in `C¹` to a loop `t ↦ (γ t, η t)`, in the sense
of `Floer.TendstoLoopC1 I.tangent`, as `s` runs along a filter `l`, and near the line of times
`t₀` the coefficients are eventually those of a family `J' t`, `Ks' t`, `Kt' t` that depends on
`t` alone, then `D_u ξ (s, t)` tends to the covariant linearization of the stationary cylinder
`(s, t) ↦ (γ t, η t)` at `(0, t₀)`, in `TM`, jointly as `s` runs along `l` and `t → t₀`.

The proof follows that of `TauCeti.SmoothTwoForm.contMDiff_floerLinearization_tangentBundle`
term by term, with limits in place of `C^n` regularity. The covariant derivatives along the
coordinate lines converge by `Floer.TendstoLoopC1.tendsto_alongCurve_fst` and
`Floer.TendstoLoopC1.tendsto_alongCurve_snd`, and the velocity `∂_t u` by
`Floer.TendstoLoopC1.tendsto_tangentBundle` applied to the base loops
(`Floer.TendstoLoopC1.of_tangentBundle`). The remaining terms are continuous functions of the
time `t` and of the point `(u z, ξ z)` of `TM` (`CovariantDerivative.continuous_family_apply`,
with the time and the point of `TM` as parameter), composed with the convergence of
`(t, (u z, ξ z))`. The terms are put together by the filter versions of the fibrewise operations,
`Filter.Tendsto.add_totalSpace` and Tau Ceti's `Bundle.tendsto_mk_sub` and
`Bundle.tendsto_mk_clm_apply`.

## Main results

* `SymplecticGeometry.Floer.TendstoLoopC1.tendsto_floerLinearization`: the covariant
  linearization converges to that of the stationary cylinder over the limit loop.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1 (the linearized operator along a map).
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator at
  a stationary solution).
-/

public section

open Bundle CovariantDerivative Filter TauCeti TauCeti.Manifold
open scoped Manifold Topology

namespace SymplecticGeometry.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]

/-- **The covariant linearization passes to `C¹` limits of loops.** Let `∇` be a continuous
connection on `TM`, `z ↦ (u z, ξ z)` a `C¹` cylinder in `TM` and `t ↦ (γ t, η t)` a `C¹` loop in
`TM`, such that the loops of the cylinder converge to that loop in `C¹` in the charts of `TM`, as
`s` runs along `l`. Let `J' t` be a family of endomorphism fields of `TM` and `Ks' t`, `Kt' t`
families of functions on `M`, such that `(t, y) ↦ J' t y` is `C¹` into the endomorphism bundle
and the Hamiltonian vector fields `(t, y) ↦ X_{Ks' t}(y)` and `(t, y) ↦ X_{Kt' t}(y)` of `ω` are
`C¹` into `TM`. If the coefficients `J`, `Ks` and `Kt` agree with `J'`, `Ks'` and `Kt'` at
`(s, t)` for `s` far out along `l` and `t` near `t₀`, then `D_u ξ (s, t)` tends, in `TM`, to the
covariant linearization at `(0, t₀)` of the stationary cylinder `(s, t) ↦ (γ t, η t)` with the
coefficients `J' t`, `Ks' t` and `Kt' t`. -/
theorem TendstoLoopC1.tendsto_floerLinearization (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 0]
    {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
    {J' : ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks' Kt' : ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)} {γ : ℝ → M}
    {η : ∀ t, TangentSpace I (γ t)} {l : Filter ℝ} {t₀ : ℝ}
    (h : TendstoLoopC1 I.tangent (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, η t⟩) l)
    (hU : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M)))
    (hX : ContMDiff 𝓘(ℝ) I.tangent 1 (fun t ↦ (⟨γ t, η t⟩ : TangentBundle I M)))
    (hJ : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2 (J' q.1 q.2)))
    (hKs : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (Ks' q.1) q.2⟩ : TangentBundle I M)))
    (hKt : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (Kt' q.1) q.2⟩ : TangentBundle I M)))
    (hJeq : ∀ᶠ p in l ×ˢ 𝓝 t₀, J p = J' p.2) (hKseq : ∀ᶠ p in l ×ˢ 𝓝 t₀, Ks p = Ks' p.2)
    (hKteq : ∀ᶠ p in l ×ˢ 𝓝 t₀, Kt p = Kt' p.2) :
    Tendsto (fun p : ℝ × ℝ ↦
        (⟨u p, ω.floerLinearization cov J Ks Kt u ξ p⟩ : TangentBundle I M)) (l ×ˢ 𝓝 t₀)
      (𝓝 ⟨γ t₀, ω.floerLinearization cov (fun z ↦ J' z.2) (fun z ↦ Ks' z.2)
        (fun z ↦ Kt' z.2) (fun z ↦ γ z.2) (fun w ↦ η w.2) (0, t₀)⟩) := by
  -- The time and the point of `TM` converge.
  have hpt : Tendsto (fun p : ℝ × ℝ ↦ (p.2, (⟨u p, ξ p⟩ : TangentBundle I M))) (l ×ˢ 𝓝 t₀)
      (𝓝 (t₀, ⟨γ t₀, η t₀⟩)) :=
    tendsto_snd.prodMk_nhds (h.tendsto hX.continuous.continuousAt)
  -- The terms that depend only on the time and the point of `TM` are continuous functions of
  -- them.
  have hlift {K : ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, ω.hamiltonianVectorField (K q.1) q.2⟩ : TangentBundle I M))) :
      Continuous fun q : ℝ × TangentBundle I M ↦ (⟨q.2.proj,
        cov (ω.hamiltonianVectorField (K q.1)) q.2.proj q.2.snd⟩ : TangentBundle I M) :=
    cov.continuous_family_apply (J := 𝓘(ℝ).prod I.tangent)
      (X := fun q : ℝ × TangentBundle I M ↦ ω.hamiltonianVectorField (K q.1))
      (hK.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)) continuous_snd
  have hDJ := (cov.hom cov).continuous_family_apply (J := 𝓘(ℝ).prod I.tangent)
    (X := fun q : ℝ × TangentBundle I M ↦ J' q.1)
    (hJ.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)) continuous_snd
  have hbase : Continuous fun q : ℝ × TangentBundle I M ↦ (q.1, q.2.proj) :=
    continuous_fst.prodMk ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd)
  have hJu : Continuous fun q : ℝ × TangentBundle I M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2.proj (J' q.1 q.2.proj) :=
    hJ.continuous.comp hbase
  have hKtu : Continuous fun q : ℝ × TangentBundle I M ↦
      (⟨q.2.proj, ω.hamiltonianVectorField (Kt' q.1) q.2.proj⟩ : TangentBundle I M) :=
    hKt.continuous.comp hbase
  -- The velocity `∂_t u`.
  have hvel := (h.of_tangentBundle (hU.mdifferentiable one_ne_zero)
    (hX.mdifferentiable one_ne_zero)).tendsto_tangentBundle
    ((contMDiff_proj (TangentSpace I)).comp hU) ((contMDiff_proj (TangentSpace I)).comp hX) t₀
  have hlim := ((Bundle.tendsto_mk_sub ℝ (h.tendsto_alongCurve_fst cov hU hX t₀)
    (((hlift hKs).tendsto _).comp hpt)).add_totalSpace ℝ
    (Bundle.tendsto_mk_clm_apply ((hDJ.tendsto _).comp hpt)
      (Bundle.tendsto_mk_sub ℝ hvel ((hKtu.tendsto _).comp hpt)))).add_totalSpace ℝ
    (Bundle.tendsto_mk_clm_apply ((hJu.tendsto _).comp hpt)
      (Bundle.tendsto_mk_sub ℝ (h.tendsto_alongCurve_snd cov hU hX t₀)
        (((hlift hKt).tendsto _).comp hpt)))
  simp only [SmoothTwoForm.floerLinearization_def, alongCurve_const_const]
  refine hlim.congr' ?_
  filter_upwards [hJeq, hKseq, hKteq] with p hJp hKsp hKtp
  simp [hJp, hKsp, hKtp]

end SymplecticGeometry.Floer

end
