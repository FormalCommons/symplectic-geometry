/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Continuous
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Family
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Regularity of the covariant linearization along a map

Tau Ceti's `TauCeti.SmoothTwoForm.floerLinearization` is the covariant linearization

`D_u ξ = ∇_s ξ - ∇_ξ X_Ks + (∇_ξ J)(∂_t u - X_Kt) + J (∇_t ξ - ∇_ξ X_Kt)`

of the Floer operator at a map `u : ℝ × ℝ → M`, applied to a vector field `ξ` along `u`, for a
connection `∇` on `TM`. This file shows that `z ↦ D_u ξ (z)` is a `C^n` vector field along `u`,
that is, a `C^n` map into the tangent bundle, when `∇` is `C^n`, `z ↦ ξ z` is `C^(n+1)` as a map
into the tangent bundle (so that `u` is `C^(n+1)` too), and the coefficients `J`, `X_Ks` and
`X_Kt` are jointly `C^(n+1)` in the point of the domain and the point of `M`. The case `n = 0` is
continuity. No Floer equation and no nondegeneracy of `ω` are assumed.

Each term is `C^n` by a result of the library: the covariant derivatives along the coordinate
lines by `CovariantDerivative.contMDiff_alongCurve_fst` and
`CovariantDerivative.contMDiff_alongCurve_snd`, the terms `∇_ξ X_K` by
`CovariantDerivative.contMDiff_family_apply`, and the term `∇_ξ J` by the same lemma for the
connection that `∇` induces on the endomorphism bundle, which is `C^n` by
`CovariantDerivative.contMDiff_hom_of_le`. The rest are sums, differences and applications of
`C^n` endomorphism fields to `C^n` vector fields along `u`.

## Main results

* `TauCeti.SmoothTwoForm.contMDiff_floerLinearization_tangentBundle`: the covariant linearization
  is a `C^n` vector field along `u`.
* `TauCeti.SmoothTwoForm.continuous_floerLinearization_tangentBundle`: its case `n = 0`,
  continuity.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1 (the linearized operator along a map).
-/

public section

open Bundle CovariantDerivative TauCeti.Manifold
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]

/-- **Regularity of the covariant linearization along a map.** Let `∇` be a `C^n` connection on
`TM`, `u : ℝ × ℝ → M` a map and `ξ` a vector field along `u` such that `z ↦ (u z, ξ z)` is
`C^(n+1)` into the tangent bundle. Let `J` be a family of endomorphism fields of `TM`, and `Ks`,
`Kt` families of functions on `M`, such that `(z, y) ↦ J z y` is `C^(n+1)` into the endomorphism
bundle and the Hamiltonian vector fields `(z, y) ↦ X_{Ks z}(y)` and `(z, y) ↦ X_{Kt z}(y)` of `ω`
are `C^(n+1)` into the tangent bundle. Then `z ↦ D_u ξ (z)` is `C^n` as a map into the tangent
bundle. -/
theorem contMDiff_floerLinearization_tangentBundle {n : WithTop ℕ∞} [ENat.LEInfty n]
    (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov n]
    {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)}
    (hJ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (n + 1)
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2 (J q.1 q.2)))
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent (n + 1)
      (fun q : (ℝ × ℝ) × M ↦ (⟨q.2, ω.hamiltonianVectorField (Ks q.1) q.2⟩ : TangentBundle I M)))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent (n + 1)
      (fun q : (ℝ × ℝ) × M ↦ (⟨q.2, ω.hamiltonianVectorField (Kt q.1) q.2⟩ : TangentBundle I M)))
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (n + 1) fun z ↦ TotalSpace.mk' E (u z) (ξ z)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent n fun z ↦
      (⟨u z, ω.floerLinearization cov J Ks Kt u ξ z⟩ : TangentBundle I M) := by
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (n + 1) u := (contMDiff_proj (TangentSpace I)).comp hξ
  have hgraph : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod I) n fun z : ℝ × ℝ ↦ (z, u z) :=
    contMDiff_id.prodMk (hu.of_le le_self_add)
  have hξn := hξ.of_le le_self_add
  -- The velocity `∂_t u` of the second coordinate lines, as a map into the tangent bundle.
  have hvel : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent n fun z ↦
      (⟨u z, curveVelocity I (fun t ↦ u (z.1, t)) z.2⟩ : TangentBundle I M) :=
    fun z ↦ (hu z).contMDiffAt_curveVelocity_snd (f := fun s t ↦ u (s, t)) le_rfl
  -- The terms `∇_ξ X_K` and `∇_ξ J`.
  have hXs := cov.contMDiff_family_apply (X := fun z ↦ ω.hamiltonianVectorField (Ks z)) hKs hξn
  have hXt := cov.contMDiff_family_apply (X := fun z ↦ ω.hamiltonianVectorField (Kt z)) hKt hξn
  have hDJ := (cov.hom cov).contMDiff_family_apply hJ hξn
  have hJu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun z ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (u z)
        (J z (u z)) :=
    (hJ.of_le le_self_add).comp hgraph
  have hKtu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent n fun z ↦
      (⟨u z, ω.hamiltonianVectorField (Kt z) (u z)⟩ : TangentBundle I M) :=
    (hKt.of_le le_self_add).comp hgraph
  simp only [floerLinearization_def]
  exact (((cov.contMDiff_alongCurve_fst hξ).sub_sectionAlong hXs).add_sectionAlong
    (hDJ.clm_bundle_apply (hvel.sub_sectionAlong hKtu))).add_sectionAlong
    (hJu.clm_bundle_apply ((cov.contMDiff_alongCurve_snd hξ).sub_sectionAlong hXt))

/-- **Continuity of the covariant linearization along a map.** Let `∇` be a continuous connection
on `TM`, `u : ℝ × ℝ → M` a map and `ξ` a vector field along `u` such that `z ↦ (u z, ξ z)` is `C¹`
into the tangent bundle. Let `J` be a family of endomorphism fields of `TM`, and `Ks`, `Kt`
families of functions on `M`, such that `(z, y) ↦ J z y` is `C¹` into the endomorphism bundle and
the Hamiltonian vector fields `(z, y) ↦ X_{Ks z}(y)` and `(z, y) ↦ X_{Kt z}(y)` of `ω` are `C¹`
into the tangent bundle. Then `z ↦ D_u ξ (z)` is continuous as a map into the tangent bundle. -/
theorem continuous_floerLinearization_tangentBundle (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 0]
    {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)}
    (hJ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2 (J q.1 q.2)))
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1
      (fun q : (ℝ × ℝ) × M ↦ (⟨q.2, ω.hamiltonianVectorField (Ks q.1) q.2⟩ : TangentBundle I M)))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1
      (fun q : (ℝ × ℝ) × M ↦ (⟨q.2, ω.hamiltonianVectorField (Kt q.1) q.2⟩ : TangentBundle I M)))
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ TotalSpace.mk' E (u z) (ξ z)) :
    Continuous fun z ↦
      (⟨u z, ω.floerLinearization cov J Ks Kt u ξ z⟩ : TangentBundle I M) :=
  (contMDiff_floerLinearization_tangentBundle (n := 0) ω cov (by simpa using hJ)
    (by simpa using hKs) (by simpa using hKt) (by simpa using hξ)).continuous

end TauCeti.SmoothTwoForm

end
