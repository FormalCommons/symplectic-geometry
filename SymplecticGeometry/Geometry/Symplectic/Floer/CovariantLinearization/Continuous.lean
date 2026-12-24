/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Continuous
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Family
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Topology.VectorBundle.Section

/-!
# Continuity of the covariant linearization along a map

Tau Ceti's `TauCeti.SmoothTwoForm.floerLinearization` is the covariant linearization

`D_u ξ = ∇_s ξ - ∇_ξ X_Ks + (∇_ξ J)(∂_t u - X_Kt) + J (∇_t ξ - ∇_ξ X_Kt)`

of the Floer operator at a map `u : ℝ × ℝ → M`, applied to a vector field `ξ` along `u`, for a
connection `∇` on `TM`. This file shows that `z ↦ D_u ξ (z)` is a continuous vector field along
`u`, that is, a continuous map into the tangent bundle, when `∇` is continuous, `z ↦ ξ z` is `C¹`
as a map into the tangent bundle (so that `u` is `C¹` too), and the coefficients `J`, `X_Ks` and
`X_Kt` are jointly `C¹` in the point of the domain and the point of `M`. No Floer equation and no
nondegeneracy of `ω` are assumed.

Each term is continuous by a result of the library: the covariant derivatives along the
coordinate lines by `CovariantDerivative.continuous_alongCurve_fst` and
`CovariantDerivative.continuous_alongCurve_snd`, the terms `∇_ξ X_K` by
`CovariantDerivative.continuous_family_apply`, and the term `∇_ξ J` by the same lemma for the
connection that `∇` induces on the endomorphism bundle, which is continuous by
`CovariantDerivative.contMDiff_hom_of_le`. The rest are sums, differences and applications of
continuous endomorphism fields to continuous vector fields along `u`.

## Main results

* `TauCeti.SmoothTwoForm.continuous_floerLinearization_tangentBundle`: the covariant linearization
  is a continuous vector field along `u`.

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
      (⟨u z, ω.floerLinearization cov J Ks Kt u ξ z⟩ : TangentBundle I M) := by
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := (contMDiff_proj (TangentSpace I)).comp hξ
  have hgraph : Continuous fun z : ℝ × ℝ ↦ (z, u z) := continuous_id.prodMk hu.continuous
  -- The velocity `∂_t u` of the second coordinate lines, as a map into the tangent bundle.
  have hvel : Continuous fun z ↦
      (⟨u z, curveVelocity I (fun t ↦ u (z.1, t)) z.2⟩ : TangentBundle I M) := by
    have h := (hu.continuous_tangentMap le_rfl).comp
      (contMDiff_tangentBundle_mk_const ((0, 1) : ℝ × ℝ) (n := 0)).continuous
    refine h.congr fun z ↦ ?_
    have hz : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ ↦ (fun s t ↦ u (s, t)) p.1 p.2)
        (z.1, z.2) := (hu z).mdifferentiableAt one_ne_zero
    simp only [Function.comp_apply, tangentMap]
    rw [curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t)) hz]
  -- The terms `∇_ξ X_K` and `∇_ξ J`.
  have hXs : Continuous fun z ↦ (⟨u z, cov (ω.hamiltonianVectorField (Ks z)) (u z) (ξ z)⟩ :
      TangentBundle I M) :=
    cov.continuous_family_apply (X := fun z ↦ ω.hamiltonianVectorField (Ks z)) hKs
      hξ.continuous
  have hXt : Continuous fun z ↦ (⟨u z, cov (ω.hamiltonianVectorField (Kt z)) (u z) (ξ z)⟩ :
      TangentBundle I M) :=
    cov.continuous_family_apply (X := fun z ↦ ω.hamiltonianVectorField (Kt z)) hKt
      hξ.continuous
  have hDJ := (cov.hom cov).continuous_family_apply hJ hξ.continuous
  have hJu : Continuous fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (u z) (J z (u z)) :=
    hJ.continuous.comp hgraph
  have hKtu : Continuous fun z ↦
      (⟨u z, ω.hamiltonianVectorField (Kt z) (u z)⟩ : TangentBundle I M) :=
    hKt.continuous.comp hgraph
  simp only [floerLinearization_def]
  refine (((cov.continuous_alongCurve_fst hξ).sub_totalSpace ℝ hXs).add_totalSpace ℝ
    (hDJ.clm_bundle_apply (hvel.sub_totalSpace ℝ hKtu))).add_totalSpace ℝ
    (hJu.clm_bundle_apply ((cov.continuous_alongCurve_snd hξ).sub_totalSpace ℝ hXt))

end TauCeti.SmoothTwoForm

end
