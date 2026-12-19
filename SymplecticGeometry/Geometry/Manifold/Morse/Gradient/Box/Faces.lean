/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.ODE.ExponentialDichotomy
import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization
import TauCeti.Topology.Algebra.Module.BilinearForm
import SymplecticGeometry.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.Analysis.ODE.LyapunovBilinForm
import SymplecticGeometry.Geometry.Manifold.Riemannian.Gradient.Basic
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart

/-!
# The face inequalities of a box at a critical point

Let `a` be a nondegenerate critical point of a `C²` function `f` on a manifold modelled on a
finite-dimensional real space `E`, `g` a smooth Riemannian metric, `A` the chart derivative at `a`
of `-∇f` and `P` a projection giving an exponential dichotomy of `A`, so that the range of `P` is
the stable subspace of `A` and its kernel the unstable one. Let `q` be a chart at `a` with
`q a = 0` whose derivative at `a`, read in the extended chart at `a`, is the identity, such as the
chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`. Measure the two
components `P z` and `(1 - P) z` of a point `z` by arbitrary norms on the range and on the kernel
of `P`, given as `‖L₁ (P z)‖` and `‖L₂ ((1 - P) z)‖` for continuous linear maps `L₁`, `L₂` that
are injective there. This file shows that for some `r₀ > 0` and `δ > 0`, and every
`0 < r ≤ r₀`, the value of `f` at `q.symm z` is above `f a` when the first component has size `r`
and the second at most `δ * r`, and below `f a` when the second has size `r` and the first at most
`δ * r`. These are the entrance and exit faces of the box `{‖L₁ (P z)‖ ≤ r, ‖L₂ ((1-P) z)‖ ≤ r}`,
near the stable and the unstable factor.

The argument is the second-order Taylor expansion of `f ∘ q.symm` at `0`. The second derivative
`H` of `f` read in the extended chart at `a` is positive definite on the range of `P`
(`IsManifoldNondegenerateCriticalPoint.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_neg_mgradient`):
the Hessian of `-f` is a Lyapunov form of `A`, so it is negative definite on the stable subspace
(`ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace`). Since `q` is tangent to the extended
chart at `a`, `f (q.symm z) - f a = H z z / 2 + o(‖z‖²)`
(`ContDiffAt.isLittleO_comp_sub_sub_fderiv_fderiv`, from Tau Ceti's
`ContDiffAt.isLittleO_sub_taylor_two`). On the entrance face the quadratic term is at least a
fixed multiple of `r²` once `δ` is small
(`Asymptotics.IsLittleO.exists_pos_forall_pos_of_mul_norm_sq_le`).
The exit face is the entrance face for `-f`, `-A` and `1 - P`.

## Main declarations

* `SymplecticGeometry.exists_pos_forall_lt_comp_symm_and_comp_symm_lt`: the face inequalities.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (boxes at the critical points, there in Morse charts for
  a metric that is Euclidean there; here for any metric).
-/

public section

open Asymptotics Bundle Filter Function Metric NormedSpace Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A positive quadratic term on a face, at second order.** Let `Φ z - B z z = o(‖z‖²)` at `0`,
for a continuous bilinear form `B` with `c * ‖P z‖ ^ 2 ≤ B (P z) (P z)` for a continuous linear
map `P` and some `c > 0`. Let `ν₁`, `ν₂` measure `P z` and `(1 - P) z` up to a constant `C`:
`ν₁ z ≤ C * ‖P z‖`, `‖P z‖ ≤ C * ν₁ z` and `‖(1 - P) z‖ ≤ C * ν₂ z`. Then there are `r₀ > 0` and
`δ > 0` with `0 < Φ z` whenever `ν₁ z = r` and `ν₂ z ≤ δ * r` for some `0 < r ≤ r₀`. -/
theorem _root_.Asymptotics.IsLittleO.exists_pos_forall_pos_of_mul_norm_sq_le {Φ : E → ℝ}
    {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hΦ : (fun z ↦ Φ z - B z z) =o[𝓝 0] fun z ↦ ‖z‖ ^ 2) {P : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hB : ∀ z, c * ‖P z‖ ^ 2 ≤ B (P z) (P z)) {ν₁ ν₂ : E → ℝ} {C : ℝ} (hC : 0 < C)
    (h₁ : ∀ z, ν₁ z ≤ C * ‖P z‖) (h₁' : ∀ z, ‖P z‖ ≤ C * ν₁ z)
    (h₂ : ∀ z, ‖(1 - P) z‖ ≤ C * ν₂ z) :
    ∃ r₀ > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ z, ν₁ z = r → ν₂ z ≤ δ * r → 0 < Φ z := by
  set b := ‖B‖ + 1
  set δ := min 1 (c / (6 * b * C ^ 4))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδc : 6 * b * C ^ 4 * δ ≤ c := by
    have := min_le_right 1 (c / (6 * b * C ^ 4))
    rwa [le_div_iff₀' (by positivity)] at this
  set ε := c / (16 * C ^ 4)
  have hε : 0 < ε := by positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΦ.def hε)
  refine ⟨ρ / (4 * C), by positivity, δ, hδ, fun r hr hrρ z hz1 hz2 ↦ ?_⟩
  set u := P z
  set v := (1 - P) z
  have hzuv : z = u + v := by simp [u, v]
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  have hur : r ≤ C * ‖u‖ := hz1 ▸ h₁ z
  have hur' : ‖u‖ ≤ C * r := hz1 ▸ h₁' z
  have hvr : ‖v‖ ≤ C * (δ * r) := (h₂ z).trans (by gcongr)
  have hvr' : ‖v‖ ≤ C * r := hvr.trans (by gcongr; nlinarith)
  have hzr : ‖z‖ ≤ 2 * C * r := by
    rw [hzuv]
    linarith [norm_add_le u v]
  have hzρ : ‖z‖ < ρ := by
    have : 2 * C * r ≤ ρ / 2 := by
      rw [le_div_iff₀' (by positivity)] at hrρ
      linarith
    linarith
  have hrem := hball z (mem_ball_zero_iff.2 hzρ)
  simp only [Real.norm_eq_abs, abs_pow, abs_norm] at hrem
  -- The cross terms are at most `3 * b * C ^ 2 * δ * r ^ 2`.
  have hsplit : B z z = B u u + B u v + B v z := by
    have e1 : B (u + v) z = B u z + B v z := by simp
    have e2 : B u (u + v) = B u u + B u v := by simp
    rw [← hzuv] at e1 e2
    rw [e1, e2]
  have huv : |B u v| ≤ b * (C * r) * (C * (δ * r)) :=
    calc |B u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
          rw [← Real.norm_eq_abs]; exact B.le_opNorm₂ u v
      _ ≤ b * (C * r) * (C * (δ * r)) := by gcongr; linarith
  have hvz : |B v z| ≤ b * (C * (δ * r)) * (2 * C * r) :=
    calc |B v z| ≤ ‖B‖ * ‖v‖ * ‖z‖ := by
          rw [← Real.norm_eq_abs]; exact B.le_opNorm₂ v z
      _ ≤ b * (C * (δ * r)) * (2 * C * r) := by gcongr; linarith
  have hcu : c * r ^ 2 ≤ C ^ 2 * B u u := by
    have h1 : r ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hr.le hur 2
    have h2 := hB z
    nlinarith [sq_nonneg C]
  have hcross : C ^ 2 * (3 * b * C ^ 2 * δ * r ^ 2) ≤ c * r ^ 2 / 2 := by
    have : C ^ 2 * (3 * b * C ^ 2 * δ * r ^ 2) = (6 * b * C ^ 4 * δ) * r ^ 2 / 2 := by ring
    rw [this]
    gcongr
  have hremC : C ^ 2 * (ε * ‖z‖ ^ 2) ≤ c * r ^ 2 / 4 := by
    have hz2 : ‖z‖ ^ 2 ≤ 4 * C ^ 2 * r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg z) hzr 2
      nlinarith
    have : C ^ 2 * (ε * (4 * C ^ 2 * r ^ 2)) = c * r ^ 2 / 4 := by
      simp only [ε]; field_simp; ring
    rw [← this]
    gcongr
  have hC2 : 0 < C ^ 2 := by positivity
  have key : 0 < C ^ 2 * Φ z := by
    have hΦ' : B z z - ε * ‖z‖ ^ 2 ≤ Φ z := by linarith [neg_abs_le (Φ z - B z z)]
    have hBzz : B u u - 3 * b * C ^ 2 * δ * r ^ 2 ≤ B z z := by
      rw [hsplit]
      have : b * (C * r) * (C * (δ * r)) + b * (C * (δ * r)) * (2 * C * r) =
          3 * b * C ^ 2 * δ * r ^ 2 := by ring
      linarith [neg_abs_le (B u v), neg_abs_le (B v z)]
    have hr2 : 0 < c * r ^ 2 := by positivity
    nlinarith
  exact pos_of_mul_pos_right key hC2.le

/-- **Second-order expansion through a map tangent to the identity.** Let `φ` be `C²` at `w₀`
with vanishing derivative there, and let `ψ` send `0` to `w₀` with derivative the identity at
`0`. Then `φ (ψ z) - φ w₀ - D²φ(w₀) z z / 2 = o(‖z‖²)` at `0`. -/
theorem _root_.ContDiffAt.isLittleO_comp_sub_sub_fderiv_fderiv {φ : E → ℝ} {w₀ : E}
    (hφ : ContDiffAt ℝ 2 φ w₀)
    (hφ' : fderiv ℝ φ w₀ = 0) {ψ : E → E}
    (hψ : HasFDerivAt ψ (ContinuousLinearMap.id ℝ E) 0) (hψ0 : ψ 0 = w₀) :
    (fun z ↦ φ (ψ z) - φ w₀ - (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ φ) w₀ z z) =o[𝓝 0]
      fun z ↦ ‖z‖ ^ 2 := by
  set H := fderiv ℝ (fderiv ℝ φ) w₀
  have hT : Tendsto ψ (𝓝 0) (𝓝 w₀) := hψ0 ▸ hψ.continuousAt.tendsto
  have hO : (fun z ↦ ψ z - w₀) =O[𝓝 0] fun z ↦ z := by
    simpa [hψ0] using hψ.isBigO_sub
  have hd : (fun z ↦ ψ z - w₀ - z) =o[𝓝 0] fun z ↦ z := by
    simpa [hψ0] using hψ.isLittleO
  -- The Taylor remainder of `φ` at `w₀`, along `ψ`.
  have h1 : (fun z ↦ φ (ψ z) - φ w₀ - fderiv ℝ φ w₀ (ψ z - w₀) -
      (2⁻¹ : ℝ) • H (ψ z - w₀) (ψ z - w₀)) =o[𝓝 0] fun z ↦ ‖z‖ ^ 2 :=
    (hφ.isLittleO_sub_taylor_two.comp_tendsto hT).trans_isBigO (hO.norm_norm.pow 2)
  -- The change of the quadratic term from `ψ z - w₀` to `z`.
  have hbil (T : E →L[ℝ] E →L[ℝ] ℝ) {d y : E → E} (hd : d =o[𝓝 0] fun z ↦ z)
      (hy : y =O[𝓝 0] fun z ↦ z) : (fun z ↦ T (d z) (y z)) =o[𝓝 0] fun z ↦ ‖z‖ ^ 2 := by
    have h : (fun z ↦ ‖d z‖ * ‖y z‖) =o[𝓝 0] fun z ↦ ‖z‖ * ‖z‖ :=
      hd.norm_norm.mul_isBigO hy.norm_norm
    refine (IsBigO.of_bound ‖T‖ (Eventually.of_forall fun z ↦ ?_)).trans_isLittleO
      (h.congr_right fun z ↦ (sq _).symm)
    simpa [mul_assoc] using T.le_opNorm₂ (d z) (y z)
  have h2 := hbil H hd hO
  have h3 := hbil H.flip hd (isBigO_refl _ _)
  refine ((h1.add ((h2.add h3).const_mul_left (2⁻¹ : ℝ)))).congr_left fun z ↦ ?_
  have e : H (ψ z - w₀ - z) (ψ z - w₀) + H.flip (ψ z - w₀ - z) z =
      H (ψ z - w₀) (ψ z - w₀) - H z z := by
    simp only [map_sub]
    simp
    ring
  rw [hφ']
  simp only [smul_eq_mul, e]
  simp
  ring

/-- A continuous linear map injective on the range of a continuous linear map `P` on a
finite-dimensional space is bounded below there: `m * ‖P v‖ ≤ ‖L (P v)‖` for some `m > 0`. -/
theorem _root_.ContinuousLinearMap.exists_pos_mul_norm_le_norm_apply_apply
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] E) (L : E →L[ℝ] F) (hL : ∀ v, L (P v) = 0 → P v = 0) :
    ∃ m > 0, ∀ v, m * ‖P v‖ ≤ ‖L (P v)‖ := by
  set V := LinearMap.range (P : E →ₗ[ℝ] E)
  set L' : V →ₗ[ℝ] F := (L : E →ₗ[ℝ] F).comp V.subtype
  have hker : LinearMap.ker L' = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun ⟨w, hw⟩ hw0 ↦ ?_
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
    exact Subtype.ext (hL v hw0)
  obtain ⟨K, hK, hKL⟩ := L'.exists_antilipschitzWith hker
  refine ⟨(K : ℝ)⁻¹, by positivity, fun v ↦ ?_⟩
  have h := ZeroHomClass.bound_of_antilipschitz L' hKL ⟨P v, LinearMap.mem_range_self _ v⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa [L'] using h

end SymplecticGeometry

namespace TauCeti.IsManifoldNondegenerateCriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {p : M}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))

/-- **The Hessian is positive definite on the stable subspace of the negative gradient.** For a
smooth Riemannian metric `g`, let `p` be a nondegenerate critical point of `f`, `A` the chart
derivative at `p` of `-∇f`, and `P` a projection giving an exponential dichotomy of `A`. Then the
second derivative of `f` read in the extended chart at `p` is positive definite on the range of
`P`: `c * ‖P v‖ ^ 2 ≤ D²(f ∘ φ⁻¹)(φ p) (P v) (P v)` for some `c > 0` and every `v`. -/
theorem exists_pos_mul_norm_sq_le_fderiv_fderiv_of_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∃ c > 0, ∀ v : E, c * ‖P v‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p)
        (P v) (P v) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  -- The negative gradient of `f` is the gradient of `-f`, which is gradient-like for `-f`.
  have hA' : A = sectionLinearization (F := E) 𝓘(ℝ, E) id (mgradient 𝓘(ℝ, E) (-f)) p :=
    ContinuousLinearMap.coe_injective <| by
      rw [hA, sectionLinearization_eq_vectorFieldChartDerivative,
        SymplecticGeometry.mgradient_neg']
  obtain ⟨c, hc, hcB⟩ :=
    (SymplecticGeometry.isGradientLike_mgradient g (-f)).exists_pos_mul_norm_sq_le_fderiv_fderiv
      hp.neg (mdifferentiableAt_mgradient hp.neg.contMDiffAt) hA'
  set e := extChartAt 𝓘(ℝ, E) p
  set H := fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p)
  have hneg : fderiv ℝ (fderiv ℝ ((-f) ∘ e.symm)) (e p) = -H := by
    have : fderiv ℝ ((-f) ∘ e.symm) = fun y ↦ -fderiv ℝ (f ∘ e.symm) y :=
      funext fun y ↦ fderiv_neg (f := f ∘ e.symm)
    rw [this]
    exact fderiv_neg (f := fderiv ℝ (f ∘ e.symm))
  -- `-H` is a Lyapunov form of `A`, so `H` is positive definite on its stable subspace.
  set V := LinearMap.range (P : E →ₗ[ℝ] E)
  have hpos (v : V) (hv : v ≠ 0) : 0 < H v v := by
    have hvs : (v : E) ∈ A.stableSubspace := by
      rw [← ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds hα hP hAP hs hu]
      exact v.property
    have h := ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace
      hp.neg.isSymmSndFDerivAt_comp_extChartAt_symm hc hcB hvs (by simpa using hv)
    rw [hneg] at h
    simpa using h
  obtain ⟨c', hc', hc'H⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ H.bilinearComp V.subtypeL V.subtypeL) continuousOn_const
    fun _ _ v hv ↦ by simpa using hpos v hv
  refine ⟨c', hc', fun v ↦ ?_⟩
  simpa using hc'H () rfl ⟨P v, LinearMap.mem_range_self _ v⟩

end TauCeti.IsManifoldNondegenerateCriticalPoint

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]

/-- The entrance face alone: `exists_pos_forall_lt_comp_symm_and_comp_symm_lt` for the face near
the stable factor. The exit face is this statement for `-f`, `-A` and `1 - P`. -/
private theorem exists_pos_forall_lt_comp_symm {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (haq : a ∈ q.source) (hqa : q a = 0)
    (hq : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) a a))
    (L₁ : E →L[ℝ] F₁) (L₂ : E →L[ℝ] F₂) (hL₁ : ∀ v, L₁ (P v) = 0 → P v = 0)
    (hL₂ : ∀ v, L₂ ((1 - P) v) = 0 → (1 - P) v = 0) :
    ∃ r₀ > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ z,
      ‖L₁ (P z)‖ = r → ‖L₂ ((1 - P) z)‖ ≤ δ * r → f a < f (q.symm z) := by
  set e := extChartAt 𝓘(ℝ, E) a
  set H := fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e a)
  obtain ⟨c, hc, hcH⟩ :=
    ha.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_neg_mgradient g hA hP hAP hα hs hu
  have hφ := (isManifoldNondegenerateCriticalPoint_iff _).1 ha
  -- `q` read against the chart at `a`, and its inverse, tangent to the identity at `0`.
  set χ := (chartAt E a).symm.trans q
  have hqs : q.symm 0 = a := by rw [← hqa, q.left_inv haq]
  have h0 : (0 : E) ∈ χ.target := by
    simp only [χ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      mem_inter_iff, mem_preimage, hqs]
    exact ⟨hqa ▸ q.map_source haq, mem_chart_source E a⟩
  have hχ0 : χ.symm 0 = e a := by
    simp [χ, hqs, e]
  have hχ : HasFDerivAt χ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      (χ.symm 0) := by
    rw [hχ0]
    have : (χ : E → E) = q ∘ e.symm := by
      rw [extChartAt_model_symm_eq_chartAt_symm (𝕜 := ℝ)]
      rfl
    rw [this]
    simpa using hq
  have hψ : HasFDerivAt χ.symm (ContinuousLinearMap.id ℝ E) 0 := by
    simpa using χ.hasFDerivAt_symm h0 hχ
  -- The second-order expansion of `f ∘ q.symm` at `0`.
  have hT := hφ.contDiffAt.isLittleO_comp_sub_sub_fderiv_fderiv hφ.fderiv_eq_zero hψ hχ0
  have hΦ : (fun z ↦ (f (q.symm z) - f a) - ((2⁻¹ : ℝ) • H) z z) =o[𝓝 0]
      fun z ↦ ‖z‖ ^ 2 := by
    refine hT.congr' ?_ EventuallyEq.rfl
    filter_upwards [χ.open_target.mem_nhds h0] with z hz
    have hz' : q.symm z ∈ (chartAt E a).source := by
      simpa [χ, OpenPartialHomeomorph.trans_target] using hz.2
    have hfa : (f ∘ e.symm) (e a) = f a := by
      simp only [comp_apply, e]
      rw [(extChartAt 𝓘(ℝ, E) a).left_inv (mem_extChartAt_source a)]
    have hfz : (f ∘ e.symm) (χ.symm z) = f (q.symm z) := by
      simp only [comp_apply, χ, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.symm_symm, e,
        extChartAt_model_symm_eq_chartAt_symm (𝕜 := ℝ)]
      rw [(chartAt E a).left_inv hz']
    rw [← hfa, ← hfz]
    simp [H, e]
  -- The comparison of the two norms with the norm of `E`.
  obtain ⟨m₁, hm₁, hL₁m⟩ := P.exists_pos_mul_norm_le_norm_apply_apply L₁ hL₁
  obtain ⟨m₂, hm₂, hL₂m⟩ := (1 - P).exists_pos_mul_norm_le_norm_apply_apply L₂ hL₂
  set C := ‖L₁‖ + m₁⁻¹ + m₂⁻¹
  have hC : 0 < C := by positivity
  have hinv {m x y : ℝ} (hm : 0 < m) (hmC : m⁻¹ ≤ C) (hx : 0 ≤ x) (h : m * x ≤ y) :
      x ≤ C * y := by
    have hy : 0 ≤ y := (mul_nonneg hm.le hx).trans h
    calc x = m⁻¹ * (m * x) := by field_simp
      _ ≤ m⁻¹ * y := by gcongr
      _ ≤ C * y := by gcongr
  have hm₁C : m₁⁻¹ ≤ C := by simp only [C]; linarith [norm_nonneg L₁, inv_pos.2 hm₂]
  have hm₂C : m₂⁻¹ ≤ C := by simp only [C]; linarith [norm_nonneg L₁, inv_pos.2 hm₁]
  have hL₁C : ‖L₁‖ ≤ C := by simp only [C]; linarith [inv_pos.2 hm₁, inv_pos.2 hm₂]
  have hB (z : E) : c / 2 * ‖P z‖ ^ 2 ≤ ((2⁻¹ : ℝ) • H) (P z) (P z) := by
    have h := hcH z
    simp only [H, e] at h ⊢
    simp at h ⊢
    linarith
  obtain ⟨r₀, hr₀, δ, hδ, h⟩ := hΦ.exists_pos_forall_pos_of_mul_norm_sq_le (half_pos hc) hB hC
    (ν₁ := fun z ↦ ‖L₁ (P z)‖) (ν₂ := fun z ↦ ‖L₂ ((1 - P) z)‖)
    (fun z ↦ (L₁.le_opNorm _).trans (by gcongr))
    (fun z ↦ hinv hm₁ hm₁C (norm_nonneg _) (hL₁m z))
    (fun z ↦ hinv hm₂ hm₂C (norm_nonneg _) (hL₂m z))
  exact ⟨r₀, hr₀, δ, hδ, fun r hr hrr₀ z h1 h2 ↦ sub_pos.1 (h r hr hrr₀ z h1 h2)⟩

/-- **The face inequalities of a box at a critical point.** For a smooth Riemannian metric `g`,
let `a` be a nondegenerate critical point of `f`, `A` the chart derivative at `a` of `-∇f`, and
`P` a projection commuting with `A` such that `exp (t • A)` contracts the range of `P`
exponentially forward in time and the kernel of `P` exponentially backward in time. Let `q` be a
chart with `a` in its source, `q a = 0`, and derivative the identity at `a` when read in the
extended chart at `a`, as the chart of `exists_mem_maximalAtlas_negGradientFlow_mem_iff` is.
Measure `P z` and `(1 - P) z` by `‖L₁ (P z)‖` and `‖L₂ ((1 - P) z)‖`, for continuous linear
maps `L₁` and `L₂` that vanish on no nonzero vector of the range of `P` and of the range of
`1 - P` respectively; every norm on these ranges arises in this way. Then there are `r₀ > 0` and
`δ > 0` such that for every `0 < r ≤ r₀` and every `z`:

* if `‖L₁ (P z)‖ = r` and `‖L₂ ((1 - P) z)‖ ≤ δ * r`, then `f a < f (q.symm z)`;
* if `‖L₂ ((1 - P) z)‖ = r` and `‖L₁ (P z)‖ ≤ δ * r`, then `f (q.symm z) < f a`.

These are the counterparts, for a chart in which `f` need not be a quadratic form, of Tau Ceti's
`TauCeti.MorseChart.lt_apply_of_norm_fst_eq` and `TauCeti.MorseChart.apply_lt_of_norm_snd_eq`,
for a Morse chart. -/
theorem exists_pos_forall_lt_comp_symm_and_comp_symm_lt {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (haq : a ∈ q.source) (hqa : q a = 0)
    (hq : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) a a))
    (L₁ : E →L[ℝ] F₁) (L₂ : E →L[ℝ] F₂) (hL₁ : ∀ v, L₁ (P v) = 0 → P v = 0)
    (hL₂ : ∀ v, L₂ ((1 - P) v) = 0 → (1 - P) v = 0) :
    ∃ r₀ > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ z,
      (‖L₁ (P z)‖ = r → ‖L₂ ((1 - P) z)‖ ≤ δ * r → f a < f (q.symm z)) ∧
      (‖L₂ ((1 - P) z)‖ = r → ‖L₁ (P z)‖ ≤ δ * r → f (q.symm z) < f a) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r₁, hr₁, δ₁, hδ₁, h₁⟩ :=
    exists_pos_forall_lt_comp_symm g ha hA hP hAP hα hs hu haq hqa hq L₁ L₂ hL₁ hL₂
  -- The exit face is the entrance face for `-f`, `-A` and `1 - P`.
  have hA' : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) (-f)) a := by
    rw [mgradient_neg', vectorFieldChartDerivative_neg, ← hA, ContinuousLinearMap.toLinearMap_neg]
  obtain ⟨hs', hu'⟩ := ContinuousLinearMap.exponential_bounds_neg_one_sub hs hu
  obtain ⟨r₂, hr₂, δ₂, hδ₂, h₂⟩ := exists_pos_forall_lt_comp_symm g ha.neg hA' hP.one_sub
    ((Commute.one_right _).sub_right hAP).neg_left hα hs' hu' haq hqa hq L₂ L₁ hL₂
    (fun v ↦ by simpa using hL₁ v)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hrr₀ z ↦
    ⟨fun hz1 hz2 ↦ h₁ r hr (hrr₀.trans (min_le_left _ _)) z hz1
      (hz2.trans (by gcongr; exact min_le_left _ _)), fun hz1 hz2 ↦ ?_⟩⟩
  have := h₂ r hr (hrr₀.trans (min_le_right _ _)) z hz1
    (by simpa using hz2.trans (by gcongr; exact min_le_right _ _))
  simpa using this

end SymplecticGeometry

end
