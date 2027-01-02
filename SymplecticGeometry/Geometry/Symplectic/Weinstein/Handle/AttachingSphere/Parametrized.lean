/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere.Basic
public import TauCeti.Geometry.Diffeomorphism.Sphere
import SymplecticGeometry.Analysis.Matrix.EuclideanLin
import SymplecticGeometry.Geometry.Manifold.Flow.Velocity
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundary
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Slice
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# The parametrized attaching sphere of a critical point

Let `(ω, X, f)` be a Weinstein structure with flow `φ`, and `p` a nondegenerate critical point of
`f` of Morse index `m + 1`. This file names the attaching sphere of `p` at a level `a < f p` as a
map from the unit sphere of `EuclideanSpace ℝ (Fin (m + 1))`, proves what it is, and shows that
one exists.

The sphere is built in two steps. First, `IsStableDiscSphere` describes a sphere
`u ↦ D.ι (s • L u)` in a local stable disc `D` of `p`, where `L` takes the Euclidean norm to the
negative `-H` of the critical Hessian of `f` at `p`, and the scale `s > 0` is small: the closed
ball of radius `s` is sent by `L` into a ball of `D` on which `-H` read through the disc
decreases along the orbits, and by `D.ι ∘ L` into an open set whose points of the stable set lie
on the disc. Every such sphere is a smooth injective immersion into the stable set of `p`, below
the level `f p`, transverse to `X`, and the orbit of every point `x ≠ p` of the stable set
crosses it exactly once.

Then `IsAttachingSphere` carries such a sphere, lying above the level `a`, along the flow down
to the level `a`: `γ u = φ (Flow.levelCrossingTime φ f a (σ u)) (σ u)`. Such a `γ` exists only
for `a < f p`, since `σ` lies above `a` and below `f p`. When `f` has no critical point in
`f ⁻¹' Ico a (f p)`, every such `γ` is a smooth injective immersion onto the part of the stable
set of `p` on the level `a`. Such a `γ` exists, and in an elementary
Weinstein cobordism it lifts to a smooth embedding into the boundary of the lower sublevel, which
is horizontal for its contact form.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.IsStableDiscSphere`: a sphere `u ↦ D.ι (s • L u)` in a
  local stable disc `D`, with `L` normalizing the critical Hessian and `s` small;
  `.IsStableDiscSphere.contMDiff`, `.injective`, `.injective_mfderiv`, `.range_subset`,
  `.notMem_range_mfderiv`, `.exists_flow_apply_mem_range` and
  `.existsUnique_flow_apply_mem_range`: it is a smooth injective immersion into the stable set,
  below `f p`, off the critical points, transverse to `X`, and crossed once by every orbit of the
  stable set other than `p`.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isStableDiscSphere`: at index `m + 1` and for
  each level `a < f p`, such a sphere above the level `a` exists.
* `SymplecticGeometry.exists_orthogonalGroup_of_neg_criticalHessian_eq`: two choices of `L`
  differ by an orthogonal matrix `B`, so they have the same norm and the same images of closed
  balls, and the spheres they give at one scale differ by the action of `B` on the unit sphere;
  `.IsStableDiscSphere.comp_orthogonalToDiffSphere` and
  `.IsAttachingSphere.comp_orthogonalToDiffSphere`: an orthogonal reparametrization of a sphere
  of a local stable disc, or of an attaching sphere, is one too.
* `SymplecticGeometry.IsWeinsteinStructure.IsAttachingSphere`: such a sphere carried along the
  flow to a level, the parametrized attaching sphere; `.IsStableDiscSphere.isAttachingSphere`
  builds one from a sphere above the level.
* `.IsAttachingSphere.lt_apply`: an attaching sphere of `p` at the level `a` forces `a < f p`.
* `.IsAttachingSphere.contMDiff`, `.injective`, `.injective_mfderiv` and `.range_eq`: if `f` has
  no critical point in `f ⁻¹' Ico a (f p)`, an attaching sphere at the level `a` is a smooth
  injective immersion onto `stableSet p ∩ f ⁻¹' {a}`; `.isSmoothEmbedding`: so it is a smooth
  embedding into `M`, the sphere being compact.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isAttachingSphere`: at index `m + 1` and for
  each level `a < f p`, an attaching sphere at the level `a` exists.
* `SymplecticGeometry.IsElementaryWeinsteinCobordism.exists_attachingSphere`: in an elementary
  Weinstein cobordism between `a` and `b`, a nondegenerate critical point of index `m + 1` has an
  attaching sphere, a smooth embedding of the unit sphere into the boundary of `{x | f x ≤ a}`
  whose image in `M` is its stable set on the level `a` and an attaching sphere in the sense of
  `IsAttachingSphere`, horizontal for the contact form.

## Implementation notes

Take the left inverse `π` of the disc and `L` the isometry from `EuclideanSpace ℝ (Fin (m + 1))`
with the inner product `-H` on the stable subspace, so that `-H (π y) (π y) = ‖L⁻¹ (π y)‖ ^ 2`
on the disc. The sphere is the level `s ^ 2` of `-H ∘ π` on the disc. Two crossings are
impossible because `-H ∘ π` decreases strictly along the orbits of the disc near `p`
(`SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc.IsHessianStrictAntiRadius`).
Transversality holds for the same reason: `-H ∘ π` is constant on the sphere, so its
differential vanishes on the tangent vectors of the sphere
(`TauCeti.mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const`), while it is negative on
`X`. For the existence of a crossing, the orbit of `x` ends in the part of the disc strictly
inside the sphere, and its backward orbit leaves the compact cap bounded by the sphere
(`SymplecticGeometry.IsWeinsteinStructure.exists_flow_apply_mem_diff_of_isCompact`). The cap
lies in an open set whose points of the stable set are on the disc, which is the second
smallness condition on `s`, so the orbit crosses the sphere. A sphere above the level `a` exists
because `ι` is continuous at `0`, with `ι 0 = p` and `a < f p`, so that a small enough scale
keeps the cap in the open set `f ⁻¹' Ioi a`.

When the band `f ⁻¹' Ico a (f p)` is free of critical points, the backward map `B` to the level
`a` is smooth near a sphere `σ` above `a`, and `B ∘ σ` is the sphere in the level `a`. It is
immersed because the kernel of the differential of `B` is the line of `X`, which is transverse
to `σ`. It is injective because two points of `σ` with the same image under `B` lie on one orbit,
which crosses `σ` only once. It is onto the part of the stable set on the level `a`: the orbit of
such a point `y` crosses `σ` at some `σ u`, and `B` carries `σ u` back to `y` since the orbit
meets the level `a` only once. In an elementary cobordism, the critical level `c = f p` bounds
such a band, so `exists_attachingSphere` applies these lemmas to an attaching sphere at `a`.

The attaching sphere lifts the injective immersion `τ` into the level `a` to the boundary of the
sublevel, which is that level, and since the sphere is compact the lift is a smooth embedding:
`TauCeti.exists_isSmoothEmbedding_lift_boundary_scalarRegularSublevel`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 11.13 (a): the one-form `ι_X ω` vanishes on the stable manifold of a critical point of a
  Weinstein structure, so that its intersection with a regular level is isotropic for the contact
  structure there
-/

public section

open Filter Function Metric Module Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [T2Space M] in
open scoped ContDiff in
/-- **Two maps normalizing the critical Hessian differ by an orthogonal matrix.** Let `H` be the
critical Hessian of `f` at `p`, and `L₁ L₂` continuous linear equivalences of
`EuclideanSpace ℝ (Fin (m + 1))` with a subspace `S` of `E` such that
`-H (Lᵢ u) (Lᵢ u) = ‖u‖ ^ 2` for every `u`. Then there is an orthogonal matrix `B` with
`L₁ u = L₂ (B u)` for every `u`. So `L₁` and `L₂` have the same operator norm, send each closed
ball about `0` onto the same set, and for every map `F` from `S` to `M` and every scale `s`, the
sphere `u ↦ F (s • L₁ u)` is the sphere `u ↦ F (s • L₂ u)` composed with the action of `B` on the
unit sphere. -/
theorem exists_orthogonalGroup_of_neg_criticalHessian_eq {p : M} {m : ℕ} {S : Submodule ℝ E}
    (L₁ L₂ : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] S)
    (h₁ : ∀ u, -criticalHessian 𝓘(ℝ, E) f p (L₁ u : E) (L₁ u : E) = ‖u‖ ^ 2)
    (h₂ : ∀ u, -criticalHessian 𝓘(ℝ, E) f p (L₂ u : E) (L₂ u : E) = ‖u‖ ^ 2) :
    ∃ B : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      (∀ u, L₁ u = L₂ (Matrix.UnitaryGroup.toLinearIsometryEquiv B u)) ∧
      ‖L₁.toContinuousLinearMap‖ = ‖L₂.toContinuousLinearMap‖ ∧
      (∀ r, L₁ '' closedBall 0 r = L₂ '' closedBall 0 r) ∧
      ∀ (F : S → M) (s : ℝ),
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ F (s • L₁ u)) =
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ F (s • L₂ u)) ∘
            ⇑(orthogonalToDiffSphere m ∞ B) := by
  obtain ⟨B, hB⟩ := L₁.toLinearEquiv.exists_unitaryGroup_forall_apply_eq L₂.toLinearEquiv
    (fun v : S ↦ -criticalHessian 𝓘(ℝ, E) f p (v : E) (v : E)) h₁ h₂
  set e := Matrix.UnitaryGroup.toLinearIsometryEquiv B
  have hL : L₁.toContinuousLinearMap =
      L₂.toContinuousLinearMap.comp (e : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] _) :=
    ContinuousLinearMap.ext hB
  refine ⟨B, hB, by rw [hL, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv], fun r ↦ ?_,
    fun F s ↦ funext fun u ↦ ?_⟩
  · rw [show (L₁ : EuclideanSpace ℝ (Fin (m + 1)) → S) = L₂ ∘ e from funext hB, image_comp,
      e.image_closedBall, map_zero]
  · rw [Function.comp_apply, coe_orthogonalToDiffSphere_apply]
    exact congrArg (fun v ↦ F (s • v)) (hB u)

namespace IsWeinsteinStructure

variable (hW : IsWeinsteinStructure ω X f)
include hW

/-- **A sphere in a local stable disc.** Let `(ω, X, f)` be a Weinstein structure, `p` a point
of `M`, `A` the linearization of `X` at `p` and `H` the critical Hessian of `f` at `p`. A map
`σ` from the unit sphere of `EuclideanSpace ℝ (Fin (m + 1))` to `M` is a sphere of a local
stable disc of `p` if `σ u = D.ι (s • L u)` for every `u`, where:
* `D` is a local stable disc of `p` over the stable subspace of `A`, of radius `ρ`;
* `L` is a continuous linear equivalence of `EuclideanSpace ℝ (Fin (m + 1))` with that subspace
  such that `-H (L u) (L u) = ‖u‖ ^ 2` for every `u`;
* `s > 0` is a scale with `s * ‖L‖ < ρ'`, for a radius `ρ' ∈ (0, ρ]` of `D` on which `-H` read
  through the disc decreases along the forward orbits
  (`LocalStableDisc.IsHessianStrictAntiRadius`);
* the points `D.ι (L v)` with `‖v‖ ≤ s` lie in an open set `O` whose points in the stable set
  of `p` all lie in the image under `D.ι` of the ball of radius `ρ`. -/
def IsStableDiscSphere (p : M) {m : ℕ}
    (σ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M) : Prop :=
  ∃ (D : hW.LocalStableDisc p
      (sectionLinearization (F := E) 𝓘(ℝ, E) id X p : E →L[ℝ] E))
    (L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ]
      (ContinuousLinearMap.stableSubspace (X := E)
        (sectionLinearization (F := E) 𝓘(ℝ, E) id X p)))
    (ρ' s : ℝ),
    (∀ u, -criticalHessian 𝓘(ℝ, E) f p (L u : E) (L u : E) = ‖u‖ ^ 2) ∧
    ρ' ∈ Ioc 0 D.ρ ∧ D.IsHessianStrictAntiRadius ρ' ∧ 0 < s ∧
    s * ‖L.toContinuousLinearMap‖ < ρ' ∧
    (∃ O, IsOpen O ∧ hW.flow.stableSet p ∩ O ⊆ D.ι '' ball 0 D.ρ ∧
      ∀ v, ‖v‖ ≤ s → D.ι (L v) ∈ O) ∧
    ∀ u, σ u = D.ι (s • L u)

theorem isStableDiscSphere_def (p : M) {m : ℕ}
    (σ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M) :
    hW.IsStableDiscSphere p σ ↔
      ∃ (D : hW.LocalStableDisc p
      (sectionLinearization (F := E) 𝓘(ℝ, E) id X p : E →L[ℝ] E))
        (L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ]
          (ContinuousLinearMap.stableSubspace (X := E)
            (sectionLinearization (F := E) 𝓘(ℝ, E) id X p)))
        (ρ' s : ℝ),
        (∀ u, -criticalHessian 𝓘(ℝ, E) f p (L u : E) (L u : E) = ‖u‖ ^ 2) ∧
        ρ' ∈ Ioc 0 D.ρ ∧ D.IsHessianStrictAntiRadius ρ' ∧ 0 < s ∧
        s * ‖L.toContinuousLinearMap‖ < ρ' ∧
        (∃ O, IsOpen O ∧ hW.flow.stableSet p ∩ O ⊆ D.ι '' ball 0 D.ρ ∧
          ∀ v, ‖v‖ ≤ s → D.ι (L v) ∈ O) ∧
        ∀ u, σ u = D.ι (s • L u) :=
  Iff.rfl

/-- **The parametrized attaching sphere.** Let `(ω, X, f)` be a Weinstein structure with flow
`φ`, `p` a point of `M` and `a` a level. A map `γ` from the unit sphere of
`EuclideanSpace ℝ (Fin (m + 1))` to `M` is an attaching sphere of `p` at the level `a` if
`γ u = φ_{τ(u)} (σ u)` for every `u`, where `σ` is a sphere of a local stable disc of `p`
(`IsStableDiscSphere`) that lies above the level `a`, and
`τ(u) = Flow.levelCrossingTime φ f a (σ u)` is the time at which the orbit of `σ u` crosses the
level `a`. Then `a < f p` (`IsAttachingSphere.lt_apply`). If `f` has no critical point in
`f ⁻¹' Ico a (f p)`, such a `γ` is a smooth injective immersion onto the set of points of the
level `a` whose orbits tend to `p` (`IsAttachingSphere.range_eq`). -/
def IsAttachingSphere (p : M) {m : ℕ} (a : ℝ)
    (γ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M) : Prop :=
  ∃ σ, hW.IsStableDiscSphere p σ ∧ (∀ u, a < f (σ u)) ∧
    ∀ u, γ u = hW.flow (Flow.levelCrossingTime hW.flow f a (σ u)) (σ u)

theorem isAttachingSphere_def (p : M) {m : ℕ} (a : ℝ)
    (γ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M) :
    hW.IsAttachingSphere p a γ ↔ ∃ σ, hW.IsStableDiscSphere p σ ∧ (∀ u, a < f (σ u)) ∧
      ∀ u, γ u = hW.flow (Flow.levelCrossingTime hW.flow f a (σ u)) (σ u) :=
  Iff.rfl

/-- **A sphere in a local stable disc exists above each lower level.** Let `(ω, X, f)` be a
Weinstein structure, `p` a nondegenerate critical point of `f` of Morse index `m + 1`, and
`a < f p`. Then `p` has a sphere of a local stable disc (`IsStableDiscSphere`) that lies above
the level `a`. -/
theorem exists_isStableDiscSphere {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {m : ℕ}
    (hm : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1) {a : ℝ} (ha : a < f p) :
    ∃ σ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M,
      hW.IsStableDiscSphere p σ ∧ ∀ u, a < f (σ u) := by
  set A : E →L[ℝ] E := sectionLinearization (F := E) 𝓘(ℝ, E) id X p with hA
  obtain ⟨D⟩ := hW.exists_localStableDisc hp hA
  obtain ⟨ρ', hρ', hdec⟩ := D.exists_forall_flow_strictAntiOn hp hA
  obtain ⟨O, hO, hpO, hOι⟩ := D.exists_isOpen_stableSet_inter_subset_image_ball
  obtain ⟨L, hL⟩ := hW.isGradientLike.exists_continuousLinearEquiv_stableSubspace hp
    (hW.mdifferentiableAt_field p) hA hm
  set L' := L.toContinuousLinearMap
  -- A radius `δ` such that `ι` maps the ball of radius `δ` into `O`, above the level `a`.
  have hOa : IsOpen (O ∩ {y | a < f y}) :=
    hO.inter (isOpen_lt continuous_const hW.isGeneralizedMorse.contMDiff.continuous)
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1
    ((D.contMDiffAt_ι 0 (mem_ball_self D.ρ_pos)).continuousAt.preimage_mem_nhds
      (hOa.mem_nhds (by rw [D.ι_zero]; exact ⟨hpO, ha⟩ : D.ι 0 ∈ O ∩ {y | a < f y})))
  -- The scale `s`, so small that `L'` maps the closed ball of radius `s` into the balls of radii
  -- `δ` and `ρ'`.
  set r := min δ ρ'
  have hr : 0 < r := lt_min hδ hρ'.1
  set s := r / (2 * (‖L'‖ + 1))
  have hs : 0 < s := by positivity
  have hsL : s * ‖L'‖ < r := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg L']
  have hLv {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : ‖v‖ ≤ s) :
      D.ι (L v) ∈ O ∩ {y | a < f y} :=
    hδO (ball_subset_ball (min_le_left _ _)
      (D.mem_ball_and_π_ι_apply_of_norm_le ((min_le_right _ _).trans hρ'.2) hsL hv).1)
  refine ⟨fun u ↦ D.ι (s • L u), ⟨D, L, ρ', s, fun u ↦ ?_, hρ', hdec, hs,
    hsL.trans_le (min_le_right _ _), ⟨O, hO, hOι, fun v hv ↦ (hLv hv).1⟩, fun _ ↦ rfl⟩,
    fun u ↦ ?_⟩
  · exact hL u
  · have h := (hLv (norm_smul_of_mem_sphere hs.le u).le).2
    rwa [map_smul] at h

section Sphere

variable {hW} {p : M} {m : ℕ} {σ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M}

/-- A sphere of a local stable disc is smooth. -/
theorem IsStableDiscSphere.contMDiff (hσ : hW.IsStableDiscSphere p σ) :
    ContMDiff (𝓡 m) 𝓘(ℝ, E) (⊤ : ℕ∞) σ := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  obtain ⟨D, L, ρ', s, -, ⟨-, hρ'ρ⟩, -, hs, hsL, -, hσe⟩ := hσ
  rw [funext hσe]
  exact contMDiff_comp_smul_coe_sphere D.contMDiffAt_ι hs.le (hsL.trans_le hρ'ρ)

/-- A sphere of a local stable disc is injective. -/
theorem IsStableDiscSphere.injective (hσ : hW.IsStableDiscSphere p σ) : Injective σ := by
  obtain ⟨D, L, ρ', s, -, ⟨-, hρ'ρ⟩, -, hs, hsL, -, hσe⟩ := hσ
  rw [funext hσe]
  exact injective_comp_smul_coe_sphere (fun _ hz ↦ D.π_ι hz) hs (hsL.trans_le hρ'ρ) L.injective

/-- A sphere of a local stable disc is an immersion. -/
theorem IsStableDiscSphere.injective_mfderiv (hσ : hW.IsStableDiscSphere p σ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Injective (mfderiv (𝓡 m) 𝓘(ℝ, E) σ u) := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  obtain ⟨D, L, ρ', s, -, ⟨-, hρ'ρ⟩, -, hs, hsL, -, hσe⟩ := hσ
  rw [funext hσe]
  exact injective_mfderiv_comp_smul_coe_sphere D.injective_mfderiv_ι hs (hsL.trans_le hρ'ρ)
    L.injective u

/-- A sphere of a local stable disc of `p` lies in the stable set of `p`, strictly below the
level `f p`, and contains no critical point of `f`. -/
theorem IsStableDiscSphere.range_subset (hσ : hW.IsStableDiscSphere p σ) :
    range σ ⊆ (hW.flow.stableSet p ∩ f ⁻¹' Iio (f p)) \ criticalPoints 𝓘(ℝ, E) f := by
  obtain ⟨D, L, ρ', s, -, ⟨-, hρ'ρ⟩, -, hs, hsL, -, hσe⟩ := hσ
  rw [funext hσe]
  exact hW.range_comp_smul_coe_sphere_subset D.ι_zero D.image_ball_subset_stableSet
    (fun _ hz ↦ D.π_ι hz) hs (hsL.trans_le hρ'ρ) L.injective

/-- **A sphere of a local stable disc is transverse to `X`.** At no point `u` is `X (σ u)` in
the range of the differential of `σ`. -/
theorem IsStableDiscSphere.notMem_range_mfderiv (hσ : hW.IsStableDiscSphere p σ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    X (σ u) ∉ range (mfderiv (𝓡 m) 𝓘(ℝ, E) σ u) := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  set V := EuclideanSpace ℝ (Fin (m + 1))
  set A : E →L[ℝ] E := sectionLinearization (F := E) 𝓘(ℝ, E) id X p
  set S := A.stableSubspace
  obtain ⟨D, L, ρ', s, hHL, ⟨-, hρ'ρ⟩, hdec, hs, hsL, -, hσe⟩ := hσ
  obtain rfl : σ = fun u : sphere (0 : V) 1 ↦ D.ι (s • L u) := funext hσe
  replace hdec := (D.isHessianStrictAntiRadius_def ρ').1 hdec
  set e := extChartAt 𝓘(ℝ, E) p
  set H := fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p)
  have hus (u : sphere (0 : V) 1) : ‖s • (u : V)‖ = s := norm_smul_of_mem_sphere hs.le u
  have hL {v : V} (hv : ‖v‖ ≤ s) : L v ∈ ball 0 ρ' ∧ D.π (D.ι (L v)) = L v := by
    simpa only [ContinuousLinearEquiv.coe_coe] using
      D.mem_ball_and_π_ι_apply_of_norm_le hρ'ρ hsL hv
  have hLe {v : V} (hv : ‖v‖ ≤ s) : D.ι (L v) ∈ e.source := by
    simpa only [centeredExtChartAt_source_eq_extChartAt_source] using
      D.image_ball_subset_source ⟨_, ball_subset_ball hρ'ρ (hL hv).1, rfl⟩
  have hπ := D.contMDiffOn_π_extChartAt_source
  -- `-H ∘ π` is constant on the sphere, but decreases strictly along `X`.
  set z := s • L (u : V)
  have hzeq : z = L (s • (u : V)) := (map_smul L s (u : V)).symm
  have hz0 : z ≠ 0 := by
    rw [hzeq, ne_eq, L.map_eq_zero_iff]
    exact fun h ↦ hs.ne' (by rw [← hus u, h, norm_zero])
  obtain ⟨d, hd0, hd⟩ := ((hdec z (hzeq ▸ (hL (hus u).le).1)).2 hz0).1 0 le_rfl
  set h : M → ℝ := fun y ↦ -criticalHessian 𝓘(ℝ, E) f p (D.π y : E) (D.π y : E)
  have hc (u' : sphere (0 : V) 1) : (h ∘ fun u ↦ D.ι (s • L u)) u' = s ^ 2 := by
    simp only [Function.comp_apply, h]
    rw [← map_smul, (hL (hus u').le).2, hHL, hus]
  -- The derivative of `h` along the orbit of `σ u` at time `0` is `d < 0`.
  have hg : ContDiff ℝ 1 fun ζ : S ↦ -criticalHessian 𝓘(ℝ, E) f p (ζ : E) (ζ : E) := by
    rw [criticalHessian_def]
    exact ((H.contDiff.comp S.subtypeL.contDiff).clm_apply S.subtypeL.contDiff).neg
  have hhd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) h (D.ι z) :=
    ((hg.contMDiff.comp_contMDiffOn (hπ.of_le (by simp))).contMDiffAt
      ((isOpen_extChartAt_source p).mem_nhds (hzeq ▸ hLe (hus u).le))).mdifferentiableAt
      one_ne_zero
  have hw : mvfderiv 𝓘(ℝ, E) h (D.ι z) (X (D.ι z)) ≠ 0 :=
    hd.unique (Flow.hasDerivAt_comp_zero_of_isMIntegralCurve
      (hW.isMIntegralCurve_flow (D.ι z)) hhd) ▸ hd0.ne
  rintro ⟨v, hv⟩
  exact hw (hv ▸ TauCeti.mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const (K := 𝓘(ℝ))
    (.of_forall hc) v)

/-- **Each orbit of the stable set crosses a sphere of a local stable disc.** The orbit of every
point `x ≠ p` of the stable set of `p` meets the image of a sphere of a local stable disc of `p`
at some time. -/
theorem IsStableDiscSphere.exists_flow_apply_mem_range (hσ : hW.IsStableDiscSphere p σ)
    {x : M} (hx : x ∈ hW.flow.stableSet p) (hxp : x ≠ p) : ∃ t, hW.flow t x ∈ range σ := by
  set V := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨D, L, ρ', s, -, ⟨-, hρ'ρ⟩, -, hs, hsL, ⟨O, hO, hOι, hO'⟩, hσe⟩ := hσ
  obtain rfl : σ = fun u : sphere (0 : V) 1 ↦ D.ι (s • L u) := funext hσe
  set e := extChartAt 𝓘(ℝ, E) p
  have hL {v : V} (hv : ‖v‖ ≤ s) : L v ∈ ball 0 ρ' ∧ D.π (D.ι (L v)) = L v := by
    simpa only [ContinuousLinearEquiv.coe_coe] using
      D.mem_ball_and_π_ι_apply_of_norm_le hρ'ρ hsL hv
  set L' := L.toContinuousLinearMap
  have hπ := D.contMDiffOn_π_extChartAt_source
  -- An open neighbourhood `W` of the cap whose points in the stable set lie on the disc.
  set W : Set M := O ∩ e.source
  have hWo : IsOpen W := hO.inter (isOpen_extChartAt_source p)
  have hWcov {y : M} (hy : y ∈ hW.flow.stableSet p) (hyW : y ∈ W) : D.ι (D.π y) = y := by
    obtain ⟨z, hz, rfl⟩ := hOι ⟨hy, hyW.1⟩
    rw [D.π_ι hz]
  have hLW {v : V} (hv : ‖v‖ ≤ s) : D.ι (L v) ∈ W := by
    refine ⟨hO' v hv, ?_⟩
    simpa only [centeredExtChartAt_source_eq_extChartAt_source] using
      D.image_ball_subset_source ⟨_, ball_subset_ball hρ'ρ (hL hv).1, rfl⟩
  have hπc : ContinuousOn (fun y ↦ ‖L.symm (D.π y)‖) e.source :=
    L.symm.continuous.norm.comp_continuousOn hπ.continuousOn
  -- At a late time `T`, the orbit is in the part `G` of `W` strictly inside the sphere.
  have hκ : Tendsto (fun t ↦ ‖L.symm (D.π (hW.flow t x))‖) atTop (𝓝 0) := by
    have h := (hπc.continuousAt ((isOpen_extChartAt_source p).mem_nhds
      (mem_extChartAt_source p))).tendsto.comp (Flow.mem_stableSet.1 hx)
    simpa only [Function.comp_def, D.π_self, map_zero, norm_zero] using h
  have hpW : p ∈ W := by simpa only [D.ι_zero, map_zero] using hLW (v := 0) (by simp [hs.le])
  obtain ⟨T, hTW, hTs⟩ := (((Flow.mem_stableSet.1 hx).eventually (hWo.mem_nhds hpW)).and
    (hκ.eventually (gt_mem_nhds hs))).exists
  set G := W ∩ (fun y ↦ ‖L.symm (D.π y)‖) ⁻¹' Iio s
  have hGo : IsOpen G :=
    (hπc.mono fun _ hy ↦ hy.2 : ContinuousOn _ W).isOpen_inter_preimage hWo isOpen_Iio
  -- The compact cap `K` bounded by the sphere contains the points of the stable set in `G`.
  set K := D.ι '' (L' '' closedBall 0 s)
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : V) s).image L'.continuous).image_of_continuousOn (by
      rintro _ ⟨v, hv, rfl⟩
      exact (D.contMDiffAt_ι _
        (ball_subset_ball hρ'ρ (hL (mem_closedBall_zero_iff.1 hv)).1))
        |>.continuousAt.continuousWithinAt)
  have hKs : K ⊆ hW.flow.stableSet p := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact D.image_ball_subset_stableSet
      ⟨_, ball_subset_ball hρ'ρ (hL (mem_closedBall_zero_iff.1 hv)).1, rfl⟩
  have hGK : hW.flow.stableSet p ∩ G ⊆ K := fun y hy ↦
    ⟨_, ⟨L.symm (D.π y), mem_closedBall_zero_iff.2 (le_of_lt hy.2.2),
      L.apply_symm_apply _⟩, hWcov hy.1 hy.2.1⟩
  -- The orbit meets `K` outside `G`, that is on the sphere.
  obtain ⟨t, ⟨_, ⟨v, hv, rfl⟩, he⟩, htG⟩ :=
    hW.exists_flow_apply_mem_diff_of_isCompact hK hKs hGo hGK hx hxp ⟨hTW, hTs⟩
  have hvle := mem_closedBall_zero_iff.1 hv
  refine ⟨t, (mem_range_comp_smul_coe_sphere_iff (ι := D.ι) (L := (L : V →L[ℝ] _)) hs).2
    ⟨v, hvle.antisymm (not_lt.1 fun hvs ↦ htG ?_), he⟩⟩
  refine ⟨he ▸ hLW hvle, ?_⟩
  simp only [mem_preimage, mem_Iio]
  rw [← he, ContinuousLinearEquiv.coe_coe, (hL hvle).2, L.symm_apply_apply]
  exact hvs

/-- **A sphere of a local stable disc is crossed once by each orbit.** The orbit of every point
`x ≠ p` of the stable set of `p` meets the image of a sphere of a local stable disc of `p` at
exactly one time. -/
theorem IsStableDiscSphere.existsUnique_flow_apply_mem_range (hσ : hW.IsStableDiscSphere p σ)
    {x : M} (hx : x ∈ hW.flow.stableSet p) (hxp : x ≠ p) : ∃! t, hW.flow t x ∈ range σ := by
  obtain ⟨t, ht⟩ := hσ.exists_flow_apply_mem_range hx hxp
  set V := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨D, L, ρ', s, hHL, ⟨-, hρ'ρ⟩, hdec, hs, hsL, -, hσe⟩ := hσ
  obtain rfl : σ = fun u : sphere (0 : V) 1 ↦ D.ι (s • L u) := funext hσe
  replace hdec := (D.isHessianStrictAntiRadius_def ρ').1 hdec
  have hL {v : V} (hv : ‖v‖ ≤ s) : L v ∈ ball 0 ρ' ∧ D.π (D.ι (L v)) = L v := by
    simpa only [ContinuousLinearEquiv.coe_coe] using
      D.mem_ball_and_π_ι_apply_of_norm_le hρ'ρ hsL hv
  -- Two crossings would give the same value `s ^ 2` of `-H` at two times along the disc.
  have hle (t₁ t₂ : ℝ) (h₁ : hW.flow t₁ x ∈ range fun u : sphere (0 : V) 1 ↦ D.ι (s • L u))
      (h₂ : hW.flow t₂ x ∈ range fun u : sphere (0 : V) 1 ↦ D.ι (s • L u)) : t₂ ≤ t₁ := by
    by_contra! hlt
    obtain ⟨v₁, hv₁, he₁⟩ :=
      (mem_range_comp_smul_coe_sphere_iff (ι := D.ι) (L := (L : V →L[ℝ] _)) hs).1 h₁
    obtain ⟨v₂, hv₂, he₂⟩ :=
      (mem_range_comp_smul_coe_sphere_iff (ι := D.ι) (L := (L : V →L[ℝ] _)) hs).1 h₂
    simp only [ContinuousLinearEquiv.coe_coe] at he₁ he₂
    have hL0 : L v₁ ≠ 0 := fun h ↦ by
      rw [L.map_eq_zero_iff.1 h, norm_zero] at hv₁
      exact hs.ne hv₁
    have hanti := ((hdec (L v₁) (hL hv₁.le).1).2 hL0).2
    have h' : hW.flow (t₂ - t₁) (D.ι (L v₁)) = D.ι (L v₂) := by
      rw [he₁, ← Flow.map_add, sub_add_cancel, he₂]
    have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 (sub_nonneg.2 hlt.le)) (sub_pos.2 hlt)
    simp only [Flow.map_zero_apply, h'] at this
    rw [(hL hv₁.le).2, (hL hv₂.le).2, hHL, hHL, hv₁, hv₂] at this
    exact lt_irrefl _ this
  exact ⟨t, ht, fun t' ht' ↦ le_antisymm (hle t t' ht ht') (hle t' t ht' ht)⟩

open scoped ContDiff in
/-- **An orthogonal reparametrization of a sphere of a local stable disc** is one too: if
`σ u = D.ι (s • L u)`, then `(σ ∘ B) u = D.ι (s • L (B u))` is built in the same way from the same
disc and scale, with `L ∘ B` in place of `L`. -/
theorem IsStableDiscSphere.comp_orthogonalToDiffSphere (hσ : hW.IsStableDiscSphere p σ)
    (B : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    hW.IsStableDiscSphere p (σ ∘ ⇑(orthogonalToDiffSphere m ∞ B)) := by
  obtain ⟨D, L, ρ', s, hHL, hρ', hdec, hs, hsL, ⟨O, hO, hOι, hLO⟩, hσe⟩ := hσ
  set e := Matrix.UnitaryGroup.toLinearIsometryEquiv B
  have hL' : (e.toContinuousLinearEquiv.trans L).toContinuousLinearMap =
      L.toContinuousLinearMap.comp (e : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] _) :=
    (ContinuousLinearEquiv.comp_coe _ _).symm
  refine ⟨D, e.toContinuousLinearEquiv.trans L, ρ', s, fun u ↦ ?_, hρ', hdec, hs, ?_,
    ⟨O, hO, hOι, fun v hv ↦ hLO (e v) (by rwa [e.norm_map])⟩, fun u ↦ ?_⟩
  · rw [ContinuousLinearEquiv.trans_apply, hHL, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      e.norm_map]
  · rwa [hL', ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  · rw [Function.comp_apply, hσe, coe_orthogonalToDiffSphere_apply,
      ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

end Sphere

variable {hW} in
/-- **An attaching sphere from a sphere above the level.** If `σ` is a sphere of a local stable
disc of `p` that lies above the level `a`, then `σ` carried along the flow to the level `a` is an
attaching sphere of `p` at the level `a`. -/
theorem IsStableDiscSphere.isAttachingSphere {p : M} {m : ℕ} {a : ℝ}
    {σ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M} (hσ : hW.IsStableDiscSphere p σ)
    (hσa : ∀ u, a < f (σ u)) :
    hW.IsAttachingSphere p a fun u ↦ hW.flow (Flow.levelCrossingTime hW.flow f a (σ u)) (σ u) :=
  ⟨σ, hσ, hσa, fun _ ↦ rfl⟩

section Attaching

variable {hW} {p : M} {m : ℕ} {a : ℝ} {γ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M}

/-- **An attaching sphere lies below its critical value.** If `p` has an attaching sphere at the
level `a`, then `a < f p`: the sphere `σ` of a local stable disc that it is carried from is
nonempty, lies above the level `a`, and lies below the level `f p`. -/
theorem IsAttachingSphere.lt_apply (hγ : hW.IsAttachingSphere p a γ) : a < f p := by
  obtain ⟨σ, hσ, hσa, -⟩ := hγ
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty.2 zero_le_one :
    (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).Nonempty)
  exact (hσa ⟨u, hu⟩).trans (hσ.range_subset ⟨⟨u, hu⟩, rfl⟩).1.2

/-- An attaching sphere of `p` at a level `a` is smooth when `f` has no critical point in
`f ⁻¹' Ico a (f p)`. -/
theorem IsAttachingSphere.contMDiff (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a (f p) = ∅)
    (hγ : hW.IsAttachingSphere p a γ) : ContMDiff (𝓡 m) 𝓘(ℝ, E) (⊤ : ℕ∞) γ := by
  obtain ⟨σ, hσ, hσa, hγe⟩ := hγ
  rw [funext hγe]
  exact (hW.contMDiffOn_flow_levelCrossingTime hc).comp_contMDiff hσ.contMDiff
    fun u ↦ ⟨hσa u, (hσ.range_subset ⟨u, rfl⟩).1.2⟩

/-- An attaching sphere of `p` at a level `a` is injective when `f` has no critical point in
`f ⁻¹' Ico a (f p)`. -/
theorem IsAttachingSphere.injective
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a (f p) = ∅) (hγ : hW.IsAttachingSphere p a γ) :
    Injective γ := by
  have ha := hγ.lt_apply
  set φ := hW.flow
  set B : M → M := fun y ↦ φ (Flow.levelCrossingTime φ f a y) y
  obtain ⟨σ, hσ, hσa, hγe⟩ := hγ
  obtain rfl : γ = B ∘ σ := funext hγe
  have hBa (u) : B (σ u) ∈ φ.stableSet p ∩ f ⁻¹' {a} :=
    hW.mapsTo_flow_levelCrossingTime_stableSet hc p
      ⟨(hσ.range_subset ⟨u, rfl⟩).1.1, (hσa u).le, (hσ.range_subset ⟨u, rfl⟩).1.2⟩
  have hBσ (u) : φ (-Flow.levelCrossingTime φ f a (σ u)) (B (σ u)) = σ u :=
    φ.map_neg_apply_map _ _
  -- Two points of the sphere with the same image lie on one orbit, which meets the sphere once.
  intro u v huv
  have huv' : B (σ u) = B (σ v) := huv
  obtain ⟨t, -, ht⟩ := hσ.existsUnique_flow_apply_mem_range (hBa u).1
    fun h ↦ ha.ne (h ▸ (hBa u).2).symm
  have hu := ht _ ⟨u, (hBσ u).symm⟩
  have hv := ht _ ⟨v, (hBσ v).symm.trans (by rw [huv'])⟩
  refine hσ.injective ((hBσ u).symm.trans ?_)
  rw [hu, ← hv, huv', hBσ]

/-- An attaching sphere of `p` at a level `a` is an immersion when `f` has no critical point in
`f ⁻¹' Ico a (f p)`. -/
theorem IsAttachingSphere.injective_mfderiv
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a (f p) = ∅) (hγ : hW.IsAttachingSphere p a γ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Injective (mfderiv (𝓡 m) 𝓘(ℝ, E) γ u) := by
  set φ := hW.flow
  set B : M → M := fun y ↦ φ (Flow.levelCrossingTime φ f a y) y
  obtain ⟨σ, hσ, hσa, hγe⟩ := hγ
  obtain rfl : γ = B ∘ σ := funext hγe
  have hσI : σ u ∈ f ⁻¹' Ioo a (f p) := ⟨hσa u, (hσ.range_subset ⟨u, rfl⟩).1.2⟩
  have hBd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) B (σ u) :=
    ((hW.contMDiffOn_flow_levelCrossingTime hc).contMDiffAt
      ((isOpen_Ioo.preimage hW.isGeneralizedMorse.contMDiff.continuous).mem_nhds
        hσI)).mdifferentiableAt (by simp)
  -- The kernel of the differential of `B` is the line of `X`, which is transverse to `σ`.
  rw [mfderiv_comp u hBd ((hσ.contMDiff u).mdifferentiableAt (by simp)),
    injective_iff_map_eq_zero]
  intro v hv
  have hker : mfderiv (𝓡 m) 𝓘(ℝ, E) σ u v ∈ ℝ ∙ X (σ u) := by
    rw [← hW.ker_mfderiv_flow_levelCrossingTime hc hσI]
    exact hv
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hker
  rcases eq_or_ne r 0 with rfl | hr0
  · exact injective_iff_map_eq_zero _ |>.1 (hσ.injective_mfderiv u) v (by rw [← hr, zero_smul])
  · refine absurd ⟨r⁻¹ • v, ?_⟩ (hσ.notMem_range_mfderiv u)
    rw [map_smul, ← hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]

/-- **An attaching sphere is a smooth embedding.** If `f` has no critical point in
`f ⁻¹' Ico a (f p)`, an attaching sphere of `p` at the level `a` is a smooth embedding of the unit
sphere into `M`: an injective immersion of a compact manifold into a Hausdorff one. -/
theorem IsAttachingSphere.isSmoothEmbedding
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a (f p) = ∅) (hγ : hW.IsAttachingSphere p a γ) :
    Manifold.IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, E) (⊤ : ℕ∞) γ :=
  have hs := hγ.contMDiff hc
  (hs.isImmersion_of_injective_mfderiv (by simp) (hγ.injective_mfderiv hc))
    |>.isSmoothEmbedding_of_isProperMap (hγ.injective hc) hs.continuous.isProperMap

/-- **The range of an attaching sphere.** If `f` has no critical point in `f ⁻¹' Ico a (f p)`,
the image of an attaching sphere of `p` at the level `a` is the set of points of the level
`f ⁻¹' {a}` whose orbits tend to `p`. -/
theorem IsAttachingSphere.range_eq
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a (f p) = ∅) (hγ : hW.IsAttachingSphere p a γ) :
    range γ = hW.flow.stableSet p ∩ f ⁻¹' {a} := by
  have ha := hγ.lt_apply
  set φ := hW.flow
  set B : M → M := fun y ↦ φ (Flow.levelCrossingTime φ f a y) y
  obtain ⟨σ, hσ, hσa, hγe⟩ := hγ
  obtain rfl : γ = B ∘ σ := funext hγe
  have hσIco (u) : f (σ u) ∈ Ico a (f p) := ⟨(hσa u).le, (hσ.range_subset ⟨u, rfl⟩).1.2⟩
  refine Subset.antisymm (range_subset_iff.2 fun u ↦
    hW.mapsTo_flow_levelCrossingTime_stableSet hc p ⟨(hσ.range_subset ⟨u, rfl⟩).1.1, hσIco u⟩)
    fun y ⟨hys, hya⟩ ↦ ?_
  -- The orbit of `y` meets the sphere at some `σ u`, which `B` sends back to `y`.
  have hyp : y ≠ p := fun h ↦ ha.ne (h ▸ hya).symm
  obtain ⟨t, ⟨u, hu⟩, -⟩ := hσ.existsUnique_flow_apply_mem_range hys hyp
  refine ⟨u, ?_⟩
  have hlct : -t = Flow.levelCrossingTime φ f a (σ u) := by
    rw [hW.eq_levelCrossingTime_iff hc (hσIco u), hu, φ.map_neg_apply_map]
    exact hya
  calc (B ∘ σ) u = φ (-t) (σ u) := by simp only [Function.comp_apply, B, hlct]
    _ = y := by rw [hu, φ.map_neg_apply_map]

open scoped ContDiff in
/-- **An orthogonal reparametrization of an attaching sphere** is one too, at the same level: it
is the orthogonal reparametrization of the sphere in the local stable disc
(`IsStableDiscSphere.comp_orthogonalToDiffSphere`) carried along the flow. -/
theorem IsAttachingSphere.comp_orthogonalToDiffSphere (hγ : hW.IsAttachingSphere p a γ)
    (B : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    hW.IsAttachingSphere p a (γ ∘ ⇑(orthogonalToDiffSphere m ∞ B)) := by
  obtain ⟨σ, hσ, hσa, hγe⟩ := hγ
  exact ⟨σ ∘ ⇑(orthogonalToDiffSphere m ∞ B), hσ.comp_orthogonalToDiffSphere B, fun u ↦ hσa _,
    fun u ↦ hγe _⟩

end Attaching

/-- **An attaching sphere exists.** Let `(ω, X, f)` be a Weinstein structure, `p` a nondegenerate
critical point of `f` of Morse index `m + 1`, and `a < f p`. Then `p` has an attaching sphere at
the level `a` (`IsAttachingSphere`). -/
theorem exists_isAttachingSphere {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {m : ℕ}
    (hm : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1) {a : ℝ} (ha : a < f p) :
    ∃ γ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M, hW.IsAttachingSphere p a γ := by
  obtain ⟨σ, hσ, hσa⟩ := hW.exists_isStableDiscSphere hp hm ha
  exact ⟨_, hσ.isAttachingSphere hσa⟩

end IsWeinsteinStructure

namespace IsElementaryWeinsteinCobordism

/-- **The attaching sphere.** Let `(ω, X, f)` be an elementary Weinstein cobordism between the
levels `a` and `b` on a manifold `M` of dimension `n + 1`, and `p` a nondegenerate critical point
of `f` in the region `f ⁻¹' Icc a b`, of Morse index `m + 1`. Give the sublevel
`W = {x | f x ≤ a}` the structure of a Weinstein domain of
`IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel`, and its boundary `∂W` the contact
form `α = fillingContactForm σ Y` of that filling. Then there is a smooth embedding `γ` of the
unit sphere of `EuclideanSpace ℝ (Fin (m + 1))` into `∂W` whose image in `M` is the set of points
of the lower level `f ⁻¹' {a}` whose orbits tend to `p`, whose image in `M` is an attaching
sphere of `p` at the level `a` (`IsWeinsteinStructure.IsAttachingSphere`), and which is
horizontal for the kernel distribution of `α`.

See [CieliebakEliashberg2012], Lemma 11.13 (a). -/
theorem exists_attachingSphere {a b : ℝ} (hW : IsElementaryWeinsteinCobordism ω X f a b) {n : ℕ}
    (hn : finrank ℝ E = n + 1) {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hpab : f p ∈ Icc a b) {m : ℕ} (hm : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1) :
    letI := scalarRegularSublevelChartedSpace
      (hW.isWeinsteinStructure.isGeneralizedMorse.contMDiff.of_le (by simp))
      hW.isRegularValue_lower hn
    haveI := isManifold_scalarRegularSublevel hW.isRegularValue_lower hn (by simp)
      hW.isWeinsteinStructure.isGeneralizedMorse.contMDiff
    ∃ γ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → (𝓡∂ (n + 1)).boundary {x | f x ≤ a},
      Manifold.IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (⊤ : ℕ∞) γ ∧
      range (fun u ↦ ((γ u : {x | f x ≤ a}) : M)) =
        hW.isWeinsteinStructure.flow.stableSet p ∩ f ⁻¹' {a} ∧
      hW.isWeinsteinStructure.IsAttachingSphere p a (fun u ↦ ((γ u : {x | f x ≤ a}) : M)) ∧
      IsHorizontalMap (𝓡 m) (SmoothForm.kerDistribution (fillingContactForm
        (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
          hW.isRegularValue_lower hn (by simp)
          hW.isWeinsteinStructure.isGeneralizedMorse.contMDiff) ω)
        (hW.isWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel hn
          hW.isRegularValue_lower).isStrongFilling.fieldSection)) γ := by
  have hf := hW.isWeinsteinStructure.isGeneralizedMorse.contMDiff
  have ha := hW.isRegularValue_lower
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) ha hn
  have := isManifold_scalarRegularSublevel ha hn (by simp) hf
  -- The critical level `f p` bounds a band free of critical points above `a`.
  obtain ⟨c, -, hsub, hc⟩ := hW.exists_criticalPoints_inter_preimage_Ico_eq_empty
  have hpc : f p = c := hsub ⟨hp.mem_criticalPoints, hpab⟩
  have hc' : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a (f p) = ∅ := hpc ▸ hc
  have hap := (hW.criticalPoints_inter_subset_preimage_Ioo ⟨hp.mem_criticalPoints, hpab⟩).1
  obtain ⟨τ, hτA⟩ := hW.isWeinsteinStructure.exists_isAttachingSphere hp hm hap
  have hτr := hτA.range_eq hc'
  obtain ⟨γ, hγ, hγe⟩ := exists_isSmoothEmbedding_lift_boundary_scalarRegularSublevel ha hn
    (by simp) hf (by simp) le_rfl (hτA.contMDiff hc') (hτA.injective hc')
    (hτA.injective_mfderiv hc') fun u ↦ (hτr.le ⟨u, rfl⟩).2
  refine ⟨γ, hγe, hγ ▸ hτr, hγ ▸ hτA, ?_⟩
  exact hW.isWeinsteinStructure
    |>.isHorizontalMap_kerDistribution_fillingContactForm_of_range_subset_stableSet hn ha hp
      (hγ ▸ hτr.le.trans inter_subset_left)

end IsElementaryWeinsteinCobordism

end SymplecticGeometry

end
