/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Framing
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere.Parametrized
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Cobordism
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere.Framing

/-!
# Attaching critical Weinstein handles to a Weinstein domain

Let `(W, σ, Y, f, c)` be a compact Weinstein domain of dimension `2 (k + 1)`, and
`Λ : Fin m → Sᵏ → W` a family of parametrized spheres in it, where `Sᵏ` is the unit sphere of
`ℝᵏ⁺¹`. Attaching `m` critical Weinstein handles along the spheres `Λ j` gives a new Weinstein
domain. Neither Tau Ceti nor the library glues Weinstein manifolds, so the result of the
attachment is not a construction but a predicate on its outcome:
`SymplecticGeometry.IsCriticalHandleAttachment σ Y f c Λ ω' X' F' c₀ c₁ e` says that the
Weinstein structure `(ω', X', F')` on a boundaryless manifold `M` of dimension `2 (k + 1)`,
together with the levels `c₀ < c₁` and the map `e : W → M`, is such an attachment:

* `(W, σ, Y, f, c)` is a Weinstein domain, and `(ω', X', F')` is an elementary Weinstein
  cobordism between the levels `c₀` and `c₁`;
* `e` is a smooth embedding of `W` onto the sublevel `{F' ≤ c₀}` that pulls `ω'` back to `σ`
  and carries `Y` to `X'`;
* `e` maps the critical points of `f`, all interior, onto the critical points of `F'` in
  `{F' ≤ c₀}`, preserving nondegeneracy and the Morse index (the functions themselves need not
  correspond);
* the critical points of `F'` in `{c₀ ≤ F' ≤ c₁}` are `m` nondegenerate points `p j` of index
  `k + 1`, indexed bijectively by `Fin m`;
* the stable set of `p j` for the flow of `X'` meets the level `{F' = c₀}` in the image of
  `e ∘ Λ j`, and `e ∘ Λ j` is a smooth embedding that defines the same framing
  (`SymplecticGeometry.FramingRel`) as the attaching sphere of `p j`: the image in a local
  stable disc at `p j` of the round sphere of a small radius `s`, under a linear equivalence of
  `ℝᵏ⁺¹` with the stable subspace that takes the Euclidean norm to the negative of the critical
  Hessian of `F'`, carried down to the level `c₀` along the flow.

The new domain is then the regular sublevel `{F' ≤ c₁}`, a Weinstein domain by
`SymplecticGeometry.IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel`.

## Main declarations

* `SymplecticGeometry.IsCriticalHandleAttachment`: the predicate above.
* `SymplecticGeometry.IsCriticalHandleAttachment.isMorseOn`: if `f` is Morse on the interior of
  `W`, then `F'` is Morse on the open sublevel `{F' < c₁}`.
* `SymplecticGeometry.IsCriticalHandleAttachment.comp_orthogonal` and
  `SymplecticGeometry.isCriticalHandleAttachment_comp_orthogonal_iff`: reparametrizing each
  sphere `Λ j` by an orthogonal transformation of `Sᵏ` does not change the predicate.
* `SymplecticGeometry.IsCriticalHandleAttachment.exists_criticalPoints_forall_framingRel`: the
  critical points can be chosen so that `e ∘ Λ j` defines the same framing as every attaching
  sphere of `p j` at the level `c₀`, not only the one that the predicate provides.

## Implementation notes

The attachment lives in a boundaryless manifold `M`: the sublevel `{F' ≤ c₀}` stands for the
old domain and `{F' ≤ c₁}` for the new one, as in the library's other handle files, which work
inside one Weinstein manifold. The map `e` identifies `W` with the lower sublevel; only the
symplectic form and the Liouville field are required to correspond, since a construction through
the completion of `W` changes the function on a collar of the boundary.

A sphere in `M` has many parametrizations. The attaching sphere of `p j`, in the sense of
`SymplecticGeometry.IsWeinsteinStructure.IsAttachingSphere`, is carried by
`SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc` and a continuous linear equivalence
`L` of `ℝᵏ⁺¹` with the stable subspace such that `-H (L u) (L u) = ‖u‖ ^ 2`, where `H` is the
critical Hessian `TauCeti.criticalHessian` of `F'` at `p j`
(`SymplecticGeometry.IsGradientLike.exists_continuousLinearEquiv_stableSubspace`). The radius
`s` is small enough that `s * ‖L‖` is less than the radius of a ball of the
disc on which `-H` read through the disc decreases strictly along the forward orbits
(`SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc.IsHessianStrictAntiRadius`), that the
image of the closed ball of radius `s` lies in an open set whose points of the stable set are on
the disc, and that the sphere lies above the level `c₀`; then the
sphere is a level of a function that decreases along the orbits, and each
orbit of the stable set crosses it at most once. A linear isometry for the norm of the chart
would not do: nothing ties that norm to the linearization of `X'`, and in a skewed chart the
orbits of the linearized field cross every small round sphere twice, so that the map carried down
to the level is not injective. The radius is small because the disc describes the stable set only
near `p j`. The parametrization is fixed only up to the choice of the disc, of `L` and of the
radius; two choices of `L` differ by an orthogonal transformation of `ℝᵏ⁺¹`. Since
`(ω', X', F')` is an elementary cobordism, `F'` has no critical point in
`F' ⁻¹' Ico c₀ (F' (p j))`
(`IsElementaryWeinsteinCobordism.exists_criticalPoints_inter_preimage_Ico_eq_empty`),
so any two such choices give smooth embeddings that define the same framing
(`SymplecticGeometry.IsWeinsteinStructure.framingRel_of_isAttachingSphere`). The predicate asks
that `e ∘ Λ j` defines the same framing as one such choice, so it does not depend on which one
(`IsCriticalHandleAttachment.exists_criticalPoints_forall_framingRel`).
That this relation is an equivalence relation stable under orthogonal reparametrization
(`SymplecticGeometry.FramingRel.trans`, `SymplecticGeometry.framingRel_comp_orthogonal`) is
what makes the predicate depend on each `Λ j` only up to `O(k + 1)`.

## References

* [A. Weinstein, *Contact surgery and symplectic handlebodies*][Weinstein1991]
* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], §6
* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Section 11.1 (Weinstein cobordisms) and Lemma 11.13 (attaching spheres)
-/

public section

open Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 * k + 1 + 1)) W]
  [IsManifold (𝓡∂ (2 * k + 1 + 1)) ∞ W]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) M]
  [IsManifold (𝓡 (2 * k + 1 + 1)) (⊤ : ℕ∞) M] [T2Space M]

/-- **Attaching critical Weinstein handles.** Let `Λ : Fin m → Sᵏ → W` be a family of spheres in a
manifold `W` with boundary of dimension `2 (k + 1)`. The Weinstein structure `(ω', X', F')` on
the boundaryless manifold `M`, with the levels `c₀ < c₁` and the map `e : W → M`, is obtained by
attaching `m` critical handles to `(W, σ, Y, f, c)` along the spheres `Λ j`:

* `(W, σ, Y, f, c)` is a Weinstein domain;
* `(ω', X', F')` is an elementary Weinstein cobordism between `c₀` and `c₁`;
* `e` is a smooth embedding onto `{F' ≤ c₀}` with `e^* ω' = σ` and `de (Y x) = X' (e x)`;
* `e` maps the critical points of `f` on the interior of `W` onto the critical points of `F'` in
  `{F' ≤ c₀}`, and at each of them preserves nondegeneracy and the Morse index;
* the critical points of `F'` in `{c₀ ≤ F' ≤ c₁}` are `m` nondegenerate points `p j` of index
  `k + 1`, with `p` injective;
* for each `j`, the stable set of `p j` meets `{F' = c₀}` in the image of `e ∘ Λ j`, and
  `e ∘ Λ j` is a smooth embedding `g` that defines the same framing as a smooth embedding `γ`
  that is an attaching sphere of `p j` at the level `c₀`
  (`IsWeinsteinStructure.IsAttachingSphere`): `γ u = φ_{τ(u)} (ι (s • L u))`. Here `φ` is the
  flow of `X'`, `ι` a local stable disc at `p j` with left inverse `π` and radius `ρ`, over the
  stable subspace of the
  linearization of `X'` at `p j`, and `L` a continuous linear equivalence of `ℝᵏ⁺¹` with that
  subspace such that `-H (L u) (L u) = ‖u‖ ^ 2` for every `u`, `H` being the critical Hessian
  of `F'` at `p j`. The radius `s > 0` is such that `s * ‖L‖ < ρ'` for a radius
  `ρ' ∈ (0, ρ]` on which the forward orbit of each `ι z` stays on the
  disc and, for `z ≠ 0`, `t ↦ -H (π (φ_t (ι z))) (π (φ_t (ι z)))` has a negative derivative at
  each `t ≥ 0` and is strictly antitone on `[0, ∞)` (`LocalStableDisc.IsHessianStrictAntiRadius`);
  the points `ι (L v)` with `‖v‖ ≤ s` lie in an open set whose points of the stable set of `p j`
  are on the disc, and the points `ι (s • L u)` lie above the level `c₀`.
  Finally `τ(u)` is the time at which the orbit of `ι (s • L u)` crosses the level `c₀`.
  At the lower level of an elementary Weinstein cobordism, such a `γ` exists, with image the
  stable set on that level, and lifts to a smooth embedding into the boundary of the sublevel
  (`IsElementaryWeinsteinCobordism.exists_attachingSphere`).

Beyond the Weinstein domain, `f` enters only through its critical points, not its values; the
new domain is the sublevel `{F' ≤ c₁}`. -/
structure IsCriticalHandleAttachment (σ : SmoothTwoForm (𝓡∂ (2 * k + 1 + 1)) W)
    (Y : (x : W) → TangentSpace (𝓡∂ (2 * k + 1 + 1)) x) (f : W → ℝ) (c : ℝ)
    (Λ : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → W)
    (ω' : SmoothTwoForm (𝓡 (2 * k + 1 + 1)) M)
    (X' : (x : M) → TangentSpace (𝓡 (2 * k + 1 + 1)) x) (F' : M → ℝ) (c₀ c₁ : ℝ)
    (e : W → M) : Prop where
  /-- The old domain is a Weinstein domain with top level `c`. -/
  isWeinsteinDomain : IsWeinsteinDomain σ Y f c
  /-- The structure is an elementary Weinstein cobordism between the two levels. -/
  isElementaryWeinsteinCobordism : IsElementaryWeinsteinCobordism ω' X' F' c₀ c₁
  /-- The map is a smooth embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡∂ (2 * k + 1 + 1)) (𝓡 (2 * k + 1 + 1)) ∞ e
  /-- The image of the map is the lower sublevel. -/
  range_eq : range e = F' ⁻¹' Iic c₀
  /-- The map pulls the symplectic form back to that of the domain. -/
  mpullback_eq : SmoothForm.mpullback e isSmoothEmbedding.contMDiff ω' = σ
  /-- The map carries the Liouville field of the domain to that of the structure. -/
  mfderiv_apply : ∀ x, mfderiv (𝓡∂ (2 * k + 1 + 1)) (𝓡 (2 * k + 1 + 1)) e x (Y x) = X' (e x)
  /-- The map sends the critical points of `f` on the interior onto those of `F'` in the lower
  sublevel. -/
  image_criticalPoints :
    (fun x : (𝓡∂ (2 * k + 1 + 1)).interior W ↦ e x) ''
        criticalPoints (𝓡 (2 * k + 1 + 1)) (fun x : (𝓡∂ (2 * k + 1 + 1)).interior W ↦ f x) =
      criticalPoints (𝓡 (2 * k + 1 + 1)) F' ∩ F' ⁻¹' Iic c₀
  /-- At a critical point of `f`, the map preserves nondegeneracy. -/
  isManifoldNondegenerateCriticalPoint_iff : ∀ x : (𝓡∂ (2 * k + 1 + 1)).interior W,
    x ∈ criticalPoints (𝓡 (2 * k + 1 + 1)) (fun x : (𝓡∂ (2 * k + 1 + 1)).interior W ↦ f x) →
      (IsManifoldNondegenerateCriticalPoint (𝓡 (2 * k + 1 + 1))
          (fun x : (𝓡∂ (2 * k + 1 + 1)).interior W ↦ f x) x ↔
        IsManifoldNondegenerateCriticalPoint (𝓡 (2 * k + 1 + 1)) F' (e x))
  /-- At a critical point of `f`, the map preserves the Morse index. -/
  manifoldMorseIndex_eq : ∀ x : (𝓡∂ (2 * k + 1 + 1)).interior W,
    x ∈ criticalPoints (𝓡 (2 * k + 1 + 1)) (fun x : (𝓡∂ (2 * k + 1 + 1)).interior W ↦ f x) →
      manifoldMorseIndex (𝓡 (2 * k + 1 + 1))
          (fun x : (𝓡∂ (2 * k + 1 + 1)).interior W ↦ f x) x =
        manifoldMorseIndex (𝓡 (2 * k + 1 + 1)) F' (e x)
  /-- The critical points in the cobordism are `m` nondegenerate points of index `k + 1`, whose
  stable sets meet the lower level in the spheres `e ∘ Λ j`, with the framing of their attaching
  spheres. -/
  exists_criticalPoints : ∃ p : Fin m → M, Function.Injective p ∧
    criticalPoints (𝓡 (2 * k + 1 + 1)) F' ∩ F' ⁻¹' Icc c₀ c₁ = range p ∧ ∀ j,
      IsManifoldNondegenerateCriticalPoint (𝓡 (2 * k + 1 + 1)) F' (p j) ∧
      manifoldMorseIndex (𝓡 (2 * k + 1 + 1)) F' (p j) = k + 1 ∧
      isElementaryWeinsteinCobordism.isWeinsteinStructure.flow.stableSet (p j) ∩ F' ⁻¹' {c₀} =
        range (e ∘ Λ j) ∧
      ∃ g γ : SmoothEmbedding (𝓡 k) (𝓡 (2 * k + 1 + 1)) ∞
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) M,
        ⇑g = e ∘ Λ j ∧
        isElementaryWeinsteinCobordism.isWeinsteinStructure.IsAttachingSphere (p j) c₀ ⇑γ ∧
        FramingRel g γ

variable {σ : SmoothTwoForm (𝓡∂ (2 * k + 1 + 1)) W}
  {Y : (x : W) → TangentSpace (𝓡∂ (2 * k + 1 + 1)) x} {f : W → ℝ} {c : ℝ}
  {Λ : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → W}
  {ω' : SmoothTwoForm (𝓡 (2 * k + 1 + 1)) M}
  {X' : (x : M) → TangentSpace (𝓡 (2 * k + 1 + 1)) x} {F' : M → ℝ} {c₀ c₁ : ℝ} {e : W → M}

namespace IsCriticalHandleAttachment

/-- **The attached structure is Morse below the upper level.** If `M` is obtained from the
Weinstein domain `W` by attaching critical handles, and the function `f` of `W` is Morse on the
interior of `W`, then `F'` is Morse on the open sublevel `{F' < c₁}`. -/
theorem isMorseOn (h : IsCriticalHandleAttachment σ Y f c Λ ω' X' F' c₀ c₁ e)
    (hf : IsMorse (𝓡 (2 * k + 1 + 1)) fun x : (𝓡∂ (2 * k + 1 + 1)).interior W ↦ f x) :
    IsMorseOn (𝓡 (2 * k + 1 + 1)) F' (F' ⁻¹' Iio c₁) := by
  have hF := h.isElementaryWeinsteinCobordism.isWeinsteinStructure.isGeneralizedMorse.contMDiff
  refine (isMorseOn_iff_criticalPoints_of_subset_interior
    (by simp [ModelWithCorners.interior_eq_univ])).2
    ⟨(hF.of_le (by simp)).contMDiffOn, fun x hx hxc ↦ ?_⟩
  obtain ⟨p, -, hp, hpj⟩ := h.exists_criticalPoints
  by_cases hx₀ : c₀ ≤ F' x
  · have hxp : x ∈ range p := hp ▸ ⟨hxc, hx₀, (mem_preimage.1 hx).le⟩
    obtain ⟨j, rfl⟩ := hxp
    exact (hpj j).1
  · have hx' : x ∈ criticalPoints (𝓡 (2 * k + 1 + 1)) F' ∩ F' ⁻¹' Iic c₀ :=
      ⟨hxc, (not_le.1 hx₀).le⟩
    rw [← h.image_criticalPoints] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact (h.isManifoldNondegenerateCriticalPoint_iff y hy).1
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hy)

/-- **Orthogonal reparametrization of the attaching spheres.** If `M` is obtained from `W` by
attaching critical handles along the spheres `Λ j`, it is also obtained by attaching them along
the spheres `Λ j ∘ A j`, for orthogonal transformations `A j` of `Sᵏ`. -/
theorem comp_orthogonal (h : IsCriticalHandleAttachment σ Y f c Λ ω' X' F' c₀ c₁ e)
    (A : Fin m → Matrix.orthogonalGroup (Fin (k + 1)) ℝ) :
    IsCriticalHandleAttachment σ Y f c (fun j ↦ Λ j ∘ orthogonalToDiffSphere k ∞ (A j))
      ω' X' F' c₀ c₁ e := by
  obtain ⟨p, hpi, hp, hpj⟩ := h.exists_criticalPoints
  refine { h with exists_criticalPoints := ⟨p, hpi, hp, fun j ↦ ?_⟩ }
  obtain ⟨hnd, hind, hst, g, γ, hg, hγ, hgγ⟩ := hpj j
  refine ⟨hnd, hind, ?_, g.compDiffeomorph (orthogonalToDiffSphere k ∞ (A j)), γ, ?_, hγ,
    (framingRel_comp_orthogonal g (A j)).trans hgγ⟩
  · rw [hst, ← Function.comp_assoc]
    exact ((orthogonalToDiffSphere k ∞ (A j)).surjective.range_comp _).symm
  · funext u
    rw [SmoothEmbedding.compDiffeomorph_apply, hg]
    simp only [Function.comp_apply]

/-- **The framing condition holds for every attaching sphere.** If `M` is obtained from `W` by
attaching critical handles along the spheres `Λ j`, its critical points `p j` in the cobordism
can be chosen as in `IsCriticalHandleAttachment.exists_criticalPoints` so that, moreover, every
smooth embedding `g` with `⇑g = e ∘ Λ j` defines the same framing as every smooth embedding `γ`
that is an attaching sphere of `p j` at the level `c₀`, whatever local stable disc, normalizing
map and radius `γ` is built from. -/
theorem exists_criticalPoints_forall_framingRel
    (h : IsCriticalHandleAttachment σ Y f c Λ ω' X' F' c₀ c₁ e) :
    ∃ p : Fin m → M, Function.Injective p ∧
      criticalPoints (𝓡 (2 * k + 1 + 1)) F' ∩ F' ⁻¹' Icc c₀ c₁ = range p ∧ ∀ j,
        IsManifoldNondegenerateCriticalPoint (𝓡 (2 * k + 1 + 1)) F' (p j) ∧
        manifoldMorseIndex (𝓡 (2 * k + 1 + 1)) F' (p j) = k + 1 ∧
        h.isElementaryWeinsteinCobordism.isWeinsteinStructure.flow.stableSet (p j) ∩
          F' ⁻¹' {c₀} = range (e ∘ Λ j) ∧
        (∃ g γ : SmoothEmbedding (𝓡 k) (𝓡 (2 * k + 1 + 1)) ∞
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) M,
          ⇑g = e ∘ Λ j ∧
          h.isElementaryWeinsteinCobordism.isWeinsteinStructure.IsAttachingSphere (p j) c₀ ⇑γ) ∧
        ∀ g γ : SmoothEmbedding (𝓡 k) (𝓡 (2 * k + 1 + 1)) ∞
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) M,
          ⇑g = e ∘ Λ j →
          h.isElementaryWeinsteinCobordism.isWeinsteinStructure.IsAttachingSphere (p j) c₀ ⇑γ →
          FramingRel g γ := by
  obtain ⟨p, hpi, hp, hpj⟩ := h.exists_criticalPoints
  -- Every critical point of the cobordism lies on one level `a`, and `F'` has no critical point
  -- in `F' ⁻¹' Ico c₀ a`.
  obtain ⟨a, -, hsub, ha⟩ :=
    h.isElementaryWeinsteinCobordism.exists_criticalPoints_inter_preimage_Ico_eq_empty
  refine ⟨p, hpi, hp, fun j ↦ ?_⟩
  obtain ⟨hnd, hind, hst, g₀, γ₀, hg₀, hγ₀, hgγ₀⟩ := hpj j
  have hpa : F' (p j) = a := hsub (hp ▸ mem_range_self j)
  refine ⟨hnd, hind, hst, ⟨g₀, γ₀, hg₀, hγ₀⟩, fun g γ hg hγ ↦ ?_⟩
  have hgg₀ : g = g₀ := SmoothEmbedding.ext fun u ↦ by rw [hg, hg₀]
  exact hgg₀ ▸ hgγ₀.trans
    (IsWeinsteinStructure.framingRel_of_isAttachingSphere (hpa ▸ ha) γ₀ γ hγ₀ hγ)

end IsCriticalHandleAttachment

/-- **The predicate depends on each sphere only up to `O(k + 1)`.** Reparametrizing each sphere
`Λ j` by an orthogonal transformation `A j` of `Sᵏ` does not change whether `(ω', X', F')` with
`c₀`, `c₁` and `e` is obtained from `W` by attaching critical handles along them. -/
theorem isCriticalHandleAttachment_comp_orthogonal_iff
    (A : Fin m → Matrix.orthogonalGroup (Fin (k + 1)) ℝ) :
    IsCriticalHandleAttachment σ Y f c (fun j ↦ Λ j ∘ orthogonalToDiffSphere k ∞ (A j))
        ω' X' F' c₀ c₁ e ↔
      IsCriticalHandleAttachment σ Y f c Λ ω' X' F' c₀ c₁ e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_orthogonal A⟩
  have hΛ : (fun j ↦ (Λ j ∘ orthogonalToDiffSphere k ∞ (A j)) ∘
      orthogonalToDiffSphere k ∞ (A j)⁻¹) = Λ := by
    funext j u
    rw [Function.comp_apply, Function.comp_apply, ← Diffeomorph.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Diffeomorph.one_apply]
  rw [← hΛ]
  exact h.comp_orthogonal fun j ↦ (A j)⁻¹

end SymplecticGeometry

end
