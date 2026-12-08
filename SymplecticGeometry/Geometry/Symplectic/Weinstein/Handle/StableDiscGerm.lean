/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Flow
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import SymplecticGeometry.LinearAlgebra.BilinearForm.DefiniteSplit

/-!
# Weinstein homotopies with a split stable disc

This file bundles the data that the construction of a Stein structure near the stable disc of a
nondegenerate critical point `p` passes from one step to the next
(`Weinstein/Handle/SteinGerm.lean`). Both steps end at a Weinstein homotopy starting at the given
structure `(σ, X, f)`, together with a Weinstein structure `(σ₁, X₁, f₁)` for which `p` is a
nondegenerate critical point of the Morse index of `f`, a level disc `ι` of radius `r > 1` in the
stable set of `p`, the compact part `Δ⁻` of that stable set between a level `a₂` and `0`, an
almost complex structure `J'` that splits the critical Hessian of `f₁` at `p` along the tangent
space of `ι` at `0`, and an open set around `Δ⁻` and `{f ≤ 0}` on which `J'` is a given `J₀`.
These are the fields of `SymplecticGeometry.StableDiscGerm`.

The first step, the point model at `p` followed by a Stein structure along the disc, has
`(σ₁, X₁, f₁)` the end of its homotopy, and adds a local Stein structure near the disc: this is
`SymplecticGeometry.LocalSteinGerm`, which extends `StableDiscGerm`. The second step, the
`SymplecticGeometry.SteinGerm` of `Weinstein/Handle/SteinGerm.lean`, extends it as well.

## Main definitions

* `SymplecticGeometry.StableDiscGerm`: a Weinstein homotopy with a structure whose stable disc
  at `p` is split by an almost complex structure.
* `SymplecticGeometry.LocalSteinGerm`: the point model at `p` with a Stein structure along its
  stable disc.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  the proof of Theorem 13.6
-/

public section

open scoped Manifold ContDiff Topology

open TauCeti

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

open Metric in
/-- **A Weinstein homotopy with a split stable disc.** For a structure `(σ, X, f)` on `M`, an
almost complex structure `J₀`, a point `p` and a level `a₂`, this bundles
* a Weinstein homotopy `(ωt, Xt, ft)` starting at `(σ, X, f)`;
* a Weinstein structure `(σ₁, X₁, f₁)` with `p` a nondegenerate critical point of `f₁` and
  `f₁ p = f p`, where the Morse indices of `f` and of `f₁` at `p` are the same number `k`;
* a smooth embedding `ι : ℝᵏ → M` with `ι 0 = p` and a radius `r > 1`, such that `ι '' ball 0 r`
  lies in the stable set `S₁` of `p` for `(σ₁, X₁, f₁)`, `f₁ (ι x) = f p * (1 - ‖x‖ ^ 2)` on that
  ball, `S₁ ∩ {f₁ ≥ 0} = ι '' closedBall 0 1`, and `Δ⁻ = S₁ ∩ f₁ ⁻¹' [a₂, 0]` is compact;
* an almost complex structure `J'` such that the critical Hessian `H` of `f₁` at `p` splits
  definitely along the range `T` of the derivative of `ι` at `0` and `J' p`
  (`LinearMap.BilinForm.HasDefiniteSplit`: for some `J' p`-invariant complement `C₁` of
  `T ⊔ J' p T`, `H` is negative definite on `T`, positive definite on `J' p T ⊔ C₁`, and
  `H v w = 0` for `v ∈ T` and `w ∈ J' p T ⊔ C₁`), and an open set `G'` around `Δ⁻` and
  `{f ≤ 0}` on which `J' = J₀`.

Both `SymplecticGeometry.LocalSteinGerm`, where `(σ₁, X₁, f₁)` is the end of the homotopy, and
`SymplecticGeometry.SteinGerm`, where it is the end of a first part of the homotopy, extend
this structure. -/
@[ext]
structure StableDiscGerm [T2Space M] (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) (J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
    (p : M) (a₂ : ℝ) where
  /-- The forms of the homotopy. -/
  ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M
  /-- The fields of the homotopy. -/
  Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x
  /-- The functions of the homotopy. -/
  ft : unitInterval → M → ℝ
  isWeinsteinHomotopy : IsWeinsteinHomotopy ωt Xt ft
  ωt_zero : ωt 0 = σ
  Xt_zero : Xt 0 = X
  ft_zero : ft 0 = f
  /-- The form of the intermediate structure. -/
  σ₁ : SmoothTwoForm 𝓘(ℝ, E) M
  /-- The field of the intermediate structure. -/
  X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x
  /-- The function of the intermediate structure. -/
  f₁ : M → ℝ
  isWeinsteinStructure₁ : IsWeinsteinStructure σ₁ X₁ f₁
  isManifoldNondegenerateCriticalPoint₁ : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₁ p
  f₁_apply : f₁ p = f p
  /-- The Morse index of `f` at `p`. -/
  k : ℕ
  manifoldMorseIndex_eq : manifoldMorseIndex 𝓘(ℝ, E) f p = k
  manifoldMorseIndex₁_eq : manifoldMorseIndex 𝓘(ℝ, E) f₁ p = k
  /-- The disc in the stable set of `p`. -/
  ι : EuclideanSpace ℝ (Fin k) → M
  /-- The radius of the open ball that `ι` sends into the stable set of `p`. -/
  r : ℝ
  isSmoothEmbedding : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (⊤ : ℕ∞) ι
  ι_zero : ι 0 = p
  one_lt_r : 1 < r
  image_ball_subset : ι '' ball 0 r ⊆ isWeinsteinStructure₁.flow.stableSet p
  f₁_ι (x : EuclideanSpace ℝ (Fin k)) : x ∈ ball 0 r → f₁ (ι x) = f p * (1 - ‖x‖ ^ 2)
  stableSet_inter_Ici : isWeinsteinStructure₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Ici 0 =
    ι '' closedBall 0 1
  isCompact_stableSet_inter_Icc :
    IsCompact (isWeinsteinStructure₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0)
  /-- The almost complex structure that splits the Hessian of `f₁` at `p` along the disc. -/
  J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  hasDefiniteSplit : LinearMap.BilinForm.HasDefiniteSplit
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 : EuclideanSpace ℝ (Fin k) →L[ℝ] E).range
    (J'.toEndomorphism p : E →L[ℝ] E).toLinearMap (criticalHessian 𝓘(ℝ, E) f₁ p).toBilinForm
  /-- The open set on which `J'` is `J₀`. -/
  G' : Set M
  isOpen_G' : IsOpen G'
  stableSet_inter_Icc_subset_G' : isWeinsteinStructure₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ G'
  preimage_Iic_subset_G' : f ⁻¹' Set.Iic 0 ⊆ G'
  toEndomorphism_eq (x : M) : x ∈ G' → J'.toEndomorphism x = J₀.toEndomorphism x

open Metric in
/-- **The point model with a Stein structure along its stable disc.** For a structure `(σ, X, f)`
on `M`, an almost complex structure `J₀`, a point `p` and levels `a₂` and `ε`, this extends
`StableDiscGerm σ X f J₀ p a₂`, whose intermediate structure `(σ₁, X₁, f₁)` is here the end
`(ωt 1, Xt 1, ft 1)` of the homotopy, by
* an open set `U ∋ p` on which `f > 0` and in which every zero of `X` and of every `Xt t` is
  `p`, and a compact `K ⊆ U` off which the homotopy is fixed, such that every `ft t` maps `K`
  into `(f p - ε, f p + ε)` and keeps as regular values the regular values of `f` outside that
  interval;
* the inclusion of `ι '' sphere 0 1` in `Δ⁻ = S₁ ∩ f₁ ⁻¹' [a₂, 0]`;
* a function `φ`, an open set `V` and a Stein structure `(J'|V, ω', X', φ|V)` on all of `V`, with
  `ω'` closed, `X'` a smooth Liouville field of `ω'`, gradient-like for the smooth `φ|V`, and
  `X' = X₁` and `φ = f₁` on `ι '' closedBall 0 1`;
* an open set `G ⊆ V` around `Δ⁻`, `p` and `G'`, on which `φ = f₁`, `ω' = σ₁` and `X' = X₁`;
* a radius `r' > 1` with `ι '' ball 0 r' ⊆ V`, such that the pullbacks of `ω'` and of `σ₁|V`
  along `ι` vanish on `ball 0 r'`, and every form `σ₁|V + s • (ω' - σ₁|V)`, `s ∈ [0, 1]`, is
  nondegenerate at the points of `ι '' closedBall 0 1`.

So `(ω', X', φ|V)`, with `N = G` and the compact `Δ⁻ ∪ {p}`, is a local structure near
`ι '' closedBall 0 1` to which
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet` applies. -/
@[ext]
structure LocalSteinGerm [T2Space M] (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) (J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
    (p : M) (a₂ ε : ℝ) extends StableDiscGerm σ X f J₀ p a₂ where
  ωt_one : ωt 1 = σ₁
  Xt_one : Xt 1 = X₁
  ft_one : ft 1 = f₁
  /-- The open set around `p` in which the homotopy creates no zero of the field. -/
  U : TopologicalSpace.Opens M
  mem_U : p ∈ U
  pos_of_mem_U (x : M) : x ∈ U → 0 < f x
  eq_of_mem_U_of_eq_zero (x : M) : x ∈ U → X x = 0 → x = p
  /-- The compact set off which the homotopy is fixed. -/
  K : Set M
  isCompact_K : IsCompact K
  K_subset_U : K ⊆ U
  eq_of_notMem_K (t : unitInterval) (x : M) : x ∉ K →
    (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x
  eq_of_mem_U_of_Xt_eq_zero (t : unitInterval) (x : M) : x ∈ U → Xt t x = 0 → x = p
  image_K_subset (t : unitInterval) : ft t '' K ⊆ Set.Ioo (f p - ε) (f p + ε)
  isRegularValue (c : ℝ) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c →
    c ∉ Set.Ioo (f p - ε) (f p + ε) → ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c
  image_sphere_subset :
    ι '' sphere 0 1 ⊆ isWeinsteinStructure₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0
  /-- The function of the local Stein structure. -/
  φ : M → ℝ
  /-- The open set of the local Stein structure. -/
  V : TopologicalSpace.Opens M
  /-- The form of the local Stein structure. -/
  ω' : SmoothTwoForm 𝓘(ℝ, E) V
  /-- The field of the local Stein structure. -/
  X' : (x : V) → TangentSpace 𝓘(ℝ, E) x
  isSteinStructureOn : IsSteinStructureOn (J'.restrictOpen V) ω' X' (φ ∘ Subtype.val) ⊤
  isClosed_ω' : ω'.IsClosed
  contMDiff_X' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X')
  isLiouvilleVectorField : IsLiouvilleVectorField ω'.val X'
  contMDiff_φ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ ∘ Subtype.val : V → ℝ)
  isGradientLike : IsGradientLike (φ ∘ Subtype.val : V → ℝ) X'
  eq₁_of_mem_image_closedBall (x : V) : (x : M) ∈ ι '' closedBall 0 1 → X' x = X₁ x ∧ φ x = f₁ x
  /-- The open set on which the local Stein structure is the intermediate structure. -/
  G : Set M
  isOpen_G : IsOpen G
  stableSet_inter_Icc_subset_G : isWeinsteinStructure₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ G
  mem_G : p ∈ G
  G_subset_V : G ⊆ V
  φ_eq_of_mem_G (x : M) : x ∈ G → φ x = f₁ x
  eq₁_of_mem_G (x : V) : (x : M) ∈ G →
    ω'.val x = (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal σ₁).val x ∧
      X' x = X₁ x
  G'_subset_G : G' ⊆ G
  /-- The radius of the open ball that `ι` sends into `V`. -/
  r' : ℝ
  one_lt_r' : 1 < r'
  image_ball_subset_V : ι '' ball 0 r' ⊆ V
  mpullback_ω'_eq_zero : TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (fun z : (⟨ball (0 : EuclideanSpace ℝ (Fin k)) r', isOpen_ball⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) ↦
        (⟨ι z, image_ball_subset_V (Set.mem_image_of_mem ι z.property)⟩ : V)) ω'.val = 0
  mpullback_σ₁_eq_zero : TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (fun z : (⟨ball (0 : EuclideanSpace ℝ (Fin k)) r', isOpen_ball⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) ↦
        (⟨ι z, image_ball_subset_V (Set.mem_image_of_mem ι z.property)⟩ : V))
      (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal σ₁).val = 0
  nondegenerate (x : V) : (x : M) ∈ ι '' closedBall 0 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
    ((SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal σ₁ +
      s • (ω' - SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal σ₁)
        ).bilinFormAt x).Nondegenerate

end SymplecticGeometry

end
