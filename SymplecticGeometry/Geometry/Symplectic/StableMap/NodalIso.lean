/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Iso
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma

/-!
# Families of maps and their sections under a map of normalizations

Let `φ : (Σ i, C i) → (Σ j, C' j)` be a map between the normalizations of two nodal curves, such
as an isomorphism `e : TauCeti.NodalGluing.Iso 𝓘(ℂ) ∞ d d'` of nodal curves presented by
flag-pair data. A family `t ↦ u' t` of maps out of `Σ j, C' j` pulls back to the family
`t ↦ u' t ∘ φ` out of `Σ i, C i`. This file shows that the first-order data of
`SymplecticGeometry.StableMap.Linearization` pull back along `φ`:

* `SymplecticGeometry.StableMap.isSmoothFamily_iff_contMDiff`: a family is smooth exactly when
  `(t, w) ↦ u t w` is smooth on `ℝ × Σ i, C i`, for the charts of the disjoint union;
* `SymplecticGeometry.StableMap.IsSmoothFamily.comp`: a smooth family stays smooth after
  precomposition with a smooth map `φ`, and `IsSmoothFamily.comp_iso` for an isomorphism of nodal
  curves;
* `SymplecticGeometry.StableMap.variation_comp`: the variation of `u' t ∘ φ` at `z` is the
  variation of `u' t` at `φ z`;
* `TauCeti.NodalGluing.Iso.apply_fstPoint_eq_apply_sndPoint`: a map that takes equal values at the
  two points of each node of `d'` does so, after precomposition with an isomorphism, at the two
  points of each node of `d`;
* `SymplecticGeometry.StableMap.sectionDeriv_comp`: for a family of sections `S t w` along `u'`
  and fixed real-linear maps `A z` from the tangent space at `z` to that at `φ z`, the derivative
  of the family `(S t (φ w)).comp (A w)` along `u' t ∘ φ` at `z` is the derivative of `S` at
  `φ z` followed by `A z`, when the chart reading of `S` at `φ z` is differentiable at `t = 0`;
  `differentiableAt_sectionInChart_comp` gives the same differentiability for the precomposed
  family, so that `sectionDeriv_add` applies to sums of such families.

These are the steps, on the side of the maps, of the invariance of regularity under isomorphisms
of thickened maps (Pardon, Definitions 9.2.3 and 9.2.5), where `A z` is the derivative of the
isomorphism at `z`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016]
-/

open scoped Manifold ContDiff

public section

namespace TauCeti.NodalGluing.Iso

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)]
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}

/-- If a map `g` out of the normalization of `d'` takes equal values at the two points of each
flag pair of `d'`, then `g ∘ e` takes equal values at the two points of each flag pair of `d`, for
an isomorphism `e` of nodal curves: `e` carries the two points of a flag pair of `d` to the two
points of a flag pair of `d'`, in one order or the other. -/
theorem apply_fstPoint_eq_apply_sndPoint (e : Iso I n d d') {Y : Type*}
    {g : (Σ i, X' i) → Y} (hg : ∀ f, g (fstPoint d' f) = g (sndPoint d' f)) (f : Flag) :
    g (e (fstPoint d f)) = g (e (sndPoint d f)) := by
  have h : flagRel d' (e (fstPoint d f)) (e (sndPoint d f)) :=
    (e.flagRel_apply_iff _ _).2 ((flagRel_def d _ _).2 ⟨f, .inl ⟨rfl, rfl⟩⟩)
  obtain ⟨f', ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := (flagRel_def d' _ _).1 h
  · rw [h₁, h₂, hg]
  · rw [h₁, h₂, hg]

end TauCeti.NodalGluing.Iso

noncomputable section

namespace SymplecticGeometry

namespace StableMap

open TauCeti

section Families

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {ι' : Type*} {C' : ι' → Type*} [∀ j, TopologicalSpace (C' j)] [∀ j, ChartedSpace ℂ (C' j)]

/-- A family of maps out of the normalization is smooth exactly when `(t, w) ↦ u t w` is smooth on
`ℝ × Σ i, C i`, for the charts of the disjoint union: near a point of `C i`, the disjoint union is
read through the local diffeomorphism `Sigma.mk i`. -/
theorem isSmoothFamily_iff_contMDiff {u : ℝ → (Σ i, C i) → M} :
    IsSmoothFamily I u ↔
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I ∞ fun p : ℝ × (Σ i, C i) ↦ u p.1 p.2 := by
  rw [isSmoothFamily_iff]
  refine ⟨fun hu ⟨t, ⟨i, x⟩⟩ ↦ ?_, fun hu i ↦ ?_⟩
  · exact ((isLocalDiffeomorph_sigmaMk (I := 𝓘(ℝ, ℂ)) (n := ∞) i x).contMDiffAt_comp_prodMap_iff
      le_rfl).1 (hu i (t, x))
  · exact hu.comp (contMDiff_id.prodMap (contMDiff_sigmaMk i))

/-- **Smooth families pull back along smooth maps.** If `t ↦ u' t` is a smooth family of maps out
of `Σ j, C' j` and `φ : (Σ i, C i) → (Σ j, C' j)` is smooth for the real structures of the
components, then `t ↦ u' t ∘ φ` is a smooth family. -/
theorem IsSmoothFamily.comp {u' : ℝ → (Σ j, C' j) → M} (hu : IsSmoothFamily I u')
    {φ : (Σ i, C i) → Σ j, C' j} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ) :
    IsSmoothFamily I fun t ↦ u' t ∘ φ :=
  isSmoothFamily_iff.2 fun i ↦ (isSmoothFamily_iff_contMDiff.1 hu).comp
    (contMDiff_id.prodMap (hφ.comp (contMDiff_sigmaMk i)))

/-- A smooth family of maps out of the normalization of `d'` pulls back to a smooth family along
an isomorphism `e` of nodal curves: `e` is a biholomorphism, hence smooth for the real structures
of the components. -/
theorem IsSmoothFamily.comp_iso [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [∀ j, IsManifold 𝓘(ℂ) ∞ (C' j)]
    {Flag Flag' : Type*} {d : NodalGluing.FlagPairData ι Flag C}
    {d' : NodalGluing.FlagPairData ι' Flag' C'} {u' : ℝ → (Σ j, C' j) → M}
    (hu : IsSmoothFamily I u') (e : NodalGluing.Iso 𝓘(ℂ) ∞ d d') :
    IsSmoothFamily I fun t ↦ u' t ∘ e := by
  refine hu.comp ?_
  simpa only [NodalGluing.Iso.coe_toDiffeomorph, modelWithCornersSelf_restrictScalars] using
    e.toDiffeomorph.contMDiff.restrictScalars ℝ

omit [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ j, TopologicalSpace (C' j)] [∀ j, ChartedSpace ℂ (C' j)] in
/-- The variation at `z` of the pulled-back family `t ↦ u' t ∘ φ` is the variation of `t ↦ u' t`
at `φ z`. -/
@[simp]
theorem variation_comp (u' : ℝ → (Σ j, C' j) → M) (φ : (Σ i, C i) → Σ j, C' j)
    (z : Σ i, C i) : variation I (fun t ↦ u' t ∘ φ) z = variation I u' (φ z) := by
  simp only [variation_def, Function.comp_apply]

end Families

section SectionDeriv

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {ι' : Type*} {C' : ι' → Type*} [∀ j, TopologicalSpace (C' j)] [∀ j, ChartedSpace ℂ (C' j)]
  {u' : ℝ → (Σ j, C' j) → M}
  {S : ∀ t w, TangentSpace 𝓘(ℝ, ℂ) w.2 →L[ℝ] TangentSpace I (u' t w)}
  {φ : (Σ i, C i) → Σ j, C' j}

/-- The chart reading at `z` of the family `(S t (φ w)).comp (A w)` along `t ↦ u' t ∘ φ` is the
chart reading of `S` at `φ z`, followed by the fixed map `A z`. -/
theorem sectionInChart_comp (y : M) (u' : ℝ → (Σ j, C' j) → M)
    (S : ∀ t w, TangentSpace 𝓘(ℝ, ℂ) w.2 →L[ℝ] TangentSpace I (u' t w))
    (φ : (Σ i, C i) → Σ j, C' j)
    (A : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z).2)
    (z : Σ i, C i) :
    sectionInChart y (fun t ↦ u' t ∘ φ) (fun t w ↦ (S t (φ w)).comp (A w)) z =
      fun t ↦ (sectionInChart y u' S (φ z) t).comp (A z) := by
  funext t
  refine (sectionInChart_def _ _ _ _ _).trans ?_
  rw [sectionInChart_def]
  exact (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- If the chart reading of `S` at `φ z` is differentiable at `t`, so is the chart reading at `z`
of the family `(S t (φ w)).comp (A w)` along `t ↦ u' t ∘ φ`. -/
theorem differentiableAt_sectionInChart_comp {y : M}
    {A : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z).2}
    {z : Σ i, C i} {t : ℝ} (hS : DifferentiableAt ℝ (sectionInChart y u' S (φ z)) t) :
    DifferentiableAt ℝ
      (sectionInChart y (fun t ↦ u' t ∘ φ) (fun t w ↦ (S t (φ w)).comp (A w)) z) t := by
  rw [sectionInChart_comp]
  exact hS.clm_comp (differentiableAt_const _)

variable [IsManifold I 1 M]

/-- **The derivative of a family of sections under precomposition.** Let `S t w` be a family of
sections along `t ↦ u' t` out of `Σ j, C' j`, and let `A z` be a fixed real-linear map from the
tangent space at `z` of `Σ i, C i` to the tangent space at `φ z`. If `t ↦ u' t (φ z)` is
continuous at `0` and the reading of `S` in the chart at `u' 0 (φ z)` is differentiable at `0`,
then the derivative at `z` of the family `(S t (φ w)).comp (A w)` along `t ↦ u' t ∘ φ` is the
derivative of `S` at `φ z`, followed by `A z`. -/
theorem sectionDeriv_comp
    {A : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z).2}
    {z : Σ i, C i} (hu : ContinuousAt (fun t ↦ u' t (φ z)) 0)
    (hS : DifferentiableAt ℝ (sectionInChart (u' 0 (φ z)) u' S (φ z)) 0) :
    sectionDeriv (fun t ↦ u' t ∘ φ) (fun t w ↦ (S t (φ w)).comp (A w)) z =
      (sectionDeriv u' S (φ z)).comp (A z) := by
  rw [sectionDeriv_eq_deriv_self (u := fun t ↦ u' t ∘ φ) hu, sectionDeriv_eq_deriv_self hu]
  simp only [Function.comp_apply, sectionInChart_comp]
  -- The fibre `TangentSpace 𝓘(ℝ, ℂ) (φ z).2` of `A z` is `ℂ` only up to unfolding, so the rule for
  -- the derivative of a composite is applied to `A z` read as a map into `ℂ`.
  have key (R : ℝ → ℂ →L[ℝ] E') (B : ℂ →L[ℝ] ℂ) (hR : DifferentiableAt ℝ R 0) :
      deriv (fun t ↦ (R t).comp B) 0 = (deriv R 0).comp B := by
    rw [deriv_clm_comp hR (differentiableAt_const B), deriv_const,
      ContinuousLinearMap.comp_zero, add_zero]
  exact key _ (A z) hS

end SectionDeriv

end StableMap

end SymplecticGeometry

end

end
