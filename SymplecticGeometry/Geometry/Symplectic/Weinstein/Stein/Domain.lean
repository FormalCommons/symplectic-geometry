/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.FiniteType
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Completion
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Global
import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Level
import SymplecticGeometry.Geometry.Symplectic.Liouville.Domain
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph

/-!
# A Weinstein domain in a Stein manifold

Let `(W, σ, Y, f)` be a compact Weinstein domain with top level `c`, modelled on the half-space
`𝓡∂ (n + 1)`, and `E` a finite-dimensional complex vector space of real dimension `n + 1`. This file
puts `W` inside a complex manifold `N` modelled on `E`, carrying a Stein function `φ`, so that the
form `ω_φ = d(-dφ ∘ i)` of `φ` restricts to `σ` on `W`, the embedding sends `Y` to the Liouville
field of `φ` near the boundary of `W`, and every critical point of `φ` is the image of an interior
point of `W`. This is the first half of Giroux's Corollary 18 [Giroux2017]. The second half makes
`∂W` a regular level: after a diffeomorphism of `N`, `W` becomes the sublevel `{ψ ≤ 0}` of a
smooth function `ψ`, strictly plurisubharmonic there, with `∂W` the regular level `{ψ = 0}` and
with the form of `ψ` restricting to `σ`. Restricted to the open sublevel `{ψ < 0}`, this makes
the interior of `W` diffeomorphic to a complex manifold with a negative strictly plurisubharmonic
function whose form is `σ` and whose sublevels `{ψ ≤ -ε}` are compact. Giroux's function is
Morse, while `φ` here is only generalized Morse and `ψ` is only said to have finitely many
critical points in `W`.

## Main results

* `SymplecticGeometry.SteinSublevelEmbedding`: the embedding of a Weinstein domain in a Stein
  manifold as a sublevel, together with the Weinstein structure on the completion and the Stein
  structure on it from which it is built.
* `SymplecticGeometry.IsWeinsteinDomain.exists_isSteinFunction_preimage_Iic_eq_range`: the
  embedding of a compact Weinstein domain in a Stein manifold, with its form, together with a
  function `ρ` whose sublevel `{ρ ≤ 0}` is the image of `W`, whose zero level is the image of `∂W`
  and is crossed upwards by the Liouville field of `φ`, and which is negative at the critical
  points of `φ`, with the Weinstein structure on the re-modelled completion and the homotopy, the
  Stein structure and the diffeotopy from which `N`, `ι`, `φ` and `ρ` are built, as a
  `SymplecticGeometry.SteinSublevelEmbedding`.
* `SymplecticGeometry.IsWeinsteinDomain.exists_isSteinFunction_mpullback_eq`: the embedding of a
  compact Weinstein domain in a Stein manifold, with its form.
* `SymplecticGeometry.IsWeinsteinDomain.exists_isManifoldStrictlyPlurisubharmonicAt_mpullback_eq`:
  the boundary of a compact Weinstein domain as a regular level of a function that is strictly
  plurisubharmonic on its sublevel, with its form and finitely many critical points.
* `SymplecticGeometry.IsWeinsteinDomain.exists_diffeomorph_interior_mpullback_eq`: the interior
  of a compact Weinstein domain is diffeomorphic to a complex manifold with a negative strictly
  plurisubharmonic function `ψ` whose form restricts to `σ`, whose sublevels `{ψ ≤ -ε}` are
  compact, and whose finitely many critical points lie in one of them.

## Implementation notes

The completion `Ŵ` of `W` carries a Weinstein structure `(ω̂, Ŷ, F)`
(`SymplecticGeometry.IsWeinsteinDomain.exists_isWeinsteinStructure_completion`), with `F = c` on
`∂W` and `F > c` on the rest of the end. `Ŵ` is modelled on `EuclideanSpace ℝ (Fin (n + 1))`; a
real linear equivalence of that space with `E` re-models it on `E` (`SymplecticGeometry.Remodel`),
and the Weinstein structure moves there along `(remodelDiffeomorph Φ Ŵ).symm`
(`SymplecticGeometry.IsWeinsteinStructure.pullback`). All critical points of `F` lie below `c`, so
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_top_of_criticalPoints_subset`
gives a Stein structure on all of the re-modelled completion with the same form, whose field is
`Ŷ` above a level `c₀ < c`, and whose critical points lie in `{F ≤ c₀}`. Its function is a Stein
function on the complex manifold `N` of the integrable structure
(`SymplecticGeometry.IsSteinStructureOn.exists_isSteinFunction_of_top`), and `W` maps to `N` by
the inclusion in `Ŵ` followed by the two diffeomorphisms. The form restricts to `σ` by
`SymplecticGeometry.IsStrongFilling.mpullback_toCompletion_completionForm`, the field is `Y` where
`F > c₀` by `SymplecticGeometry.IsStrongFilling.mfderiv_toCompletion_apply`. The critical points
of `φ` lie in `{ρ < 0}`, so they are images of interior points of `W` by
`SymplecticGeometry.SteinSublevelEmbedding.criticalPoints_subset_image_interior`.

The function `ρ` is `F - c` read in `N`, and `{F ≤ c}` is `W` and `{F = c}` is `∂W`
(`SymplecticGeometry.IsWeinsteinDomain.preimage_Iic_completion_eq_range` and
`SymplecticGeometry.IsWeinsteinDomain.preimage_singleton_completion_eq_image_boundary`). For the
regular level, `SymplecticGeometry.IsSteinFunction.exists_diffeomorph_image_eq_mpullback_eq`
(`Weinstein/Stein/Level.lean`) moves `{ρ ≤ 0}` onto the sublevel `{ψ ≤ 0}` of a new function `ψ`
by a diffeomorphism `Θ` with `Θ^* ω_ψ = ω_φ` on `{ρ ≤ 0}`; the critical points of `ψ` there are
among those of `φ`, which lie in the compact image of `W` and are finitely many there, since `φ`
is generalized Morse.

For the interior, the open sublevel `{ψ < 0}` (`Continuous.sublevelOpens`) is the image of the
interior of `W`, since `ι` is injective and sends `∂W` onto `{ψ = 0}`. The inclusion of an open
subset is pseudoholomorphic (`TauCeti.isPseudoholomorphic_ofComplexManifold_subtype_val`), so the
form of the restricted function is the restricted form
(`SymplecticGeometry.mpullback_mextDerivₗ_covectorComplexStructure_of_eq_comp`), and the
restriction of `ι` is a symplectic map between manifolds of the same dimension, hence a local
diffeomorphism (`TauCeti.SmoothTwoForm.IsSymplecticMap.isLocalDiffeomorphAt`), and a
diffeomorphism by `IsLocalDiffeomorph.diffeomorphOfBijective`. Strict plurisubharmonicity and the
critical points restrict to the open subset by
`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp` and `TauCeti.criticalPoints_comp_subtypeVal`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Corollary 18
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Function Module TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

universe u

variable {n : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]
  {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
  {f : W → ℝ} {c : ℝ}

/-- The function `φ` of a `SymplecticGeometry.FixedFormSteinStructure` on `M`, read on a
manifold `N` through a diffeomorphism `e : N → M`, as a smooth function `φ ∘ e` on `N`. -/
noncomputable def FixedFormSteinStructure.φComp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) N] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] {σ₀ : SmoothTwoForm 𝓘(ℝ, E) M}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {g : M → ℝ} (S : FixedFormSteinStructure σ₀ X g)
    (e : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : C^∞⟮𝓘(ℝ, E), N; ℝ⟯ :=
  ⟨S.φ ∘ e, S.isWeinsteinStructure.isGeneralizedMorse.contMDiff.comp e.contMDiff⟩

theorem FixedFormSteinStructure.coe_φComp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) N] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] {σ₀ : SmoothTwoForm 𝓘(ℝ, E) M}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {g : M → ℝ} (S : FixedFormSteinStructure σ₀ X g)
    (e : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : ⇑(S.φComp e) = S.φ ∘ e :=
  ContMDiffMap.coeFn_mk _ _

/-- **A Weinstein domain in a Stein manifold, as a sublevel, with how it is built.** For a
two-form `σW`, a vector field `Y` on `W` and a level `c`, a finite-dimensional complex normed
space `E`, a complex manifold `N` and a manifold `M`, both modelled on `E`, this bundles:
* a smooth injective map `j : W → M`, a form `σ`, a field `Ŷ` and a function `F` on `M` such
  that `j` pulls `σ` back to `σW`, the differential of `j` sends `Y` to `Ŷ`, `{F ≤ c}` is the
  image of `j` and `{F = c}` the image of the boundary of `W`, and every critical point of `F`
  lies in `{F < c}`;
* a `SymplecticGeometry.FixedFormSteinStructure` for `(σ, Ŷ, F)` whose homotopy has its level
  `c₀` (the field `c₁` of the homotopy) below `c`, with Stein structure `(J, σ, X', φ')` on
  all of `M` (`SymplecticGeometry.FixedFormSteinStructure.isSteinStructureOn`);
* a diffeomorphism `e : N → M` such that `φ = φ' ∘ e` is a Stein function on `N`, and `e` pulls
  `σ` back to the form `ω_φ = d(-dφ ∘ i)` of `φ` and `X'` back to the Liouville field `X_φ`
  of `φ`.

The form, the field and the function on `M` are those at the start of the homotopy of `stein`,
but they index its type, so they stay fields. The Weinstein structure `(σ, Ŷ, F)`
(`SymplecticGeometry.SteinSublevelEmbedding.isWeinsteinStructure_σ`) and the rest follow. The
embedding `ι = e⁻¹ ∘ j : W → N` (`SymplecticGeometry.SteinSublevelEmbedding.ι`), the Stein
function `φ` (`SymplecticGeometry.SteinSublevelEmbedding.φ`) and the function `ρ = F ∘ e - c`
(`SymplecticGeometry.SteinSublevelEmbedding.ρ`) are definitions: `(ω_φ, X_φ, φ)` is a Weinstein
structure, `ι` is smooth and injective and pulls `ω_φ` back to `σW`, the differential of `ι`
sends `Y` to `X_φ` near the boundary of `W`, `{ρ ≤ 0}` is the image of `ι` and `{ρ = 0}` the
image of the boundary of `W`, and `X_φ` increases `ρ` along `{ρ = 0}`.

Every critical point of `φ` then lies in `{F ∘ e ≤ c₀}`, hence in `{ρ < 0}`, and is the image
of an interior point of `W`: these are
`SymplecticGeometry.SteinSublevelEmbedding.criticalPoints_subset_preimage_Iic`,
`SymplecticGeometry.SteinSublevelEmbedding.criticalPoints_subset_preimage_Iio` and
`SymplecticGeometry.SteinSublevelEmbedding.criticalPoints_subset_image_interior`.

It is what `SymplecticGeometry.IsWeinsteinDomain.exists_isSteinFunction_preimage_Iic_eq_range`
gives, with `M` the completion of `W`, re-modelled on `E`. -/
structure SteinSublevelEmbedding (σW : SmoothTwoForm (𝓡∂ (n + 1)) W)
    (Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (c : ℝ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : Type*) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] where
  /-- The map of `W` to `M`. -/
  j : W → M
  /-- The map `j` is smooth. -/
  contMDiff_j : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ j
  /-- The map `j` is injective. -/
  injective_j : Injective j
  /-- The form on `M`. -/
  σ : SmoothTwoForm 𝓘(ℝ, E) M
  /-- The field on `M`. -/
  Ŷ : (x : M) → TangentSpace 𝓘(ℝ, E) x
  /-- The function on `M`. -/
  F : M → ℝ
  /-- The diffeomorphism from `N` to `M`. -/
  e : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M
  /-- The map `j` pulls `σ` back to `σW`. -/
  mpullback_j : SmoothForm.mpullback j contMDiff_j σ = σW
  /-- The differential of `j` sends `Y` to `Ŷ`. -/
  mfderiv_j (p : W) : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) j p (Y p) = Ŷ (j p)
  /-- The sublevel `{F ≤ c}` is the image of `j`. -/
  preimage_F_Iic_eq_range : F ⁻¹' Iic c = range j
  /-- The level `{F = c}` is the image of the boundary of `W`. -/
  preimage_F_singleton_eq_image_boundary : F ⁻¹' {c} = j '' (𝓡∂ (n + 1)).boundary W
  /-- Every critical point of `F` lies in `{F < c}`. -/
  criticalPoints_F_subset_preimage_Iio : criticalPoints 𝓘(ℝ, E) F ⊆ F ⁻¹' Iio c
  /-- The Stein structure with the form `σ` on all of `M`, with how it is built. -/
  stein : FixedFormSteinStructure σ Ŷ F
  /-- The level of the homotopy of `stein` lies below `c`. -/
  stein_homotopy_c₁_lt : stein.homotopy.c₁ < c
  /-- The function of `stein`, read in `N`, is a Stein function. -/
  isSteinFunction : IsSteinFunction E (stein.φComp e)
  /-- The diffeomorphism pulls `σ` back to the form of the function of `stein` read in `N`. -/
  mpullback_e :
    SmoothForm.mpullback e e.contMDiff σ =
      mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (stein.φComp e))))
  /-- The diffeomorphism pulls the field of `stein` back to the Liouville field of the function
  of `stein` read in `N`. -/
  mpullback_e_field :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e stein.X' = dCLiouvilleField (stein.φComp e)

namespace SteinSublevelEmbedding

section

omit [T2Space W] [CompactSpace W]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  (S : SteinSublevelEmbedding σW Y c E N M)

/-- The embedding of `W` in `N`: the map `j` read in `N`, `ι = e⁻¹ ∘ j`. -/
noncomputable def ι : W → N :=
  S.e.symm ∘ S.j

theorem ι_def : S.ι = S.e.symm ∘ S.j :=
  (rfl)

/-- The embedding `ι` is smooth. -/
theorem contMDiff_ι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ S.ι := by
  rw [ι_def]
  exact S.e.symm.contMDiff.comp S.contMDiff_j

/-- The embedding `ι` is injective. -/
theorem injective_ι : Injective S.ι := by
  rw [ι_def]
  exact S.e.symm.injective.comp S.injective_j

/-- The Stein function on `N`: the function of `stein` read in `N`, `φ = φ' ∘ e`. -/
noncomputable def φ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯ :=
  S.stein.φComp S.e

theorem φ_def : S.φ = S.stein.φComp S.e :=
  (rfl)

theorem coe_φ : ⇑S.φ = S.stein.φ ∘ S.e := by
  rw [φ_def, FixedFormSteinStructure.coe_φComp]

/-- `φ` is a Stein function. -/
theorem isSteinFunction_φ : IsSteinFunction E S.φ := by
  rw [φ_def]
  exact S.isSteinFunction

/-- `(σ, Ŷ, F)` is a Weinstein structure: the start of the homotopy of `stein`. -/
theorem isWeinsteinStructure_σ : IsWeinsteinStructure S.σ S.Ŷ S.F :=
  S.stein.homotopy.isWeinsteinStructure_start

/-- The function `ρ = F ∘ e - c` on `N`, whose sublevel `{ρ ≤ 0}` is the image of `W`. -/
noncomputable def ρ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯ :=
  ⟨fun y ↦ (S.F ∘ S.e) y - c,
    (S.isWeinsteinStructure_σ.isGeneralizedMorse.contMDiff.comp S.e.contMDiff).sub
      contMDiff_const⟩

theorem coe_ρ : ⇑S.ρ = fun y ↦ (S.F ∘ S.e) y - c :=
  ContMDiffMap.coeFn_mk _ _

theorem ρ_apply (y : N) : S.ρ y = S.F (S.e y) - c := by
  simp only [coe_ρ, comp_apply]

/-- The form `ω_φ`, the Liouville field `X_φ` and `φ` make a Weinstein structure: it is the
pullback by `e` of the Weinstein structure of `stein`. -/
theorem isWeinsteinStructure :
    IsWeinsteinStructure
      (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction S.φ))))
      (dCLiouvilleField S.φ) S.φ := by
  have h := S.stein.isWeinsteinStructure.pullback S.e
  rwa [S.mpullback_e, S.mpullback_e_field, ← S.φ_def, ← S.coe_φ] at h

/-- The embedding `ι` pulls the form of `φ` back to `σW`. -/
theorem mpullback_ι :
    SmoothForm.mpullback S.ι S.contMDiff_ι
      (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction S.φ)))) = σW := by
  rw [SmoothForm.mpullback_congr _ (S.e.symm.contMDiff.comp S.contMDiff_j) S.ι_def, S.φ_def,
    ← S.mpullback_e, ← SmoothForm.mpullback_mpullback _ _ S.contMDiff_j S.e.symm.contMDiff,
    SmoothForm.mpullback_symm_mpullback, S.mpullback_j]

/-- The map `j` sends the boundary of `W` into the level `{F = c}`. -/
theorem F_j_eq_of_mem_boundary {p : W} (hp : p ∈ (𝓡∂ (n + 1)).boundary W) : S.F (S.j p) = c := by
  have h : S.j p ∈ S.F ⁻¹' {c} := by
    rw [S.preimage_F_singleton_eq_image_boundary]
    exact mem_image_of_mem _ hp
  rwa [mem_preimage, mem_singleton_iff] at h

/-- Near the boundary of `W`, the differential of `ι` sends `Y` to the Liouville field of `φ`:
there `F ∘ j` lies above the level of the homotopy of `stein`, where its field is `Ŷ`. -/
theorem eventually_mfderiv_ι : ∀ᶠ p in 𝓝ˢ ((𝓡∂ (n + 1)).boundary W),
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) S.ι p (Y p) = dCLiouvilleField S.φ (S.ι p) := by
  have hU : IsOpen {p : W | S.stein.homotopy.c₁ < S.F (S.j p)} :=
    isOpen_lt continuous_const
      (S.isWeinsteinStructure_σ.isGeneralizedMorse.contMDiff.continuous.comp
        S.contMDiff_j.continuous)
  refine Filter.eventually_of_mem (hU.mem_nhdsSet.2 fun x hx ↦ ?_) fun p hp ↦ ?_
  · rw [mem_ofPred_eq, S.F_j_eq_of_mem_boundary hx]
    exact S.stein_homotopy_c₁_lt
  rw [ι_def, φ_def, ← S.mpullback_e_field, mfderiv_comp_apply p
      (S.e.symm.mdifferentiable (by simp) _) (S.contMDiff_j.mdifferentiable (by simp) p),
    S.mfderiv_j p, comp_apply, ← S.stein.X'_apply_of_lt hp]
  exact S.e.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp)
    (S.e.mfderiv_apply_mpullback (by simp) _) _

/-- The sublevel `{ρ ≤ 0}` is the image of `ι`, as `{F ≤ c}` is the image of `j`. -/
theorem preimage_Iic_eq_range : S.ρ ⁻¹' Iic 0 = range S.ι := by
  have h : S.ρ ⁻¹' Iic 0 = S.e ⁻¹' (S.F ⁻¹' Iic c) := by
    ext y
    rw [mem_preimage, mem_Iic, ρ_apply, sub_nonpos, mem_preimage, mem_preimage, mem_Iic]
  rw [h, S.preimage_F_Iic_eq_range, ι_def, Diffeomorph.range_comp, Diffeomorph.symm_symm]

/-- The level `{ρ = 0}` is the image of the boundary of `W`, as `{F = c}` is its image
by `j`. -/
theorem preimage_zero_eq_image_boundary :
    S.ρ ⁻¹' {0} = S.ι '' (𝓡∂ (n + 1)).boundary W := by
  have h : S.ρ ⁻¹' {0} = S.e ⁻¹' (S.F ⁻¹' {c}) := by
    ext y
    rw [mem_preimage, mem_singleton_iff, ρ_apply, sub_eq_zero, mem_preimage, mem_preimage,
      mem_singleton_iff]
  rw [h, S.preimage_F_singleton_eq_image_boundary, ι_def, image_comp,
    Diffeomorph.symm_image_eq_preimage]

/-- The Liouville field of `φ` increases `ρ` along `{ρ = 0}`: there it is `Ŷ` read through `e`,
and `Ŷ` is gradient-like for `F`, which has no critical point on `{F = c}`. -/
theorem mvfderiv_pos (p : N) (hp : S.ρ p = 0) :
    0 < mvfderiv 𝓘(ℝ, E) S.ρ p (dCLiouvilleField S.φ p) := by
  rw [ρ_apply, sub_eq_zero] at hp
  have hW := S.isWeinsteinStructure_σ
  have hc : S.stein.homotopy.c₁ < S.F (S.e p) := by
    rw [hp]
    exact S.stein_homotopy_c₁_lt
  have hdF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) S.F (S.e p) :=
    hW.isGeneralizedMorse.contMDiff.mdifferentiableAt (by simp)
  rw [coe_ρ, mvfderiv_sub_const, φ_def, ← S.mpullback_e_field,
    VectorField.mvfderiv_comp_apply_mpullback hdF (S.e.isInvertible_mfderiv (by simp)),
    S.stein.X'_apply_of_lt hc]
  refine hW.isGradientLike.mvfderiv_apply_pos fun h ↦ ?_
  have h' := S.criticalPoints_F_subset_preimage_Iio h
  rw [mem_preimage, mem_Iio, hp] at h'
  exact lt_irrefl c h'

end

end SteinSublevelEmbedding

omit [T2Space W] [CompactSpace W] in
/-- Two `SymplecticGeometry.SteinSublevelEmbedding`s are equal if their maps `j`, their
diffeomorphisms `e` and the data of their Stein structures agree. The form, the field and the
function on `M` are those at the start of the homotopy. -/
@[ext]
theorem SteinSublevelEmbedding.ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℂ, E) ∞ N] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] {x y : SteinSublevelEmbedding σW Y c E N M}
    (hj : x.j = y.j) (he : x.e = y.e)
    (hωt : x.stein.homotopy.ωt = y.stein.homotopy.ωt)
    (hXt : x.stein.homotopy.Xt = y.stein.homotopy.Xt)
    (hft : x.stein.homotopy.ft = y.stein.homotopy.ft)
    (hκ : x.stein.homotopy.κ = y.stein.homotopy.κ)
    (hc₀ : x.stein.homotopy.c₁ = y.stein.homotopy.c₁)
    (hl₁ : x.stein.homotopy.l₁ = y.stein.homotopy.l₁)
    (hJ' : x.stein.homotopy.J' = y.stein.homotopy.J')
    (hO' : x.stein.homotopy.O' = y.stein.homotopy.O')
    (hJ₁ : x.stein.J₁ = y.stein.J₁) (hg : x.stein.g = y.stein.g) (hΦ : x.stein.Φ = y.stein.Φ) :
    x = y := by
  have hσ : x.σ = y.σ := by
    rw [← x.stein.homotopy.ωt_zero, ← y.stein.homotopy.ωt_zero, hωt]
  have hŶ : x.Ŷ = y.Ŷ := by
    rw [← x.stein.homotopy.Xt_zero, ← y.stein.homotopy.Xt_zero, hXt]
  have hF : x.F = y.F := by
    rw [← x.stein.homotopy.ft_zero, ← y.stein.homotopy.ft_zero, hft]
  cases x
  cases y
  dsimp only at hj he hσ hŶ hF hωt hXt hft hκ hc₀ hl₁ hJ' hO' hJ₁ hg hΦ
  subst hj he hσ hŶ hF
  congr
  exact FixedFormSteinStructure.ext
    (SteinScalingHomotopy.ext hωt hXt hft hκ hc₀ hl₁ hJ' hO') hJ₁ hg hΦ

omit [T2Space W] [CompactSpace W] in
/-- Every critical point of the Stein function `φ` of a
`SymplecticGeometry.SteinSublevelEmbedding` lies in `{F ∘ e ≤ c₀}`, where `c₀` is the level of
the homotopy of its Stein structure: `φ` is the function of that structure read through the
diffeomorphism `e`. -/
theorem SteinSublevelEmbedding.criticalPoints_subset_preimage_Iic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {N : Type*}
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
    (S : SteinSublevelEmbedding σW Y c E N M) :
    criticalPoints 𝓘(ℝ, E) S.φ ⊆ (S.F ∘ S.e) ⁻¹' Iic S.stein.homotopy.c₁ := fun y hy ↦ by
  rw [S.coe_φ, S.e.isLocalDiffeomorph.criticalPoints_comp (by simp)] at hy
  exact S.stein.criticalPoints_subset_preimage_Iic hy

omit [T2Space W] [CompactSpace W] in
/-- Every critical point of the Stein function `φ` of a
`SymplecticGeometry.SteinSublevelEmbedding` lies in `{ρ < 0}`: it lies in `{F ∘ e ≤ c₀}`, and the
level `c₀` of the homotopy lies below `c`, while `ρ = F ∘ e - c`. -/
theorem SteinSublevelEmbedding.criticalPoints_subset_preimage_Iio {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {N : Type*}
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
    (S : SteinSublevelEmbedding σW Y c E N M) :
    criticalPoints 𝓘(ℝ, E) S.φ ⊆ S.ρ ⁻¹' Iio 0 := fun y hy ↦ by
  have h := S.criticalPoints_subset_preimage_Iic hy
  rw [mem_preimage, mem_Iic, comp_apply] at h
  rw [mem_preimage, mem_Iio, S.ρ_apply, sub_neg]
  exact h.trans_lt S.stein_homotopy_c₁_lt

omit [T2Space W] [CompactSpace W] in
/-- Every critical point of the Stein function `φ` of a
`SymplecticGeometry.SteinSublevelEmbedding` is the image of an interior point of `W`: it lies
in `{ρ < 0}`, inside the image `{ρ ≤ 0}` of `ι` and off the image `{ρ = 0}` of the boundary. -/
theorem SteinSublevelEmbedding.criticalPoints_subset_image_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {N : Type*}
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
    (S : SteinSublevelEmbedding σW Y c E N M) :
    criticalPoints 𝓘(ℝ, E) S.φ ⊆ S.ι '' (𝓡∂ (n + 1)).interior W := fun y hy ↦ by
  have hy0 := S.criticalPoints_subset_preimage_Iio hy
  rw [mem_preimage, mem_Iio] at hy0
  obtain ⟨p, rfl⟩ : y ∈ range S.ι := by
    rw [← S.preimage_Iic_eq_range, mem_preimage, mem_Iic]
    exact hy0.le
  refine ⟨p, ?_, rfl⟩
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
  intro hp
  have h0 : S.ι p ∈ S.ρ ⁻¹' {0} := by
    rw [S.preimage_zero_eq_image_boundary]
    exact mem_image_of_mem _ hp
  rw [mem_preimage, mem_singleton_iff] at h0
  exact hy0.ne h0

namespace IsWeinsteinDomain

/-- **A Weinstein domain in a Stein manifold, as a sublevel.** The embedding of
`SymplecticGeometry.IsWeinsteinDomain.exists_isSteinFunction_mpullback_eq`, into a Hausdorff
manifold `N`, together with a smooth function `ρ` on `N` with `{ρ ≤ 0}` the image of `ι` and
`{ρ = 0}` the image of the boundary of `W`, such that the Liouville field `X_φ` of `φ` increases
`ρ` along `{ρ = 0}` and every critical point of `φ` lies in `{ρ < 0}`.

The statement bundles these, with how they are built, as a
`SymplecticGeometry.SteinSublevelEmbedding`, for a Hausdorff manifold `M` modelled on `E` (the
completion of `W`, re-modelled): a smooth map `j : W → M` and a Weinstein structure `(σ, Ŷ, F)`
on `M` such that `j` pulls `σ` back to `σW`, the differential of `j` sends `Y` to `Ŷ`, `{F ≤ c}`
is the image of `j` and `{F = c}` the image of the boundary of `W`, and every critical point of
`F` lies in `{F < c}`; the data of
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_top_of_criticalPoints_subset`
for `(σ, Ŷ, F)`, whose level `c₀` lies below `c`; and a diffeomorphism `e : N → M` with
`ι = e⁻¹ ∘ j`, `ρ = F ∘ e - c` and `φ` the Stein function of that data read through `e`, pulling
`σ` back to the form of `φ` and the field of that data back to `X_φ`. Every critical point of `φ`
then lies in `{F ∘ e ≤ c₀}`, by
`SymplecticGeometry.SteinSublevelEmbedding.criticalPoints_subset_preimage_Iic`. -/
theorem exists_isSteinFunction_preimage_Iic_eq_range
    (hW : IsWeinsteinDomain σW Y f c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hE : finrank ℝ E = n + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (_ : T2Space N)
      (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
      (_ : IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M) (_ : T2Space M),
      Nonempty (SteinSublevelEmbedding σW Y c E N M) := by
  set h := hW.isStrongFilling
  obtain ⟨ε, hε, δ, hδ0, hδ, F, hF, hFf, hFend, hFpos⟩ := hW.exists_isWeinsteinStructure_completion
  -- The critical points of `F` lie below `c`.
  have hcritF := hW.criticalPoints_completion_subset_preimage_Iio hδ0 hδ hFf hFpos
  -- Re-model the completion on `E`.
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE])
  let Ψ := (remodelDiffeomorph L.toDiffeomorph h.Completion).symm
  have hR := hF.pullback Ψ
  have hcrit : criticalPoints 𝓘(ℝ, E) (F ∘ Ψ) ⊆ (F ∘ Ψ) ⁻¹' Iio c := by
    rw [Ψ.isLocalDiffeomorph.criticalPoints_comp (by simp)]
    exact fun z hz ↦ hcritF hz
  obtain ⟨S, hc₀⟩ := hR.exists_isSteinStructureOn_top_of_criticalPoints_subset hcrit
  obtain ⟨N, _, _, _, e, φN, hφN, hSt, hω, hXN, -⟩ :=
    S.isSteinStructureOn.exists_isSteinFunction_of_top S.isWeinsteinStructure
  obtain rfl : φN = S.φComp e := DFunLike.ext' (hφN.trans (S.coe_φComp e).symm)
  have hj : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (Ψ.symm ∘ h.toCompletion) :=
    Ψ.symm.contMDiff.comp h.contMDiff_toCompletion
  -- The inclusion of `W` in the re-modelled completion pulls the form back to `σW` and sends
  -- `Y` to the pulled-back field.
  have hjω : SmoothForm.mpullback _ hj (SmoothForm.mpullback Ψ Ψ.contMDiff h.completionForm) =
      σW := by
    rw [← SmoothForm.mpullback_mpullback _ _ h.contMDiff_toCompletion Ψ.symm.contMDiff,
      SmoothForm.mpullback_symm_mpullback, h.mpullback_toCompletion_completionForm]
  have hA (p : W) : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Ψ.symm ∘ h.toCompletion) p (Y p) =
      VectorField.mpullback 𝓘(ℝ, E) (𝓡 (n + 1)) Ψ h.completionField
        (Ψ.symm (h.toCompletion p)) := by
    rw [mfderiv_comp_apply p (Ψ.symm.mdifferentiable (by simp) _)
        (h.contMDiff_toCompletion.mdifferentiable (by simp) p), h.mfderiv_toCompletion_apply]
    exact Ψ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp)
      (Ψ.mfderiv_apply_mpullback (by simp) _) _
  refine ⟨N, _, _, ‹_›, e.toHomeomorph.isEmbedding.t2Space, _, _, _, inferInstance, inferInstance,
    ⟨{
    j := Ψ.symm ∘ h.toCompletion
    contMDiff_j := hj
    injective_j := Ψ.symm.injective.comp h.injective_toCompletion
    σ := _
    Ŷ := _
    F := F ∘ Ψ
    e := e
    mpullback_j := hjω
    mfderiv_j := hA
    preimage_F_Iic_eq_range := ?_
    preimage_F_singleton_eq_image_boundary := ?_
    criticalPoints_F_subset_preimage_Iio := hcrit
    stein := S
    stein_homotopy_c₁_lt := hc₀
    isSteinFunction := hSt
    mpullback_e := hω
    mpullback_e_field := hXN }⟩⟩
  · rw [preimage_comp, hW.preimage_Iic_completion_eq_range hε hδ hFf hFend hFpos,
      Diffeomorph.range_comp, Diffeomorph.symm_symm]
  · rw [preimage_comp, hW.preimage_singleton_completion_eq_image_boundary hε hδ hFf hFend hFpos,
      image_comp, Diffeomorph.symm_image_eq_preimage]

/-- **A Weinstein domain in a Stein manifold, with its form.** Let `(W, σW, Y, f)` be a compact
Weinstein domain with top level `c`, modelled on `𝓡∂ (n + 1)`, and `E` a finite-dimensional complex
normed space of real dimension `n + 1`. Then there are a complex manifold `N` modelled on `E`, a
smooth injective map `ι : W → N` and a Stein function `φ` on `N` such that, with
`ω_φ = d(-dφ ∘ i)` the form of `φ` and `X_φ` its Liouville field, `(ω_φ, X_φ, φ)` is a Weinstein
structure, `ι` pulls `ω_φ` back to `σW`, the differential of `ι` sends `Y` to `X_φ` near the
boundary of `W`, and every critical point of `φ` is the image under `ι` of an interior point
of `W`. -/
theorem exists_isSteinFunction_mpullback_eq
    (hW : IsWeinsteinDomain σW Y f c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hE : finrank ℝ E = n + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (ι : W → N)
      (hι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ ι) (φ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯),
      Injective ι ∧ IsSteinFunction E φ ∧
      IsWeinsteinStructure
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))
        (dCLiouvilleField φ) φ ∧
      SmoothForm.mpullback ι hι
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) = σW ∧
      (∀ᶠ p in 𝓝ˢ ((𝓡∂ (n + 1)).boundary W),
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) ι p (Y p) = dCLiouvilleField φ (ι p)) ∧
      criticalPoints 𝓘(ℝ, E) φ ⊆ ι '' (𝓡∂ (n + 1)).interior W := by
  obtain ⟨N, _, _, _, -, M, _, _, _, -, ⟨D⟩⟩ := hW.exists_isSteinFunction_preimage_Iic_eq_range hE
  exact ⟨N, _, _, ‹_›, D.ι, D.contMDiff_ι, D.φ, D.injective_ι, D.isSteinFunction_φ,
    D.isWeinsteinStructure, D.mpullback_ι, D.eventually_mfderiv_ι,
    D.criticalPoints_subset_image_interior⟩

/-- **The boundary of a Weinstein domain as a regular level of a strictly plurisubharmonic
function.** Let `(W, σW, Y, f)` be a compact Weinstein domain with top level `c`, modelled on
`𝓡∂ (n + 1)`, and `E` a finite-dimensional complex normed space of real dimension `n + 1`. Then
there are a complex manifold `N` modelled on `E`, a smooth injective map `ι : W → N` and a smooth
function `ψ` on `N` such that `ι` maps `W` onto `{ψ ≤ 0}` and its boundary onto `{ψ = 0}`, `ψ`
is strictly plurisubharmonic on `{ψ ≤ 0}` with no critical point on `{ψ = 0}` and finitely many
in `{ψ ≤ 0}`, and `ι` pulls the form `ω_ψ = d(-dψ ∘ i)` of `ψ` back to `σW`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_mpullback_eq
    (hW : IsWeinsteinDomain σW Y f c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hE : finrank ℝ E = n + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (ι : W → N)
      (hι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ ι) (ψ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯),
      Injective ι ∧ range ι = ψ ⁻¹' Iic 0 ∧
      ι '' (𝓡∂ (n + 1)).boundary W = ψ ⁻¹' {0} ∧
      (∀ p, ψ p ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ p) ∧
      (∀ p, ψ p = 0 → p ∉ criticalPoints 𝓘(ℝ, E) ψ) ∧
      SmoothForm.mpullback ι hι
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) = σW ∧
      (criticalPoints 𝓘(ℝ, E) ψ ∩ ψ ⁻¹' Iic 0).Finite := by
  obtain ⟨N, _, _, _, _, M, _, _, _, -, ⟨D⟩⟩ := hW.exists_isSteinFunction_preimage_Iic_eq_range hE
  have hι := D.contMDiff_ι
  have hK := D.preimage_Iic_eq_range
  have hKc : IsCompact (D.ρ ⁻¹' Iic 0) := hK ▸ isCompact_range hι.continuous
  obtain ⟨ψ, Θ, hΘK, hΘL, hψ, hψc, ⟨A⟩, hΘω⟩ :=
    D.isSteinFunction_φ.exists_diffeomorph_image_eq_mpullback_eq D.isWeinsteinStructure hKc
      D.mvfderiv_pos D.criticalPoints_subset_preimage_Iio
  have hΘι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (Θ ∘ D.ι) := Θ.contMDiff.comp hι
  refine ⟨N, _, _, ‹_›, Θ ∘ D.ι, hΘι, ψ, Θ.injective.comp D.injective_ι, ?_, ?_, hψ, hψc, ?_, ?_⟩
  · rw [range_comp, ← hK, hΘK]
  · rw [image_comp, ← D.preimage_zero_eq_image_boundary, hΘL]
  · -- `Θ^* ω_ψ` agrees with `ω_φ` on the image of `ι`, so both pull back to `σW`.
    rw [← SmoothForm.mpullback_mpullback _ _ hι Θ.contMDiff]
    refine Eq.trans ?_ D.mpullback_ι
    exact SmoothForm.mpullback_eq_of_forall_apply_eq hι
      fun p ↦ hΘω (D.ι p) (hK.ge (mem_range_self p))
  · -- The critical points of `ψ` there are among those of `φ`, which lie in the compact image
    -- of `ι`, so they are finitely many.
    have hfin := D.isWeinsteinStructure.isGeneralizedMorse.finite_criticalPoints_inter
      (isCompact_range hι.continuous)
    refine (hfin.subset ?_).subset (A.criticalPoints_inter_eq.subset.trans inter_subset_left)
    intro p hp
    obtain ⟨q, -, rfl⟩ := D.criticalPoints_subset_image_interior hp
    exact ⟨hp, mem_range_self q⟩

/-- **The interior of a Weinstein domain with a negative potential of its form.** Let
`(W, σW, Y, f)` be a compact Weinstein domain with top level `c`, modelled on `𝓡∂ (n + 1)`, and `E`
a finite-dimensional complex normed space of real dimension `n + 1`. Then there are a complex
manifold `N` modelled on `E`, a smooth function `ψ < 0` on `N`, strictly plurisubharmonic at
every point and with every sublevel `{ψ ≤ -ε}`, `ε > 0`, compact, and a diffeomorphism `e` from
the interior of `W` onto `N` pulling the form `ω_ψ = d(-dψ ∘ i)` of `ψ` back to the restriction
of `σW` to the interior, such that `ψ` has finitely many critical points, all in one sublevel
`{ψ ≤ -ε}` with `ε > 0`. -/
theorem exists_diffeomorph_interior_mpullback_eq
    (hW : IsWeinsteinDomain σW Y f c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hE : finrank ℝ E = n + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (ψ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯)
      (e : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), 𝓘(ℝ, E)⟯ N),
      (∀ p, ψ p < 0) ∧ (∀ p, IsManifoldStrictlyPlurisubharmonicAt E ψ p) ∧
      (∀ ε > 0, IsCompact (ψ ⁻¹' Iic (-ε))) ∧
      SmoothForm.mpullback e e.contMDiff
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) =
        SmoothForm.mpullback Subtype.val
          ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW ∧
      (criticalPoints 𝓘(ℝ, E) ψ).Finite ∧
      ∃ ε > 0, criticalPoints 𝓘(ℝ, E) ψ ⊆ ψ ⁻¹' Iic (-ε) := by
  obtain ⟨N₀, _, _, _, ι, hι, ψ₀, hinj, hrange, hbd, hpsh, -, hω, hfin⟩ :=
    hW.exists_isManifoldStrictlyPlurisubharmonicAt_mpullback_eq hE
  -- `N` is the open sublevel `{ψ₀ < 0}`, and `ψ` the restriction of `ψ₀` to it.
  have hψ₀c : Continuous ψ₀ := ψ₀.contMDiff.continuous
  let U := hψ₀c.sublevelOpens 0
  have hU {y : N₀} : y ∈ U ↔ ψ₀ y < 0 := hψ₀c.mem_sublevelOpens
  let incl : C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, E), N₀⟯ := ⟨Subtype.val, contMDiff_subtypeVal⟩
  let ψ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ := ψ₀.comp incl
  have hψ : ⇑ψ = ψ₀ ∘ Subtype.val :=
    funext fun p ↦ ContMDiffMap.comp_apply ψ₀ incl p
  have hψU (p : U) : ψ p < 0 := by
    rw [hψ, comp_apply, ← hU]
    exact p.property
  have hψ₀ (p : U) : ψ₀ p ≤ 0 := by
    have := (hψU p).le
    rwa [hψ, comp_apply] at this
  -- `ι` maps the interior of `W` bijectively onto `N`.
  have hιU (p : (𝓡∂ (n + 1)).interior W) : ι p ∈ U := by
    rw [hU]
    refine lt_of_le_of_ne (hrange.subset (mem_range_self _)) fun h0 ↦ ?_
    obtain ⟨q, hq, hqp⟩ := hbd.ge (show ι p ∈ ψ₀ ⁻¹' {0} from h0)
    rw [hinj hqp, ← (𝓡∂ (n + 1)).compl_interior] at hq
    exact hq p.property
  let g : (𝓡∂ (n + 1)).interior W → U := fun p ↦ ⟨ι p, hιU p⟩
  have hg : Subtype.val ∘ g = ι ∘ Subtype.val := rfl
  have hval := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (M := W) (n := ∞)
  have hgs : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, E) ∞ g := by
    rw [← ContMDiff.subtypeVal_comp_iff, hg]
    exact hι.comp hval.contMDiff
  have hbij : Bijective g := by
    refine ⟨fun p q hpq ↦ Subtype.val_injective (hinj (congrArg Subtype.val hpq)), fun y ↦ ?_⟩
    obtain ⟨p, hp⟩ : (y : N₀) ∈ range ι := hrange.ge (hU.1 y.property).le
    have hpi : p ∈ (𝓡∂ (n + 1)).interior W := by
      by_contra hpb
      rw [← mem_compl_iff, (𝓡∂ (n + 1)).compl_interior] at hpb
      have h0 : (y : N₀) ∈ ψ₀ ⁻¹' {0} := hbd ▸ ⟨p, hpb, hp⟩
      exact (hU.1 y.property).ne h0
    exact ⟨⟨p, hpi⟩, Subtype.ext hp⟩
  -- The form of `ψ` is the restriction of that of `ψ₀`, so `g` pulls it back to `σW°`.
  have hωU := mpullback_mextDerivₗ_covectorComplexStructure_of_eq_comp contMDiff_subtypeVal
    (isPseudoholomorphic_ofComplexManifold_subtype_val U) hψ
  have hgω : SmoothForm.mpullback g hgs
      (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E U).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) =
      SmoothForm.mpullback Subtype.val hval.contMDiff σW := by
    rw [← hωU, ← hω, SmoothForm.mpullback_mpullback_of_comp_eq hgs contMDiff_subtypeVal
      hval.contMDiff hι hg]
  -- A symplectic map between manifolds of the same dimension is a local diffeomorphism.
  have hloc : IsLocalDiffeomorph (𝓡 (n + 1)) 𝓘(ℝ, E) ∞ g := fun p ↦ by
    rw [← IsLocalDiffeomorphAt.subtypeVal_comp_iff, hg]
    exact (hval p).comp
      (hg := ((SmoothTwoForm.isSymplecticMap_iff_mpullback_eq hι).2 hω).isLocalDiffeomorphAt
        hW.isStrongFilling.isSymplectic.isNondegenerate hι
        (finrank_euclideanSpace_fin.trans hE.symm) p.property)
  let e := hloc.diffeomorphOfBijective hbij
  -- The critical points of `ψ` are those of `ψ₀` in `N`.
  have hcfin : (criticalPoints 𝓘(ℝ, E) ψ).Finite := by
    refine (hfin.preimage Subtype.val_injective.injOn).subset fun p hp ↦ ?_
    rw [hψ, criticalPoints_comp_subtypeVal] at hp
    exact ⟨hp, hψ₀ p⟩
  refine ⟨U, _, _, inferInstance, ψ, e, hψU, fun p ↦ ?_, fun ε hε ↦ ?_, ?_, hcfin, ?_⟩
  · -- Strict plurisubharmonicity restricts along the holomorphic inclusion.
    rw [hψ]
    exact (hpsh _ (hψ₀ p)).comp (ψ₀.contMDiff.of_le (by simp)).contMDiffAt
      contMDiff_subtypeVal.contMDiffAt (TauCeti.Manifold.mfderiv_subtype_val_injective p)
  · -- `{ψ ≤ -ε}` is a closed subset of the compact image of `W`, inside `N`.
    have himage : Subtype.val '' (ψ ⁻¹' Iic (-ε)) = ψ₀ ⁻¹' Iic (-ε) := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨⟨y, hU.2 (lt_of_le_of_lt hy (neg_neg_iff_pos.2 hε))⟩, ?_, rfl⟩⟩
      · rintro ⟨p, hp, rfl⟩
        simpa [hψ] using hp
      · simpa [hψ] using hy
    rw [Subtype.isCompact_iff, himage]
    refine (isCompact_range hι.continuous).of_isClosed_subset
      (isClosed_Iic.preimage hψ₀c) fun y hy ↦ hrange.ge ?_
    exact le_trans hy (neg_nonpos.2 hε.le)
  · rw [SmoothForm.mpullback_congr _ hgs (hloc.coe_diffeomorphOfBijective hbij), hgω]
  · -- A finite set of negative values lies below some `-ε < 0`.
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ criticalPoints 𝓘(ℝ, E) ψ, ψ p ≤ -ε :=
      hcfin.eventually_all.2 fun p _ ↦ nhdsWithin_le_nhds <|
        (eventually_lt_nhds (neg_pos.2 (hψU p))).mono fun ε hε ↦ le_neg.2 hε.le
    obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ε, hεpos, hε⟩

end IsWeinsteinDomain

end SymplecticGeometry

end
