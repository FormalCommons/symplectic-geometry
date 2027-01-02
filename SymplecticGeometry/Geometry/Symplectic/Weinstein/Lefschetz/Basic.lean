/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Completion
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
import Mathlib.Analysis.Normed.Module.Connected
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.ZeroDimensional
import SymplecticGeometry.Geometry.Symplectic.Lagrangian.Exact
import SymplecticGeometry.Geometry.Symplectic.Liouville.Domain
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Completion
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# Abstract Weinstein Lefschetz fibrations

An abstract Weinstein Lefschetz fibration of dimension `2 (k + 1)` is a Weinstein fibre of
dimension `2 k` with a finite list of vanishing cycles: exact Lagrangian spheres `Sᵏ` in the
interior of the fibre, each parametrized up to the orthogonal group `O(k + 1)`.

The fibre is carried as a Weinstein structure `(ω₀, X₀, f₀)` on a boundaryless manifold `M₀`
modelled on `ℝ²ᵏ`, with `f₀` Morse, `0` a regular value of `f₀` and every critical point of `f₀`
in `{f₀ < 0}`; the fibre itself is the compact sublevel `{f₀ ≤ 0}`, whose interior is
`{f₀ < 0}`. This also covers `k = 0`, where the fibre is a finite set of points.

The library's Weinstein structures have the primitive `λ = ι_{X₀} ω₀` with `dλ = ω₀`, while
Tau Ceti's exact Lagrangian maps are written for a one-form `θ` with `ω₀ = -dθ`. So a vanishing
cycle is an exact Lagrangian map for `θ = -λ`; by
`TauCeti.SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_neg_iff`, it is exact for `-λ`
with primitive `-h` exactly when `L^*λ = dh` (`SymplecticGeometry.isVanishingCycle_iff`).

## Main definitions

* `SymplecticGeometry.IsVanishingCycle ω₀ X₀ f₀ L`: `L : Sᵏ → M₀` is a smooth embedding into
  `{f₀ < 0}` and an exact Lagrangian map for `-ι_{X₀} ω₀`, for a Weinstein structure
  `(ω₀, X₀, f₀)`.
* `SymplecticGeometry.OrthogonalReparamRel L L'`: `L' = L ∘ A` for an orthogonal
  transformation `A ∈ O(k + 1)` of `Sᵏ`.
* `SymplecticGeometry.IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L`: the fibre
  `(ω₀, X₀, f₀)` and the vanishing cycles `L : Fin m → Sᵏ → M₀`.

## Main results

* `SymplecticGeometry.IsVanishingCycle.comp_orthogonal`: reparametrizing a vanishing cycle by
  an orthogonal transformation of `Sᵏ` gives a vanishing cycle.
* `SymplecticGeometry.IsStrongFilling.isVanishingCycle_toCompletion_comp`: an exact Lagrangian
  sphere in the interior of a Liouville domain is a vanishing cycle of every Weinstein structure
  on its completion, with the completion's form and field, that is negative on the sphere.
* `SymplecticGeometry.IsVanishingCycle.exists_primitive`,
  `SymplecticGeometry.IsVanishingCycle.primitive_unique`: a vanishing cycle has a smooth
  primitive `h` with `L^*λ = dh`, unique up to a constant when `k ≥ 1`.
* `SymplecticGeometry.orthogonalReparamRel_equivalence`: `OrthogonalReparamRel` is an
  equivalence relation.
* `SymplecticGeometry.IsAbstractWeinsteinLefschetzFibration.isCompact_fibre`: the fibre
  `{f₀ ≤ 0}` is compact.
* `SymplecticGeometry.IsAbstractWeinsteinLefschetzFibration.isWeinsteinDomain_fibre`: in positive
  dimension, the fibre `{f₀ ≤ 0}` is a compact space and a Weinstein domain, by
  `SymplecticGeometry.IsWeinsteinStructure.compactSpace_sublevel` and
  `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel` at the
  regular value `0`.
* `SymplecticGeometry.IsWeinsteinDomain.exists_isAbstractWeinsteinLefschetzFibration_of_fibre`:
  conversely, a compact Weinstein domain of positive dimension with a Morse function and exact
  Lagrangian spheres in its interior embeds onto the fibre of an abstract fibration on its
  completion, with its form, its Liouville field and its spheres, and with its function shifted
  to the level `0` away from a thin collar of the boundary. The function on the completion is
  that of `SymplecticGeometry.IsWeinsteinDomain.exists_isWeinsteinStructure_completion`, after
  McDuff–Salamon, Remark 7.4.6.
* `SymplecticGeometry.IsAbstractWeinsteinLefschetzFibration.of_isEmpty`: with no vanishing
  cycles, the conditions on the fibre suffice.
* `SymplecticGeometry.isAbstractWeinsteinLefschetzFibration_dim_zero_iff`: for `k = 0`, the
  conditions say that `M₀` is finite, `f₀ < 0` and each cycle is injective.
* `SymplecticGeometry.isAbstractWeinsteinLefschetzFibration_dim_zero`: for `k = 0`, a finite `M₀`
  with the zero form, the zero field, a negative constant and injective cycles.

## References

* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Definition 1.9 and Definition 6.3.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Remark 7.4.6
-/

public section

namespace SymplecticGeometry

open Set TauCeti Manifold
open scoped Manifold ContDiff

variable {k : ℕ}

/-! ### Reparametrization by the orthogonal group -/

section OrthogonalReparamRel

variable {Y : Type*}

/-- Two parametrizations `L L' : Sᵏ → Y` of a sphere differ by the orthogonal group:
`L' = L ∘ A` for an orthogonal matrix `A ∈ O(k + 1)` acting on `Sᵏ` by
`TauCeti.orthogonalToDiffSphere`. -/
def OrthogonalReparamRel (L L' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → Y) :
    Prop :=
  ∃ A : Matrix.orthogonalGroup (Fin (k + 1)) ℝ, L' = L ∘ orthogonalToDiffSphere k ∞ A

variable {L L' L'' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → Y}

/-- The defining property of `SymplecticGeometry.OrthogonalReparamRel`. -/
theorem orthogonalReparamRel_def :
    OrthogonalReparamRel L L' ↔
      ∃ A : Matrix.orthogonalGroup (Fin (k + 1)) ℝ, L' = L ∘ orthogonalToDiffSphere k ∞ A :=
  Iff.rfl

/-- A parametrization is related to its reparametrization by an orthogonal transformation. -/
theorem orthogonalReparamRel_comp (L : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → Y)
    (A : Matrix.orthogonalGroup (Fin (k + 1)) ℝ) :
    OrthogonalReparamRel L (L ∘ orthogonalToDiffSphere k ∞ A) :=
  ⟨A, rfl⟩

@[refl]
theorem OrthogonalReparamRel.refl
    (L : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → Y) : OrthogonalReparamRel L L :=
  ⟨1, by ext x; rw [Function.comp_apply, map_one, Diffeomorph.one_apply]⟩

@[symm]
theorem OrthogonalReparamRel.symm (h : OrthogonalReparamRel L L') : OrthogonalReparamRel L' L := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨A⁻¹, ?_⟩
  ext x
  rw [Function.comp_apply, Function.comp_apply, ← Diffeomorph.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Diffeomorph.one_apply]

@[trans]
theorem OrthogonalReparamRel.trans (h : OrthogonalReparamRel L L')
    (h' : OrthogonalReparamRel L' L'') : OrthogonalReparamRel L L'' := by
  obtain ⟨A, rfl⟩ := h
  obtain ⟨B, rfl⟩ := h'
  refine ⟨A * B, ?_⟩
  ext x
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, map_mul,
    Diffeomorph.mul_apply]

/-- Differing by the orthogonal group is an equivalence relation on parametrizations of
`Sᵏ`. -/
theorem orthogonalReparamRel_equivalence :
    Equivalence (OrthogonalReparamRel (k := k) (Y := Y)) :=
  ⟨OrthogonalReparamRel.refl, OrthogonalReparamRel.symm, OrthogonalReparamRel.trans⟩

end OrthogonalReparamRel

/-! ### Vanishing cycles -/

section VanishingCycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E M₀] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M₀]
  {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M₀} {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M₀ → ℝ}

/-- A **vanishing cycle** of a Weinstein structure `(ω₀, X₀, f₀)` is a parametrized sphere
`L : Sᵏ → M₀` that is a smooth embedding into the open sublevel `{f₀ < 0}` and an exact
Lagrangian map for the one-form `-ι_{X₀} ω₀`, with some primitive. By
`SymplecticGeometry.isVanishingCycle_iff`, the last condition says that `L` is a Lagrangian map
and pulls the Liouville form `λ = ι_{X₀} ω₀` back to `dh` for a smooth function `h`. -/
structure IsVanishingCycle (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M₀)
    (X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, E) x) (f₀ : M₀ → ℝ)
    (L : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → M₀) : Prop where
  /-- The triple `(ω₀, X₀, f₀)` is a Weinstein structure. -/
  isWeinsteinStructure : IsWeinsteinStructure ω₀ X₀ f₀
  /-- The sphere is smoothly embedded. -/
  isSmoothEmbedding : IsSmoothEmbedding (𝓡 k) 𝓘(ℝ, E) ∞ L
  /-- The sphere lies in the open sublevel `{f₀ < 0}`. -/
  lt_zero : ∀ x, f₀ (L x) < 0
  /-- The sphere is an exact Lagrangian map for `-ι_{X₀} ω₀`. -/
  exists_isExactLagrangianMap :
    ∃ h, isWeinsteinStructure.isSymplectic.isNondegenerate.IsExactLagrangianMap (𝓡 k)
      (-ω₀.interiorₗ isWeinsteinStructure.fieldSection) L h

variable {L : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → M₀}

/-- A vanishing cycle in the plan's form: a smooth embedding into `{f₀ < 0}` that is a
Lagrangian map and pulls the Liouville form `ι_{X₀} ω₀` back to the differential of a smooth
function. -/
theorem isVanishingCycle_iff :
    IsVanishingCycle ω₀ X₀ f₀ L ↔
      ∃ hW : IsWeinsteinStructure ω₀ X₀ f₀, IsSmoothEmbedding (𝓡 k) 𝓘(ℝ, E) ∞ L ∧
        (∀ x, f₀ (L x) < 0) ∧
          hW.isSymplectic.isNondegenerate.IsLagrangianMap (𝓡 k) L ∧
            ∃ h, ContMDiff (𝓡 k) 𝓘(ℝ) ∞ h ∧
              mpullback (𝓡 k) 𝓘(ℝ, E) L (RoughForm.interior X₀ ω₀.val) =
                mextDeriv (RoughForm.ofFunction (𝓡 k) h) := by
  constructor
  · rintro ⟨hW, hL, hlt, h, hh⟩
    rw [← neg_neg h, SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_neg_iff,
      SmoothTwoForm.coe_interiorₗ, IsWeinsteinStructure.coe_fieldSection] at hh
    exact ⟨hW, hL, hlt, hh.1, -h, hh.2.1, hh.2.2⟩
  · rintro ⟨hW, hL, hlt, hLag, h, hh, heq⟩
    exact ⟨hW, hL, hlt, -h,
      SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_neg_iff.mpr ⟨hLag, hh, by
        rwa [SmoothTwoForm.coe_interiorₗ, IsWeinsteinStructure.coe_fieldSection]⟩⟩

namespace IsVanishingCycle

/-- A vanishing cycle is a Lagrangian map. -/
theorem isLagrangianMap (hL : IsVanishingCycle ω₀ X₀ f₀ L) :
    hL.isWeinsteinStructure.isSymplectic.isNondegenerate.IsLagrangianMap (𝓡 k) L :=
  hL.exists_isExactLagrangianMap.choose_spec.isLagrangianMap

/-- A vanishing cycle pulls the Liouville form `λ = ι_{X₀} ω₀` back to the differential `dh` of
a smooth function `h` on the sphere. -/
theorem exists_primitive (hL : IsVanishingCycle ω₀ X₀ f₀ L) :
    ∃ h, ContMDiff (𝓡 k) 𝓘(ℝ) ∞ h ∧
      mpullback (𝓡 k) 𝓘(ℝ, E) L (RoughForm.interior X₀ ω₀.val) =
        mextDeriv (RoughForm.ofFunction (𝓡 k) h) := by
  obtain ⟨_, _, _, _, h⟩ := isVanishingCycle_iff.mp hL
  exact h

/-- For `k ≥ 1`, the primitives of the Liouville form on a vanishing cycle are unique up to a
constant: if `L^*λ = dh = dh'` for smooth `h` and `h'`, then `h' = h + c`. -/
theorem primitive_unique (hL : IsVanishingCycle ω₀ X₀ f₀ L) (hk : 1 ≤ k)
    {h h' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ}
    (hh : ContMDiff (𝓡 k) 𝓘(ℝ) ∞ h)
    (hhL : mpullback (𝓡 k) 𝓘(ℝ, E) L (RoughForm.interior X₀ ω₀.val) =
      mextDeriv (RoughForm.ofFunction (𝓡 k) h))
    (hh' : ContMDiff (𝓡 k) 𝓘(ℝ) ∞ h')
    (hh'L : mpullback (𝓡 k) 𝓘(ℝ, E) L (RoughForm.interior X₀ ω₀.val) =
      mextDeriv (RoughForm.ofFunction (𝓡 k) h')) :
    ∃ c : ℝ, h' = fun x ↦ h x + c := by
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast by omega) 0 1)
  -- Both `-h` and `-h'` are primitives of `L` as an exact Lagrangian map for `-λ`.
  have he (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ)
      (hg : ContMDiff (𝓡 k) 𝓘(ℝ) ∞ g)
      (hgL : mpullback (𝓡 k) 𝓘(ℝ, E) L (RoughForm.interior X₀ ω₀.val) =
        mextDeriv (RoughForm.ofFunction (𝓡 k) g)) :
      hL.isWeinsteinStructure.isSymplectic.isNondegenerate.IsExactLagrangianMap (𝓡 k)
        (-ω₀.interiorₗ hL.isWeinsteinStructure.fieldSection) L (-g) :=
    SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_neg_iff.mpr ⟨hL.isLagrangianMap, hg, by
      rwa [SmoothTwoForm.coe_interiorₗ, IsWeinsteinStructure.coe_fieldSection]⟩
  obtain ⟨c, hc⟩ := (he h hh hhL).exists_eq_add_const (he h' hh' hh'L)
  refine ⟨-c, funext fun x ↦ ?_⟩
  have := congrFun hc x
  simp only [Pi.neg_apply] at this
  linarith

/-- Reparametrizing a vanishing cycle by an orthogonal transformation `A ∈ O(k + 1)` of `Sᵏ`
gives a vanishing cycle. -/
theorem comp_orthogonal (hL : IsVanishingCycle ω₀ X₀ f₀ L)
    (A : Matrix.orthogonalGroup (Fin (k + 1)) ℝ) :
    IsVanishingCycle ω₀ X₀ f₀ (L ∘ orthogonalToDiffSphere k ∞ A) := by
  obtain ⟨hW, hemb, hlt, h, hh⟩ := hL
  exact ⟨hW, isSmoothEmbedding_comp_diffeomorph _ hemb, fun x ↦ hlt _, h ∘ _,
    hh.comp_diffeomorph (hemb.contMDiff.mdifferentiable (by simp)) _⟩

end IsVanishingCycle

/-- Parametrizations that differ by the orthogonal group are vanishing cycles together. -/
theorem OrthogonalReparamRel.isVanishingCycle_iff
    {L' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → M₀}
    (h : OrthogonalReparamRel L L') :
    IsVanishingCycle ω₀ X₀ f₀ L ↔ IsVanishingCycle ω₀ X₀ f₀ L' := by
  refine ⟨fun hL ↦ ?_, fun hL' ↦ ?_⟩
  · obtain ⟨A, rfl⟩ := h
    exact hL.comp_orthogonal A
  · obtain ⟨A, rfl⟩ := h.symm
    exact hL'.comp_orthogonal A

end VanishingCycle

/-! ### Vanishing cycles from a Liouville domain -/

section Completion

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]
  {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

/-- **Exact Lagrangian spheres of a Liouville domain are vanishing cycles of its completion.**
Let `(W, σ, Y)` be a Liouville domain, `Ŵ` its completion with form `ω̂` and Liouville field `Ŷ`,
and `G` a function making `(ω̂, Ŷ, G)` a Weinstein structure on `Ŵ`. Let `L : Sᵏ → W` be a smooth
embedding into the interior of `W` that is an exact Lagrangian map for `-ι_Y σ` with primitive
`g`, that is, `L` is Lagrangian and `L^*(ι_Y σ) = d(-g)`. If `G < 0` on the image of `L` in `Ŵ`,
then that image is a vanishing cycle of `(ω̂, Ŷ, G)`. -/
theorem IsStrongFilling.isVanishingCycle_toCompletion_comp (h : IsStrongFilling σ univ Y)
    {G : h.Completion → ℝ} (hG : IsWeinsteinStructure h.completionForm h.completionField G)
    {L : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → W}
    (hL : IsSmoothEmbedding (𝓡 k) (𝓡∂ (n + 1)) ∞ L)
    (hLint : ∀ x, L x ∈ (𝓡∂ (n + 1)).interior W)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ}
    (hLg : h.isSymplectic.isNondegenerate.IsExactLagrangianMap (𝓡 k)
      (-σ.interiorₗ h.fieldSection) L g)
    (hG0 : ∀ x, G (h.toCompletion (L x)) < 0) :
    IsVanishingCycle h.completionForm h.completionField G (h.toCompletion ∘ L) := by
  have hemb := h.isSmoothEmbedding_toCompletion_comp hL hLint
  -- The primitive `-ι_Ŷ ω̂` of the vanishing cycle is the primitive `λ̂` of the completion.
  have hθ : -h.completionForm.interiorₗ hG.fieldSection = h.completionPrimitive := by
    ext1
    rw [NegMemClass.coe_neg, SmoothTwoForm.coe_interiorₗ, IsWeinsteinStructure.coe_fieldSection,
      h.interior_completionField_completionForm, NegMemClass.coe_neg, neg_neg]
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  refine ⟨hG, hemb, hG0, g, ?_⟩
  rw [hθ]
  exact hLg.comp_of_mpullback_eq hL.contMDiff h.contMDiff_toCompletion
    h.mpullback_toCompletion_completionPrimitive
    (by rw [h.mextDerivₗ_completionPrimitive, neg_neg])
    (hemb.isImmersion.mfderiv_injective (by simp))
    (hLg.isLagrangianMap.two_mul_finrank
      (hL.isImmersion.mfderiv_injective (by simp) (Classical.arbitrary _)))

end Completion

/-! ### Abstract Weinstein Lefschetz fibrations -/

section Fibration

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M₀]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) (⊤ : ℕ∞) M₀]
  {ω₀ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) M₀}
  {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) x} {f₀ : M₀ → ℝ} {m : ℕ}

/-- An **abstract Weinstein Lefschetz fibration** of dimension `2 (k + 1)`: a Weinstein
structure `(ω₀, X₀, f₀)` on a boundaryless manifold `M₀` of dimension `2 k`, with `f₀` a Morse
function, `0` a regular value of `f₀` and every critical point of `f₀` in `{f₀ < 0}`, so that
the fibre is the sublevel `{f₀ ≤ 0}`; and vanishing cycles `L 0, …, L (m - 1) : Sᵏ → M₀`
(`SymplecticGeometry.IsVanishingCycle`), each taken up to the orthogonal group through
`SymplecticGeometry.OrthogonalReparamRel`.

Milestone: *Abstract Weinstein Lefschetz fibration* (`38Z5X`, `1JFZD@1`), the fibre and the
vanishing cycles; the total space is in `Lefschetz/TotalSpace.lean`. -/
structure IsAbstractWeinsteinLefschetzFibration
    (ω₀ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) M₀)
    (X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) x) (f₀ : M₀ → ℝ)
    (L : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → M₀) : Prop where
  /-- The triple `(ω₀, X₀, f₀)` is a Weinstein structure. -/
  isWeinsteinStructure : IsWeinsteinStructure ω₀ X₀ f₀
  /-- The function is Morse. -/
  isMorse : IsMorse 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) f₀
  /-- The level `0` is regular. -/
  isRegularValue : IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) 𝓘(ℝ) f₀ 0
  /-- The critical points lie in `{f₀ < 0}`. -/
  lt_zero_of_mem_criticalPoints :
    ∀ x ∈ criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) f₀, f₀ x < 0
  /-- Each sphere is a vanishing cycle. -/
  isVanishingCycle : ∀ j, IsVanishingCycle ω₀ X₀ f₀ (L j)

variable {L : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → M₀}

/-- The conditions of `SymplecticGeometry.IsAbstractWeinsteinLefschetzFibration`, as a
conjunction. -/
theorem isAbstractWeinsteinLefschetzFibration_iff :
    IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L ↔
      IsWeinsteinStructure ω₀ X₀ f₀ ∧ IsMorse 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) f₀ ∧
        IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) 𝓘(ℝ) f₀ 0 ∧
          (∀ x ∈ criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) f₀, f₀ x < 0) ∧
            ∀ j, IsVanishingCycle ω₀ X₀ f₀ (L j) :=
  ⟨fun h ↦ ⟨h.isWeinsteinStructure, h.isMorse, h.isRegularValue, h.lt_zero_of_mem_criticalPoints,
    h.isVanishingCycle⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

namespace IsAbstractWeinsteinLefschetzFibration

/-- The fibre `{f₀ ≤ 0}` of an abstract Weinstein Lefschetz fibration is compact. -/
theorem isCompact_fibre (hF : IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L) :
    IsCompact (f₀ ⁻¹' Iic 0) :=
  hF.isWeinsteinStructure.isCompact_preimage_Iic 0

/-- With no vanishing cycles, a Weinstein structure with a Morse function, the regular value
`0` and its critical points in `{f₀ < 0}` is an abstract Weinstein Lefschetz fibration. -/
theorem of_isEmpty [IsEmpty (Fin m)] (hW : IsWeinsteinStructure ω₀ X₀ f₀)
    (hM : IsMorse 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) f₀)
    (hreg : IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) 𝓘(ℝ) f₀ 0)
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) f₀, f₀ x < 0) :
    IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L :=
  ⟨hW, hM, hreg, hcrit, isEmptyElim⟩

/-- Replacing each vanishing cycle by one that differs from it by the orthogonal group gives an
abstract Weinstein Lefschetz fibration. -/
theorem congr_orthogonalReparamRel (hF : IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L)
    {L' : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → M₀}
    (hLL' : ∀ j, OrthogonalReparamRel (L j) (L' j)) :
    IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L' :=
  ⟨hF.isWeinsteinStructure, hF.isMorse, hF.isRegularValue, hF.lt_zero_of_mem_criticalPoints,
    fun j ↦ (hLL' j).isVanishingCycle_iff.mp (hF.isVanishingCycle j)⟩

end IsAbstractWeinsteinLefschetzFibration

end Fibration

/-! ### The fibre as a Weinstein domain -/

section Fibre

variable {M₀ : Type*} [TopologicalSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * (k + 1)))) M₀]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (k + 1)))) (⊤ : ℕ∞) M₀]
  {ω₀ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (k + 1)))) M₀}
  {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (k + 1)))) x} {f₀ : M₀ → ℝ}
  {m : ℕ} {L : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 1))) 1 → M₀}

/-- **The fibre is a Weinstein domain.** For an abstract Weinstein Lefschetz fibration whose
fibre has positive dimension `2 (k + 1)`, the fibre `{f₀ ≤ 0}`, a manifold with boundary for
Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace` at the regular value `0`, with the
pull-back of `ω₀` along the inclusion `ι`, the pull-back `x ↦ (dι_x)⁻¹ (X₀ x)` of `X₀`, the
restriction of `f₀` and the level `0`, is a Weinstein domain of dimension `2 (k + 1)`; and the
fibre, as a subtype, is a compact space.

Milestone: *Abstract Weinstein Lefschetz fibration* (`38Z5X`, `1JFZD@1`), the fibre in positive
dimension is a compact Weinstein domain. -/
theorem IsAbstractWeinsteinLefschetzFibration.isWeinsteinDomain_fibre
    (hF : IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L) :
    letI := scalarRegularSublevelChartedSpace
      (hF.isWeinsteinStructure.isGeneralizedMorse.contMDiff.of_le (by simp)) hF.isRegularValue
      (finrank_euclideanSpace_fin.trans (by ring) : _ = 2 * k + 1 + 1)
    haveI := isManifold_scalarRegularSublevel hF.isRegularValue
      (finrank_euclideanSpace_fin.trans (by ring) : _ = 2 * k + 1 + 1) (by simp)
      hF.isWeinsteinStructure.isGeneralizedMorse.contMDiff
    CompactSpace {x | f₀ x ≤ 0} ∧ IsWeinsteinDomain
      (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
        hF.isRegularValue (finrank_euclideanSpace_fin.trans (by ring) : _ = 2 * k + 1 + 1)
        (by simp) hF.isWeinsteinStructure.isGeneralizedMorse.contMDiff) ω₀)
      (VectorField.mpullback (𝓡∂ (2 * k + 1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (k + 1))))
        Subtype.val X₀)
      (fun x : {x | f₀ x ≤ 0} ↦ f₀ x) 0 :=
  ⟨hF.isWeinsteinStructure.compactSpace_sublevel 0,
    hF.isWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel _ hF.isRegularValue⟩

end Fibre

/-! ### Weinstein domains as fibres -/

section DomainFibre

universe u

variable {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 * k + 1 + 1)) W]
  [IsManifold (𝓡∂ (2 * k + 1 + 1)) ∞ W] [T2Space W] [CompactSpace W]
  {σ : SmoothTwoForm (𝓡∂ (2 * k + 1 + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (2 * k + 1 + 1)) x}
  {f : W → ℝ} {c : ℝ} {m : ℕ}

/-- **Every compact Weinstein domain is the fibre of an abstract Weinstein Lefschetz
fibration.** Let `(W, σ, Y, f)` be a compact Weinstein domain of dimension `2 (k + 1)` with top
level `c`, whose function `f` is Morse on the interior of `W`, and let
`L 0, …, L (m - 1) : Sᵏ⁺¹ → W` be smooth embeddings into the interior of `W` that are exact
Lagrangian maps for `-ι_Y σ`. Then there are a boundaryless manifold `M₀` of dimension
`2 (k + 1)`, an abstract Weinstein Lefschetz fibration `(ω₀, X₀, f₀)` on it with the vanishing
cycles `ι ∘ L j`, and a smooth map `ι : W → M₀`, a closed embedding onto the fibre `{f₀ ≤ 0}`,
that pulls `ω₀` back to `σ`, sends `Y` to `X₀`, and has `f₀ ∘ ι = f - c` off the image of
`(-δ, 0] × ∂W` under the collar map, for some `δ > 0`.

Milestone: *Abstract Weinstein Lefschetz fibration* (`38Z5X`, `1JFZD@1`), every compact Weinstein
domain of positive dimension, with a Morse function and exact Lagrangian spheres in its
interior, is the fibre of an abstract fibration. -/
theorem IsWeinsteinDomain.exists_isAbstractWeinsteinLefschetzFibration_of_fibre
    (hW : IsWeinsteinDomain σ Y f c)
    (hf : IsMorse (𝓡 (2 * k + 1 + 1)) fun p : (𝓡∂ (2 * k + 1 + 1)).interior W ↦ f p)
    {L : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 1))) 1 → W}
    (hL : ∀ j, IsSmoothEmbedding (𝓡 (k + 1)) (𝓡∂ (2 * k + 1 + 1)) ∞ (L j))
    (hLint : ∀ j x, L j x ∈ (𝓡∂ (2 * k + 1 + 1)).interior W)
    (hLex : ∀ j, ∃ g, hW.isStrongFilling.isSymplectic.isNondegenerate.IsExactLagrangianMap
      (𝓡 (k + 1)) (-σ.interiorₗ hW.isStrongFilling.fieldSection) (L j) g) :
    ∃ (M₀ : Type u) (_ : TopologicalSpace M₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * (k + 1)))) M₀)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (k + 1)))) (⊤ : ℕ∞) M₀)
      (ω₀ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (k + 1)))) M₀)
      (X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (k + 1)))) x)
      (f₀ : M₀ → ℝ) (ι : W → M₀),
      IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ (fun j ↦ ι ∘ L j) ∧
      ∃ hι : ContMDiff (𝓡∂ (2 * k + 1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (k + 1)))) ∞ ι,
        Topology.IsClosedEmbedding ι ∧ range ι = f₀ ⁻¹' Iic 0 ∧
        SmoothForm.mpullback ι hι ω₀ = σ ∧
        (∀ p, mfderiv (𝓡∂ (2 * k + 1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (k + 1)))) ι p (Y p) =
          X₀ (ι p)) ∧
        ∃ δ > 0, ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
          f₀ (ι p) = f p - c := by
  set h := hW.isStrongFilling
  obtain ⟨ε, hε, δ, hδ0, hδ, F, hF, hFf, hFend, hFpos⟩ := hW.exists_isWeinsteinStructure_completion
  have hF₀ : IsWeinsteinStructure h.completionForm h.completionField fun z ↦ F z - c :=
    (isWeinsteinStructure_sub_const_iff c).2 hF
  have hM := hW.isMorse_completion hδ0 hδ hF.isGeneralizedMorse.contMDiff hFf hFpos hf
  refine ⟨h.Completion, inferInstance, inferInstance, inferInstance, h.completionForm,
    h.completionField, fun z ↦ F z - c, h.toCompletion, ⟨hF₀, ?_, ?_, fun z hz ↦ ?_, fun j ↦ ?_⟩,
    h.contMDiff_toCompletion,
    h.contMDiff_toCompletion.continuous.isClosedEmbedding h.injective_toCompletion, ?_,
    h.mpullback_toCompletion_completionForm, h.mfderiv_toCompletion_apply, δ, hδ0,
    fun p hp ↦ congrArg (· - c) (hFf p hp)⟩
  · -- `F - c` is Morse, since `F` is.
    rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints] at hM ⊢
    refine ⟨hM.1.sub contMDiffOn_const, fun z _ hz ↦
      (isManifoldNondegenerateCriticalPoint_sub_const_iff c).2 (hM.2 z trivial ?_)⟩
    rwa [criticalPoints_sub_const] at hz
  · refine (isRegularValue_sub_const_iff c).2 ?_
    rw [zero_add]
    exact hW.isRegularValue_completion hδ0 hδ hFf hFpos
  · rw [criticalPoints_sub_const] at hz
    exact sub_neg.2 (hW.criticalPoints_completion_subset_preimage_Iio hδ0 hδ hFf hFpos hz)
  · exact h.isVanishingCycle_toCompletion_comp hF₀ (hL j) (hLint j) (hLex j).choose_spec
      fun x ↦ sub_neg.2 (hW.lt_of_mem_interior_completion hδ hFf
        (hW.apply_completionEnd_zero_of_eq hFend) hFpos (hLint j x))
  · rw [← hW.preimage_Iic_completion_eq_range hε hδ hFf hFend hFpos]
    ext z
    simp

end DomainFibre

/-! ### Dimension zero -/

section DimensionZero

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * 0))) M₀]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * 0))) (⊤ : ℕ∞) M₀]
  {ω₀ : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * 0))) M₀}
  {X₀ : (x : M₀) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * 0))) x} {f₀ : M₀ → ℝ} {m : ℕ}
  {L : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 → M₀}

/-- **Fibre of dimension zero.** For `k = 0` the fibre `M₀` is a discrete space and `S⁰` is two
points. Then `(ω₀, X₀, f₀)` with the vanishing cycles `L` is an abstract Weinstein Lefschetz
fibration exactly when `M₀` is finite, `f₀` is negative everywhere and each `L j` is injective,
whatever the form `ω₀` and the field `X₀` are: every point of `M₀` is a critical point of `f₀`, so
it must lie in `{f₀ < 0}`, and then `M₀ = {f₀ ≤ 0}` is compact. -/
theorem isAbstractWeinsteinLefschetzFibration_dim_zero_iff :
    IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L ↔
      Finite M₀ ∧ (∀ x, f₀ x < 0) ∧ ∀ j, Function.Injective (L j) := by
  -- The model `EuclideanSpace ℝ (Fin (2 * 0))` is zero; instance search does not reduce `2 * 0`.
  have : Subsingleton (EuclideanSpace ℝ (Fin (2 * 0))) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have : DiscreteTopology M₀ := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * 0))).discreteTopology M₀
  constructor
  · intro hF
    have hlt (x : M₀) : f₀ x < 0 :=
      hF.lt_zero_of_mem_criticalPoints x (by rw [criticalPoints_eq_univ_of_subsingleton]; trivial)
    have : CompactSpace M₀ := isCompact_univ_iff.mp <| by
      simpa [preimage, fun x ↦ (hlt x).le] using hF.isCompact_fibre
    exact ⟨finite_of_compact_of_discrete, hlt,
      fun j ↦ (hF.isVanishingCycle j).isSmoothEmbedding.isEmbedding.injective⟩
  · rintro ⟨hfin, hlt, hL⟩
    have hW : IsWeinsteinStructure ω₀ X₀ f₀ := .of_subsingleton_of_finite ω₀ X₀ f₀
    refine ⟨hW, isMorse_of_subsingleton, isRegularValue_of_notMem_range ?_,
      fun x _ ↦ hlt x, fun j ↦ ⟨hW, ?_, fun x ↦ hlt _, 0,
        SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_of_subsingleton _ _ _⟩⟩
    · rintro ⟨x, hx⟩
      exact (hlt x).ne hx
    · have : DiscreteTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
        (𝓡 0).discreteTopology _
      exact (continuous_of_discreteTopology.isClosedEmbedding (hL j)).isEmbedding
        |>.isSmoothEmbedding_of_subsingleton_of_boundaryless (by simp)

/-- **An example in dimension zero.** On a finite discrete space `M₀`, the zero form, the zero
field and a negative constant function, with vanishing cycles that each send the two points of
`S⁰` to two distinct points of `M₀`, form an abstract Weinstein Lefschetz fibration. -/
theorem isAbstractWeinsteinLefschetzFibration_dim_zero [Finite M₀] {c : ℝ} (hc : c < 0)
    (hL : ∀ j, Function.Injective (L j)) :
    IsAbstractWeinsteinLefschetzFibration 0 0 (fun _ : M₀ ↦ c) L :=
  isAbstractWeinsteinLefschetzFibration_dim_zero_iff.mpr ⟨inferInstance, fun _ ↦ hc, hL⟩

end DimensionZero

end SymplecticGeometry

end
