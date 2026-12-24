/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Topology.VectorBundle.Basic

/-!
# Connections read as `d + A` through a partial diffeomorphism

Let `ψ : M → E'` be a partial diffeomorphism onto an open subset of a normed space, and
`e y : V_{ψ⁻¹ y} →L F'` a family of fibre maps of a vector bundle `V → M` to a normed space `F'`,
such as those of a trivialization or the coordinates in a local frame. This file defines the
predicate that a connection `cov` on `V` reads as `d + A` at a point `y`, for a field
`A : E' → E' →L F' →L F'`, and gives its basic API:

* `CovariantDerivative.IsConnectionFieldAt cov ψ U e A y`: for every section `τ` whose reading
  `g y' = e y' (τ (ψ⁻¹ y'))` on `U` is differentiable at `y`,
  `e y (∇_{dψ⁻¹_y v} τ) = Dg(y)(v) + A(y)(v)(g y)`;
* `CovariantDerivative.IsConnectionFieldAt.of_mem_nhds`: the predicate depends on `U` only near
  `y`;
* `CovariantDerivative.isConnectionFieldAt_mfderiv_iff`: on the tangent bundle, with the
  differentials `dψ_{ψ⁻¹ y}` as fibre maps, the predicate says that the connection reads as
  `d + Γ` through `dψ⁻¹`;
* `CovariantDerivative.apply_mpullback_const_mfderiv_symm_apply`: such a connection, applied to
  the pullback by `ψ` of a constant vector field `w`, gives the Christoffel term `Γ(z)(v)(w)`;
* `CovariantDerivative.IsConnectionFieldAt.continuousLinearMapAt_of_continuousLinearEquiv`: a
  connection that reads as `d + A` in a family of fibre equivalences `e y : V_{ψ⁻¹ y} ≃L F'`
  reads as `d + G⁻¹ (DG + A G)` in a trivialization `Φ`, where `G y = e y ∘ Φ⁻¹_{ψ⁻¹ y}` is the
  gauge; `CovariantDerivative.continuousLinearMapAt_apply_symm_apply_of_continuousLinearEquiv`
  evaluates it on a section.

The statements about the tangent bundle assume that `M` is a `C¹` manifold; nothing here
assumes more, nor that `E` is finite-dimensional.

## References

* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176 (2018),
  the connection coefficients of a connection in local coordinates and frames (Chapter 4).
-/

public section

open Bundle VectorField
open scoped Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  {cov : CovariantDerivative I F V} {n : WithTop ℕ∞}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

section ConnectionField


/-- The connection `cov` on `V` reads as `d + A` at `y`, in the partial diffeomorphism `ψ` and
the family of fibre maps `e y : V_{ψ⁻¹ y} →L F'` to a normed space `F'`, on the sections whose
reading `g y' = e y' (τ (ψ⁻¹ y'))` on `U` is differentiable at `y`: for every such section `τ`
and every `v : E'`, `e y (∇_{dψ⁻¹_y v} τ) = Dg(y)(v) + A(y)(v)(g y)`. The fibre maps can be those
of a trivialization `Φ`, `y ↦ Φ.continuousLinearMapAt ℝ (ψ⁻¹ y)`, or the coordinates in a local
frame. -/
def IsConnectionFieldAt (cov : CovariantDerivative I F V)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (U : Set E')
    (e : ∀ y : E', V (ψ.symm y) →L[ℝ] F') (A : E' → E' →L[ℝ] F' →L[ℝ] F') (y : E') :
    Prop :=
  ∀ ⦃τ : Π x : M, V x⦄ ⦃g : E' → F'⦄, (∀ y' ∈ U, g y' = e y' (τ (ψ.symm y'))) →
    DifferentiableAt ℝ g y → ∀ v : E',
      e y (cov τ (ψ.symm y) (mfderiv 𝓘(ℝ, E') I ψ.symm y v)) = fderiv ℝ g y v + A y v (g y)

variable {ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n} {U : Set E'}
  {e : ∀ y : E', V (ψ.symm y) →L[ℝ] F'} {A : E' → E' →L[ℝ] F' →L[ℝ] F'} {y : E'}

/-- The definition of `CovariantDerivative.IsConnectionFieldAt`, unfolded. -/
theorem isConnectionFieldAt_iff :
    IsConnectionFieldAt cov ψ U e A y ↔
      ∀ ⦃τ : Π x : M, V x⦄ ⦃g : E' → F'⦄, (∀ y' ∈ U, g y' = e y' (τ (ψ.symm y'))) →
        DifferentiableAt ℝ g y → ∀ v : E',
          e y (cov τ (ψ.symm y) (mfderiv 𝓘(ℝ, E') I ψ.symm y v)) =
            fderiv ℝ g y v + A y v (g y) :=
  Iff.rfl

/-- If `cov` reads as `d + A` at `y` in `ψ` and `e`, then on a section `τ` whose reading `g`
on `U` is differentiable at `y`, `e y (∇_{dψ⁻¹_y v} τ) = Dg(y)(v) + A(y)(v)(g y)`. -/
theorem IsConnectionFieldAt.apply_eq (h : IsConnectionFieldAt cov ψ U e A y)
    {τ : Π x : M, V x} {g : E' → F'} (hg : ∀ y' ∈ U, g y' = e y' (τ (ψ.symm y')))
    (hgy : DifferentiableAt ℝ g y) (v : E') :
    e y (cov τ (ψ.symm y) (mfderiv 𝓘(ℝ, E') I ψ.symm y v)) = fderiv ℝ g y v + A y v (g y) :=
  h hg hgy v

/-- Whether `cov` reads as `d + A` at `y` depends on `U` only near `y`: the reading in `ψ` and `e`
on `U` gives the reading on any neighbourhood `U'` of `y`. -/
theorem IsConnectionFieldAt.of_mem_nhds (h : IsConnectionFieldAt cov ψ U e A y) {U' : Set E'}
    (hU' : U' ∈ 𝓝 y) : IsConnectionFieldAt cov ψ U' e A y := by
  intro τ g hg hgy v
  have hg' : (fun y' ↦ e y' (τ (ψ.symm y'))) =ᶠ[𝓝 y] g :=
    Filter.eventually_of_mem hU' fun y' hy' ↦ (hg y' hy').symm
  rw [← hg'.fderiv_eq, ← hg'.eq_of_nhds]
  exact h (fun _ _ ↦ rfl) (hgy.congr_of_eventuallyEq hg') v

end ConnectionField

section Tangent

variable [IsManifold I 1 M] {covT : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- On the tangent bundle, with the differentials `dψ_{ψ⁻¹ y}` as fibre maps to `E'`, the
predicate `CovariantDerivative.IsConnectionFieldAt` says, at a point `z` of `ψ.target`, that
`covT` reads as `d + Γ` through `dψ⁻¹_z`: for every vector field `W` whose reading
`w y = dψ (W (ψ⁻¹ y))` on `U` is differentiable at `z`,
`∇_{dψ⁻¹_z v} W = dψ⁻¹_z (Dw(z)(v) + Γ(z)(v)(w z))`. Here `M` need only be `C¹`. -/
theorem isConnectionFieldAt_mfderiv_iff
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : n ≠ 0)
    {U : Set E'} {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'} {z : E'} (hz : z ∈ ψ.target) :
    IsConnectionFieldAt covT ψ U (fun y ↦ mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y)) Γ z ↔
      ∀ ⦃W : Π x : M, TangentSpace I x⦄ ⦃w : E' → E'⦄,
        (∀ y ∈ U, w y = mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y) (W (ψ.symm y))) →
        DifferentiableAt ℝ w z → ∀ v : E',
          covT W (ψ.symm z) (mfderiv 𝓘(ℝ, E') I ψ.symm z v) =
            mfderiv 𝓘(ℝ, E') I ψ.symm z (fderiv ℝ w z v + Γ z v (w z)) := by
  refine isConnectionFieldAt_iff.trans <| forall₂_congr fun W w ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ forall_congr' fun v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact (ψ.mfderiv_symm_apply_mfderiv_apply_of_mem_target hn hz _).symm
  · rw [h]
    exact ψ.mfderiv_apply_mfderiv_symm_apply hn hz _

/-- Let `ψ` be a partial diffeomorphism from `M` onto an open subset of `E'`, `n ≠ 0`,
`U ⊆ ψ.target` and `z ∈ ψ.target`. If at `z` the connection `covT` on `TM` reads as `d + Γ` in the
differentials `dψ_{ψ⁻¹ y}` (`CovariantDerivative.IsConnectionFieldAt`), then on the pullback by
`ψ` of the constant field `w` it gives the Christoffel term:
`∇_{dψ⁻¹_z v} (ψ^* w) = dψ⁻¹_z (Γ(z)(v)(w))`. -/
theorem apply_mpullback_const_mfderiv_symm_apply (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n)
    (hn : n ≠ 0) {U : Set E'} (hUψ : U ⊆ ψ.target) {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'} {z : E'}
    (hz : z ∈ ψ.target)
    (hcovT : IsConnectionFieldAt covT ψ U (fun y ↦ mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y)) Γ z)
    (v w : E') :
    covT (mpullback I 𝓘(ℝ, E') ψ fun y ↦ (w : TangentSpace 𝓘(ℝ, E') y)) (ψ.symm z)
        (mfderiv 𝓘(ℝ, E') I ψ.symm z v) =
      mfderiv 𝓘(ℝ, E') I ψ.symm z (Γ z v w) := by
  have h := (isConnectionFieldAt_mfderiv_iff ψ hn hz).1 hcovT (w := fun _ ↦ w)
    (fun y hy ↦ (ψ.mfderiv_apply_mpullback_apply_symm hn
      (fun y ↦ (w : TangentSpace 𝓘(ℝ, E') y)) (hUψ hy)).symm) (differentiableAt_const _) v
  simpa only [fderiv_const_apply, zero_apply, zero_add] using h


end Tangent

/-! ### Change of fibre maps -/

section FibreEquiv

open ContinuousLinearMap

/-- **A connection read in a family of fibre equivalences, read in a trivialization.** Let `ψ` be
a partial diffeomorphism from `M` onto an open subset of `E'`, `U ⊆ E'`, `Φ` a trivialization of
`V` with fibre `F`, and `e y : V_{ψ⁻¹ y} ≃L F'` a family of continuous linear equivalences onto
a normed space `F'`. Let `y ∈ ψ.target` with `ψ⁻¹ y` in the base set of `Φ`, such that the gauge
`G y' = e y' ∘ Φ⁻¹_{ψ⁻¹ y'} : F →L F'` is differentiable at `y`. If `cov` reads at `y` as
`d + A` on sections whose reading `y' ↦ e y' (σ (ψ⁻¹ y'))` on `U` is differentiable at `y`, then
on a section whose reading `f` in `Φ` near `y` is differentiable at `y`,

`Φ (∇_{dψ⁻¹_y v} σ) = Df(y)(v) + G(y)⁻¹ (DG(y)(v)(f y) + A(y)(v)(G(y)(f y)))`. -/
theorem continuousLinearMapAt_apply_symm_apply_of_continuousLinearEquiv
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) {U : Set E'} (Φ : Trivialization F (π F V))
    [Φ.IsLinear ℝ] (e : ∀ y : E', V (ψ.symm y) ≃L[ℝ] F') {A : E' → E' →L[ℝ] F' →L[ℝ] F'} {y : E'}
    (hyψ : y ∈ ψ.target) (hyΦ : ψ.symm y ∈ Φ.baseSet)
    (hG : DifferentiableAt ℝ
      (fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y')) y)
    (hcov : IsConnectionFieldAt cov ψ U (fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F')) A y)
    {σ : Π x : M, V x} {f : E' → F}
    (hf : ∀ᶠ y' in 𝓝 y, f y' = Φ.continuousLinearMapAt ℝ (ψ.symm y') (σ (ψ.symm y')))
    (hfy : DifferentiableAt ℝ f y) (v : E') :
    Φ.continuousLinearMapAt ℝ (ψ.symm y) (cov σ (ψ.symm y) (mfderiv 𝓘(ℝ, E') I ψ.symm y v)) =
      fderiv ℝ f y v + inverse ((e y : V (ψ.symm y) →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y))
        (fderiv ℝ (fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y')) y v (f y) +
          A y v (e y (Φ.symmL ℝ (ψ.symm y) (f y)))) := by
  set G : E' → F →L[ℝ] F' := fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y')
  -- Near `y`, the reading of `σ` in `e` is `G` applied to its reading in `Φ`.
  set g : E' → F' := fun y' ↦ e y' (σ (ψ.symm y'))
  have hg : g =ᶠ[𝓝 y] fun y' ↦ G y' (f y') := by
    filter_upwards [hf, (ψ.isOpen_inter_preimage_symm Φ.open_baseSet).mem_nhds ⟨hyψ, hyΦ⟩]
      with y' hfy' hy'Φ
    simp only [g, G, hfy', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Φ.symmL_continuousLinearMapAt hy'Φ.2]
  have h := hcov.apply_eq (g := g) (fun _ _ ↦ by rw [ContinuousLinearEquiv.coe_coe])
    ((hG.clm_apply hfy).congr_of_eventuallyEq hg) v
  rw [hg.fderiv_eq, hg.eq_of_nhds, fderiv_clm_apply hG hfy] at h
  -- At `y`, the inverse of the gauge is `Φ ∘ (e y)⁻¹`.
  have h' := congrArg (Φ.continuousLinearMapAt ℝ (ψ.symm y) ∘ (e y).symm) h
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at h'
  rw [h', inverse_equiv_comp, Φ.inverse_symmL hyΦ]
  simp only [G, add_apply, ContinuousLinearMap.comp_apply, flip_apply, map_add, add_assoc,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    Φ.continuousLinearMapAt_symmL hyΦ]

/-- **Change of fibre maps.** Let `ψ` be a partial diffeomorphism from `M` onto an open subset of
`E'`, `Φ` a trivialization of `V` with fibre `F`, and `e y : V_{ψ⁻¹ y} ≃L F'` a family of
continuous linear equivalences onto a normed space `F'`. Let `U` be a neighbourhood of a point
`y ∈ ψ.target` with `ψ⁻¹ y` in the base set of `Φ`, such that the gauge
`G y' = e y' ∘ Φ⁻¹_{ψ⁻¹ y'} : F →L F'` is differentiable at `y`. If
`cov` reads as `d + A` at `y` in `e`, then it reads as `d + A_Φ` at `y` in `Φ`,
with `A_Φ(y')(v) = G(y')⁻¹ ∘ (DG(y')(v) + A(y')(v) ∘ G(y'))`. -/
theorem IsConnectionFieldAt.continuousLinearMapAt_of_continuousLinearEquiv
    {ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n} {U : Set E'} {y : E'} (hU : U ∈ 𝓝 y)
    {Φ : Trivialization F (π F V)} [Φ.IsLinear ℝ] {e : ∀ y : E', V (ψ.symm y) ≃L[ℝ] F'}
    {A : E' → E' →L[ℝ] F' →L[ℝ] F'} (hyψ : y ∈ ψ.target)
    (hyΦ : ψ.symm y ∈ Φ.baseSet)
    (hG : DifferentiableAt ℝ
      (fun y' ↦ (e y' : V (ψ.symm y') →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y')) y)
    (hcov : IsConnectionFieldAt cov ψ U (fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F')) A y) :
    IsConnectionFieldAt cov ψ U (fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y))
      (fun y' ↦ (compL ℝ F F' F
        (inverse ((e y' : V (ψ.symm y') →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y')))).comp
          (fderiv ℝ (fun y'' ↦ (e y'' : V (ψ.symm y'') →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y'')) y' +
            ((compL ℝ F F' F').flip
              ((e y' : V (ψ.symm y') →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y'))).comp (A y'))) y := by
  intro τ g hg hgy v
  rw [continuousLinearMapAt_apply_symm_apply_of_continuousLinearEquiv ψ Φ e hyψ hyΦ hG hcov
    (Filter.eventually_of_mem hU hg) hgy v]
  simp only [comp_apply, add_apply, compL_apply, flip_apply, ContinuousLinearEquiv.coe_coe]


end FibreEquiv

end CovariantDerivative

end
