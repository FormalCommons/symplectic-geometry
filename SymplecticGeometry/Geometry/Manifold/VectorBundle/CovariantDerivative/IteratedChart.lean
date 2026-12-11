/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.Connection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Sections and covariant derivatives read through a partial diffeomorphism and a trivialization

Let `ψ : M → E'` be a partial diffeomorphism onto an open subset of a normed space, and `Φ` a
trivialization in the atlas of a vector bundle `V → M` with fibre `F`. A section `σ` of `V` reads
in `ψ` and `Φ` as `f y = Φ_{ψ⁻¹ y} (σ (ψ⁻¹ y))`, and a section `T` of the bundle of continuous
multilinear maps `(T_xM)^ι → V_x` reads as
`t y = Φ_{ψ⁻¹ y} ∘ T (ψ⁻¹ y) ∘ (dψ⁻¹_y × ⋯ × dψ⁻¹_y)`. This file shows that a differentiable
reading gives a differentiable section:

* `PartialDiffeomorph.mdifferentiableAt_section_of_differentiableAt_comp_symm`: if `f` is
  differentiable at `z`, then `σ` is differentiable at `ψ⁻¹ z`, for `ψ` of class `C¹`;
* `PartialDiffeomorph.mdifferentiableAt_continuousMultilinearMap_of_differentiableAt_comp_symm`:
  if `t` is differentiable at `z`, then `T` is differentiable at `ψ⁻¹ z` as a section of the
  bundle of continuous multilinear maps, for `ψ` of class `C²`.

The second is the hypothesis of Tau Ceti's evaluation rule
`CovariantDerivative.continuousMultilinearMap_apply` for the connection induced on the bundle of
continuous multilinear maps, so that iterated covariant derivatives can be computed from their
readings. The class `C²` is needed for multilinear maps of positive arity: the reading of `T` in
the bundle's own coordinates is `t ∘ ψ` composed with the differential of `ψ` read in the
tangent bundle's coordinates, which is only `C^{n-1}`.

The file then reads one total covariant derivative in `ψ` and `Φ`:

* `CovariantDerivative.continuousLinearMapAt_totalCovariantDerivative_symm_apply`: if the
  connections on `TM` and `V` read as `d + Γ` and `d + A` at `z`, then the reading of Tau
  Ceti's `CovariantDerivative.totalCovariantDerivative` of `T` at `z` is the step of the
  recursion that defines `SymplecticGeometry.iteratedConnectionFDeriv Γ A`, applied to `t`.

Its proof evaluates the induced connection with the rule above on the pullbacks by `ψ` of
constant vector fields: their readings are constant, so their covariant derivatives give the
Christoffel terms.

The same pullbacks show that the Christoffel field is as regular as the connection:

* `CovariantDerivative.contDiffOn_of_mfderiv_symm_apply_eq`: if a `C^k` connection on `TM`
  reads as `d + Γ` at every point of `U ⊆ ψ.target`, for `ψ` of class `C^(k+2)`, then `Γ` is
  `C^k` on `U`. Indeed `Γ y v w` is the reading at `y` of the vector field `∇_X W`, where
  `X` and `W` are the pullbacks of the constant fields `v` and `w`, and that field is `C^k`
  on the source of `ψ` by Tau Ceti's `CovariantDerivative.contMDiffOn_apply`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), the
  components of tensor fields in local coordinates and frames (Chapter 2), and total covariant
  derivatives (Chapter 4).
-/

public section

open Bundle
open scoped Manifold

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : WithTop ℕ∞}

/-- A section `σ` of a `C¹` vector bundle whose reading `y ↦ Φ_{ψ⁻¹ y} (σ (ψ⁻¹ y))` in a partial
diffeomorphism `ψ` of class `C¹` and a trivialization `Φ` of the bundle's atlas is differentiable
at `z ∈ ψ.target`, with `ψ⁻¹ z` in the base set of `Φ`, is differentiable at `ψ⁻¹ z`. -/
theorem mdifferentiableAt_section_of_differentiableAt_comp_symm
    [ContMDiffVectorBundle 1 F V I] (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : n ≠ 0)
    (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ] {σ : Π x : M, V x} {z : E'}
    (hz : z ∈ ψ.target) (hzΦ : ψ.symm z ∈ Φ.baseSet)
    (hσ : DifferentiableAt ℝ (fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y) (σ (ψ.symm y))) z) :
    MDiffAt (T% σ) (ψ.symm z) := by
  rw [Φ.mdifferentiableAt_section_iff I σ hzΦ]
  have hψ : MDiffAt ψ (ψ.symm z) := ψ.mdifferentiableAt hn (ψ.map_target hz)
  rw [← ψ.right_inv hz] at hσ
  refine (hσ.comp_mdifferentiableAt hψ).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds (ψ.map_target hz), Φ.open_baseSet.mem_nhds hzΦ]
    with x hx hxΦ
  exact (Φ.continuousLinearMapAt_apply_of_mem (R := ℝ) hxΦ (σ x)).symm.trans
    (congrArg (fun x' ↦ Φ.continuousLinearMapAt ℝ x' (σ x')) (ψ.left_inv hx)).symm

/-- A section `T` of the bundle of continuous multilinear maps `(T_xM)^ι → V_x` whose reading
`y ↦ Φ_{ψ⁻¹ y} ∘ T (ψ⁻¹ y) ∘ (dψ⁻¹_y × ⋯ × dψ⁻¹_y)` in a partial diffeomorphism `ψ` of class
`C²` and a trivialization `Φ` of the atlas of the `C¹` bundle `V` is differentiable at
`z ∈ ψ.target`, with `ψ⁻¹ z` in the base set of `Φ`, is differentiable at `ψ⁻¹ z`, as a map
into the total space of the bundle. Here `M` is a `C¹` manifold. -/
theorem mdifferentiableAt_continuousMultilinearMap_of_differentiableAt_comp_symm
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n)
    (hn : 2 ≤ n)
    (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ] {ι : Type*} [Fintype ι]
    {T : Π x : M, ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I x) (V x)} {z : E'}
    (hz : z ∈ ψ.target) (hzΦ : ψ.symm z ∈ Φ.baseSet)
    (hT : DifferentiableAt ℝ (fun y ↦
      (Φ.continuousLinearMapAt ℝ (ψ.symm y)).compContinuousMultilinearMap
        ((T (ψ.symm y)).compContinuousLinearMap fun _ ↦ mfderiv 𝓘(ℝ, E') I ψ.symm y)) z) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F))
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) F)
        (E := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I x) (V x)) x (T x))
      (ψ.symm z) := by
  set x₀ := ψ.symm z
  have hx₀ : x₀ ∈ ψ.source := ψ.map_target hz
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  rw [TauCeti.mdifferentiableAt_continuousMultilinearMap_bundle]
  refine ⟨mdifferentiableAt_id, ?_⟩
  set e₂ := trivializationAt F V x₀
  set e₁ := trivializationAt E (TangentSpace I) x₀
  -- The coordinate change from `Φ` to `e₂`, and the differential of `ψ` read in `e₁`.
  have hA : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) 1 (fun x ↦ (Φ.coordChangeL ℝ e₂ x : F →L[ℝ] F)) x₀ :=
    (contMDiffOn_coordChangeL (IB := I) Φ e₂).contMDiffAt
      ((Φ.open_baseSet.inter e₂.open_baseSet).mem_nhds
        ⟨hzΦ, mem_baseSet_trivializationAt F V x₀⟩)
  have hψ : ContMDiffAt I 𝓘(ℝ, E') n ψ x₀ :=
    ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hx₀)
  have hC := hψ.mfderiv_const (m := 1) hn
  have hL := (hA.compContinuousMultilinearMapL (F₁ := fun _ : ι ↦ E)).clm_comp
    (ContMDiffAt.compContinuousLinearMapL (F₂ := F) fun _ : ι ↦ hC)
  rw [← ψ.right_inv hz] at hT
  refine ((hL.mdifferentiableAt one_ne_zero).clm_apply
    (hT.comp_mdifferentiableAt (hψ.mdifferentiableAt hn0))).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds hx₀, Φ.open_baseSet.mem_nhds hzΦ,
    e₂.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀)]
    with x hx hxΦ hx₂
  ext v
  dsimp only [ContinuousMultilinearMap.inCoordinates_apply, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, Function.comp_apply, ContinuousLinearMap.coe_comp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMapL_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  rw [TangentBundle.continuousLinearMapAt_model_space]
  -- The statement's reading uses `mfderiv ψ.symm` as a map out of `E'`, its tangent spaces being
  -- `E'` only by definition, so `simp` cannot rewrite inside it; state its value pointwise.
  change _ = Φ.coordChangeL ℝ e₂ x (Φ.continuousLinearMapAt ℝ (ψ.symm (ψ x))
    (T (ψ.symm (ψ x)) fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm (ψ x)
      (mfderiv I 𝓘(ℝ, E') ψ x (e₁.symmL ℝ x (v i)))))
  simp only [ψ.mfderiv_symm_apply_mfderiv_apply hn0 hx]
  refine Eq.trans ?_ (congrArg (fun x' ↦ Φ.coordChangeL ℝ e₂ x
    (Φ.continuousLinearMapAt ℝ x' (T x' fun i ↦ e₁.symmL ℝ x (v i)))) (ψ.left_inv hx)).symm
  rw [Φ.coordChangeL_apply e₂ ⟨hxΦ, hx₂⟩, Φ.continuousLinearMapAt_apply_of_mem (R := ℝ) hxΦ,
    Φ.symm_apply_apply_mk hxΦ, e₂.continuousLinearMapAt_apply_of_mem (R := ℝ) hx₂]

end PartialDiffeomorph

open SymplecticGeometry VectorField
open scoped ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  {covT : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I F V} {n : WithTop ℕ∞}

/-- **One total covariant derivative read in a chart and a trivialization.** Let `ψ` be a
partial diffeomorphism of class `C²` from `M` onto an open subset of `E'`, `U ⊆ ψ.target`
open, `Φ` a trivialization of `V` in its atlas, and `z ∈ U` with `ψ⁻¹ z` in the base set of
`Φ`. Suppose that at `z` the connection `covT` on `TM` reads as `d + Γ` on vector fields whose
reading `w y = dψ (W (ψ⁻¹ y))` on `U` is differentiable at `z`, and the connection `cov` on `V`
reads as `d + A` on sections whose reading `f y = Φ_{ψ⁻¹ y} (σ (ψ⁻¹ y))` on `U` is
differentiable at `z`. Then for a section `T` of `Mult^j(TM, V)` whose reading
`t y = Φ_{ψ⁻¹ y} ∘ T (ψ⁻¹ y) ∘ (dψ⁻¹_y × ⋯ × dψ⁻¹_y)` on `U` is differentiable at `z`,

`Φ (∇T (dψ⁻¹_z u₀, …, dψ⁻¹_z u_j)) = Dt(z)(u₀)(u₁, …, u_j) + A(z)(u₀)(t z (u₁, …, u_j))`
`  - ∑ᵢ t z (u₁, …, Γ(z)(u₀)(uᵢ), …, u_j)`,

the step of the recursion of `SymplecticGeometry.iteratedConnectionFDeriv`. Here `∇T` is Tau
Ceti's total covariant derivative, `M` and `V` are smooth enough for it to be defined, and `E`
is finite-dimensional. -/
theorem continuousLinearMapAt_totalCovariantDerivative_symm_apply
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : 2 ≤ n) {U : Set E'} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ]
    {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'} {A : E' → E' →L[ℝ] F →L[ℝ] F} {z : E'} (hz : z ∈ U)
    (hzΦ : ψ.symm z ∈ Φ.baseSet)
    (hcovT : ∀ {W : Π x : M, TangentSpace I x} {w : E' → E'},
      (∀ y ∈ U, w y = mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y) (W (ψ.symm y))) →
      DifferentiableAt ℝ w z → ∀ v : E',
      covT W (ψ.symm z) (mfderiv 𝓘(ℝ, E') I ψ.symm z v) =
        mfderiv 𝓘(ℝ, E') I ψ.symm z (fderiv ℝ w z v + Γ z v (w z)))
    (hcov : ∀ {σ : Π x : M, V x} {f : E' → F},
      (∀ y ∈ U, f y = Φ.continuousLinearMapAt ℝ (ψ.symm y) (σ (ψ.symm y))) →
      DifferentiableAt ℝ f z → ∀ v : E',
      Φ.continuousLinearMapAt ℝ (ψ.symm z) (cov σ (ψ.symm z) (mfderiv 𝓘(ℝ, E') I ψ.symm z v)) =
        fderiv ℝ f z v + A z v (f z))
    {j : ℕ} {T : Π x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)}
    {t : E' → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E') F}
    (ht : ∀ y ∈ U, t y = (Φ.continuousLinearMapAt ℝ (ψ.symm y)).compContinuousMultilinearMap
      ((T (ψ.symm y)).compContinuousLinearMap fun _ ↦ mfderiv 𝓘(ℝ, E') I ψ.symm y))
    (htz : DifferentiableAt ℝ t z) (u : Fin (j + 1) → E') :
    Φ.continuousLinearMapAt ℝ (ψ.symm z)
        (totalCovariantDerivative covT cov j T (ψ.symm z)
          fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm z (u i)) =
      fderiv ℝ t z (u 0) (Fin.tail u) +
        iteratedConnectionFDeriv.connectionTerm ℝ E' F j (A z) (t z) u -
        iteratedConnectionFDeriv.christoffelTerm ℝ E' F j (Γ z) (t z) u := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  have hzt : z ∈ ψ.target := hUψ hz
  have hx₀ : ψ.symm z ∈ ψ.source := ψ.map_target hzt
  -- The reading of `T` evaluated on vectors pushed forward by `dψ⁻¹`.
  have hty : ∀ y ∈ U, ∀ w : Fin j → E', t y w = Φ.continuousLinearMapAt ℝ (ψ.symm y)
      (T (ψ.symm y) fun k ↦ mfderiv 𝓘(ℝ, E') I ψ.symm y (w k)) :=
    fun y hy w ↦ by
      rw [ht y hy]
      -- The evaluation lemmas of the two compositions do not match syntactically, the tangent
      -- spaces of `E'` being `E'` only by definition; the equality holds by definition.
      rfl
  -- The sections `s k`, pullbacks by `ψ` of the constant fields `u (k + 1)`, read as them.
  set s : Fin j → Π x : M, TangentSpace I x :=
    fun k ↦ mpullback I 𝓘(ℝ, E') ψ fun y ↦ (u k.succ : TangentSpace 𝓘(ℝ, E') y)
  have hsy : ∀ k, ∀ y ∈ U, s k (ψ.symm y) = mfderiv 𝓘(ℝ, E') I ψ.symm y (u k.succ) :=
    fun k y hy ↦ ψ.mpullback_apply_symm hn0 _ (hUψ hy)
  have hsr : ∀ k, ∀ y ∈ U, u k.succ = mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y) (s k (ψ.symm y)) :=
    fun k y hy ↦ by
      rw [hsy k y hy]
      -- `rw` cannot use the lemma: its vector lies in `TangentSpace 𝓘(ℝ, E') y`, not `E'`.
      exact (ψ.mfderiv_apply_mfderiv_symm_apply hn0 (hUψ hy) _).symm
  have hs : ∀ k, MDiffAt (T% (s k)) (ψ.symm z) := fun k ↦
    MDifferentiableAt.mpullback_vectorField
      (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const _))
      ((ψ.contMDiffOn _ hx₀).contMDiffAt (ψ.open_source.mem_nhds hx₀))
      (ψ.isInvertible_mfderiv hn0 hx₀) hn
  have hT := ψ.mdifferentiableAt_continuousMultilinearMap_of_differentiableAt_comp_symm hn Φ hzt
    hzΦ (htz.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hz)
      fun y hy ↦ (ht y hy).symm))
  have htail : Fin.tail (fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm z (u i)) = fun k ↦ s k (ψ.symm z) :=
    funext fun k ↦ (hsy k z hz).symm
  rw [totalCovariantDerivative_apply, htail, continuousMultilinearMap_apply covT cov hT hs,
    map_sub, map_sum]
  congr 1
  · -- The first term is the derivative of the reading of `T (s₁, …, s_j)`.
    rw [hcov (f := fun y ↦ t y (Fin.tail u)) (fun y hy ↦ ?_)
      (htz.continuousMultilinear_apply_const _) (u 0),
      fderiv_continuousMultilinear_apply_const_apply htz,
      iteratedConnectionFDeriv.connectionTerm_apply]
    rw [hty y hy]
    congr 2
    exact funext fun k ↦ (hsy k y hy).symm
  · -- Each term of the sum is a Christoffel term, from the constant reading of `s k`.
    rw [iteratedConnectionFDeriv.christoffelTerm_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcovT (hsr k) (differentiableAt_const _) (u 0)]
    simp only [fderiv_const_apply, zero_apply, zero_add]
    rw [hty z hz]
    congr 2
    funext i
    rcases eq_or_ne i k with rfl | hik
    · simp [Fin.tail_def]
    · simp [hik, hsy i z hz, Fin.tail_def]

/-- **The Christoffel field of a `C^k` connection, read in a partial diffeomorphism, is `C^k`.**
Let `covT` be a `C^k` connection on the tangent bundle of `M`, `ψ` a partial diffeomorphism of
class `C^n`, `k + 2 ≤ n`, from `M` onto an open subset of `E'`, and `U ⊆ ψ.target`. If at
every point `z ∈ U` the connection reads as `d + Γ` on the vector fields whose reading
`w y = dψ (W (ψ⁻¹ y))` on `U` is differentiable at `z`, then `Γ` is `C^k` on `U`. Here `M` is
a Hausdorff smooth manifold, `E` is finite-dimensional, and `k` is finite or `∞`. -/
theorem contDiffOn_of_mfderiv_symm_apply_eq [T2Space M] {k : ℕ∞ω} [ENat.LEInfty k]
    [ContMDiffCovariantDerivative covT k] (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n)
    (hn : k + 2 ≤ n) {U : Set E'} (hUψ : U ⊆ ψ.target) {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'}
    (hcovT : ∀ z ∈ U, ∀ {W : Π x : M, TangentSpace I x} {w : E' → E'},
      (∀ y ∈ U, w y = mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y) (W (ψ.symm y))) →
      DifferentiableAt ℝ w z → ∀ v : E',
      covT W (ψ.symm z) (mfderiv 𝓘(ℝ, E') I ψ.symm z v) =
        mfderiv 𝓘(ℝ, E') I ψ.symm z (fderiv ℝ w z v + Γ z v (w z))) :
    ContDiffOn ℝ k Γ U := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (one_le_two.trans le_add_self) hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn1).ne'
  have hk1 : k + 1 ≤ n := le_trans (by gcongr; exact one_le_two) hn
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact contDiffOn_empty
  -- The model space `E'` is finite-dimensional, being isomorphic to `E` by `dψ`.
  have : FiniteDimensional ℝ E' := by
    obtain ⟨e, -⟩ := ψ.isInvertible_mfderiv hn0 (ψ.map_target (hUψ hz₀))
    exact e.toLinearEquiv.finiteDimensional
  -- The pullback by `ψ` of the constant vector field `v` on `E'`.
  set P : E' → Π x : M, TangentSpace I x :=
    fun v ↦ mpullback I 𝓘(ℝ, E') ψ fun y ↦ (v : TangentSpace 𝓘(ℝ, E') y)
  have hPy : ∀ v, ∀ y ∈ ψ.target, P v (ψ.symm y) = mfderiv 𝓘(ℝ, E') I ψ.symm y v :=
    fun v y hy ↦ ψ.mpullback_apply_symm hn0 _ hy
  have hP : ∀ v, ∀ m : ℕ∞ω, m + 1 ≤ n → CMDiff[ψ.source] m (T% (P v)) := fun v m hm x hx ↦
    (ContMDiffAt.mpullback_vectorField_preimage
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const _)
      ((ψ.contMDiffOn _ hx).contMDiffAt (ψ.open_source.mem_nhds hx))
      (ψ.isInvertible_mfderiv hn0 hx) hm).contMDiffWithinAt
  refine contDiffOn_clm_apply.2 fun v ↦ contDiffOn_clm_apply.2 fun w ↦ ?_
  -- `x ↦ ∇_{P v} P w` is `C^k` on the source of `ψ`, and so is its reading in `ψ`.
  set Y : Π x : M, TangentSpace I x := fun x ↦ covT (P w) x (P v x)
  have hY : CMDiff[ψ.source] k (T% Y) :=
    covT.contMDiffOn_apply ψ.open_source (hP v k hk1)
      (hP w (k + 1) (by rwa [add_assoc, one_add_one_eq_two]))
  have hG : ContDiffOn ℝ k (mpullback 𝓘(ℝ, E') I ψ.symm Y) ψ.target := by
    refine contMDiffOn_vectorSpace_iff_contDiffOn.1 fun y hy ↦ ?_
    have hx : ψ.symm y ∈ ψ.source := ψ.map_target hy
    exact (ContMDiffWithinAt.mpullback_vectorField_preimage (hY _ hx)
      ((ψ.symm.contMDiffOn _ hy).contMDiffAt (ψ.open_target.mem_nhds hy))
      (ψ.symm.isInvertible_mfderiv hn0 hy) hk1).mono
      fun y' hy' ↦ ψ.map_target hy'
  refine hG.mono hUψ |>.congr fun y hy ↦ ?_
  have hyt := hUψ hy
  -- The reading of `covT` on the constant fields `w` and `v` gives `Γ y v w`.
  have h := hcovT y hy (W := P w) (w := fun _ ↦ w) (fun y' hy' ↦ by
    rw [hPy w y' (hUψ hy')]
    exact (ψ.mfderiv_apply_mfderiv_symm_apply hn0 (hUψ hy') _).symm)
    (differentiableAt_const _) v
  simp only [fderiv_const_apply, zero_apply, zero_add] at h
  rw [← hPy v y hyt] at h
  have h' : mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y) (Y (ψ.symm y)) = Γ y v w :=
    (congrArg (mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y)) h).trans
      (ψ.mfderiv_apply_mfderiv_symm_apply hn0 hyt _)
  rw [← h']
  -- `key` is stated with `ψ.symm.symm`, which is `ψ` by definition; neither Mathlib nor this
  -- library has a lemma for that, so the last step is checked up to this unfolding.
  have key := ψ.symm.mpullback_apply_symm hn0 Y (y := ψ.symm y) (ψ.map_target hyt)
  exact key.symm.trans (congrArg (mpullback 𝓘(ℝ, E') I ψ.symm Y) (ψ.right_inv hyt))

end CovariantDerivative

end
