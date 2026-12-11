/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.Connection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Topology.VectorBundle.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Basic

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

The predicate `CovariantDerivative.IsConnectionFieldAt cov ψ U e A y` says that the connection
`cov` on `V` reads as `d + A` at `y` in a family of fibre maps `e y : V_{ψ⁻¹ y} →L F'` to a
normed space `F'`, such as those of a trivialization. On the tangent bundle, with the
differentials `dψ_{ψ⁻¹ y}` as fibre maps, it says that the connection reads as `d + Γ` through
`dψ⁻¹` (`CovariantDerivative.isConnectionFieldAt_mfderiv_iff`). The file then reads one total
covariant derivative in `ψ` and `Φ`:

* `CovariantDerivative.continuousLinearMapAt_totalCovariantDerivative_symm_apply`: if the
  connections on `TM` and `V` read as `d + Γ` and `d + A` at `z`, then the reading of Tau
  Ceti's `CovariantDerivative.totalCovariantDerivative` of `T` at `z` is the step of the
  recursion that defines `SymplecticGeometry.iteratedConnectionFDeriv Γ A`, applied to `t`.

Its proof evaluates the induced connection with the rule above on the pullbacks by `ψ` of
constant vector fields: their readings are constant
(`PartialDiffeomorph.mfderiv_apply_mpullback_apply_symm`), so their covariant derivatives give the
Christoffel terms (`CovariantDerivative.apply_mpullback_const_mfderiv_symm_apply`).

By induction on the order, the file then reads every iterated covariant derivative:

* `CovariantDerivative.continuousLinearMapAt_iteratedCovariantDerivative_symm_apply`: if the
  connections read as `d + Γ` and `d + A` on `U`, the reading `f` of a section is `Cʲ` at `z`,
  and `Γ`, `A` are `C^(j-1)` at `z`, then the reading of Tau Ceti's
  `CovariantDerivative.iteratedCovariantDerivative` of order `j` at `z` is
  `SymplecticGeometry.iteratedConnectionFDeriv Γ A j f z`.

Its step applies the previous result to the reading of `∇ʲσ`, which agrees with
`iteratedConnectionFDeriv Γ A j f` near `z` by the induction hypothesis, since `Cʲ` regularity
at a point holds on a neighbourhood; so the two have the same derivative at `z`.

The pullbacks of constant vector fields also show that the Christoffel field is as regular as
the connection:

* `CovariantDerivative.contDiffOn_of_mfderiv_symm_apply_eq`: if a `C^k` connection on `TM`
  reads as `d + Γ` at every point of `U ⊆ ψ.target`, for `ψ` of class `C^(k+2)`, then `Γ` is
  `C^k` on `U`. Indeed `Γ y v w` is the reading at `y` of the vector field `∇_X W`, where
  `X` and `W` are the pullbacks of the constant fields `v` and `w`, and that field is `C^k`
  on the source of `ψ` by Tau Ceti's `CovariantDerivative.contMDiffOn_apply`.

Finally, the same argument shows that the connection field `A` is as regular as the
connection:

* `CovariantDerivative.contDiffOn_of_continuousLinearMapAt_symm_apply_eq`: if a `C^k` connection
  on a `C^(k+1)` bundle `V` with finite-dimensional fibre reads as `d + A` at every point of
  `U ⊆ ψ.target` over the base set of `Φ`, for `ψ` of class `C^(k+1)`, then `A` is `C^k` there.
  Indeed `A y v e₀` is the reading at `y` of `∇_X σ`, where `σ` is the section `x ↦ Φ⁻¹_x e₀`,
  whose reading is constant, and `X` the pullback by `ψ` of the constant field `v`; that section
  is `C^k` by Tau Ceti's `CovariantDerivative.contMDiffOn_apply`.

Together, these remove the regularity hypotheses on `Γ` and `A`:

* `CovariantDerivative.iteratedCovariantDerivative_chart_symm_apply`: for `C^k` connections and
  `j - 1 ≤ k`, the reading of the iterated covariant derivative of order `j` at `z` of a section
  whose reading `f` is `Cʲ` at `z` is `SymplecticGeometry.iteratedConnectionFDeriv Γ A j f z`.

The last section replaces the trivialization by any family `e y : V_{ψ⁻¹ y} ≃L F'` of fibre
equivalences onto a normed space `F'`, such as the coordinates in a local frame, for which the
gauge `G y = e y ∘ Φ⁻¹_{ψ⁻¹ y} : F →L F'` against a trivialization `Φ` of the atlas is regular:

* `CovariantDerivative.continuousLinearMapAt_apply_symm_apply_of_continuousLinearEquiv`: if
  `cov` reads as `d + A` in `e`, it reads in `Φ` as `d + G⁻¹ (DG + A G)`, which
  `CovariantDerivative.IsConnectionFieldAt.continuousLinearMapAt_of_continuousLinearEquiv` states
  with the predicate;
* `CovariantDerivative.continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply`: the
  reading in `e` of the iterated covariant derivative of order `j` of a section whose reading
  `f` is `Cʲ` at `z` is `SymplecticGeometry.iteratedConnectionFDeriv Γ A j f z`.

The second follows from `CovariantDerivative.iteratedCovariantDerivative_chart_symm_apply` in
`Φ` and the change of trivialization `SymplecticGeometry.iteratedConnectionFDeriv_clm_apply`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), the
  components of tensor fields in local coordinates and frames (Chapter 2), and total covariant
  derivatives (Chapter 4).
-/

public section

open Bundle
open scoped Manifold

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- For a continuous linear map `L : W → F`, a map `g : E' → M` and a continuous multilinear map
`T : (T_{g y}M)^ι → W`, the map `L ∘ T ∘ (dg_y × ⋯ × dg_y)` takes at `w` the value
`L (T (dg_y w₁, …, dg_y wₙ))`. -/
theorem compContinuousMultilinearMap_compContinuousLinearMap_mfderiv_apply
    (L : W →L[ℝ] F) {ι : Type*} (g : E' → M) (y : E')
    (T : ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I (g y)) W) (w : ι → E') :
    L.compContinuousMultilinearMap (T.compContinuousLinearMap fun _ ↦ mfderiv 𝓘(ℝ, E') I g y) w =
      L (T fun i ↦ mfderiv 𝓘(ℝ, E') I g y (w i)) :=
  -- The evaluation lemmas of the two compositions do not apply syntactically, the tangent
  -- spaces of `E'` being `E'` only by definition.
  rfl

end ContinuousLinearMap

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
  rw [Φ.continuousLinearMapAt_apply_of_mem ℝ hxΦ, e₂.continuousLinearMapAt_apply_of_mem ℝ hx₂]
  exact (Φ.coordChangeL_apply_snd ℝ e₂ (p := ⟨_, _⟩) hxΦ hx₂).symm

end PartialDiffeomorph

open SymplecticGeometry VectorField
open scoped ContDiff Topology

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

section ConnectionField

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]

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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- On the tangent bundle, with the differentials `dψ_{ψ⁻¹ y}` as fibre maps to `E'`, the
predicate `CovariantDerivative.IsConnectionFieldAt` says, at a point `z` of `ψ.target`, that
`covT` reads as `d + Γ` through `dψ⁻¹_z`: for every vector field `W` whose reading
`w y = dψ (W (ψ⁻¹ y))` on `U` is differentiable at `z`,
`∇_{dψ⁻¹_z v} W = dψ⁻¹_z (Dw(z)(v) + Γ(z)(v)(w z))`. Here `M` need only be `C¹`. -/
theorem isConnectionFieldAt_mfderiv_iff [IsManifold I 1 M]
    {covT : CovariantDerivative I E (TangentSpace I : M → Type _)}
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

omit [FiniteDimensional ℝ E] in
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

/-- **One total covariant derivative read in a chart and a trivialization.** Let `ψ` be a
partial diffeomorphism of class `C²` from `M` onto an open subset of `E'`, `U ⊆ ψ.target`
open, `Φ` a trivialization of `V` in its atlas, and `z ∈ U` with `ψ⁻¹ z` in the base set of
`Φ`. Suppose that at `z` the connection `covT` on `TM` reads as `d + Γ` in the differentials
`dψ_{ψ⁻¹ y}` (`CovariantDerivative.isConnectionFieldAt_mfderiv_iff`), and the connection `cov` on
`V` reads as `d + A` in `Φ` (`CovariantDerivative.IsConnectionFieldAt`). Then for a section `T` of
`Mult^j(TM, V)` whose reading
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
    (hcovT : IsConnectionFieldAt covT ψ U (fun y ↦ mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y)) Γ z)
    (hcov : IsConnectionFieldAt cov ψ U (fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y)) A z)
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
      exact ContinuousLinearMap.compContinuousMultilinearMap_compContinuousLinearMap_mfderiv_apply
        _ _ y _ w
  -- The sections `s k`, pullbacks by `ψ` of the constant fields `u (k + 1)`, read as them.
  set s : Fin j → Π x : M, TangentSpace I x :=
    fun k ↦ mpullback I 𝓘(ℝ, E') ψ fun y ↦ (u k.succ : TangentSpace 𝓘(ℝ, E') y)
  have hsy : ∀ k, ∀ y ∈ U, s k (ψ.symm y) = mfderiv 𝓘(ℝ, E') I ψ.symm y (u k.succ) :=
    fun k y hy ↦ ψ.mpullback_apply_symm hn0 _ (hUψ hy)
  have hs : ∀ k, MDiffAt (T% (s k)) (ψ.symm z) := fun k ↦
    (((ψ.contMDiffOn_mpullback (m := 1) (t := Set.univ)
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn
      (by rwa [one_add_one_eq_two])).mono fun _ hx ↦ ⟨hx, Set.mem_univ _⟩).contMDiffAt
      (ψ.open_source.mem_nhds hx₀)).mdifferentiableAt one_ne_zero
  have hT := ψ.mdifferentiableAt_continuousMultilinearMap_of_differentiableAt_comp_symm hn Φ hzt
    hzΦ (htz.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hz)
      fun y hy ↦ (ht y hy).symm))
  have htail : Fin.tail (fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm z (u i)) = fun k ↦ s k (ψ.symm z) :=
    funext fun k ↦ (hsy k z hz).symm
  rw [totalCovariantDerivative_apply, htail, continuousMultilinearMap_apply covT cov hT hs,
    map_sub, map_sum]
  congr 1
  · -- The first term is the derivative of the reading of `T (s₁, …, s_j)`.
    rw [hcov.apply_eq (g := fun y ↦ t y (Fin.tail u)) (fun y hy ↦ ?_)
      (htz.continuousMultilinear_apply_const _) (u 0),
      fderiv_continuousMultilinear_apply_const_apply htz,
      iteratedConnectionFDeriv.connectionTerm_apply]
    rw [hty y hy]
    congr 2
    exact funext fun k ↦ (hsy k y hy).symm
  · -- Each term of the sum is a Christoffel term, from the constant reading of `s k`.
    rw [iteratedConnectionFDeriv.christoffelTerm_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [apply_mpullback_const_mfderiv_symm_apply ψ hn0 hUψ hzt hcovT, hty z hz]
    congr 2
    funext i
    rcases eq_or_ne i k with rfl | hik
    · simp [Fin.tail_def]
    · simp [hik, hsy i z hz, Fin.tail_def]

/-- **Iterated covariant derivatives read in a chart and a trivialization.** Let `ψ` be a
partial diffeomorphism of class `C²` from `M` onto an open subset of `E'`, `U ⊆ ψ.target` open,
and `Φ` a trivialization of `V` in its atlas. Suppose that at every point of `U` the connection
`covT` on `TM` reads as `d + Γ` in the differentials `dψ_{ψ⁻¹ y}`
(`CovariantDerivative.isConnectionFieldAt_mfderiv_iff`), and that at every point `y` of `U`
with `ψ⁻¹ y` in the base set of `Φ` the connection `cov` on `V` reads as
`d + A` in `Φ` (`CovariantDerivative.IsConnectionFieldAt`). Let `σ` be a
section of `V` whose reading `f y = Φ_{ψ⁻¹ y} (σ (ψ⁻¹ y))` on `U` is `Cʲ` at `z ∈ U`, with
`ψ⁻¹ z` in the base set of `Φ`, and suppose that `Γ` and `A` are `C^(j-1)` at `z`. Then the
reading of `∇ʲσ` at `z` is `SymplecticGeometry.iteratedConnectionFDeriv Γ A j f z`:

`Φ (∇ʲσ (dψ⁻¹_z u₁, …, dψ⁻¹_z u_j)) = ∇̂ʲ f (z) (u₁, …, u_j)`.

Here `∇ʲσ` is Tau Ceti's iterated covariant derivative. -/
theorem continuousLinearMapAt_iteratedCovariantDerivative_symm_apply
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : 2 ≤ n) {U : Set E'} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ]
    {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'} {A : E' → E' →L[ℝ] F →L[ℝ] F}
    (hcovT : ∀ y ∈ U,
      IsConnectionFieldAt covT ψ U (fun y ↦ mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y)) Γ y)
    (hcov : ∀ y ∈ U, ψ.symm y ∈ Φ.baseSet →
      IsConnectionFieldAt cov ψ U (fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y)) A y)
    {σ : Π x : M, V x} {f : E' → F}
    (hf : ∀ y ∈ U, f y = Φ.continuousLinearMapAt ℝ (ψ.symm y) (σ (ψ.symm y)))
    {j : ℕ} {z : E'} (hz : z ∈ U) (hzΦ : ψ.symm z ∈ Φ.baseSet) (hfz : ContDiffAt ℝ j f z)
    (hΓ : ContDiffAt ℝ (j - 1 : ℕ) Γ z) (hA : ContDiffAt ℝ (j - 1 : ℕ) A z) (u : Fin j → E') :
    Φ.continuousLinearMapAt ℝ (ψ.symm z)
        (iteratedCovariantDerivative covT cov j σ (ψ.symm z)
          fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm z (u i)) =
      iteratedConnectionFDeriv Γ A j f z u := by
  induction j generalizing z with
  | zero =>
    rw [iteratedCovariantDerivative_zero_apply, iteratedConnectionFDeriv_zero_apply, hf z hz]
  | succ j ih =>
    -- The reading `t` of `∇ʲσ` agrees near `z` with `∇̂ʲ f`, by the induction hypothesis.
    set t : E' → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E') F := fun y ↦
      (Φ.continuousLinearMapAt ℝ (ψ.symm y)).compContinuousMultilinearMap
        ((iteratedCovariantDerivative covT cov j σ (ψ.symm y)).compContinuousLinearMap
          fun _ ↦ mfderiv 𝓘(ℝ, E') I ψ.symm y)
    have hsymm : ∀ᶠ y in 𝓝 z, ψ.symm y ∈ Φ.baseSet :=
      (ψ.toOpenPartialHomeomorph.continuousAt_symm (hUψ hz)).preimage_mem_nhds
        (Φ.open_baseSet.mem_nhds hzΦ)
    have hj : ((j + 1 - 1 : ℕ) : WithTop ℕ∞) = j := by simp
    have hjle : ((j - 1 : ℕ) : WithTop ℕ∞) ≤ j := by exact_mod_cast Nat.sub_le j 1
    rw [hj] at hΓ hA
    have htN : t =ᶠ[𝓝 z] iteratedConnectionFDeriv Γ A j f := by
      filter_upwards [hU.mem_nhds hz, hsymm, hfz.eventually (by simp), hΓ.eventually (by simp),
        hA.eventually (by simp)] with y hy hyΦ hfy hΓy hAy
      ext w
      refine Eq.trans
        (ContinuousLinearMap.compContinuousMultilinearMap_compContinuousLinearMap_mfderiv_apply
          _ _ y _ w) ?_
      exact ih hy hyΦ (hfy.of_le (by exact_mod_cast Nat.le_succ j)) (hΓy.of_le hjle)
        (hAy.of_le hjle) w
    have ht : DifferentiableAt ℝ t z :=
      ((contDiffAt_iteratedConnectionFDeriv (m := 1) (by simpa using hfz)
        (by simpa using hΓ) (by simpa using hA)).differentiableAt one_ne_zero).congr_of_eventuallyEq
        htN
    rw [iteratedCovariantDerivative_succ,
      continuousLinearMapAt_totalCovariantDerivative_symm_apply ψ hn hU hUψ Φ hz hzΦ
        (hcovT z hz) (hcov z hz hzΦ) (t := t) (fun _ _ ↦ rfl) ht u,
      htN.fderiv_eq, htN.eq_of_nhds, iteratedConnectionFDeriv_succ_eq]
    simp

/-- **The Christoffel field of a `C^k` connection, read in a partial diffeomorphism, is `C^k`.**
Let `covT` be a `C^k` connection on the tangent bundle of `M`, `ψ` a partial diffeomorphism of
class `C^n`, `k + 2 ≤ n`, from `M` onto an open subset of `E'`, and `U ⊆ ψ.target`. If at
every point `z ∈ U` the connection reads as `d + Γ` in the differentials `dψ_{ψ⁻¹ y}`
(`CovariantDerivative.isConnectionFieldAt_mfderiv_iff`), then `Γ` is `C^k` on `U`. Here `M` is
a Hausdorff smooth manifold, `E` is finite-dimensional, and `k` is finite or `∞`. -/
theorem contDiffOn_of_mfderiv_symm_apply_eq [T2Space M] {k : ℕ∞ω} [ENat.LEInfty k]
    [ContMDiffCovariantDerivative covT k] (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n)
    (hn : k + 2 ≤ n) {U : Set E'} (hUψ : U ⊆ ψ.target) {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'}
    (hcovT : ∀ z ∈ U,
      IsConnectionFieldAt covT ψ U (fun y ↦ mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y)) Γ z) :
    ContDiffOn ℝ k Γ U := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (one_le_two.trans le_add_self) hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn1).ne'
  have hk1 : k + 1 ≤ n := le_trans (by gcongr; exact one_le_two) hn
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact contDiffOn_empty
  -- The model space `E'` is finite-dimensional, being isomorphic to `E` by `dψ`.
  have : FiniteDimensional ℝ E' := TauCeti.finiteDimensional_of_injective_mfderiv
    (ψ.symm.isInvertible_mfderiv hn0 (hUψ hz₀)).injective
  -- The pullback by `ψ` of the constant vector field `v` on `E'`.
  set P : E' → Π x : M, TangentSpace I x :=
    fun v ↦ mpullback I 𝓘(ℝ, E') ψ fun y ↦ (v : TangentSpace 𝓘(ℝ, E') y)
  have hPy : ∀ v, ∀ y ∈ ψ.target, P v (ψ.symm y) = mfderiv 𝓘(ℝ, E') I ψ.symm y v :=
    fun v y hy ↦ ψ.mpullback_apply_symm hn0 _ hy
  have hP : ∀ v, ∀ m : ℕ∞ω, m + 1 ≤ n → CMDiff[ψ.source] m (T% (P v)) := fun v m hm ↦
    (ψ.contMDiffOn_mpullback (t := Set.univ)
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn
      hm).mono fun _ hx ↦ ⟨hx, Set.mem_univ _⟩
  refine contDiffOn_clm_apply.2 fun v ↦ contDiffOn_clm_apply.2 fun w ↦ ?_
  -- `x ↦ ∇_{P v} P w` is `C^k` on the source of `ψ`, and so is its reading in `ψ`.
  set Y : Π x : M, TangentSpace I x := fun x ↦ covT (P w) x (P v x)
  have hY : CMDiff[ψ.source] k (T% Y) :=
    covT.contMDiffOn_apply ψ.open_source (hP v k hk1)
      (hP w (k + 1) (by rwa [add_assoc, one_add_one_eq_two]))
  have hG : ContDiffOn ℝ k (mpullback 𝓘(ℝ, E') I ψ.symm Y) ψ.target :=
    contMDiffOn_vectorSpace_iff_contDiffOn.1 <|
      (ψ.symm.contMDiffOn_mpullback hY hk1).mono fun y hy ↦ ⟨hy, ψ.map_target hy⟩
  refine hG.mono hUψ |>.congr fun y hy ↦ ?_
  have hyt := hUψ hy
  -- The reading of `covT` on the constant fields `w` and `v` gives `Γ y v w`.
  have h := apply_mpullback_const_mfderiv_symm_apply ψ hn0 hUψ hyt (hcovT y hy) v w
  rw [← hPy v y hyt] at h
  exact ((mpullback_apply_eq_iff (ψ.symm.isInvertible_mfderiv hn0 hyt) Y _).2 h.symm).symm

omit [ContMDiffVectorBundle 1 F V I] in
/-- **The connection field read in a chart and a trivialization is `C^k`.** Let `cov` be a `C^k`
connection on a `C^(k+1)` bundle `V` over a smooth Hausdorff manifold `M`, `ψ` a partial
diffeomorphism of class `C^(k+1)` from `M` onto an open subset of `E'`, `U ⊆ ψ.target` open, and
`Φ` a trivialization of `V` in its atlas. Suppose that at each `z ∈ U` with `ψ⁻¹ z` in the base set
of `Φ`, `cov` reads as `d + A`: for every section `σ` whose reading
`f y = Φ_{ψ⁻¹ y} (σ (ψ⁻¹ y))` on `U` is differentiable at `z`,
`Φ (∇_{dψ⁻¹_z v} σ) = Df(z)(v) + A(z)(v)(f z)`. Then `A` is `C^k` on the set of such points.
Here `E` and `F` are finite-dimensional, and `k` is finite or `∞`. -/
theorem contDiffOn_of_continuousLinearMapAt_symm_apply_eq [T2Space M]
    [FiniteDimensional ℝ F] {k : ℕ∞ω} [ENat.LEInfty k] [ContMDiffVectorBundle (k + 1) F V I]
    [ContMDiffCovariantDerivative cov k] (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n)
    (hn : k + 1 ≤ n) {U : Set E'} (hU : IsOpen U) (hUψ : U ⊆ ψ.target)
    (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ] {A : E' → E' →L[ℝ] F →L[ℝ] F}
    (hcov : ∀ z ∈ U, ψ.symm z ∈ Φ.baseSet →
      IsConnectionFieldAt cov ψ U (fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y)) A z) :
    ContDiffOn ℝ k A (U ∩ ψ.symm ⁻¹' Φ.baseSet) := by
  set W := U ∩ ψ.symm ⁻¹' Φ.baseSet
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by simp) hn).ne'
  rcases W.eq_empty_or_nonempty with hW | ⟨z₀, hz₀⟩
  · simp [W, hW]
  -- `E'` is finite-dimensional, being isomorphic to a tangent space of `M` by `dψ`.
  have : FiniteDimensional ℝ E' := TauCeti.finiteDimensional_of_injective_mfderiv
    (ψ.symm.isInvertible_mfderiv hn0 (hUψ hz₀.1)).injective
  have hWo : IsOpen W := by
    have h := hU.inter (ψ.isOpen_inter_preimage_symm Φ.open_baseSet)
    rwa [← Set.inter_assoc, Set.inter_eq_left.2 hUψ] at h
  set u := ψ.source ∩ Φ.baseSet
  have hu : IsOpen u := ψ.open_source.inter Φ.open_baseSet
  refine contDiffOn_clm_apply.2 fun v ↦ contDiffOn_clm_apply.2 fun e₀ ↦ ?_
  -- The frame section `x ↦ Φ⁻¹_x e₀`, which reads as the constant `e₀`.
  set σ : Π x : M, V x := fun x ↦ Φ.symm x e₀
  have hσ : CMDiff[u] (k + 1) (T% σ) :=
    (TauCeti.Manifold.contMDiffOn_symm_baseSet (e := Φ) e₀).mono Set.inter_subset_right
  -- The pullback by `ψ` of the constant vector field `v`.
  set X : Π x : M, TangentSpace I x := mpullback I 𝓘(ℝ, E') ψ fun _ ↦ v
  have hX : CMDiff[u] k (T% X) :=
    (ψ.contMDiffOn_mpullback (t := Set.univ)
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn
      hn).mono fun _ hx ↦ ⟨hx.1, Set.mem_univ _⟩
  have : ContMDiffVectorBundle k F V I := .of_le (le_self_add (b := 1))
  have hr := (Φ.contMDiffOn_section_iff hu Set.inter_subset_right).1
    (cov.contMDiffOn_apply hu hX hσ)
  have hc := hr.comp ((ψ.symm.contMDiffOn.of_le (le_self_add.trans hn)).mono
    fun y (hy : y ∈ W) ↦ hUψ hy.1) fun y (hy : y ∈ W) ↦ ⟨ψ.map_target (hUψ hy.1), hy.2⟩
  refine (contMDiffOn_iff_contDiffOn.1 hc).congr fun y hy ↦ ?_
  have hyt : y ∈ ψ.target := hUψ hy.1
  -- Near `y`, the reading of `σ` is the constant `e₀`.
  set f : E' → F := fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y) (σ (ψ.symm y))
  have hf : f =ᶠ[nhds y] fun _ ↦ e₀ :=
    Filter.eventually_of_mem (hWo.mem_nhds hy) fun y' hy' ↦ by
      simp only [f, σ, Φ.continuousLinearMapAt_apply_of_mem (R := ℝ) hy'.2,
        Φ.apply_mk_symm hy'.2]
  have h := (hcov y hy.1 hy.2).apply_eq (g := f) (fun _ _ ↦ rfl)
    (differentiableAt_const e₀ |>.congr_of_eventuallyEq hf) v
  rw [hf.fderiv_eq, fderiv_const_apply, hf.eq_of_nhds] at h
  simp only [Function.comp_apply, zero_apply, zero_add] at h ⊢
  have hX : X (ψ.symm y) = mfderiv 𝓘(ℝ, E') I ψ.symm y v := ψ.mpullback_apply_symm hn0 _ hyt
  rw [← h, hX,
    Φ.continuousLinearMapAt_apply_of_mem (R := ℝ) hy.2]

omit [ContMDiffVectorBundle 1 F V I] in
/-- **Iterated covariant derivatives of `C^k` connections read in a chart and a
trivialization.** Let `covT` and `cov` be `C^k` connections on the tangent bundle of a smooth
Hausdorff manifold `M` and on a `C^(k+1)` bundle `V` with finite-dimensional fibre, `ψ` a
partial diffeomorphism of class `C^(k+2)` from `M` onto an open subset of `E'`, `U ⊆ ψ.target`
open, and `Φ` a trivialization of `V` in its atlas. Suppose that `covT` reads as `d + Γ` at every
point of `U` in the differentials `dψ_{ψ⁻¹ y}`
(`CovariantDerivative.isConnectionFieldAt_mfderiv_iff`), and `cov` as
`d + A` in `Φ` at every point `y` of `U` with `ψ⁻¹ y` in the base set of `Φ`
(`CovariantDerivative.IsConnectionFieldAt`). Let `σ` be a
section of `V` whose reading `f y = Φ_{ψ⁻¹ y} (σ (ψ⁻¹ y))` on `U` is `Cʲ` at `z ∈ U`, with
`ψ⁻¹ z` in the base set of `Φ`, and let `j - 1 ≤ k`. Then

`Φ (∇ʲσ (dψ⁻¹_z u₁, …, dψ⁻¹_z u_j)) = ∇̂ʲ f (z) (u₁, …, u_j)`,

where `∇ʲσ` is Tau Ceti's iterated covariant derivative and `∇̂ʲ f` is
`SymplecticGeometry.iteratedConnectionFDeriv Γ A j f`. Unlike
`continuousLinearMapAt_iteratedCovariantDerivative_symm_apply`, no regularity of `Γ` and `A` is
assumed: it follows from that of the connections. Here `E` is finite-dimensional, and `k` is
finite or `∞`. -/
theorem iteratedCovariantDerivative_chart_symm_apply [T2Space M] [FiniteDimensional ℝ F]
    {k : ℕ∞ω} [ENat.LEInfty k] [ContMDiffVectorBundle (k + 1) F V I]
    [ContMDiffCovariantDerivative covT k] [ContMDiffCovariantDerivative cov k]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : k + 2 ≤ n) {U : Set E'} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ]
    {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'} {A : E' → E' →L[ℝ] F →L[ℝ] F}
    (hcovT : ∀ y ∈ U,
      IsConnectionFieldAt covT ψ U (fun y ↦ mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y)) Γ y)
    (hcov : ∀ y ∈ U, ψ.symm y ∈ Φ.baseSet →
      IsConnectionFieldAt cov ψ U (fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y)) A y)
    {σ : Π x : M, V x} {f : E' → F}
    (hf : ∀ y ∈ U, f y = Φ.continuousLinearMapAt ℝ (ψ.symm y) (σ (ψ.symm y)))
    {j : ℕ} (hjk : ((j - 1 : ℕ) : ℕ∞ω) ≤ k) {z : E'} (hz : z ∈ U) (hzΦ : ψ.symm z ∈ Φ.baseSet)
    (hfz : ContDiffAt ℝ j f z) (u : Fin j → E') :
    Φ.continuousLinearMapAt ℝ (ψ.symm z)
        (iteratedCovariantDerivative covT cov j σ (ψ.symm z)
          fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm z (u i)) =
      iteratedConnectionFDeriv Γ A j f z u := by
  have : ContMDiffVectorBundle 1 F V I := .of_le (le_add_self : (1 : ℕ∞ω) ≤ k + 1)
  have hk1 : k + 1 ≤ n := le_trans (by gcongr; exact one_le_two) hn
  have hW : U ∩ ψ.symm ⁻¹' Φ.baseSet ∈ 𝓝 z :=
    Filter.mem_of_superset
      ((hU.inter (ψ.isOpen_inter_preimage_symm Φ.open_baseSet)).mem_nhds ⟨hz, hUψ hz, hzΦ⟩)
      fun y hy ↦ ⟨hy.1, hy.2.2⟩
  exact continuousLinearMapAt_iteratedCovariantDerivative_symm_apply ψ (le_add_self.trans hn) hU
    hUψ Φ hcovT hcov hf hz hzΦ hfz
    (((contDiffOn_of_mfderiv_symm_apply_eq ψ hn hUψ hcovT).contDiffAt (hU.mem_nhds hz)).of_le hjk)
    (((contDiffOn_of_continuousLinearMapAt_symm_apply_eq ψ hk1 hU hUψ Φ hcov).contDiffAt
      hW).of_le hjk) u

/-! ### Reading in a family of fibre equivalences

A family `e y : V_{ψ⁻¹ y} ≃L F'` of fibre equivalences need not come from a trivialization in
the atlas of `V`, and `F'` need not be the fibre `F` of `V`. Over the base set of a trivialization
`Φ` in the atlas, it differs from `Φ` by the gauge `G y = e y ∘ Φ⁻¹_{ψ⁻¹ y} : F →L F'`. If
`cov` reads as `d + A` in `e`, then it reads in `Φ` as `d + A_Φ`, with
`A_Φ(y)(v) = G(y)⁻¹ ∘ (DG(y)(v) + A(y)(v) ∘ G(y))`, and
`SymplecticGeometry.iteratedConnectionFDeriv_clm_apply` carries the iterated derivatives for
`A_Φ` back to those for `A`.
-/

section FibreEquiv

open ContinuousLinearMap

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] in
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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] in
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

omit [ContMDiffVectorBundle 1 F V I] in
/-- **Iterated covariant derivatives read in a chart and a family of fibre equivalences.** Let
`covT` and `cov` be `C^k` connections on the tangent bundle of a smooth Hausdorff manifold `M`
and on a `C^(k+1)` bundle `V` with finite-dimensional fibre, `ψ` a partial diffeomorphism of
class `C^(k+2)` from `M` onto an open subset of `E'`, `U ⊆ ψ.target` open, and
`e y : V_{ψ⁻¹ y} ≃L F'` a family of continuous linear equivalences onto a normed space `F'`, not
necessarily coming from a trivialization. Suppose that `covT` reads as `d + Γ` at every point
of `U` in the differentials `dψ_{ψ⁻¹ y}`
(`CovariantDerivative.isConnectionFieldAt_mfderiv_iff`), and `cov` as
`d + A` in `e` at every point of `U` (`CovariantDerivative.IsConnectionFieldAt`). Let `Φ` be a
trivialization of `V` in its atlas, with fibre `F` and with `ψ⁻¹ z` in its base set, for some
`z ∈ U`, such that the gauge `G y = e y ∘ Φ⁻¹_{ψ⁻¹ y} : F →L F'` is `C^(max j 1)` on the points
`y ∈ U` with `ψ⁻¹ y` in the base set. Let `σ` be a section of `V` whose reading
`f y = e y (σ (ψ⁻¹ y))` on `U` is `Cʲ` at `z`, and let `j - 1 ≤ k`. Then

`e z (∇ʲσ (dψ⁻¹_z u₁, …, dψ⁻¹_z u_j)) = ∇̂ʲ f (z) (u₁, …, u_j)`,

where `∇ʲσ` is Tau Ceti's iterated covariant derivative and `∇̂ʲ f` is
`SymplecticGeometry.iteratedConnectionFDeriv Γ A j f`. Here `E` is finite-dimensional, and `k`
is finite or `∞`. -/
theorem continuousLinearEquiv_iteratedCovariantDerivative_chart_symm_apply [T2Space M]
    [FiniteDimensional ℝ F] {k : ℕ∞ω} [ENat.LEInfty k] [ContMDiffVectorBundle (k + 1) F V I]
    [ContMDiffCovariantDerivative covT k] [ContMDiffCovariantDerivative cov k]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' n) (hn : k + 2 ≤ n) {U : Set E'} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) (e : ∀ y : E', V (ψ.symm y) ≃L[ℝ] F')
    {Γ : E' → E' →L[ℝ] E' →L[ℝ] E'} {A : E' → E' →L[ℝ] F' →L[ℝ] F'}
    (hcovT : ∀ y ∈ U,
      IsConnectionFieldAt covT ψ U (fun y ↦ mfderiv I 𝓘(ℝ, E') ψ (ψ.symm y)) Γ y)
    (hcov : ∀ y ∈ U, IsConnectionFieldAt cov ψ U (fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F')) A y)
    {σ : Π x : M, V x} {f : E' → F'} (hf : ∀ y ∈ U, f y = e y (σ (ψ.symm y)))
    (Φ : Trivialization F (π F V)) [MemTrivializationAtlas Φ] {j : ℕ}
    (hG : ContDiffOn ℝ (max j 1 : ℕ)
      (fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y))
      (U ∩ ψ.symm ⁻¹' Φ.baseSet))
    (hjk : ((j - 1 : ℕ) : ℕ∞ω) ≤ k) {z : E'} (hz : z ∈ U) (hzΦ : ψ.symm z ∈ Φ.baseSet)
    (hfz : ContDiffAt ℝ j f z) (u : Fin j → E') :
    e z (iteratedCovariantDerivative covT cov j σ (ψ.symm z)
        fun i ↦ mfderiv 𝓘(ℝ, E') I ψ.symm z (u i)) =
      iteratedConnectionFDeriv Γ A j f z u := by
  set G : E' → F →L[ℝ] F' := fun y ↦ (e y : V (ψ.symm y) →L[ℝ] F') ∘L Φ.symmL ℝ (ψ.symm y)
  set W := U ∩ ψ.symm ⁻¹' Φ.baseSet
  have hWn : ∀ y ∈ W, W ∈ 𝓝 y := fun y hy ↦
    Filter.mem_of_superset
      ((hU.inter (ψ.isOpen_inter_preimage_symm Φ.open_baseSet)).mem_nhds ⟨hy.1, hUψ hy.1, hy.2⟩)
      fun y' hy' ↦ ⟨hy'.1, hy'.2.2⟩
  have hzW : z ∈ W := ⟨hz, hzΦ⟩
  have hGd : ∀ y ∈ W, DifferentiableAt ℝ G y := fun y hy ↦
    (hG.contDiffAt (hWn y hy)).differentiableAt (by simp)
  -- Over the base set of `Φ`, the gauge is an equivalence, with inverse `Φ ∘ (e y)⁻¹`.
  have hGy : ∀ y (hy : ψ.symm y ∈ Φ.baseSet),
      G y = ((Φ.continuousLinearEquivAt ℝ (ψ.symm y) hy).symm.trans (e y) : F →L[ℝ] F') :=
    fun y hy ↦ by
      simp only [G, ← Φ.symm_continuousLinearEquivAt_eq' hy, ContinuousLinearEquiv.comp_coe]
  set H : E' → F' →L[ℝ] F := fun y ↦ inverse (G y)
  have hHy : ∀ y, ψ.symm y ∈ Φ.baseSet →
      H y = Φ.continuousLinearMapAt ℝ (ψ.symm y) ∘L ((e y).symm : F' →L[ℝ] V (ψ.symm y)) :=
    fun y hy ↦ by simp only [H, G, inverse_equiv_comp, Φ.inverse_symmL hy]
  have hGH : ∀ y, ψ.symm y ∈ Φ.baseSet → ∀ w, G y (H y w) = w := fun y hy w ↦ by
    simp only [G, hHy y hy, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Φ.symmL_continuousLinearMapAt hy, ContinuousLinearEquiv.apply_symm_apply]
  -- The connection field of `cov` in `Φ`.
  set AΦ : E' → E' →L[ℝ] F →L[ℝ] F := fun y ↦
    (compL ℝ F F' F (H y)).comp (fderiv ℝ G y + ((compL ℝ F F' F').flip (G y)).comp (A y))
  have hcovΦ : ∀ y ∈ U, ψ.symm y ∈ Φ.baseSet →
      IsConnectionFieldAt cov ψ U (fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y)) AΦ y :=
    fun y hy hyΦ ↦ (hcov y hy).continuousLinearMapAt_of_continuousLinearEquiv
      (hU.mem_nhds hy) (hUψ hy) hyΦ (hGd y ⟨hy, hyΦ⟩)
  -- The reading of `σ` in `Φ`, and its relation with `f`.
  set fΦ : E' → F := fun y ↦ Φ.continuousLinearMapAt ℝ (ψ.symm y) (σ (ψ.symm y))
  have hfeq : f =ᶠ[𝓝 z] fun y ↦ G y (fΦ y) :=
    Filter.eventually_of_mem (hWn z hzW) fun y hy ↦ by
      simp only [hf y hy.1, G, fΦ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Φ.symmL_continuousLinearMapAt hy.2]
  have hH : ContDiffAt ℝ j H z := by
    have h := contDiffAt_map_inverse (n := j)
      ((Φ.continuousLinearEquivAt ℝ (ψ.symm z) hzΦ).symm.trans (e z))
    rw [← hGy z hzΦ] at h
    exact h.comp z ((hG.contDiffAt (hWn z hzW)).of_le (by exact_mod_cast le_max_left j 1))
  have hfΦz : ContDiffAt ℝ j fΦ z :=
    (hH.clm_apply hfz).congr_of_eventuallyEq <| Filter.eventually_of_mem (hWn z hzW)
      fun y hy ↦ by simp only [fΦ, hf y hy.1, hHy y hy.2, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  -- Read `∇ʲσ` in `Φ`, and move to `e` with the gauge `G`.
  have hchart := iteratedCovariantDerivative_chart_symm_apply ψ hn hU hUψ Φ hcovT hcovΦ
    (σ := σ) (f := fΦ) (fun _ _ ↦ rfl) hjk hz hzΦ hfΦz u
  have hk1 : k + 1 ≤ n := le_trans (by gcongr; exact one_le_two) hn
  have : ContMDiffVectorBundle 1 F V I := .of_le (le_add_self : (1 : ℕ∞ω) ≤ k + 1)
  have hΓ := ((contDiffOn_of_mfderiv_symm_apply_eq ψ hn hUψ hcovT).contDiffAt
    (hU.mem_nhds hz)).of_le hjk
  have hAΦ := ((contDiffOn_of_continuousLinearMapAt_symm_apply_eq ψ hk1 hU hUψ Φ
    hcovΦ).contDiffAt (hWn z hzW)).of_le hjk
  rw [(hfeq.iteratedConnectionFDeriv j).eq_of_nhds,
    iteratedConnectionFDeriv_clm_apply (A := AΦ)
      (Filter.eventually_of_mem (hWn z hzW) fun y hy v w ↦ by
        simp only [AΦ, ContinuousLinearMap.comp_apply, add_apply,
          compL_apply, ContinuousLinearMap.flip_apply, hGH y hy.2]
        abel)
      hfΦz (Filter.eventually_of_mem (hWn z hzW) hGd) hΓ hAΦ,
    compContinuousMultilinearMap_coe, Function.comp_apply, ← hchart]
  simp only [G, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Φ.symmL_continuousLinearMapAt hzΦ]

end FibreEquiv

end CovariantDerivative

end
