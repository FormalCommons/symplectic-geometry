/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Covariant derivatives along maps

Tau Ceti's `CovariantDerivative.alongMap` differentiates a section `V` of a bundle `B` along a
map `h : R → M`, that is, a family `V p : B (h p)`. Two such sections along maps `h` and `h'`
can describe the same map `R → TotalSpace F₀ B` although `h` and `h'` are not definitionally
equal, so that `V` and `V'` do not have the same type. This file shows that their derivatives
then agree too, as points of the total space.

It also shows that, over a normed space `P`, the covariant derivative `∇_v V (p)` along a map
`f : P → M` is smooth jointly in the point `p` and the direction `v`, with one derivative less
than `p ↦ (f p, V p)`. Tau Ceti's `CovariantDerivative.contMDiffAt_alongMap_apply_of_contMDiffAt`
treats a direction given by a fixed vector field. On `P × P`, the derivative of `V ∘ Prod.fst`
along `f ∘ Prod.fst` in the direction of the vector field `(p, v) ↦ (v, 0)` is `∇_v V (p)`, by
Tau Ceti's `CovariantDerivative.alongMap_comp`, and this reduces the joint statement to it.

The proof of `CovariantDerivative.contMDiffAt_alongMap_uncurry` adapts that of Tau Ceti's
`TauCeti.LinearBundleAction.contMDiffAt_apply_alongMap` (in
`TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/HaarAverage.lean`), which also pads
the direction with `0` on a product, and takes its step to eventual differentiability from
`CovariantDerivative.tendsto_family_apply`. The proof of
`CovariantDerivative.alongMap_eq_alongMap_comp_fst` adapts that of
`CovariantDerivative.apply_eq_alongMap_snd`, with `Prod.fst` in place of `Prod.snd`. Both are in
`TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/AlongMap/Continuity.lean`. The proof
of `CovariantDerivative.alongMap_comp_add_right` adapts that of Tau Ceti's
`CovariantDerivative.alongCurve_comp_add_const` (in
`TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/AlongCurve/Basic.lean`) from curves to
maps on a normed space.

## Main results

* `CovariantDerivative.totalSpaceMk_alongMap_congr`: if `p ↦ (h p, V p)` and `p ↦ (h' p, V' p)`
  are the same map into the total space, then so are `x ↦ (h x, D_v V)` and `x ↦ (h' x, D_v V')`
  for the derivatives along `h` and `h'` in each direction `v`.
* `CovariantDerivative.contMDiffAt_alongMap_uncurry`,
  `CovariantDerivative.contMDiffOn_alongMap_uncurry`: for a `C^n` connection and a section `V`
  along `f : P → M` with `p ↦ (f p, V p)` of class `C^(n + 1)`, the map
  `(p, v) ↦ (f p, ∇_v V (p))` from `P × P` to the total space is `C^n`.
* `CovariantDerivative.alongMap_comp_add_right`: over a real normed space, translating the map and
  the section translates their covariant derivative, with no regularity assumed.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module 𝕜 (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul 𝕜 (B x)]
  [FiberBundle F₀ B] [VectorBundle 𝕜 F₀ B] [ContMDiffVectorBundle 1 F₀ B I]
  (cov : CovariantDerivative I F₀ B)
  {ER HR R : Type*} [NormedAddCommGroup ER] [NormedSpace 𝕜 ER] [TopologicalSpace HR]
  {K : ModelWithCorners 𝕜 ER HR} [TopologicalSpace R] [ChartedSpace HR R]

/-- **Covariant derivatives along maps that agree in the total space.** Let `V` be a section of
`B` along `h : R → M` and `V'` one along `h' : R → M` such that `(h p, V p) = (h' p, V' p)` in
the total space for every `p`. Then for every tangent vector `v` at `x`, the derivatives of `V`
along `h` and of `V'` along `h'` in the direction `v` are the same point of the total space. -/
theorem totalSpaceMk_alongMap_congr {h h' : R → M} {V : Π p, B (h p)} {V' : Π p, B (h' p)}
    (hV : ∀ p, TotalSpace.mk' F₀ (h p) (V p) = TotalSpace.mk' F₀ (h' p) (V' p)) (x : R)
    (v : TangentSpace K x) :
    TotalSpace.mk' F₀ (h x) (cov.alongMap K h V x v) =
      TotalSpace.mk' F₀ (h' x) (cov.alongMap K h' V' x v) := by
  obtain rfl : h = h' := funext fun p ↦ congrArg TotalSpace.proj (hV p)
  obtain rfl : V = V' := funext fun p ↦ eq_of_heq (TotalSpace.mk.inj (hV p)).2
  rfl

/-- The covariant derivative of `V` along `f : P → M` at `p` in the direction `v` is the
derivative of `V ∘ Prod.fst` along `f ∘ Prod.fst : P × P → M` at `(p, w)` in the direction
`(v, 0)`, for every `w`, where `q ↦ (f q, V q)` is differentiable at `p`. -/
theorem alongMap_eq_alongMap_comp_fst {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {f : P → M} {V : Π p, B (f p)} {p : P}
    (hV : MDifferentiableAt 𝓘(𝕜, P) (I.prod 𝓘(𝕜, F₀))
      (fun q ↦ TotalSpace.mk' F₀ (f q) (V q)) p) (v w : P) :
    cov.alongMap 𝓘(𝕜, P) f V p v =
      cov.alongMap 𝓘(𝕜, P × P) (f ∘ Prod.fst) (fun q ↦ V q.1) (p, w) (v, 0) := by
  have hf : MDifferentiableAt 𝓘(𝕜, P) I f p :=
    (Bundle.mdifferentiableAt_proj (IB := I) (F := F₀) B).comp p hV
  have hfst : MDifferentiableAt 𝓘(𝕜, P × P) 𝓘(𝕜, P) Prod.fst (p, w) :=
    mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst
  have hVc := (TauCeti.Manifold.mdifferentiableAt_sectionCoord_iff f V hf
    (mem_baseSet_trivializationAt F₀ B (f p))).2 hV
  rw [cov.alongMap_comp f V (g := Prod.fst) hfst hf hVc]
  -- The derivative of `Prod.fst` sends `(v, 0)` to `v`, up to the identifications of the
  -- tangent spaces of `P` and `P × P` with the spaces themselves, which are the identity
  -- (`NormedSpace.fromTangentSpace_apply`); `rw` cannot use those, since `v : P` would have to
  -- be read as a tangent vector in the motive.
  exact congrArg (cov.alongMap 𝓘(𝕜, P) f V p)
    ((hasFDerivAt_fst (𝕜 := 𝕜) (p := (p, w))).mfderiv_apply ((v, 0) : P × P)).symm

end General

section Translation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul ℝ (B x)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B] [ContMDiffVectorBundle 1 F₀ B I]
  (cov : CovariantDerivative I F₀ B)

/-- **Translating the covariant derivative along a map.** Over a real normed space `P`, the
covariant derivative of the translated section `y ↦ V (y + c)` along the translated map
`y ↦ f (y + c)` at `x` is that of `V` along `f` at `x + c`. No regularity is needed. -/
theorem alongMap_comp_add_right {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → M) (V : Π p, B (f p)) (c x : P) :
    cov.alongMap 𝓘(ℝ, P) (fun y ↦ f (y + c)) (fun y ↦ V (y + c)) x =
      cov.alongMap 𝓘(ℝ, P) f V (x + c) := by
  have hcoord : TauCeti.Manifold.sectionCoord ℝ (F := F₀) (fun y ↦ f (y + c))
      (fun y ↦ V (y + c)) (f (x + c)) =
      fun y ↦ TauCeti.Manifold.sectionCoord ℝ (F := F₀) f V (f (x + c)) (y + c) := by
    simpa only [Function.comp_def] using
      TauCeti.Manifold.sectionCoord_comp (F := F₀) f V (fun y ↦ y + c) (f (x + c))
  ext v
  refine (alongMap_apply (cov := cov) (J := 𝓘(ℝ, P)) (f := fun y ↦ f (y + c))
    (V := fun y ↦ V (y + c)) x v).trans ((?_ : _ = _).trans
      (alongMap_apply (cov := cov) (J := 𝓘(ℝ, P)) (f := f) (V := V) (x + c) v).symm)
  rw [hcoord]
  simp only [mvfderiv, TauCeti.mfderiv_comp_add_right]
  -- The vector `v` is typed as a tangent vector at `x` on the left and at `x + c` on the right;
  -- both tangent spaces are `P`.
  rfl

end Translation

section Joint

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul ℝ (B x)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B] {n : ℕ∞ω}
  [ContMDiffVectorBundle 1 F₀ B I] [ContMDiffVectorBundle (n + 1) F₀ B I]
  (cov : CovariantDerivative I F₀ B) [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → M} {V : Π p, B (f p)}

/-- **Joint regularity of covariant differentiation along a map.** For a `C^n` connection on a
`C^(n + 1)` bundle `B` and a section `V` of `B` along `f : P → M` such that `q ↦ (f q, V q)` is
`C^(n + 1)` at `p`, the map `(q, v) ↦ (f q, ∇_v V (q))` from `P × P` to the total space is `C^n`
at `(p, v)` for every direction `v`. -/
theorem contMDiffAt_alongMap_uncurry {p : P}
    (hV : ContMDiffAt 𝓘(ℝ, P) (I.prod 𝓘(ℝ, F₀)) (n + 1)
      (fun q ↦ TotalSpace.mk' F₀ (f q) (V q)) p) (v : P) :
    ContMDiffAt 𝓘(ℝ, P × P) (I.prod 𝓘(ℝ, F₀)) n
      (fun q : P × P ↦ TotalSpace.mk' F₀ (f q.1) (cov.alongMap 𝓘(ℝ, P) f V q.1 q.2)) (p, v) := by
  have hV₁ : ∀ᶠ q : P × P in 𝓝 (p, v), MDifferentiableAt 𝓘(ℝ, P) (I.prod 𝓘(ℝ, F₀))
      (fun q ↦ TotalSpace.mk' F₀ (f q) (V q)) q.1 :=
    continuousAt_fst.eventually
      (((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hV.of_le le_add_self)).mono
        fun q hq ↦ hq.mdifferentiableAt one_ne_zero)
  have hVfst : ContMDiffAt 𝓘(ℝ, P × P) (I.prod 𝓘(ℝ, F₀)) (n + 1)
      (fun q : P × P ↦ TotalSpace.mk' F₀ ((f ∘ Prod.fst) q) (V q.1)) (p, v) :=
    hV.comp (p, v) (contMDiffAt_iff_contDiffAt.2 contDiffAt_fst)
  let X : Π q : P × P, TangentSpace 𝓘(ℝ, P × P) q := fun q ↦ (q.2, 0)
  have hX : ContMDiffAt 𝓘(ℝ, P × P) 𝓘(ℝ, P × P).tangent n
      (fun q ↦ (⟨q, X q⟩ : TangentBundle 𝓘(ℝ, P × P) (P × P))) (p, v) :=
    contMDiffAt_tangentBundle_mk_modelSpace contMDiffAt_id
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_snd.prodMk contDiffAt_const) :
        ContMDiffAt 𝓘(ℝ, P × P) 𝓘(ℝ, P × P) n (fun q : P × P ↦ ((q.2, 0) : P × P)) (p, v))
  refine (cov.contMDiffAt_alongMap_apply_of_contMDiffAt
    ((Bundle.contMDiffAt_proj (IB := I) (F := F₀) B).comp (p, v) hVfst) hVfst
      hX).congr_of_eventuallyEq ?_
  filter_upwards [hV₁] with q hq
  rw [cov.alongMap_eq_alongMap_comp_fst hq q.2 q.2]
  -- The two sides differ only by `X q = (q.2, 0)` and `(f ∘ Prod.fst) q = f q.1`.
  rfl

/-- **Joint regularity of covariant differentiation along a map on an open set.** For a `C^n`
connection on a `C^(n + 1)` bundle `B`, an open set `O ⊆ P` and a section `V` of `B` along
`f : P → M` such that `p ↦ (f p, V p)` is `C^(n + 1)` on `O`, the map `(p, v) ↦ (f p, ∇_v V (p))`
from `P × P` to the total space is `C^n` on `O ×ˢ univ`. -/
theorem contMDiffOn_alongMap_uncurry {O : Set P} (hO : IsOpen O)
    (hV : ContMDiffOn 𝓘(ℝ, P) (I.prod 𝓘(ℝ, F₀)) (n + 1)
      (fun p ↦ TotalSpace.mk' F₀ (f p) (V p)) O) :
    ContMDiffOn 𝓘(ℝ, P × P) (I.prod 𝓘(ℝ, F₀)) n
      (fun q : P × P ↦ TotalSpace.mk' F₀ (f q.1) (cov.alongMap 𝓘(ℝ, P) f V q.1 q.2))
      (O ×ˢ Set.univ) := fun q hq ↦
  (cov.contMDiffAt_alongMap_uncurry (hV.contMDiffAt (hO.mem_nhds hq.1)) q.2).contMDiffWithinAt

end Joint

end CovariantDerivative

end
