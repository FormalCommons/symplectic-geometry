/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.RealChernClass
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Topology.VectorBundle.Pullback
import SymplecticGeometry.Data.Bundle

/-!
# The real first Chern class of a Hermitian line bundle

Let `V` be a smooth complex line bundle over a finite-dimensional, boundaryless, Hausdorff,
σ-compact manifold `B`. A smooth `i`-invariant metric `g` on `V` makes it a Hermitian line bundle,
whose unitary frames form the smooth principal `Circle`-bundle
`SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber`; it has a real first Chern class
`SymplecticGeometry.realFirstChernClass`, which this file names
`Bundle.ContMDiffRiemannianMetric.realFirstChernClass g hI`. It shows that this class does not
depend on `g` (`Bundle.ContMDiffRiemannianMetric.realFirstChernClass_eq_of_metric`), and that it
is natural under pull-back along a smooth map `f : B' → B`: for any smooth Hermitian metric on
Tau Ceti's pull-back bundle `f *ᵖ V`, the class of its unitary frame bundle is the pull-back
along `f` of that of `V` (`Bundle.ContMDiffRiemannianMetric.realFirstChernClass_pullback`).

They rest on `SymplecticGeometry.Bundle.realFirstChernClass_eq_map_of_equivariant`. Given a
smooth map `σ` from a principal `Circle`-bundle `Q` over `B'` to the nonzero vectors of `V`,
covering `f` and commuting with the action of `Circle`, the map
`SymplecticGeometry.Bundle.normalizedFrameMap f σ`, sending `q` to the `g`-unitary frame
`normalizedFrame (σ q)` whose unit vector is `σ q / ‖σ q‖_g`, is a smooth map of circle bundles
(`SymplecticGeometry.Bundle.contMDiff_normalizedFrameMap`) over `f`
(`SymplecticGeometry.Bundle.proj_comp_normalizedFrameMap`) that commutes with the
action (`SymplecticGeometry.Bundle.normalizedFrameMap_op_smul`, with weight one). So the
naturality of the real first Chern class, `SymplecticGeometry.realFirstChernClass_map`, applies.
It is applied once, in
`Bundle.ContMDiffRiemannianMetric.realFirstChernClass_eq_map_of_equiv`: for a Hermitian line
bundle `(V', g')` over `B'` and smooth `ℂ`-linear isomorphisms `e x : V' x ≃ V (f x)`, `σ` sends a
`g'`-unitary frame `φ` over `x` to `e x (φ 1)`. The independence of the metric and the invariance
under isomorphisms are the case `f = id`, and the pull-back is the case where `e` is the identity
of `(f *ᵖ V) y = V (f y)`, smooth by Tau Ceti's `Bundle.Pullback.contMDiff_lift`, so no comparison
of the metric on `f *ᵖ V` with that of `V` is needed.

## Main results

* `Bundle.ContMDiffRiemannianMetric.realFirstChernClass`: the real first Chern class of the
  unitary frame bundle of a smooth Hermitian metric on a complex line bundle.
* `SymplecticGeometry.Bundle.realFirstChernClass_eq_map_of_equivariant`: the real first Chern class
  of a principal `Circle`-bundle with an equivariant smooth map to the nonzero vectors of `V` over
  `f` is the pull-back along `f` of that of the unitary frame bundle of `V`.
* `Bundle.ContMDiffRiemannianMetric.IsConnectionCurvature`,
  `Bundle.ContMDiffRiemannianMetric.isConnectionCurvature_iff`: a two-form is the curvature of a
  connection form on the unitary frame bundle, which for a closed form `σ` holds exactly when
  `-(2π)⁻¹ [σ]` is the real first Chern class. Such a form is closed
  (`Bundle.ContMDiffRiemannianMetric.IsConnectionCurvature.mem_closedForms`), and it is the
  curvature of a connection form on the unitary frame bundle with the instances of
  `SymplecticGeometry.Bundle.ContMDiffHermitianMetric`
  (`Bundle.ContMDiffRiemannianMetric.IsConnectionCurvature.exists_isCircleConnectionForm`).
* `Bundle.ContMDiffRiemannianMetric.realFirstChernClass_eq_map_of_equiv`: for smooth `ℂ`-linear
  isomorphisms `V' x ≃ V (f x)` of smooth Hermitian line bundles over a smooth map `f`, the real
  first Chern class of `V'` is the pull-back along `f` of that of `V`.
* `Bundle.ContMDiffRiemannianMetric.realFirstChernClass_eq_of_metric`: the real first Chern
  classes of the unitary frame bundles of two smooth Hermitian metrics on a complex line bundle
  are equal.
* `Bundle.ContMDiffRiemannianMetric.realFirstChernClass_congr`: a smooth `ℂ`-linear isomorphism
  of smooth Hermitian line bundles, whose models may differ, preserves the real first Chern class.
* `Bundle.ContMDiffRiemannianMetric.realFirstChernClass_pullback`: the real first Chern class
  of the unitary frame bundle of a Hermitian metric on `f *ᵖ V` is the pull-back along `f` of that
  of `V`, whatever the metrics.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7
  (Chern classes of Hermitian line bundles, computed with a metric).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections).
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff

namespace SymplecticGeometry.Bundle

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [IB.Boundaryless] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [Fact (finrank ℂ F = 1)]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

attribute [local instance] finrank_real_complex_fact'

open scoped VectorBundle.ComplexToReal Module.ComplexToReal

variable [ContMDiffVectorBundle ∞ F V IB]

variable (g : ContMDiffRiemannianMetric IB ∞ F V)
  (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

open scoped ContMDiffHermitianMetric in
/-- The real first Chern class of a smooth Hermitian line bundle: for a smooth metric `g` on a
smooth complex line bundle `V` that is invariant under multiplication by `i`, the real first Chern
class `SymplecticGeometry.realFirstChernClass` of the smooth principal `Circle`-bundle of
`g`-unitary frames of `V`. It does not depend on `g`
(`Bundle.ContMDiffRiemannianMetric.realFirstChernClass_eq_of_metric`). -/
def _root_.Bundle.ContMDiffRiemannianMetric.realFirstChernClass : deRhamCohomology IB B 2 :=
  letI : ContMDiffHermitianMetric IB ∞ F V := ⟨g, hI⟩
  SymplecticGeometry.realFirstChernClass IB (Fiber ℂ F V ℂ)

theorem _root_.Bundle.ContMDiffRiemannianMetric.realFirstChernClass_def :
    g.realFirstChernClass hI =
      letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
      letI : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
      letI : IsContinuousRiemannianBundle F V :=
        instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      haveI : ContMDiffFiberBundle ∞ Circle (Fiber ℂ F V ℂ) IB (𝓡 1) :=
        contMDiffFiberBundle_circleFiber
      SymplecticGeometry.realFirstChernClass IB (Fiber ℂ F V ℂ) :=
  (rfl)

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] in
open scoped ContMDiffHermitianMetric in
/-- A two-form `σ` on `B` is the curvature of a unitary connection on the Hermitian line bundle
`(V, g)`: it is the curvature of a connection form on the principal `Circle`-bundle of
`g`-unitary frames of `V` (`SymplecticGeometry.IsCircleConnectionCurvature`). -/
def _root_.Bundle.ContMDiffRiemannianMetric.IsConnectionCurvature (σ : SmoothForm IB B ℝ 2) :
    Prop :=
  letI : ContMDiffHermitianMetric IB ∞ F V := ⟨g, hI⟩
  IsCircleConnectionCurvature (Fiber ℂ F V ℂ) σ

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] in
theorem _root_.Bundle.ContMDiffRiemannianMetric.isConnectionCurvature_def
    (σ : SmoothForm IB B ℝ 2) :
    g.IsConnectionCurvature hI σ ↔
      letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
      letI : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
      letI : IsContinuousRiemannianBundle F V :=
        instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      haveI : ContMDiffFiberBundle ∞ Circle (Fiber ℂ F V ℂ) IB (𝓡 1) :=
        contMDiffFiberBundle_circleFiber
      IsCircleConnectionCurvature (Fiber ℂ F V ℂ) σ :=
  Iff.rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] in
open scoped ContMDiffHermitianMetric in
/-- If `σ` is the curvature of a unitary connection on `(V, g)`, then some connection form `α` on
the principal `Circle`-bundle of `g`-unitary frames of `V`, with the instances of the class
`SymplecticGeometry.Bundle.ContMDiffHermitianMetric` for `(g, hI)`, has curvature `σ`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.IsConnectionCurvature.exists_isCircleConnectionForm
    {σ : SmoothForm IB B ℝ 2} (h : g.IsConnectionCurvature hI σ) :
    letI : ContMDiffHermitianMetric IB ∞ F V := ⟨g, hI⟩
    ∃ (α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)) ℝ 1)
      (hα : IsCircleConnectionForm α), hα.curvature = σ := by
  let : ContMDiffHermitianMetric IB ∞ F V := ⟨g, hI⟩
  exact (isCircleConnectionCurvature_def _ σ).1 ((g.isConnectionCurvature_def hI σ).1 h)

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] in
open scoped ContMDiffHermitianMetric in
/-- A two-form that is the curvature of a unitary connection on `(V, g)` is closed. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.IsConnectionCurvature.mem_closedForms
    {σ : SmoothForm IB B ℝ 2} (h : g.IsConnectionCurvature hI σ) : σ ∈ closedForms IB B 2 := by
  let : ContMDiffHermitianMetric IB ∞ F V := ⟨g, hI⟩
  exact ((g.isConnectionCurvature_def hI σ).1 h).mem_closedForms

open scoped ContMDiffHermitianMetric in
/-- A closed two-form `σ` on `B` is the curvature of a unitary connection on `(V, g)` exactly
when `-(2π)⁻¹ [σ]` is the real first Chern class of `(V, g)`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.isConnectionCurvature_iff
    {σ : SmoothForm IB B ℝ 2} (hσ : σ ∈ closedForms IB B 2) :
    g.IsConnectionCurvature hI σ ↔
      -(2 * Real.pi)⁻¹ • deRhamCohomology.mk IB 2 ⟨σ, hσ⟩ = g.realFirstChernClass hI := by
  rw [ContMDiffRiemannianMetric.isConnectionCurvature_def,
    ContMDiffRiemannianMetric.realFirstChernClass_def]
  let : ContMDiffHermitianMetric IB ∞ F V := ⟨g, hI⟩
  exact isCircleConnectionCurvature_iff hσ

section Map

variable {EB' HB' B' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners ℝ EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  [IsManifold IB' ∞ B'] [IB'.Boundaryless] [FiniteDimensional ℝ EB'] [T2Space B']
  [SigmaCompactSpace B']

open scoped ContMDiffHermitianMetric in
/-- Let `Q` be a smooth principal `Circle`-bundle over `B'`, let `f : B' → B` be smooth, and let
`σ` be a smooth map from the total space of `Q` to the nonzero vectors of a smooth complex line
bundle `V` over `B`, sending the fibre over `x` to `V (f x)` and commuting with the actions of
`Circle`. Then the real first Chern class of `Q` is the pull-back along `f` of that of the unitary
frame bundle of any smooth Hermitian metric `g` on `V`. -/
theorem realFirstChernClass_eq_map_of_equivariant {Q : B' → Type*}
    [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)] [FiberBundle Circle Q]
    [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
    [ContMDiffFiberBundle ∞ Circle Q IB' (𝓡 1)] {f : B' → B} (hf : ContMDiff IB' IB ∞ f)
    (σ : ∀ x, Q x → V (f x))
    (hσ : ContMDiff (IB'.prod (𝓡 1)) (IB.prod 𝓘(ℝ, F)) ∞ fun q : ManifoldTotalSpace Circle Q ↦
      (⟨f ((ManifoldTotalSpace.homeomorph _ _).symm q).proj,
        σ _ ((ManifoldTotalSpace.homeomorph _ _).symm q).snd⟩ : TotalSpace F V))
    (hσ₀ : ∀ x q, σ x q ≠ 0) (hσz : ∀ (z : Circle) x (q : Q x), σ x (op z • q) = (z : ℂ) • σ x q) :
    realFirstChernClass IB' Q = deRhamCohomology.map f hf 2 (g.realFirstChernClass hI) := by
  rw [ContMDiffRiemannianMetric.realFirstChernClass_def]
  let : ContMDiffHermitianMetric IB ∞ F V := ⟨g, hI⟩
  exact realFirstChernClass_map hf (contMDiff_normalizedFrameMap hσ hσ₀)
    (normalizedFrameMap_op_smul (fun z ↦ z) hσ₀ hσz)
    (by
      rw [ManifoldTotalSpace.coe_projContMDiffMap, ManifoldTotalSpace.coe_projContMDiffMap]
      exact proj_comp_normalizedFrameMap f σ)

open scoped ContMDiffHermitianMetric in
/-- **A complex-linear isomorphism of Hermitian line bundles over a smooth map pulls back the real
first Chern class.** Let `f : B' → B` be smooth, and let `g` and `g'` be smooth `i`-invariant
metrics on smooth complex line bundles `V` over `B` and `V'` over `B'`, whose models `F` and `F'`
may differ. If `ℂ`-linear isomorphisms `e x : V' x ≃ V (f x)` are smooth on total spaces, then
the real first Chern class of the unitary frame bundle of `(V', g')` is the pull-back along `f`
of that of `(V, g)`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.realFirstChernClass_eq_map_of_equiv
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
    [IsScalarTower ℝ ℂ F'] [Fact (finrank ℂ F' = 1)]
    {V' : B' → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)]
    [∀ x, IsScalarTower ℝ ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
    [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]
    [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
    [ContMDiffVectorBundle ∞ F' V' IB']
    (g' : ContMDiffRiemannianMetric IB' ∞ F' V')
    (hI' : ∀ x (v w : V' x), g'.inner x (Complex.I • v) (Complex.I • w) = g'.inner x v w)
    {f : B' → B} (hf : ContMDiff IB' IB ∞ f) (e : ∀ x, V' x ≃L[ℂ] V (f x))
    (he : ContMDiff (IB'.prod 𝓘(ℝ, F')) (IB.prod 𝓘(ℝ, F)) ∞
      fun p : TotalSpace F' V' ↦ TotalSpace.mk' F (f p.proj) (e p.proj p.snd)) :
    g'.realFirstChernClass hI' = deRhamCohomology.map f hf 2 (g.realFirstChernClass hI) := by
  rw [ContMDiffRiemannianMetric.realFirstChernClass_def g' hI']
  let : ContMDiffHermitianMetric IB' ∞ F' V' := ⟨g', hI'⟩
  -- A unitary frame `φ` of `V'` goes to the image under `e` of its unit vector `φ 1`.
  refine realFirstChernClass_eq_map_of_equivariant g hI hf (Q := Fiber ℂ F' V' ℂ)
    (fun x φ ↦ e x (φ.frame 1)) (he.comp contMDiff_circleFiber_frame_one)
    (fun _ φ ↦ (e _).map_ne_zero_iff.2 (φ.frame.map_ne_zero_iff.2 one_ne_zero)) fun z _ φ ↦ ?_
  rw [Fiber.frame_one_op_circle_smul, _root_.map_smul]

/-- **The real first Chern class of a Hermitian line bundle is natural under pull-back.** Let `g`
be a smooth `i`-invariant metric on a smooth complex line bundle `V` over `B`, let `f : B' → B` be
smooth, and let `g''` be any smooth `i`-invariant metric on the pull-back bundle `f *ᵖ V`. Then
the real first Chern class of the principal `Circle`-bundle of `g''`-unitary frames of `f *ᵖ V`
is the pull-back along `f` of that of the bundle of `g`-unitary frames of `V`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.realFirstChernClass_pullback
    {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K) (hf : ContMDiff IB' IB ∞ f)
    (g'' : ContMDiffRiemannianMetric IB' ∞ F ((f : B' → B) *ᵖ V))
    (hI'' : ∀ x (v w : ((f : B' → B) *ᵖ V) x),
      g''.inner x (Complex.I • v) (Complex.I • w) = g''.inner x v w) :
    haveI := _root_.Bundle.Pullback.contMDiffVectorBundle (F := F) (E := V) hf
    g''.realFirstChernClass hI'' = deRhamCohomology.map f hf 2 (g.realFirstChernClass hI) := by
  have := _root_.Bundle.Pullback.contMDiffVectorBundle (F := F) (E := V) hf
  -- The fibre of `f *ᵖ V` over `y` is `V (f y)` by definition, and `Pullback.lift f` is
  -- `⟨x, v⟩ ↦ ⟨f x, v⟩`, so it is the map on total spaces of the identities; `refl_apply` cannot
  -- be used to rewrite this, since its type mentions `V (f y)` and not `(f *ᵖ V) y`.
  exact g.realFirstChernClass_eq_map_of_equiv hI g'' hI'' hf
    (fun y ↦ ContinuousLinearEquiv.refl ℂ (V (f y)))
    (_root_.Bundle.Pullback.contMDiff_lift f hf)

end Map

/-- Let `Q` be a smooth principal `Circle`-bundle over `B` with a smooth map `σ` from its total
space to the nonzero vectors of a smooth complex line bundle `V`, over the identity of `B`, that
commutes with the actions of `Circle`. Then the real first Chern class of `Q` is that of the
unitary frame bundle of any smooth Hermitian metric `g` on `V`. -/
theorem realFirstChernClass_eq_of_equivariant {Q : B → Type*}
    [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)] [FiberBundle Circle Q]
    [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
    [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] (σ : ∀ x, Q x → V x)
    (hσ : ContMDiff (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, F)) ∞ fun q : ManifoldTotalSpace Circle Q ↦
      (⟨((ManifoldTotalSpace.homeomorph _ _).symm q).proj,
        σ _ ((ManifoldTotalSpace.homeomorph _ _).symm q).snd⟩ : TotalSpace F V))
    (hσ₀ : ∀ x q, σ x q ≠ 0) (hσz : ∀ (z : Circle) x (q : Q x), σ x (op z • q) = (z : ℂ) • σ x q) :
    realFirstChernClass IB Q = g.realFirstChernClass hI := by
  rw [realFirstChernClass_eq_map_of_equivariant g hI contMDiff_id σ hσ hσ₀ hσz,
    deRhamCohomology.map_id, LinearMap.id_apply]

/-- **A complex-linear isomorphism of Hermitian line bundles preserves the real first Chern
class.** Let `g` and `g'` be smooth `i`-invariant metrics on smooth complex line bundles `V` and
`V'` over `B`, whose models `F` and `F'` may differ. If `ℂ`-linear isomorphisms
`e x : V x ≃ V' x` are smooth on total spaces, then the real first Chern classes of the unitary
frame bundles of `(V, g)` and of `(V', g')` are equal. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.realFirstChernClass_congr
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
    [IsScalarTower ℝ ℂ F'] [Fact (finrank ℂ F' = 1)]
    {V' : B → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)]
    [∀ x, IsScalarTower ℝ ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
    [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]
    [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
    [ContMDiffVectorBundle ∞ F' V' IB]
    (g' : ContMDiffRiemannianMetric IB ∞ F' V')
    (hI' : ∀ x (v w : V' x), g'.inner x (Complex.I • v) (Complex.I • w) = g'.inner x v w)
    (e : ∀ x, V x ≃L[ℂ] V' x)
    (he : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F')) ∞
      fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (e p.proj p.snd)) :
    g.realFirstChernClass hI = g'.realFirstChernClass hI' := by
  rw [g'.realFirstChernClass_eq_map_of_equiv hI' g hI contMDiff_id e he,
    deRhamCohomology.map_id, LinearMap.id_apply]

/-- **The real first Chern class of a Hermitian line bundle does not depend on the metric.** For
two smooth `i`-invariant metrics `g` and `g'` on a smooth complex line bundle `V`, the real first
Chern classes of the smooth principal `Circle`-bundles of `g`-unitary and of `g'`-unitary frames
of `V` are equal. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.realFirstChernClass_eq_of_metric
    (g' : ContMDiffRiemannianMetric IB ∞ F V)
    (hI' : ∀ x (v w : V x), g'.inner x (Complex.I • v) (Complex.I • w) = g'.inner x v w) :
    g.realFirstChernClass hI = g'.realFirstChernClass hI' :=
  g.realFirstChernClass_congr hI g' hI' (fun x ↦ ContinuousLinearEquiv.refl ℂ (V x))
    (contMDiff_id.congr fun p ↦ by simp)

end SymplecticGeometry.Bundle
