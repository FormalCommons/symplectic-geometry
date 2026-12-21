/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
import SymplecticGeometry.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# One-forms: proportionality and values on smooth vector fields

If the kernel of a one-form `α` at `x` lies in that of `β`, and `α_x(v) = 1`, then
`β_x = β_x(v) α_x` (`TauCeti.RoughForm.apply_eq_smul_of_ker_le`). This holds for rough forms,
with no smoothness asked. It is derived from Tau Ceti's
`Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker`, applied to the linear maps `α_x` and `β_x`
and the vectors `v` and `w`. It gives `α_x(v) β_x(w) = β_x(v) α_x(w)`, which for `α_x(v) = 1`
is the claim evaluated at `w`.

At a point `z` of the target of the preferred chart `φ = extChartAt 𝓘(ℝ, E) x`, the value of a
one-form `w` on a vector field `V` at `φ.symm z` is the sum, over a basis `b` of `E`, of the
coordinates in `b` of `V` read in the chart at `z`, times the readings of `w` in the chart on the
vectors `b j`, `TauCeti.RoughForm.coordFrameReading b x w z j`
(`TauCeti.RoughForm.apply_extChartAt_symm_eq_sum`). It combines Tau Ceti's
`TauCeti.RoughForm.apply_eq_inChartAt_mvfderiv`, which reads `w` in the chart, with
`VectorField.mpullback_extChartAt_symm_apply_eq_mvfderiv`, which reads `V` there, and expands the
coordinate field of `V` in `b`.

Let `α` be a smooth one-form with values in a real normed space `F`, and `x ↦ (b x, V x)` a
`C^n` map from a manifold into the tangent bundle, for some `n ≤ ∞`. Then `x ↦ α_{b x}(V x)`
is a `C^n` `F`-valued function (`TauCeti.SmoothForm.contMDiff_apply_fin_one`, and
`TauCeti.SmoothForm.contMDiffAt_apply_fin_one` at a point). It extends Tau Ceti's
`TauCeti.SmoothForm.contMDiffAt_apply_vectorField`, for real forms on vector fields, to any `F`
and any base map `b`. Through Tau Ceti's `TauCeti.SmoothForm.degreeOneEquiv`, `α` is a smooth
section of the bundle of continuous linear maps from the tangent bundle to `F`; pulled back along
`b`, it is applied to `V` by `ContMDiffAt.clm_bundle_apply`. This is the degree-one analogue of
Tau Ceti's `TauCeti.SmoothBundleForm.contMDiffAt_eval₂`. Two cases follow:

* `TauCeti.SmoothForm.contMDiff_apply_contMDiffSection`: `α` on a smooth vector field.
* `TauCeti.SmoothForm.contMDiff_apply_prodMk_zero_prodMk`: on a product `M × N` whose second
  factor is modelled on `E'`, and for a fixed `y : N`, the map `(q, v) ↦ α_{(q, y)} (0, v)` on
  `M × E'`. The vectors `(0, v)` at `(q, y)` pair the zero section of `M` with the inclusion of
  the tangent space at `y` (`Bundle.contMDiff_totalSpaceMk_comp` for the identity), through
  Mathlib's `contMDiff_equivTangentBundleProd_symm`.

For a family of functions `f : N → M → F` that is jointly `C^(n+1)` within `S × M`, for a set `S`
of parameters, the differentials `(p, x) ↦ d(f p)_x` are jointly `C^n` within `S × M`
(`ContMDiffWithinAt.contMDiffWithinAt_totalSpaceMk_mvfderiv_uncurry`). The proof adapts that of
Tau Ceti's `ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv_uncurry`, the version at a point, with
Mathlib's `ContMDiffWithinAt.mfderivWithin` in place of `ContMDiffAt.mfderiv`; since only the point
of `M` is differentiated, `S` need not be open.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Chapter 11.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.RoughForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- If the kernel of the one-form `α` at `x` lies in that of `β`, then `β` is proportional to `α`
at `x`: if `α_x(v) = 1`, then `β_x = β_x(v) α_x`. -/
theorem apply_eq_smul_of_ker_le {α β : RoughForm I M ℝ 1} {x : M} {v : TangentSpace I x}
    (hker : α.ker x ≤ β.ker x) (hv : α x ![v] = 1) : β x = β x ![v] • α x := by
  rw [ker_eq_ker_eval, ker_eq_ker_eval] at hker
  ext w
  simpa [hv] using Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker hker v w

section Chart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type*} [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]

/-- At a point `z` of the target of the preferred chart `φ` at `x`, the value of an `F`-valued
one-form `w` on a vector field `V` at `φ.symm z` is the sum, over a basis `b` of `E`, of the
coordinates in `b` of the field `V` read in the chart at `z`, times the reading of `w` in the
chart at `x`, at `z`, on `b j`. -/
theorem apply_extChartAt_symm_eq_sum (w : RoughForm 𝓘(ℝ, E) N F 1)
    (V : (y : N) → TangentSpace 𝓘(ℝ, E) y) {x : N} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    w ((extChartAt 𝓘(ℝ, E) x).symm z) ![V ((extChartAt 𝓘(ℝ, E) x).symm z)] =
      ∑ j, b.repr (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm V z) j •
        coordFrameReading b x w z j := by
  set ℓ := (ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)).symm (w.inChartAt x z)
  have hW (v : E) : (w.inChartAt x z fun _ ↦ v) = ℓ v :=
    (ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply ..).symm
  rw [← extChartAt_model_symm_eq_chartAt_symm (𝕜 := ℝ),
    VectorField.mpullback_extChartAt_symm_apply_eq_mvfderiv V hz,
    apply_eq_inChartAt_mvfderiv w ((extChartAt 𝓘(ℝ, E) x).map_target hz),
    (extChartAt 𝓘(ℝ, E) x).right_inv hz]
  simp only [coordFrameReading_apply, Matrix.vec_single_eq_const, hW]
  generalize mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) ((extChartAt 𝓘(ℝ, E) x).symm z)
    (V ((extChartAt 𝓘(ℝ, E) x).symm z)) = u
  conv_lhs => rw [← b.sum_repr u]
  rw [map_sum]
  simp only [map_smul]

end Chart

end TauCeti.RoughForm

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Eval

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]

/-- Let `α` be a smooth `F`-valued one-form on `M`, and `x ↦ (b x, V x)` a map into the tangent
bundle of `M` that is `C^n` at `x₀`, for some `n ≤ ∞`. Then `x ↦ α_{b x}(V x)` is `C^n` at
`x₀`. -/
theorem contMDiffAt_apply_fin_one {n : WithTop ℕ∞} [ENat.LEInfty n] (α : SmoothForm I M F 1)
    {b : X → M} {V : ∀ x, TangentSpace I (b x)} {x₀ : X}
    (hV : ContMDiffAt IX I.tangent n (fun x ↦ TotalSpace.mk' E (b x) (V x)) x₀) :
    ContMDiffAt IX 𝓘(ℝ, F) n (fun x ↦ α.val (b x) ![V x]) x₀ := by
  have hb : ContMDiffAt IX I n b x₀ :=
    (contMDiff_proj (TangentSpace I)).contMDiffAt.comp x₀ hV
  have h : ContMDiffAt IX (I.prod 𝓘(ℝ, F)) n (fun x ↦
      TotalSpace.mk' F (E := Trivial M F) (b x) (degreeOneEquiv α (b x) (V x))) x₀ :=
    ((((degreeOneEquiv α).contMDiff (b x₀)).of_le ENat.LEInfty.out).comp x₀ hb).clm_bundle_apply
      hV
  exact (contMDiffAt_totalSpace_iff.mp h).2.congr_of_eventuallyEq
    (.of_forall fun x ↦ (degreeOneEquiv_apply_apply_vec α _ _).symm)

/-- Let `α` be a smooth `F`-valued one-form on `M`, and `x ↦ (b x, V x)` a `C^n` map into the
tangent bundle of `M`, for some `n ≤ ∞`. Then `x ↦ α_{b x}(V x)` is `C^n`. -/
theorem contMDiff_apply_fin_one {n : WithTop ℕ∞} [ENat.LEInfty n] (α : SmoothForm I M F 1)
    {b : X → M} {V : ∀ x, TangentSpace I (b x)}
    (hV : ContMDiff IX I.tangent n fun x ↦ TotalSpace.mk' E (b x) (V x)) :
    ContMDiff IX 𝓘(ℝ, F) n fun x ↦ α.val (b x) ![V x] := fun x ↦
  contMDiffAt_apply_fin_one α (hV x)

end Eval

/-- The value `α(X)` of a smooth `F`-valued one-form on a smooth vector field is a smooth
`F`-valued function. -/
theorem contMDiff_apply_contMDiffSection (α : SmoothForm I M F 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ α.val x ![X x] :=
  contMDiff_apply_fin_one (b := id) α X.contMDiff

/-- Let `α` be a smooth `F`-valued one-form on a product `M × N` whose second factor is modelled
on `E'`, and fix `y : N`. The value of `α` at `(q, y)` on the tangent vector `(0, v)`, with `v`
in the model space `E'` of the tangent space of `N` at `y`, is a smooth function of
`(q, v) : M × E'`. -/
theorem contMDiff_apply_prodMk_zero_prodMk {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] (α : SmoothForm (I.prod J) (M × N) F 1) (y : N) :
    ContMDiff (I.prod 𝓘(ℝ, E')) 𝓘(ℝ, F) ∞
      fun p : M × E' ↦ α.val (p.1, y) ![((0 : E), p.2)] :=
  -- The vector `(0, v)` at `(q, y)` is the pair of the zero vector at `q` and `v` at `y`.
  contMDiff_apply_fin_one (b := fun p : M × E' ↦ (p.1, y)) (V := fun p ↦ ((0 : E), p.2)) α <|
    contMDiff_equivTangentBundleProd_symm.comp
      (((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_totalSpaceMk_comp y (.id ℝ E')).comp contMDiff_snd))

end TauCeti.SmoothForm

section Parametric

open Set

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The differential of a family which is jointly `C^(n+1)` within `S × M` is jointly `C^n`
there.** For a family of functions `f : N → M → F` which is jointly `C^(n+1)` within `S × M` at a
point `q` with `q.1 ∈ S`, the differentials `(p, x) ↦ d(f p)_x`, as a map into the bundle of
linear maps `TangentSpace I x →L[ℝ] F` lying over the projection `N × M → M`, are `C^n` within
`S × M` at `q`. Only the point of `M` is differentiated, so `S` may be any set of parameters. -/
theorem _root_.ContMDiffWithinAt.contMDiffWithinAt_totalSpaceMk_mvfderiv_uncurry
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {n : WithTop ℕ∞} {f : N → M → F} {S : Set N} {q : N × M}
    (hf : ContMDiffWithinAt (J.prod I) 𝓘(ℝ, F) (n + 1) (Function.uncurry f) (S ×ˢ univ) q)
    (hq : q.1 ∈ S) :
    ContMDiffWithinAt (J.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun q : N × M ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun x : M ↦ TangentSpace I x →L[ℝ] F)
        q.2 (mvfderiv I (f q.1) q.2)) (S ×ˢ univ) q := by
  have hf' : ContMDiffWithinAt ((J.prod I).prod I) 𝓘(ℝ, F) (n + 1)
      (fun p : (N × M) × M ↦ f p.1.1 p.2) ((S ×ˢ univ) ×ˢ univ) (q, q.2) :=
    hf.comp (q, q.2) (ContMDiffAt.contMDiffWithinAt <| ContMDiff.contMDiffAt
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd))
      fun _ (hp : _ ∈ (S ×ˢ univ) ×ˢ univ) ↦ mk_mem_prod hp.1.1 (mem_univ _)
  have hd := hf'.mfderivWithin (f := fun p : N × M ↦ f p.1) (g := Prod.snd)
    contMDiffWithinAt_snd ⟨hq, mem_univ _⟩ (mapsTo_univ _ _) le_rfl uniqueMDiffOn_univ
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, hd.congr (fun p _ ↦ ?_) ?_⟩ <;>
  -- In the trivial bundle and in the tangent bundle of the model space `F`, the coordinate
  -- changes are the identity, and `mvfderiv` is `mfderiv` read in `F`.
  · simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      inTangentCoordinates, TangentBundle.continuousLinearMapAt_model_space, mfderivWithin_univ]
    rfl

end Parametric

end
