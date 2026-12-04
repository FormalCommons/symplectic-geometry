/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# One-forms: proportionality and values on smooth vector fields

If the kernel of a one-form `α` at `x` lies in that of `β`, and `α_x(v) = 1`, then
`β_x = β_x(v) α_x` (`TauCeti.RoughForm.apply_eq_smul_of_ker_le`). This holds for rough forms,
with no smoothness asked. It is derived from Tau Ceti's
`Module.Dual.mem_span_singleton_of_ker_le_ker`, applied to the linear maps `α_x` and `β_x`, and
names the coefficient as `β_x(v)`.

At a point `z` of the target of the preferred chart `φ = extChartAt 𝓘(ℝ, E) x`, the value of a
one-form `w` on a vector field `V` at `φ.symm z` is the sum, over a basis `b` of `E`, of the
coordinates in `b` of `V` read in the chart at `z`, times the value at `z` of the pullback of `w`
by `φ.symm` on `b j` (`TauCeti.RoughForm.apply_extChartAt_symm_eq_sum`).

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

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11.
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
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (Module.Dual.mem_span_singleton_of_ker_le_ker hker)
  have h (w : TangentSpace I x) : β x ![w] = c * α x ![w] := by
    simpa using (LinearMap.congr_fun hc w).symm
  ext w
  simp [h, hv]

section Chart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type*} [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]

/-- At a point `z` of the target of the preferred chart `φ` at `x`, the value of an `F`-valued
one-form `w` on a vector field `V` at `φ.symm z` is the sum, over a basis `b` of `E`, of the
coordinates in `b` of the field `V` read in the chart at `z`, times the value at `z` of the
pullback of `w` by `φ.symm` on `b j`. -/
theorem apply_extChartAt_symm_eq_sum (w : RoughForm 𝓘(ℝ, E) N F 1)
    (V : (y : N) → TangentSpace 𝓘(ℝ, E) y) {x : N} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    w ((extChartAt 𝓘(ℝ, E) x).symm z) ![V ((extChartAt 𝓘(ℝ, E) x).symm z)] =
      ∑ j, b.repr (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm V z) j •
        mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) w z
          ![b j] := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set p := φ.symm z
  set D := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (Set.range 𝓘(ℝ, E)) z
  have hD : D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z := by
    simp only [D, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
    congr
  have hu : D (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm V z) = V p := by
    have hinv : D.IsInvertible := isInvertible_mfderivWithin_extChartAt_symm hz
    rw [VectorField.mpullback, ← hD]
    have hp : (chartAt E x).symm z = p := by
      simp [p, φ]
    rw [hp]
    exact hinv.self_apply_inverse _
  let ℓ : E →L[ℝ] F :=
    ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) F (0 : Fin 1)).symm
      (w p)).comp D
  have hℓ (v : E) : ℓ v = w p ![D v] := by
    conv_rhs => rw [← Equiv.apply_symm_apply
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) p) F (0 : Fin 1)) (w p)]
    rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    -- `ℓ` is a composition of maps between tangent spaces of the model, which are `E`;
    -- `ContinuousLinearMap.comp_apply` does not match through them.
    rfl
  have hW (v : E) :
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (Set.range 𝓘(ℝ, E)) w z ![v] = ℓ v := by
    rw [hℓ, mpullbackWithin_apply]
    congr 1
    ext i
    fin_cases i
    -- The same: `![v] 0` and `![D v] 0` are `v` and `D v` in tangent spaces of the model.
    rfl
  have key : w p ![V p] =
      ℓ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm V z) :=
    (congrArg (fun v ↦ w p ![v]) hu).symm.trans (hℓ _).symm
  rw [key]
  simp only [hW]
  conv_lhs => rw [← b.sum_repr (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm V z)]
  simp [map_sum, map_smul]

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

end
