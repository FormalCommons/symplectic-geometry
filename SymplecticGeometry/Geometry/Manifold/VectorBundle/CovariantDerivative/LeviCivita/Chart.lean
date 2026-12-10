/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The Levi-Civita connection read through a partial diffeomorphism

Let `ψ : M → F` be a `C²` partial diffeomorphism from a Riemannian manifold onto an open subset of
a finite-dimensional real normed space, and let `G : F → F →L[ℝ] F →L[ℝ] ℝ` be the metric read in
`ψ` on an open set `U ⊆ ψ.target`: `G z u v = ⟪dψ⁻¹_z u, dψ⁻¹_z v⟫`. For a vector field `W` on `M`
whose reading `w z = dψ (W (ψ⁻¹ z))` is differentiable at `z ∈ U`, the Levi-Civita connection
reads as the flat derivative plus the Christoffel symbols of `G`:

`∇_{dψ⁻¹_z u} W = dψ⁻¹_z (Dw(z) u + Γ_G(z)(u, w z))`.

The proof is that of Tau Ceti's
`TauCeti.Manifold.leviCivitaConnection_model_space_eq_fderiv_add_christoffelSecondKind` and
`TauCeti.Manifold.two_mul_leviCivitaConnection_model_space`, through the Koszul formula applied to
the pullbacks along `ψ` of `w` and of constant fields. The Koszul expression on `M` is moved to
`F` by `TauCeti.Manifold.koszulBilinear_mpullback_of_eventually`, whose proof is that of Tau Ceti's
`TauCeti.Manifold.koszulBilinear_mpullback`, with invertible differentials and the pull-back of
the pairing asked for only near the point, and is computed on `F` as in the proof of
`TauCeti.Manifold.two_mul_leviCivitaConnection_model_space`.

## Main results

* `TauCeti.Manifold.koszulBilinear_mpullback_of_eventually`: the Koszul expression of a pairing
  is natural under a map that pulls the pairing back, and has invertible differentials, near the
  point.
* `TauCeti.Manifold.koszulBilinear_const_const_model_space`: the Koszul expression of a field of
  bilinear forms on a normed space, on two constant fields and a third field.
* `PartialDiffeomorph.mpullback_apply_symm` and `PartialDiffeomorph.eqOn_mpullback`: pullbacks of
  vector fields along a partial diffeomorphism.
* `PartialDiffeomorph.inner_eq_apply_mfderiv`,
  `PartialDiffeomorph.nondegenerate_of_inner_mfderiv_symm` and
  `PartialDiffeomorph.differentiableAt_of_inner_mfderiv_symm`: the metric read through the inverse
  of a partial diffeomorphism.
* `CovariantDerivative.leviCivitaConnection_symm_apply_eq_fderiv_add_christoffelSecondKind`: the
  Levi-Civita connection read through a partial diffeomorphism.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Theorem 5.10 (the Koszul formula) and the Christoffel symbols of a metric in coordinates.
-/

public section

open Bundle Filter Manifold Set VectorField TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {b' : (y : N) → TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} {f : M → N} {x : M}

/-- **Naturality of the Koszul expression, near a point.** Let `f : M → N` be `C²` at `x`, with
invertible differentials near `x`, and pull the pairing `b'` on `N` back to the pairing `b` on `M`
near `x`: `b_y(v, w) = b'_{f y}(df_y v, df_y w)`. Suppose that `b'` pairs vector fields
differentiable at `f x` to a function differentiable at `f x`. Then the Koszul expression of `b`
on the pullbacks of three vector fields differentiable at `f x` is the Koszul expression of `b'`
on the fields themselves, at `f x`. -/
theorem koszulBilinear_mpullback_of_eventually (hf : ContMDiffAt I J 2 f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv I J f y).IsInvertible)
    (hb : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      b y v w = b' (f y) (mfderiv I J f y v) (mfderiv I J f y w))
    (hb' : ∀ ⦃V W : Π y : N, TangentSpace J y⦄, MDiffAt (T% V) (f x) → MDiffAt (T% W) (f x) →
      MDiffAt (fun y ↦ b' y (V y) (W y)) (f x))
    {X Y Z : Π y : N, TangentSpace J y} (hX : MDiffAt (T% X) (f x))
    (hY : MDiffAt (T% Y) (f x)) (hZ : MDiffAt (T% Z) (f x)) :
    koszulBilinear I b (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) x =
      koszulBilinear J b' X Y Z (f x) := by
  -- Near `x`, pairing two pulled-back fields with `b` is pairing the fields with `b'`, after `f`.
  have hpair (V W : Π y : N, TangentSpace J y) :
      (fun y ↦ b y (mpullback I J f V y) (mpullback I J f W y)) =ᶠ[𝓝 x]
        (fun y ↦ b' y (V y) (W y)) ∘ f := by
    filter_upwards [hinv, hb] with y hy hby
    simp only [hby, mpullback_apply, hy.self_apply_inverse, Function.comp_apply]
  have hd {V W : Π y : N, TangentSpace J y} (U : Π y : N, TangentSpace J y)
      (hV : MDiffAt (T% V) (f x)) (hW : MDiffAt (T% W) (f x)) :
      mvfderiv I (fun y ↦ b y (mpullback I J f V y) (mpullback I J f W y)) x
          (mpullback I J f U x) =
        mvfderiv J (fun y ↦ b' y (V y) (W y)) (f x) (U (f x)) := by
    rw [(hpair V W).mvfderiv_eq, mvfderiv_comp_apply x (hb' hV hW)
      (hf.mdifferentiableAt (by simp)), mpullback_apply, hinv.self_of_nhds.self_apply_inverse]
  have hbr {V W : Π y : N, TangentSpace J y} (hV : MDiffAt (T% V) (f x))
      (hW : MDiffAt (T% W) (f x)) :
      mlieBracket I (mpullback I J f V) (mpullback I J f W) x =
        mpullback I J f (mlieBracket J V W) x := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    let _ : IsManifold J (minSmoothness ℝ 2) N := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    exact (mpullback_mlieBracket hV hW hf (by simp)).symm
  have hval (V W : Π y : N, TangentSpace J y) :
      b x (mpullback I J f V x) (mpullback I J f W x) = b' (f x) (V (f x)) (W (f x)) :=
    (hpair V W).self_of_nhds
  rw [koszulBilinear_apply, koszulBilinear_apply, hd X hY hZ, hd Y hZ hX, hd Z hX hY, hbr hX hY,
    hbr hX hZ, hbr hY hZ, hval, hval, hval]

section ModelSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Koszul expression of a field of bilinear forms `G` on a normed space `F`, on two constant
vector fields `u`, `v` and a vector field `w` differentiable at `z`, is
`2 G(Dw(u), v) + (DG(u))(w, v) + (DG(w))(v, u) - (DG(v))(u, w)`, when `G z` is symmetric and `G`
is differentiable at `z`. -/
theorem koszulBilinear_const_const_model_space {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    {w : F → F} {z : F} (hG : DifferentiableAt ℝ G z)
    (hw : DifferentiableAt ℝ w z) (hsymm : ∀ a c, G z a c = G z c a) (u v : F) :
    koszulBilinear 𝓘(ℝ, F) G (fun _ ↦ u) w (fun _ ↦ v) z =
      2 * G z (fderiv ℝ w z u) v + fderiv ℝ G z u (w z) v + fderiv ℝ G z (w z) v u -
        fderiv ℝ G z v u (w z) := by
  have h : koszulBilinear 𝓘(ℝ, F) G (fun _ ↦ u) w (fun _ ↦ v) z =
      mvfderiv 𝓘(ℝ, F) (fun y ↦ G y (w y) v) z u + mvfderiv 𝓘(ℝ, F) (fun y ↦ G y v u) z (w z) -
        mvfderiv 𝓘(ℝ, F) (fun y ↦ G y u (w y)) z v +
        G z (mlieBracket 𝓘(ℝ, F) (fun _ ↦ u) w z) v -
        G z (mlieBracket 𝓘(ℝ, F) (fun _ ↦ u) (fun _ ↦ v) z) (w z) -
        G z (mlieBracket 𝓘(ℝ, F) w (fun _ ↦ v) z) u :=
    koszulBilinear_apply (I := 𝓘(ℝ, F)) G _ w _ z
  have h₁ : mvfderiv 𝓘(ℝ, F) (fun y ↦ G y (w y) v) z u = fderiv ℝ (fun y ↦ G y (w y) v) z u :=
    mvfderiv_eq_fderiv_apply _ _ _
  have h₂ : mvfderiv 𝓘(ℝ, F) (fun y ↦ G y v u) z (w z) = fderiv ℝ (fun y ↦ G y v u) z (w z) :=
    mvfderiv_eq_fderiv_apply _ _ _
  have h₃ : mvfderiv 𝓘(ℝ, F) (fun y ↦ G y u (w y)) z v = fderiv ℝ (fun y ↦ G y u (w y)) z v :=
    mvfderiv_eq_fderiv_apply _ _ _
  have h₄ : mlieBracket 𝓘(ℝ, F) (fun _ ↦ u) w z = fderiv ℝ w z u :=
    mlieBracket_const_left_model_space u w z
  have h₅ : mlieBracket 𝓘(ℝ, F) (fun _ ↦ u) (fun _ ↦ v) z = (0 : F) :=
    mlieBracket_const_model_space u v z
  have h₆ : mlieBracket 𝓘(ℝ, F) w (fun _ ↦ v) z = -fderiv ℝ w z v :=
    mlieBracket_const_right_model_space w v z
  rw [h, h₁, h₂, h₃, h₄, h₅, h₆, fderiv_bilin_apply hG hw (differentiableAt_const v),
    fderiv_bilin_apply hG (differentiableAt_const v) (differentiableAt_const u),
    fderiv_bilin_apply hG (differentiableAt_const u) hw]
  simp only [fderiv_const_apply, map_zero, zero_apply, add_zero, map_neg, neg_apply]
  rw [hsymm u (fderiv ℝ w z v)]
  ring

end ModelSpace

end TauCeti.Manifold

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}

section Pullback

variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (ψ : PartialDiffeomorph I J M N n)

/-- At a point of the target of a partial diffeomorphism `ψ`, the pullback of a vector field `V`
along `ψ` takes the value `dψ⁻¹ (V y)` at `ψ⁻¹ y`. -/
theorem mpullback_apply_symm (hn : n ≠ 0) (V : Π y : N, TangentSpace J y) {y : N}
    (hy : y ∈ ψ.target) : mpullback I J ψ V (ψ.symm y) = mfderiv J I ψ.symm y (V y) := by
  set L := mfderiv I J ψ (ψ.symm y)
  -- The tangent spaces at `y` and at `ψ (ψ⁻¹ y)` are both the model space `F`.
  have key : ∀ y' : N, y = y' → L.inverse (V y') = mfderiv J I ψ.symm y (V y) := by
    rintro _ rfl
    exact (congrArg L.inverse (ψ.mfderiv_apply_mfderiv_symm_apply hn hy (V y)).symm).trans
      ((ψ.isInvertible_mfderiv hn (ψ.map_target hy)).inverse_apply_self _)
  rw [mpullback_apply]
  exact key _ (ψ.right_inv hy).symm

/-- If a vector field `Y` on `N` is the image of the vector field `W` on `M` under `ψ` at the
points of a set `U`, then `W` is the pullback of `Y` along `ψ` at the points of the source of
`ψ` that `ψ` sends into `U`. -/
theorem eqOn_mpullback (hn : n ≠ 0) {W : Π x : M, TangentSpace I x} {Y : Π y : N, TangentSpace J y}
    {U : Set N} (hY : ∀ y ∈ U, Y y = mfderiv I J ψ (ψ.symm y) (W (ψ.symm y))) :
    EqOn W (mpullback I J ψ Y) (ψ.source ∩ ψ ⁻¹' U) := by
  intro x hx
  -- The tangent spaces at `x` and at `ψ⁻¹ (ψ x)` are both the model space `E`.
  have key : ∀ x' : M, x' = x →
      W x = (mfderiv I J ψ x).inverse (mfderiv I J ψ x' (W x')) := by
    rintro _ rfl
    exact ((ψ.isInvertible_mfderiv hn hx.1).inverse_apply_self _).symm
  rw [mpullback_apply, hY _ hx.2]
  exact key _ (ψ.left_inv hx.1)

end Pullback

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n)
  {U : Set F} {G : F → F →L[ℝ] F →L[ℝ] ℝ}

/-- If `G` is the metric of `M` read through the inverse of a partial diffeomorphism
`ψ : M → F` on a set `U`, then at a point `x` of the source with `ψ x ∈ U` the metric is `G`
read through `dψ`: `⟪a, c⟫ = G (ψ x) (dψ a) (dψ c)`. -/
theorem inner_eq_apply_mfderiv (hn : n ≠ 0)
    (hG : ∀ y ∈ U, ∀ u v : F,
      inner ℝ (mfderiv 𝓘(ℝ, F) I ψ.symm y u) (mfderiv 𝓘(ℝ, F) I ψ.symm y v) = G y u v)
    {x : M} (hx : x ∈ ψ.source) (hxU : ψ x ∈ U) (a c : TangentSpace I x) :
    inner ℝ a c = G (ψ x) (mfderiv I 𝓘(ℝ, F) ψ x a) (mfderiv I 𝓘(ℝ, F) ψ x c) := by
  have h := hG (ψ x) hxU (mfderiv I 𝓘(ℝ, F) ψ x a) (mfderiv I 𝓘(ℝ, F) ψ x c)
  rw [ψ.mfderiv_symm_apply_mfderiv_apply hn hx, ψ.mfderiv_symm_apply_mfderiv_apply hn hx] at h
  -- The two inner products are those of the tangent spaces at `x` and at `ψ⁻¹ (ψ x)`.
  have key : ∀ q : M, q = x → ∀ a c : TangentSpace I q,
      inner ℝ a c = inner ℝ (show TangentSpace I x from a) (show TangentSpace I x from c) := by
    rintro _ rfl _ _; rfl
  exact (key _ (ψ.left_inv hx) a c).symm.trans h

/-- If `G` is the metric of `M` read through the inverse of a partial diffeomorphism `ψ : M → F`
on a set `U`, then `G z` is nondegenerate at each point `z` of `U` in the target of `ψ`. -/
theorem nondegenerate_of_inner_mfderiv_symm (hn : n ≠ 0)
    (hG : ∀ y ∈ U, ∀ u v : F,
      inner ℝ (mfderiv 𝓘(ℝ, F) I ψ.symm y u) (mfderiv 𝓘(ℝ, F) I ψ.symm y v) = G y u v)
    {z : F} (hz : z ∈ U) (hzt : z ∈ ψ.target) : (G z).toBilinForm.Nondegenerate := by
  have hsymm (a c : F) : G z a c = G z c a := by
    rw [← hG z hz, ← hG z hz, real_inner_comm]
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (ContinuousLinearMap.isSymm_toBilinForm_iff.2 hsymm).isRefl).2 fun a ha ↦ ?_
  have h := ha a
  rw [ContinuousLinearMap.toBilinForm_apply, ← hG z hz, inner_self_eq_zero] at h
  have h' := ψ.mfderiv_apply_mfderiv_symm_apply hn hzt a
  rw [h, map_zero] at h'
  exact h'.symm

/-- The metric of `M` read through the inverse of a `C²` partial diffeomorphism `ψ : M → F` on an
open set `U ⊆ ψ.target` is differentiable at each point of `U`, for a `C¹` metric. -/
theorem differentiableAt_of_inner_mfderiv_symm [FiniteDimensional ℝ F] [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] (hn : 2 ≤ n)
    (hU : IsOpen U) (hUψ : U ⊆ ψ.target)
    (hG : ∀ y ∈ U, ∀ u v : F,
      inner ℝ (mfderiv 𝓘(ℝ, F) I ψ.symm y u) (mfderiv 𝓘(ℝ, F) I ψ.symm y v) = G y u v)
    {z : F} (hz : z ∈ U) : DifferentiableAt ℝ G z := by
  refine TauCeti.differentiableAt_clm_apply₂.2 fun a c ↦ ?_
  have h := (ψ.symm.contMDiffOn.contDiffOn_inner_mfderiv (m := 1)
    (by rw [one_add_one_eq_two]; exact hn) ψ.open_target a c).differentiableOn (by simp) z
      (hUψ hz)
  refine (h.differentiableAt (ψ.open_target.mem_nhds (hUψ hz))).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with y hy
  exact (hG y hy a c).symm

end PartialDiffeomorph

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The Levi-Civita connection read through a partial diffeomorphism.** Let
`ψ : M → F` be a `C^n` partial diffeomorphism, `2 ≤ n`, onto an open subset of a normed space,
and `G` the metric read through `ψ` on an open set `U ⊆ ψ.target`:
`G z u v = ⟪dψ⁻¹_z u, dψ⁻¹_z v⟫` for `z ∈ U`. If a vector field `W` on `M` reads as
`w y = dψ (W (ψ⁻¹ y))` on `U`, and `w` is differentiable at `z ∈ U`, then
`∇_{dψ⁻¹_z u} W = dψ⁻¹_z (Dw(z) u + Γ_G(z)(u, w z))`, with `Γ_G` the Christoffel symbols of the
second kind of `G`, its direction first. -/
theorem leviCivitaConnection_symm_apply_eq_fderiv_add_christoffelSecondKind {n : ℕ∞ω}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n) (hn : 2 ≤ n) {U : Set F} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hG : ∀ y ∈ U, ∀ u v : F,
      inner ℝ (mfderiv 𝓘(ℝ, F) I ψ.symm y u) (mfderiv 𝓘(ℝ, F) I ψ.symm y v) = G y u v)
    {W : Π x : M, TangentSpace I x} {w : F → F}
    (hw : ∀ y ∈ U, w y = mfderiv I 𝓘(ℝ, F) ψ (ψ.symm y) (W (ψ.symm y)))
    {z : F} (hz : z ∈ U) (hwz : DifferentiableAt ℝ w z) (u : F) :
    leviCivitaConnection I M W (ψ.symm z) (mfderiv 𝓘(ℝ, F) I ψ.symm z u) =
      mfderiv 𝓘(ℝ, F) I ψ.symm z (fderiv ℝ w z u + christoffelSecondKind G z u (w z)) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hzt : z ∈ ψ.target := hUψ hz
  set p := ψ.symm z
  have hp : p ∈ ψ.source := ψ.map_target hzt
  have hψp : ψ p = z := ψ.right_inv hzt
  -- The open neighbourhood of `p` on which `ψ` is a chart landing in `U`.
  have hO : ψ.source ∩ ψ ⁻¹' U ∈ 𝓝 p :=
    (ψ.toOpenPartialHomeomorph.isOpen_inter_preimage hU).mem_nhds
      ⟨hp, show ψ p ∈ U from hψp.symm ▸ hz⟩
  have hinv : ∀ᶠ y in 𝓝 p, (mfderiv I 𝓘(ℝ, F) ψ y).IsInvertible :=
    eventually_of_mem hO fun y hy ↦ ψ.isInvertible_mfderiv hn0 hy.1
  have hψC : ContMDiffAt I 𝓘(ℝ, F) n ψ p :=
    (ψ.contMDiffOn p hp).contMDiffAt (ψ.open_source.mem_nhds hp)
  -- Near `p`, the inner product is `G` read through `dψ`.
  have hb : ∀ᶠ y in 𝓝 p, ∀ a c : TangentSpace I y,
      innerSL ℝ a c = G (ψ y) (mfderiv I 𝓘(ℝ, F) ψ y a) (mfderiv I 𝓘(ℝ, F) ψ y c) := by
    filter_upwards [hO] with y hy a c
    rw [innerSL_apply_apply]
    exact ψ.inner_eq_apply_mfderiv hn0 hG hy.1 hy.2 a c
  have hGd : DifferentiableAt ℝ G z := ψ.differentiableAt_of_inner_mfderiv_symm hn hU hUψ hG hz
  have hsymm : ∀ y ∈ U, ∀ a c, G y a c = G y c a := fun y hy a c ↦ by
    rw [← hG y hy, ← hG y hy, real_inner_comm]
  have hb' : ∀ ⦃V V' : Π y : F, TangentSpace 𝓘(ℝ, F) y⦄, MDiffAt (T% V) (ψ p) →
      MDiffAt (T% V') (ψ p) → MDiffAt (fun y ↦ G y (V y) (V' y)) (ψ p) := by
    intro V V' hV hV'
    rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt] at hV hV'
    rw [mdifferentiableAt_iff_differentiableAt]
    rw [hψp] at hV hV' ⊢
    exact (hGd.clm_apply hV).clm_apply hV'
  -- The constant fields `u`, `v` and the field `w` on `F`, and their pullbacks to `M`.
  let C (a : F) : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ a
  let w' : Π y : F, TangentSpace 𝓘(ℝ, F) y := w
  have hC (a : F) : MDiffAt (T% (C a)) (ψ p) :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)
  have hw' : MDiffAt (T% w') (ψ p) := by
    rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt, hψp]; exact hwz
  have hpull {V : Π y : F, TangentSpace 𝓘(ℝ, F) y} (hV : MDiffAt (T% V) (ψ p)) :
      MDiffAt (T% (mpullback I 𝓘(ℝ, F) ψ V)) p :=
    hV.mpullback_vectorField hψC hinv.self_of_nhds hn
  -- Near `p`, the field `W` is the pullback of `w`.
  have hWY : ∀ᶠ y in 𝓝 p, W y = mpullback I 𝓘(ℝ, F) ψ w' y :=
    eventually_of_mem hO (ψ.eqOn_mpullback hn0 (Y := w') hw)
  have hY' := hpull hw'
  have hW : MDiffAt (T% W) p := hY'.congr_of_eventuallyEq <| by
    filter_upwards [hWY] with y hy
    rw [hy]
  have hcongr : leviCivitaConnection I M W p =
      leviCivitaConnection I M (mpullback I 𝓘(ℝ, F) ψ w') p :=
    (leviCivitaConnection I M).isCovariantDerivativeOn.congr_of_eventuallyEq hW hY'
      Filter.univ_mem hWY
  -- The pullback of the constant field `u` at `p` is `dψ⁻¹_z u`.
  have hXp : mpullback I 𝓘(ℝ, F) ψ (C u) p = mfderiv 𝓘(ℝ, F) I ψ.symm z u :=
    ψ.mpullback_apply_symm hn0 (C u) hzt
  -- The Koszul formula, moved to `F`.
  set A := leviCivitaConnection I M (mpullback I 𝓘(ℝ, F) ψ w') p
    (mpullback I 𝓘(ℝ, F) ψ (C u) p) with hAdef
  have hkey (v : F) : G z (mfderiv I 𝓘(ℝ, F) ψ p A) v =
      G z (fderiv ℝ w z u) v + christoffelFirstKind G z u (w z) v := by
    have hK := two_inner_leviCivitaConnection_eq_koszul (hpull (hC u)) hY' (hpull (hC v))
    have hKB := koszulBilinear_mpullback_of_eventually (b := fun _ ↦ innerSL ℝ) (b' := G)
      (hψC.of_le hn) hinv hb hb' (hC u) (Y := w) hw' (hC v)
    rw [koszul_apply] at hK
    rw [hψp, koszulBilinear_const_const_model_space hGd hwz (hsymm z hz) u v,
      koszulBilinear_apply] at hKB
    have hZ : mfderiv I 𝓘(ℝ, F) ψ p (mpullback I 𝓘(ℝ, F) ψ (C v) p) = v := by
      rw [mpullback_apply]; exact hinv.self_of_nhds.self_apply_inverse _
    have hin := hb.self_of_nhds A (mpullback I 𝓘(ℝ, F) ψ (C v) p)
    rw [innerSL_apply_apply, hZ, hψp] at hin
    have hc := TauCeti.fderiv_apply_apply_comm (c := G)
      (eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ hsymm y hy u v) (w z)
    have hcf := christoffelFirstKind_apply G z u (w z) v
    rw [← hAdef] at hK
    -- `hin` restated with `G z` applied to a vector of `F`, as in the goal.
    have hin' : G z (mfderiv I 𝓘(ℝ, F) ψ p A) v =
        inner ℝ A (mpullback I 𝓘(ℝ, F) ψ (C v) p) :=
      hin.symm
    have hK2 : 2 * inner ℝ A (mpullback I 𝓘(ℝ, F) ψ (C v) p) =
        2 * G z (fderiv ℝ w z u) v + fderiv ℝ G z u (w z) v + fderiv ℝ G z (w z) v u -
          fderiv ℝ G z v u (w z) :=
      hK.trans hKB
    linarith
  have hnd := ψ.nondegenerate_of_inner_mfderiv_symm hn0 hG hz (hUψ hz)
  have hsep : ∀ a : F, (∀ c, G z a c = 0) → a = 0 := fun a ha ↦
    hnd.1 a fun c ↦ by simpa using ha c
  have hmain : mfderiv I 𝓘(ℝ, F) ψ p A = fderiv ℝ w z u + christoffelSecondKind G z u (w z) := by
    have h : ∀ v, G z ((show F from mfderiv I 𝓘(ℝ, F) ψ p A) -
        (fderiv ℝ w z u + christoffelSecondKind G z u (w z))) v = 0 := fun v ↦ by
      rw [map_sub, map_add, sub_apply, add_apply, apply_christoffelSecondKind hnd, hkey v]
      ring
    exact sub_eq_zero.1 (hsep _ h)
  have hback : ∀ z' : F, z' = ψ p →
      mfderiv 𝓘(ℝ, F) I ψ.symm z' (mfderiv I 𝓘(ℝ, F) ψ p A) = A := by
    rintro _ rfl
    exact ψ.mfderiv_symm_apply_mfderiv_apply hn0 hp A
  rw [← hXp, hcongr, ← hmain]
  exact (hback z hψp.symm).symm

end CovariantDerivative
end
