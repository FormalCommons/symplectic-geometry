/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Koszul expression of a field of bilinear forms: naturality near a point, and constant fields

Two facts about Tau Ceti's Koszul expression `TauCeti.Manifold.koszulBilinear` of a field of
bilinear forms on the tangent spaces.

The first is its naturality under a `C²` map `f : M → N` that pulls a pairing `b'` on `N` back to
a pairing `b` on `M`, when the differentials of `f` are invertible, and `b` is the pull-back of
`b'`, only near the point. Its proof is that of Tau Ceti's
`TauCeti.Manifold.koszulBilinear_mpullback`, which asks for both everywhere; a partial
diffeomorphism, extended by its junk values off its source, has them only near a point of its
source.

The second computes the Koszul expression of a field `G` of bilinear forms on a normed space `F`,
on two constant fields and one more field, through the derivatives of `G` and of the field. This
is the computation inside the proof of Tau Ceti's
`TauCeti.Manifold.two_mul_leviCivitaConnection_model_space`, for any `G` with `G z` symmetric
rather than an inner product.

## Main results

* `TauCeti.Manifold.koszulBilinear_mpullback_of_eventually`: the Koszul expression of a pairing
  is natural under a map that pulls the pairing back, and has invertible differentials, near the
  point.
* `TauCeti.Manifold.koszulBilinear_const_const_model_space`: the Koszul expression of a field of
  bilinear forms on a normed space, on two constant fields and a third field.

## References

* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176 (2018),
  Theorem 5.10 (the Koszul formula).
-/

public section

open Bundle Filter Manifold Set VectorField
open scoped ContDiff Manifold Topology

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
    let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.minSmoothness_of_isRCLikeNormedField
    let _ : IsManifold J (minSmoothness ℝ 2) N := IsManifold.minSmoothness_of_isRCLikeNormedField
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

end
