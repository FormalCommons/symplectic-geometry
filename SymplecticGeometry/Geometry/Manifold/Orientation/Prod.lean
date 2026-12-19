/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Prod
import SymplecticGeometry.LinearAlgebra.Orientation.Prod
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Maps of a product over its first factor and product orientations

Let `f : M × N → M × N'` be a map that keeps the first coordinate fixed near a point `p`, such as
the change between two trivializations of a fibre bundle read over the base. Its derivative at `p`
is block lower triangular, with the identity of the tangent space of `M` and the derivative of
the slice `y ↦ (f (p.1, y)).2` on the diagonal. So `f` carries the product orientation
`o × o'` to `o × o''` at `p` as soon as the slice carries `o'` to `o''` at `p.2`
(`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.of_eventually_fst_eq`). Tau Ceti's
`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.prodMap` is the case of a product of
maps; here the second component may depend on the first coordinate, and the linear step is
`Orientation.map_prod_of_blockTriangular`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Graduate Texts in
  Mathematics 218, Springer (2013), Chapter 15.
-/

public section

open Filter
open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N]
  {F' G' N' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'} [TopologicalSpace N'] [ChartedSpace G' N']
  [IsManifold J' 1 N'] {m n : ℕ}

/-- **Maps over the first factor preserve product orientations.** Let `f : M × N → M × N'` be
differentiable at `p` and keep the first coordinate fixed near `p`. If the slice
`y ↦ (f (p.1, y)).2` preserves orientation from `o'` to `o''` at `p.2`, then `f` preserves
orientation from `o × o'` to `o × o''` at `p`. -/
theorem IsOrientationPreservingAt.of_eventually_fst_eq {o : Orientation I M (Fin m)}
    {o' : Orientation J N (Fin n)} {o'' : Orientation J' N' (Fin n)} {f : M × N → M × N'}
    {p : M × N} (hf : MDifferentiableAt (I.prod J) (I.prod J') f p)
    (hfst : ∀ᶠ q in 𝓝 p, (f q).1 = q.1)
    (hg : IsOrientationPreservingAt o' o'' (fun y ↦ (f (p.1, y)).2) p.2) :
    IsOrientationPreservingAt (o.prod o') (o.prod o'') f p := by
  obtain ⟨A, hA, hAo⟩ := (isOrientationPreservingAt_iff _ _ _ _).1 hg
  -- The derivative, as a map of the products of the model spaces.
  set D : E × F →L[ℝ] E × F' := mfderiv (I.prod J) (I.prod J') f p
  -- The first component of the derivative is the first projection.
  have hD₁ (v : E × F) : (D v).1 = v.1 := by
    have he : (fun q ↦ (f q).1) =ᶠ[𝓝 p] Prod.fst := hfst
    exact (hf.mfderiv_fst_apply v).symm.trans
      (((he.mfderiv_apply_eq (I := I.prod J) (I' := I)) v).trans (TauCeti.mfderiv_fst_apply p v))
  -- On the second factor, the derivative is that of the slice.
  have hD₂ (w : F) : (D (0, w)).2 = A w := by
    have hι : MDifferentiableAt J (I.prod J) (fun y : N ↦ (p.1, y)) p.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h := mfderiv_comp_apply p.2 (mdifferentiableAt_snd.comp _ hf) hι w
    rw [mfderiv_prod_right, mfderiv_comp_apply _ mdifferentiableAt_snd hf,
      TauCeti.mfderiv_snd_apply] at h
    rw [show A w = mfderiv J J' (fun y ↦ (f (p.1, y)).2) p.2 w from congrArg (· w) hA]
    exact h.symm
  have h₁ : (f p).1 = p.1 := hfst.self_of_nhds
  let L : (E × F) ≃L[ℝ] E × F' :=
    (ContinuousLinearEquiv.refl ℝ E).skewProd A
      (ContinuousLinearMap.snd ℝ E F' ∘L D ∘L ContinuousLinearMap.inl ℝ E F)
  have hL : (L : E × F →L[ℝ] E × F') = D := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : D v = D (v.1, 0) + D (0, v.2) := by
      rw [← D.map_add, Prod.mk_add_mk, add_zero, zero_add]
    refine Prod.ext ?_ ?_
    -- `L` is `(u, w) ↦ (u, A w + (D (u, 0)).2)` by definition.
    · rw [hD₁]
      rfl
    · rw [hv, Prod.snd_add, hD₂]
      exact add_comm _ _
  refine (isOrientationPreservingAt_iff _ _ _ _).2 ⟨L, hL, ?_⟩
  rw [orientationAt_prod, orientationAt_prod]
  refine (_root_.Orientation.map_prod_of_blockTriangular (E := E) (F := F) (U := E) (W := F')
    L.toLinearEquiv (LinearEquiv.refl ℝ E) A.toLinearEquiv
    (fun _ ↦ rfl) (fun y ↦ Prod.ext rfl ?_) _ _ _ _).trans ?_
  · -- `L (0, y)` is `(0, A y + s 0)` by definition, for the shear part `s` of `L`.
    exact (congrArg (A y + ·) ((ContinuousLinearMap.snd ℝ E F' ∘L D ∘L
      ContinuousLinearMap.inl ℝ E F).map_zero)).trans (add_zero (A y))
  -- The two orientations of the first factor are taken at `p.1` and at `(f p).1 = p.1`.
  have key (x : M) (hx : x = p.1) :
      _root_.Orientation.map (Fin m) (LinearEquiv.refl ℝ E) (o.orientationAt p.1) =
        o.orientationAt x := by
    subst hx
    rw [_root_.Orientation.map_refl]
    rfl
  congr 1
  exact key _ h₁

end TauCeti.Manifold.Orientation

end
