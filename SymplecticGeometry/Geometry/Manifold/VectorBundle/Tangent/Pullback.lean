/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Maps of pulled-back tangent bundles induced by a map of ambient manifolds

Let `f : M → N`, `g : M' → N'`, `u : M → M'` and `v : N → N'` be maps, where `N` and `N'` are
manifolds. The differentials of `v` at the points `f x` induce a map of pulled-back tangent
bundles `f *ᵖ TN → g *ᵖ TN'` over `u`, `Bundle.Pullback.pullbackTangentMap`: a vector `w` over
`x` goes to `mfderiv v (f x) w`, moved to the tangent space at `g (u x)` by Tau Ceti's
`TauCeti.tangentSpaceCast`. When `v ∘ f = g ∘ u`, its lift to the tangent bundle of `N'` is the
tangent map of `v` (`Bundle.Pullback.lift_pullbackTangentMap`), and it is continuous as soon as
`f` is continuous, `g` is an embedding and `v` is `C¹` at each point `f x`
(`Bundle.Pullback.continuous_pullbackTangentMap_of_contMDiffAt`).

For smooth embeddings `f` and `g`, this map gives the map of intrinsic normal bundles of a
commuting square on ambient representatives.

The definition and the lift lemma are Tau Ceti's private `pullbackTangentMap` and
`lift_pullbackTangentMap`
(`TauCeti/Geometry/Manifold/SmoothEmbedding/NormalSpace/VectorBundle/Map.lean`), made
public; the definition drops the hypothesis `v ∘ f = g ∘ u` that Tau Ceti's takes and does not
use. The continuity proof follows that of Tau Ceti's
`TauCeti.SmoothEmbedding.continuous_normalBundleMap`, with the continuity of `v` and of its
tangent map taken pointwise, at the points over the image of `f`, through
`ContMDiffAt.continuousAt` and `ContMDiffAt.continuousAt_tangentMap`.

## Main results

* `Bundle.Pullback.pullbackTangentMap`: the map of pulled-back tangent bundles that a map of
  ambient manifolds induces.
* `Bundle.Pullback.lift_pullbackTangentMap`: for a commuting square, its lift is the tangent map.
* `Bundle.Pullback.continuous_pullbackTangentMap_of_contMDiffAt`: it is continuous when the
  ambient map is `C¹` at each point of the image of `f`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 6 (normal bundles).
-/

public section

open Function TauCeti
open scoped Manifold

namespace Bundle.Pullback

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F G N M F' G' N' M' : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N] [ChartedSpace G N]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [TopologicalSpace G']
  {J' : ModelWithCorners 𝕜 F' G'} [TopologicalSpace N'] [ChartedSpace G' N']

/-- The map of pulled-back tangent bundles `f *ᵖ TN → g *ᵖ TN'` that the differentials of
`v : N → N'` induce over `u : M → M'`: a vector `w` over `x` goes to `mfderiv v (f x) w`, moved
to the tangent space at `g (u x)` by `tangentSpaceCast`. -/
noncomputable def pullbackTangentMap (f : M → N) (g : M' → N') (u : M → M') (v : N → N')
    (p : TotalSpace F (f *ᵖ (TangentSpace J))) : TotalSpace F' (g *ᵖ (TangentSpace J')) :=
  ⟨u p.proj, tangentSpaceCast J' (v (f p.proj)) (g (u p.proj)) (mfderiv J J' v (f p.proj) p.snd)⟩

theorem pullbackTangentMap_def (f : M → N) (g : M' → N') (u : M → M') (v : N → N')
    (p : TotalSpace F (f *ᵖ (TangentSpace J))) :
    pullbackTangentMap (J := J) (J' := J') f g u v p =
      ⟨u p.proj, tangentSpaceCast J' (v (f p.proj)) (g (u p.proj))
        (mfderiv J J' v (f p.proj) p.snd)⟩ :=
  (rfl)

@[simp]
theorem proj_pullbackTangentMap (f : M → N) (g : M' → N') (u : M → M') (v : N → N')
    (p : TotalSpace F (f *ᵖ (TangentSpace J))) :
    (pullbackTangentMap (J := J) (J' := J') f g u v p).proj = u p.proj :=
  (rfl)

/-- For a commuting square `v ∘ f = g ∘ u`, lifting `pullbackTangentMap` to the tangent bundle
of `N'` gives the tangent map of `v` at the lifted point. -/
theorem lift_pullbackTangentMap {f : M → N} {g : M' → N'} {u : M → M'} {v : N → N'}
    (h : v ∘ f = g ∘ u) (p : TotalSpace F (f *ᵖ (TangentSpace J))) :
    Pullback.lift g (pullbackTangentMap (J := J) (J' := J') f g u v p) =
      tangentMap J J' v (Pullback.lift f p) :=
  TotalSpace.ext (congrFun h p.proj).symm (heq_tangentSpaceCast (congrFun h p.proj) _)

/-- For a continuous map `f : M → N`, an embedding `g : M' → N'` and a commuting square
`v ∘ f = g ∘ u`, the map `pullbackTangentMap` of pulled-back tangent bundles is continuous as
soon as `v` is `C¹` at each point `f x` of the image of `f`. -/
theorem continuous_pullbackTangentMap_of_contMDiffAt [TopologicalSpace M] [TopologicalSpace M']
    [IsManifold J 1 N] [IsManifold J' 1 N'] {f : M → N} {g : M' → N'} {u : M → M'}
    {v : N → N'} (hf : Continuous f) (hg : Topology.IsEmbedding g)
    (hv : ∀ x, ContMDiffAt J J' 1 v (f x)) (h : v ∘ f = g ∘ u) :
    Continuous (pullbackTangentMap (F := F) (F' := F') (J := J) (J' := J') f g u v) := by
  apply (inducing_pullbackTotalSpaceEmbedding F' (TangentSpace J') g).continuous_iff.mpr
  have heq : pullbackTotalSpaceEmbedding g ∘ pullbackTangentMap f g u v =
      fun p => (u p.proj, tangentMap J J' v (Pullback.lift f p)) := by
    funext p
    -- The second component of `pullbackTotalSpaceEmbedding` is `Pullback.lift` by definition.
    exact Prod.ext (proj_pullbackTangentMap (J := J) (J' := J') f g u v p)
      (lift_pullbackTangentMap h p)
  rw [heq]
  have hvf : Continuous (v ∘ f) := continuous_iff_continuousAt.2 fun x ↦
    (hv x).continuousAt.comp hf.continuousAt
  have hu : Continuous u := hg.continuous_iff.2 (h ▸ hvf)
  refine (hu.comp (Pullback.continuous_proj F (TangentSpace J) f)).prodMk
    (continuous_iff_continuousAt.2 fun p ↦ ?_)
  exact (ContMDiffAt.continuousAt_tangentMap (x₀ := Pullback.lift f p) (hv p.proj)
    le_rfl).comp (Pullback.continuous_lift F (TangentSpace J) f).continuousAt

end Bundle.Pullback

end
