/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Topology
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Continuity of maps out of the intrinsic normal bundle

Let `f : M → N` and `g : M' → N'` be smooth embeddings, and `u : M → M'`, `v : N → N'` maps with
`v ∘ f = g ∘ u`. Tau Ceti's `TauCeti.SmoothEmbedding.normalBundleMap` is the map of intrinsic
normal bundles `ν f → ν g` that the differentials of `v` induce, and Tau Ceti's
`TauCeti.SmoothEmbedding.continuous_normalBundleMap` shows that it is continuous, for the
quotient topologies of these bundles, when `v` is `C¹` on all of `N`.

Only the differentials of `v` at the points `f x` enter the map, and this file shows that it is
continuous as soon as `v` is `C¹` at each of these points
(`TauCeti.SmoothEmbedding.continuous_normalBundleMap_of_contMDiffAt`). With
`ContMDiffAt.congr_of_eventuallyEq`, this covers an ambient map that agrees, near the image of
`f`, with a map that is `C¹` there.

On ambient representatives the normal-bundle map is `TauCeti.SmoothEmbedding.pullbackTangentMap`,
the map of pulled-back ambient tangent bundles that the differentials of `v` induce, whose lift
to the tangent bundle of `N'` is the tangent map of `v`
(`TauCeti.SmoothEmbedding.lift_pullbackTangentMap`). This pair is Tau Ceti's private
`pullbackTangentMap` and `lift_pullbackTangentMap`
(`TauCeti/Geometry/Manifold/SmoothEmbedding/NormalSpace/VectorBundle/Map.lean`), made public here
so that both the continuity and the smoothness statements of the library use it; the definition
drops the unused hypothesis `v ∘ f = g ∘ u` of Tau Ceti's.

The continuity of `pullbackTangentMap`, and with it that of the normal-bundle map, is proved as
in Tau Ceti's `TauCeti.SmoothEmbedding.continuous_normalBundleMap`, with the continuity of `v` and
of its tangent map taken pointwise, at the points over the image of `f`, through
`ContMDiffAt.continuousAt` and `ContMDiffAt.continuousAt_tangentMap`.

For a family `g x : T_(f x) N → E₂ x` of continuous linear maps whose kernels are the tangent
ranges of `f`, Tau Ceti's `Manifold.IsImmersion.normalSpaceEquivOfKer` gives isomorphisms of the
normal spaces with the fibres `E₂ x`. They form a continuous map on total spaces, for the
quotient topology, as soon as `⟨x, v⟩ ↦ ⟨x, g x v⟩` is continuous on the pulled-back tangent
bundle (`TauCeti.SmoothEmbedding.continuous_normalSpaceEquivOfKer`). This needs no bundle
structure on the normal bundle; its proof is that of Tau Ceti's
`TauCeti.SmoothEmbedding.contMDiff_normalSpaceEquivOfKer`, with continuity in place of
smoothness.

## Main results

* `TauCeti.SmoothEmbedding.pullbackTangentMap`: the map of pulled-back ambient tangent bundles
  that a map of ambient manifolds induces, with `TauCeti.SmoothEmbedding.lift_pullbackTangentMap`.
* `TauCeti.SmoothEmbedding.continuous_pullbackTangentMap_of_contMDiffAt`: it is continuous when
  the ambient map is `C¹` at each point of the image of the source embedding.
* `TauCeti.SmoothEmbedding.continuous_normalBundleMap_of_contMDiffAt`: the normal-bundle map of a
  commuting square is continuous when the ambient map is `C¹` at each point of the image of the
  source embedding.
* `TauCeti.SmoothEmbedding.continuous_normalSpaceEquivOfKer`: the isomorphisms
  `Manifold.IsImmersion.normalSpaceEquivOfKer` of a family of maps with kernels the tangent ranges
  form a continuous map on total spaces when the family is continuous on the pulled-back tangent
  bundle.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 6 (normal bundles).
-/

public section

open Bundle Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H G M N K E' F' H' G' M' N' K' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [TopologicalSpace H'] [TopologicalSpace G']
  {I' : ModelWithCorners 𝕜 E' H'} {J' : ModelWithCorners 𝕜 F' G'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N'] {n m : ℕ∞ω}

section PullbackTangentMap

omit [TopologicalSpace M] [TopologicalSpace M'] [IsManifold J 1 N] [IsManifold J' 1 N']

/-- The map of pulled-back ambient tangent bundles `f *ᵖ TN → g *ᵖ TN'` that the differentials of
`v : N → N'` induce over `u : M → M'`: a vector `w` over `x` goes to `mfderiv v (f x) w`, moved
to the tangent space at `g (u x)` by `tangentSpaceCast`. For a commuting square
`v ∘ f = g ∘ u` its lift to the tangent bundle of `N'` is the tangent map of `v`
(`TauCeti.SmoothEmbedding.lift_pullbackTangentMap`). -/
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

omit [TopologicalSpace M] [TopologicalSpace M'] in
/-- For a commuting square `v ∘ f = g ∘ u`, lifting `pullbackTangentMap` to the tangent bundle
of `N'` gives the tangent map of `v` at the lifted point. -/
theorem lift_pullbackTangentMap {f : M → N} {g : M' → N'} {u : M → M'} {v : N → N'}
    (h : v ∘ f = g ∘ u) (p : TotalSpace F (f *ᵖ (TangentSpace J))) :
    Pullback.lift g (pullbackTangentMap (J := J) (J' := J') f g u v p) =
      tangentMap J J' v (Pullback.lift f p) :=
  TotalSpace.ext (congrFun h p.proj).symm (heq_tangentSpaceCast (congrFun h p.proj) _)

end PullbackTangentMap

/-- For smooth embeddings `f : M → N`, `g : M' → N'` and a commuting square `v ∘ f = g ∘ u`,
the map `pullbackTangentMap` of pulled-back ambient tangent bundles is continuous as soon as `v`
is `C¹` at each point `f x` of the image of `f`. -/
theorem continuous_pullbackTangentMap_of_contMDiffAt
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' m M' N') {u : M → M'}
    {v : N → N'} (hv : ∀ x, ContMDiffAt J J' 1 v (f x)) (h : v ∘ f = g ∘ u) :
    Continuous (pullbackTangentMap (F := F) (F' := F') (J := J) (J' := J') f g u v) := by
  apply (inducing_pullbackTotalSpaceEmbedding F' (TangentSpace J')
    (g : M' → N')).continuous_iff.mpr
  have heq : pullbackTotalSpaceEmbedding g ∘ pullbackTangentMap f g u v =
      fun p => (u p.proj, tangentMap J J' v (Pullback.lift f p)) := by
    funext p
    -- The second component of `pullbackTotalSpaceEmbedding` is `Pullback.lift` by definition.
    exact Prod.ext (proj_pullbackTangentMap (J := J) (J' := J') f g u v p)
      (lift_pullbackTangentMap h p)
  rw [heq]
  have hvf : Continuous (v ∘ f) := continuous_iff_continuousAt.2 fun x ↦
    (hv x).continuousAt.comp f.contMDiff.continuous.continuousAt
  have hu : Continuous u := g.isEmbedding.continuous_iff.2 (h ▸ hvf)
  refine (hu.comp (Pullback.continuous_proj F (TangentSpace J) f)).prodMk
    (continuous_iff_continuousAt.2 fun p ↦ ?_)
  exact (ContMDiffAt.continuousAt_tangentMap (x₀ := Pullback.lift f p) (hv p.proj)
    le_rfl).comp (Pullback.continuous_lift F (TangentSpace J) f).continuousAt

/-- For smooth embeddings `f : M → N` and `g : M' → N'` and maps `u : M → M'`, `v : N → N'` with
`v ∘ f = g ∘ u`, the induced map of intrinsic normal bundles is continuous as soon as `v` is `C¹`
at each point `f x` of the image of `f`. -/
theorem continuous_normalBundleMap_of_contMDiffAt
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' m M' N')
    (hn : n ≠ 0) (hm : m ≠ 0) {u : M → M'} {v : N → N'}
    (hv : ∀ x, ContMDiffAt J J' 1 v (f x)) (h : v ∘ f = g ∘ u) :
    Continuous (f.normalBundleMap (K := K) (K' := K') g hn hm h) := by
  rw [f.continuous_normalBundle_iff hn]
  convert (g.isQuotientMap_normalQuotientMap (K := K') hm).continuous.comp
    (continuous_pullbackTangentMap_of_contMDiffAt (F := F) (F' := F') f g hv h) using 1
  funext p
  rw [comp_apply, comp_apply, pullbackTangentMap_def]
  exact f.normalBundleMap_normalQuotientMap g hn hm h p

section KerEquiv

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] {W : Type*} {E₂ : M → Type*}
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, FiniteDimensional 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [∀ x, IsTopologicalAddGroup (E₂ x)]
  [∀ x, ContinuousSMul 𝕜 (E₂ x)] [∀ x, T2Space (E₂ x)] [TopologicalSpace (TotalSpace W E₂)]

/-- For a smooth embedding `f` and a family of continuous linear maps
`g x : T_(f x) N → E₂ x` whose kernels are the tangent ranges of `f`, if
`⟨x, v⟩ ↦ ⟨x, g x v⟩` is continuous on the pulled-back ambient tangent bundle, then so is the
induced map `⟨x, [v]⟩ ↦ ⟨x, g x v⟩` from the normal bundle of `f`, with its quotient topology,
to `E₂`. The label `K` of the normal total space is arbitrary, and no bundle structure on the
normal bundle is needed. -/
theorem continuous_normalSpaceEquivOfKer (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (g : ∀ x, TangentSpace J (f x) →L[𝕜] E₂ x)
    (hg : ∀ x v, g x v = 0 ↔ v ∈ f.isImmersion.tangentRange x hn)
    (hgdim : ∀ x, Module.finrank 𝕜 (f.isImmersion.NormalSpace x hn) = Module.finrank 𝕜 (E₂ x))
    (hgs : Continuous fun p : TotalSpace F ((f : M → N) *ᵖ (TangentSpace J)) ↦
      TotalSpace.mk' W (E := E₂) p.proj (g p.proj p.snd)) :
    Continuous fun p : TotalSpace K (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
      TotalSpace.mk' W (E := E₂) p.proj
        (f.isImmersion.normalSpaceEquivOfKer p.proj hn (g p.proj) (hg p.proj) (hgdim p.proj)
          p.snd) := by
  rw [f.continuous_normalBundle_iff hn]
  refine hgs.congr fun ⟨x, v⟩ ↦ ?_
  rw [Function.comp_apply, normalQuotientMap_apply]
  exact congrArg (TotalSpace.mk' W x)
    (f.isImmersion.normalSpaceEquivOfKer_normalClass x hn (g x) (hg x) (hgdim x) v).symm

end KerEquiv

end TauCeti.SmoothEmbedding

end
