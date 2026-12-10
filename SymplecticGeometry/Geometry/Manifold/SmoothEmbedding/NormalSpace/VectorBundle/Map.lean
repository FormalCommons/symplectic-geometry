/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Pullback

/-!
# Smoothness of normal bundle maps for ambient maps smooth near the image

Let `f : M → N` and `g : M' → N'` be smooth embeddings, and `u : M → M'`, `v : N → N'` maps with
`v ∘ f = g ∘ u`. Tau Ceti's `TauCeti.SmoothEmbedding.contMDiff_normalBundleMap` shows that the
induced map of intrinsic normal bundles `TauCeti.SmoothEmbedding.normalBundleMap` is `C^r`, in
the charts of `TauCeti.SmoothEmbedding.normalSpaceFiberBundle`, when `v` is `C^(r + 1)` on all
of `N`.

The normal bundle map only sees the differentials of `v` at the points `f x`, and smoothness of
a map is local, so it suffices that `v` be `C^(r + 1)` at each point of the image of `f`
(`TauCeti.SmoothEmbedding.contMDiff_normalBundleMap_of_contMDiffAt`). Combined with
`ContMDiffAt.congr_of_eventuallyEq`, this covers an ambient map that is only defined, or only
smooth, on a neighbourhood of the image of `f`, such as a partial diffeomorphism whose source
contains that image.

The first step is that the map `Bundle.Pullback.pullbackTangentMap` of pulled-back ambient
tangent bundles is `C^r` under the same pointwise hypothesis
(`TauCeti.SmoothEmbedding.contMDiff_pullbackTangentMap_of_contMDiffAt`). Its proof is that of
Tau Ceti's private lemma `contMDiff_pullbackTangentMap`, and that of the normal bundle map is
Tau Ceti's `TauCeti.SmoothEmbedding.contMDiff_normalBundleMap`, with the smoothness of `v ∘ f`
and of the tangent map of `v` taken pointwise, at the points over the image of `f`, through
`ContMDiffAt.comp` and `ContMDiffAt.contMDiffAt_tangentMap`. These are the smooth counterparts of
`Bundle.Pullback.continuous_pullbackTangentMap_of_contMDiffAt` and
`TauCeti.SmoothEmbedding.continuous_normalBundleMap_of_contMDiffAt`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 6 (normal bundles).
-/

public section

open Bundle Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {𝕜 E V P E' V' P' H G H' G' M N M' N' : Type*}
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [NormedAddCommGroup V'] [NormedSpace 𝕜 V'] [FiniteDimensional 𝕜 V']
  [NormedAddCommGroup P'] [NormedSpace 𝕜 P'] [FiniteDimensional 𝕜 P']
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace H'] [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 V G}
  {I' : ModelWithCorners 𝕜 E' H'} {J' : ModelWithCorners 𝕜 V' G'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace N'] [ChartedSpace G' N']
  {n n' r : ℕ∞ω}

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 E'] [FiniteDimensional 𝕜 V'] in
/-- For smooth embeddings `f : M → N`, `g : M' → N'` and a commuting square `v ∘ f = g ∘ u`,
the map `pullbackTangentMap` of pulled-back ambient tangent bundles is `C^r` as soon as `v` is
`C^(r + 1)` at each point `f x` of the image of `f`. -/
theorem contMDiff_pullbackTangentMap_of_contMDiffAt
    [IsManifold J (r + 1) N] [IsManifold J' (r + 1) N']
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' n' M' N')
    (hfr : r ≤ n) (hgr : r ≤ n') {u : M → M'} {v : N → N'}
    (hv : ∀ x, ContMDiffAt J J' (r + 1) v (f x)) (h : v ∘ f = g ∘ u) :
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    ContMDiff (I.prod 𝓘(𝕜, V)) (I'.prod 𝓘(𝕜, V')) r
      (Pullback.pullbackTangentMap (J := J) (J' := J') f g u v) := by
  have : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  have : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  rw [Bundle.Pullback.contMDiff_iff g (g.contMDiff.of_le hgr)]
  constructor
  · -- The base map is `C^r` because the embedding `g` reflects `C^r` regularity.
    have hvf : ContMDiff I J' r (v ∘ f) := fun x ↦
      ((hv x).of_le le_self_add).comp x (f.contMDiff.of_le hfr x)
    have hu : ContMDiff I I' r u :=
      (g.isSmoothEmbedding.of_le hgr).contMDiff_iff_comp.2 (h ▸ hvf)
    simp only [Pullback.proj_pullbackTangentMap]
    exact hu.comp (Bundle.contMDiff_proj ((f : M → N) *ᵖ (TangentSpace J)))
  · have hlift : ContMDiff (I.prod 𝓘(𝕜, V)) (J.prod 𝓘(𝕜, V)) r
        (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) => Pullback.lift f p) :=
      ((Bundle.Pullback.contMDiff_iff f (f.contMDiff.of_le hfr)).mp contMDiff_id).2
    exact fun p ↦ (((hv p.proj).contMDiffAt_tangentMap (X := Pullback.lift f p) le_rfl).comp p
      (hlift p)).congr_of_eventuallyEq (.of_forall (Pullback.lift_pullbackTangentMap h))

/-- A commuting square `v ∘ f = g ∘ u` between smooth embeddings induces a `C^r` map of their
intrinsic normal bundles as soon as the ambient map `v` is `C^(r + 1)` at each point `f x` of the
image of `f`, for instance on a neighbourhood of that image: only the germ of `v` at each `f x`
matters. -/
theorem contMDiff_normalBundleMap_of_contMDiffAt
    [IsManifold I (r + 1) M] [IsManifold J (r + 1) N]
    [IsManifold I' (r + 1) M'] [IsManifold J' (r + 1) N']
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' n' M' N')
    (hn : n ≠ 0) (hn' : n' ≠ 0) (hfn : r + 1 ≤ n) (hgn : r + 1 ≤ n')
    (hdim : Module.finrank 𝕜 P = Module.finrank 𝕜 V - Module.finrank 𝕜 E)
    (hdim' : Module.finrank 𝕜 P' = Module.finrank 𝕜 V' - Module.finrank 𝕜 E')
    {u : M → M'} {v : N → N'} (hv : ∀ x, ContMDiffAt J J' (r + 1) v (f x))
    (h : v ∘ f = g ∘ u) :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    ContMDiff (I.prod 𝓘(𝕜, P)) (I'.prod 𝓘(𝕜, P')) r
      (f.normalBundleMap (K := P) (K' := P') g hn hn' h) := by
  have : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  have : IsManifold I' 1 M' := .of_le (n := r + 1) le_add_self
  have : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceFiberBundle hn' hdim'
  rw [f.contMDiff_normalBundle_iff hn hfn hdim]
  convert (g.contMDiff_normalQuotientMap hn' hgn hdim').comp
    (contMDiff_pullbackTangentMap_of_contMDiffAt f g ((le_add_right le_rfl).trans hfn)
      ((le_add_right le_rfl).trans hgn) hv h) using 1
  funext p
  rw [comp_apply, comp_apply, Pullback.pullbackTangentMap_def]
  exact f.normalBundleMap_normalQuotientMap g hn hn' h p

end TauCeti.SmoothEmbedding

end
