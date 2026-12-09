/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Immersion.Differential
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Analysis.Normed.Module.Ball.Homeomorph
import SymplecticGeometry.Topology.Maps.Embedding
import SymplecticGeometry.Dynamics.Flow.Stable

/-!
# Stable sets of a Weinstein structure as unions of isotropic discs

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff boundaryless manifold `M`, with flow `φ`,
and `p` a nondegenerate critical point of `f` of Morse index `m`. This file shows that the
stable set of `p` is the union of the images of countably many smooth embeddings of
`EuclideanSpace ℝ (Fin m)` into `M`, each sending `0` to `p` and pulling `ω` back to zero.
The images are not claimed to fit together into one embedded disc.

The embeddings are built from a local stable disc `ι` of `p`
(`SymplecticGeometry.IsWeinsteinStructure.exists_localStableDisc`) over the stable subspace `S`
of the linearization of `X` at `p`, which has dimension `m`
(`IsGradientLike.finrank_stableSubspace_eq_manifoldMorseIndex`). With a linear equivalence
`L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] S` and a radius `r` such that `L` maps the ball of
radius `r` into the ball on which `ι` is a disc, the map `d₀ = ι ∘ L ∘ u`, for `u` Mathlib's
diffeomorphism `OpenPartialHomeomorph.univBall 0 r` of the whole space onto that ball, is smooth,
with the left inverse `u⁻¹ ∘ L⁻¹ ∘ π` built from the left inverse `π` of the disc. This left
inverse is differentiable along `d₀`, so `d₀` is an immersion (Tau Ceti's
`ContMDiff.isImmersion_of_leftInverse`) and a topological embedding
(`Function.LeftInverse.isEmbedding_of_continuousOn`); its range covers the stable set near `p`
(`IsWeinsteinStructure.LocalStableDisc.exists_isOpen_stableSet_inter_subset_image_ball`).
The `j`-th embedding is `φ_{-j} ∘ d₀`, an embedding since `φ_{-j}` is a diffeomorphism
(`SymplecticGeometry.IsWeinsteinStructure.flowDiffeomorph`). Every point of the stable set is
`φ_{-j}` of a point of the stable set near `p`, for some natural number `j`
(`Flow.stableSet_subset_iUnion_image_inter`), so the stable set is the union of the images.
Each image lies in the stable set, which the flow preserves, so the embeddings pull `ω` back to
zero by `SymplecticGeometry.IsWeinsteinStructure.mpullback_eq_zero_of_range_subset_stableSet`.

## Main declarations

* `IsWeinsteinStructure.LocalStableDisc.exists_isSmoothEmbedding_euclideanSpace`:
  a local stable disc over a stable subspace of dimension `n` gives a smooth embedding of
  `EuclideanSpace ℝ (Fin n)` through `p` into the stable set, whose range contains the points of
  the stable set near `p`.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isSmoothEmbedding_iUnion_range_eq_stableSet`:
  the stable set of a nondegenerate critical point of index `m` is the union of the images of
  countably many isotropic smooth embeddings of `EuclideanSpace ℝ (Fin m)` through `p`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 11.13 (a), the isotropy of the stable manifolds of a Weinstein structure
-/

public section

open Function Manifold Metric Set Filter TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

namespace IsWeinsteinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
  (hW : IsWeinsteinStructure ω X f)

namespace LocalStableDisc

variable {hW} {p : M} {A : E →L[ℝ] E}

/-- **A local stable disc as an embedded Euclidean space.** Let `D` be a local stable disc of `p`
over the stable subspace of `A`, of dimension `n`. Then there is a smooth embedding `d` of
`EuclideanSpace ℝ (Fin n)` into `M` with `d 0 = p` and range in the stable set of `p`, whose range
contains every point of the stable set of `p` in some neighbourhood of `p`. -/
theorem exists_isSmoothEmbedding_euclideanSpace (D : hW.LocalStableDisc p A) {n : ℕ}
    (hn : Module.finrank ℝ A.stableSubspace = n) :
    ∃ d : EuclideanSpace ℝ (Fin n) → M,
      IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (⊤ : ℕ∞) d ∧ d 0 = p ∧
        range d ⊆ hW.flow.stableSet p ∧ ∃ O ∈ 𝓝 p, hW.flow.stableSet p ∩ O ⊆ range d := by
  set V := EuclideanSpace ℝ (Fin n)
  -- A linear equivalence `L` of `V` onto the stable subspace, and a radius `r` for which `L`
  -- maps the ball of radius `r` into the ball of the disc.
  let L : V ≃L[ℝ] A.stableSubspace :=
    ContinuousLinearEquiv.ofFinrankEq <| by rw [finrank_euclideanSpace_fin, hn]
  obtain ⟨r, hr, hrL⟩ := Metric.mem_nhds_iff.1 <|
    L.continuous.tendsto 0 (by rw [map_zero]; exact ball_mem_nhds 0 D.ρ_pos)
  set u := OpenPartialHomeomorph.univBall (0 : V) r
  have hu (v : V) : u v ∈ ball 0 r := by
    rw [← OpenPartialHomeomorph.range_univBall 0 hr]
    exact mem_range_self v
  have hLu (v : V) : L (u v) ∈ ball 0 D.ρ := hrL (hu v)
  -- The disc `d₀ = ι ∘ L ∘ u`, with the left inverse `g = u⁻¹ ∘ L⁻¹ ∘ π`.
  set d₀ : V → M := fun v ↦ D.ι (L (u v))
  set g : M → V := fun x ↦ u.symm (L.symm (D.π x))
  have hgd₀ : LeftInverse g d₀ := fun v ↦ by
    simp only [g, d₀, D.π_ι (hLu v), ContinuousLinearEquiv.symm_apply_apply]
    exact u.left_inv (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  have hsrc (v : V) : d₀ v ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source :=
    D.image_ball_subset_source ⟨_, hLu v, rfl⟩
  have hd₀ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) (⊤ : ℕ∞) d₀ := fun v ↦
    (D.contMDiffAt_ι _ (hLu v)).comp v
      ((L.contDiff.comp OpenPartialHomeomorph.contDiff_univBall).contMDiff.contMDiffAt)
  have hg (v : V) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) g (d₀ v) := by
    have h1 : L.symm (D.π (d₀ v)) = u v := by
      simp only [d₀, D.π_ι (hLu v), ContinuousLinearEquiv.symm_apply_apply]
    have h2 : DifferentiableAt ℝ u.symm (L.symm (D.π (d₀ v))) := by
      rw [h1]
      exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
        (isOpen_ball.mem_nhds (hu v))).differentiableAt one_ne_zero
    have hL : MDifferentiableAt 𝓘(ℝ, A.stableSubspace) 𝓘(ℝ, V) L.symm (D.π (d₀ v)) :=
      L.symm.differentiableAt.mdifferentiableAt
    exact h2.mdifferentiableAt.comp (d₀ v) (hL.comp (d₀ v) (D.mdifferentiableAt_π (hsrc v)))
  refine ⟨d₀, ⟨hd₀.isImmersion_of_leftInverse (by simp) hg hgd₀,
      hgd₀.isEmbedding_of_continuousOn hd₀.continuous
        fun _ ⟨v, hv⟩ ↦ hv ▸ (hg v).continuousAt.continuousWithinAt⟩,
    by simp [d₀, u], fun _ ⟨v, hv⟩ ↦ hv ▸ D.image_ball_subset_stableSet ⟨_, hLu v, rfl⟩, ?_⟩
  -- Near `p`, the points of the stable set are `ι z` with `L⁻¹ z` in the ball of radius `r`.
  obtain ⟨O, hO, hpO, hOι⟩ := D.exists_isOpen_stableSet_inter_subset_image_ball
  refine ⟨O ∩ ((centeredExtChartAt 𝓘(ℝ, E) p).source ∩ D.π ⁻¹' (L.symm ⁻¹' ball 0 r)),
    (hO.inter (D.contMDiffOn_π.continuousOn.isOpen_inter_preimage
      (centeredExtChartAt 𝓘(ℝ, E) p).open_source
      (isOpen_ball.preimage L.symm.continuous))).mem_nhds
    ⟨hpO, mem_centeredExtChartAt_source 𝓘(ℝ, E) p, by simpa using hr⟩, ?_⟩
  rintro x ⟨hx, hxO, -, hxπ⟩
  obtain ⟨z, hz, rfl⟩ := hOι ⟨hx, hxO⟩
  have hzr : L.symm z ∈ ball 0 r := by simpa [D.π_ι hz] using hxπ
  refine ⟨u.symm (L.symm z), ?_⟩
  have huz : u (u.symm (L.symm z)) = L.symm z :=
    u.right_inv (by rw [OpenPartialHomeomorph.univBall_target 0 hr]; exact hzr)
  simp only [d₀, huz, ContinuousLinearEquiv.apply_symm_apply]

end LocalStableDisc

/-- **Stable sets are unions of isotropic discs.** Let `(ω, X, f)` be a Weinstein structure on a
Hausdorff boundaryless manifold `M`, and `p` a nondegenerate critical point of `f` of Morse
index `m`. Then the stable set of `p` for the flow of `X` is the union of the ranges of a
sequence of smooth embeddings `d j` of `EuclideanSpace ℝ (Fin m)` into `M`, each with
`d j 0 = p` and pulling `ω` back to zero.

See [CieliebakEliashberg2012], Lemma 11.13 (a). -/
theorem exists_isSmoothEmbedding_iUnion_range_eq_stableSet {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    ∃ (d : ℕ → EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) → M)
      (hd : ∀ j, IsSmoothEmbedding
        𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) 𝓘(ℝ, E) (⊤ : ℕ∞) (d j)),
      (∀ j, d j 0 = p) ∧ (∀ j, SmoothForm.mpullback (d j) (hd j).contMDiff ω = 0) ∧
        ⋃ j, range (d j) = hW.flow.stableSet p := by
  set A : E →L[ℝ] E := sectionLinearization (F := E) 𝓘(ℝ, E) id X p with hA
  obtain ⟨D⟩ := hW.exists_localStableDisc hp hA
  obtain ⟨d₀, hemb₀, hd₀, hrange₀, O, hO, hOd₀⟩ := D.exists_isSmoothEmbedding_euclideanSpace <|
    hW.isGradientLike.finrank_stableSubspace_eq_manifoldMorseIndex hp
      (hW.mdifferentiableAt_field p) hA
  -- The embeddings `d j = φ_{-j} ∘ d₀`.
  set d : ℕ → EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) → M :=
    fun j v ↦ hW.flow (-j) (d₀ v)
  have hd (j : ℕ) :
      IsSmoothEmbedding (𝓡 manifoldMorseIndex 𝓘(ℝ, E) f p) 𝓘(ℝ, E) (⊤ : ℕ∞) (d j) := by
    have h := (hW.flowDiffeomorph (-j)).isSmoothEmbedding_comp (by simp) hemb₀
    rwa [show ⇑(hW.flowDiffeomorph (-j)) ∘ d₀ = d j from
      funext fun v ↦ hW.flowDiffeomorph_apply _ _] at h
  have hrange (j : ℕ) : range (d j) ⊆ hW.flow.stableSet p := by
    rintro _ ⟨v, rfl⟩
    exact (Flow.apply_mem_stableSet_iff _ _).2 (hrange₀ ⟨v, rfl⟩)
  refine ⟨d, hd, fun j ↦ ?_, fun j ↦ hW.mpullback_eq_zero_of_range_subset_stableSet hp _
    (hrange j), Subset.antisymm (iUnion_subset hrange) ?_⟩
  · simp only [d, hd₀]
    exact hW.flow_apply_of_mem_criticalPoints hp.mem_criticalPoints _
  · refine (Flow.stableSet_subset_iUnion_image_inter hO).trans (iUnion_mono fun j ↦ ?_)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, rfl⟩ := hOd₀ hy
    exact ⟨v, rfl⟩

end IsWeinsteinStructure

end SymplecticGeometry

end
