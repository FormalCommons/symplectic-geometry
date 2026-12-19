/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Extending an orientation of a vector bundle from a dense subset of the base

Let `E` be a real vector bundle over `B`, and let `s` be a dense subset of `B` such that every
point `b` has arbitrarily small open neighbourhoods `V` with `V ∩ s` preconnected, as the interior
of a manifold with boundary has. A family of orientations of the fibres over `s` that is locally
constant along `s`, when read in the trivializations of the atlas, is the restriction of an
orientation of `E`.

At a point `b`, read the family over `V ∩ s` in the trivialization at `b`, for such a `V` inside
its base set: it is locally constant there, hence constant, since `V ∩ s` is preconnected. The
fibre orientation over `b` is the one with that reading. It is locally constant, since near `b`
it is read, at a point `x`, through a point of `s` that is close to `x` and lies in the
neighbourhoods chosen at `x` and at `b`. The step from local constancy to constancy on a
preconnected set follows Tau Ceti's
`TauCeti.VectorBundleOrientation.mapOrientation_eq_of_isPreconnected`, and the change of
trivialization that of
`Bundle.Trivialization.eventually_mapOrientation_eq_of_eventually`, both for a family that is
given only over `s`.

## Main results

* `TauCeti.VectorBundleOrientation.exists_forall_eq_of_dense`: a family of fibre orientations
  over `s`, locally constant along `s`, is the restriction of an orientation of the bundle.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Graduate Texts in
  Mathematics 218, Springer (2013), Chapter 15 (continuous pointwise orientations).
-/

public section

open Bundle Filter Module Set
open scoped Topology

namespace TauCeti.VectorBundleOrientation

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι]

/-- A family of fibre orientations that is locally constant along `s` near each of its points,
read in the preferred trivialization there, is so in any trivialization of the atlas. -/
private theorem eventually_mapOrientation_eq_of_mem (hι : Fintype.card ι = finrank ℝ F)
    {s : Set B} {τ : ∀ b, Orientation ℝ (E b) ι}
    (hτ : ∀ b ∈ s, ∀ᶠ x in 𝓝 b, x ∈ s → ∀ hx : x ∈ (trivializationAt F E b).baseSet,
      (trivializationAt F E b).mapOrientation ι hx (τ x) =
        (trivializationAt F E b).mapOrientation ι (FiberBundle.mem_baseSet_trivializationAt' b)
          (τ b))
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] {b : B} (hbs : b ∈ s)
    (hb : b ∈ e.baseSet) :
    ∀ᶠ x in 𝓝 b, x ∈ s → ∀ hx : x ∈ e.baseSet,
      e.mapOrientation ι hx (τ x) = e.mapOrientation ι hb (τ b) := by
  have hb₀ := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
  filter_upwards [hτ b hbs, (trivializationAt F E b).open_baseSet.mem_nhds hb₀,
    (trivializationAt F E b).eventually_mapOrientation_symm_eq hι e hb₀ hb
      ((trivializationAt F E b).mapOrientation ι hb₀ (τ b))] with x hx hxe hsymm hxs hx'
  have h := hsymm hxe hx'
  rwa [Equiv.symm_apply_apply, ← hx hxs hxe, Equiv.symm_apply_apply] at h

/-- Under the hypothesis of `eventually_mapOrientation_eq_of_mem`, the family is read as a single
orientation of the model fibre on a preconnected part of `s` inside the base set of a
trivialization of the atlas. -/
private theorem mapOrientation_eq_of_isPreconnected_inter (hι : Fintype.card ι = finrank ℝ F)
    {s : Set B} {τ : ∀ b, Orientation ℝ (E b) ι}
    (hτ : ∀ b ∈ s, ∀ᶠ x in 𝓝 b, x ∈ s → ∀ hx : x ∈ (trivializationAt F E b).baseSet,
      (trivializationAt F E b).mapOrientation ι hx (τ x) =
        (trivializationAt F E b).mapOrientation ι (FiberBundle.mem_baseSet_trivializationAt' b)
          (τ b))
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] {V : Set B}
    (hV : IsPreconnected (V ∩ s)) (hVe : V ⊆ e.baseSet) {x y : B} (hx : x ∈ V ∩ s)
    (hy : y ∈ V ∩ s) :
    e.mapOrientation ι (hVe hx.1) (τ x) = e.mapOrientation ι (hVe hy.1) (τ y) := by
  have := Subtype.preconnectedSpace hV
  have hlc : IsLocallyConstant fun z : ↥(V ∩ s) ↦ e.mapOrientation ι (hVe z.property.1) (τ z) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦
      ((continuous_subtypeVal.tendsto z).eventually
        (eventually_mapOrientation_eq_of_mem hι hτ e z.property.2 (hVe z.property.1))).mono
        fun w hw ↦ hw w.property.2 (hVe w.property.1)
  exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- **Extending a bundle orientation from a dense subset.** Let `s` be a dense subset of the base
such that every point `b` has arbitrarily small open neighbourhoods `V` with `V ∩ s`
preconnected. Let `τ b` be an orientation of the fibre over each `b`, such that near each point of
`s` the orientations `τ x` at the points `x` of `s`, read in the preferred trivialization, agree.
Then some orientation of the bundle agrees with `τ` at every point of `s`. The values of `τ` off
`s` play no role. -/
theorem exists_forall_eq_of_dense (hι : Fintype.card ι = finrank ℝ F) {s : Set B}
    (hs : Dense s) (hloc : ∀ b, ∀ N ∈ 𝓝 b, ∃ V ⊆ N, IsOpen V ∧ b ∈ V ∧ IsPreconnected (V ∩ s))
    (τ : ∀ b, Orientation ℝ (E b) ι)
    (hτ : ∀ b ∈ s, ∀ᶠ x in 𝓝 b, x ∈ s → ∀ hx : x ∈ (trivializationAt F E b).baseSet,
      (trivializationAt F E b).mapOrientation ι hx (τ x) =
        (trivializationAt F E b).mapOrientation ι (FiberBundle.mem_baseSet_trivializationAt' b)
          (τ b)) :
    ∃ o : VectorBundleOrientation F E ι, ∀ b ∈ s, o b = τ b := by
  let e : B → Trivialization F (π F E) := fun b ↦ trivializationAt F E b
  have he : ∀ b, b ∈ (e b).baseSet := fun b ↦ FiberBundle.mem_baseSet_trivializationAt' b
  -- At each point `b`, an open neighbourhood `V b` inside the base set of `e b` with
  -- `V b ∩ s` preconnected, and a point `p b` of `V b ∩ s`.
  choose V hVe hVo hbV hVc using fun b ↦ hloc b _ ((e b).open_baseSet.mem_nhds (he b))
  choose p hp using fun b ↦ hs.inter_open_nonempty (V b) (hVo b) ⟨b, hbV b⟩
  -- The reading of `τ` on `V b ∩ s` in `e b`.
  let c : B → Orientation ℝ F ι := fun b ↦ (e b).mapOrientation ι (hVe b (hp b).1) (τ (p b))
  have hc : ∀ b, ∀ y (hy : y ∈ V b ∩ s), (e b).mapOrientation ι (hVe b hy.1) (τ y) = c b :=
    fun b y hy ↦ mapOrientation_eq_of_isPreconnected_inter hι hτ (e b) (hVc b) (hVe b) hy (hp b)
  let σ : ∀ b, Orientation ℝ (E b) ι := fun b ↦ ((e b).mapOrientation ι (he b)).symm (c b)
  have hσ : ∀ b, (e b).mapOrientation ι (he b) (σ b) = c b := fun b ↦ Equiv.apply_symm_apply _ _
  refine ⟨⟨σ, fun b ↦ ?_⟩, fun b hb ↦ ?_⟩
  · -- Near `b`, at a point `x` of `V b`, the reading of `σ x` in `e b` is that of `τ` at a point
    -- of `s` near `x`, which lies in `V x` and `V b`.
    filter_upwards [(hVo b).mem_nhds (hbV b)] with x hx hx'
    -- The goal names the trivialization `trivializationAt F E b`; restate it with its local name
    -- `e b`, which the hypotheses use.
    change (e b).mapOrientation ι hx' (σ x) = (e b).mapOrientation ι (he b) (σ b)
    rw [hσ]
    obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1
      ((e x).eventually_mapOrientation_symm_eq hι (e b) (he x) hx' (c x))
    obtain ⟨y, ⟨⟨hyW, hyx⟩, hyb⟩, hys⟩ :=
      hs.inter_open_nonempty _ ((hWo.inter (hVo x)).inter (hVo b)) ⟨x, ⟨hxW, hbV x⟩, hx⟩
    have hyτ : ((e x).mapOrientation ι (hVe x hyx)).symm (c x) = τ y := by
      rw [Equiv.symm_apply_eq, hc x y ⟨hyx, hys⟩]
    rw [← hWsub hyW (hVe x hyx) (hVe b hyb), hyτ, hc b y ⟨hyb, hys⟩]
  · -- The orientation built here evaluates to its field `σ`; `rw [coe_mk]` does not match the
    -- coercion of the structure in this form.
    change ((e b).mapOrientation ι (he b)).symm (c b) = τ b
    rw [Equiv.symm_apply_eq, ← hc b b ⟨hbV b, hb⟩]

end TauCeti.VectorBundleOrientation

end
