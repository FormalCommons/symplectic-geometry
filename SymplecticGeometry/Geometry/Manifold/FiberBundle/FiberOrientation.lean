/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import SymplecticGeometry.Geometry.Manifold.FiberBundle.FiberDiffeomorph
import SymplecticGeometry.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Orientation.Family

/-!
# Orientation behaviour of the fibre maps of a diffeomorphism over the base

Let `A` and `A'` be `C^n` atlases, `n ≠ 0`, of maps `proj : M → B` and `proj' : M' → B` with the
same model fibre `F`, a preconnected finite-dimensional real manifold with an orientation `oF`, and
suppose that the coordinate changes of both atlases preserve `oF` (both have structure group
`Diffeomorph.orientationPreservingSubgroup _ oF`). Let `Φ : M ≃ₘ^n⟮IM, IM'⟯ M'` be a
diffeomorphism over the base, `proj' ∘ Φ = proj`. Over a point `b` of the base sets of
`A.trivAt b₀` and `A'.trivAt b₁`, the fibre map of `Φ` read through these two charts is the
diffeomorphism `v ↦ (A'.trivAt b₁ (Φ ((A.trivAt b₀).symm (b, v)))).2` of `F`
(`Bundle.Trivialization.fiberDiffeomorph`).

If `B` is preconnected, these fibre maps either all preserve `oF` at every point, or all reverse
it at every point. The argument has three steps:

* each fibre map is a diffeomorphism of the preconnected manifold `F`, so it preserves `oF`
  everywhere or reverses it everywhere
  (`IsLocalDiffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`);
* a change of charts composes the fibre map on both sides with coordinate changes
  (`Bundle.Trivialization.fiberDiffeomorph_eq_coordChangeDiffeomorph_trans` and
  `Bundle.Trivialization.fiberDiffeomorph_eq_trans_coordChangeDiffeomorph`), which preserve
  `oF` (`TauCeti.MapFiber.Atlas.HasStructureGroup.isOrientationPreservingAt_coordChange`), so
  the behaviour over `b` does not depend on the charts;
* over the base sets of the charts at a point `a`, the fibre maps form a jointly smooth family
  (`Bundle.Trivialization.contMDiffOn_snd_comp_symm`), so their behaviour is locally constant
  in the point of the base (Tau Ceti's
  `TauCeti.Manifold.Orientation.isLocallyConstant_isOrientationPreservingAt`), hence constant on
  the preconnected base.

## Main results

* `TauCeti.MapFiber.Atlas.HasStructureGroup.isOrientationPreservingAt_coordChange`: the
  coordinate changes of an atlas with structure group `Diffeomorph.orientationPreservingSubgroup`
  preserve the orientation at every point.
* `HasStructureGroup.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`:
  over a preconnected base, the fibre maps of a diffeomorphism over the base all preserve or all
  reverse the orientation of the fibre.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.1.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 15 (orientations).
-/

public section

open Bundle Filter Set TauCeti.Manifold.Orientation
open scoped Manifold Topology ContDiff

namespace TauCeti.MapFiber.Atlas

variable {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 1 F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners ℝ EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] {proj : M → B} {proj' : M' → B} {A : Atlas F proj} {A' : Atlas F proj'}
  {ι : Type*} [Fintype ι] {oF : Manifold.Orientation IF F ι}

/-- If the coordinate changes of an atlas `A` preserve the orientation `oF` of the fibre, then
the coordinate change from `A.trivAt b₀` to `A.trivAt b₁` over a point `b` of both base sets
preserves `oF` at every point. -/
theorem HasStructureGroup.isOrientationPreservingAt_coordChange {hn : n ≠ 0}
    (hH : A.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup hn oF)) {b₀ b₁ b : B}
    (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A.trivAt b₁).baseSet) (v : F) :
    IsOrientationPreservingAt oF oF ((A.trivAt b₀).coordChange (A.trivAt b₁) b) v := by
  obtain ⟨φ, hφ, hφe⟩ := hasStructureGroup_iff.1 hH b₀ b₁ b hb₀ hb₁
  rw [← hφe]
  exact Diffeomorph.mem_orientationPreservingSubgroup_iff.1 hφ v

variable [PreconnectedSpace F]

/-- The step of chart independence: over `b`, the fibre map read through any charts of `A` and
`A'` preserves `oF` everywhere if the one read through the charts at `b` does, and reverses it
everywhere otherwise. -/
private theorem forall_isOrientationPreservingAt_fiberDiffeomorph {hn : n ≠ 0}
    (hH : A.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup hn oF))
    (hH' : A'.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup hn oF))
    (hA : A.IsContMDiff n IB IF IM) (hA' : A'.IsContMDiff n IB IF IM')
    (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') (h : ∀ p, proj' (Φ p) = proj p) {b₀ b₁ b : B}
    (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :
    ((∀ v, IsOrientationPreservingAt oF oF ((A.trivAt b).fiberDiffeomorph (A'.trivAt b)
        (hA.isContMDiff_trivAt b) (hA'.isContMDiff_trivAt b) Φ h (A.mem_baseSet_trivAt b)
        (A'.mem_baseSet_trivAt b)) v) →
      ∀ v, IsOrientationPreservingAt oF oF ((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁)
        (hA.isContMDiff_trivAt b₀) (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁) v) ∧
    (¬(∀ v, IsOrientationPreservingAt oF oF ((A.trivAt b).fiberDiffeomorph (A'.trivAt b)
        (hA.isContMDiff_trivAt b) (hA'.isContMDiff_trivAt b) Φ h (A.mem_baseSet_trivAt b)
        (A'.mem_baseSet_trivAt b)) v) →
      ∀ v, IsOrientationReversingAt oF oF ((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁)
        (hA.isContMDiff_trivAt b₀) (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁) v) := by
  set g := (A.trivAt b).fiberDiffeomorph (A'.trivAt b) (hA.isContMDiff_trivAt b)
    (hA'.isContMDiff_trivAt b) Φ h (A.mem_baseSet_trivAt b) (A'.mem_baseSet_trivAt b)
  set c₀ := (A.trivAt b₀).coordChangeDiffeomorph (A.trivAt b) (hA.isContMDiff_trivAt b₀)
    (hA.isContMDiff_trivAt b) hb₀ (A.mem_baseSet_trivAt b)
  set c₁ := (A'.trivAt b).coordChangeDiffeomorph (A'.trivAt b₁) (hA'.isContMDiff_trivAt b)
    (hA'.isContMDiff_trivAt b₁) (A'.mem_baseSet_trivAt b) hb₁
  -- The fibre map through the charts at `b₀` and `b₁` is `c₁ ∘ g ∘ c₀`.
  have hcomp : ⇑((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁) (hA.isContMDiff_trivAt b₀)
      (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁) = (⇑c₁ ∘ ⇑g) ∘ ⇑c₀ := by
    rw [Trivialization.fiberDiffeomorph_eq_coordChangeDiffeomorph_trans (A.trivAt b) _
      (hA.isContMDiff_trivAt b) _ Φ h (A.mem_baseSet_trivAt b) hb₁,
      Trivialization.fiberDiffeomorph_eq_trans_coordChangeDiffeomorph (A.trivAt b)
      (A'.trivAt b) _ (hA'.isContMDiff_trivAt b) Φ h _ (A'.mem_baseSet_trivAt b)]
    rw [Diffeomorph.coe_trans, Diffeomorph.coe_trans]
  have hc₀ (w : F) : IsOrientationPreservingAt oF oF c₀ w := by
    rw [Trivialization.coe_coordChangeDiffeomorph]
    exact hH.isOrientationPreservingAt_coordChange hb₀ (A.mem_baseSet_trivAt b) w
  have hc₁ (w : F) : IsOrientationPreservingAt oF oF c₁ w := by
    rw [Trivialization.coe_coordChangeDiffeomorph]
    exact hH'.isOrientationPreservingAt_coordChange (A'.mem_baseSet_trivAt b) hb₁ w
  refine ⟨fun hg v ↦ ?_, fun hg v ↦ ?_⟩
  · rw [hcomp]
    exact ((hc₁ _).comp (hg _)).comp (hc₀ v)
  · have hr : ∀ w, IsOrientationReversingAt oF oF g w :=
      ((g.isLocalDiffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
        hn oF oF).resolve_left hg)
    rw [hcomp]
    exact ((hc₁ _).comp_reversing (hr _)).comp_preserving (hc₀ v)

/-- **The fibre maps of a diffeomorphism over a preconnected base all preserve or all reverse
the fibre orientation.** Let `A` and `A'` be `C^n` atlases, `n ≠ 0`, of `proj : M → B` and
`proj' : M' → B` with the same preconnected, finite-dimensional, oriented model fibre `(F, oF)`,
whose coordinate changes preserve `oF`, and let `Φ : M → M'` be a `C^n` diffeomorphism with
`proj' ∘ Φ = proj`. If `B` is preconnected, then either for all charts `A.trivAt b₀` and
`A'.trivAt b₁`, all points `b` of both base sets and all `v : F`, the fibre map
`w ↦ (A'.trivAt b₁ (Φ ((A.trivAt b₀).symm (b, w)))).2` preserves `oF` at `v`, or for all of them
it reverses `oF` at `v`. -/
theorem HasStructureGroup.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
    [IsManifold IB 1 B] [PreconnectedSpace B] {hn : n ≠ 0}
    (hH : A.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup hn oF))
    (hH' : A'.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup hn oF))
    (hA : A.IsContMDiff n IB IF IM) (hA' : A'.IsContMDiff n IB IF IM')
    (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') (h : ∀ p, proj' (Φ p) = proj p) :
    (∀ b₀ b₁ b, b ∈ (A.trivAt b₀).baseSet → b ∈ (A'.trivAt b₁).baseSet → ∀ v,
      IsOrientationPreservingAt oF oF
        (fun w ↦ (A'.trivAt b₁ (Φ ((A.trivAt b₀).toOpenPartialHomeomorph.symm (b, w)))).2) v) ∨
    (∀ b₀ b₁ b, b ∈ (A.trivAt b₀).baseSet → b ∈ (A'.trivAt b₁).baseSet → ∀ v,
      IsOrientationReversingAt oF oF
        (fun w ↦ (A'.trivAt b₁ (Φ ((A.trivAt b₀).toOpenPartialHomeomorph.symm (b, w)))).2) v) := by
  rcases isEmpty_or_nonempty F with hF | ⟨⟨v₀⟩⟩
  · exact .inl fun _ _ _ _ _ v ↦ isEmptyElim v
  -- The fibre map over `b` through the charts at `b`, and whether it preserves `oF` everywhere.
  let g (b : B) := (A.trivAt b).fiberDiffeomorph (A'.trivAt b) (hA.isContMDiff_trivAt b)
    (hA'.isContMDiff_trivAt b) Φ h (A.mem_baseSet_trivAt b) (A'.mem_baseSet_trivAt b)
  let Q (b : B) : Prop := ∀ v, IsOrientationPreservingAt oF oF (g b) v
  have hfib {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :
      (fun w ↦ (A'.trivAt b₁ (Φ ((A.trivAt b₀).toOpenPartialHomeomorph.symm (b, w)))).2) =
        ⇑((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁) (hA.isContMDiff_trivAt b₀)
          (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁) :=
    funext fun w ↦ (Trivialization.fiberDiffeomorph_apply ..).symm
  -- Over the base sets of the charts at `a`, whether `Q` holds is read off at `v₀` through the
  -- charts at `a`.
  have hQ {a b : B} (hb₀ : b ∈ (A.trivAt a).baseSet) (hb₁ : b ∈ (A'.trivAt a).baseSet) :
      Q b ↔ IsOrientationPreservingAt oF oF
        (fun w ↦ (A'.trivAt a (Φ ((A.trivAt a).toOpenPartialHomeomorph.symm (b, w)))).2) v₀ := by
    have hs := forall_isOrientationPreservingAt_fiberDiffeomorph hH hH' hA hA' Φ h hb₀ hb₁
    rw [hfib hb₀ hb₁]
    refine ⟨fun hq ↦ hs.1 hq v₀, fun hp ↦ by_contra fun hq ↦ ?_⟩
    exact not_isOrientationPreservingAt_and_isOrientationReversingAt _ _ _ _ ⟨hp, hs.2 hq v₀⟩
  -- `Q` is locally constant, since the fibre maps through the charts at `a` form a smooth family
  -- over the base sets of these charts.
  have hloc : IsLocallyConstant Q := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun a ↦ ?_
    let U : TopologicalSpace.Opens B :=
      ⟨(A.trivAt a).baseSet ∩ (A'.trivAt a).baseSet,
        (A.trivAt a).open_baseSet.inter (A'.trivAt a).open_baseSet⟩
    have ha : a ∈ U := ⟨A.mem_baseSet_trivAt a, A'.mem_baseSet_trivAt a⟩
    let G : U × F → F := fun q ↦
      (A'.trivAt a (Φ ((A.trivAt a).toOpenPartialHomeomorph.symm ((q.1 : B), q.2)))).2
    have hG : ContMDiff (IB.prod IF) IF 1 G := by
      refine ((Trivialization.contMDiffOn_snd_comp_symm (A.trivAt a) (A'.trivAt a)
        (hA.contMDiffOn_trivAt_symm a) (hA'.contMDiffOn_trivAt a) Φ.contMDiff h).comp_contMDiff
        (contMDiff_subtypeVal.prodMap contMDiff_id) fun q ↦ ⟨q.1.property, mem_univ _⟩).of_le ?_
      exact ENat.one_le_iff_ne_zero_withTop.mpr hn
    have hGd (q : U) : (mfderiv IF IF (fun y ↦ G (q, y)) v₀).IsInvertible := by
      have : (fun y ↦ G (q, y)) = ⇑((A.trivAt a).fiberDiffeomorph (A'.trivAt a)
          (hA.isContMDiff_trivAt a) (hA'.isContMDiff_trivAt a) Φ h q.property.1 q.property.2) :=
        hfib q.property.1 q.property.2
      rw [this]
      exact Diffeomorph.isInvertible_mfderiv _ hn
    have hev := (isLocallyConstant_isOrientationPreservingAt oF oF hG v₀ hGd).eventually_eq
      ⟨a, ha⟩
    rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨a, ha⟩, Filter.eventually_map]
    filter_upwards [hev] with q hq
    exact propext ((hQ q.property.1 q.property.2).trans (Iff.of_eq hq) |>.trans (hQ ha.1 ha.2).symm)
  by_cases hall : ∀ b, Q b
  · refine .inl fun b₀ b₁ b hb₀ hb₁ v ↦ ?_
    rw [hfib hb₀ hb₁]
    exact (forall_isOrientationPreservingAt_fiberDiffeomorph hH hH' hA hA' Φ h hb₀ hb₁).1
      (hall b) v
  · obtain ⟨c, hc⟩ := not_forall.1 hall
    refine .inr fun b₀ b₁ b hb₀ hb₁ v ↦ ?_
    rw [hfib hb₀ hb₁]
    refine (forall_isOrientationPreservingAt_fiberDiffeomorph hH hH' hA hA' Φ h hb₀ hb₁).2
      (fun hb ↦ hc ?_) v
    rwa [hloc.apply_eq_of_preconnectedSpace c b]

end TauCeti.MapFiber.Atlas

end
