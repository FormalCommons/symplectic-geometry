/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.FiberDiffeomorph
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import TauCeti.Geometry.Manifold.Orientation.Preserving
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
  `Bundle.Trivialization.fiberDiffeomorph_eq_trans_coordChangeDiffeomorph`), which lie in the
  structure group (`TauCeti.MapFiber.Atlas.HasStructureGroup.coordChangeDiffeomorph_mem`), so
  whether the fibre map lies in the structure group does not depend on the charts
  (`TauCeti.MapFiber.Atlas.HasStructureGroup.fiberDiffeomorph_mem_iff`, for any structure group);
* over the base sets of the charts at a point `a`, the fibre maps form a jointly smooth family
  (`Bundle.Trivialization.contMDiffOn_snd_comp_symm`), so their behaviour is locally constant
  in the point of the base (Tau Ceti's
  `TauCeti.Manifold.Orientation.isLocallyConstant_isOrientationPreservingAt`), hence constant on
  the preconnected base.

## Main results

* `TauCeti.MapFiber.Atlas.HasStructureGroup.fiberDiffeomorph_mem_iff`: for atlases with
  structure group `H`, the fibre map of a diffeomorphism over the base, read through any charts
  over `b`, lies in `H` exactly when the one read through the charts at `b` does.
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

section StructureGroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] {proj : M → B} {proj' : M' → B} {A : Atlas F proj} {A' : Atlas F proj'}
  {H : Subgroup (F ≃ₘ^n⟮IF, IF⟯ F)}

/-- **Chart independence of the fibre maps.** Let `A` and `A'` be `C^n` atlases with structure
group `H`, and `Φ` a `C^n` diffeomorphism over the base. Over a point `b` of the base sets of
`A.trivAt b₀` and `A'.trivAt b₁`, the fibre map of `Φ` read through these charts lies in `H` if
and only if the one read through the charts at `b` does. -/
theorem HasStructureGroup.fiberDiffeomorph_mem_iff (hH : A.HasStructureGroup H)
    (hH' : A'.HasStructureGroup H) (hA : A.IsContMDiff n IB IF IM)
    (hA' : A'.IsContMDiff n IB IF IM') (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') (h : ∀ p, proj' (Φ p) = proj p)
    {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :
    (A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁) (hA.isContMDiff_trivAt b₀)
        (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁ ∈ H ↔
      (A.trivAt b).fiberDiffeomorph (A'.trivAt b) (hA.isContMDiff_trivAt b)
        (hA'.isContMDiff_trivAt b) Φ h (A.mem_baseSet_trivAt b) (A'.mem_baseSet_trivAt b) ∈ H := by
  rw [Trivialization.fiberDiffeomorph_eq_coordChangeDiffeomorph_trans (A.trivAt b) _
      (hA.isContMDiff_trivAt b) _ Φ h (A.mem_baseSet_trivAt b) hb₁,
    Trivialization.fiberDiffeomorph_eq_trans_coordChangeDiffeomorph (A.trivAt b)
      (A'.trivAt b) _ (hA'.isContMDiff_trivAt b) Φ h _ (A'.mem_baseSet_trivAt b),
    ← Diffeomorph.mul_def, ← Diffeomorph.mul_def,
    H.mul_mem_cancel_right (hH.coordChangeDiffeomorph_mem hA hb₀ (A.mem_baseSet_trivAt b)),
    H.mul_mem_cancel_left (hH'.coordChangeDiffeomorph_mem hA' (A'.mem_baseSet_trivAt b) hb₁)]

end StructureGroup

variable {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 1 F] [PreconnectedSpace F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners ℝ EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] {proj : M → B} {proj' : M' → B} {A : Atlas F proj} {A' : Atlas F proj'}
  {ι : Type*} [Fintype ι] {oF : Manifold.Orientation IF F ι}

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
  -- Whether the fibre map over `b` through the charts at `b` preserves `oF`.
  obtain ⟨Q, hQdef⟩ : ∃ Q : B → Prop, ∀ b, Q b ↔ (A.trivAt b).fiberDiffeomorph (A'.trivAt b)
      (hA.isContMDiff_trivAt b) (hA'.isContMDiff_trivAt b) Φ h (A.mem_baseSet_trivAt b)
      (A'.mem_baseSet_trivAt b) ∈ Diffeomorph.orientationPreservingSubgroup hn oF :=
    ⟨_, fun _ ↦ Iff.rfl⟩
  have hfib {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :
      (fun w ↦ (A'.trivAt b₁ (Φ ((A.trivAt b₀).toOpenPartialHomeomorph.symm (b, w)))).2) =
        ⇑((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁) (hA.isContMDiff_trivAt b₀)
          (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁) :=
    funext fun w ↦ (Trivialization.fiberDiffeomorph_apply ..).symm
  -- Each fibre map preserves `oF` everywhere or reverses it everywhere.
  have hdi {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :=
    IsLocalDiffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
      (Diffeomorph.isLocalDiffeomorph ((A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁)
        (hA.isContMDiff_trivAt b₀) (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁)) hn oF oF
  -- Over `b`, the fibre map through any charts preserves `oF` everywhere exactly when `Q b`.
  have hQ {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :
      Q b ↔ ∀ v, IsOrientationPreservingAt oF oF
        (fun w ↦ (A'.trivAt b₁ (Φ ((A.trivAt b₀).toOpenPartialHomeomorph.symm (b, w)))).2) v := by
    rw [hQdef, hfib hb₀ hb₁, ← Diffeomorph.mem_orientationPreservingSubgroup_iff (hn := hn),
      hH.fiberDiffeomorph_mem_iff hH' hA hA' Φ h hb₀ hb₁]
  -- It does so as soon as it preserves `oF` at `v₀`.
  have hQ₀ {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet) (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :
      Q b ↔ IsOrientationPreservingAt oF oF
        (fun w ↦ (A'.trivAt b₁ (Φ ((A.trivAt b₀).toOpenPartialHomeomorph.symm (b, w)))).2) v₀ := by
    rw [hQ hb₀ hb₁, hfib hb₀ hb₁]
    refine ⟨fun hp ↦ hp v₀, fun hp ↦ (hdi hb₀ hb₁).resolve_right fun hr ↦ ?_⟩
    exact not_isOrientationPreservingAt_and_isOrientationReversingAt _ _ _ _ ⟨hp, hr v₀⟩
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
    exact propext ((hQ₀ q.property.1 q.property.2).trans (Iff.of_eq hq) |>.trans
      (hQ₀ ha.1 ha.2).symm)
  by_cases hall : ∀ b, Q b
  · exact .inl fun b₀ b₁ b hb₀ hb₁ ↦ (hQ hb₀ hb₁).1 (hall b)
  · obtain ⟨c, hc⟩ := not_forall.1 hall
    refine .inr fun b₀ b₁ b hb₀ hb₁ ↦ ?_
    rw [hfib hb₀ hb₁]
    refine (hdi hb₀ hb₁).resolve_left fun hp ↦ hc ?_
    rw [hloc.apply_eq_of_preconnectedSpace c b, hQ hb₀ hb₁, hfib hb₀ hb₁]
    exact hp

end TauCeti.MapFiber.Atlas

end
