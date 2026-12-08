/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Topology.VectorBundle.Trivialization
import SymplecticGeometry.Geometry.Manifold.Submersion.Family
import SymplecticGeometry.Topology.Order.NhdsSet

/-!
# Transversality to the zero section is open in a family of sections

Let `E' → X` be a vector bundle whose fibre `F'` is finite-dimensional, over a complete field, and
let `s : N → Π x, E' x` be a family of sections, parametrized by a manifold `N`, that is jointly
`C¹` as a map `N × X → TotalSpace F' E'`. The pairs `(a, x)` such that `s a` is transverse to the
zero section at `x`, that is, `s a x = 0` implies that the linearization
`TauCeti.sectionLinearization J id (s a) x` is onto, form an open subset of `N × X`
(`SymplecticGeometry.isOpen_setOf_eq_zero_imp_surjective_sectionLinearization`).

Near a point `(a₀, x₀)`, read the family in the trivialization `e` of `E'` at `x₀`: this gives a
jointly `C¹` family of maps `X → F'`. At a zero, the linearization is onto exactly when the
differential of that reading is (Tau Ceti's `TauCeti.surjective_sectionLinearization_iff`), and
surjective differentials persist in `C¹` families (`ContMDiffAt.eventually_surjective_mfderiv`).
Away from the zero set there is nothing to prove, and the zero set is closed since `e` is
injective on each fibre of its base set (Tau Ceti's
`Bundle.Trivialization.snd_apply_eq_zero_iff`).

For a compact `X` and a family over `ℝ` that is transverse at every time of `[a, b]`, the times
of transversality form an open set (Mathlib's `IsCompact.eventually_forall_of_forall_eventually`),
so they contain `(a - δ, b + δ)` for some `δ > 0`
(`SymplecticGeometry.exists_pos_forall_surjective_sectionLinearization`).

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 3
-/

public section

open Bundle Filter Function Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 V G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J 1 X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {E' : X → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module 𝕜 (E' x)] [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E']
  [VectorBundle 𝕜 F' E']

/-- **Transversality to the zero section is open in a `C¹` family of sections.** For a family
`s` of sections of a vector bundle with finite-dimensional fibre, parametrized by a manifold `N`
and jointly `C¹` on `N × X`, the pairs `(a, x)` at which `s a x = 0` implies that the
linearization of `s a` at `x` is onto form an open subset of `N × X`. -/
theorem isOpen_setOf_eq_zero_imp_surjective_sectionLinearization {s : N → Π x, E' x}
    (hsm : ContMDiff (IN.prod J) (J.prod 𝓘(𝕜, F')) 1
      fun p : N × X ↦ TotalSpace.mk' F' p.2 (s p.1 p.2)) :
    IsOpen {p : N × X | s p.1 p.2 = 0 →
      Surjective (sectionLinearization (F := F') J id (s p.1) p.2)} := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  -- The fibre coordinates of the family in the trivialization at `p.2`.
  set e := trivializationAt F' E' p.2
  have hf : ContMDiffAt (IN.prod J) 𝓘(𝕜, F') 1
      (uncurry fun a y ↦ (e ⟨id y, s a y⟩).2) p :=
    (contMDiffAt_totalSpace_iff.1 (hsm p)).2
  have hbase : ∀ᶠ q : N × X in 𝓝 p, q.2 ∈ e.baseSet :=
    continuousAt_snd.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F' E' p.2))
  have hdiff : ∀ᶠ q : N × X in 𝓝 p,
      MDifferentiableAt J 𝓘(𝕜, F') (fun y ↦ (e ⟨id y, s q.1 y⟩).2) q.2 := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf] with q hq
    exact (hq.comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  -- At a zero in the base set of `e`, transversality is the surjectivity of the differential of
  -- the fibre coordinates.
  have hiff (q : N × X) (hq : q.2 ∈ e.baseSet)
      (hqd : MDifferentiableAt J 𝓘(𝕜, F') (fun y ↦ (e ⟨id y, s q.1 y⟩).2) q.2)
      (hq0 : s q.1 q.2 = 0) :
      Surjective (sectionLinearization (F := F') J id (s q.1) q.2) ↔
        Surjective (mfderiv J 𝓘(𝕜, F') (fun y ↦ (e ⟨id y, s q.1 y⟩).2) q.2) := by
    rw [surjective_sectionLinearization_iff (e := e) continuousAt_id hq hqd hq0, mvfderiv,
      ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, EquivLike.comp_surjective]
  by_cases h0 : s p.1 p.2 = 0
  · have hsurj := (hiff p (FiberBundle.mem_baseSet_trivializationAt F' E' p.2)
      hdiff.self_of_nhds h0).1 (hp h0)
    filter_upwards [hf.eventually_surjective_mfderiv le_rfl hsurj, hbase, hdiff]
      with q hq hqb hqd hq0
    exact (hiff q hqb hqd hq0).2 hq
  · -- Off the zero set, the fibre coordinates do not vanish nearby.
    have hne : (e ⟨p.2, s p.1 p.2⟩).2 ≠ 0 := fun h ↦ h0 <|
      (e.snd_apply_eq_zero_iff 𝕜 (FiberBundle.mem_baseSet_trivializationAt F' E' p.2)).1 h
    filter_upwards [hf.continuousAt.eventually_ne hne, hbase] with q hq hqb hq0
    exact absurd ((e.snd_apply_eq_zero_iff 𝕜 (v := ⟨q.2, s q.1 q.2⟩) hqb).2 hq0) hq

end Field

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J 1 X]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {E' : X → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E']
  [VectorBundle ℝ F' E']

/-- **A family transverse on `[a, b]` stays transverse on a larger open interval.** For a compact
`X` and a family `s` of sections over `ℝ`, jointly `C¹` on `ℝ × X`, such that `s t` is transverse
to the zero section at every time `t ∈ [a, b]`, there is `δ > 0` such that `s t` is transverse
to the zero section at every time `t ∈ (a - δ, b + δ)`. -/
theorem exists_pos_forall_surjective_sectionLinearization [CompactSpace X]
    {s : ℝ → Π x, E' x}
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F')) 1
      fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (s p.1 p.2)) {a b : ℝ}
    (hs : ∀ t ∈ Icc a b, ∀ x, s t x = 0 →
      Surjective (sectionLinearization (F := F') J id (s t) x)) :
    ∃ δ > 0, ∀ t ∈ Ioo (a - δ) (b + δ), ∀ x, s t x = 0 →
      Surjective (sectionLinearization (F := F') J id (s t) x) := by
  set U := {p : ℝ × X | s p.1 p.2 = 0 →
    Surjective (sectionLinearization (F := F') J id (s p.1) p.2)}
  have hU : IsOpen U := isOpen_setOf_eq_zero_imp_surjective_sectionLinearization hsm
  -- The times of transversality form an open set, since `X` is compact.
  have hW : IsOpen {t : ℝ | ∀ x, (t, x) ∈ U} := by
    refine isOpen_iff_eventually.2 fun t ht ↦ ?_
    simpa only [mem_univ, forall_const, mem_ofPred_eq] using
      isCompact_univ.eventually_forall_of_forall_eventually (P := fun t x ↦ (t, x) ∈ U)
        fun x _ ↦ hU.mem_nhds (ht x)
  exact hW.exists_pos_Ioo_subset_of_Icc_subset hs

end Real

end SymplecticGeometry

end
