/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms

/-!
# Smoothing a continuous family of vector-valued maps in its parameter

Let `K` be a Hausdorff σ-compact manifold with corners over a finite-dimensional real model, `r`
a smoothness order in `ℕ∞`, and `f : C(K, C^r⟮I, M; 𝓘(ℝ, V), V⟯)` a family of `C^r` maps into a
real normed space, continuous for the weak Whitney topology. The main result,
`ContinuousMap.exists_contMDiff_uncurry_approx_manifoldWeakWhitney`, replaces `f` by a family
`g` that is jointly `C^r` on `K × M`, agrees with `f` near a closed set `C` where `f` is jointly
`C^r` already, and is close to `f` along whole segments: given an open `O ⊆ K × C^r⟮…⟯`
around the graph of `f`, each `f k + t • (g k - f k)` with `t ∈ [0, 1]` stays in `O` over `k`.
Controlling the segments, and not only the values `g k`, is what a straight-line homotopy from
`f` to `g` needs.

The gluing step is `SmoothPartitionOfUnity.exists_contMDiff_uncurry_eq_finsum_smul`: families
that are jointly `C^r` near the supports of a smooth partition of unity `ρ` of `K` combine to
the family `k ↦ ∑ᶠ i, ρ i k • A i k`, jointly `C^r` and continuous for the weak Whitney topology.

## Proof

By Tau Ceti's `ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney` and
`ContMDiffMap.polynormableSpace_manifoldWeakWhitney`, the weak Whitney topology on
`C^r⟮I, M; 𝓘(ℝ, V), V⟯` is given by seminorms. On each compact `L n` of a compact exhaustion of
`K`, the tube lemma `IsCompact.exists_continuous_seminorm_forall_add_mem` gives a continuous
seminorm `q n` whose open unit ball, moved to `f k`, lies in the slice of `O` at every `k ∈ L n`.
At a point `k`, the convex set allowed is that ball for `n` the first index with `k ∈ L n`. Near
`C` the approximant is `f` itself; near any other `k₀` it is the slice `f k₀`, frozen in the
parameter, on the points `k` near `k₀` where `f k₀ - f k` is small for the finitely many
seminorms `q m` that can occur there. A smooth partition of unity of `K` subordinate to these
patches glues the approximants into `g`; each `g k - f k` is then a convex combination of points
of one ball, and so is every multiple `t • (g k - f k)` with `t ∈ [0, 1]`.

The gluing follows the proof of Mathlib's `exists_smooth_forall_mem_convex_of_local`, with a
locally convex target in place of a normed one and with smoothness jointly in a second variable.
The choice of local approximants (`f` itself near `C`, a constant elsewhere) and the form of the
statement relative to a closed set `C`, with `f` of class `C^r` near it, adapt the
proof of Mathlib's `Continuous.exists_contMDiff_approx_and_eqOn`.
Continuity of `g` into the weak Whitney topology is Tau Ceti's
`ContMDiff.continuous_manifoldWeakWhitney`, through `ContMDiffMap.manifoldWeakWhitneyCurry`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 2, §1 (the weak topology)
-/

public section

open Set Filter Topology Function
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace SmoothPartitionOfUnity

variable {ι : Type*} {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] {r : ℕ∞} [IsManifold IK r K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I r M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Gluing families of maps with a partition of unity of the parameter space.** Let `ρ` be a
smooth partition of unity of `K`, and `A i : K → C^r⟮I, M; 𝓘(ℝ, V), V⟯` families whose uncurried
maps are `C^r` at the points of `tsupport (ρ i) × M`. Then there is a family `g`, continuous for
the weak Whitney topology, with `g k = ∑ᶠ i, ρ i k • A i k` for every `k` and with `C^r`
uncurried map on `K × M`. -/
theorem exists_contMDiff_uncurry_eq_finsum_smul {s : Set K} (ρ : SmoothPartitionOfUnity ι IK K s)
    {A : ι → K → C^r⟮I, M; 𝓘(ℝ, V), V⟯}
    (hA : ∀ i, ∀ k ∈ tsupport (ρ i), ∀ x : M,
      ContMDiffAt (IK.prod I) 𝓘(ℝ, V) r (fun z : K × M ↦ A i z.1 z.2) (k, x)) :
    ∃ g : C(K, C^r⟮I, M; 𝓘(ℝ, V), V⟯),
      ContMDiff (IK.prod I) 𝓘(ℝ, V) r (fun z : K × M ↦ g z.1 z.2) ∧
      ∀ k, g k = ∑ᶠ i, ρ i k • A i k := by
  let G : K × M → V := fun z ↦ ∑ᶠ i, ρ i z.1 • A i z.1 z.2
  have hG : ContMDiff (IK.prod I) 𝓘(ℝ, V) r G := by
    refine contMDiff_finsum (fun i ↦ contMDiff_of_tsupport fun z hz ↦ ?_) ?_
    · have hz1 : z.1 ∈ tsupport (ρ i) := continuous_fst.closure_preimage_subset _
        (tsupport_smul_subset_left (fun z : K × M ↦ ρ i z.1) _ hz)
      exact (((ρ i).contMDiff.of_le (by exact_mod_cast le_top)).comp contMDiff_fst).contMDiffAt.smul
        (hA i z.1 hz1 z.2)
    · exact (ρ.locallyFinite.preimage_continuous continuous_fst).subset fun i ↦
        support_smul_subset_left (fun z : K × M ↦ ρ i z.1) _
  let g := ContMDiffMap.manifoldWeakWhitneyCurry ⟨G, hG⟩
  have hg_apply : ∀ k x, g k x = G (k, x) := fun k x ↦
    ContMDiffMap.manifoldWeakWhitneyCurry_apply _ k x
  refine ⟨g, ?_, fun k ↦ ?_⟩
  · convert hG using 1
    exact funext fun z ↦ hg_apply z.1 z.2
  ext x
  -- Evaluation at `x` is additive, and the sum has finitely many nonzero terms.
  let ev : C^r⟮I, M; 𝓘(ℝ, V), V⟯ →+ V :=
    (Pi.evalAddMonoidHom (fun _ : M ↦ V) x).comp ContMDiffMap.coeFnAddMonoidHom
  have hfin : (support fun i ↦ ρ i k • A i k).Finite :=
    (ρ.locallyFinite.point_finite k).subset (support_smul_subset_left (fun i ↦ ρ i k) _)
  have := map_finsum ev hfin
  simp only [ev, AddMonoidHom.coe_comp, Function.comp_apply, Pi.evalAddMonoidHom_apply,
    ContMDiffMap.coeFnAddMonoidHom_apply, ContMDiffMap.coe_smul, Pi.smul_apply] at this
  rw [hg_apply, this]

end SmoothPartitionOfUnity

namespace ContinuousMap

variable {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [IsManifold IK ∞ K] [T2Space K]
  [SigmaCompactSpace K] {r : ℕ∞}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I r M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Smoothing a continuous family of vector-valued maps in its parameter.** Let `K` be a
Hausdorff σ-compact manifold with corners over a finite-dimensional real model, `r : ℕ∞`, and
let `f : C(K, C^r⟮I, M; 𝓘(ℝ, V), V⟯)` be continuous for the weak Whitney topology, with
uncurried map `K × M → V` of class `C^r` on `U ×ˢ univ` for a neighbourhood `U` of a closed set
`C`. For every open `O ⊆ K × C^r⟮I, M; 𝓘(ℝ, V), V⟯` containing the graph of `f`, there is such
a family `g` with `C^r` uncurried map on `K × M`, equal to `f` on a neighbourhood of `C`, and with
`(k, f k + t • (g k - f k)) ∈ O` for every `k` and every `t ∈ [0, 1]`. -/
theorem exists_contMDiff_uncurry_approx_manifoldWeakWhitney
    (f : C(K, C^r⟮I, M; 𝓘(ℝ, V), V⟯)) {C U : Set K} (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C)
    (hfU : ContMDiffOn (IK.prod I) 𝓘(ℝ, V) r (fun p : K × M ↦ f p.1 p.2) (U ×ˢ univ))
    {O : Set (K × C^r⟮I, M; 𝓘(ℝ, V), V⟯)} (hO : IsOpen O) (hfO : ∀ k, (k, f k) ∈ O) :
    ∃ g : C(K, C^r⟮I, M; 𝓘(ℝ, V), V⟯),
      ContMDiff (IK.prod I) 𝓘(ℝ, V) r (fun p : K × M ↦ g p.1 p.2) ∧
      (∀ᶠ k in 𝓝ˢ C, g k = f k) ∧
      ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (k, f k + t • (g k - f k)) ∈ O := by
  have : LocallyCompactSpace K := Manifold.locallyCompact_of_finiteDimensional IK
  have : IsManifold IK r K := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  let L := CompactExhaustion.choice K
  -- On each compact `L n`, one continuous seminorm `q n` controls the slices of `O`.
  choose q hqc hqO using fun n ↦ (L.isCompact n).exists_continuous_seminorm_forall_add_mem ℝ
    f.continuous hO fun k _ ↦ hfO k
  -- `Q n` dominates `q m` for `m ≤ n`.
  let Q : ℕ → Seminorm ℝ C^r⟮I, M; 𝓘(ℝ, V), V⟯ := fun n ↦ (Finset.range (n + 1)).sup q
  have hQc : ∀ n, Continuous (Q n) := fun n ↦ Seminorm.continuous_finsetSup fun m _ ↦ hqc m
  have hqQ : ∀ {m n} (v : C^r⟮I, M; 𝓘(ℝ, V), V⟯), m ≤ n → q m v ≤ Q n v := fun v hmn ↦
    Seminorm.le_finset_sup_apply (Finset.mem_range.2 (Nat.lt_succ_of_le hmn))
  -- An open set `U₁ ⊇ C` whose closure lies where `f` is jointly `C^r`.
  have hCU : C ⊆ interior U := subset_interior_iff_mem_nhdsSet.2 hU
  obtain ⟨U₁, hU₁o, hCU₁, hU₁U⟩ := normal_exists_closure_subset hC isOpen_interior hCU
  -- The patches: `interior U` for `f` itself, and for the frozen slice `f k₀` the points `k`
  -- away from `closure U₁`, inside `interior (L (L.find k₀ + 1))`, with
  -- `Q (L.find k₀ + 1) (f k - f k₀) < 1`.
  let W : Option K → Set K := fun i ↦ i.elim (interior U) fun k₀ ↦
    (interior (L (L.find k₀ + 1)) ∩ {k | Q (L.find k₀ + 1) (f k - f k₀) < 1}) ∩ (closure U₁)ᶜ
  have hWo : ∀ i, IsOpen (W i) := by
    rintro (_ | k₀)
    · exact isOpen_interior
    · exact (isOpen_interior.inter (isOpen_lt ((hQc _).comp (f.continuous.sub continuous_const))
        continuous_const)).inter isClosed_closure.isOpen_compl
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IK isClosed_univ W hWo
    fun k _ ↦ by
      by_cases hk : k ∈ closure U₁
      · exact mem_iUnion.2 ⟨none, hU₁U hk⟩
      · exact mem_iUnion.2 ⟨some k, by
          simpa [W, hk] using L.subset_interior_succ _ (L.mem_find k)⟩
  -- The local approximants.
  let A : Option K → K → C^r⟮I, M; 𝓘(ℝ, V), V⟯ := fun i k ↦ i.elim (f k) f
  have hA : ∀ i, ∀ k ∈ tsupport (ρ i), q (L.find k) (A i k - f k) < 1 := by
    rintro (_ | k₀) k hk
    · simp [A]
    · obtain ⟨⟨hkL, hkQ⟩, -⟩ := hρ _ hk
      have hfind : L.find k ≤ L.find k₀ + 1 :=
        L.mem_iff_find_le.1 (interior_subset hkL)
      refine (hqQ _ hfind).trans_lt ?_
      simpa [A, ← map_neg_eq_map _ (f k - f k₀)] using hkQ
  have hAs : ∀ i, ∀ k ∈ tsupport (ρ i), ∀ x : M,
      ContMDiffAt (IK.prod I) 𝓘(ℝ, V) r (fun z : K × M ↦ A i z.1 z.2) (k, x) := by
    rintro (_ | k₀) k hk x
    · exact hfU.contMDiffAt (mem_of_superset ((isOpen_interior.prod isOpen_univ).mem_nhds
        (mk_mem_prod (hρ _ hk) (mem_univ x))) (prod_mono interior_subset subset_rfl))
    · exact ((f k₀).contMDiff.comp contMDiff_snd).contMDiffAt
  -- The glued family.
  obtain ⟨g, hg, hg_eq⟩ := ρ.exists_contMDiff_uncurry_eq_finsum_smul hAs
  have hgsum : ∀ k, g k - f k = ∑ᶠ i, ρ i k • (A i k - f k) := by
    intro k
    have hfin : ∀ φ : Option K → C^r⟮I, M; 𝓘(ℝ, V), V⟯,
        (support fun i ↦ ρ i k • φ i).Finite := fun φ ↦
      (ρ.locallyFinite.point_finite k).subset (support_smul_subset_left (fun i ↦ ρ i k) φ)
    simp only [smul_sub]
    rw [finsum_sub_distrib (hfin _) (hfin fun _ ↦ f k),
      ← finsum_smul' (ρ.locallyFinite.point_finite k), ρ.sum_eq_one (mem_univ k), one_smul,
      hg_eq]
  refine ⟨g, hg, ?_, fun k s hs ↦ hqO _ k (L.mem_find k) _ ?_⟩
  · filter_upwards [hU₁o.mem_nhdsSet.2 hCU₁] with k hk
    rw [← sub_eq_zero, hgsum k]
    refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    rcases i with _ | k₀
    · simp [A]
    · have : ρ (some k₀) k = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ (hρ _ h).2 (subset_closure hk)
      simp [this]
  · have hmem : g k - f k ∈ (q (L.find k)).ball 0 1 := by
      rw [hgsum k]
      exact ((q _).convex_ball 0 1).finsum_mem (fun _ ↦ ρ.nonneg _ _)
        (ρ.sum_eq_one (mem_univ k)) fun i hi ↦ by
          rw [Seminorm.mem_ball_zero]
          exact hA i k (subset_tsupport _ hi)
    simpa using ((q _).convex_ball 0 1).smul_mem_of_zero_mem ((q _).mem_ball_self one_pos) hmem hs

end ContinuousMap

end
