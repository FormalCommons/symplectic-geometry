/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# The Vietoris topology on `NonemptyCompacts`: continuity of images, Hausdorff distance

Let `F : X → α → β` be continuous on `S ×ˢ K`, with `K` compact. Then a family of nonempty
compact sets `G : X → NonemptyCompacts β` with `G x = F x '' K` for `x ∈ S` is continuous on `S`
for the Vietoris topology (`TopologicalSpace.NonemptyCompacts.continuousOn_of_coe_eq_image`).
The proof restricts to the subtypes `S` and `K` and applies Mathlib's
`Continuous.nonemptyCompacts_map'` to the constant family `⊤ : NonemptyCompacts K`. When `β` is
an emetric space, the Vietoris topology is the topology of the Hausdorff distance.

More generally, for any pseudo-emetric on a topological space `Y` that induces its topology, the
neighbourhoods of a nonempty compact set in the Vietoris topology are those of the Hausdorff
edistance (`TopologicalSpace.NonemptyCompacts.nhds_eq_comap_hausdorff`,
`TopologicalSpace.NonemptyCompacts.hasBasis_nhds_hausdorffEDist`), from Mathlib's
`IsCompact.nhds_hausdorff_eq_nhds_vietoris`. The metric is an explicit argument, so that this
applies to a space whose topology is not given by a metric instance.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace TopologicalSpace.NonemptyCompacts

variable {X α β : Type*} [TopologicalSpace X] [TopologicalSpace α] [TopologicalSpace β]

/-- Let `F : X → α → β` be continuous on `S ×ˢ K`, with `K` compact. A family `G` of nonempty
compact sets with `G x = F x '' K` for `x ∈ S` is continuous on `S`. -/
theorem continuousOn_of_coe_eq_image {F : X → α → β} {K : Set α} {S : Set X}
    {G : X → NonemptyCompacts β} (hK : IsCompact K)
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ K))
    (hG : ∀ x ∈ S, (G x : Set β) = F x '' K) : ContinuousOn G S := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · intro x hx
    simpa [hG x hx] using (G x).nonempty
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := ⟨⟨a, ha⟩⟩
  have hg : Continuous (Function.uncurry fun (x : S) (k : K) ↦ F x k) :=
    hF.comp_continuous (f := fun p : S × K ↦ ((p.1 : X), (p.2 : α))) (by fun_prop)
      fun p ↦ ⟨p.1.property, p.2.property⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert (continuous_const (y := (⊤ : NonemptyCompacts K))).nonemptyCompacts_map' hg using 1
  ext x : 1
  apply NonemptyCompacts.ext
  simp [hG x x.property, ← image_eq_range]

section Hausdorff

variable {Y : Type*}

/-- **The Vietoris topology is the topology of the Hausdorff edistance.** For any pseudo-emetric
`d` on `Y` that induces its topology, the neighbourhoods of a nonempty compact set `K` are the
preimages of the neighbourhoods of `K` for the Hausdorff edistance of `d`
(`PseudoEMetricSpace.hausdorff`). The metric is a parameter, so that the statement holds for every
metric that induces a given topology. -/
theorem nhds_eq_comap_hausdorff [t : TopologicalSpace Y] (d : PseudoEMetricSpace Y)
    (h : d.toUniformSpace.toTopologicalSpace = t) (K : NonemptyCompacts Y) :
    𝓝 K = comap (↑) (@nhds (Set Y)
      (@PseudoEMetricSpace.hausdorff Y d).toUniformSpace.toTopologicalSpace K) := by
  subst h
  rw [@nhds_induced _ _ (.vietoris Y),
    @IsCompact.nhds_hausdorff_eq_nhds_vietoris _ d.toUniformSpace _ K.isCompact]

/-- For any pseudo-emetric `d` on `Y` that induces its topology, the neighbourhoods of a nonempty
compact set `K` have a basis of the sets of `L` at Hausdorff edistance less than `ε` from `K`, for
`ε > 0`. -/
theorem hasBasis_nhds_hausdorffEDist [t : TopologicalSpace Y] (d : PseudoEMetricSpace Y)
    (h : d.toUniformSpace.toTopologicalSpace = t) (K : NonemptyCompacts Y) :
    (𝓝 K).HasBasis (fun ε : ℝ≥0∞ ↦ 0 < ε) fun ε ↦ {L | @hausdorffEDist Y d L K < ε} := by
  rw [nhds_eq_comap_hausdorff d h]
  let := @PseudoEMetricSpace.hausdorff Y d
  -- The edistance of `PseudoEMetricSpace.hausdorff` is `hausdorffEDist` by definition.
  exact (nhds_basis_eball (x := (K : Set Y))).comap _

end Hausdorff

end TopologicalSpace.NonemptyCompacts

end
