/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords

/-!
# The gluing through several boxes: a broken trajectory along the orbits of a chain

A chain `c` of `SymplecticGeometry.BoxChainData.pieceChains` whose pieces either stay on one orbit
or break at the critical point of their box runs along a broken trajectory between its ends `xs'`
and `ye'` (`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains`). This
file shows that this broken trajectory is determined by the orbits of the chain: on a level
strictly between `f ye'` and `f xs'` that is not a critical value, the orbits of the chain have at
most one point. So a broken trajectory from `xs'` to `ye'` whose points all lie on these orbits is
the record `SymplecticGeometry.BoxChainData.chainLevelPoints` of the chain.

## Main results

* `SymplecticGeometry.BoxChainData.eq_of_mem_chainOrbits_of_apply_eq_of_mem_pieceChains`: two
  points of `BoxChainData.chainOrbits c` on the same level, strictly between `f ye'` and `f xs'`
  and not a critical value of `f`, are equal.
* `SymplecticGeometry.BoxChainData.chainLevelPoints_eq_of_forall_mem_chainOrbits`: a family `u`
  of points of `BoxChainData.chainOrbits c` with `u i` on the level `lv i` is the record
  `BoxChainData.chainLevelPoints c` of the chain.
* `SymplecticGeometry.BoxChainData.chainLevelPoints_eq_of_mem_brokenTrajectorySpace`: in
  particular, so is a point `u` of `Flow.brokenTrajectorySpace` from `xs'` to `ye'` whose
  points lie in `BoxChainData.chainOrbits c`.

The first moves both points into the orbits of the chain with its broken ends replaced
(`SymplecticGeometry.BoxChainData.mem_chainOrbits_replaceEnds_of_mem_pieceChains`), which runs
along a broken trajectory from `xs'` to `ye'`, and two points of those orbits on such a level are
equal (`SymplecticGeometry.BoxChainData.eq_of_mem_chainOrbits_of_apply_eq`).

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf) {n : ℕ}

/-- **The orbits of a chain meet a level between its ends at most once.** Let `c` be a chain
through `n + 1` boxes along any piece sets (`BoxChainData.pieceChains`), under the hypotheses of
`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains`: its boxes sit at
critical points, its pieces of nonzero box parameter are pieces of their boxes, its pieces of box
parameter `0` break at the critical point of their box, and it starts in the unstable set of `xs`
unless it is broken at its first box (`bs`) and ends in the stable set of `ye` unless it is broken
at its last box (`be`). Put `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, and
`ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Then two points of
`BoxChainData.chainOrbits c` on a level `v` strictly between `f ye'` and `f xs'` that is not a
critical value of `f` are equal. -/
theorem eq_of_mem_chainOrbits_of_apply_eq_of_mem_pieceChains (hΦ : D.ReadsFlow)
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    {c : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1))
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hseg : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 → ∃ (γ' : (D.B i).unstable → (D.B i).stable)
      (X : Set ((D.B i).stable × (D.B i).unstable)) (t : ℝ), 0 ≤ t ∧
        c.2.2 i ∈ D.segmentPieces i γ' X t)
    (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {bs be : Bool} (hbs : bs = true → c.2.1 0 = 0) (hbe : be = true → c.2.1 (Fin.last n) = 0)
    {xs ye : M} (hxs : bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs)
    (hye : be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
    {v : ℝ} (hv : v ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hvc : ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ v) {m m' : M} (hm : m ∈ D.chainOrbits c)
    (hm' : m' ∈ D.chainOrbits c) (hfm : f m = v) (hfm' : f m' = v) :
    m = m' := by
  have hcrit₁ : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit 0
  have hcritₙ : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit (Fin.last n)
  -- Both points lie on the orbits of the chain with its broken ends replaced, which runs along a
  -- broken trajectory from `xs'` to `ye'`.
  exact D.eq_of_mem_chainOrbits_of_apply_eq
    (D.followsFlow_replaceEnds (D.followsFlow_of_mem_pieceChains hc) hcrit₁ bs be) (fun j ↦ hcrit j)
    (D.exists_negGradientFlow_eq_or_mem_replaceEnds hΦ hcrit₁ hcritₙ hseg hzero hbs hbe)
    (D.fst_replaceEnds_mem_unstableSet hcrit₁ be hxs)
    (D.chainEnd_replaceEnds_mem_stableSet hcritₙ bs hye) hvc
    (D.mem_chainOrbits_replaceEnds_of_mem_pieceChains hc hzero hbs hbe hm (by rwa [hfm]))
    (D.mem_chainOrbits_replaceEnds_of_mem_pieceChains hc hzero hbs hbe hm' (by rwa [hfm'])) hfm hfm'

/-- **A family on the orbits of a chain on the levels is its record.** Let `c` be a chain through
`n + 1` boxes under the hypotheses of
`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains`, between its ends
`xs'` (`D.c 1` if `bs`, `xs` otherwise) and `ye'` (`D.c (n + 1)` if `be`, `ye` otherwise), with no
level of `lv` strictly between `f ye'` and `f xs'` a critical value of `f`. If `u` is a family of
points of `BoxChainData.chainOrbits c` indexed by these levels, with `u i` on the level `lv i`,
then the points of `c` on the levels are those of `u`. -/
theorem chainLevelPoints_eq_of_forall_mem_chainOrbits (hΦ : D.ReadsFlow)
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    {c : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1))
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hseg : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 → ∃ (γ' : (D.B i).unstable → (D.B i).stable)
      (X : Set ((D.B i).stable × (D.B i).unstable)) (t : ℝ), 0 ≤ t ∧
        c.2.2 i ∈ D.segmentPieces i γ' X t)
    (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {bs be : Bool} (hbs : bs = true → c.2.1 0 = 0) (hbe : be = true → c.2.1 (Fin.last n) = 0)
    {xs ye : M} (hxs : bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs)
    (hye : be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
    {ι : Type*} {lv : ι → ℝ}
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    {u : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) → M}
    (hu : ∀ i, f (u i) = lv i) (huc : ∀ i, u i ∈ D.chainOrbits c) :
    D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) = u :=
  funext fun i ↦ D.chainLevelPoints_eq (huc i) (hu i) fun _ hm' hfm' ↦
    D.eq_of_mem_chainOrbits_of_apply_eq_of_mem_pieceChains hΦ hc hcrit hseg hzero hbs hbe hxs hye
      i.property (hlv i) hm' (huc i) hfm' (hu i)

/-- **A broken trajectory along the orbits of a chain is its record.** Let `c` be a chain through
`n + 1` boxes under the hypotheses of
`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains`, between its ends
`xs'` (`D.c 1` if `bs`, `xs` otherwise) and `ye'` (`D.c (n + 1)` if `be`, `ye` otherwise), with no
level of `lv` strictly between `f ye'` and `f xs'` a critical value of `f`. If `u` is a point of the
space of broken trajectories from `xs'` to `ye'` whose points all lie in
`BoxChainData.chainOrbits c`, then the points of `c` on the levels are those of `u`. -/
theorem chainLevelPoints_eq_of_mem_brokenTrajectorySpace (hΦ : D.ReadsFlow)
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    {c : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1))
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hseg : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 → ∃ (γ' : (D.B i).unstable → (D.B i).stable)
      (X : Set ((D.B i).stable × (D.B i).unstable)) (t : ℝ), 0 ≤ t ∧
        c.2.2 i ∈ D.segmentPieces i γ' X t)
    (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {bs be : Bool} (hbs : bs = true → c.2.1 0 = 0) (hbe : be = true → c.2.1 (Fin.last n) = 0)
    {xs ye : M} (hxs : bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs)
    (hye : be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
    {ι : Type*} {lv : ι → ℝ}
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    {u : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) → M}
    (hu : u ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
      (cond be (D.c (n + 1)) ye))
    (huc : ∀ i, u i ∈ D.chainOrbits c) :
    D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) = u :=
  D.chainLevelPoints_eq_of_forall_mem_chainOrbits hΦ hc hcrit hseg hzero hbs hbe hxs hye hlv
    (Flow.value_apply_eq_of_mem_brokenTrajectoryRecords (Flow.mem_brokenTrajectorySpace.1 hu).2)
    huc

end BoxChainData

end SymplecticGeometry

end
