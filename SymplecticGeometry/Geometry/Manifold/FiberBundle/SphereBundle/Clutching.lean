/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Flow
import SymplecticGeometry.Dynamics.Flow.Lyapunov
import SymplecticGeometry.Geometry.Manifold.Morse.BandFlow
import TauCeti.Topology.FiberBundle.Proper
import TauCeti.Topology.Maps.Proper.Basic
import SymplecticGeometry.Topology.FiberBundle.Trivialization

/-!
# Trivializations of bundles across bands of a function

Let `p : M → B` be a map with a smooth atlas `A` whose fibre `Z` is compact and whose structure
group `K` is open for the weak Whitney topology, such as `SymplecticGeometry.diffPlus` for an
oriented $S^2$-bundle (`SymplecticGeometry.isClopen_diffPlus`). This file proves the band step of
Milnor's handle induction for such bundles: a trivialization over a neighbourhood of the part
`{f ≤ a} \ ⋃ i, D i` of a sublevel set of a function `f` on a compact base gives one over a
neighbourhood of `{f ≤ b} \ ⋃ i, D i`, as long as `f` has no critical point in
`f⁻¹[a, b] \ ⋃ i, D i`. The sets `D i`, such as small discs around the local maxima of a Morse
function, are open, `f` exceeds a value `c i` on `D i` and is at most `c i` on its frontier. A
band that reaches the level of a local maximum has a critical value, inside the disc around that
maximum, so the hypothesis asks for no critical point outside the discs rather than for no
critical value.

The trivializations live on open subsets of `B` with the smooth structure of `B`: each is smooth
on its source with a smooth inverse on its target, and its coordinate changes with the charts of
`A` lie in `K`.

The proof takes the flow `φ` of `SymplecticGeometry.exists_flow_mapsTo_sublevel_diff`, whose
time-`(b - a)` map pushes `{f ≤ b} \ ⋃ i, D i` into `{f ≤ a} \ ⋃ i, D i`, and the sets `D i`
satisfy its hypothesis by `SymplecticGeometry.forall_exists_subset_frontier_lt_iUnion`. The
trivialization over the lower piece, moved along `φ` by
`SymplecticGeometry.exists_trivialization_flow_preimage` (the pullback along a lift of `φ` to the
total space by parallel transport), is the one over the upper piece.

## Main results

* `SymplecticGeometry.exists_trivialization_sublevel_diff`: the band step.
* `Bundle.Trivialization.contMDiffOn_disjointUnion`, `contMDiffOn_disjointUnion_symm`,
  `SymplecticGeometry.exists_mem_eq_coordChange_disjointUnion`: Mathlib's
  `Bundle.Trivialization.disjointUnion` of two trivializations with disjoint base sets is smooth
  with a smooth inverse, and has its coordinate changes with the charts of `A` in `K`, when both
  pieces do. This is the gluing that the handle step at the minima of `f` uses.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3 (Theorem 3.1).
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2, where sphere bundles over surfaces are classified.
-/

public section

open Function Set Bundle
open scoped ContDiff Manifold TauCeti.DiffeomorphWeakWhitney

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B] [J.Boundaryless]
  [T2Space B]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [CompactSpace Z] [IsManifold IZ ∞ Z]
  {p : M → B} {A : TauCeti.MapFiber.Atlas Z p} {K : Subgroup (Z ≃ₘ⟮IZ, IZ⟯ Z)}

/-- **The band step.** Let `p : M → B` have a smooth atlas `A` with compact fibre `Z` and a
structure group `K` that is open for the weak Whitney topology, over a compact base `B`. Let
`f : B → ℝ` be smooth and `D i` open sets with `c i < f` on `D i` and `f ≤ c i` on the frontier of
`D i`, and suppose that `f` has no critical point in `f⁻¹[a, b] \ ⋃ i, D i`, for `a ≤ b`. Then
a trivialization of `p` over a set containing `{f ≤ a} \ ⋃ i, D i`, smooth with a smooth
inverse and with coordinate changes with the charts of `A` in `K`, gives one with the same
properties over a set containing `{f ≤ b} \ ⋃ i, D i`. -/
theorem exists_trivialization_sublevel_diff [CompactSpace B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) (hK : IsOpen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) {f : B → ℝ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) {ι : Type*} {D : ι → Set B} {c : ι → ℝ}
    (hD : ∀ i, IsOpen (D i)) (hDc : ∀ i, ∀ y ∈ D i, c i < f y)
    (hDfr : ∀ i, ∀ z ∈ frontier (D i), f z ≤ c i) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ x ∉ ⋃ i, D i, a ≤ f x → f x ≤ b → mfderiv J 𝓘(ℝ) f x ≠ 0)
    (e : Trivialization Z p) (hae : f ⁻¹' Iic a \ ⋃ i, D i ⊆ e.baseSet)
    (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : ∀ y, ∀ x ∈ e.baseSet, x ∈ (A.trivAt y).baseSet →
      ∃ g ∈ K, ⇑g = e.coordChange (A.trivAt y) x) :
    ∃ e' : Trivialization Z p, f ⁻¹' Iic b \ ⋃ i, D i ⊆ e'.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      ∀ y, ∀ x ∈ e'.baseSet, x ∈ (A.trivAt y).baseSet →
        ∃ g ∈ K, ⇑g = e'.coordChange (A.trivAt y) x := by
  have hfp : IsProperMap p :=
    TauCeti.isProperMap_of_forall_exists_trivialization fun y ↦ ⟨A.trivAt y, A.mem_baseSet_trivAt y⟩
  have := hfp.compactSpace
  have hW := forall_exists_subset_frontier_lt_iUnion (f := f) hDc hDfr
  have hcompact : IsCompact (f ⁻¹' Icc a b \ ⋃ i, D i) :=
    ((isClosed_Icc.preimage hf.continuous).sdiff (isOpen_iUnion hD)).isCompact
  obtain ⟨φ, hφ, -, -, hmaps⟩ := exists_flow_mapsTo_sublevel_diff hf hab hW hcompact hreg
  obtain ⟨e', he'base, he', he'_symm, he'K⟩ :=
    exists_trivialization_flow_preimage hA hAK hK φ hφ (b - a) e he he_symm heK
  exact ⟨e', fun x hx ↦ he'base ▸ hae (hmaps hx), he', he'_symm, he'K⟩

omit [T2Space M] [T2Space B] [CompactSpace Z] [IsManifold IZ ∞ Z] in
/-- If two trivializations of `p` with disjoint base sets have their coordinate changes with the
charts of `A` in `K`, so does their gluing over the union of the base sets. -/
theorem exists_mem_eq_coordChange_disjointUnion (e e' : Trivialization Z p)
    (H : Disjoint e.baseSet e'.baseSet)
    (heK : ∀ y, ∀ x ∈ e.baseSet, x ∈ (A.trivAt y).baseSet →
      ∃ g ∈ K, ⇑g = e.coordChange (A.trivAt y) x)
    (he'K : ∀ y, ∀ x ∈ e'.baseSet, x ∈ (A.trivAt y).baseSet →
      ∃ g ∈ K, ⇑g = e'.coordChange (A.trivAt y) x) :
    ∀ y, ∀ x ∈ (e.disjointUnion e' H).baseSet, x ∈ (A.trivAt y).baseSet →
      ∃ g ∈ K, ⇑g = (e.disjointUnion e' H).coordChange (A.trivAt y) x := by
  rintro y x (hx | hx) hy
  · rw [e.coordChange_disjointUnion_left e' H _ hx]
    exact heK y x hx hy
  · rw [e.coordChange_disjointUnion_right e' H _ hx]
    exact he'K y x hx hy

end SymplecticGeometry

namespace Bundle.Trivialization

section disjointUnion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners 𝕜 EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {p : M → B} {n : ℕ∞ω} (e e' : Trivialization Z p) (H : Disjoint e.baseSet e'.baseSet)

/-- The gluing of two trivializations with disjoint base sets, each `C^n` on its source, is `C^n`
on its source. -/
theorem contMDiffOn_disjointUnion (he : ContMDiffOn I (J.prod IZ) n e e.source)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source) :
    ContMDiffOn I (J.prod IZ) n (e.disjointUnion e' H) (e.disjointUnion e' H).source := by
  rw [disjointUnion_source, contMDiffOn_union_iff_of_isOpen e.open_source e'.open_source]
  exact ⟨he.congr fun _ ↦ disjointUnion_apply_of_mem_left e e' H,
    he'.congr fun _ ↦ disjointUnion_apply_of_mem_right e e' H⟩

/-- The gluing of two trivializations with disjoint base sets, each with a `C^n` inverse on its
target, has a `C^n` inverse on its target. -/
theorem contMDiffOn_disjointUnion_symm
    (he : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn (J.prod IZ) I n e'.toOpenPartialHomeomorph.symm e'.target) :
    ContMDiffOn (J.prod IZ) I n (e.disjointUnion e' H).toOpenPartialHomeomorph.symm
      (e.disjointUnion e' H).target := by
  rw [disjointUnion_target, contMDiffOn_union_iff_of_isOpen e.open_target e'.open_target]
  exact ⟨he.congr fun _ ↦ disjointUnion_symm_apply_of_mem_left e e' H,
    he'.congr fun _ ↦ disjointUnion_symm_apply_of_mem_right e e' H⟩

end disjointUnion

end Bundle.Trivialization

end
