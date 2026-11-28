/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.TwoForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Equivariant
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Symplectic.Manifold.Opens
import SymplecticGeometry.Geometry.Manifold.GroupAction.Opens
import SymplecticGeometry.Topology.Algebra.GroupAction.InvariantCore
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.NestedOpens
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The equivariant Moser correction of a map along an invariant submanifold

Let a compact group `G` act smoothly on manifolds `M` and `N`, and let `f : Q → M` be a compact
embedded submanifold whose image is `G`-invariant. Let `Ψ₀ : M → N` be `G`-equivariant and a local
diffeomorphism at the points of `f(Q)`, and suppose it pulls a closed invariant two-form `σ` on
`N` back to a closed invariant two-form `σ₀` at those points, `σ₀` being nondegenerate there.
Composed with a suitable equivariant diffeomorphism, `Ψ₀` pulls `σ` back to `σ₀` on a whole
invariant open set around `f(Q)`
(`TauCeti.SmoothEmbedding.exists_equivariant_isLocalDiffeomorph_mpullback_eq_of_eq_along`).

The diffeomorphism comes from Tau Ceti's equivariant relative Moser theorem along a submanifold,
`TauCeti.SmoothTwoForm.exists_equivariant_diffeomorph_fix_embedding_eventually_mpullback_eq`
(Tau Ceti's `Geometry/Symplectic/Manifold/RelativeMoser/Equivariant.lean`). It is applied on the
invariant open set `N₀` where `Ψ₀` is a local diffeomorphism, to the restriction of `σ₀` and to
`Ψ₀^* σ`. This gives a diffeomorphism `Φ` of `N₀`, equivariant and fixing `f(Q)`, which pulls
`Ψ₀^* σ` back to `σ₀` on some open set around `f(Q)`. That open set need not be invariant, but
its invariant core (`TopologicalSpace.Opens.invariantCore`) is, and still contains the invariant
set `f(Q)`; on it, `Ψ₀ ∘ Φ` is the map sought.

## Main results

* `TauCeti.SmoothEmbedding.exists_equivariant_isLocalDiffeomorph_mpullback_eq_of_eq_along`: the
  equivariant Moser correction of a map along a compact invariant submanifold.

## References

* [V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*][GuilleminSternberg1990],
  Theorem 22.1.
-/

public section

noncomputable section

open TauCeti
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

open Set TopologicalSpace Filter

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [CompactSpace Q]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MulAction G M]
  [ContMDiffSMul IG I ∞ G M]

include IG in
/-- **The equivariant Moser correction of a map along an invariant submanifold.** Let a compact
Hausdorff topological group `G`, which is a smooth manifold, act smoothly on a boundaryless
Hausdorff second-countable manifold `M` and on a manifold `N`, and let `f : Q → M` be a smooth
embedding of a compact manifold whose image is `G`-invariant. Let `σ₀` be a closed `G`-invariant
two-form on `M` and `σ` a closed `G`-invariant two-form on `N`. Let `Ψ₀ : M → N` be
`G`-equivariant and a local diffeomorphism at every point `f q`, with `σ₀` nondegenerate at `f q`
and equal there to the pullback of `σ` by `Ψ₀`. Then there are a `G`-invariant open set `U` of `M`
containing `f(Q)` and a smooth `G`-equivariant map `Ψ : U → N`, a local diffeomorphism, with
`Ψ (f q) = Ψ₀ (f q)`, that pulls `σ` back to the restriction of `σ₀` to `U`.

The map `Ψ` is `Ψ₀ ∘ Φ`, where `Φ` is the equivariant diffeomorphism of
`TauCeti.SmoothTwoForm.exists_equivariant_diffeomorph_fix_embedding_eventually_mpullback_eq` for
`σ₀` and `Ψ₀^* σ` on the open set of the points at which `Ψ₀` is a local diffeomorphism. -/
theorem exists_equivariant_isLocalDiffeomorph_mpullback_eq_of_eq_along
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    [MulAction G N] [ContMDiffSMul IG IN ∞ G N] (f : SmoothEmbedding J I ∞ Q M)
    (hfG : ∀ (g : G) q, g • f q ∈ range f) {σ₀ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    (hσ₀ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := I) g) σ₀ = σ₀)
    {σ : SmoothTwoForm IN N} (hσ : σ.IsClosed)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun y : N ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IN) g) σ = σ)
    {Ψ₀ : M → N} (hΨ₀G : ∀ (g : G) x, Ψ₀ (g • x) = g • Ψ₀ x)
    (hΨ₀ : ∀ q, IsLocalDiffeomorphAt I IN ∞ Ψ₀ (f q))
    (hnd : ∀ q, (σ₀.bilinFormAt (f q)).Nondegenerate)
    (heq : ∀ q, mpullback I IN Ψ₀ σ.val (f q) = σ₀.val (f q)) :
    ∃ (U : Opens M) (Ψ : U → N) (hΨ : ContMDiff I IN ∞ Ψ),
      range f ⊆ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      (∀ (g : G) (x : U) (hx : g • (x : M) ∈ U), Ψ ⟨g • (x : M), hx⟩ = g • Ψ x) ∧
      (∀ q (h : f q ∈ U), Ψ ⟨f q, h⟩ = Ψ₀ (f q)) ∧ IsLocalDiffeomorph I IN ∞ Ψ ∧
      SmoothForm.mpullback Ψ hΨ σ =
        SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ₀ := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := I) ∞
  have : ContMDiffConstSMul I ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  have : ContMDiffConstSMul IN ∞ G N := ContMDiffSMul.contMDiffConstSMul IG
  -- The invariant open set `N₀` of the points at which `Ψ₀` is a local diffeomorphism.
  let N₀ : Opens M := ⟨_, SymplecticGeometry.isOpen_setOfPred_isLocalDiffeomorphAt I IN ∞ Ψ₀⟩
  have hN₀ (x : M) : x ∈ N₀ ↔ IsLocalDiffeomorphAt I IN ∞ Ψ₀ x := Iff.rfl
  have hN₀G (g : G) (x : M) (hx : x ∈ N₀) : g • x ∈ N₀ :=
    (hN₀ _).2 ((SymplecticGeometry.isLocalDiffeomorphAt_smul_iff hΨ₀G g).2 ((hN₀ _).1 hx))
  let : MulAction G N₀ := Opens.mulActionOfForallSMulMem hN₀G
  have hcN₀ := Opens.coe_smul_mulActionOfForallSMulMem hN₀G
  have : ContMDiffSMul IG I ∞ G N₀ := Opens.contMDiffSMul_of_coe_smul hcN₀
  have : ContMDiffConstSMul I ∞ G N₀ := Opens.contMDiffConstSMul_of_coe_smul hcN₀
  have hΨ₀N : ContMDiff I IN ∞ (Ψ₀ ∘ (Subtype.val : N₀ → M)) :=
    fun y ↦ ((hN₀ _).1 y.property).contMDiffAt.comp y contMDiff_subtypeVal.contMDiffAt
  -- The embedding `f` with codomain `N₀`.
  have hfN (q : Q) : f q ∈ N₀ := hΨ₀ q
  set f' := f.codRestrict N₀ hfN
  have hf' (q : Q) : f' q = ⟨f q, hfN q⟩ := Subtype.ext (f.val_codRestrict_apply N₀ hfN q)
  -- The invariance of the forms on `N₀`, as Tau Ceti's theorem states it.
  have hrough {α : SmoothTwoForm I N₀}
      (h : ∀ g : G, SmoothForm.mpullback (fun x : N₀ ↦ g • x) (contMDiff_const_smul g) α = α)
      (g : G) : mpullback I I (g • · : N₀ → N₀) α.val = α.val := by
    rw [← SmoothForm.coe_mpullback _ (contMDiff_const_smul g), h]
  -- Moser's theorem for `σ₀` and `Ψ₀^* σ` on `N₀`.
  obtain ⟨Φ, hΦf, -, hΦσ, -, hΦG⟩ :=
    SmoothTwoForm.exists_equivariant_diffeomorph_fix_embedding_eventually_mpullback_eq G IG f'
      (fun g q ↦ by
        obtain ⟨q', hq'⟩ := hfG g q
        exact ⟨q', by rw [hf', hf']; exact Subtype.ext (by rw [hcN₀]; exact hq')⟩)
      (h₀.mpullback _ contMDiff_subtypeVal) (hσ.mpullback _ hΨ₀N)
      (hrough fun g ↦ SmoothForm.mpullback_smul_mpullback contMDiff_subtypeVal
        (fun y ↦ hcN₀ g y) (hσ₀ g))
      (hrough fun g ↦ SmoothForm.mpullback_smul_mpullback hΨ₀N
        (fun y ↦ by rw [Function.comp_apply, Function.comp_apply, hcN₀, hΨ₀G]) (hσG g))
      (fun q ↦ by
        rw [hf']
        exact (SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_subtype_val_iff _).2 (hnd q))
      (fun q ↦ by
        rw [hf', SmoothForm.coe_mpullback_subtype_val_apply,
          SmoothForm.coe_mpullback_comp_subtypeVal_apply]
        exact heq q)
  -- An open set `t` of `N₀` around `f(Q)` on which `Φ` pulls `Ψ₀^* σ` back to `σ₀`, and the
  -- invariant core `U` of its image in `M`.
  obtain ⟨t, ⟨ht, hft⟩, htσ⟩ := (hasBasis_nhdsSet (range f')).mem_iff.1 hΦσ
  let T : Opens M := Opens.imageVal (⟨t, ht⟩ : Opens N₀)
  let U := T.invariantCore G
  have hUT : U ≤ T := Opens.invariantCore_le G T
  have hUN : U ≤ N₀ := hUT.trans (Opens.imageVal_le _)
  have hfU : range f ⊆ U := Opens.subset_invariantCore (by
    rintro g _ ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := hfG g q
    rw [← hq']
    refine Opens.mem_imageVal.2 ⟨hfN q', ?_⟩
    rw [← hf']
    exact hft (mem_range_self q'))
  have hincl (g : G) (x : U) (hx : g • (x : M) ∈ U) :
      Opens.inclusion hUN ⟨g • (x : M), hx⟩ = g • Opens.inclusion hUN x :=
    Subtype.ext (by simp [hcN₀])
  -- `Ψ = Ψ₀ ∘ Φ` on `U`.
  refine ⟨U, ((Ψ₀ ∘ Subtype.val) ∘ Φ) ∘ Opens.inclusion hUN,
    (hΨ₀N.comp Φ.contMDiff).comp (contMDiff_inclusion hUN), hfU,
    fun g x hx ↦ Opens.smul_mem_invariantCore hx g, fun g x hx ↦ ?_, fun q h ↦ ?_,
    fun x ↦ ?_, ?_⟩
  · simp only [Function.comp_apply, hincl g x hx, hΦG, hcN₀, hΨ₀G]
  · have hx : Opens.inclusion hUN ⟨f q, h⟩ = f' q :=
      Subtype.ext (by simp [f', f.val_codRestrict_apply])
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hx, hΦf, hf']
  · exact IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_inclusion hUN x)
      (hg := IsLocalDiffeomorphAt.comp (hf := Φ.isLocalDiffeomorph _)
        (hg := IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val _)
          (hg := (Φ (Opens.inclusion hUN x)).property)))
  · have key : SmoothForm.mpullback (Opens.inclusion hUN) (contMDiff_inclusion hUN)
          (SmoothForm.mpullback Φ Φ.contMDiff (SmoothForm.mpullback _ hΨ₀N σ)) =
        SmoothForm.mpullback (Opens.inclusion hUN) (contMDiff_inclusion hUN)
          (SmoothForm.mpullback (Subtype.val : N₀ → M) contMDiff_subtypeVal σ₀) := by
      refine Subtype.ext (funext fun x ↦ ?_)
      obtain ⟨_, hxt⟩ := Opens.mem_imageVal.1 (hUT x.property)
      rw [SmoothForm.coe_mpullback (Opens.inclusion hUN),
        SmoothForm.coe_mpullback (Opens.inclusion hUN)]
      -- `Opens.inclusion hUN x` is the point `x` of `N₀`, at which `t` gives the equality.
      exact (mpullback_inclusion_apply hUN _ x).trans
        ((htσ hxt).trans (mpullback_inclusion_apply hUN _ x).symm)
    rwa [SmoothForm.mpullback_inclusion_mpullback_subtypeVal, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_mpullback] at key

end TauCeti.SmoothEmbedding

end
