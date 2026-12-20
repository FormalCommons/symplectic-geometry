/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Atlas
public import TauCeti.Geometry.Manifold.Boundary.TangentSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Topology.ImplicitAtlas.ZeroSet
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.Submersion.Family
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Topology.Algebra.Module.ExtendByZero

/-!
# The transverse and regular loci of the atlas of a section

Let `B` be a manifold over a model `IB`, `V → B` a vector bundle with model fibre `F` and `s` a
section of `V`. For a finite set `I` of indices of the atlas of `s` (`SectionThickeningIndex`), the
transverse locus `SectionThickeningIndex.transverseLocus s I` is the set of points `x = (b, e)` of
the thickening `X_I` at which the linearization `TauCeti.sectionLinearization` of the thickened
section `s_I`, a section of `V` along `Prod.fst : B × ∏_(α ∈ I) ℝ^{n_α} → B`, is onto `V b`. This
is the transversality of `s_I` in Pardon, Definition 5.3.1.

When `B` is modelled on the half-space `𝓡∂ (d + 1)`, the regular locus
`SectionThickeningIndex.regLocus s I` is the set of transverse points `x = (b, e)` such that, when
`b` lies in the boundary of `B`, the restriction of the linearization to
`T_b∂B × ∏_(α ∈ I) ℝ^{n_α}` is onto as well. Pardon asks nothing more at boundary points; this
second condition is added here, so that near `∂B` the regular locus is a manifold whose boundary
lies over `∂B`. Without it, for `B = [0, 1]` and `s(t) = t`, the point `0` of `X_∅ = {0}` would
be regular, although it lies over `∂B` and a manifold of dimension `0` has no boundary.

The tangent space of the boundary is Tau Ceti's `TauCeti.boundaryTangentSpace`, which is defined
for manifolds modelled on `𝓡∂ (d + 1)`; this is why the regular loci, unlike the thickenings of
`SymplecticGeometry/Topology/ImplicitAtlas/ZeroSet/Atlas.lean` and the transverse loci, are stated
for that model only.

## Main declarations

* `SectionThickeningIndex.mdifferentiableAt_trivializationAt_thickenedSection`: for a model `IB`
  of any kind, if `s` is differentiable at `b` and `b ∈ U_α` for every `α ∈ I`, the fibre
  coordinate of `s_I` in the trivialization of `V` at `b` is differentiable at every `(b, v)`.
* `SectionThickeningIndex.mvfderiv_trivializationAt_thickenedSection_zero_apply`: under the same
  hypotheses, the derivative of that coordinate at `(b, 0)` is
  `(u, v) ↦ d(e ∘ s)_b(u) + ∑_(α ∈ I) e_b(λ_α(b)(v_α))`.
* `SectionThickeningIndex.mdifferentiableAt_trivializationAt_thickenedSection_iff`: when
  `b ∈ U_α` for every `α ∈ I`, the fibre coordinate of `s_I` is differentiable at `(b, v)`
  exactly when `s` is differentiable at `b`.
* `SectionThickeningIndex.contMDiffAt_trivializationAt_thickenedSection`: for a model `IB` of
  any kind and `n ≤ ∞`, if `s` is `Cⁿ` at `b` and `b ∈ U_α` for every `α ∈ I`, the fibre
  coordinate of `s_I` in the trivialization of `V` at `b` is `Cⁿ` at every point `(b, v)`.
* `SectionThickeningIndex.contMDiffAt_trivialization_thickenedSection`: the same in any
  trivialization `e` of the atlas of the `Cⁿ` vector bundle `V` whose base set contains `b`.
* `SectionThickeningIndex.mdifferentiableAt_trivialization_thickenedSection`: for a `C¹` vector
  bundle `V`, the same for differentiability at `(b, v)` when `s` is differentiable at `b`.
* `SectionThickeningIndex.eventually_mem_baseSet_and_mdifferentiableAt_thickenedSection`:
  for a `C¹` manifold `B` and a section `s` that is `C¹` at `b`, near `(b, v)` the base point
  stays in the base set of the trivialization of `V` at `b` and the fibre coordinate of `s_I` in it
  is differentiable; both openness proofs start from it.
* `SectionThickeningIndex.exists_sectionLinearization_thickenedSection_zero_eq`: if `s b = 0`,
  `s` is differentiable at `b`, `b ∈ U_β` for every `β ∈ I` and `λ_α(b)` is onto `V b` for
  some `α ∈ I`, the linearization of `s_I` at `(b, 0)` is onto `V b` on the vectors `(0, v)`.
* `SectionThickeningIndex.transverseLocus`, over any model, with
  `SectionThickeningIndex.mem_transverseLocus`, its form in a trivialization
  `SectionThickeningIndex.mem_transverseLocus_iff_of_mem_baseSet`, transversality at a zero of
  `s` (`SectionThickeningIndex.mk_zero_mem_transverseLocus`), the covering lemma
  `SectionThickeningIndex.exists_mk_zero_mem_transverseLocus_singleton`, the compatibility with
  the footprint maps `SectionThickeningIndex.mem_transverseLocus_of_footprintMap_mem` and, for a
  model with finite-dimensional model space, finite-dimensionality of `F` as soon as there is a
  transverse point (`SectionThickeningIndex.finiteDimensional_of_mem_transverseLocus`) and
  openness (`SectionThickeningIndex.isOpen_transverseLocus`, by Tau Ceti's
  `TauCeti.IsRegularPoint.eventually_isRegularPoint`).
* `SectionThickeningIndex.exists_mk_zero_mem_singleton_of_surjective`: the covering step that
  both covering lemmas use.
* `SectionThickeningIndex.regLocus`, the transverse points that satisfy the condition over the
  boundary, with `SectionThickeningIndex.mem_regLocus` and
  `SectionThickeningIndex.regLocus_subset_transverseLocus`.
* `SectionThickeningIndex.mem_regLocus_iff_of_mem_baseSet`: in a trivialization of `V` in which
  the fibre coordinate of `s_I` is differentiable at `x`, regularity is the same condition for the
  derivative of that coordinate, by Tau Ceti's `TauCeti.surjective_sectionLinearization_iff`.
* `SectionThickeningIndex.mk_zero_mem_regLocus`: if `s b = 0`, `s` is differentiable at `b`, `b`
  lies in `U_β` for every `β ∈ I` and `λ_α(b)` is onto `V b` for some `α ∈ I`, then `(b, 0)` is a
  regular point of `X_I`, also over the boundary of `B`.
* `SectionThickeningIndex.exists_mk_zero_mem_regLocus_singleton`, the covering lemma: if `F` is
  finite-dimensional, `s b = 0` and `s` is differentiable at `b`, then `(b, 0)` is a regular point
  of `X_{α}` for some index `α` with `b ∈ U_α`, also over the boundary of `B`.
* `SectionThickeningIndex.sectionLinearization_thickenedSection_restrict₂_apply`: for `I ⊆ J`,
  the linearization of `s_I` at `(b, v|_I)` is that of `s_J` at `(b, v)` along the extension by
  zero, when `v` vanishes off `I`; by Tau Ceti's chain rule `TauCeti.sectionLinearization_comp`.
* `SectionThickeningIndex.mvfderiv_trivializationAt_thickenedSection_restrict₂_apply`: at a zero
  of `s_J`, the same for the derivatives of the fibre coordinates of `s_I` and `s_J` in the
  trivialization of `V` at `b`.
* `SectionThickeningIndex.mem_regLocus_of_footprintMap_mem`: a point of `Z_IJ` whose footprint is
  a regular point of `X_I` is a regular point of `X_J`, the condition over the boundary of `B`
  included.
* `SectionThickeningIndex.isOpen_regLocus`: for a `C¹` manifold `B` and a `C¹` section `s`, the
  regular locus is open in `X_I`, as Tau Ceti's
  `TauCeti.ImplicitAtlas.ThickeningData.isOpen_regLocus` is for a map on an open subset of a vector
  space.

The transverse and regular loci are the analogues for sections of a vector bundle over a
manifold, with or without boundary, of Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.regLocus`, for a map on an open subset of a vector space.
The proof of `SectionThickeningIndex.mem_transverseLocus_of_footprintMap_mem` adapts that of
`TauCeti.ImplicitAtlas.ThickeningData.mem_regLocus_of_footprintMap_mem`, and
`SectionThickeningIndex.sectionLinearization_thickenedSection_restrict₂_apply` plays the part of
its step `TauCeti.ImplicitAtlas.ThickeningData.fderiv_footprintMap_eq_comp`, with the chain rule
for linearizations in place of that for Fréchet derivatives.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 5.3.1.
-/

public section

open Set Function Topology Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace SectionThickeningIndex

/-! ### The derivative of the thickened section at `(b, 0)` -/

section AnyModel

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V] {s : (b : B) → V b}
  {I : Finset (SectionThickeningIndex IB F V)} {b : B}

/-- If `s` is differentiable at `b` and `b ∈ U_α` for every `α ∈ I`, the derivative at `(b, 0)` of
the fibre coordinate of the thickened section in the trivialization of `V` at `b` takes
`(u, v)` to the derivative at `b` of the fibre coordinate of `s` applied to `u`, plus
`∑_(α ∈ I) e_b(λ_α(b)(v_α))`. -/
theorem mvfderiv_trivializationAt_thickenedSection_zero_apply
    (hb : ∀ α : I, b ∈ α.val.domain)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) b)
    (u : TangentSpace IB b) (v : (α : I) → Obstruction α.val) :
    mvfderiv (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun p ↦ (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2)
      ((b, 0) : B × ((α : I) → Obstruction α.val)) (u, v) =
      mvfderiv IB (fun b' ↦ (trivializationAt F V b ⟨b', s b'⟩).2) b u +
      ∑ α : I, (trivializationAt F V b).continuousLinearMapAt ℝ b (α.val.map b (v α)) := by
  have hbe := mem_baseSet_trivializationAt F V b
  have hC : ContinuousAt (fun p : B × ((α : I) → Obstruction α.val) ↦
      ∑ α : I, (((trivializationAt F V b).continuousLinearMapAt ℝ p.1).comp
        (α.val.map p.1)).comp (ContinuousLinearMap.proj (R := ℝ) α)) (b, 0) :=
    (continuousAt_sum_continuousLinearMapAt_comp_map_comp_proj _ hb hbe).fst'
  have h1 : MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      ((fun b' ↦ (trivializationAt F V b ⟨b', s b'⟩).2) ∘ Prod.fst)
      ((b, 0) : B × ((α : I) → Obstruction α.val)) :=
    ((mdifferentiableAt_totalSpace_iff _ _).1 hs).2.comp _ mdifferentiableAt_fst
  have hsnd : MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      𝓘(ℝ, (α : I) → Obstruction α.val) Prod.snd ((b, 0) : B × ((α : I) → Obstruction α.val)) :=
    mdifferentiableAt_snd
  have h2 := TauCeti.mdifferentiableAt_of_eventuallyEq_clm_apply (u := Prod.snd)
    (Filter.EventuallyEq.refl _ _) hC hsnd rfl
  have hev : (fun p : B × ((α : I) → Obstruction α.val) ↦
      (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2) =ᶠ[𝓝 (b, 0)]
      ((fun b' ↦ (trivializationAt F V b ⟨b', s b'⟩).2) ∘ Prod.fst) + fun p ↦
        (∑ α : I, (((trivializationAt F V b).continuousLinearMapAt ℝ p.1).comp
          (α.val.map p.1)).comp (ContinuousLinearMap.proj (R := ℝ) α)) p.2 := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((trivializationAt F V b).open_baseSet.mem_nhds hbe)] with p hp
    exact (trivialization_thickenedSection_snd _ hp).trans (by simp)
  -- Rewriting under the pair `(u, v)` fails, since its first component is typed as a tangent
  -- vector of `B` and not of the model space; so compute on a general tangent vector `t`.
  suffices key : ∀ t : TangentSpace (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      ((b, 0) : B × ((α : I) → Obstruction α.val)),
      mvfderiv (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        (fun p ↦ (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2) (b, 0) t =
        mvfderiv IB (fun b' ↦ (trivializationAt F V b ⟨b', s b'⟩).2) b t.1 +
        ∑ α : I, (trivializationAt F V b).continuousLinearMapAt ℝ b (α.val.map b (t.2 α)) from
    key (u, v)
  intro t
  rw [hev.mvfderiv_eq, mvfderiv_add h1 h2, add_apply, TauCeti.mvfderiv_comp_fst_apply,
    TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply (u := Prod.snd)
      (Filter.EventuallyEq.refl _ _) hC hsnd rfl,
    ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, TauCeti.mfderiv_snd_apply]
  simp

/-- **The thickened section in the standard bases.** Near a point `p = (b, v)`, the fibre
coordinate of `s_I` in the trivialization `e` of `V` at `b` is
`e(s(b')) + ∑_(α ∈ I) ∑_i v'_(α,i) · e(λ_α(b')(e_i))`, where `e_i` is the standard basis of
`ℝ^{n_α}`. -/
theorem trivializationAt_thickenedSection_eventuallyEq (p : B × ((α : I) → Obstruction α.val)) :
    (fun q : B × ((α : I) → Obstruction α.val) ↦
        (trivializationAt F V p.1 ⟨q.1, thickenedSection s I q⟩).2) =ᶠ[𝓝 p]
      fun q ↦ (trivializationAt F V p.1 ⟨q.1, s q.1⟩).2 + ∑ α : I, ∑ i, q.2 α i •
        (trivializationAt F V p.1 ⟨q.1, α.val.map q.1 (EuclideanSpace.single i 1)⟩).2 := by
  set e := trivializationAt F V p.1
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V p.1))] with q hq
  rw [trivialization_thickenedSection_snd _ hq]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin α.val.rank) ℝ).sum_repr (q.2 α)]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, map_sum, map_smul]
  simp only [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq]

/-- If `s` is differentiable at `b` and `b ∈ U_α` for every `α ∈ I`, the fibre coordinate of the
thickened section in the trivialization of `V` at `b` is differentiable at every point `(b, v)`.
-/
theorem mdifferentiableAt_trivializationAt_thickenedSection
    {p : B × ((α : I) → Obstruction α.val)} (hb : ∀ α : I, p.1 ∈ α.val.domain)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) p.1) :
    MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun q ↦ (trivializationAt F V p.1 ⟨q.1, thickenedSection s I q⟩).2) p := by
  have hα : ∀ (α : I) (i : Fin α.val.rank),
      MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
        (fun q : B × ((α : I) → Obstruction α.val) ↦
          q.2 α i • (trivializationAt F V p.1
            ⟨q.1, α.val.map q.1 (EuclideanSpace.single i 1)⟩).2) p := by
    intro α i
    have h1 : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F))
        (fun b' ↦ TotalSpace.mk' F b' (α.val.map b' (EuclideanSpace.single i 1))) p.1 :=
      ((α.val.contMDiffOn_map _).contMDiffAt
        (α.val.isOpen_domain.mem_nhds (hb α))).mdifferentiableAt (by simp)
    exact ((((EuclideanSpace.proj i).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun α : I ↦ Obstruction α.val) α)).mdifferentiableAt).comp _
        mdifferentiableAt_snd).smul
      (((mdifferentiableAt_totalSpace_iff _ _).1 h1).2.comp _ mdifferentiableAt_fst)
  exact ((((mdifferentiableAt_totalSpace_iff _ _).1 hs).2.comp _ mdifferentiableAt_fst).add
    (MDifferentiableAt.sum (t := Finset.univ) fun α _ ↦
      MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦ hα α i)).congr_of_eventuallyEq
    ((trivializationAt_thickenedSection_eventuallyEq p).trans (.of_forall fun q ↦ by
      simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]))

/-- If `s` is `Cⁿ` at `b`, for some `n ≤ ∞`, and `b ∈ U_α` for every `α ∈ I`, the fibre
coordinate of the thickened section in the trivialization of `V` at `b` is `Cⁿ` at every point
`(b, v)`. -/
theorem contMDiffAt_trivializationAt_thickenedSection {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {p : B × ((α : I) → Obstruction α.val)} (hb : ∀ α : I, p.1 ∈ α.val.domain)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun b' ↦ TotalSpace.mk' F b' (s b')) p.1) :
    ContMDiffAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F) n
      (fun q ↦ (trivializationAt F V p.1 ⟨q.1, thickenedSection s I q⟩).2) p := by
  -- The fibre coordinates of `λ_α` on the standard basis vectors.
  have hg (α : I) (i : Fin α.val.rank) : ContMDiffAt IB 𝓘(ℝ, F) n
      (fun b' ↦ (trivializationAt F V p.1 ⟨b', α.val.map b' (EuclideanSpace.single i 1)⟩).2)
      p.1 :=
    (contMDiffAt_totalSpace_iff.1 (((α.val.contMDiffOn_map _).contMDiffAt
      (α.val.isOpen_domain.mem_nhds (hb α))).of_le hn)).2
  exact (((contMDiffAt_totalSpace_iff.1 hs).2.comp p contMDiffAt_fst).add
    (contMDiffAt_finsetSum fun α _ ↦ contMDiffAt_finsetSum fun i _ ↦
      ((((EuclideanSpace.proj i).comp (ContinuousLinearMap.proj α)).contMDiff.contMDiffAt.comp
        p contMDiffAt_snd).smul ((hg α i).comp p contMDiffAt_fst)))).congr_of_eventuallyEq
    (trivializationAt_thickenedSection_eventuallyEq p)

/-- If `s` is `Cⁿ` at `b`, for some `n ≤ ∞`, and `b ∈ U_α` for every `α ∈ I`, then in every
trivialization `e` of the atlas of the `Cⁿ` vector bundle `V` whose base set contains `b`, the fibre
coordinate of the thickened section is `Cⁿ` at every point `(b, v)`. -/
theorem contMDiffAt_trivialization_thickenedSection {n : WithTop ℕ∞} (hn : n ≤ ∞)
    [ContMDiffVectorBundle n F V IB] (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {p : B × ((α : I) → Obstruction α.val)} (he : p.1 ∈ e.baseSet)
    (hb : ∀ α : I, p.1 ∈ α.val.domain)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun b' ↦ TotalSpace.mk' F b' (s b')) p.1) :
    ContMDiffAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F) n
      (fun q ↦ (e ⟨q.1, thickenedSection s I q⟩).2) p := by
  have h : ContMDiffAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : B × ((α : I) → Obstruction α.val) ↦ TotalSpace.mk' F q.1 (thickenedSection s I q))
      p :=
    contMDiffAt_totalSpace_iff.2
      ⟨contMDiffAt_fst, contMDiffAt_trivializationAt_thickenedSection hn hb hs⟩
  exact ((e.contMDiffAt_iff (e.mem_source.2 he)).1 h).2

/-- If `V` is a `C¹` vector bundle, `s` is differentiable at `b` and `b ∈ U_α` for every `α ∈ I`,
then in every trivialization `e` of the atlas of `V` whose base set contains `b`, the fibre
coordinate of the thickened section is differentiable at every point `(b, v)`. -/
theorem mdifferentiableAt_trivialization_thickenedSection [ContMDiffVectorBundle 1 F V IB]
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {p : B × ((α : I) → Obstruction α.val)} (he : p.1 ∈ e.baseSet)
    (hb : ∀ α : I, p.1 ∈ α.val.domain)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) p.1) :
    MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun q ↦ (e ⟨q.1, thickenedSection s I q⟩).2) p :=
  (Trivialization.mdifferentiableAt_snd_comp_iff₂ IB
    (f := fun q : B × ((α : I) → Obstruction α.val) ↦
      TotalSpace.mk' F q.1 (thickenedSection s I q))
    FiberBundle.mem_trivializationAt_proj_source (e.mem_source.2 he) mdifferentiableAt_fst).1
    (mdifferentiableAt_trivializationAt_thickenedSection hb hs)

/-- If `B` is a `C¹` manifold, `s` is `C¹` at `b` and `b ∈ U_α` for every `α ∈ I`, then near
every point `p = (b, v)` the base point stays in the base set of the trivialization of `V` at `b`,
and the fibre coordinate of the thickened section in that trivialization is differentiable. -/
theorem eventually_mem_baseSet_and_mdifferentiableAt_thickenedSection
    [IsManifold IB 1 B] {p : B × ((α : I) → Obstruction α.val)}
    (hb : ∀ α : I, p.1 ∈ α.val.domain)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) 1 (fun b' ↦ TotalSpace.mk' F b' (s b')) p.1) :
    ∀ᶠ q in 𝓝 p, q.1 ∈ (trivializationAt F V p.1).baseSet ∧
      MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
        (fun q ↦ (trivializationAt F V p.1 ⟨q.1, thickenedSection s I q⟩).2) q := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((trivializationAt F V p.1).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V p.1)),
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
      (contMDiffAt_trivializationAt_thickenedSection (mod_cast le_top) hb hs)] with q hq hq'
  exact ⟨hq, hq'.mdifferentiableAt one_ne_zero⟩

/-- If `b ∈ U_α` for every `α ∈ I`, the fibre coordinate of the thickened section in the
trivialization of `V` at `b` is differentiable at a point `(b, v)` exactly when `s` is
differentiable at `b`: the coordinate of `s_I` and that of `s` differ by the term
`∑_(α ∈ I) e(λ_α(b')(v'_α))`, which is differentiable. -/
theorem mdifferentiableAt_trivializationAt_thickenedSection_iff
    {p : B × ((α : I) → Obstruction α.val)} (hb : ∀ α : I, p.1 ∈ α.val.domain) :
    MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
        (fun q ↦ (trivializationAt F V p.1 ⟨q.1, thickenedSection s I q⟩).2) p ↔
      MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) p.1 := by
  refine ⟨fun h ↦ ?_, mdifferentiableAt_trivializationAt_thickenedSection hb⟩
  set e := trivializationAt F V p.1
  -- The same coordinate for the zero section is the term `∑_(α ∈ I) e(λ_α(b')(v'_α))`.
  have h0 := mdifferentiableAt_trivializationAt_thickenedSection (s := fun _ ↦ (0 : V _)) hb
    (mdifferentiableAt_zeroSection ℝ V)
  have hsub : MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun q : B × ((α : I) → Obstruction α.val) ↦ (e ⟨q.1, s q.1⟩).2) p := by
    refine (h.sub h0).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V p.1))] with q hq
    rw [Pi.sub_apply, trivialization_thickenedSection_snd _ hq,
      trivialization_thickenedSection_snd _ hq,
      show (e ⟨q.1, (0 : V q.1)⟩).2 = 0 from congrArg Prod.snd (e.zeroSection ℝ hq)]
    abel
  have hc : MDifferentiableAt IB 𝓘(ℝ, F) (fun b' ↦ (e ⟨b', s b'⟩).2) p.1 :=
    hsub.comp (f := fun b' ↦ (b', p.2)) _ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  exact (mdifferentiableAt_totalSpace_iff _ _).2 ⟨mdifferentiableAt_id, hc⟩

/-- **The linearizations along the extension by zero.** Let `I ⊆ J`, and let `(b, v)` be a point
of `B × ∏_(α ∈ J) ℝ^{n_α}` with `v_α = 0` for `α ∉ I`, `b ∈ U_α` for every `α ∈ J` and `s`
differentiable at `b`. Then the linearization of `s_I` at `(b, v|_I)` takes `(u, w)` to the
linearization of `s_J` at `(b, v)` applied to `(u, w')`, where `w'` extends `w` by zero. -/
theorem sectionLinearization_thickenedSection_restrict₂_apply
    [DecidableEq (SectionThickeningIndex IB F V)] {J : Finset (SectionThickeningIndex IB F V)}
    (h : I ⊆ J) {q : B × ((α : J) → Obstruction α.val)} (hb : ∀ α : J, q.1 ∈ α.val.domain)
    (hz : ∀ α : J, α.val ∉ I → q.2 α = 0)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) q.1)
    (u : TangentSpace IB q.1) (w : (α : I) → Obstruction α.val) :
    TauCeti.sectionLinearization (F := F) (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst
        (thickenedSection s I) (q.1, Finset.restrict₂ h q.2) (u, w) =
      TauCeti.sectionLinearization (F := F) (IB.prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        Prod.fst (thickenedSection s J) q (u, Finset.extendByZero₂ J w) := by
  obtain ⟨b, v⟩ := q
  have hL := (Finset.extendByZero₂L ℝ (M := fun α ↦ Obstruction α) (s := I) J).mdifferentiableAt
    (x := Finset.restrict₂ h v)
  have hg : (fun z : B × ((α : I) → Obstruction α.val) ↦ (z.1, Finset.extendByZero₂ J z.2)) =
      Prod.map id (Finset.extendByZero₂L ℝ (M := fun α ↦ Obstruction α) J) :=
    funext fun z ↦ Prod.ext rfl (Finset.extendByZero₂L_apply _ _ _).symm
  have hD : ∀ t, mfderiv (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (IB.prod 𝓘(ℝ, (α : J) → Obstruction α.val))
      (fun z : B × ((α : I) → Obstruction α.val) ↦ (z.1, Finset.extendByZero₂ J z.2))
      (b, Finset.restrict₂ h v) t = (t.1, Finset.extendByZero₂ J t.2) := by
    intro t
    rw [hg, mfderiv_prodMap mdifferentiableAt_id hL, mfderiv_id, ContinuousLinearMap.mfderiv_eq]
    -- `mfderiv_prodMap` types the tangent spaces as model spaces, so the components of
    -- `ContinuousLinearMap.prodMap` cannot be rewritten here; they are its definition.
    exact Prod.ext rfl (Finset.extendByZero₂L_apply _ _ _)
  have key : TauCeti.sectionLinearization (F := F) (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      Prod.fst (thickenedSection s I) (b, Finset.restrict₂ h v) =
      (TauCeti.sectionLinearization (F := F) (IB.prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        Prod.fst (thickenedSection s J) (b, Finset.extendByZero₂ J (Finset.restrict₂ h v))).comp
      (mfderiv (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        (IB.prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        (fun z : B × ((α : I) → Obstruction α.val) ↦ (z.1, Finset.extendByZero₂ J z.2))
        (b, Finset.restrict₂ h v)) := by
    have key := TauCeti.sectionLinearization_comp (F := F) (b := Prod.fst)
      (s := thickenedSection s J)
      (g := fun z : B × ((α : I) → Obstruction α.val) ↦ (z.1, Finset.extendByZero₂ J z.2))
      (hg ▸ (mdifferentiableAt_id (x := b)).prodMap' (p := (b, Finset.restrict₂ h v)) hL)
      (mdifferentiableAt_trivializationAt_thickenedSection (I := J)
        (p := (b, Finset.extendByZero₂ J (Finset.restrict₂ h v))) hb hs)
    have hfun : (fun z : B × ((α : I) → Obstruction α.val) ↦
        thickenedSection s J (z.1, Finset.extendByZero₂ J z.2)) = thickenedSection s I :=
      funext fun z ↦ thickenedSection_extendByZero₂ s h z.1 z.2
    rw [hfun] at key
    -- `key` is stated along the base map `Prod.fst ∘ g`, which is `Prod.fst` up to unfolding the
    -- composition and the projection of a pair.
    exact key
  -- The pair `(u, w)` is typed as a tangent vector of `B` and a vector of the model space, so
  -- compute on a general tangent vector `t` of the product, as in
  -- `mvfderiv_trivializationAt_thickenedSection_zero_apply`.
  suffices key' : ∀ t : TangentSpace (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      ((b, Finset.restrict₂ h v) : B × ((α : I) → Obstruction α.val)),
      TauCeti.sectionLinearization (F := F) (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        Prod.fst (thickenedSection s I) (b, Finset.restrict₂ h v) t =
      TauCeti.sectionLinearization (F := F) (IB.prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        Prod.fst (thickenedSection s J) (b, v) (t.1, Finset.extendByZero₂ J t.2) from
    key' (u, w)
  intro t
  rw [key, ContinuousLinearMap.comp_apply, hD, Finset.extendByZero₂_restrict₂ h hz]

/-- **The derivatives in a trivialization along the extension by zero.** Let `I ⊆ J`, and let
`q = (b, v)` be a zero of `s_J` with `v_α = 0` for `α ∉ I`, `b ∈ U_α` for every `α ∈ J` and `s`
differentiable at `b`. With `e` the trivialization of `V` at `b`, the derivative of the fibre
coordinate `q' ↦ e(s_I q')` at `(b, v|_I)` is that of `q' ↦ e(s_J q')` at `(b, v)` composed with
the extension by zero `TauCeti.ImplicitAtlas.ThickeningData.extendL J`. It is the form of
`sectionLinearization_thickenedSection_restrict₂_apply` in the trivialization. -/
theorem mvfderiv_trivializationAt_thickenedSection_restrict₂_apply
    [DecidableEq (SectionThickeningIndex IB F V)] {J : Finset (SectionThickeningIndex IB F V)}
    (h : I ⊆ J) {q : B × ((α : J) → Obstruction α.val)} (hb : ∀ α : J, q.1 ∈ α.val.domain)
    (hz : ∀ α : J, α.val ∉ I → q.2 α = 0) (hq : thickenedSection s J q = 0)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) q.1)
    (t : EB × ((α : I) → Obstruction α.val)) :
    mvfderiv (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        (fun q' ↦ (trivializationAt F V q.1 ⟨q'.1, thickenedSection s I q'⟩).2)
        (q.1, Finset.restrict₂ h q.2) t =
      mvfderiv (IB.prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        (fun q' ↦ (trivializationAt F V q.1 ⟨q'.1, thickenedSection s J q'⟩).2) q
        (TauCeti.ImplicitAtlas.ThickeningData.extendL J t) := by
  obtain ⟨b, v⟩ := q
  set e := trivializationAt F V b
  have hbe : b ∈ e.baseSet := mem_baseSet_trivializationAt F V b
  have hbI : ∀ α : I, b ∈ α.val.domain := fun α ↦ hb ⟨α.val, h α.property⟩
  have hI0 : thickenedSection s I (b, Finset.restrict₂ h v) = 0 := by
    rw [← thickenedSection_extendByZero₂ s h, Finset.extendByZero₂_restrict₂ h hz]
    exact hq
  have key := sectionLinearization_thickenedSection_restrict₂_apply h (q := (b, v)) hb hz hs
    t.1 t.2
  rw [TauCeti.sectionLinearization_eq_symmL_comp continuousAt_fst hbe
      (mdifferentiableAt_trivializationAt_thickenedSection (p := (b, Finset.restrict₂ h v)) hbI
        hs) hI0,
    TauCeti.sectionLinearization_eq_symmL_comp continuousAt_fst hbe
      (mdifferentiableAt_trivializationAt_thickenedSection (p := (b, v)) hb hs) hq,
    ← e.symm_continuousLinearEquivAt_eq' hbe] at key
  rw [TauCeti.ImplicitAtlas.ThickeningData.extendL_apply]
  exact (e.continuousLinearEquivAt ℝ b hbe).symm.injective key

/-- If `b ∈ U_α` for every `α ∈ I` and `s` is not differentiable at `b`, the linearization of the
thickened section at every point `(b, v)` is `0`: the fibre coordinate of `s_I` is not
differentiable there either (`mdifferentiableAt_trivializationAt_thickenedSection_iff`). -/
theorem sectionLinearization_thickenedSection_eq_zero_of_not_mdifferentiableAt
    {p : B × ((α : I) → Obstruction α.val)} (hb : ∀ α : I, p.1 ∈ α.val.domain)
    (hs : ¬MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) p.1) :
    TauCeti.sectionLinearization (F := F) (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst
      (thickenedSection s I) p = 0 := by
  rw [TauCeti.sectionLinearization_def, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt
    (mt (mdifferentiableAt_trivializationAt_thickenedSection_iff hb).1 hs)]
  simp

/-- **The linearization at `(b, 0)` in the obstruction directions.** If `s b = 0`, `s` is
differentiable at `b`, `b ∈ U_β` for every `β ∈ I` and `λ_α(b)` is onto `V b` for some `α ∈ I`,
then every vector of `V b` is the image under the linearization of `s_I` at `(b, 0)` of a vector
`(0, v)`: in the direction of `ℝ^{n_α}` that linearization is `λ_α(b)`. -/
theorem exists_sectionLinearization_thickenedSection_zero_eq (hb : ∀ α : I, b ∈ α.val.domain)
    (hs0 : s b = 0)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) b)
    (α : I) (hα : Surjective (α.val.map b)) (w : V b) :
    ∃ v : (β : I) → Obstruction β.val,
      TauCeti.sectionLinearization (F := F) (IB.prod 𝓘(ℝ, (β : I) → Obstruction β.val)) Prod.fst
        (thickenedSection s I) ((b, 0) : B × ((β : I) → Obstruction β.val))
        ((0 : TangentSpace IB b), v) = w := by
  classical
  have hbe : b ∈ (trivializationAt F V b).baseSet := mem_baseSet_trivializationAt F V b
  obtain ⟨y, hy⟩ := hα w
  refine ⟨Pi.single α y, ?_⟩
  rw [TauCeti.sectionLinearization_eq_symmL_comp continuousAt_fst hbe
      (mdifferentiableAt_trivializationAt_thickenedSection (p := (b, 0)) hb hs)
      (mem_thickening.1 (mk_zero_mem_thickening hb hs0)).2]
  -- The pair `(0, v)` is typed as a tangent vector of `B` and a vector of the model space, so
  -- `comp_apply` cannot rewrite under it; it is applied by `trans`.
  refine (ContinuousLinearMap.comp_apply _ _ _).trans ?_
  rw [mvfderiv_trivializationAt_thickenedSection_zero_apply hb hs, map_zero, zero_add,
    Finset.sum_eq_single α (fun β _ hβ ↦ by simp [Pi.single_eq_of_ne hβ]) (by simp),
    Pi.single_eq_same, hy]
  exact (trivializationAt F V b).symmL_continuousLinearMapAt hbe w

/-! ### The transverse loci -/

variable (s I) in
/-- The **transverse locus** of the thickening `X_I`: the points `x = (b, v)` at which the
linearization `T_x(B × ∏_(α ∈ I) ℝ^{n_α}) → V b` of the thickened section `s_I` is onto. This is
the transversality of `s_I` of Pardon, Definition 5.3.1. -/
def transverseLocus : Set (thickening s I) :=
  {x | Surjective (TauCeti.sectionLinearization (F := F)
    (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I) x.val)}

/-- A point of `X_I` is transverse when the linearization of the thickened section there is
onto. -/
theorem mem_transverseLocus {x : thickening s I} :
    x ∈ transverseLocus s I ↔ Surjective (TauCeti.sectionLinearization (F := F)
      (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I) x.val) :=
  Iff.rfl

/-- **The transverse locus in a trivialization.** If `e` is a trivialization of `V` over a
neighbourhood of `b`, and the fibre coordinate of the thickened section in `e` is differentiable at
the point `x = (b, v)` of `X_I`, then `x` is transverse exactly when the derivative of that fibre
coordinate at `x` is onto `F`. -/
theorem mem_transverseLocus_iff_of_mem_baseSet (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {x : thickening s I} (he : x.val.1 ∈ e.baseSet)
    (hs : MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val) :
    x ∈ transverseLocus s I ↔ Surjective (mvfderiv (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val) :=
  TauCeti.surjective_sectionLinearization_iff continuousAt_fst he hs
    (mem_thickening.1 x.property).2

/-- At a transverse point `(b, v)` of `X_I` over which `s` is not differentiable, the fibre `V b`
is zero, since the linearization of `s_I` there is `0`. -/
theorem subsingleton_of_mem_transverseLocus {x : thickening s I} (hx : x ∈ transverseLocus s I)
    (hs : ¬MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b'))
      x.val.1) :
    Subsingleton (V x.val.1) :=
  subsingleton_of_forall_eq 0 fun w ↦ by
    obtain ⟨t, ht⟩ := mem_transverseLocus.1 hx w
    rw [← ht, sectionLinearization_thickenedSection_eq_zero_of_not_mdifferentiableAt
      (mem_thickening.1 x.property).1 hs, zero_apply]

/-- **Transversality at a zero of `s` where an obstruction map is onto.** If `s b = 0`, `s` is
differentiable at `b`, `b ∈ U_β` for every `β ∈ I`, and `λ_α(b)` is onto `V b` for some `α ∈ I`,
then `(b, 0)` is a transverse point of `X_I`. -/
theorem mk_zero_mem_transverseLocus (hb : ∀ α : I, b ∈ α.val.domain) (hs0 : s b = 0)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) b)
    (α : I) (hα : Surjective (α.val.map b)) :
    (⟨(b, 0), mk_zero_mem_thickening hb hs0⟩ : thickening s I) ∈ transverseLocus s I :=
  fun w ↦
    let ⟨v, hv⟩ := exists_sectionLinearization_thickenedSection_zero_eq hb hs0 hs α hα w
    ⟨(0, v), hv⟩

/-- **The covering step.** Let the model fibre `F` be finite-dimensional and `s b = 0`, and let
`P α` be a set of points of the thickening `X_{α}` for each index `α`. If `(b, 0) ∈ P α` for every
`α` with `b ∈ U_α` and `λ_α(b)` onto `V b`, then there is an index `α` with `b ∈ U_α` such that
`(b, 0) ∈ P α`. -/
theorem exists_mk_zero_mem_singleton_of_surjective [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V IB] (hs0 : s b = 0)
    {P : (α : SectionThickeningIndex IB F V) → Set (thickening s {α})}
    (hP : ∀ α (hb : ∀ β : ({α} : Finset _), b ∈ β.val.domain), Surjective (α.map b) →
      (⟨(b, 0), mk_zero_mem_thickening hb hs0⟩ : thickening s {α}) ∈ P α) :
    ∃ α : SectionThickeningIndex IB F V, b ∈ α.domain ∧
      ∃ hx : ((b, 0) : B × ((β : ({α} : Finset _)) → Obstruction β.val)) ∈ thickening s {α},
        (⟨(b, 0), hx⟩ : thickening s {α}) ∈ P α := by
  obtain ⟨α, hb, hα⟩ := exists_mem_domain_surjective_map (IB := IB) (F := F) (V := V) b
  have hb' : ∀ β : ({α} : Finset _), b ∈ β.val.domain := fun β ↦ by
    rwa [Finset.mem_singleton.1 β.property]
  exact ⟨α, hb, mk_zero_mem_thickening hb' hs0, hP α hb' hα⟩

/-- **The covering lemma for the transverse loci.** If the model fibre `F` is finite-dimensional,
`s b = 0` and `s` is differentiable at `b`, there is an index `α` with `b ∈ U_α` such that
`(b, 0)` is a transverse point of the thickening `X_{α}`. -/
theorem exists_mk_zero_mem_transverseLocus_singleton [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V IB] (hs0 : s b = 0)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) b) :
    ∃ α : SectionThickeningIndex IB F V, b ∈ α.domain ∧
      ∃ hx : ((b, 0) : B × ((β : ({α} : Finset _)) → Obstruction β.val)) ∈ thickening s {α},
        (⟨(b, 0), hx⟩ : thickening s {α}) ∈ transverseLocus s {α} :=
  exists_mk_zero_mem_singleton_of_surjective hs0 fun α hb hα ↦
    mk_zero_mem_transverseLocus hb hs0 hs ⟨α, Finset.mem_singleton_self α⟩ hα

/-- **Transversality along the footprint maps.** Let `I ⊆ J` and let `x` be a point of `Z_IJ`. If
the footprint `ψ_IJ(x)` is a transverse point of `X_I`, then `x` is a transverse point of `X_J`.
When `s` is differentiable at the base point of `x`, the linearization of `s_J` at `x` restricts,
along the extension by zero of `∏_(α ∈ I) ℝ^{n_α}`, to that of `s_I` at `ψ_IJ(x)`; otherwise the
fibre of `V` there is zero. -/
theorem mem_transverseLocus_of_footprintMap_mem {J : Finset (SectionThickeningIndex IB F V)}
    (h : I ⊆ J) (x : TauCeti.kuranishiZeroSet (kuranishi s) I J)
    (hx : footprintMap s h x ∈ transverseLocus s I) : x.val ∈ transverseLocus s J := by
  classical
  have hbJ := (mem_thickening.1 x.val.property).1
  -- Name the footprint `(b, v|_I)` by its coordinates, so that `hx` reads at that point.
  have hy := coe_footprintMap h x
  generalize footprintMap s h x = y at hx hy
  obtain ⟨⟨b', v'⟩, hy'⟩ := y
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
  by_cases hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b ↦ TotalSpace.mk' F b (s b))
      x.val.val.1
  · have hL := sectionLinearization_thickenedSection_restrict₂_apply h hbJ
      (fun α hα ↦ by simpa using TauCeti.mem_kuranishiZeroSet.1 x.property α hα) hs
    intro f
    obtain ⟨t, ht⟩ := mem_transverseLocus.1 hx f
    exact ⟨(t.1, Finset.extendByZero₂ J t.2), (hL t.1 t.2).symm.trans ht⟩
  · have := subsingleton_of_mem_transverseLocus hx hs
    exact fun f ↦ ⟨0, Subsingleton.elim _ _⟩

/-- If the model space `EB` is finite-dimensional and `X_I` has a transverse point, the model
fibre `F` is finite-dimensional: the fibre of `V` there is the image of the tangent space of
`B × ∏_(α ∈ I) ℝ^{n_α}`. -/
theorem finiteDimensional_of_mem_transverseLocus [FiniteDimensional ℝ EB] {x : thickening s I}
    (hx : x ∈ transverseLocus s I) : FiniteDimensional ℝ F := by
  have : Module.Finite ℝ (TangentSpace (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) x.val) :=
    inferInstanceAs (Module.Finite ℝ (EB × ((α : I) → Obstruction α.val)))
  have : Module.Finite ℝ (V x.val.1) := Module.Finite.of_surjective
    (TauCeti.sectionLinearization (F := F) (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst
      (thickenedSection s I) x.val).toLinearMap hx
  exact Module.Finite.equiv ((trivializationAt F V x.val.1).continuousLinearEquivAt ℝ x.val.1
    (mem_baseSet_trivializationAt F V x.val.1)).toLinearEquiv

/-- **The transverse loci are open.** If `B` is a `C¹` manifold over a model with
finite-dimensional model space and the section `s` is `C¹`, the transverse locus of `X_I` is open
in `X_I`.

In the trivialization of `V` at the base point of a transverse point, the fibre coordinate of
`s_I` is `C¹` (`contMDiffAt_trivializationAt_thickenedSection`), so that it has a regular point
there, and regular points persist (Tau Ceti's `TauCeti.IsRegularPoint.eventually_isRegularPoint`).
-/
theorem isOpen_transverseLocus [FiniteDimensional ℝ EB] [IsManifold IB 1 B]
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, F)) 1 (fun b ↦ TotalSpace.mk' F b (s b)))
    (I : Finset (SectionThickeningIndex IB F V)) :
    IsOpen (transverseLocus s I) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have := finiteDimensional_of_mem_transverseLocus hx
  have hb := (mem_thickening.1 x.property).1
  have hloc := eventually_mem_baseSet_and_mdifferentiableAt_thickenedSection hb
    (hs _)
  rw [mem_transverseLocus_iff_of_mem_baseSet _ hloc.self_of_nhds.1 hloc.self_of_nhds.2,
    ← TauCeti.isRegularPoint_iff_surjective_mvfderiv] at hx
  have hev : ∀ᶠ p in 𝓝 x.val, ∀ hp : p ∈ thickening s I,
      (⟨p, hp⟩ : thickening s I) ∈ transverseLocus s I := by
    filter_upwards [hx.eventually_isRegularPoint
      (contMDiffAt_trivializationAt_thickenedSection (mod_cast le_top) hb (hs _)) le_rfl, hloc]
      with p hp hpl hpt
    exact (mem_transverseLocus_iff_of_mem_baseSet _ (x := ⟨p, hpt⟩) hpl.1 hpl.2).2
      (TauCeti.isRegularPoint_iff_surjective_mvfderiv.1 hp)
  exact (mem_nhds_subtype _ _ _).2 ⟨_, hev, fun y hy ↦ hy y.property⟩

end AnyModel

/-! ### The regular loci -/

variable {d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (d + 1)) B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V] (s : (b : B) → V b)

/-- The **regular locus** of the thickening `X_I`: the points `x = (b, e)` of the transverse locus
`transverseLocus s I`, at which the linearization `T_x(B × ∏_(α ∈ I) ℝ^{n_α}) → V b` of the
thickened section `s_I` is onto, such that, when `b` lies in the boundary of `B`, its restriction
to `T_b∂B × ∏_(α ∈ I) ℝ^{n_α}` is onto as well.

The first condition is Pardon's transversality of `s_I` (Definition 5.3.1). Pardon does not impose
the second one; without it, for `B = [0, 1]` and `s(t) = t`, the point `0` of `X_∅ = {0}` would
be regular, although it lies over `∂B` and a manifold of dimension `0` has no boundary. -/
def regLocus (I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)) : Set (thickening s I) :=
  {x | x ∈ transverseLocus s I ∧
    ∀ h : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B,
      Surjective ((TauCeti.sectionLinearization (F := F)
        ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I)
        x.val).comp
        ((TauCeti.boundaryTangentSpace (⟨x.val.1, h⟩ : (𝓡∂ (d + 1)).boundary B)).prod
          (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL)}

variable {s}

/-- A point of `X_I` is regular when it is transverse, and, over the boundary of `B`, the
restriction of the linearization of the thickened section to `T_b∂B × ∏_(α ∈ I) ℝ^{n_α}` is
onto. -/
theorem mem_regLocus {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)}
    {x : thickening s I} :
    x ∈ regLocus s I ↔ x ∈ transverseLocus s I ∧
    ∀ h : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B,
      Surjective ((TauCeti.sectionLinearization (F := F)
        ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I)
        x.val).comp
        ((TauCeti.boundaryTangentSpace (⟨x.val.1, h⟩ : (𝓡∂ (d + 1)).boundary B)).prod
          (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL) :=
  Iff.rfl

/-- The regular locus lies in the transverse locus. -/
theorem regLocus_subset_transverseLocus (I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)) :
    regLocus s I ⊆ transverseLocus s I :=
  fun _ hx ↦ (mem_regLocus.1 hx).1

/-- **The regular locus in a trivialization.** If `e` is a trivialization of `V` over a
neighbourhood of `b`, and the fibre coordinate of the thickened section in `e` is differentiable at
the point `x = (b, v)` of `X_I`, then `x` is regular exactly when the derivative of that fibre
coordinate at `x` is onto `F`, and, when `b` lies in the boundary of `B`, its restriction to
`T_b∂B × ∏_(α ∈ I) ℝ^{n_α}` is onto as well. -/
theorem mem_regLocus_iff_of_mem_baseSet (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {x : thickening s I}
    (he : x.val.1 ∈ e.baseSet)
    (hs : MDifferentiableAt ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val) :
    x ∈ regLocus s I ↔ Surjective (mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val) ∧
    ∀ h : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B,
      Surjective ((mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val).comp
        ((TauCeti.boundaryTangentSpace (⟨x.val.1, h⟩ : (𝓡∂ (d + 1)).boundary B)).prod
          (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL) := by
  have hx0 := (mem_thickening.1 x.property).2
  rw [mem_regLocus, mem_transverseLocus_iff_of_mem_baseSet e he hs,
    TauCeti.sectionLinearization_eq_symmL_comp continuousAt_fst he hs hx0,
    ← e.symm_continuousLinearEquivAt_eq' he]
  exact and_congr Iff.rfl (forall_congr' fun h ↦
    Surjective.of_comp_iff' (e.continuousLinearEquivAt ℝ x.val.1 he).symm.bijective _)

/-! ### Regularity at a zero of `s` -/

/-- **Regularity at a zero of `s` where an obstruction map is onto.** If `s b = 0`, `s` is
differentiable at `b`, `b ∈ U_β` for every `β ∈ I`, and `λ_α(b)` is onto `V b` for some `α ∈ I`,
then `(b, 0)` is a regular point of `X_I`, also when `b` lies in the boundary of `B`: the
linearization of `s_I` in the direction of `ℝ^{n_α}` is `λ_α(b)`, and that direction is tangent to
the boundary. -/
theorem mk_zero_mem_regLocus {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {b : B}
    (hb : ∀ α : I, b ∈ α.val.domain) (hs0 : s b = 0)
    (hs : MDifferentiableAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F))
      (fun b' ↦ TotalSpace.mk' F b' (s b')) b) (α : I) (hα : Surjective (α.val.map b)) :
    (⟨(b, 0), mk_zero_mem_thickening hb hs0⟩ : thickening s I) ∈ regLocus s I := by
  refine mem_regLocus.2 ⟨mk_zero_mem_transverseLocus hb hs0 hs α hα, fun h w ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_sectionLinearization_thickenedSection_zero_eq hb hs0 hs α hα w
  exact ⟨⟨(0, v), Submodule.zero_mem _, Submodule.mem_top⟩, hv⟩

/-- **The covering lemma.** If the model fibre `F` is finite-dimensional, `s b = 0` and `s` is
differentiable at `b`, there is an index `α` with `b ∈ U_α` such that `(b, 0)` is a regular point
of the thickening `X_{α}`, also when `b` lies in the boundary of `B`. The index can be taken to be
`ofTrivialization` of the trivialization of `V` at `b`, whose bundle map at `b` is onto `V b`. -/
theorem exists_mk_zero_mem_regLocus_singleton [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V (𝓡∂ (d + 1))] {b : B} (hs0 : s b = 0)
    (hs : MDifferentiableAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F))
      (fun b' ↦ TotalSpace.mk' F b' (s b')) b) :
    ∃ α : SectionThickeningIndex (𝓡∂ (d + 1)) F V, b ∈ α.domain ∧
      ∃ hx : ((b, 0) : B × ((β : ({α} : Finset _)) → Obstruction β.val)) ∈ thickening s {α},
        (⟨(b, 0), hx⟩ : thickening s {α}) ∈ regLocus s {α} :=
  exists_mk_zero_mem_singleton_of_surjective hs0 fun α hb hα ↦
    mk_zero_mem_regLocus hb hs0 hs ⟨α, Finset.mem_singleton_self α⟩ hα

/-! ### Compatibility with the footprint maps -/

/-- **Regularity along the footprint maps.** Let `I ⊆ J` and let `x` be a point of `Z_IJ`. If the
footprint `ψ_IJ(x)` is a regular point of `X_I`, then `x` is a regular point of `X_J`. It is
transverse by `mem_transverseLocus_of_footprintMap_mem`. When `s` is differentiable at the base
point of `x`, the linearization of `s_J` at `x` restricts, along the extension by zero of
`∏_(α ∈ I) ℝ^{n_α}`, to that of `s_I` at `ψ_IJ(x)`, and this restriction keeps the directions
tangent to the boundary of `B`; otherwise the fibre of `V` there is zero. -/
theorem mem_regLocus_of_footprintMap_mem
    {I J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J)
    (hx : footprintMap s h x ∈ regLocus s I) : x.val ∈ regLocus s J := by
  classical
  refine mem_regLocus.2 ⟨mem_transverseLocus_of_footprintMap_mem h x
    (regLocus_subset_transverseLocus I hx), fun hb f ↦ ?_⟩
  have hbJ := (mem_thickening.1 x.val.property).1
  -- Name the footprint `(b, v|_I)` by its coordinates, so that `hx` reads at that point.
  have hy := coe_footprintMap h x
  generalize footprintMap s h x = y at hx hy
  obtain ⟨⟨b', v'⟩, hy'⟩ := y
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
  obtain ⟨htr, hbd⟩ := mem_regLocus.1 hx
  by_cases hs : MDifferentiableAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F))
      (fun b ↦ TotalSpace.mk' F b (s b)) x.val.val.1
  · have hL := sectionLinearization_thickenedSection_restrict₂_apply h hbJ
      (fun α hα ↦ by simpa using TauCeti.mem_kuranishiZeroSet.1 x.property α hα) hs
    obtain ⟨⟨t, ht⟩, htf⟩ := hbd hb f
    exact ⟨⟨(t.1, Finset.extendByZero₂ J t.2),
      Submodule.mem_prod.2 ⟨(Submodule.mem_prod.1 ht).1, Submodule.mem_top⟩⟩,
      (hL t.1 t.2).symm.trans htf⟩
  · have := subsingleton_of_mem_transverseLocus htr hs
    exact ⟨0, Subsingleton.elim _ _⟩

/-! ### Openness of the regular loci -/

/-- **The regular loci are open.** If `B` is a `C¹` manifold and the section `s` is `C¹`, the
regular locus of `X_I` is open in `X_I`, also near points over the boundary of `B`.

In the trivialization of `V` at the base point of a regular point, the fibre coordinate of `s_I`
is `C¹` (`contMDiffAt_trivializationAt_thickenedSection`), and both conditions of regularity
persist for it (`ContMDiffAt.eventually_surjective_mvfderiv_boundaryTangentSpace_prod`). -/
theorem isOpen_regLocus [IsManifold (𝓡∂ (d + 1)) 1 B]
    (hs : ContMDiff (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
      (fun b ↦ TotalSpace.mk' F b (s b)))
    (I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)) :
    IsOpen (regLocus s I) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have := finiteDimensional_of_mem_transverseLocus (regLocus_subset_transverseLocus I hx)
  have hb := (mem_thickening.1 x.property).1
  have hloc := eventually_mem_baseSet_and_mdifferentiableAt_thickenedSection hb
    (hs _)
  rw [mem_regLocus_iff_of_mem_baseSet _ hloc.self_of_nhds.1 hloc.self_of_nhds.2] at hx
  have hev : ∀ᶠ p in 𝓝 x.val, ∀ hp : p ∈ thickening s I,
      (⟨p, hp⟩ : thickening s I) ∈ regLocus s I := by
    filter_upwards [ContMDiffAt.eventually_surjective_mvfderiv_boundaryTangentSpace_prod
      (contMDiffAt_trivializationAt_thickenedSection (mod_cast le_top) hb (hs _)) hx.1 hx.2, hloc]
      with p hp hpl hpt
    exact (mem_regLocus_iff_of_mem_baseSet _ (x := ⟨p, hpt⟩) hpl.1 hpl.2).2 hp
  exact (mem_nhds_subtype _ _ _).2 ⟨_, hev, fun y hy ↦ hy y.property⟩

end SectionThickeningIndex

end SymplecticGeometry

end
