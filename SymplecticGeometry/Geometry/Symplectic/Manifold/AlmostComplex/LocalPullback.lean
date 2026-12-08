/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.NestedOpens
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Glue

/-!
# Pulling back almost complex structures along diffeomorphisms of open sets

Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.localPullback` pulls a smooth almost complex
structure back along a local diffeomorphism. This file treats the case of a diffeomorphism `Ψ`
from an open set `U` of `X` onto an open set `V` of `Y`, followed by the inclusion of `V`: if a
map `f : X → Y` agrees with `Ψ` on `U`, then at each point of `U` the differential of `f` is
complex linear for the pullback and the structure of `Y`
(`TauCeti.SmoothAlmostComplexStructure.mfderiv_apply_localPullback_subtypeVal_comp`). This is how
a structure defined on an open set by a pullback is compared with maps defined on the whole
manifold, such as the blowdown and the map to the model in the complex blowup. In the simplest
case, where the map is the inclusion of an open set, the pullback is the restriction
(`TauCeti.SmoothAlmostComplexStructure.localPullback_subtype_val`).

Such a pullback is also the pullback along `Ψ`, in the sense of
`TauCeti.SmoothAlmostComplexStructure.pullback`, of the restriction of the structure of `Y` to `V`
(`TauCeti.SmoothAlmostComplexStructure.localPullback_subtypeVal_comp_eq_pullback`); this extends
Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.localPullback_eq_pullback`, the case `V = Y`
without the inclusion. In the same way, restricting a structure pulled back along a diffeomorphism
to an open set is pulling back the restriction along the restricted diffeomorphism
(`TauCeti.SmoothAlmostComplexStructure.restrictOpen_pullback`).

Restricting a restriction is pulling back the restriction to the image
(`TauCeti.SmoothAlmostComplexStructure.restrictOpen_restrictOpen`): for an open set `V` of an open
set `W` of `X`, `(J.restrictOpen W).restrictOpen V` is the pullback of the restriction of `J` to
the image of `V` in `X` (`TopologicalSpace.Opens.imageVal`) along the diffeomorphism
`TopologicalSpace.Opens.diffeomorphImageVal`. Pulling back along a composite of local
diffeomorphisms is pulling back twice (`TauCeti.SmoothAlmostComplexStructure.localPullback_comp`).
A local diffeomorphism that fixes a point, with the identity as its differential there, pulls a
structure back to one that agrees with it at that point
(`TauCeti.SmoothAlmostComplexStructure.localPullback_toEndomorphism_of_mfderiv_eq_id`), and so
does one that is the identity near that point
(`TauCeti.SmoothAlmostComplexStructure.localPullback_toEndomorphism_of_eventuallyEq_id`). At a
point, the pullback depends only on the germ of the map there
(`TauCeti.SmoothAlmostComplexStructure.localPullback_toEndomorphism_congr`). So a local
diffeomorphism between open sets that is the inclusion near a point pulls the restriction
of a structure back to its restriction at that point
(`TauCeti.SmoothAlmostComplexStructure.localPullback_restrictOpen_toEndomorphism_of_eventuallyEq`).

A partial diffeomorphism `G` from a manifold `N` onto an open set `T` of `M` pushes a structure
`K` of `N` forward to `T`: the pushforward is the pullback of `K` along the inverse of `G`, read as
the diffeomorphism `G.toDiffeomorphSourceTarget.symm` from `T` onto the source of `G` followed by
the inclusion of the source, so no new definition is needed. The differential of `G` is complex
linear from `K` to the pushforward (`mfderiv_apply_localPullback_toDiffeomorphSourceTarget_symm`).
Read on the tangent spaces of `M`, the pushforward at a point of `T` is the value there of Tau
Ceti's field `PartialDiffeomorph.pushforwardEndomorphism`
(`localPullback_toDiffeomorphSourceTarget_symm_apply`), so the results of either side, such as
Tau Ceti's `PartialDiffeomorph.contMDiffOn_pushforwardEndomorphism`, apply to the other.
Seen from a partial diffeomorphism `Ψ` from `N` to `M` instead, this says that the pullback of a
structure `J` of `M` to the source of `Ψ` is the field `Ψ⁻¹_* J`
(`localPullback_toDiffeomorphSourceTarget_apply`), which the differential of `Ψ` carries to `J`
(`PartialDiffeomorph.mfderiv_apply_pushforwardEndomorphism_symm_apply`); so does the differential
of `Ψ` read as a partial diffeomorphism from its source, Tau Ceti's
`PartialDiffeomorph.subtypeRestr`
(`mfderiv_subtypeRestr_apply_localPullback_toDiffeomorphSourceTarget`).
In the same way, a two-form `σ` on `M` read through the differential of `Ψ` at a point `z` of the
source tames `Ψ⁻¹_* J` at `z` exactly when `σ` tames `J` at `Ψ z`
(`PartialDiffeomorph.forall_eval₂_mfderiv_pushforwardEndomorphism_symm_pos_iff`).
At a point where the differential of `G` is also complex linear from `K` to a structure `J` of
`M`, the pushforward agrees with `J` at the image point
(`localPullback_toDiffeomorphSourceTarget_symm_apply_of_mfderiv`). So the pushforward on `T` and
`J` on an open set `V` agree on the overlap of the two-set cover when `G` is complex linear there
(`agreeOnOverlaps_localPullback_toDiffeomorphSourceTarget_symm`), and they can be glued by
`TauCeti.SmoothAlmostComplexStructure.glue`. When `N` is a finite-dimensional normed space and
`K` is the constant structure of a linear complex structure, the pushforward is integrable, by
`TauCeti.AlmostComplexStructure.isIntegrable_constSmooth` and
`TauCeti.SmoothAlmostComplexStructure.IsIntegrable.localPullback`.

A smooth map `φ` that is a local diffeomorphism at `x` and pseudoholomorphic near `x` agrees,
on its source, with a partial diffeomorphism that is defined at `x`, pseudoholomorphic at each
point of its source, and whose source lies in any given neighbourhood of `x`
(`IsLocalDiffeomorphAt.exists_partialDiffeomorph_isPseudoholomorphicAt`, from Tau Ceti's
`IsLocalDiffeomorphAt.exists_partialDiffeomorph_eqOn`).

Let `σ` be a nondegenerate two-form on a Hausdorff σ-compact manifold `M`, and `K` a smooth
almost complex structure on an open set `W` such that `σ` is compatible with `K` near a
compact subset `A` of `W`. Then some smooth almost complex structure on `M` that is compatible
with `σ` restricts to `K` on a neighbourhood of `A`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_restrictOpen_eq_of_isCompact`). This
is Tau Ceti's `PartialDiffeomorph.exists_compatible_mfderiv_apply_eq` for the inclusion of `W`,
read as the partial diffeomorphism `PartialDiffeomorph.subtypeVal`, with a compact neighbourhood
of `A` in place of its compact set; when `W` is empty, Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible` gives the structure. The hypothesis
may also be given as the compatibility of the restriction of `σ` to `W` with `K`, in the same
namespace (`exists_compatible_restrictOpen_eq_of_isCompact_of_compatible`). The case of a
point `p` of `W` is `TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_restrictOpen_eq`.
In particular, for a local diffeomorphism `q` from `W` to a manifold
with a structure `J'` and a two-form `τ` compatible with `J'` near the image of `p`, where `q`
pulls `τ` back to `σ`, the structure can be taken to be the pullback of `J'` along `q` near `p`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_restrictOpen_eq_localPullback`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Section
  4.1, for the relative existence of compatible almost complex structures
-/

public section

open TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {U : Opens X} {V : Opens Y}

/-- Let `f : X → Y` agree on an open set `U` with a diffeomorphism `Ψ` from `U` onto an open set
`V`. Then at each point of `U`, the differential of `f` is complex linear for the pullback of a
structure `K` of `Y` along `Ψ` (followed by the inclusion of `V`) and for `K`. -/
theorem mfderiv_apply_localPullback_subtypeVal_comp (Ψ : U ≃ₘ^∞⟮I, I'⟯ V) {f : X → Y}
    (hf : ∀ x : U, f x = Ψ x) (K : SmoothAlmostComplexStructure I' Y) (x : U)
    (v : TangentSpace I x) :
    mfderiv I I' f x (localPullback Ψ.isLocalDiffeomorph_subtypeVal_comp K x v) =
      K (f x) (mfderiv I I' f x v) := by
  have hΨ : (fun u : U ↦ (Ψ u : Y)) = f ∘ Subtype.val := funext fun u ↦ (hf u).symm
  have hmf : ∀ w : TangentSpace I x,
      mfderiv I I' (fun u : U ↦ (Ψ u : Y)) x w = mfderiv I I' f x w := fun w ↦ by
    rw [hΨ]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply w
  rw [← hmf, mfderiv_localPullback_apply, hmf, hf x]

/-- Pulling `J` back along the inclusion of an open set `W` is restricting it to `W`. -/
@[simp]
theorem localPullback_subtype_val (J : SmoothAlmostComplexStructure I X) (W : Opens X) :
    localPullback (TauCeti.isLocalDiffeomorph_subtype_val (U := W)) J = J.restrictOpen W :=
  ((eq_localPullback_iff_isPseudoholomorphic _ J (J.restrictOpen W)).2
    (isPseudoholomorphic_subtype_val J W)).symm

/-- The pullback of a structure `K` of `Y` along a diffeomorphism `Ψ` from `U` onto an open set
`V`, followed by the inclusion of `V`, is the pullback along `Ψ` of the restriction of `K` to
`V`. -/
@[simp]
theorem localPullback_subtypeVal_comp_eq_pullback [FiniteDimensional ℝ E']
    (Ψ : U ≃ₘ^∞⟮I, I'⟯ V) (K : SmoothAlmostComplexStructure I' Y) :
    localPullback Ψ.isLocalDiffeomorph_subtypeVal_comp K = pullback Ψ (K.restrictOpen V) :=
  ((eq_localPullback_iff_isPseudoholomorphic _ _ _).2
    ((isPseudoholomorphic_subtype_val K V).comp (isPseudoholomorphic_pullback Ψ _))).symm

/-- Let a diffeomorphism `φ : X → Y` map the open set `U` onto the open set `V`. Restricting the
pullback of `K` along `φ` to `U` is pulling back the restriction of `K` to `V` along the
restriction `φ.subtype h : U → V` of `φ`. -/
theorem restrictOpen_pullback [FiniteDimensional ℝ E'] (φ : X ≃ₘ⟮I, I'⟯ Y)
    (h : ∀ x, x ∈ U ↔ φ x ∈ V) (K : SmoothAlmostComplexStructure I' Y) :
    (pullback φ K).restrictOpen U = pullback (φ.subtype h) (K.restrictOpen V) := by
  rw [← localPullback_subtypeVal_comp_eq_pullback, eq_localPullback_iff_isPseudoholomorphic]
  have hcomp : (fun u : U ↦ (φ.subtype h u : Y)) = φ ∘ Subtype.val :=
    funext (φ.subtype_apply_coe h)
  rw [hcomp]
  exact (isPseudoholomorphic_pullback φ K).comp (isPseudoholomorphic_subtype_val _ U)

/-- Restricting the restriction of `J` to `W` further to an open set `V` of `W` is pulling back,
along the diffeomorphism of `V` onto its image in `X`, the restriction of `J` to that image. -/
theorem restrictOpen_restrictOpen (J : SmoothAlmostComplexStructure I X)
    {W : Opens X} (V : Opens W) :
    (J.restrictOpen W).restrictOpen V =
      pullback (Opens.diffeomorphImageVal V) (J.restrictOpen (Opens.imageVal V)) := by
  rw [← localPullback_subtypeVal_comp_eq_pullback, eq_localPullback_iff_isPseudoholomorphic]
  have hcomp : (fun x : V ↦ (Opens.diffeomorphImageVal (I := I) (n := ∞) V x : X)) =
      Subtype.val ∘ Subtype.val :=
    funext (Opens.coe_diffeomorphImageVal_apply V)
  rw [hcomp]
  exact (isPseudoholomorphic_subtype_val J W).comp (isPseudoholomorphic_subtype_val _ V)

/-- Pulling back along a composite `g ∘ f` of local diffeomorphisms is pulling back along `g` and
then along `f`. -/
theorem localPullback_comp {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace Z] [ChartedSpace H'' Z] [IsManifold I'' ∞ Z]
    {f : Z → X} {g : X → Y} (hf : IsLocalDiffeomorph I'' I ∞ f) (hg : IsLocalDiffeomorph I I' ∞ g)
    (hgf : IsLocalDiffeomorph I'' I' ∞ (g ∘ f))
    (K : SmoothAlmostComplexStructure I' Y) :
    localPullback hgf K = localPullback hf (localPullback hg K) :=
  ((eq_localPullback_iff_isPseudoholomorphic _ _ _).2
    ((isPseudoholomorphic_localPullback hg K).comp (isPseudoholomorphic_localPullback hf _))).symm

/-- Let a local diffeomorphism `q : X → X` fix `x`, with the identity as its differential at `x`.
Then the pullback of `J` along `q` agrees with `J` at `x`. -/
theorem localPullback_toEndomorphism_of_mfderiv_eq_id {q : X → X}
    (hq : IsLocalDiffeomorph I I ∞ q) (J : SmoothAlmostComplexStructure I X) {x : X}
    (hqx : q x = x) (hdq : ∀ v : TangentSpace I x, mfderiv I I q x v = v) :
    (localPullback hq J).toEndomorphism x = J.toEndomorphism x := by
  ext v
  apply (hq.isInvertible_mfderiv (by simp) x).injective
  rw [mfderiv_localPullback_apply, hdq, hdq]
  exact J.apply_congr hqx _

/-- A local diffeomorphism `q : X → X` that is the identity near `x` pulls `J` back to a
structure that agrees with `J` at `x`. -/
theorem localPullback_toEndomorphism_of_eventuallyEq_id {q : X → X}
    (hq : IsLocalDiffeomorph I I ∞ q) (J : SmoothAlmostComplexStructure I X) {x : X}
    (h : q =ᶠ[𝓝 x] id) :
    (localPullback hq J).toEndomorphism x = J.toEndomorphism x :=
  localPullback_toEndomorphism_of_mfderiv_eq_id hq J h.eq_of_nhds fun v ↦ by
    rw [h.mfderiv_eq, mfderiv_id]; exact ContinuousLinearMap.id_apply v

/-- At a point `z`, the pullback of `J` along a local diffeomorphism depends only on the germ of
the map at `z`: two local diffeomorphisms that agree near `z` pull `J` back to structures that
agree at `z`. -/
theorem localPullback_toEndomorphism_congr {f g : X → Y} (hf : IsLocalDiffeomorph I I' ∞ f)
    (hg : IsLocalDiffeomorph I I' ∞ g) (J : SmoothAlmostComplexStructure I' Y) {z : X}
    (hfg : f =ᶠ[𝓝 z] g) :
    (localPullback hf J).toEndomorphism z = (localPullback hg J).toEndomorphism z := by
  ext v
  -- `mfderiv_eq` gives the differentials up to `tangentSpaceCast`, the identity of the model
  -- space between the tangent spaces at `f z` and `g z`, for which Mathlib has no lemma.
  have hd (w : TangentSpace I z) : mfderiv I I' f z w = mfderiv I I' g z w :=
    DFunLike.congr_fun hfg.mfderiv_eq w
  apply (hf.isInvertible_mfderiv (by simp) z).injective
  rw [mfderiv_localPullback_apply, hd, hd, mfderiv_localPullback_apply]
  exact J.apply_congr hfg.eq_of_nhds _

/-- Let a local diffeomorphism `q : U → V` between open sets of `X`, followed by the inclusion of
`V`, agree with the inclusion of `U` near `x`. Then at `x` the pullback along `q` of the
restriction of `J` to `V` is the restriction of `J` to `U`. -/
theorem localPullback_restrictOpen_toEndomorphism_of_eventuallyEq {U V : Opens X} {q : U → V}
    (hq : IsLocalDiffeomorph I I ∞ q) (J : SmoothAlmostComplexStructure I X) {x : U}
    (hqx : (fun y ↦ (q y : X)) =ᶠ[𝓝 x] Subtype.val) :
    (localPullback hq (J.restrictOpen V)).toEndomorphism x =
      (J.restrictOpen U).toEndomorphism x := by
  have hq' : IsLocalDiffeomorph I I ∞ (Subtype.val ∘ q) :=
    IsLocalDiffeomorph.subtypeVal_comp_iff.2 hq
  rw [← localPullback_subtype_val J V, ← localPullback_comp hq _ hq',
    ← localPullback_subtype_val J U]
  exact localPullback_toEndomorphism_congr hq' _ J hqx

end TauCeti.SmoothAlmostComplexStructure

/-! ### The pushforward along a partial diffeomorphism -/

namespace TauCeti.SmoothAlmostComplexStructure

variable {EN HN N E H M : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (G : PartialDiffeomorph IN I N M ∞) (K : SmoothAlmostComplexStructure IN N)

/-- A partial diffeomorphism `G` from `N` to `M` is pseudoholomorphic from a structure `K` of `N`
to the pushforward of `K` by `G` on the target of `G`, the pullback of `K`
along `G⁻¹`: at a point `z` of the source, `dG_z (K v) = (G_* K) (dG_z v)`. -/
theorem mfderiv_apply_localPullback_toDiffeomorphSourceTarget_symm {z : N} (hz : z ∈ G.source)
    (v : TangentSpace IN z) :
    mfderiv IN I G z (K z v) =
      localPullback G.toDiffeomorphSourceTarget.symm.isLocalDiffeomorph_subtypeVal_comp K
        ⟨G z, G.map_source hz⟩ (mfderiv IN I G z v) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- The differential of `G⁻¹` at `G z` is injective, with left inverse the differential of `G`.
  have hinj : Function.Injective (mfderiv I IN G.symm (G z)) :=
    Function.LeftInverse.injective (G.mfderiv_apply_mfderiv_symm_apply hn (G.map_source hz))
  have h := mfderiv_apply_localPullback_subtypeVal_comp G.toDiffeomorphSourceTarget.symm
    (f := G.symm) (fun y ↦ (G.toDiffeomorphSourceTarget_symm_apply_coe y).symm) K
    ⟨G z, G.map_source hz⟩ (mfderiv IN I G z v)
  apply hinj
  rw [h, G.mfderiv_symm_apply_mfderiv_apply hn hz, G.mfderiv_symm_apply_mfderiv_apply hn hz]
  -- `G⁻¹ (G z)` is `z`.
  exact (K.apply_congr (G.left_inv hz) v).symm

/-- The pushforward of `K` by `G` on the target of `G`, the pullback of `K` along `G⁻¹`, read on
the tangent spaces of `M` through `Manifold.tangentSpaceOpenEquiv`, is Tau Ceti's field
`G.pushforwardEndomorphism K`.

Here `hq` is any proof that `G⁻¹` is a local diffeomorphism on the target, such as
`G.toDiffeomorphSourceTarget.symm.isLocalDiffeomorph_subtypeVal_comp`. The map is written as
`G.toPartialEquiv.symm`, the form to which `simp` brings it, so that `simp` can use this lemma. -/
@[simp]
theorem localPullback_toDiffeomorphSourceTarget_symm_apply
    (hq : IsLocalDiffeomorph I IN ∞
      (fun y : Opens.mk G.target G.open_target ↦ G.toPartialEquiv.symm y))
    (x : Opens.mk G.target G.open_target) (v : TangentSpace I x) :
    localPullback hq K x v =
      (Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (G.pushforwardEndomorphism K x (Manifold.tangentSpaceOpenEquiv (I := I) x v)) := by
  -- Replace `hq` by the proof for `G.toDiffeomorphSourceTarget.symm`, whose map is the same.
  have hmap : (fun y : Opens.mk G.target G.open_target ↦
      (G.toDiffeomorphSourceTarget.symm y : N)) =
      fun y : Opens.mk G.target G.open_target ↦ G.toPartialEquiv.symm y :=
    funext fun y ↦ by simp
  have h₀ := G.toDiffeomorphSourceTarget.symm.isLocalDiffeomorph_subtypeVal_comp
  have key : ∀ (q : Opens.mk G.target G.open_target → N) (hq' : IsLocalDiffeomorph I IN ∞ q),
      q = (fun y ↦ (G.toDiffeomorphSourceTarget.symm y : N)) →
        localPullback hq' K x v = localPullback h₀ K x v := by
    rintro q hq' rfl
    rfl
  rw [key _ hq hmap.symm]
  obtain ⟨y, hy⟩ := x
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ G.source, G z = y := ⟨G.symm y, G.map_target hy, G.right_inv hy⟩
  obtain ⟨u, hu⟩ := (G.isInvertible_mfderiv (by simp) hz).surjective
    (Manifold.tangentSpaceOpenEquiv (I := I) _ v)
  rw [Manifold.tangentSpaceOpenEquiv_apply] at hu
  rw [Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_symm_apply, ← hu,
    G.pushforwardEndomorphism_mfderiv_apply K hz,
    mfderiv_apply_localPullback_toDiffeomorphSourceTarget_symm G K hz]

/-- The pushforward of `K` by `G` agrees with a structure `J` of `M` at the image `G z` of a
point `z` of the source at which the differential of `G` is complex linear from `K` to `J`. -/
theorem localPullback_toDiffeomorphSourceTarget_symm_apply_of_mfderiv {z : N}
    (hz : z ∈ G.source) {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ v : TangentSpace IN z,
      mfderiv IN I G z (K z v) = J (G z) (mfderiv IN I G z v))
    (w : TangentSpace I (G z)) :
    localPullback G.toDiffeomorphSourceTarget.symm.isLocalDiffeomorph_subtypeVal_comp K
        ⟨G z, G.map_source hz⟩ w =
      J.restrictOpen ⟨G.target, G.open_target⟩ ⟨G z, G.map_source hz⟩ w := by
  obtain ⟨u, rfl⟩ := (G.isInvertible_mfderiv (by simp) hz).surjective w
  rw [← mfderiv_apply_localPullback_toDiffeomorphSourceTarget_symm G K hz, hJ]
  refine ((J.restrictOpen_apply _ _ _).trans ?_).symm
  rw [Manifold.tangentSpaceOpenEquiv_symm_apply]
  exact congrArg (J (G z)) (Manifold.tangentSpaceOpenEquiv_apply (I := I) _ _)

/-- **Gluing the pushforward with a structure on an open set.** Let `J` be a structure of `M` and
`V` an open set of `M`, such that the differential of `G` is complex linear from `K` to `J` at
every point of the source that `G` maps into `V`. Then the pushforward of `K` by `G` on the
target of `G` and the restriction of `J` to `V` agree on the overlap, so that they can be glued
(`TauCeti.SmoothAlmostComplexStructure.glue`) when the two sets cover `M`. -/
theorem agreeOnOverlaps_localPullback_toDiffeomorphSourceTarget_symm
    {J : SmoothAlmostComplexStructure I M} {V : Opens M}
    (hJ : ∀ z ∈ G.source, G z ∈ V → ∀ v : TangentSpace IN z,
      mfderiv IN I G z (K z v) = J (G z) (mfderiv IN I G z v)) :
    AgreeOnOverlaps (fun b ↦ bif b then ⟨G.target, G.open_target⟩ else V)
      (Bool.rec (motive := fun b ↦ SmoothAlmostComplexStructure I
          ↥(bif b then (⟨G.target, G.open_target⟩ : Opens M) else V))
        (J.restrictOpen V)
        (localPullback G.toDiffeomorphSourceTarget.symm.isLocalDiffeomorph_subtypeVal_comp K)) := by
  rw [agreeOnOverlaps_bool_iff]
  intro x h₀ h₁ v
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ G.source, G z = x := ⟨G.symm x, G.map_target h₁, G.right_inv h₁⟩
  refine Eq.trans ?_ (congrArg _
    (localPullback_toDiffeomorphSourceTarget_symm_apply_of_mfderiv G K hz (hJ z hz h₀) _).symm)
  simp only [restrictOpen_apply, ContinuousLinearEquiv.apply_symm_apply]

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.SmoothAlmostComplexStructure

variable {EN HN N E H M : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (Ψ : PartialDiffeomorph IN I N M ∞) (J : SmoothAlmostComplexStructure I M)

omit [IsManifold IN ∞ N] in
/-- At each point `z` of the source of a partial diffeomorphism `Ψ` from `N` to `M`, the
differential of `Ψ` carries the field `Ψ⁻¹_* J` at `z`, that `Ψ⁻¹` pushes `J` forward to, to `J`
at `Ψ z`. -/
theorem _root_.PartialDiffeomorph.mfderiv_apply_pushforwardEndomorphism_symm_apply {z : N}
    (hz : z ∈ Ψ.source) (v : TangentSpace IN z) :
    mfderiv IN I Ψ z (Ψ.symm.pushforwardEndomorphism J z v) = J (Ψ z) (mfderiv IN I Ψ z v) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- Apply the differential of `Ψ⁻¹` at `Ψ z`, which is injective.
  apply (Ψ.symm.isInvertible_mfderiv hn (Ψ.map_source hz)).injective
  rw [Ψ.mfderiv_symm_apply_mfderiv_apply hn hz, PartialDiffeomorph.pushforwardEndomorphism_apply]
  -- `Ψ.symm.symm` is `Ψ` by definition.
  rfl

omit [IsManifold IN ∞ N] in
/-- **Taming moves through a partial diffeomorphism.** At a point `z` of the source of `Ψ`, a
two-form `σ` on `M`, read through the differential of `Ψ` at `z`, tames the field `Ψ⁻¹_* J` at
`z` exactly when `σ` tames `J` at `Ψ z`. -/
theorem _root_.PartialDiffeomorph.forall_eval₂_mfderiv_pushforwardEndomorphism_symm_pos_iff
    (σ : SmoothTwoForm I M) {z : N} (hz : z ∈ Ψ.source) :
    (∀ u : TangentSpace IN z, u ≠ 0 → 0 < σ.eval₂ (Ψ z) (mfderiv IN I Ψ z u)
        (mfderiv IN I Ψ z (Ψ.symm.pushforwardEndomorphism J z u))) ↔
      ∀ v : TangentSpace I (Ψ z), v ≠ 0 → 0 < σ.eval₂ (Ψ z) v (J (Ψ z) v) := by
  obtain ⟨e, he⟩ := Ψ.isInvertible_mfderiv (by simp) hz
  simp_rw [Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J hz, ← he,
    ContinuousLinearEquiv.coe_coe]
  refine ⟨fun h v hv ↦ ?_, fun h u hu ↦ h _ (e.map_ne_zero_iff.2 hu)⟩
  simpa using h (e.symm v) (e.symm.map_ne_zero_iff.2 hv)

/-- The pullback of `J` to the source of `Ψ`, along `Ψ` read as the diffeomorphism from its source
onto its target followed by the inclusion of the target, is at each point of the source the field
`Ψ⁻¹_* J` that `Ψ⁻¹` pushes `J` forward to. This is
`localPullback_toDiffeomorphSourceTarget_symm_apply` for `Ψ⁻¹`, stated from the side of `Ψ`. -/
theorem localPullback_toDiffeomorphSourceTarget_apply [FiniteDimensional ℝ EN]
    (z : (⟨Ψ.source, Ψ.open_source⟩ : Opens N)) (v : TangentSpace IN z) :
    localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J z v =
      Ψ.symm.pushforwardEndomorphism J z v := by
  apply (Ψ.isInvertible_mfderiv (by simp) z.property).injective
  exact (mfderiv_apply_localPullback_subtypeVal_comp Ψ.toDiffeomorphSourceTarget
    (fun x ↦ (Ψ.toDiffeomorphSourceTarget_apply_coe x).symm) J z v).trans
    (Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J z.property v).symm

/-- Read as a partial diffeomorphism from its source `S`, defined on all of `S`
(`PartialDiffeomorph.subtypeRestr_source_eq_univ`), `Ψ` has at every point a differential that
carries the pullback of `J` to `S` to `J`. -/
theorem mfderiv_subtypeRestr_apply_localPullback_toDiffeomorphSourceTarget
    [FiniteDimensional ℝ EN] (hS : Nonempty (⟨Ψ.source, Ψ.open_source⟩ : Opens N))
    (z : (⟨Ψ.source, Ψ.open_source⟩ : Opens N)) (v : TangentSpace IN z) :
    mfderiv IN I (Ψ.subtypeRestr _ hS) z
        (localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J z v) =
      J (Ψ.subtypeRestr _ hS z) (mfderiv IN I (Ψ.subtypeRestr _ hS) z v) := by
  rw [Ψ.mfderiv_subtypeRestr_apply, Ψ.mfderiv_subtypeRestr_apply,
    localPullback_toDiffeomorphSourceTarget_apply, Ψ.subtypeRestr_apply]
  exact Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J z.property v

end TauCeti.SmoothAlmostComplexStructure

section PartialDiffeomorph

open Filter Set TauCeti
open scoped Topology

variable {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]

/-- **Pseudoholomorphic partial diffeomorphisms from a local diffeomorphism.** Let `φ : X → Y` be a
local diffeomorphism at `x` that is pseudoholomorphic from `J₀` to `J` near `x`. Then every
neighbourhood `U` of `x` contains the source of a partial diffeomorphism `Φ` that is defined at
`x`, agrees with `φ` on its source, and is pseudoholomorphic from `J₀` to `J` at each point of its
source. -/
theorem IsLocalDiffeomorphAt.exists_partialDiffeomorph_isPseudoholomorphicAt {x : X}
    {φ : X → Y} (hφ : IsLocalDiffeomorphAt I I' ∞ φ x) {J₀ : SmoothAlmostComplexStructure I X}
    {J : SmoothAlmostComplexStructure I' Y}
    (hJ : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt J₀ J φ y) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ Φ : PartialDiffeomorph I I' X Y ∞, x ∈ Φ.source ∧ Φ.source ⊆ U ∧ EqOn φ Φ Φ.source ∧
      ∀ y ∈ Φ.source, IsPseudoholomorphicAt J₀ J Φ y := by
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hU hJ)
  obtain ⟨Φ, hxΦ, hΦW, hφΦ⟩ := hφ.exists_partialDiffeomorph_eqOn hWo hxW
  refine ⟨Φ, hxΦ, fun y hy ↦ (hWsub (hΦW hy)).1, hφΦ, fun y hy ↦ ?_⟩
  exact (hWsub (hΦW hy)).2.congr_of_eventuallyEq
    (eventuallyEq_of_mem (Φ.open_source.mem_nhds hy) hφΦ).symm

end PartialDiffeomorph

/-! ### Compatible structures prescribed near a compact subset of an open set -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Filter Set TopologicalSpace
open scoped Topology

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {σ : SmoothTwoForm I M} {W : Opens M} {p : M}

/-- **A compatible structure prescribed near a compact set.** Let `σ` be a nondegenerate two-form
on a Hausdorff σ-compact manifold `M`, `W` an open set, `A` a compact subset of `W`, and `K` a
smooth almost complex structure on `W` such that, at the points of `W` near `A`, `σ` (read on the
tangent spaces of `W`) is invariant under `K` and tames it. Then there are a smooth almost complex
structure `J` on `M` compatible with `σ` and an open set `B` with `A ⊆ B ⊆ W` on which the
restriction of `J` to `W` is `K`. -/
theorem exists_compatible_restrictOpen_eq_of_isCompact (hσ : σ.IsNondegenerate)
    (K : SmoothAlmostComplexStructure I W) {A : Set W} (hA : IsCompact A)
    (hK : ∀ᶠ y : W in 𝓝ˢ A,
      (∀ v w : TangentSpace I y,
        σ.eval₂ y (Manifold.tangentSpaceOpenEquiv y (K y v))
            (Manifold.tangentSpaceOpenEquiv y (K y w)) =
          σ.eval₂ y (Manifold.tangentSpaceOpenEquiv y v) (Manifold.tangentSpaceOpenEquiv y w)) ∧
        ∀ v : TangentSpace I y, v ≠ 0 →
          0 < σ.eval₂ y (Manifold.tangentSpaceOpenEquiv y v)
            (Manifold.tangentSpaceOpenEquiv y (K y v))) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      ∃ B : Set M, IsOpen B ∧ Subtype.val '' A ⊆ B ∧ B ⊆ W ∧
        ∀ y : W, (y : M) ∈ B → (J.restrictOpen W).toEndomorphism y = K.toEndomorphism y := by
  rcases isEmpty_or_nonempty W with hW | hW
  · -- On an empty `W` there is nothing to prescribe.
    obtain ⟨J, hJ⟩ := hσ.exists_compatible
    refine ⟨J, hJ, ∅, isOpen_empty, ?_, empty_subset _, fun y ↦ isEmptyElim y⟩
    rintro _ ⟨y, -, -⟩
    exact isEmptyElim y
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨U, hUo, hAU, hUK⟩ := mem_nhdsSet_iff_exists.1 hK
  obtain ⟨C, hC, hAC, hCU⟩ := exists_compact_between hA hUo hAU
  -- The forms `σ_y` on the tangent spaces of `W`, which `tangentSpaceOpenEquiv` identifies with
  -- those of `M` by the identity.
  let τ : ∀ y : W, SymplecticForm (TangentSpace I y) := fun y ↦ hσ.symplecticFormAt (y : M)
  have hτ (y : W) (v w : TangentSpace I y) : τ y v w =
      σ.eval₂ y (Manifold.tangentSpaceOpenEquiv y v) (Manifold.tangentSpaceOpenEquiv y w) :=
    (symplecticFormAt_apply hσ (y : M) v w).trans (by rw [Manifold.tangentSpaceOpenEquiv_apply,
      Manifold.tangentSpaceOpenEquiv_apply])
  have hτK : ∀ y ∈ U, (τ y).Compatible (K.almostComplexStructureAt y) := fun y hy ↦
    SymplecticForm.Compatible.of_tames
      ((SymplecticForm.invariant_iff _ _).2 fun v w ↦ by
        simpa only [hτ, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
          (hUK hy).1 v w)
      fun v hv ↦ by
        simpa only [hτ, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
          (hUK hy).2 v hv
  -- The inclusion of `W`, as a partial diffeomorphism, has the canonical identification of
  -- tangent spaces as its differential.
  let ι := PartialDiffeomorph.subtypeVal I ∞ W hW
  have hι₀ (y : W) : ι y = y := congrFun (PartialDiffeomorph.coe_subtypeVal W hW) y
  have hι (y : W) (v : TangentSpace I y) :
      mfderiv I I ι y v = Manifold.tangentSpaceOpenEquiv y v := by
    rw [PartialDiffeomorph.coe_subtypeVal, Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
  -- Extend `K` from `C` along the inclusion of `W`.
  obtain ⟨J, hJ, hJC⟩ := ι.exists_compatible_mfderiv_apply_eq K hσ hUo (by simp [ι]) τ hτK
    (fun y _ v w ↦ by rw [hι, hι, hτ, hι₀]) hC hCU
  refine ⟨J, hJ, Subtype.val '' interior C, W.isOpen.isOpenMap_subtypeVal _ isOpen_interior,
    image_mono hAC, Subtype.coe_image_subset _ _, fun y hy ↦ ?_⟩
  obtain ⟨y', hy', hyy'⟩ := hy
  obtain rfl := Subtype.ext hyy'
  ext v
  have h := hJC y' (interior_subset hy') v
  rw [hι, hι, hι₀] at h
  refine (SmoothAlmostComplexStructure.restrictOpen_apply J W y' v).trans ?_
  rw [← h, ContinuousLinearEquiv.symm_apply_apply]

/-- Let `σ` be a nondegenerate two-form on a Hausdorff σ-compact manifold `M`, `W` an open set, `A`
a compact subset of `W`, and `K` a smooth almost complex structure on `W` with which the
restriction of `σ` to `W` is compatible at the points near `A`. Then there are a smooth almost
complex structure `J` on `M` compatible with `σ` and an open set `B` with `A ⊆ B ⊆ W` on which the
restriction of `J` to `W` is `K`. -/
theorem exists_compatible_restrictOpen_eq_of_isCompact_of_compatible (hσ : σ.IsNondegenerate)
    (K : SmoothAlmostComplexStructure I W) {A : Set W} (hA : IsCompact A)
    (hK : ∀ᶠ y : W in 𝓝ˢ A,
      ((hσ.mpullback_subtype_val W).symplecticFormAt y).Compatible (K.almostComplexStructureAt y)) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      ∃ B : Set M, IsOpen B ∧ Subtype.val '' A ⊆ B ∧ B ⊆ W ∧
        ∀ y : W, (y : M) ∈ B → (J.restrictOpen W).toEndomorphism y = K.toEndomorphism y := by
  refine hσ.exists_compatible_restrictOpen_eq_of_isCompact K hA (hK.mono fun y hy ↦ ?_)
  refine ⟨fun v w ↦ ?_, fun v hv ↦ ?_⟩
  · simpa only [SmoothTwoForm.eval₂_mpullback_subtype_val, symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      Manifold.tangentSpaceOpenEquiv_apply] using hy.invariant_apply v w
  · simpa only [SmoothTwoForm.eval₂_mpullback_subtype_val, symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      Manifold.tangentSpaceOpenEquiv_apply] using hy.associated_pos hv

/-- **A compatible structure prescribed near a point.** Let `σ` be a nondegenerate two-form on a
Hausdorff σ-compact manifold `M`, `W` an open set containing `p`, and `K` a smooth almost complex
structure on `W` such that, at the points of `W` near `p`, `σ` (read on the tangent spaces of `W`)
is invariant under `K` and tames it. Then there are a smooth almost complex structure `J` on `M`
compatible with `σ` and an open set `B` with `p ∈ B ⊆ W` on which the restriction of `J` to `W`
is `K`. -/
theorem exists_compatible_restrictOpen_eq (hσ : σ.IsNondegenerate) (hp : p ∈ W)
    (K : SmoothAlmostComplexStructure I W)
    (hK : ∀ᶠ y : W in 𝓝 ⟨p, hp⟩,
      (∀ v w : TangentSpace I y,
        σ.eval₂ y (Manifold.tangentSpaceOpenEquiv y (K y v))
            (Manifold.tangentSpaceOpenEquiv y (K y w)) =
          σ.eval₂ y (Manifold.tangentSpaceOpenEquiv y v) (Manifold.tangentSpaceOpenEquiv y w)) ∧
        ∀ v : TangentSpace I y, v ≠ 0 →
          0 < σ.eval₂ y (Manifold.tangentSpaceOpenEquiv y v)
            (Manifold.tangentSpaceOpenEquiv y (K y v))) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      ∃ B : Set M, IsOpen B ∧ p ∈ B ∧ B ⊆ W ∧
        ∀ y : W, (y : M) ∈ B → (J.restrictOpen W).toEndomorphism y = K.toEndomorphism y := by
  obtain ⟨J, hJ, B, hB, hAB, hBW, hJB⟩ :=
    hσ.exists_compatible_restrictOpen_eq_of_isCompact K isCompact_singleton
      (by rwa [nhdsSet_singleton])
  exact ⟨J, hJ, B, hB, hAB (mem_image_of_mem _ (mem_singleton _)), hBW, hJB⟩

/-- **A compatible structure equal near a point to a pullback.** Let `σ` be a nondegenerate
two-form on a Hausdorff σ-compact manifold `M`, `W` an open set containing `p`, and
`q : W → N` a local diffeomorphism into a manifold `N` with a smooth almost complex structure
`J'` and a two-form `τ`. Suppose that at each point `y` of `W` near `p` the differential of `q`
pulls `τ` back to `σ`, and `τ` is invariant under `J'` and tames it at `q y`. Then there are a
smooth almost complex structure `J` on `M` compatible with `σ` and an open set `B` with
`p ∈ B ⊆ W` on which the restriction of `J` to `W` is the pullback of `J'` along `q`. -/
theorem exists_compatible_restrictOpen_eq_localPullback (hσ : σ.IsNondegenerate) (hp : p ∈ W)
    {q : W → N} (hq : IsLocalDiffeomorph I I' ∞ q) (J' : SmoothAlmostComplexStructure I' N)
    (τ : SmoothTwoForm I' N)
    (hτ : ∀ᶠ y : W in 𝓝 ⟨p, hp⟩, ∀ v w : TangentSpace I y,
      τ.eval₂ (q y) (mfderiv I I' q y v) (mfderiv I I' q y w) =
        σ.eval₂ y (Manifold.tangentSpaceOpenEquiv y v) (Manifold.tangentSpaceOpenEquiv y w))
    (hJ' : ∀ᶠ y : W in 𝓝 ⟨p, hp⟩,
      (∀ v w : TangentSpace I' (q y),
        τ.eval₂ (q y) (J' (q y) v) (J' (q y) w) = τ.eval₂ (q y) v w) ∧
        ∀ v : TangentSpace I' (q y), v ≠ 0 → 0 < τ.eval₂ (q y) v (J' (q y) v)) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      ∃ B : Set M, IsOpen B ∧ p ∈ B ∧ B ⊆ W ∧
        ∀ y : W, (y : M) ∈ B → (J.restrictOpen W).toEndomorphism y =
          (SmoothAlmostComplexStructure.localPullback hq J').toEndomorphism y := by
  refine hσ.exists_compatible_restrictOpen_eq hp _ ?_
  filter_upwards [hτ, hJ'] with y hτy ⟨hinv, htames⟩
  refine ⟨fun v w ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← hτy, ← hτy, SmoothAlmostComplexStructure.mfderiv_localPullback_apply,
      SmoothAlmostComplexStructure.mfderiv_localPullback_apply, hinv]
  · rw [← hτy, SmoothAlmostComplexStructure.mfderiv_localPullback_apply]
    refine htames _ fun h ↦ hv ?_
    exact (hq.isInvertible_mfderiv (by simp) y).injective (h.trans (map_zero _).symm)

end TauCeti.SmoothTwoForm.IsNondegenerate
