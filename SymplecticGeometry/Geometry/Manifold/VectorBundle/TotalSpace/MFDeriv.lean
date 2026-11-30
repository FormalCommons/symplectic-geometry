/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

/-!
# Derivatives of the inclusions of the fibres into the total space

For a vector bundle `V` with model fibre `F` over a manifold `B`, this file studies the maps
`TotalSpace.mk b : V b → TotalSpace F V` that include one fibre into the total space, and their
composites with continuous linear maps into one fibre: their smoothness, their derivatives read
through the preferred trivialization, and the smoothness of the vertical lift that their
derivatives make up.

The file has the path of Tau Ceti's `Geometry/Manifold/VectorBundle/TotalSpace/MFDeriv.lean`,
which has `TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul`. The lemmas here are about
Mathlib's notions alone, so they are in Mathlib's namespace `Bundle`.

## Main results

* `Bundle.contMDiff_totalSpaceMk_comp`: a continuous linear map from a normed space into one
  fibre, followed by the inclusion of that fibre into the total space, is `C^n` for every `n`.
  Its proof follows that of Tau Ceti's `TauCeti.Manifold.contMDiff_totalSpaceMk`, the case of
  the identity of a normed fibre.
* `Bundle.hasMFDerivAt_totalSpaceMk_trivializationAt_symm`: the inclusion of a fibre into the
  total space, read through the preferred trivialization, has derivative `w ↦ (0, w)`.
* `Bundle.hasMFDerivAt_totalSpaceMk_comp`: a continuous linear map `L` into one fibre, followed
  by the inclusion of that fibre into the total space, has derivative `w ↦ (0, e (L w))`, for
  the preferred trivialization `e`.
* `Bundle.mfderiv_totalSpaceMk_add_smul`: the velocity at `0` of the line `t ↦ a + t • w` in
  a fibre is `mfderiv (TotalSpace.mk b) a w`.
* `Bundle.contMDiff_mfderiv_totalSpaceMk`: the vertical lift
  `⟨b, (a, w)⟩ ↦ mfderiv (TotalSpace.mk b) a w`, from the total space of `V ×ᵇ V` to the
  tangent bundle of the total space of `V`, is `C^m` for every `m`. Its proof follows that of
  Mathlib's `ContMDiffWithinAt.contMDiffWithinAt_tangentMapWithin`, applied to the family of
  lines `t ↦ a + t • w` in the fibres.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

variable {B : Type*} [TopologicalSpace B]

namespace Bundle

variable {𝕜 F EB HB : Type*} [NontriviallyNormedField 𝕜] {V : B → Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- A continuous linear map `L` from a normed space into the fibre over `b`, followed by the
inclusion of that fibre into the total space, is `C^n` for every `n`. -/
theorem contMDiff_totalSpaceMk_comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
    {n : WithTop ℕ∞} (b : B) (L : Q →L[𝕜] V b) :
    ContMDiff 𝓘(𝕜, Q) (IB.prod 𝓘(𝕜, F)) n (fun w ↦ TotalSpace.mk' F b (L w)) := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F V b
  intro w
  refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_const, ?_⟩
  exact ((trivializationAt F V b).continuousLinearMapAt 𝕜 b ∘L L).contMDiff.contMDiffAt
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' ↦
      ((trivializationAt F V b).continuousLinearMapAt_apply_of_mem 𝕜 hb (L w')).symm)

omit [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V] in
/-- The inclusion of the fibre over `b` into the total space, read through the preferred
trivialization at `b`, `w ↦ (b, e⁻¹ w)`, has at every `w₀` the derivative `w ↦ (0, w)`. -/
theorem hasMFDerivAt_totalSpaceMk_trivializationAt_symm (b : B) (w₀ : F) :
    HasMFDerivAt 𝓘(𝕜, F) (IB.prod 𝓘(𝕜, F))
      (fun w ↦ TotalSpace.mk' F b ((trivializationAt F V b).symm b w)) w₀
      (ContinuousLinearMap.inr 𝕜 EB F) := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F V b
  refine TauCeti.Manifold.hasMFDerivAt_totalSpace_iff.2 ⟨?_, ?_⟩
  · -- The base point is constant; the tangent space of the base is `EB` only up to unfolding
    -- `TangentSpace`, so the first component of `inr` is computed by `rfl`.
    convert hasMFDerivAt_const (I := 𝓘(𝕜, F)) (I' := IB) b w₀ using 1
    ext w
    rfl
  · refine hasMFDerivAt_iff_hasFDerivAt.2 <| ((hasFDerivAt_id w₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦
        congrArg Prod.snd ((trivializationAt F V b).apply_mk_symm hb w))).congr_fderiv ?_
    -- As above, the second component of `inr` is the identity only up to unfolding.
    ext w
    rfl

/-- A continuous linear map `L` from a normed space into the fibre over `b`, followed by the
inclusion of that fibre into the total space, has at every `w₀` the derivative
`w ↦ (0, e (L w))`, where `e` is the preferred trivialization at `b`. -/
theorem hasMFDerivAt_totalSpaceMk_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    (b : B) (L : P →L[𝕜] V b) (w₀ : P) :
    HasMFDerivAt 𝓘(𝕜, P) (IB.prod 𝓘(𝕜, F)) (fun w ↦ TotalSpace.mk' F b (L w)) w₀
      (ContinuousLinearMap.inr 𝕜 EB F ∘L
        ((trivializationAt F V b).continuousLinearMapAt 𝕜 b ∘L L)) := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F V b
  set e := trivializationAt F V b
  -- Through the trivialization at `b`, the map is `w ↦ (b, e⁻¹ (e (L w)))`.
  have hfun : (fun w ↦ TotalSpace.mk' F b (L w)) =
      (fun w ↦ TotalSpace.mk' F b (e.symm b w)) ∘ (e.continuousLinearMapAt 𝕜 b ∘L L) := by
    funext w
    simp [e.symm_linearMapAt (R := 𝕜) hb]
  rw [hfun]
  exact (hasMFDerivAt_totalSpaceMk_trivializationAt_symm b _).comp w₀
    (e.continuousLinearMapAt 𝕜 b ∘L L).hasMFDerivAt


end Bundle

namespace Bundle

variable {𝕜 F EB HB : Type*} [NontriviallyNormedField 𝕜] {V : B → Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace 𝕜 (V x)]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- In a vector bundle with normed fibres, the velocity at `0` of the line `t ↦ a + t • w` in
the fibre over `b`, seen in the total space, is the image of `w` under the differential at `a`
of the inclusion `TotalSpace.mk b` of that fibre. -/
theorem mfderiv_totalSpaceMk_add_smul (b : B) (a w : V b) :
    mfderiv 𝓘(𝕜) (IB.prod 𝓘(𝕜, F)) (fun t : 𝕜 ↦ TotalSpace.mk' F b (a + t • w)) 0 (1 : 𝕜) =
      mfderiv 𝓘(𝕜, V b) (IB.prod 𝓘(𝕜, F)) (TotalSpace.mk b : V b → TotalSpace F V) a w := by
  rw [(TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul (IB := IB) b a w).mfderiv]
  refine (one_smul 𝕜 _).trans ?_
  exact (congrArg (fun L ↦ L w) (hasMFDerivAt_totalSpaceMk_comp (IB := IB) (F := F)
    b (ContinuousLinearMap.id 𝕜 (V b)) a).mfderiv).symm

variable [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F V IB]

/-- The vertical lift of a `C^1` vector bundle `V` with normed fibres is `C^m` for every `m`:
this is the map from the total space of the direct sum `V ×ᵇ V` to the tangent bundle of the
total space of `V` sending `⟨b, (a, w)⟩` to the vector `w`, seen as a tangent vector at
`⟨b, a⟩` through the differential at `a` of the inclusion `TotalSpace.mk b` of the fibre over
`b`. -/
theorem contMDiff_mfderiv_totalSpaceMk {m : ℕ∞ω} :
    ContMDiff (IB.prod 𝓘(𝕜, F × F)) (IB.prod 𝓘(𝕜, F)).tangent m
      (fun p : TotalSpace (F × F) (V ×ᵇ V) ↦
        (⟨⟨p.proj, p.snd.1⟩, mfderiv 𝓘(𝕜, V p.proj) (IB.prod 𝓘(𝕜, F)) (TotalSpace.mk p.proj)
          p.snd.1 p.snd.2⟩ : TangentBundle (IB.prod 𝓘(𝕜, F)) (TotalSpace F V))) := by
  -- The lines `t ↦ a + t • w` in the fibres, as one family parametrized by the total space of
  -- `V ×ᵇ V`; it is `C^(m + 1)`, being read through the trivializations of `V` alone.
  let f : TotalSpace (F × F) (V ×ᵇ V) → 𝕜 → TotalSpace F V :=
    fun p t ↦ ⟨p.proj, p.snd.1 + t • p.snd.2⟩
  have hf : ContMDiff ((IB.prod 𝓘(𝕜, F × F)).prod 𝓘(𝕜)) (IB.prod 𝓘(𝕜, F)) (m + 1)
      (Function.uncurry f) :=
    ((Prod.contMDiff_fst.comp contMDiff_fst).add_sectionAlong
      (contMDiff_snd.smul_totalSpace (Prod.contMDiff_snd.comp contMDiff_fst)))
  intro p₀
  -- Their velocities at `0` form a `C^m` map into the tangent bundle.
  have hϕ := ContMDiffAt.mfderiv (x₀ := p₀) f (fun _ ↦ (0 : 𝕜)) (hf _) contMDiffAt_const le_rfl
  have hb₂ : ContMDiffAt (IB.prod 𝓘(𝕜, F × F)) (IB.prod 𝓘(𝕜, F)) m (fun p ↦ f p 0) p₀ :=
    ((hf.comp (contMDiff_id.prodMk contMDiff_const)) p₀).of_le le_self_add
  have hv : ContMDiffAt (IB.prod 𝓘(𝕜, F × F)) 𝓘(𝕜).tangent m
      (fun _ ↦ (⟨0, ((1 : 𝕜) : TangentSpace 𝓘(𝕜) (0 : 𝕜))⟩ : TangentBundle 𝓘(𝕜) 𝕜)) p₀ :=
    contMDiffAt_const
  have h := ContMDiffAt.clm_apply_of_inCoordinates (b₁ := fun _ ↦ (0 : 𝕜))
    (b₂ := fun p ↦ f p 0) (v := fun _ ↦ ((1 : 𝕜) : TangentSpace 𝓘(𝕜) (0 : 𝕜)))
    (ϕ := fun p ↦ mfderiv 𝓘(𝕜) (IB.prod 𝓘(𝕜, F)) (f p) 0) hϕ hv hb₂
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  -- The base points `⟨b, a⟩` and `f p 0 = ⟨b, a + 0 • w⟩` are equal but not syntactically.
  exact TotalSpace.ext (by simp [f])
    (heq_of_eq (mfderiv_totalSpaceMk_add_smul p.proj p.snd.1 p.snd.2).symm)

end Bundle

end
