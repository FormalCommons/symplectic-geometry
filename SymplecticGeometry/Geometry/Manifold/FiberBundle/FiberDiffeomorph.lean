/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber

/-!
# Fibre maps of a diffeomorphism over the base

Let `proj : M → B` and `proj' : M' → B` be maps with the same model fibre `F`, and
`Φ : M ≃ₘ^n⟮IM, IM'⟯ M'` a diffeomorphism over the base, `proj' ∘ Φ = proj`. Read through a
trivialization `e` of `proj` and a trivialization `e'` of `proj'`, both `C^n` with `C^n` inverses,
the restriction of `Φ` to the fibre over a point `b` of both base sets is the map
`v ↦ (e' (Φ (e⁻¹ (b, v)))).2` of `F`. This file makes it a diffeomorphism of `F` and says how it
changes with the trivializations. That these maps are `C^n` jointly in `b` and `v` is
`Bundle.Trivialization.contMDiffOn_snd_comp_symm`, which holds for any `C^n` map over the base.

The fibre map is the coordinate change over `b` from `e` to the pull-back of `e'` along `Φ`
(`Bundle.Trivialization.compHomeomorphOver`, with the identity of the base), so the
diffeomorphism is `Bundle.Trivialization.coordChangeDiffeomorph` for that pair.

## Main definitions

* `Bundle.Trivialization.fiberDiffeomorph`: the fibre map of `Φ` over `b`, read through `e` and
  `e'`, as a `C^n` diffeomorphism of the model fibre.

## Main results

* `Bundle.Trivialization.fiberDiffeomorph_apply` and `Bundle.Trivialization.fiberDiffeomorph_symm`:
  it is `v ↦ (e' (Φ (e⁻¹ (b, v)))).2`, and its inverse is the same construction for `Φ⁻¹`, with
  `e` and `e'` exchanged.
* `Bundle.Trivialization.fiberInclusionMap_fiberDiffeomorph` and
  `Bundle.Trivialization.fiberInclusionMap_comp_fiberDiffeomorph`: it commutes with the fibre
  inclusions of `e` and `e'`, followed by `Φ` on the side of `e`.
* `Bundle.Trivialization.fiberDiffeomorph_trans`: the fibre map of a composite `Ψ ∘ Φ` is the
  composite of the fibre maps, through a trivialization of the middle space.
* `Bundle.Trivialization.fiberDiffeomorph_eq_coordChangeDiffeomorph_trans` and
  `Bundle.Trivialization.fiberDiffeomorph_eq_trans_coordChangeDiffeomorph`: replacing `e` by `e₁`
  composes the fibre map on the right with the coordinate change from `e₁` to `e`, and replacing
  `e'` by `e₁'` composes it on the left with the coordinate change from `e'` to `e₁'`.
* `Bundle.Trivialization.fiberDiffeomorph_refl`: for the identity of `M`, the fibre map is the
  coordinate change `Bundle.Trivialization.coordChangeDiffeomorph`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.1.
-/

public section

open Bundle Function Set
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] {proj : M → B} {proj' : M' → B}
  (e : Trivialization F proj) (e' : Trivialization F proj') {b : B}

/-- The fibre map over `b` of a `C^n` diffeomorphism `Φ : M → M'` over the base
(`proj' ∘ Φ = proj`), read through trivializations `e` of `proj` and `e'` of `proj'` that are
`C^n` with `C^n` inverses, as a `C^n` diffeomorphism of the model fibre: it sends `v` to
`(e' (Φ (e⁻¹ (b, v)))).2` (`Bundle.Trivialization.fiberDiffeomorph_apply`). -/
def fiberDiffeomorph (he : e.IsContMDiff n IB IF IM) (he' : e'.IsContMDiff n IB IF IM')
    (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') (h : ∀ p, proj' (Φ p) = proj p) (hb : b ∈ e.baseSet)
    (hb' : b ∈ e'.baseSet) : F ≃ₘ^n⟮IF, IF⟯ F :=
  -- The pull-back of `e'` along `Φ`, over the identity of `B`, is a trivialization of `proj`.
  e.coordChangeDiffeomorph (e'.compHomeomorphOver Φ.toHomeomorph (.refl B) (by simpa using h)) he
    (he'.compHomeomorphOver _ Φ.contMDiff Φ.symm.contMDiff contMDiff_id contMDiff_id) hb
    (by simpa using hb')

variable (he : e.IsContMDiff n IB IF IM) (he' : e'.IsContMDiff n IB IF IM')
  (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') (h : ∀ p, proj' (Φ p) = proj p) (hb : b ∈ e.baseSet)
  (hb' : b ∈ e'.baseSet)

/-- The fibre diffeomorphism of `Φ` is the coordinate change over `b` from `e` to the pull-back
of `e'` along `Φ`, over the identity of the base. -/
theorem fiberDiffeomorph_def :
    e.fiberDiffeomorph e' he he' Φ h hb hb' =
      e.coordChangeDiffeomorph (e'.compHomeomorphOver Φ.toHomeomorph (.refl B) (by simpa using h))
        he (he'.compHomeomorphOver _ Φ.contMDiff Φ.symm.contMDiff contMDiff_id contMDiff_id) hb
        (by simpa using hb') :=
  (rfl)

/-- The fibre diffeomorphism of `Φ` sends `v` to `(e' (Φ (e⁻¹ (b, v)))).2`. -/
@[simp]
theorem fiberDiffeomorph_apply (v : F) :
    e.fiberDiffeomorph e' he he' Φ h hb hb' v =
      (e' (Φ (e.toOpenPartialHomeomorph.symm (b, v)))).2 := by
  rw [fiberDiffeomorph_def, coe_coordChangeDiffeomorph, coordChange_compHomeomorphOver_right,
    Diffeomorph.coe_toHomeomorph]

/-- The fibre diffeomorphism of `Φ` over `b` commutes with the fibre inclusions: the fibre
inclusion of `e'` sends its value at `v` to `Φ` of the fibre inclusion of `e` at `v`. -/
theorem fiberInclusionMap_fiberDiffeomorph (v : F) :
    e'.fiberInclusionMap hb' (e.fiberDiffeomorph e' he he' Φ h hb hb' v) =
      Φ (e.fiberInclusionMap hb v) := by
  have hp : proj' (Φ (e.fiberInclusionMap hb v)) = b := by rw [h, e.proj_fiberInclusionMap]
  rw [fiberDiffeomorph_apply, ← e.fiberInclusionMap_apply hb,
    e'.fiberInclusionMap_congr hb' (hp.symm ▸ hb') hp.symm, e'.fiberInclusionMap_snd_apply]

/-- The fibre diffeomorphism of `Φ` over `b` commutes with the fibre inclusions, as an equality
of functions `F → M'`. -/
theorem fiberInclusionMap_comp_fiberDiffeomorph :
    ⇑(e'.fiberInclusionMap hb') ∘ ⇑(e.fiberDiffeomorph e' he he' Φ h hb hb') =
      ⇑Φ ∘ e.fiberInclusionMap hb :=
  funext (e.fiberInclusionMap_fiberDiffeomorph e' he he' Φ h hb hb')

/-- The inverse of the fibre diffeomorphism of `Φ`, read through `e` and `e'`, is the fibre
diffeomorphism of `Φ⁻¹`, read through `e'` and `e`. -/
@[simp]
theorem fiberDiffeomorph_symm :
    (e.fiberDiffeomorph e' he he' Φ h hb hb').symm =
      e'.fiberDiffeomorph e he' he Φ.symm (fun p ↦ by rw [← h, Diffeomorph.apply_symm_apply]) hb'
        hb := by
  ext v
  rw [fiberDiffeomorph_def, coordChangeDiffeomorph_symm, coe_coordChangeDiffeomorph,
    coordChange_compHomeomorphOver_left, fiberDiffeomorph_apply, Homeomorph.refl_apply, id_eq,
    Diffeomorph.coe_toHomeomorph_symm]

section trans

variable {EM'' : Type*} [NormedAddCommGroup EM''] [NormedSpace 𝕜 EM''] {HM'' : Type*}
  [TopologicalSpace HM''] {IM'' : ModelWithCorners 𝕜 EM'' HM''} {M'' : Type*}
  [TopologicalSpace M''] [ChartedSpace HM'' M''] {proj'' : M'' → B}
  (e'' : Trivialization F proj'') (he'' : e''.IsContMDiff n IB IF IM'')
  (Ψ : M' ≃ₘ^n⟮IM', IM''⟯ M'') (h' : ∀ p, proj'' (Ψ p) = proj' p) (hb'' : b ∈ e''.baseSet)

/-- The fibre diffeomorphism of a composite `Ψ ∘ Φ` of diffeomorphisms over the base is the
composite of their fibre diffeomorphisms, through a trivialization `e'` of the middle space. -/
theorem fiberDiffeomorph_trans :
    e.fiberDiffeomorph e'' he he'' (Φ.trans Ψ) (fun p ↦ by
        rw [Diffeomorph.coe_trans, comp_apply, h', h]) hb hb'' =
      (e.fiberDiffeomorph e' he he' Φ h hb hb').trans
        (e'.fiberDiffeomorph e'' he' he'' Ψ h' hb' hb'') := by
  ext v
  have hp : proj' (Φ (e.toOpenPartialHomeomorph.symm (b, v))) = b := by
    rw [h, e.proj_symm_apply' hb]
  have hs : Φ (e.toOpenPartialHomeomorph.symm (b, v)) ∈ e'.source :=
    e'.mem_source.2 (by rw [hp]; exact hb')
  have hy : e'.toOpenPartialHomeomorph.symm
      (b, (e' (Φ (e.toOpenPartialHomeomorph.symm (b, v)))).2) =
        Φ (e.toOpenPartialHomeomorph.symm (b, v)) := by
    simpa only [hp] using e'.symm_apply_mk_proj hs
  rw [Diffeomorph.coe_trans, comp_apply, fiberDiffeomorph_apply, fiberDiffeomorph_apply,
    fiberDiffeomorph_apply, hy, Diffeomorph.coe_trans, comp_apply]

end trans

variable (e₁ : Trivialization F proj) (he₁ : e₁.IsContMDiff n IB IF IM) (hb₁ : b ∈ e₁.baseSet)

/-- Replacing `e` by another trivialization `e₁` of `proj` composes the fibre diffeomorphism on
the right with the coordinate change from `e₁` to `e` over `b`. -/
theorem fiberDiffeomorph_eq_coordChangeDiffeomorph_trans :
    e₁.fiberDiffeomorph e' he₁ he' Φ h hb₁ hb' =
      (e₁.coordChangeDiffeomorph e he₁ he hb₁ hb).trans
        (e.fiberDiffeomorph e' he he' Φ h hb hb') := by
  ext v
  rw [Diffeomorph.coe_trans, comp_apply, fiberDiffeomorph_apply, fiberDiffeomorph_apply,
    coe_coordChangeDiffeomorph, e₁.symm_apply_mk_coordChange e hb₁ hb]

variable (e₁' : Trivialization F proj') (he₁' : e₁'.IsContMDiff n IB IF IM')
  (hb₁' : b ∈ e₁'.baseSet)

/-- Replacing `e'` by another trivialization `e₁'` of `proj'` composes the fibre diffeomorphism
on the left with the coordinate change from `e'` to `e₁'` over `b`. -/
theorem fiberDiffeomorph_eq_trans_coordChangeDiffeomorph :
    e.fiberDiffeomorph e₁' he he₁' Φ h hb hb₁' =
      (e.fiberDiffeomorph e' he he' Φ h hb hb').trans
        (e'.coordChangeDiffeomorph e₁' he' he₁' hb' hb₁') := by
  ext v
  have hp : proj' (Φ (e.toOpenPartialHomeomorph.symm (b, v))) = b := by
    rw [h, e.proj_symm_apply' hb]
  rw [Diffeomorph.coe_trans, comp_apply, fiberDiffeomorph_apply, fiberDiffeomorph_apply,
    coe_coordChangeDiffeomorph, ← e'.coordChange_apply_snd e₁' (hp.symm ▸ hb'), hp]

/-- For the identity of `M`, the fibre diffeomorphism read through `e` and `e'` is the coordinate
change from `e` to `e'` over `b`. -/
@[simp]
theorem fiberDiffeomorph_refl (e' : Trivialization F proj) (he' : e'.IsContMDiff n IB IF IM)
    (hb' : b ∈ e'.baseSet) :
    e.fiberDiffeomorph e' he he' (Diffeomorph.refl IM M n)
        (fun _ ↦ by rw [Diffeomorph.coe_refl, id_eq]) hb hb' =
      e.coordChangeDiffeomorph e' he he' hb hb' := by
  ext v
  rw [fiberDiffeomorph_apply, coe_coordChangeDiffeomorph, Diffeomorph.coe_refl, id_eq, coordChange]

end Bundle.Trivialization

end
