/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.ConnectingMap
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.NormalSliceDegree
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.DiskGenerator

/-!
# The coefficients of the connecting map of a triple of sublevels as normal degrees

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` an adapted
pseudo-gradient with orientation data `𝔬 : TauCeti.MorseOrientation f X`, and write
`M_t = {f ≤ t}`. Take levels `a ≤ b ≤ c` such that the critical points of `f` in the band
`f⁻¹[a, b]` lie on the level `c₀` and those in `f⁻¹[b, c]` on the level `c₁`, with choices
`D' : 𝔬.BandCellChoice a b c₀` and `D : 𝔬.BandCellChoice b c c₁` for the cells of the two bands,
of widths `ε'` and `ε`. Let `p` be a critical point of index `m + 1` on the level `c₁` and `q` one
of index `m` on the level `c₀`.

The connecting map `H_{m+1}(M_c, M_b) ⟶ H_m(M_b, M_a)` of the triple `M_a ⊆ M_b ⊆ M_c` is read
in the oriented cell bases `TauCeti.MorseOrientation.bandCellEquiv` of the two bands. We show that
the coefficient on `q` of the image of the basis vector of `p` is
`normalizedSign p * normalizedSign q` times the normal degree
`TauCeti.IsAdaptedPseudoGradient.normalDegree` at `q` of the attaching sphere of `p` pushed down
the flow of `X` to a level `d ≤ c₀ + ε'` such that no critical value lies in `[d, c₁ - ε]`:
the local degree at `0` of the negative normalized coordinates of `q` along that sphere, on the
open set of points of the sphere that land in the neighbourhood `V_q` of the stable disc of `q`
(`TauCeti.MorseOrientation.bandCellEquiv_singularHomologyδ_bandCellEquiv_symm_single`). Without
the signs, the coefficient on `q` of the image of the class of the cell of `p` is
`normalizedSign q` times the normal degree
(`TauCeti.MorseOrientation.bandCellEquiv_singularHomologyδ_bandCellClass`).

The proof chains three results:

* the connecting map sends the class of the cell of `p` to the image of the boundary class of
  `H_m(∂Dᵐ⁺¹)` under the pushed-down attaching sphere
  (`TauCeti.MorseOrientation.singularHomologyδ_bandCellClass`);
* the normal-slice map `ρ_q` of the lower band sends that image to the normal degree times the
  standard local orientation of `ℝᵐ` at `0`
  (`BandCellChoice.normalSliceMap_pushedMorseAttachingMap_eq_normalDegree_smul`),
  which is the disk generator, the image of `TauCeti.diskFundamentalClass m`
  (`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`);
* `ρ_q` of any class is its coefficient on `q` times `normalizedSign q` times the disk generator
  (`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_eq_bandCellEquiv_smul`), and the disk
  generator has infinite order
  (`TauCeti.zsmul_singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_injective`).

This is the cellular boundary formula of Hatcher (§2.2) for the cells of a Morse function, in the
form of Milnor (§7), where the boundary coefficient is the intersection of the descending sphere
of `p` with the ascending disc of `q`. Its counterpart for CW complexes in Tau Ceti is
`TauCeti.cellularChainBasis_repr_eq_inv_cellLocalClass`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Cambridge University Press, 2002, §2.2.
-/

public section

noncomputable section

open CategoryTheory Set Metric Module
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseOrientation

variable {𝔬 : MorseOrientation f X} {a b c c₀ c₁ : ℝ}
  (D' : 𝔬.BandCellChoice a b c₀) (D : 𝔬.BandCellChoice b c c₁) {m : ℕ}
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] (hf : IsMorse 𝓘(ℝ, E) f)
  (hcrit' : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c₀)
  (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc b c → f x = c₁)
  (hX : IsAdaptedPseudoGradient f X)
  (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c₁} //
    manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m + 1})
  (q : {q : {q : criticalPoints 𝓘(ℝ, E) f // f q = c₀} //
    manifoldMorseIndex 𝓘(ℝ, E) f (q : M) = m})
  {d : ℝ} (hdc : d ≤ c₀ + D'.ε) (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - D.ε))

/-- **The coefficient of the connecting map on the cell of `p`.** Let the critical points of `f`
in the band `f⁻¹[a, b]` lie on the level `c₀` and those in `f⁻¹[b, c]` on the level `c₁`, let `p`
be a critical point of index `m + 1` on the level `c₁` and `q` one of index `m` on the level `c₀`,
and let `d ≤ c₀ + ε'` be a level such that no critical value of `f` lies in `[d, c₁ - ε]`. Then
the coefficient on `q`, in the oriented cell basis of `H_m(M_b, M_a; ℤ)`, of the image of the
class of the cell of `p` under the connecting map of the triple `M_a ⊆ M_b ⊆ M_c` is the sign of
`𝔬` at `q` times the normal degree at `q` of the attaching sphere of `p` pushed down the flow of
`X` to the level `d`, on the open set of points of the sphere that land in the neighbourhood
`V_q` of the stable disc of `q`. -/
theorem bandCellEquiv_singularHomologyδ_bandCellClass :
    bandCellEquiv D' m ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact) hcrit' hf
        ((TopTriple.ofInclusions (X := TopCat.of M)
            (sublevel_mono f (D'.le_sub_ε.trans D'.sub_ε_le))
            (sublevel_mono f (D.le_sub_ε.trans D.sub_ε_le))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) (m + 1) m rfl
          (bandCellClass D (m + 1) hf.contMDiff
            ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact) hcrit p)) q =
      ((𝔬.normalizedSign q.val.val : ℤˣ) : ℤ) *
        hX.normalDegree (𝔬.chart p.val) (𝔬.chart q.val) (p.property ▸ manifoldMorseIndex_le_finrank)
          D.ε d
          (D'.preimageStableDiscNeighborhoodOpens q
            (hX.pushedMorseAttachingMap (𝔬.chart p.val) (𝔬.coord_mfderiv_chart p.val)
                (p.property ▸ manifoldMorseIndex_le_finrank) p.property D.ε_pos
                (D.closedBall_inter_subset_normalizedChart_target p.val (m + 1))
                ((hdc.trans D'.add_ε_le).trans (D.le_sub_ε.trans_eq (by rw [p.val.property])))
                hgap ≫
              TopCat.ofHom (sublevelInclusion f d (c₀ + D'.ε) hdc))) := by
  set R := ModuleCat.of ℤ (ULift.{u} ℤ)
  have hcompact' : IsCompact (f ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
  have hk : m + 1 ≤ finrank ℝ E := p.property ▸ manifoldMorseIndex_le_finrank
  have hd : d ≤ f p - D.ε :=
    (hdc.trans D'.add_ε_le).trans (D.le_sub_ε.trans_eq (by rw [p.val.property]))
  set σ := hX.pushedMorseAttachingMap (𝔬.chart p.val) (𝔬.coord_mfderiv_chart p.val) hk p.property
    D.ε_pos (D.closedBall_inter_subset_normalizedChart_target p.val (m + 1)) hd hgap
  -- The inclusion `M_d ⊆ M_b` is the inclusion `M_d ⊆ M_{c₀+ε'}` followed by `M_{c₀+ε'} ⊆ M_b`.
  have hincl : σ ≫ TopCat.ofHom (sublevelInclusion f d b (hdc.trans D'.add_ε_le)) =
      (σ ≫ TopCat.ofHom (sublevelInclusion f d (c₀ + D'.ε) hdc)) ≫
        TopCat.ofHom (sublevelInclusion f (c₀ + D'.ε) b D'.add_ε_le) := by
    ext y
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      TopCat.ofHom_apply, TopCat.ofHom_apply, TopCat.ofHom_apply,
      sublevelInclusion_sublevelInclusion]
  have hδ := singularHomologyδ_bandCellClass D (D'.le_sub_ε.trans D'.sub_ε_le) hf.contMDiff hcrit
    hX p (hdc.trans D'.add_ε_le) hgap
  have h₁ := D'.normalSliceMap_eq_bandCellEquiv_smul q hcompact' hcrit' hf
    ((TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f (D'.le_sub_ε.trans D'.sub_ε_le))
      (sublevel_mono f (D.le_sub_ε.trans D.sub_ε_le))).singularHomologyδ R (m + 1) m rfl
      (bandCellClass D (m + 1) hf.contMDiff
        ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact) hcrit p))
  have h₂ := D'.normalSliceMap_pushedMorseAttachingMap_eq_normalDegree_smul q hf.contMDiff
    hcompact' hcrit' hX hk p.property D.ε_pos
    (D.closedBall_inter_subset_normalizedChart_target p.val (m + 1)) hd hgap hdc
  rw [← singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass] at h₂
  rw [hδ, hincl] at h₁
  have h := zsmul_singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_injective m
    (h₁.symm.trans h₂)
  rw [← h, hδ, hincl, mul_comm, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    mul_one]

/-- **The coefficients of the connecting map in the oriented cell bases.** Under the hypotheses of
`TauCeti.MorseOrientation.bandCellEquiv_singularHomologyδ_bandCellClass`, the coefficient on `q`,
in the oriented cell basis of `H_m(M_b, M_a; ℤ)`, of the image under the connecting map of the
triple `M_a ⊆ M_b ⊆ M_c` of the basis vector of `p` in the oriented cell basis of
`H_{m+1}(M_c, M_b; ℤ)` is the product of the signs of `𝔬` at `p` and at `q` times the normal
degree at `q` of the attaching sphere of `p` pushed down the flow of `X` to the level `d`, on the
open set of points of the sphere that land in the neighbourhood `V_q` of the stable disc of
`q`. -/
theorem bandCellEquiv_singularHomologyδ_bandCellEquiv_symm_single :
    bandCellEquiv D' m ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact) hcrit' hf
        ((TopTriple.ofInclusions (X := TopCat.of M)
            (sublevel_mono f (D'.le_sub_ε.trans D'.sub_ε_le))
            (sublevel_mono f (D.le_sub_ε.trans D.sub_ε_le))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) (m + 1) m rfl
          ((bandCellEquiv D (m + 1) ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact)
            hcrit hf).symm (Finsupp.single p 1))) q =
      ((𝔬.normalizedSign p.val.val : ℤˣ) : ℤ) * ((𝔬.normalizedSign q.val.val : ℤˣ) : ℤ) *
        hX.normalDegree (𝔬.chart p.val) (𝔬.chart q.val) (p.property ▸ manifoldMorseIndex_le_finrank)
          D.ε d
          (D'.preimageStableDiscNeighborhoodOpens q
            (hX.pushedMorseAttachingMap (𝔬.chart p.val) (𝔬.coord_mfderiv_chart p.val)
                (p.property ▸ manifoldMorseIndex_le_finrank) p.property D.ε_pos
                (D.closedBall_inter_subset_normalizedChart_target p.val (m + 1))
                ((hdc.trans D'.add_ε_le).trans (D.le_sub_ε.trans_eq (by rw [p.val.property])))
                hgap ≫
              TopCat.ofHom (sublevelInclusion f d (c₀ + D'.ε) hdc))) := by
  rw [bandCellEquiv_symm_single, map_zsmul, map_zsmul, smul_apply,
    bandCellEquiv_singularHomologyδ_bandCellClass D' D hf hcrit' hcrit hX p q hdc hgap, smul_eq_mul,
    mul_assoc]

end MorseOrientation

end TauCeti

end
