/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Shifting
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Reduction.ZeroLevel.Basic
import TauCeti.Topology.Homeomorph.IsEmbedding
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Pullback
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.Prod

/-!
# The preimage of an embedded coadjoint orbit under a moment map

Consider a smooth action of a Lie group `G` on `(M, σ)` with coadjoint-equivariant moment map
`μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`, in Tau Ceti's sign), and fix
`η : 𝔤*`. Write `O = G ⧸ G_η` for the coadjoint orbit of `η` as a manifold, with its orbit map
`ι = (Lie.coadjointRepresentation ℝ I G).orbitMap η` and its KKS form
`Module.Dual.coadjointOrbitForm η`, of which `ι` is an equivariant moment map. On the product
`M × O` with the form `σ.prod η.coadjointOrbitForm`, the map `(x, q) ↦ μ x + ι q` is then an
equivariant moment map (Tau Ceti's `IsEquivariantMomentMap.prod_coadjointOrbitForm`, an instance
of `IsEquivariantMomentMap.prod`), whose zero level is the graph of `x ↦ ι⁻¹(-μ x)` over the points
`x` with `-μ x` in the orbit.

This file is the passage from the preimage `Q` of the orbit to that zero level, the first step
of reduction at a coadjoint orbit through the product:

* `orbitLevel`: the points `x` with `-μ x ∈ O`, as a `SubMulAction` of `G`. In the opposite
  sign convention, where the moment map is `-μ`, this is the preimage of the orbit `O`. A proper
  action on `M` restricts to it by the instance `SubMulAction.properSMul`.
* `orbitLevelGraph`: if `ι` is a topological embedding into `𝔤 → ℝ`, the graph map
  `x ↦ (x, ι⁻¹(-μ x))` is a homeomorphism from `Q` onto the zero level of the product, with
  inverse the first projection; it is `G`-equivariant (`orbitLevelGraph_smul`).
* `stabilizer_zeroLevel_prod_eq_bot` and `properSMul_zeroLevel_prod`: freeness on `Q` gives
  freeness at every point of the product's zero level, and properness on `Q` gives properness on
  that level, so the zero-level results of `ZeroLevel/Basic.lean` apply to the product.
* `differential_surjective_of_mem_orbitLevel`: freeness on `Q` makes `dμ` onto at every point of
  `Q`, so that `μ` is transverse to the orbit there.
* `orbitLevelProj`: the map `x ↦ ι⁻¹(-μ x)` from `Q` to the orbit, the second component of the
  graph (`coe_orbitLevelGraph`); it is `G`-equivariant (`orbitLevelProj_smul`).
* `zeroLevelProdChartedSpace`: if moreover `M` is boundaryless and Hausdorff, `σ` is
  nondegenerate and `G` acts freely on `Q`, the atlas `zeroLevelChartedSpace` of the product's
  zero level for the product form, modelled on `Fin m → ℝ`, `m = dim M + dim O - dim 𝔤`.
  `zeroLevelProd_hypotheses` collects the hypotheses, other than properness, that it and the
  other zero-level results of `ZeroLevel/Basic.lean` take for the product form.
* `orbitLevelChartedSpace`, `isManifold_orbitLevel`: under the same hypotheses `Q` is a manifold,
  with that atlas carried over by the graph (Tau Ceti's `Homeomorph.pullbackChartedSpace`).
  `orbitLevelGraphDiffeomorph`: the graph is then a diffeomorphism onto that level, and
  `contMDiffSMul_orbitLevel`, `contMDiff_orbitLevelProj`: the action of `G` on `Q` and the map
  `orbitLevelProj` are smooth.
* `isSmoothEmbedding_coe_orbitLevel`: for that atlas, `Q` is an embedded submanifold of `M`. The
  inclusion is the graph followed by the first projection of the product's zero level, which is a
  smooth embedding (`isSmoothEmbedding_fst_comp_coe_zeroLevelProd`): a tangent vector `(0, w)` of
  that level has `dι w = 0` (`IsMomentMap.differential_prod_apply`, in this library's
  `Hamiltonian/MomentMap/Prod.lean`), so `w = 0` since the orbit map is an immersion
  (`Module.Dual.injective_differential_orbitMap_coadjointRepresentation`).

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`, beside
Tau Ceti's `orbitPreimageSubMulAction`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Example 5.3.11 and Proposition 5.4.15.
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, Berlin, 2001][CannasdaSilva2001Lectures], Lecture 23.
* [V. Guillemin, S. Sternberg, *Symplectic Techniques in Physics*][GuilleminSternberg1990],
  Section 26.
* J.-P. Ortega, T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1.
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The preimage of the orbit as a `G`-space -/

/-- **The preimage of a coadjoint orbit.** For a covector `η`, the points `x` such that `-μ x`
lies in the coadjoint orbit of `η`, that is, in the range of the orbit map
`ι = (Lie.coadjointRepresentation ℝ I G).orbitMap η`, as a `SubMulAction` of `G`. Since the
coadjoint action is linear, this is the preimage `μ⁻¹(G · (-η))` of the orbit of `-η`, Tau Ceti's
`orbitPreimageSubMulAction`. The sign is chosen so that this is the preimage of the orbit of `η`
for the moment map `-μ` of the opposite convention, and so that it is the set of first components
of the zero level of the product moment map `(x, q) ↦ μ x + ι q` on `M × (G ⧸ G_η)`. -/
def orbitLevel (h : σ.IsEquivariantMomentMap μ) (η : Module.Dual ℝ (GroupLieAlgebra I G)) :
    SubMulAction G M :=
  h.orbitPreimageSubMulAction (-η)

variable (h : σ.IsEquivariantMomentMap μ) (η : Module.Dual ℝ (GroupLieAlgebra I G))

/-- The preimage of the coadjoint orbit of `η` is Tau Ceti's preimage `μ⁻¹(G · (-η))` of the orbit
of `-η`. -/
theorem orbitLevel_def : h.orbitLevel η = h.orbitPreimageSubMulAction (-η) := (rfl)

/-- A point lies in the preimage of the orbit of `η` exactly when `-μ x` is in the range of the
orbit map. -/
@[simp]
theorem mem_orbitLevel {x : M} :
    x ∈ h.orbitLevel η ↔ -μ x ∈ Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap η) := by
  rw [orbitLevel_def, mem_orbitPreimageSubMulAction, Representation.range_orbitMap]
  simp only [map_neg, Set.mem_range, neg_eq_iff_eq_neg, eq_comm]

/-- **Freeness on the product's zero level.** If `G` acts freely at every point of the preimage
of the orbit of `η`, it acts freely at every point of the zero level of the product moment map
`(x, q) ↦ μ x + ι q`. -/
theorem stabilizer_zeroLevel_prod_eq_bot
    (hfree : ∀ x ∈ h.orbitLevel η, MulAction.stabilizer G x = ⊥)
    (p : M × (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer η))
    (hp : μ p.1 + (Lie.coadjointRepresentation ℝ I G).orbitMap η p.2 = 0) :
    MulAction.stabilizer G p = ⊥ := by
  rw [eq_bot_iff,
    ← hfree p.1 ((h.mem_orbitLevel η).2 ⟨p.2, (neg_eq_of_add_eq_zero_right hp).symm⟩)]
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  rw [← Prod.smul_fst, hg]

/-- **Regularity on the preimage of the orbit.** If the form is nondegenerate and `G` acts freely
at every point of the preimage of the orbit of `η`, then `dμ` is onto at each of its points. -/
theorem differential_surjective_of_mem_orbitLevel [BoundarylessManifold I' M] [T2Space M]
    (hσ : σ.IsNondegenerate) (hfree : ∀ x ∈ h.orbitLevel η, MulAction.stabilizer G x = ⊥) :
    ∀ x ∈ h.orbitLevel η, Function.Surjective (h.differential x) :=
  fun x hx ↦ h.toIsMomentMap.differential_surjective_of_stabilizer_eq_bot
    (hσ.nondegenerate_bilinFormAt x) (hfree x hx)

/-! ### The graph over the preimage of the orbit -/

section Graph

variable {η}
  (hemb : Topology.IsEmbedding fun q : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer η ↦
    ⇑((Lie.coadjointRepresentation ℝ I G).orbitMap η q))

/-- The point `ι⁻¹(-μ x)` of the orbit, through the homeomorphism of the orbit with its image. -/
private def graphSnd (x : h.orbitLevel η) :
    G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer η :=
  hemb.toHomeomorph.symm ⟨⇑(-μ x), by
    obtain ⟨q, hq⟩ := (h.mem_orbitLevel η).1 x.property
    exact ⟨q, congrArg DFunLike.coe hq⟩⟩

private theorem orbitMap_graphSnd (x : h.orbitLevel η) :
    (Lie.coadjointRepresentation ℝ I G).orbitMap η (graphSnd h hemb x) = -μ x :=
  DFunLike.coe_injective <| by
    rw [graphSnd]
    exact hemb.apply_toHomeomorph_symm _

private theorem continuous_graphSnd : Continuous (graphSnd h hemb) := by
  refine hemb.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (continuous_pi fun ξ ↦ ?_) _)
  simp only [LinearMap.neg_apply]
  exact continuous_neg.comp ((h.toIsMomentMap.contMDiff ξ).continuous.comp continuous_subtypeVal)

variable [I.Boundaryless]

/-- The first component of a point of the zero level of the product moment map
`(x, q) ↦ μ x + ι q` lies in the preimage of the orbit. -/
theorem fst_mem_orbitLevel_of_mem_zeroLevel
    {p : M × (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer η)}
    (hp : p ∈ ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0)) :
    p.1 ∈ h.orbitLevel η :=
  (h.mem_orbitLevel η).2 ⟨p.2, (neg_eq_of_add_eq_zero_right
    ((h.prod_coadjointOrbitForm η).mem_orbitPreimageSubMulAction_zero.1 hp)).symm⟩

/-- **The graph over the preimage of an embedded orbit.** If the orbit map `ι` of `η` is a
topological embedding into `𝔤 → ℝ`, the map `x ↦ (x, ι⁻¹(-μ x))` is a homeomorphism from the
preimage of the orbit onto the zero level of the product moment map `(x, q) ↦ μ x + ι q` on
`M × (G ⧸ G_η)`, with inverse the first projection. -/
def orbitLevelGraph :
    h.orbitLevel η ≃ₜ ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0) where
  toFun x := ⟨((x : M), graphSnd h hemb x),
    (h.prod_coadjointOrbitForm η).mem_orbitPreimageSubMulAction_zero.2 <| by
      rw [orbitMap_graphSnd, add_neg_cancel]⟩
  invFun p := ⟨p.val.1, h.fst_mem_orbitLevel_of_mem_zeroLevel p.property⟩
  left_inv _ := rfl
  right_inv p := by
    refine Subtype.ext (Prod.ext rfl ((Lie.coadjointRepresentation ℝ I G).orbitMap_injective η ?_))
    rw [orbitMap_graphSnd]
    exact neg_eq_of_add_eq_zero_right
      ((h.prod_coadjointOrbitForm η).mem_orbitPreimageSubMulAction_zero.1 p.property)
  continuous_toFun := (continuous_subtypeVal.prodMk (continuous_graphSnd h hemb)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtypeVal).subtype_mk _

/-- The first component of the graph of `x` is `x`. -/
@[simp]
theorem orbitLevelGraph_fst (x : h.orbitLevel η) :
    (h.orbitLevelGraph hemb x).val.1 = x :=
  (rfl)

/-- The second component of the graph of `x` is the point of the orbit with `ι q = -μ x`. -/
@[simp]
theorem orbitMap_orbitLevelGraph_snd (x : h.orbitLevel η) :
    (Lie.coadjointRepresentation ℝ I G).orbitMap η (h.orbitLevelGraph hemb x).val.2 = -μ x :=
  orbitMap_graphSnd h hemb x

/-- The inverse of the graph is the first projection. -/
@[simp]
theorem coe_orbitLevelGraph_symm_apply
    (p : ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0)) :
    ((h.orbitLevelGraph hemb).symm p : M) = p.val.1 :=
  (rfl)

/-- **The graph is equivariant**: it intertwines the action of `G` on the preimage of the orbit
with the diagonal action on the product's zero level. -/
theorem orbitLevelGraph_smul (g : G) (x : h.orbitLevel η) :
    h.orbitLevelGraph hemb (g • x) = g • h.orbitLevelGraph hemb x := by
  refine Subtype.ext (Prod.ext rfl ((Lie.coadjointRepresentation ℝ I G).orbitMap_injective η ?_))
  rw [SubMulAction.val_smul, Prod.smul_snd, Representation.orbitMap_smul,
    orbitMap_orbitLevelGraph_snd, orbitMap_orbitLevelGraph_snd, SubMulAction.val_smul,
    h.apply_smul, map_neg]

include hemb in
/-- **Properness on the product's zero level.** If `G` acts properly on the preimage of an
embedded orbit, it acts properly on the zero level of the product moment map. -/
theorem properSMul_zeroLevel_prod [ProperSMul G (h.orbitLevel η)] :
    ProperSMul G ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0) :=
  (h.orbitLevelGraph hemb).symm.isEmbedding.properSMul fun g p ↦ by
    ext
    rw [coe_orbitLevelGraph_symm_apply, SubMulAction.val_smul, SubMulAction.val_smul,
      coe_orbitLevelGraph_symm_apply, Prod.smul_fst]

/-- The map from the preimage of an embedded orbit to the orbit, `x ↦ ι⁻¹(-μ x)`: the second
component of the graph `orbitLevelGraph`. -/
def orbitLevelProj (x : h.orbitLevel η) : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer η :=
  (h.orbitLevelGraph hemb x).val.2

/-- `orbitLevelProj` takes `x` to the second component of its graph. -/
theorem orbitLevelProj_apply (x : h.orbitLevel η) :
    h.orbitLevelProj hemb x = (h.orbitLevelGraph hemb x).val.2 :=
  (rfl)

/-- The point `orbitLevelProj x` of the orbit is sent by the orbit map to `-μ x`. -/
@[simp]
theorem orbitMap_orbitLevelProj (x : h.orbitLevel η) :
    (Lie.coadjointRepresentation ℝ I G).orbitMap η (h.orbitLevelProj hemb x) = -μ x := by
  rw [orbitLevelProj_apply, orbitMap_orbitLevelGraph_snd]

/-- The graph of `x` is the pair `(x, orbitLevelProj x)`. -/
theorem coe_orbitLevelGraph (x : h.orbitLevel η) :
    (h.orbitLevelGraph hemb x : M × (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer η)) =
      ((x : M), h.orbitLevelProj hemb x) :=
  (rfl)

/-- **`orbitLevelProj` is equivariant**: it intertwines the action of `G` on the preimage of the
orbit with its action on `G ⧸ G_η`. -/
theorem orbitLevelProj_smul (g : G) (x : h.orbitLevel η) :
    h.orbitLevelProj hemb (g • x) = g • h.orbitLevelProj hemb x := by
  simp only [orbitLevelProj_apply, orbitLevelGraph_smul, SubMulAction.val_smul, Prod.smul_snd]

/-! ### The atlas of the preimage of the orbit -/

section Atlas

/-! The atlas of the product's zero level is `zeroLevelChartedSpace` for the product form, which
is nondegenerate (`TauCeti.SmoothTwoForm.IsNondegenerate.prod`), with freeness from
`stabilizer_zeroLevel_prod_eq_bot`; the orbit `G ⧸ G_η` is Hausdorff by Tau Ceti's instance
`Module.Dual.instT2SpaceQuotientStabilizer`, and `dim (M × O) = dim M + dim O`
(`Module.finrank_prod`). -/

variable [I'.Boundaryless] [T2Space M] {m : ℕ} (hσ : σ.IsNondegenerate)
  (hfree : ∀ x ∈ h.orbitLevel η, MulAction.stabilizer G x = ⊥)
  (hm : finrank ℝ E' + finrank ℝ (Subgroup.QuotientModelSpace I
    ((Lie.coadjointRepresentation ℝ I G).stabilizer η)) - finrank ℝ (GroupLieAlgebra I G) = m)

omit [I'.Boundaryless] [T2Space M] in
include hσ hfree hm in
/-- **The zero-level hypotheses for the product.** What the results of `ZeroLevel/Basic.lean` ask
of the product form `σ.prod η.coadjointOrbitForm` and its moment map `(x, q) ↦ μ x + ι q` on
`M × (G ⧸ G_η)`, other than properness: the form is nondegenerate, `G` acts freely at every point
of the zero level (`stabilizer_zeroLevel_prod_eq_bot`), and `dim (M × (G ⧸ G_η)) - dim 𝔤 = m`. -/
theorem zeroLevelProd_hypotheses :
    (σ.prod η.coadjointOrbitForm).IsNondegenerate ∧
      (∀ p : M × (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer η),
        μ p.1 + (Lie.coadjointRepresentation ℝ I G).orbitMap η p.2 = 0 →
          MulAction.stabilizer G p = ⊥) ∧
      finrank ℝ (E' × Subgroup.QuotientModelSpace I
        ((Lie.coadjointRepresentation ℝ I G).stabilizer η)) -
          finrank ℝ (GroupLieAlgebra I G) = m :=
  ⟨hσ.prod η.isSymplectic_coadjointOrbitForm.isNondegenerate,
    h.stabilizer_zeroLevel_prod_eq_bot η hfree, by rwa [Module.finrank_prod]⟩

include hσ hfree hm in
/-- The atlas of the zero level of the product moment map on `M × (G ⧸ G_η)`: the atlas
`zeroLevelChartedSpace` for the product form `σ.prod η.coadjointOrbitForm`, which is nondegenerate
when `σ` is, with freeness at every point of that level given by freeness on the preimage of the
orbit (`stabilizer_zeroLevel_prod_eq_bot`). It is modelled on `Fin m → ℝ` for
`m = dim M + dim (G ⧸ G_η) - dim 𝔤`. -/
-- Exposed so that `orbitLevelQuotientDiffeomorph` (`CoadjointOrbit/Quotient.lean`) can match
-- its target atlas with that of Tau Ceti's `ProperSMul.orbitRelQuotientDiffeomorph` by definition.
@[expose, instance_reducible]
def zeroLevelProdChartedSpace :
    ChartedSpace (Fin m → ℝ) ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0) :=
  have hP := h.zeroLevelProd_hypotheses hσ hfree hm
  (h.prod_coadjointOrbitForm η).zeroLevelChartedSpace hP.1 hP.2.1 (n := m) hP.2.2

/-- `zeroLevelProdChartedSpace` is the atlas `zeroLevelChartedSpace` of the product form. -/
theorem zeroLevelProdChartedSpace_def :
    h.zeroLevelProdChartedSpace hσ hfree hm =
      have hP := h.zeroLevelProd_hypotheses hσ hfree hm
      (h.prod_coadjointOrbitForm η).zeroLevelChartedSpace hP.1 hP.2.1 (n := m) hP.2.2 :=
  (rfl)

/-- The zero level of the product moment map is a smooth manifold, for the atlas
`zeroLevelProdChartedSpace`. -/
theorem isManifold_zeroLevelProd :
    letI := h.zeroLevelProdChartedSpace hσ hfree hm
    IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0) :=
  have hP := h.zeroLevelProd_hypotheses hσ hfree hm
  (h.prod_coadjointOrbitForm η).isManifold_zeroLevel hP.1 hP.2.1 (n := m) hP.2.2

/-- The inclusion of the zero level of the product moment map into `M × (G ⧸ G_η)` is a smooth
embedding, for the atlas `zeroLevelProdChartedSpace`. -/
theorem isSmoothEmbedding_coe_zeroLevelProd :
    letI := h.zeroLevelProdChartedSpace hσ hfree hm
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ)
      (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
        ((Lie.coadjointRepresentation ℝ I G).stabilizer η))) ∞
      (Subtype.val : ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0) →
        M × (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer η)) :=
  have hP := h.zeroLevelProd_hypotheses hσ hfree hm
  (h.prod_coadjointOrbitForm η).isSmoothEmbedding_coe_zeroLevel hP.1 hP.2.1 (n := m) hP.2.2

include hσ hfree hm in
/-- **The atlas of the preimage of an embedded orbit.** If the form is nondegenerate, the orbit
map of `η` is a topological embedding and `G` acts freely at every point of the preimage of the
orbit, then the preimage carries the atlas `zeroLevelProdChartedSpace` of the zero level of the
product moment map on `M × (G ⧸ G_η)`, pulled back along the graph homeomorphism
`orbitLevelGraph`. It is modelled on `Fin m → ℝ` for `m = dim M + dim (G ⧸ G_η) - dim 𝔤`. -/
@[instance_reducible]
def orbitLevelChartedSpace : ChartedSpace (Fin m → ℝ) (h.orbitLevel η) :=
  letI := h.zeroLevelProdChartedSpace hσ hfree hm
  (h.orbitLevelGraph hemb).pullbackChartedSpace

/-- `orbitLevelChartedSpace` is the atlas `zeroLevelProdChartedSpace` pulled back along the graph
homeomorphism `orbitLevelGraph`. -/
theorem orbitLevelChartedSpace_def :
    h.orbitLevelChartedSpace hemb hσ hfree hm =
      letI := h.zeroLevelProdChartedSpace hσ hfree hm
      (h.orbitLevelGraph hemb).pullbackChartedSpace :=
  (rfl)

/-- **The preimage of an embedded orbit is a smooth manifold**, for the atlas
`orbitLevelChartedSpace`. -/
theorem isManifold_orbitLevel :
    letI := h.orbitLevelChartedSpace hemb hσ hfree hm
    IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ (h.orbitLevel η) :=
  letI := h.zeroLevelProdChartedSpace hσ hfree hm
  haveI := h.isManifold_zeroLevelProd hσ hfree hm
  (h.orbitLevelGraph hemb).pullback_isManifold _ _

/-- **The graph is a diffeomorphism** from the preimage of an embedded orbit, with the atlas
`orbitLevelChartedSpace`, onto the zero level of the product moment map, with the atlas
`zeroLevelProdChartedSpace`. -/
def orbitLevelGraphDiffeomorph :
    letI := h.orbitLevelChartedSpace hemb hσ hfree hm
    letI := h.zeroLevelProdChartedSpace hσ hfree hm
    h.orbitLevel η ≃ₘ⟮𝓘(ℝ, Fin m → ℝ), 𝓘(ℝ, Fin m → ℝ)⟯
      ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0) :=
  letI := h.zeroLevelProdChartedSpace hσ hfree hm
  (h.orbitLevelGraph hemb).pullbackDiffeomorph _ _

/-- The diffeomorphism `orbitLevelGraphDiffeomorph` is the graph map `orbitLevelGraph`. -/
@[simp]
theorem coe_orbitLevelGraphDiffeomorph :
    letI := h.orbitLevelChartedSpace hemb hσ hfree hm
    letI := h.zeroLevelProdChartedSpace hσ hfree hm
    ⇑(h.orbitLevelGraphDiffeomorph hemb hσ hfree hm) = h.orbitLevelGraph hemb :=
  letI := h.zeroLevelProdChartedSpace hσ hfree hm
  (h.orbitLevelGraph hemb).coe_pullbackDiffeomorph _ _

/-- The inverse of `orbitLevelGraphDiffeomorph` is the inverse of `orbitLevelGraph`. -/
@[simp]
theorem coe_orbitLevelGraphDiffeomorph_symm :
    letI := h.orbitLevelChartedSpace hemb hσ hfree hm
    letI := h.zeroLevelProdChartedSpace hσ hfree hm
    ⇑(h.orbitLevelGraphDiffeomorph hemb hσ hfree hm).symm = (h.orbitLevelGraph hemb).symm :=
  letI := h.zeroLevelProdChartedSpace hσ hfree hm
  (h.orbitLevelGraph hemb).coe_pullbackDiffeomorph_symm _ _

/-- **`G` acts smoothly on the preimage of an embedded orbit**, for the atlas
`orbitLevelChartedSpace`. -/
theorem contMDiffSMul_orbitLevel :
    letI := h.orbitLevelChartedSpace hemb hσ hfree hm
    ContMDiffSMul I 𝓘(ℝ, Fin m → ℝ) ∞ G (h.orbitLevel η) := by
  let := h.zeroLevelProdChartedSpace hσ hfree hm
  have := h.isManifold_zeroLevelProd hσ hfree hm
  let := h.orbitLevelChartedSpace hemb hσ hfree hm
  have := h.isManifold_orbitLevel hemb hσ hfree hm
  -- Through the graph, the action on the preimage is the action on the product's level.
  exact ((h.orbitLevelGraph hemb).isSmoothEmbedding_comp_pullbackChartedSpace_iff.2
    (h.isSmoothEmbedding_coe_zeroLevelProd hσ hfree hm)).contMDiffSMul contMDiff_id
    fun g x ↦ by simp [h.orbitLevelGraph_smul hemb g x]

/-- **The map to the orbit is smooth**: `orbitLevelProj` is smooth for the atlas
`orbitLevelChartedSpace` of the preimage and the manifold structure of `G ⧸ G_η`. -/
theorem contMDiff_orbitLevelProj :
    letI := h.orbitLevelChartedSpace hemb hσ hfree hm
    ContMDiff 𝓘(ℝ, Fin m → ℝ)
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer η)) ∞
      (h.orbitLevelProj hemb) := by
  let := h.zeroLevelProdChartedSpace hσ hfree hm
  let := h.orbitLevelChartedSpace hemb hσ hfree hm
  let Φ := h.orbitLevelGraphDiffeomorph hemb hσ hfree hm
  have hΦ : ⇑Φ = h.orbitLevelGraph hemb := h.coe_orbitLevelGraphDiffeomorph hemb hσ hfree hm
  -- `orbitLevelProj` is the inclusion of the product's level, then `Prod.snd`, after the graph.
  have hsmooth := contMDiff_snd.comp <|
    (h.isSmoothEmbedding_coe_zeroLevelProd hσ hfree hm).contMDiff.comp Φ.contMDiff
  rw [hΦ] at hsmooth
  exact hsmooth.congr (h.orbitLevelProj_apply hemb)

include hemb in
/-- **The first projection of the product's zero level is a smooth embedding.** For the atlas
`zeroLevelProdChartedSpace`, the map `(x, q) ↦ x` from the zero level of the product moment map
`(x, q) ↦ μ x + ι q` into `M` is a smooth embedding. It is an immersion since a tangent vector
`(0, w)` of the level has `dι w = 0`, and `dι` is injective; it is a topological embedding since
it is the inverse of the graph `orbitLevelGraph` followed by the inclusion of the preimage of the
orbit. -/
theorem isSmoothEmbedding_fst_comp_coe_zeroLevelProd :
    letI := h.zeroLevelProdChartedSpace hσ hfree hm
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) I' ∞
      (Prod.fst ∘ (Subtype.val : ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0) →
        M × (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer η))) := by
  let := h.zeroLevelProdChartedSpace hσ hfree hm
  have := h.isManifold_zeroLevelProd hσ hfree hm
  have hj := h.isSmoothEmbedding_coe_zeroLevelProd hσ hfree hm
  refine ⟨contMDiff_fst.comp hj.contMDiff |>.isImmersion_of_injective_mfderiv (by simp)
    fun z ↦ ?_, Topology.IsEmbedding.subtypeVal.comp (h.orbitLevelGraph hemb).symm.isEmbedding⟩
  rw [mfderiv_comp z mdifferentiableAt_fst (hj.contMDiff.mdifferentiableAt (by simp)),
    injective_iff_map_eq_zero]
  intro v hv
  refine hj.isImmersion.mfderiv_injective (by simp) z (Eq.trans ?_ (map_zero _).symm)
  set u := mfderiv 𝓘(ℝ, Fin m → ℝ) (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
    ((Lie.coadjointRepresentation ℝ I G).stabilizer η))) Subtype.val z v
  -- The tangent vector `u = (0, w)` lies in the kernel of the product moment map's differential.
  have hu : u ∈ LinearMap.range (mfderiv 𝓘(ℝ, Fin m → ℝ) _ (Subtype.val :
      ((h.prod_coadjointOrbitForm η).orbitPreimageSubMulAction 0) → _) z).toLinearMap :=
    LinearMap.mem_range_self _ v
  have hP := h.zeroLevelProd_hypotheses hσ hfree hm
  rw [(h.prod_coadjointOrbitForm η).range_mfderiv_coe_zeroLevel hP.1 hP.2.1 (n := m) hP.2.2,
    LinearMap.mem_ker, IsMomentMap.differential_prod_apply h.toIsMomentMap
      η.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap] at hu
  have h1 : u.1 = 0 := (TauCeti.mfderiv_fst_apply _ _).symm.trans hv
  have h0 : h.differential z.val.1 u.1 = 0 := by
    rw [show u.1 = (0 : TangentSpace I' z.val.1) from h1, map_zero]
  rw [h0, zero_add] at hu
  exact Prod.ext h1
    (η.injective_differential_orbitMap_coadjointRepresentation _ (hu.trans (map_zero _).symm))

/-- **The preimage of an embedded orbit is an embedded submanifold**: for the atlas
`orbitLevelChartedSpace`, the inclusion of the preimage of the orbit into `M` is a smooth
embedding. -/
theorem isSmoothEmbedding_coe_orbitLevel :
    letI := h.orbitLevelChartedSpace hemb hσ hfree hm
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) I' ∞ (Subtype.val : h.orbitLevel η → M) := by
  let := h.zeroLevelProdChartedSpace hσ hfree hm
  have := h.isManifold_zeroLevelProd hσ hfree hm
  rw [orbitLevelChartedSpace_def]
  -- The inclusion is the graph followed by the first projection of the level.
  have := (h.orbitLevelGraph hemb).isSmoothEmbedding_comp_pullbackChartedSpace_iff.2
    (h.isSmoothEmbedding_fst_comp_coe_zeroLevelProd hemb hσ hfree hm)
  have hval : (Prod.fst ∘ Subtype.val) ∘ h.orbitLevelGraph hemb = Subtype.val :=
    funext (h.orbitLevelGraph_fst hemb)
  rwa [hval] at this

end Atlas

end Graph

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti

end

end
