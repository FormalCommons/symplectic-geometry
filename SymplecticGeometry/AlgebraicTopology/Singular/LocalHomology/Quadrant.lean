/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Model
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Homotopy.QuadrantComplement

/-!
# Local homology at a point of a face of a manifold with corners

Let `V` be a real topological vector space and `ι` a type. In the quadrant

`Q = {(v, t) ∈ V × ℝ^ι | t_i ≥ 0 for all i}`,

the local model of manifolds with corners, a point `x` with a vanishing corner coordinate
`x.2 j = 0` lies on a face of `Q`. Both `Q` and `Q ∖ {x}` are contractible (the latter by Tau Ceti's
`TauCeti.contractibleSpace_quadrant_diff`), so the local homology `Hₖ(Q, Q ∖ {x})` vanishes in every
degree (`TauCeti.isZero_localHomology_quadrant_singleton`). By excision the same holds at a point of
a T1 space `M` that a chart onto an open subset of `Q` sends to such a point
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_quadrant`), for charts with values in
`V × W × ℝ^ι` with the quadrant on the last factor
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_prod_quadrant`), and for charts with values
in `(V × ℝ≥0) × W × ℝ^ι`, whose half-line factor is one more corner coordinate
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_prod_nnreal_quadrant`).

These are the pointwise counterparts of Tau Ceti's bounds along compact sets,
`TauCeti.isZero_localHomology_quadrant_prod_pi`,
`TauCeti.isZero_localHomology_of_homeomorph_quadrant` and
`TauCeti.isZero_localHomology_of_homeomorph_prod_nnreal_quadrant`. The proofs follow theirs:
the contractibility argument of the first, the two excisions of the second, and the change of
model of the third, which moves the half-line coordinate to the corner coordinate at `none` of
`(V × W) × ℝ^(Option ι)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3
-/

public section

noncomputable section

open CategoryTheory Limits NNReal Set Topology

universe w

namespace TauCeti

section Quadrant

variable {𝒞 : Type*} [Category 𝒞] [HasCoproducts.{w} 𝒞] [Abelian 𝒞] (R : 𝒞)
  {V : Type w} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] {ι : Type w}

/-- **Local homology of the quadrant vanishes at the points of its faces.** At a point `x` of the
quadrant `Q = {(v, t) ∈ V × ℝ^ι | t ≥ 0}` with a vanishing corner coordinate `x.2 j = 0`, the local
homology `Hₖ(Q, Q ∖ {x})` vanishes in every degree `k`. -/
theorem isZero_localHomology_quadrant_singleton {x : ↥{m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}} {j : ι}
    (hx : (x : V × (ι → ℝ)).2 j = 0) (k : ℕ) : IsZero (localHomology R {x} k) := by
  classical
  set Q := {m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}
  have hQv : Convex ℝ Q := (convex_Ici (0 : ι → ℝ)).linear_preimage (LinearMap.snd ℝ V (ι → ℝ))
  have : ContractibleSpace Q := hQv.contractibleSpace ⟨0, fun _ ↦ le_rfl⟩
  refine isZero_localHomology_of_contractibleSpace R (((IsEmbedding.subtypeVal.homeomorphImage
    _).trans (.setCongr image_val_compl)).contractibleSpace_iff.2 ?_) k
  rw [image_singleton]
  refine contractibleSpace_quadrant_diff j 0 (fun y hy ↦ ?_) fun y hy s hs hsy ↦ ?_
  · rw [mem_singleton_iff.1 hy, hx]
  · rw [mem_singleton_iff.1 hy] at hsy ⊢
    rw [le_antisymm (hsy.trans hx.le) hs, zero_smul, sub_zero]
    exact mem_singleton _

variable [T1Space V] {M : Type w} [TopologicalSpace M] [T1Space M]

/-- **Local homology vanishes at the points of the faces of a quadrant chart.** Let `V` and `M` be
T1 spaces and `U` an open subset of `M`, homeomorphic through `φ` to `O ∩ Q` for an open subset `O`
of `V × ℝ^ι` and the quadrant `Q = {t ≥ 0}`. If `φ` sends `x ∈ U` to a point with a vanishing
corner coordinate `(φ x).2 j = 0`, then `Hₖ(M, M ∖ {x})` vanishes in every degree `k`: excision
along `U` and along the open subset `O ∩ Q` of `Q` reduces this to
`TauCeti.isZero_localHomology_quadrant_singleton`. -/
theorem isZero_localHomology_singleton_of_homeomorph_quadrant {U : Set M} (hU : IsOpen U)
    {O : Set (V × (ι → ℝ))} (hO : IsOpen O)
    (φ : U ≃ₜ ↥(O ∩ {m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i})) {x : M} (hx : x ∈ U) {j : ι}
    (hj : (φ ⟨x, hx⟩ : V × (ι → ℝ)).2 j = 0) (k : ℕ) : IsZero (localHomology R {x} k) := by
  let Q := {m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}
  -- The inclusion of `U` into `M`, and `U` as an open subset of `Q` through `φ`.
  let i : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hi : IsOpenEmbedding i := hU.isOpenEmbedding_subtypeVal
  let e : C(U, Q) := ⟨inclusion inter_subset_right ∘ φ, by fun_prop⟩
  have he : IsOpenEmbedding e := by
    refine (IsOpenEmbedding.inclusion inter_subset_right ?_).comp φ.isOpenEmbedding
    have : (Subtype.val : Q → V × (ι → ℝ)) ⁻¹' (O ∩ Q) = Subtype.val ⁻¹' O := by
      ext x
      simp
    exact this ▸ hO.preimage continuous_subtypeVal
  have hix : i ⁻¹' {x} = {⟨x, hx⟩} := by
    ext y
    simp [i, Subtype.ext_iff]
  refine (isZero_localHomology_iff_of_isOpenEmbedding R i hi hix isClosed_singleton
    (singleton_subset_iff.2 ⟨⟨x, hx⟩, rfl⟩) k).1 ?_
  refine (isZero_localHomology_iff_of_isOpenEmbedding R e he
    (by rw [← image_singleton, he.injective.preimage_image]) isClosed_singleton
    (singleton_subset_iff.2 (mem_range_self _)) k).2 ?_
  exact isZero_localHomology_quadrant_singleton R (j := j) hj k

end Quadrant

section Prod

universe v

variable {𝒞 : Type*} [Category 𝒞] [HasCoproducts.{max v w} 𝒞] [Abelian 𝒞] (R : 𝒞)
  {V : Type v} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] [T1Space V]
  {W : Type w} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
  [ContinuousSMul ℝ W] [T1Space W]
  {ι : Type (max v w)} {M : Type (max v w)} [TopologicalSpace M] [T1Space M]

/-- **Local homology vanishes at the points of the faces of a corner chart.** Let `V`, `W` and `M`
be T1 spaces and `U` an open subset of `M`, homeomorphic through `φ` to `O ∩ Q` for an open subset
`O` of `V × W × ℝ^ι` and the quadrant `Q = {t ≥ 0}` of its last factor. If `φ` sends `x ∈ U` to a
point with a vanishing corner coordinate `(φ x).2.2 j = 0`, then `Hₖ(M, M ∖ {x})` vanishes in every
degree `k`: regrouping the model as `(V × W) × ℝ^ι` reduces this to
`TauCeti.isZero_localHomology_singleton_of_homeomorph_quadrant`. -/
theorem isZero_localHomology_singleton_of_homeomorph_prod_quadrant {U : Set M} (hU : IsOpen U)
    {O : Set (V × W × (ι → ℝ))} (hO : IsOpen O)
    (φ : U ≃ₜ ↥(O ∩ {m : V × W × (ι → ℝ) | ∀ i, 0 ≤ m.2.2 i})) {x : M} (hx : x ∈ U) {j : ι}
    (hj : (φ ⟨x, hx⟩ : V × W × (ι → ℝ)).2.2 j = 0) (k : ℕ) : IsZero (localHomology R {x} k) := by
  let e := Homeomorph.prodAssoc V W (ι → ℝ)
  let ψ : ↥(O ∩ {m : V × W × (ι → ℝ) | ∀ i, 0 ≤ m.2.2 i}) ≃ₜ
      ↥(e ⁻¹' O ∩ {m : (V × W) × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}) :=
    { toFun m := ⟨e.symm m.val, by rw [mem_preimage, e.apply_symm_apply]; exact m.property.1,
        m.property.2⟩
      invFun m := ⟨e m.val, m.property.1, m.property.2⟩
      left_inv m := Subtype.ext (e.apply_symm_apply m.val)
      right_inv m := Subtype.ext (e.symm_apply_apply m.val)
      continuous_toFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _ }
  exact isZero_localHomology_singleton_of_homeomorph_quadrant R hU (hO.preimage e.continuous)
    (φ.trans ψ) hx hj k

end Prod

section HalfLine

universe v

variable {𝒞 : Type*} [Category 𝒞] [HasCoproducts.{max v w} 𝒞] [Abelian 𝒞] (R : 𝒞)
  {V : Type v} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] [T1Space V]
  {W : Type w} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
  [ContinuousSMul ℝ W] [T1Space W]
  {ι : Type (max v w)} {M : Type (max v w)} [TopologicalSpace M] [T1Space M]

/-- **Local homology vanishes at the points of the faces of a corner chart with a half-line
factor.** Let `V`, `W` and `M` be T1 spaces and `U` an open subset of `M`, homeomorphic
through `φ` to `O ∩ Q` for an open subset `O` of `(V × ℝ≥0) × W × ℝ^ι` and the quadrant
`Q = {t ≥ 0}` of its last factor. If `φ` sends `x ∈ U` to a point with a vanishing corner
coordinate `(φ x).2.2 j = 0`, then `Hₖ(M, M ∖ {x})` vanishes in every degree `k`: the half-line
`ℝ≥0` is one more corner coordinate, so `Q` is the quadrant of `(V × W) × ℝ^(Option ι)`
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_quadrant`). -/
theorem isZero_localHomology_singleton_of_homeomorph_prod_nnreal_quadrant {U : Set M}
    (hU : IsOpen U) {O : Set ((V × ℝ≥0) × W × (ι → ℝ))} (hO : IsOpen O)
    (φ : U ≃ₜ ↥(O ∩ {m : (V × ℝ≥0) × W × (ι → ℝ) | ∀ i, 0 ≤ m.2.2 i})) {x : M} (hx : x ∈ U)
    {j : ι} (hj : (φ ⟨x, hx⟩ : (V × ℝ≥0) × W × (ι → ℝ)).2.2 j = 0) (k : ℕ) :
    IsZero (localHomology R {x} k) := by
  -- The half-line coordinate becomes the corner coordinate at `none`.
  let f : (V × ℝ≥0) × W × (ι → ℝ) → (V × W) × (Option ι → ℝ) :=
    fun m ↦ ((m.1.1, m.2.1), fun o ↦ o.elim (m.1.2 : ℝ) m.2.2)
  let g : (V × W) × (Option ι → ℝ) → (V × ℝ≥0) × W × (ι → ℝ) :=
    fun m ↦ ((m.1.1, (m.2 none).toNNReal), m.1.2, fun i ↦ m.2 (some i))
  have hf : Continuous f := by
    refine (continuous_fst.fst.prodMk continuous_snd.fst).prodMk (continuous_pi fun o ↦ ?_)
    cases o with
    | none => exact NNReal.continuous_coe.comp continuous_fst.snd
    | some i => exact (continuous_apply i).comp continuous_snd.snd
  have hg : Continuous g :=
    (continuous_fst.fst.prodMk (continuous_real_toNNReal.comp ((continuous_apply none).comp
      continuous_snd))).prodMk (continuous_fst.snd.prodMk (continuous_pi fun i ↦
        (continuous_apply (some i)).comp continuous_snd))
  have hgf : ∀ m, g (f m) = m := fun m ↦ by simp [f, g]
  have hfg : ∀ m : (V × W) × (Option ι → ℝ), 0 ≤ m.2 none → f (g m) = m := fun m hm ↦ by
    refine Prod.ext rfl (funext fun o ↦ ?_)
    cases o with
    | none => exact Real.coe_toNNReal _ hm
    | some i => rfl
  let ψ : ↥(O ∩ {m : (V × ℝ≥0) × W × (ι → ℝ) | ∀ i, 0 ≤ m.2.2 i}) ≃ₜ
      ↥(g ⁻¹' O ∩ {m : (V × W) × (Option ι → ℝ) | ∀ i, 0 ≤ m.2 i}) :=
    { toFun m := ⟨f m.val, by rw [mem_preimage, hgf]; exact m.property.1, fun o ↦ by
        cases o with
        | none => exact NNReal.coe_nonneg _
        | some i => exact m.property.2 i⟩
      invFun m := ⟨g m.val, m.property.1, fun i ↦ m.property.2 (some i)⟩
      left_inv m := Subtype.ext (hgf m.val)
      right_inv m := Subtype.ext (hfg m.val (m.property.2 none))
      continuous_toFun := (hf.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (hg.comp continuous_subtypeVal).subtype_mk _ }
  exact isZero_localHomology_singleton_of_homeomorph_quadrant R hU (hO.preimage hg) (φ.trans ψ) hx
    (j := some j) hj k

end HalfLine

end TauCeti

end
