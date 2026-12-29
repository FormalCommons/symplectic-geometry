/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.AtParam
public import SymplecticGeometry.Topology.Homeomorph.Subtype.Union

/-!
# The thickened spaces over the two ends of a path

For a family `Jfam : unitInterval → SmoothAlmostComplexStructure I M`, the points of its thickened
and moduli spaces with parameter `0` or `1` form the sum of the corresponding spaces of the two
constant families `fun _ : PUnit ↦ Jfam 0` and `fun _ : PUnit ↦ Jfam 1`. This is the
identification of the boundary of the atlas over a path with the two atlases at its ends, in the
proof of [Pardon2016], Lemma 9.3.2.

The fibres over `0` and over `1` of a continuous map to `unitInterval` are disjoint and closed, so
the preimage of `{0, 1}` is their sum (`Homeomorph.Set.preimagePair`). Each fibre is the space of
the constant family at its point (`thickenedAtParamHomeomorphOfT1Space`,
`moduliAtParamHomeomorph` in `StableMap/Thickening/AtParam.lean`).

## Main definitions

* `SymplecticGeometry.StableMap.thickenedAtEndsHomeomorph`: for every finite set `A` of data, the
  homeomorphism of the subspace `thickened.param A ⁻¹' {0, 1}` of the thickened space of `Jfam`
  with the sum of the thickened spaces of the two constant families.
* `SymplecticGeometry.StableMap.moduliAtEndsHomeomorph`: the same for the moduli spaces, with the
  Gromov topologies.

## Main results

The homeomorphisms respect, summand by summand, the data of the implicit atlases of
`StableMap/ImplicitAtlas.lean`, indexed by the unfoldable data of
`StableMap/Thickening/Unfoldable.lean`:

* the relabelled actions (`thickenedAtEndsHomeomorph_relabelAct`);
* the relabelled Kuranishi maps (`kuranishi_thickenedAtEndsHomeomorph`);
* the regular loci (`thickenedAtEndsHomeomorph_mem_regLocus_iff`);
* the footprint maps on the zero sets
  (`coe_thickenedAtEndsHomeomorph_symm_inl_unfoldableFootprintMap` and its counterpart for the
  second summand);
* for no data, the identification with the moduli space
  (`moduliAtEndsHomeomorph_thickenedEmptyHomeomorph`).

These are the statements, in terms of the thickened and moduli spaces, of the axioms of an
isomorphism (`TauCeti.ImplicitAtlas.Core.Iso`) between the boundary of the atlas over the path and
the union of the atlases at its ends.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.3, Lemma 9.3.2.
-/

public noncomputable section

open scoped Manifold ContDiff
open TauCeti TauCeti.ImplicitAtlas

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {Jfam : unitInterval → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {A : Finset (Datum I M g n)}

/-! ### The homeomorphisms -/

/-- **The thickened space over the ends of a path is the sum of the thickened spaces at its
ends**: the points of the thickened space of `Jfam` with parameter `0` or `1` form the sum of the
fibres over `0` and over `1` (`Homeomorph.Set.preimagePair`), and each fibre is the thickened
space of the constant family at its point (`thickenedAtParamHomeomorphOfT1Space`). -/
def thickenedAtEndsHomeomorph (Jfam : unitInterval → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) (A : Finset (Datum I M g n)) :
    thickened.param (Jfam := Jfam) (β := β) A ⁻¹' {0, 1} ≃ₜ
      thickened (fun _ : PUnit ↦ Jfam 0) g n β A ⊕ thickened (fun _ : PUnit ↦ Jfam 1) g n β A :=
  (Homeomorph.Set.preimagePair thickened.continuous_param zero_ne_one).trans
    ((thickenedAtParamHomeomorphOfT1Space Jfam g n β A 0).symm.sumCongr
      (thickenedAtParamHomeomorphOfT1Space Jfam g n β A 1).symm)

/-- The inverse of `thickenedAtEndsHomeomorph` on the first summand is the map at the parameter
`0`. -/
@[simp]
theorem coe_thickenedAtEndsHomeomorph_symm_inl (c : thickened (fun _ : PUnit ↦ Jfam 0) g n β A) :
    ((thickenedAtEndsHomeomorph Jfam g n β A).symm (.inl c) : thickened Jfam g n β A) =
      thickenedToFamily A 0 c := by
  rw [thickenedAtEndsHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.sumCongr_symm,
    Homeomorph.symm_symm, Homeomorph.symm_symm]
  exact (Homeomorph.Set.coe_preimagePair_symm_inl _ _ _).trans
    (by rw [toEquiv_thickenedAtParamHomeomorphOfT1Space, coe_thickenedAtParamEquiv_apply])

/-- The inverse of `thickenedAtEndsHomeomorph` on the second summand is the map at the
parameter `1`. -/
@[simp]
theorem coe_thickenedAtEndsHomeomorph_symm_inr (c : thickened (fun _ : PUnit ↦ Jfam 1) g n β A) :
    ((thickenedAtEndsHomeomorph Jfam g n β A).symm (.inr c) : thickened Jfam g n β A) =
      thickenedToFamily A 1 c := by
  rw [thickenedAtEndsHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.sumCongr_symm,
    Homeomorph.symm_symm, Homeomorph.symm_symm]
  exact (Homeomorph.Set.coe_preimagePair_symm_inr _ _ _).trans
    (by rw [toEquiv_thickenedAtParamHomeomorphOfT1Space, coe_thickenedAtParamEquiv_apply])

/-- The image under the map at the parameter `0` goes to the first summand. -/
theorem thickenedAtEndsHomeomorph_mk_thickenedToFamily_zero
    (c : thickened (fun _ : PUnit ↦ Jfam 0) g n β A)
    (hc : thickenedToFamily A 0 c ∈ thickened.param (Jfam := Jfam) (β := β) A ⁻¹' {0, 1}) :
    thickenedAtEndsHomeomorph Jfam g n β A ⟨thickenedToFamily A 0 c, hc⟩ = .inl c :=
  (Homeomorph.eq_symm_apply _).1
    (Subtype.ext (coe_thickenedAtEndsHomeomorph_symm_inl c).symm)

/-- The image under the map at the parameter `1` goes to the second summand. -/
theorem thickenedAtEndsHomeomorph_mk_thickenedToFamily_one
    (c : thickened (fun _ : PUnit ↦ Jfam 1) g n β A)
    (hc : thickenedToFamily A 1 c ∈ thickened.param (Jfam := Jfam) (β := β) A ⁻¹' {0, 1}) :
    thickenedAtEndsHomeomorph Jfam g n β A ⟨thickenedToFamily A 1 c, hc⟩ = .inr c :=
  (Homeomorph.eq_symm_apply _).1
    (Subtype.ext (coe_thickenedAtEndsHomeomorph_symm_inr c).symm)

/-- **The moduli space over the ends of a path is the sum of the moduli spaces at its ends**, for
the Gromov topologies: the points of the moduli space of `Jfam` with parameter `0` or `1` form the
sum of the fibres over `0` and over `1` (`Homeomorph.Set.preimagePair`), and each fibre is the
moduli space of the constant family at its point (`moduliAtParamHomeomorph`). -/
def moduliAtEndsHomeomorph (Jfam : unitInterval → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) :
    moduli.param (Jfam := Jfam) (g := g) (n := n) (β := β) ⁻¹' {0, 1} ≃ₜ
      moduli (fun _ : PUnit ↦ Jfam 0) g n β ⊕ moduli (fun _ : PUnit ↦ Jfam 1) g n β :=
  (Homeomorph.Set.preimagePair moduli.continuous_param zero_ne_one).trans
    ((moduliAtParamHomeomorph Jfam g n β 0).symm.sumCongr
      (moduliAtParamHomeomorph Jfam g n β 1).symm)

/-- The inverse of `moduliAtEndsHomeomorph` on the first summand is the map at the parameter
`0`. -/
@[simp]
theorem coe_moduliAtEndsHomeomorph_symm_inl (c : moduli (fun _ : PUnit ↦ Jfam 0) g n β) :
    ((moduliAtEndsHomeomorph Jfam g n β).symm (.inl c) : moduli Jfam g n β) =
      moduliToFamily 0 c := by
  rw [moduliAtEndsHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.sumCongr_symm,
    Homeomorph.symm_symm, Homeomorph.symm_symm]
  exact (Homeomorph.Set.coe_preimagePair_symm_inl _ _ _).trans
    (by rw [toEquiv_moduliAtParamHomeomorph, coe_moduliAtParamEquiv_apply])

/-- The inverse of `moduliAtEndsHomeomorph` on the second summand is the map at the parameter
`1`. -/
@[simp]
theorem coe_moduliAtEndsHomeomorph_symm_inr (c : moduli (fun _ : PUnit ↦ Jfam 1) g n β) :
    ((moduliAtEndsHomeomorph Jfam g n β).symm (.inr c) : moduli Jfam g n β) =
      moduliToFamily 1 c := by
  rw [moduliAtEndsHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.sumCongr_symm,
    Homeomorph.symm_symm, Homeomorph.symm_symm]
  exact (Homeomorph.Set.coe_preimagePair_symm_inr _ _ _).trans
    (by rw [toEquiv_moduliAtParamHomeomorph, coe_moduliAtParamEquiv_apply])

/-- The image under the map of moduli spaces at the parameter `0` goes to the first summand. -/
theorem moduliAtEndsHomeomorph_mk_moduliToFamily_zero (c : moduli (fun _ : PUnit ↦ Jfam 0) g n β)
    (hc : moduliToFamily 0 c ∈ moduli.param (Jfam := Jfam) (g := g) (n := n) (β := β) ⁻¹' {0, 1}) :
    moduliAtEndsHomeomorph Jfam g n β ⟨moduliToFamily 0 c, hc⟩ = .inl c :=
  (Homeomorph.eq_symm_apply _).1
    (Subtype.ext (coe_moduliAtEndsHomeomorph_symm_inl c).symm)

/-- The image under the map of moduli spaces at the parameter `1` goes to the second summand. -/
theorem moduliAtEndsHomeomorph_mk_moduliToFamily_one (c : moduli (fun _ : PUnit ↦ Jfam 1) g n β)
    (hc : moduliToFamily 1 c ∈ moduli.param (Jfam := Jfam) (g := g) (n := n) (β := β) ⁻¹' {0, 1}) :
    moduliAtEndsHomeomorph Jfam g n β ⟨moduliToFamily 1 c, hc⟩ = .inr c :=
  (Homeomorph.eq_symm_apply _).1
    (Subtype.ext (coe_moduliAtEndsHomeomorph_symm_inr c).symm)

/-! ### The data of the atlases -/

/-- **For no data, the two homeomorphisms agree through `thickenedEmptyHomeomorph`**: on each
summand, `thickenedEmptyHomeomorph` of the constant family at that end. -/
theorem moduliAtEndsHomeomorph_thickenedEmptyHomeomorph
    (x : thickened.param (Jfam := Jfam) (g := g) (n := n) (β := β) ∅ ⁻¹' {0, 1})
    (hx : thickenedEmptyHomeomorph Jfam g n β x ∈
      moduli.param (Jfam := Jfam) (g := g) (n := n) (β := β) ⁻¹' {0, 1}) :
    moduliAtEndsHomeomorph Jfam g n β ⟨thickenedEmptyHomeomorph Jfam g n β x, hx⟩ =
      Sum.map (thickenedEmptyHomeomorph (fun _ : PUnit ↦ Jfam 0) g n β)
        (thickenedEmptyHomeomorph (fun _ : PUnit ↦ Jfam 1) g n β)
        (thickenedAtEndsHomeomorph Jfam g n β ∅ x) := by
  obtain ⟨y, rfl⟩ := (thickenedAtEndsHomeomorph Jfam g n β ∅).symm.surjective x
  rw [Homeomorph.apply_symm_apply]
  rcases y with c | c
  · simp only [coe_thickenedAtEndsHomeomorph_symm_inl, coe_thickenedEmptyHomeomorph,
      thickenedEmptyEquiv_thickenedToFamily, Sum.map_inl,
      moduliAtEndsHomeomorph_mk_moduliToFamily_zero]
  · simp only [coe_thickenedAtEndsHomeomorph_symm_inr, coe_thickenedEmptyHomeomorph,
      thickenedEmptyEquiv_thickenedToFamily, Sum.map_inr,
      moduliAtEndsHomeomorph_mk_moduliToFamily_one]

/-- **The map at a parameter preserves the regular loci**, read through
`thickenedAtEndsHomeomorph`: a point over `0` or `1` lies in the regular locus of `Jfam` exactly
when its image lies in the regular locus of the constant family of its summand
(`thickenedToFamily_mem_regLocus_iff`). -/
theorem thickenedAtEndsHomeomorph_mem_regLocus_iff [FiniteDimensional ℝ F] [T2Space M]
    (x : thickened.param (Jfam := Jfam) (β := β) A ⁻¹' {0, 1}) :
    Sum.elim (· ∈ regLocus (fun _ : PUnit ↦ Jfam 0) β A)
        (· ∈ regLocus (fun _ : PUnit ↦ Jfam 1) β A) (thickenedAtEndsHomeomorph Jfam g n β A x) ↔
      (x : thickened Jfam g n β A) ∈ regLocus Jfam β A := by
  obtain ⟨y, rfl⟩ := (thickenedAtEndsHomeomorph Jfam g n β A).symm.surjective x
  rw [Homeomorph.apply_symm_apply]
  rcases y with c | c
  · rw [Sum.elim_inl, coe_thickenedAtEndsHomeomorph_symm_inl, thickenedToFamily_mem_regLocus_iff]
  · rw [Sum.elim_inr, coe_thickenedAtEndsHomeomorph_symm_inr, thickenedToFamily_mem_regLocus_iff]

section Unfoldable

open scoped UnfoldableDatum

variable {𝒰 : ∀ r, Set (CurveChart g n r)} {S T : Finset (UnfoldableDatum I M 𝒰)}

variable {P : Type} [TopologicalSpace P] {Jfam' : P → SmoothAlmostComplexStructure I M} in
/-- **The map at a parameter commutes with the relabelled actions** of the groups of the
unfoldable data (`thickenedToFamily_smul`). -/
theorem relabelAct_thickenedToFamily (p : P) (γ : (α : S) → α.val.val.Γ)
    (c : thickened (fun _ : PUnit ↦ Jfam' p) g n β (S.map (Function.Embedding.subtype _))) :
    relabelAct (Function.Embedding.subtype _) (act Jfam' β) S γ (thickenedToFamily _ p c) =
      thickenedToFamily _ p
        (relabelAct (Function.Embedding.subtype _) (act (fun _ : PUnit ↦ Jfam' p) β) S γ c) := by
  rw [relabelAct_act_apply, relabelAct_act_apply, thickenedToFamily_smul]

variable {P : Type} {Jfam' : P → SmoothAlmostComplexStructure I M} in
/-- **The map at a parameter commutes with the relabelled Kuranishi maps** of the unfoldable data
(`liftKuranishi_thickenedToFamily`). -/
theorem relabelKuranishi_liftKuranishi_thickenedToFamily (p : P) (α : S)
    (c : thickened (fun _ : PUnit ↦ Jfam' p) g n β (S.map (Function.Embedding.subtype _))) :
    𝒦[Jfam', β] S α (thickenedToFamily _ p c) = 𝒦[fun _ : PUnit ↦ Jfam' p, β] S α c := by
  rw [relabelKuranishi_apply, relabelKuranishi_apply, liftKuranishi_thickenedToFamily]

/-- **`thickenedAtEndsHomeomorph` is equivariant** for the relabelled actions of the groups of the
unfoldable data: on each summand, the action of the constant family at that end. -/
theorem thickenedAtEndsHomeomorph_relabelAct (γ : (α : S) → α.val.val.Γ)
    (x : thickened.param (Jfam := Jfam) (β := β) (S.map (Function.Embedding.subtype _)) ⁻¹' {0, 1})
    (hx : relabelAct (Function.Embedding.subtype _) (act Jfam β) S γ x ∈
      thickened.param (Jfam := Jfam) (β := β) (S.map (Function.Embedding.subtype _)) ⁻¹' {0, 1}) :
    thickenedAtEndsHomeomorph Jfam g n β _
        ⟨relabelAct (Function.Embedding.subtype _) (act Jfam β) S γ x, hx⟩ =
      Sum.map (relabelAct (Function.Embedding.subtype _) (act (fun _ : PUnit ↦ Jfam 0) β) S γ)
        (relabelAct (Function.Embedding.subtype _) (act (fun _ : PUnit ↦ Jfam 1) β) S γ)
        (thickenedAtEndsHomeomorph Jfam g n β _ x) := by
  obtain ⟨y, rfl⟩ := (thickenedAtEndsHomeomorph Jfam g n β _).symm.surjective x
  rw [Homeomorph.apply_symm_apply]
  rcases y with c | c
  · simp only [coe_thickenedAtEndsHomeomorph_symm_inl, relabelAct_thickenedToFamily, Sum.map_inl,
      thickenedAtEndsHomeomorph_mk_thickenedToFamily_zero]
  · simp only [coe_thickenedAtEndsHomeomorph_symm_inr, relabelAct_thickenedToFamily, Sum.map_inr,
      thickenedAtEndsHomeomorph_mk_thickenedToFamily_one]

/-- **`thickenedAtEndsHomeomorph` commutes with the relabelled Kuranishi maps**: on each summand,
the Kuranishi map of the constant family at that end. -/
theorem kuranishi_thickenedAtEndsHomeomorph (α : S)
    (x : thickened.param (Jfam := Jfam) (β := β)
      (S.map (Function.Embedding.subtype _)) ⁻¹' {0, 1}) :
    Sum.elim (𝒦[fun _ : PUnit ↦ Jfam 0, β] S α) (𝒦[fun _ : PUnit ↦ Jfam 1, β] S α)
        (thickenedAtEndsHomeomorph Jfam g n β _ x) =
      𝒦[Jfam, β] S α x := by
  obtain ⟨y, rfl⟩ := (thickenedAtEndsHomeomorph Jfam g n β _).symm.surjective x
  rw [Homeomorph.apply_symm_apply]
  rcases y with c | c
  · rw [Sum.elim_inl, coe_thickenedAtEndsHomeomorph_symm_inl,
      relabelKuranishi_liftKuranishi_thickenedToFamily]
  · rw [Sum.elim_inr, coe_thickenedAtEndsHomeomorph_symm_inr,
      relabelKuranishi_liftKuranishi_thickenedToFamily]

/-- **`thickenedAtEndsHomeomorph` commutes with the footprint maps on the first summand**: for a
point `c` of a zero set of the constant family at `0`, the footprint map of `Jfam` at the point
of the first summand given by `c` is the point given by the footprint of `c`
(`unfoldableFootprintMap_thickenedToFamily`). -/
theorem coe_thickenedAtEndsHomeomorph_symm_inl_unfoldableFootprintMap (h : S ⊆ T)
    (c : 𝒵[fun _ : PUnit ↦ Jfam 0, β] S T) :
    ((thickenedAtEndsHomeomorph Jfam g n β _).symm (.inl (unfoldableFootprintMap h c)) :
        thickened Jfam g n β (S.map (Function.Embedding.subtype _))) =
      unfoldableFootprintMap h
        ⟨((thickenedAtEndsHomeomorph Jfam g n β _).symm (.inl c.val) : thickened Jfam g n β _),
          by rw [coe_thickenedAtEndsHomeomorph_symm_inl]
             exact (thickenedToFamily_mem_kuranishiZeroSet_relabelKuranishi_liftKuranishi_iff 0).2
               c.property⟩ := by
  rw [coe_thickenedAtEndsHomeomorph_symm_inl, ← unfoldableFootprintMap_thickenedToFamily]
  exact congrArg _ (Subtype.ext (coe_thickenedAtEndsHomeomorph_symm_inl _).symm)

/-- **`thickenedAtEndsHomeomorph` commutes with the footprint maps on the second summand**: for a
point `c` of a zero set of the constant family at `1`, the footprint map of `Jfam` at the point
of the second summand given by `c` is the point given by the footprint of `c`
(`unfoldableFootprintMap_thickenedToFamily`). -/
theorem coe_thickenedAtEndsHomeomorph_symm_inr_unfoldableFootprintMap (h : S ⊆ T)
    (c : 𝒵[fun _ : PUnit ↦ Jfam 1, β] S T) :
    ((thickenedAtEndsHomeomorph Jfam g n β _).symm (.inr (unfoldableFootprintMap h c)) :
        thickened Jfam g n β (S.map (Function.Embedding.subtype _))) =
      unfoldableFootprintMap h
        ⟨((thickenedAtEndsHomeomorph Jfam g n β _).symm (.inr c.val) : thickened Jfam g n β _),
          by rw [coe_thickenedAtEndsHomeomorph_symm_inr]
             exact (thickenedToFamily_mem_kuranishiZeroSet_relabelKuranishi_liftKuranishi_iff 1).2
               c.property⟩ := by
  rw [coe_thickenedAtEndsHomeomorph_symm_inr, ← unfoldableFootprintMap_thickenedToFamily]
  exact congrArg _ (Subtype.ext (coe_thickenedAtEndsHomeomorph_symm_inr _).symm)

end Unfoldable

end StableMap

end SymplecticGeometry

end
