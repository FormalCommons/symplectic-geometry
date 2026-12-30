/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.FibreIso

/-!
# The genus-zero chart of stable curves

For `1 ≤ r`, this file assembles the chart `SymplecticGeometry.StableCurve.genusZeroChart r` of
stable curves of genus `0` with `2` ordered and `r` auxiliary marks
(`SymplecticGeometry.CurveChart 0 2 r`). Its base is `GenusZeroBase r`, the space
`Moduli (Fin 2 ⊕ Fin r)` on the model `CurveChartModel 0 2 r`; its family is the universal curve
`genusZeroNodalCurveFamily r` with total space `Moduli (Option (Fin 2 ⊕ Fin r))`; the curve over
`b` is the stable tree of spheres `genusZeroTree b` read with auxiliary marks; its group is
`Equiv.Perm (Fin r)`, acting by relabelling the auxiliary marks; and its arrows are the arrows
`genusZeroFibreIso γ b` of stable trees. Each field comes from `GenusZeroChart/Model.lean`,
`GenusZeroChart/Fibre.lean`, `GenusZeroChart/Relabel.lean` and `GenusZeroChart/FibreIso.lean`.

The group of the chart is `Equiv.Perm (Fin r)` itself, so the equivalence
`genusZeroChartPermEquiv r` with `Equiv.Perm (Fin r)` is the identity, and the arrow of `γ`
permutes the auxiliary marks by `γ` (`genusZeroChart_fibreIso_perm`).

Every stable curve of genus `0` with these marks is isomorphic to the curve of a stable tree of
spheres (`TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve`, which uses the uniformization
of genus-zero Riemann surfaces of Tau Ceti), and that tree has the same point of
`Moduli (Fin 2 ⊕ Fin r)` as the tree chosen over it. So the classifying map of the chart is onto
the stable curves of genus `0` (`surjective_classify_genusZeroChart`); this is Remark 3.9 of
Robbin–Salamon [RobbinSalamon2006] together with uniformization.

## Main definitions

* `SymplecticGeometry.StableCurve.genusZeroChart r`: the chart of stable curves of genus `0`
  with `2` ordered and `r` auxiliary marks, over `Moduli (Fin 2 ⊕ Fin r)`.
* `SymplecticGeometry.StableCurve.genusZeroChartPermEquiv r`: its group is `Equiv.Perm (Fin r)`.

## Main results

* `SymplecticGeometry.StableCurve.genusZeroChart_fibreIso_perm`: the arrow of `γ` permutes the
  auxiliary marks by `γ`.
* `SymplecticGeometry.StableCurve.surjective_classify_genusZeroChart`: every stable curve of
  genus `0` with `2` ordered and `r` auxiliary marks is the curve over some point of the base.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Remark 3.9 and §4.
* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2016], §9.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

open CategoryTheory TauCeti TauCeti.NodalGluing

/-- With at least one auxiliary mark, there are at least three marks in all. -/
instance fact_three_le_card_fin_two_sum {r : ℕ} [hr : Fact (1 ≤ r)] :
    Fact (3 ≤ Fintype.card (Fin 2 ⊕ Fin r)) :=
  ⟨by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; have := hr.out; omega⟩

namespace StableCurve

variable (r : ℕ) [Fact (1 ≤ r)]

/-- **The genus-zero chart of stable curves.** For `1 ≤ r`, the chart of stable curves of genus
`0` with `2` ordered and `r` auxiliary marks whose base is `GenusZeroBase r`, the moduli space
`Moduli (Fin 2 ⊕ Fin r)`, with the universal curve `genusZeroNodalCurveFamily r` as family, the
stable tree `genusZeroTree b` as curve over `b`, and the group `Equiv.Perm (Fin r)` acting by
relabelling the auxiliary marks, through the arrows `genusZeroFibreIso γ b`.

The definition is exposed: the gluing condition of the chart and the atlases built from it work
with its base, family and fibres as those of the universal curve. -/
@[expose] def genusZeroChart : CurveChart 0 2 r where
  Γ := Equiv.Perm (Fin r)
  B := GenusZeroBase r
  contMDiff_smul γ := contMDiff_const_smul γ
  X := Moduli (Option (Fin 2 ⊕ Fin r))
  Y := GenusZeroSmoothLocus r
  family := genusZeroNodalCurveFamily r
  fibre b := (genusZeroTree b).toAuxiliaryMarkedCurve
  isStableDomainCurve_fibre b := (isStable_genusZeroTree b).isStableDomainCurve
  fibreHomeomorph := genusZeroFibreHomeomorph
  fibreHomeomorph_mem_nodes_iff := genusZeroFibreHomeomorph_mem_nodes_iff
  exists_normalizationLift b := (exists_genusZeroNormalizationLift b).imp fun _ hf z hz ↦
    ⟨(hf z hz).1, (genusZeroNodalCurveFamily r).isHolomorphicAt_iff.1 (hf z hz).2⟩
  markSection := genusZeroMarkSection r
  contMDiff_markSection := contMDiff_genusZeroMarkSection
  incl_markSection := incl_genusZeroMarkSection
  proj_smul := genusZeroNodalCurveFamily_proj_smul
  exists_contMDiff_smul_incl γ :=
    ⟨(γ • ·), contMDiff_const_smul γ, genusZeroNodalCurveFamily_incl_smul γ⟩
  fibreIso := genusZeroFibreIso
  smul_fibreHomeomorph := smul_genusZeroFibreHomeomorph
  nonempty_hom_fibre_iff := nonempty_genusZeroTree_hom_iff
  bijective_fibreIso := bijective_genusZeroFibreIso

/-- The curve of the genus-zero chart over `b` is the curve of the stable tree `genusZeroTree b`
with auxiliary marks. -/
theorem genusZeroChart_fibre (b : (genusZeroChart r).B) :
    (genusZeroChart r).fibre b = (genusZeroTree b).toAuxiliaryMarkedCurve :=
  (rfl)

/-- The family of the genus-zero chart is the universal curve `genusZeroNodalCurveFamily r`. -/
theorem genusZeroChart_family : (genusZeroChart r).family = genusZeroNodalCurveFamily r :=
  (rfl)

section Applied

variable {r}

/-- The projection of the genus-zero chart sends a point `w` of its total space to `proj w`, read
in `GenusZeroBase r`. -/
@[simp]
theorem genusZeroChart_proj_apply (w : (genusZeroChart r).X) :
    (genusZeroChart r).family.proj w = genusZeroBaseHomeomorph r (proj Fact.out w) := by
  rw [genusZeroChart_family]
  -- `exact`, not `rw`: `w` is a point of `(genusZeroChart r).X`, which is
  -- `Moduli (Option (Fin 2 ⊕ Fin r))` only by definition.
  exact genusZeroNodalCurveFamily_proj_apply w

/-- `genusZeroChart_proj_apply` for a point `w` written in `Moduli (Option (Fin 2 ⊕ Fin r))`.

`simp` matches the two forms only on points of their own types, and the right side of
`genusZeroChart_incl_apply` is a point of `Moduli (Option (Fin 2 ⊕ Fin r))`; with this form,
`simp` rewrites `(genusZeroChart r).family.proj ((genusZeroChart r).family.incl y)`. -/
@[simp]
theorem genusZeroChart_proj_apply' (w : Moduli (Option (Fin 2 ⊕ Fin r))) :
    (genusZeroChart r).family.proj w = genusZeroBaseHomeomorph r (proj Fact.out w) :=
  genusZeroChart_proj_apply w

/-- A point `w` of the total space of the genus-zero chart lies over `b` exactly when, as a point
of `Moduli (Option (Fin 2 ⊕ Fin r))`, it lies over `b` read in `Moduli (Fin 2 ⊕ Fin r)`. -/
theorem genusZeroChart_proj_eq_iff {w : (genusZeroChart r).X} {b : (genusZeroChart r).B} :
    (genusZeroChart r).family.proj w = b ↔
      proj Fact.out w = (genusZeroBaseHomeomorph r).symm b := by
  rw [genusZeroChart_proj_apply]
  exact (genusZeroBaseHomeomorph r).eq_symm_apply.symm

/-- The inclusion of the smooth locus of the genus-zero chart is the inclusion of
`curveSmoothLocus (Fin 2 ⊕ Fin r)`. -/
@[simp]
theorem genusZeroChart_incl_apply (y : (genusZeroChart r).Y) :
    (genusZeroChart r).family.incl y =
      ((genusZeroSmoothLocusHomeomorph r).symm y : Moduli (Option (Fin 2 ⊕ Fin r))) := by
  rw [genusZeroChart_family]
  -- `exact`, not `rw`: `y` is a point of `(genusZeroChart r).Y`, which is
  -- `GenusZeroSmoothLocus r` only by definition.
  exact genusZeroNodalCurveFamily_incl_apply y

/-- `genusZeroChart_incl_apply` for a point `y` written in `GenusZeroSmoothLocus r`, such as the
value of a section of a mark (`genusZeroChart_markSection_apply`); `simp` matches each form
only on points of its own type. -/
@[simp]
theorem genusZeroChart_incl_apply' (y : GenusZeroSmoothLocus r) :
    (genusZeroChart r).family.incl y =
      ((genusZeroSmoothLocusHomeomorph r).symm y : Moduli (Option (Fin 2 ⊕ Fin r))) :=
  genusZeroChart_incl_apply y

/-- A point of the smooth locus of the genus-zero chart lies over `b` exactly when its point of
`curveSmoothLocus (Fin 2 ⊕ Fin r)` lies over `b` read in `Moduli (Fin 2 ⊕ Fin r)`. -/
theorem genusZeroChart_proj_incl_eq_iff {y : (genusZeroChart r).Y} {b : (genusZeroChart r).B} :
    (genusZeroChart r).family.proj ((genusZeroChart r).family.incl y) = b ↔
      proj Fact.out ((genusZeroSmoothLocusHomeomorph r).symm y : Moduli (Option (Fin 2 ⊕ Fin r))) =
        (genusZeroBaseHomeomorph r).symm b := by
  simp only [genusZeroChart_incl_apply, genusZeroChart_proj_apply']
  -- `simp` cannot finish with `Homeomorph.eq_symm_apply`: `b` is a point of
  -- `(genusZeroChart r).B`, which is `GenusZeroBase r` only by definition.
  exact (genusZeroBaseHomeomorph r).eq_symm_apply.symm

end Applied

/-- The arrow of `γ` over `b` in the genus-zero chart is `genusZeroFibreIso γ b`. -/
theorem genusZeroChart_fibreIso (γ : (genusZeroChart r).Γ) (b : (genusZeroChart r).B) :
    (genusZeroChart r).fibreIso γ b = genusZeroFibreIso γ b :=
  (rfl)

/-- The homeomorphism of the genus-zero chart over `b`, from the glued curve of the tree
`genusZeroTree b` onto the fibre of the universal curve over `b`, is
`genusZeroFibreHomeomorph b`. -/
theorem genusZeroChart_fibreHomeomorph (b : (genusZeroChart r).B) :
    (genusZeroChart r).fibreHomeomorph b = genusZeroFibreHomeomorph b :=
  (rfl)

/-- The sections of the marks of the genus-zero chart are `genusZeroMarkSection r`. -/
theorem genusZeroChart_markSection : (genusZeroChart r).markSection = genusZeroMarkSection r :=
  (rfl)

/-- The section of the mark `k` of the genus-zero chart sends `b` to the value of
`markSectionSmoothLocus k` at `b` read in `Moduli (Fin 2 ⊕ Fin r)`, read back in
`GenusZeroSmoothLocus r`. -/
@[simp]
theorem genusZeroChart_markSection_apply (k : Fin 2 ⊕ Fin r) (b : (genusZeroChart r).B) :
    (genusZeroChart r).markSection k b =
      genusZeroSmoothLocusHomeomorph r
        (markSectionSmoothLocus k ((genusZeroBaseHomeomorph r).symm b)) := by
  rw [genusZeroChart_markSection]
  exact genusZeroMarkSection_apply k b

-- With these lemmas, `simp only` puts the projection of the value of a section of a mark in
-- pointwise form. The last step is `exact`: `b` is a point of `(genusZeroChart r).B`, on which
-- `simp` does not apply `Homeomorph.apply_symm_apply`.
example (k : Fin 2 ⊕ Fin r) (b : (genusZeroChart r).B) :
    (genusZeroChart r).family.proj ((genusZeroChart r).family.incl
      ((genusZeroChart r).markSection k b)) = b := by
  simp only [genusZeroChart_markSection_apply, genusZeroChart_incl_apply',
    genusZeroChart_proj_apply', Homeomorph.symm_apply_apply, coe_markSectionSmoothLocus,
    proj_markSection]
  exact (genusZeroBaseHomeomorph r).apply_symm_apply b

/-- **The group of the genus-zero chart is `Equiv.Perm (Fin r)`**, by the identity. -/
def genusZeroChartPermEquiv : (genusZeroChart r).Γ ≃* Equiv.Perm (Fin r) :=
  MulEquiv.refl _

/-- The equivalence `genusZeroChartPermEquiv r` sends each permutation to itself.

This is not a `simp` lemma. Its right side uses a term of `(genusZeroChart r).Γ` as an element
of `Equiv.Perm (Fin r)`, which `simp` does not see through, so `genusZeroChartPermEquiv r γ`
stays the simp normal form. -/
theorem genusZeroChartPermEquiv_apply (γ : (genusZeroChart r).Γ) :
    genusZeroChartPermEquiv r γ = γ :=
  (rfl)

variable {r}

/-- **The arrow of `γ` in the genus-zero chart permutes the auxiliary marks by `γ`.** -/
@[simp]
theorem genusZeroChart_fibreIso_perm (γ : (genusZeroChart r).Γ) (b : (genusZeroChart r).B) :
    ((genusZeroChart r).fibreIso γ b).perm = genusZeroChartPermEquiv r γ :=
  (congrArg AuxiliaryIso.perm (genusZeroChart_fibreIso r γ b)).trans (perm_genusZeroFibreIso γ b)

variable (r) in
/-- **The genus-zero chart reaches every stable curve of genus `0`.** Every stable curve of
genus `0` with `2` ordered and `r` auxiliary marks is isomorphic to the curve over some point of
`GenusZeroBase r`: it is isomorphic to the curve of a stable tree of spheres, and that tree has
the point of `Moduli (Fin 2 ⊕ Fin r)` of the tree over its point. -/
theorem surjective_classify_genusZeroChart : Function.Surjective (genusZeroChart r).classify := by
  intro c
  obtain ⟨C, hC, rfl⟩ := c.exists_mk_eq
  obtain ⟨T, hT, e, -⟩ := TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve hC
  set b : GenusZeroBase r := genusZeroBaseHomeomorph r (T.toModuli hT)
  obtain ⟨f, -⟩ := (TreeCurve.exists_perm_eq_iff_toModuli_eq (γ := 1) hT
    (isStable_genusZeroTree b)).2 (by
      rw [TreeCurve.toModuli_reindex_sumCongr hT, one_smul, toModuli_genusZeroTree,
        Homeomorph.symm_apply_apply])
  exact ⟨b, ((genusZeroChart r).classify_def b).trans
    (ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ (e ≫ f)).symm⟩

end StableCurve

end SymplecticGeometry

end
