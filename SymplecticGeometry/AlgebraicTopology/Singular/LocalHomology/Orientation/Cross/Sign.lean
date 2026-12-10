/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Cross

/-!
# The sign of the cross product of local orientations

For real normed spaces `E` and `F` of dimensions `m + 1` and `n + 1`, the cross product of local
orientations at the origin (`TauCeti.LocalOrientation.cross`, in `Orientation/Cross/Basic.lean`)
is `(-1) ^ ((m + 1) * (n + 1))` times Tau Ceti's ordered product `TauCeti.LocalOrientation.prod`
(`TauCeti.LocalOrientation.coe_cross_eq_neg_one_pow_smul`). The cross product is Tau Ceti's local
cross product restricted to the origin
(`SymplecticGeometry.localHomologyCross_eq_localHomologyCross_comp_localHomologyRestriction`), so
this is Tau Ceti's
`TauCeti.localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod`.

The sign is that of Tau Ceti's exchange `E × F ≃ F × E` on ordered products
(`TauCeti.LocalOrientation.coe_map_prodComm_prod`), so the cross product `z × z'` is the ordered
product `z' × z` transported along `F × E ≃ E × F`
(`TauCeti.LocalOrientation.cross_eq_map_prodComm_prod`); for the local orientations selected by
orientations `ω` and `ω'`, it is the one selected by `ω'.prod ω`, carried along the exchange
(`TauCeti.LocalOrientation.cross_localOrientation_eq_map_prodComm`).

## Main results

* `TauCeti.LocalOrientation.coe_cross_eq_neg_one_pow_smul`,
  `TauCeti.LocalOrientation.coe_cross_localOrientation_eq_neg_one_pow_smul`: the cross product of
  local orientations, and of those selected by orientations `ω` and `ω'`, is
  `(-1) ^ ((m + 1) * (n + 1))` times the ordered product, and the local orientation selected by
  `ω.prod ω'`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Sections 3.2 and 3.3 (cross products and local orientations) and Section 3.B (the relative cross
  product).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Sections 9 and 10.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set Module

namespace TauCeti

namespace LocalOrientation

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m n d : ℕ}

/-- **The cross product of local orientations, with its sign.** For local orientations `z` of `E`
and `z'` of `F` at the origin, of dimensions `m + 1` and `n + 1`, the cross product `z × z'` is
`(-1) ^ ((m + 1) * (n + 1))` times the ordered product `TauCeti.LocalOrientation.prod`, as local
homology classes. -/
theorem coe_cross_eq_neg_one_pow_smul (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1)
    (hd : m + 1 + (n + 1) = d + 1) (z : LocalOrientation E 0 (m + 1))
    (z' : LocalOrientation F 0 (n + 1)) :
    (cross hE hF hd z z').val = (-1 : ℤ) ^ ((m + 1) * (n + 1)) • (prod hE hF hd z z').val := by
  obtain rfl : d = m + 1 + n := by omega
  rw [coe_cross]
  -- With `d + 1 = m + 1 + (n + 1)` by definition, both sides are Tau Ceti's statement.
  refine Eq.trans ?_
    (localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod hE hF z z')
  exact
    SymplecticGeometry.localHomologyCross_eq_localHomologyCross_comp_localHomologyRestriction_apply
      (0 : E) (0 : F) (m + 1) (n + 1) (z.val ⊗ₜ z'.val)

/-- **The cross product of the local orientations selected by two orientations.** For
orientations `ω` of `E` and `ω'` of `F`, of dimensions `m + 1` and `n + 1`, the cross product of
the local orientations they select is `(-1) ^ ((m + 1) * (n + 1))` times the local orientation
selected by the product orientation `ω.prod ω'`, reindexed by `Fin (m + 1 + (n + 1)) ≃ Fin (d + 1)`.
-/
theorem coe_cross_localOrientation_eq_neg_one_pow_smul (hE : finrank ℝ E = m + 1)
    (hF : finrank ℝ F = n + 1) (hd : m + 1 + (n + 1) = d + 1) (ω : Orientation ℝ E (Fin (m + 1)))
    (ω' : Orientation ℝ F (Fin (n + 1))) :
    (cross hE hF hd (ω.localOrientation hE) (ω'.localOrientation hF)).val =
      haveI := FiniteDimensional.of_finrank_eq_succ hE
      haveI := FiniteDimensional.of_finrank_eq_succ hF
      (-1 : ℤ) ^ ((m + 1) * (n + 1)) • ((Orientation.reindex ℝ (E × F) (finCongr hd)
        (ω.prod ω' hE hF)).localOrientation (finrank_prod_eq_succ hE hF hd)).val := by
  rw [coe_cross_eq_neg_one_pow_smul, prod_localOrientation]

/-- The cross product `z × z'` is the ordered product `z' × z`, the factor `F` first, transported
along the exchange `F × E ≃ E × F`. -/
theorem cross_eq_map_prodComm_prod (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1)
    (hd : m + 1 + (n + 1) = d + 1) (hd' : n + 1 + (m + 1) = d + 1)
    (z : LocalOrientation E 0 (m + 1)) (z' : LocalOrientation F 0 (n + 1)) :
    cross hE hF hd z z' =
      (prod hF hE hd' z' z).map (ContinuousLinearEquiv.prodComm ℝ F E).complZeroPairIso :=
  Subtype.ext (by rw [coe_map_prodComm_prod hF hE hd' hd, coe_cross_eq_neg_one_pow_smul, mul_comm])

/-- For orientations `ω` of `E` and `ω'` of `F`, of dimensions `m + 1` and `n + 1`, the cross
product of the local orientations they select, `E` first, is the local orientation of `E × F`
selected by the product orientation `ω'.prod ω` of `F × E`, reindexed by
`Fin (n + 1 + (m + 1)) ≃ Fin (d + 1)` and carried to `E × F` by the exchange of factors. -/
theorem cross_localOrientation_eq_map_prodComm (hE : finrank ℝ E = m + 1)
    (hF : finrank ℝ F = n + 1) (hd : m + 1 + (n + 1) = d + 1) (hd' : n + 1 + (m + 1) = d + 1)
    (ω : Orientation ℝ E (Fin (m + 1))) (ω' : Orientation ℝ F (Fin (n + 1))) :
    cross hE hF hd (ω.localOrientation hE) (ω'.localOrientation hF) =
      haveI := FiniteDimensional.of_finrank_eq_succ hE
      haveI := FiniteDimensional.of_finrank_eq_succ hF
      ((Orientation.reindex ℝ (F × E) (finCongr hd') (ω'.prod ω hF hE)).map (Fin (d + 1))
        (ContinuousLinearEquiv.prodComm ℝ F E).toLinearEquiv).localOrientation
          (finrank_prod_eq_succ hE hF hd) := by
  rw [Orientation.localOrientation_map _ _ (finrank_prod_eq_succ hF hE hd'),
    ← prod_localOrientation, cross_eq_map_prodComm_prod hE hF hd hd']

end LocalOrientation

end TauCeti
