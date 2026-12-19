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
(`SymplecticGeometry.localHomologyCrossAt_eq_localHomologyCross_comp_localHomologyRestriction`), so
this is Tau Ceti's
`TauCeti.localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod`. So the cross
product is the ordered product or its negative, according to the parity of `(m + 1) * (n + 1)`
(`TauCeti.LocalOrientation.cross_eq_ite`), and its reversal under a change of orientation of a
factor, its naturality under continuous linear equivalences and its associativity follow from
Tau Ceti's lemmas for the ordered product, `TauCeti.LocalOrientation.prod_neg_left`,
`TauCeti.LocalOrientation.prod_neg_right`, `TauCeti.LocalOrientation.prod_map_complZeroPairIso`
and `TauCeti.LocalOrientation.map_prodAssoc_prod`; for associativity the signs on the two sides,
`(-1) ^ (m'n' + (m' + n')p')` and `(-1) ^ (n'p' + m'(n' + p'))`, agree.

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
* `TauCeti.LocalOrientation.cross_neg_left`, `TauCeti.LocalOrientation.cross_neg_right`: the
  cross product reverses when either factor reverses.
* `TauCeti.LocalOrientation.cross_map_complZeroPairIso`: naturality under continuous linear
  equivalences.
* `TauCeti.LocalOrientation.map_prodAssoc_cross`: associativity, stated as Tau Ceti's
  `TauCeti.LocalOrientation.map_prodAssoc_prod` is for the ordered product.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Sections 3.2 and 3.3 (cross
  products and local orientations) and Section 3.B (the relative cross product).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Sections 9 and 10.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set Module

namespace TauCeti

namespace LocalOrientation

variable {E F E' F' G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m n p d : ℕ}

open SymplecticGeometry in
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
  exact localHomologyCrossAt_eq_localHomologyCross_comp_localHomologyRestriction_apply
      (0 : E) (0 : F) (m + 1) (n + 1) (z.val ⊗ₜ z'.val)


/-- The cross product of local orientations is their ordered product when
`(m + 1) * (n + 1)` is even, and its negative when it is odd. -/
theorem cross_eq_ite (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1)
    (hd : m + 1 + (n + 1) = d + 1) (z : LocalOrientation E 0 (m + 1))
    (z' : LocalOrientation F 0 (n + 1)) :
    cross hE hF hd z z' =
      if Even ((m + 1) * (n + 1)) then prod hE hF hd z z' else -prod hE hF hd z z' := by
  split_ifs with h
  · exact Subtype.ext (by rw [coe_cross_eq_neg_one_pow_smul, h.neg_one_pow, one_zsmul])
  · exact Subtype.ext (by
      rw [coe_cross_eq_neg_one_pow_smul, (Nat.not_even_iff_odd.1 h).neg_one_pow, neg_one_zsmul,
        coe_neg])

/-- Reversing the first factor reverses the cross product. -/
@[simp]
theorem cross_neg_left (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1)
    (hd : m + 1 + (n + 1) = d + 1) (z : LocalOrientation E 0 (m + 1))
    (z' : LocalOrientation F 0 (n + 1)) : cross hE hF hd (-z) z' = -cross hE hF hd z z' := by
  simp only [cross_eq_ite, prod_neg_left]
  split_ifs <;> rfl

/-- Reversing the second factor reverses the cross product. -/
@[simp]
theorem cross_neg_right (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1)
    (hd : m + 1 + (n + 1) = d + 1) (z : LocalOrientation E 0 (m + 1))
    (z' : LocalOrientation F 0 (n + 1)) : cross hE hF hd z (-z') = -cross hE hF hd z z' := by
  simp only [cross_eq_ite, prod_neg_right]
  split_ifs <;> rfl

/-- **Naturality of the cross product.** Transporting the factors along continuous linear
equivalences `f` and `g` transports the cross product along `f × g`. -/
theorem cross_map_complZeroPairIso (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1)
    (hE' : finrank ℝ E' = m + 1) (hF' : finrank ℝ F' = n + 1) (hd : m + 1 + (n + 1) = d + 1)
    (f : E ≃L[ℝ] E') (g : F ≃L[ℝ] F') (z : LocalOrientation E 0 (m + 1))
    (z' : LocalOrientation F 0 (n + 1)) :
    cross hE' hF' hd (z.map f.complZeroPairIso) (z'.map g.complZeroPairIso) =
      (cross hE hF hd z z').map (f.prodCongr g).complZeroPairIso := by
  simp only [cross_eq_ite, prod_map_complZeroPairIso hE hF hE' hF' hd]
  split_ifs
  · rfl
  · rw [map_neg]

/-- **Associativity of the cross product of local orientations.** Transport along
`(E × F) × G ≃ E × (F × G)` carries `(z × z') × z''` to `z × (z' × z'')`. -/
theorem map_prodAssoc_cross {e f : ℕ} (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1)
    (hG : finrank ℝ G = p + 1) (he : m + 1 + (n + 1) = e + 1) (hf : n + 1 + (p + 1) = f + 1)
    (hd : e + 1 + (p + 1) = d + 1) (he' : m + 1 + (f + 1) = d + 1)
    (z : LocalOrientation E 0 (m + 1)) (z' : LocalOrientation F 0 (n + 1))
    (z'' : LocalOrientation G 0 (p + 1)) :
    (cross (finrank_prod_eq_succ hE hF he) hG hd (cross hE hF he z z') z'').map
        (ContinuousLinearEquiv.prodAssoc ℝ E F G).complZeroPairIso =
      cross hE (finrank_prod_eq_succ hF hG hf) he' z (cross hF hG hf z' z'') := by
  have hassoc := map_prodAssoc_prod hE hF hG he hf hd he' z z' z''
  -- The two sides carry the signs `(-1) ^ (m'n' + (m' + n')p')` and `(-1) ^ (n'p' + m'(n' + p'))`
  -- for `m' = m + 1`, `n' = n + 1` and `p' = p + 1`, which agree.
  obtain rfl : e = m + 1 + n := by omega
  obtain rfl : f = n + 1 + p := by omega
  simp only [cross_eq_ite]
  split_ifs <;> simp_all [Nat.even_mul, Nat.even_add, ← Nat.not_even_iff_odd]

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
