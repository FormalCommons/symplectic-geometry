/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.OrbitCycle

/-!
# The cycle of a fibre circle in the cone of the Borel projection

For a circle pair `P` with pair $(Y, Y')$, a point $v$ of $E(Y) = Y \times ES^1$ and an element
`w` of the orientation module of the model circle `SymplecticGeometry.PLCell.circle`, this file
builds a cycle of the cone `(circleChains R).obj P` in cochain degree $-1$, where the cone is
$C_1(E(Y), E(Y')) \oplus C_2(B(Y), B(Y'))$:

* its first component is $-a_v$, where $a_v$ (`circleChains.orbitChain R (total.obj P) v w`) is
  the singular cycle of the orbit of $v$ (`SymplecticGeometry.orbitCycle`), the fundamental chain
  of the model circle with orientation `w` pushed forward along $u \mapsto u \cdot v$, read in the
  relative chains in cochain degree $0$ through the quotient map `circleChains.chainsFunctorπ`;
* its second component is $b$ (`circleChains.fibrePointChain R P v w`), the pushforward along the
  constant map at $\pi(v)$ of the `2`-chain `SymplecticGeometry.orbitCyclePointChain` of a
  one-point space, read in the relative chains in cochain degree $-1$. That `2`-chain is given by a
  formula, as the multiple of the constant `2`-simplex whose boundary is the image of the orbit
  cycle in the point.

This is `circleChains.fibreCycle R P v w`, written with `circleChains.inl` and `circleChains.inr`
(`circleChains.fibreCycle_fst`, `circleChains.fibreCycle_snd`). With Mathlib's signs, the
differential of the cone `CochainComplex.mappingCone` is $(a, b) \mapsto (-da, \pi_* a + db)$
(`CochainComplex.mappingCone.inl_v_d`, `CochainComplex.mappingCone.inr_f_d`). Since $a_v$ is a
cycle (`circleChains.d_orbitChain`) and $db = \pi_* a_v$, because $\pi$ is constant on the orbit
of $v$ (`circleChains.d_fibrePointChain`), the element $(-a_v, b)$ is a cycle
(`circleChains.d_fibreCycle`). All three chains are additive in `w`, so `-w` gives their negatives
(`map_neg`), and they are natural in equivariant maps of circle pairs
(`circleChains.chainsFunctor_map_orbitChain`, `circleChains.chainsFunctor_map_fibrePointChain`,
`circleChains.circleChains_map_fibreCycle`). Nothing here needs the subspace $Y'$ to be empty.

## Main definitions

* `SymplecticGeometry.circleChains.orbitChain R Q v`: the orbit cycle of a point `v` of a circle
  pair `Q`, in the relative chains of `forget.obj Q` in cochain degree $0$.
* `SymplecticGeometry.circleChains.fibrePointChain R P v`: the chain $b$.
* `SymplecticGeometry.circleChains.fibreCycle R P v`: the cycle $(-a_v, b)$ of the cone.

## Main results

* `SymplecticGeometry.circleChains.d_fibreCycle`: it is a cycle.
* `SymplecticGeometry.circleChains.circleChains_map_fibreCycle`: its naturality.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (singular and
  relative chains).
-/

public section

noncomputable section

universe u

namespace SymplecticGeometry.circleChains

open CategoryTheory TauCeti HomologicalComplex CirclePair circleBorel PLCell
open scoped CategoryTheory.Prod

variable (R : Type u) [Ring R]

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

section OrbitChain

variable (Q : CirclePair.{u})

/-- The **orbit cycle in relative chains**: for a point `v` of the ambient space of a circle pair
`Q`, the singular `1`-cycle `orbitCycle _ R v w` of the orbit of `v`, the fundamental chain of
the model circle with orientation `w` pushed forward along $u \mapsto u \cdot v$, sent to the
relative chains of `forget.obj Q` by the quotient map `chainsFunctorπ`, in cochain degree `0`. It
is additive in `w`, so `-w` gives its negative (`map_neg`). -/
def orbitChain (v : (forget.obj Q).fst) :
    circle.orientation ⊤ →+
      ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, forget.obj Q)).X 0 :=
  ((chainsFunctorπ R 1 (forget.obj Q)).f 0).hom.toAddMonoidHom.comp <|
    (((singularChains R).obj (forget.obj Q).fst).extendXIso (ComplexShape.embeddingUpIntLE 1)
      (i := 1) (i' := 0) rfl).inv.hom.toAddMonoidHom.comp (orbitCycle (forget.obj Q).fst R v)

variable {R Q}

lemma orbitChain_apply (v : (forget.obj Q).fst) (w : circle.orientation ⊤) :
    orbitChain R Q v w = (chainsFunctorπ R 1 (forget.obj Q)).f 0
      ((((singularChains R).obj (forget.obj Q).fst).extendXIso (ComplexShape.embeddingUpIntLE 1)
        (i := 1) (i' := 0) rfl).inv (orbitCycle (forget.obj Q).fst R v w)) :=
  (rfl)

/-- The orbit chain `orbitChain R Q v w` is a cycle. -/
theorem d_orbitChain (v : (forget.obj Q).fst) (w : circle.orientation ⊤) :
    ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, forget.obj Q)).d 0 1
      (orbitChain R Q v w) = 0 := by
  rw [orbitChain_apply, ← ModuleCat.comp_apply, Hom.comm, ModuleCat.comp_apply,
    extend_d_eq _ _ (i' := 0) (j' := 1) (i := 1) (j := 0) rfl rfl, ModuleCat.comp_apply,
    ModuleCat.comp_apply, Iso.inv_hom_id_apply, singularChains_d_orbitCycle, map_zero, map_zero]

/-- **Naturality of the orbit chain**: a morphism of circle pairs `f : Q ⟶ Q'` sends the orbit
chain of `v` to that of `f v`. -/
theorem chainsFunctor_map_orbitChain {Q' : CirclePair.{u}} (f : Q ⟶ Q')
    (v : (forget.obj Q).fst) (w : circle.orientation ⊤) :
    ((chainsFunctor (ModuleCat.{u} R) 1).map (𝟙 (ModuleCat.of R R) ×ₘ forget.map f)).f 0
        (orbitChain R Q v w) =
      orbitChain R Q' (TopPair.Hom.fst (forget.map f) v) w := by
  rw [orbitChain_apply, orbitChain_apply, ← ModuleCat.comp_apply, ← comp_f,
    chainsFunctorπ_naturality, comp_f, ModuleCat.comp_apply, extendMap_f _ _ (i' := 0) (i := 1) rfl]
  simp only [Iso.inv_hom_id_apply, ModuleCat.comp_apply]
  exact congrArg _ (congrArg _ (singularChains_map_orbitCycle _
    (fun g y ↦ by rw [smul_def, smul_def]; exact forget_map_act_apply f g y) v w))

end OrbitChain

variable (P : CirclePair.{u}) (v : (forget.obj (total.obj P)).fst)

/-- **The `2`-chain over a fibre circle**: for a point `v` of $E(Y)$, the pushforward along the
constant map at $\pi(v)$, from a one-point space to $B(Y)$, of the `2`-chain
`orbitCyclePointChain R _ w` of the point, sent to the relative chains of the Borel pair
`base.obj P` by the quotient map `chainsFunctorπ`, in cochain degree `-1`. Its differential is the
image under $\pi$ of the orbit chain of `v` (`d_fibrePointChain`). It is additive in `w`. -/
def fibrePointChain :
    circle.orientation ⊤ →+
      ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P)).X (-1) :=
  ((chainsFunctorπ R 1 (base.obj P)).f (-1)).hom.toAddMonoidHom.comp <|
    (((singularChains R).obj (base.obj P).fst).extendXIso (ComplexShape.embeddingUpIntLE 1)
      (i := 2) (i' := -1) rfl).inv.hom.toAddMonoidHom.comp <|
    (((singularChains R).map (TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
        (TopPair.Hom.fst (circleBorel.app P) v)))).f 2).hom.toAddMonoidHom.comp
      (orbitCyclePointChain R (TopCat.of PUnit.{u + 1}))

/-- **The cycle of a fibre circle** in the cone `(circleChains R).obj P`, in cochain degree `-1`:
the element $(-a_v, b)$ of $C_1(E(Y), E(Y')) \oplus C_2(B(Y), B(Y'))$, with first component the
negative of the orbit chain $a_v$ = `orbitChain R (total.obj P) v w` (`fibreCycle_fst`) and second
component $b$ = `fibrePointChain R P v w` (`fibreCycle_snd`). It is a cycle (`d_fibreCycle`), and
additive in `w`, so `-w` gives its negative (`map_neg`). -/
def fibreCycle : circle.orientation ⊤ →+ ((circleChains R).obj P).X (-1) :=
  ((inl R P).v 0 (-1) (by norm_num)).hom.toAddMonoidHom.comp (-orbitChain R (total.obj P) v) +
    ((inr R P).f (-1)).hom.toAddMonoidHom.comp (fibrePointChain R P v)

variable {R P}

lemma fibrePointChain_apply (w : circle.orientation ⊤) :
    fibrePointChain R P v w = (chainsFunctorπ R 1 (base.obj P)).f (-1)
      ((((singularChains R).obj (base.obj P).fst).extendXIso (ComplexShape.embeddingUpIntLE 1)
        (i := 2) (i' := -1) rfl).inv (((singularChains R).map
          (TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
            (TopPair.Hom.fst (circleBorel.app P) v)))).f 2
          (orbitCyclePointChain R (TopCat.of PUnit.{u + 1}) w))) :=
  (rfl)

lemma fibreCycle_apply (w : circle.orientation ⊤) :
    fibreCycle R P v w = (inl R P).v 0 (-1) (by norm_num) (-orbitChain R (total.obj P) v w) +
      (inr R P).f (-1) (fibrePointChain R P v w) :=
  (rfl)

/-- The differential of the chain `fibrePointChain R P v w` over a fibre circle is the image under
the Borel projection $\pi_*$ of the orbit chain of `v`, since $\pi$ is constant on the orbit of
`v`. -/
theorem d_fibrePointChain (w : circle.orientation ⊤) :
    ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P)).d (-1) 0
        (fibrePointChain R P v w) =
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)).f 0
        (orbitChain R (total.obj P) v w) := by
  let c : (forget.obj (total.obj P)).fst ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  have hconst : circleOrbitMap v ≫ c ≫ TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
        (TopPair.Hom.fst (circleBorel.app P) v)) =
      circleOrbitMap v ≫ TopPair.Hom.fst (circleBorel.app P) := by
    ext u
    simp only [TopCat.comp_app, circleOrbitMap_apply, TopCat.hom_ofHom, ContinuousMap.const_apply]
    rw [app_fst_apply, app_fst_apply, smul_def, ← quotientMap_smul P (AddCircle.toCircle u.down) v]
    exact congrArg _
      ((total_act_fst_apply _ v).trans (totalSpace.ext (smul_fst P _ v).symm rfl)).symm
  have key : ((singularChains R).map (TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
        (TopPair.Hom.fst (circleBorel.app P) v)))).f 1
        (((singularChains R).map c).f 1 (orbitCycle (forget.obj (total.obj P)).fst R v w)) =
      ((singularChains R).map (TopPair.Hom.fst (circleBorel.app P))).f 1
        (orbitCycle (forget.obj (total.obj P)).fst R v w) := by
    simp only [orbitCycle_apply, ← ModuleCat.comp_apply, ← comp_f, ← Functor.map_comp,
      Category.assoc, hconst]
  rw [fibrePointChain_apply, ← ModuleCat.comp_apply, Hom.comm]
  simp only [extend_d_eq _ (ComplexShape.embeddingUpIntLE 1) (i' := -1) (j' := 0) (i := 2) (j := 1)
    rfl rfl, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  have h := ConcreteCategory.congr_hom
    (congr_hom (chainsFunctorπ_naturality (R := R) 1 (Q := forget.obj (total.obj P))
      (Q' := base.obj P) (circleBorel.app P)) 0)
    ((((singularChains R).obj (forget.obj (total.obj P)).fst).extendXIso
      (ComplexShape.embeddingUpIntLE 1) (i := 1) (i' := 0) rfl).inv
        (orbitCycle (forget.obj (total.obj P)).fst R v w))
  rw [comp_f, comp_f, extendMap_f _ _ (i' := 0) (i := 1) rfl] at h
  simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply] at h
  rw [← ModuleCat.comp_apply (((singularChains R).map _).f 2), Hom.comm, ModuleCat.comp_apply,
    singularChains_d_orbitCyclePointChain c v w, key, orbitChain_apply, borelChainMap_app]
  -- `h` writes the source of `circleBorel.app P` as `(total ⋙ forget).obj P` and the map of
  -- `borelChainMap` unfolded (`borelChainMap_app`); both agree with the goal by definition.
  exact h.symm

/-- The first component of the cycle `fibreCycle R P v w` of a fibre circle, in the chains of
$E(Y)$, is the negative of the orbit chain of `v`. -/
theorem fibreCycle_fst (w : circle.orientation ⊤) :
    (CochainComplex.mappingCone.fst ((borelChainMap (ModuleCat.{u} R)).app
      (ModuleCat.of R R, P))).val.v (-1) 0 (by norm_num) (fibreCycle R P v w) =
      -orbitChain R (total.obj P) v w := by
  have h₁ := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inl_v_fst_v
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) 0 (-1) (by norm_num))
    (-orbitChain R (total.obj P) v w)
  have h₂ := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inr_f_fst_v
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) (-1) 0 (by norm_num))
    (fibrePointChain R P v w)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    at h₁ h₂
  rw [fibreCycle_apply, inl_v, inr_def]
  -- `h₁` and `h₂` are typed by the mapping cone and `map_add` by `(circleChains R).obj P`, which
  -- is that cone by definition (`circleChains_obj`, `bifunctor_obj`).
  exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero _))

/-- The second component of the cycle `fibreCycle R P v w` of a fibre circle, in the chains of
$B(Y)$, is the chain `fibrePointChain R P v w`. -/
theorem fibreCycle_snd (w : circle.orientation ⊤) :
    (CochainComplex.mappingCone.snd ((borelChainMap (ModuleCat.{u} R)).app
      (ModuleCat.of R R, P))).v (-1) (-1) (add_zero _) (fibreCycle R P v w) =
      fibrePointChain R P v w := by
  have h₁ := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inl_v_snd_v
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) 0 (-1) (by norm_num))
    (-orbitChain R (total.obj P) v w)
  have h₂ := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inr_f_snd_v
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) (-1))
    (fibrePointChain R P v w)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    at h₁ h₂
  rw [fibreCycle_apply, inl_v, inr_def]
  -- `h₁` and `h₂` are typed by the mapping cone and `map_add` by `(circleChains R).obj P`, which
  -- is that cone by definition (`circleChains_obj`, `bifunctor_obj`).
  exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (zero_add _))

/-- **The cycle of a fibre circle is a cycle** of the cone `(circleChains R).obj P`, under
Mathlib's signs for the differential of `CochainComplex.mappingCone`. -/
theorem d_fibreCycle (w : circle.orientation ⊤) :
    ((circleChains R).obj P).d (-1) 0 (fibreCycle R P v w) = 0 := by
  have h₁ := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inl_v_d
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) 0 (-1) 1 (by norm_num)
      (by norm_num)) (orbitChain R (total.obj P) v w)
  have h₂ := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inr_f_d
    ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) (-1) 0)
    (fibrePointChain R P v w)
  -- The two complexes of the cone, as `inl_v_d` and `inr_f_d` write them.
  have ha : (((𝟭 _).prod (total ⋙ forget) ⋙ chainsFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R, P)).d 0 1 (orbitChain R (total.obj P) v w) = 0 := d_orbitChain v w
  have hb : (((𝟭 _).prod base ⋙ chainsFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R, P)).d (-1) 0 (fibrePointChain R P v w) =
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)).f 0
        (orbitChain R (total.obj P) v w) := d_fibrePointChain v w
  simp only [ModuleCat.comp_apply, ModuleCat.hom_sub, LinearMap.sub_apply, ha, hb, map_zero,
    sub_zero] at h₁ h₂
  rw [fibreCycle_apply, inl_v, inr_def, map_neg]
  -- `h₁` and `h₂` are typed by the mapping cone and `map_add` by `(circleChains R).obj P`, which
  -- is that cone by definition (`circleChains_obj`, `bifunctor_obj`).
  exact (map_add _ _ _).trans
    ((congrArg₂ (· + ·) ((map_neg _ _).trans (congrArg Neg.neg h₁)) h₂).trans
      (neg_add_cancel _))

/-- **Naturality of the chain over a fibre circle**: a morphism of circle pairs `f : P ⟶ Q` sends
`fibrePointChain R P v w` to the chain of the image of `v` in $E$ of `Q`. -/
theorem chainsFunctor_map_fibrePointChain {Q : CirclePair.{u}} (f : P ⟶ Q)
    (w : circle.orientation ⊤) :
    ((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ base.map f)).f (-1) (fibrePointChain R P v w) =
      fibrePointChain R Q (TopPair.Hom.fst (forget.map (total.map f)) v) w := by
  have hc : TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
        (TopPair.Hom.fst (circleBorel.app P) v)) ≫ TopPair.Hom.fst (base.map f) =
      TopCat.ofHom (ContinuousMap.const (TopCat.of PUnit.{u + 1})
        (TopPair.Hom.fst (circleBorel.app Q) (TopPair.Hom.fst (forget.map (total.map f)) v))) := by
    ext
    exact ConcreteCategory.congr_hom (congrArg TopPair.Hom.fst (circleBorel.naturality f)).symm v
  rw [fibrePointChain_apply, fibrePointChain_apply, ← ModuleCat.comp_apply, ← comp_f,
    chainsFunctorπ_naturality, comp_f, ModuleCat.comp_apply,
    extendMap_f _ _ (i' := -1) (i := 2) rfl]
  simp only [Iso.inv_hom_id_apply, ModuleCat.comp_apply]
  rw [← ModuleCat.comp_apply (((singularChains R).map _).f 2) (((singularChains R).map _).f 2),
    ← comp_f, ← Functor.map_comp, hc]

/-- **Naturality of the cycle of a fibre circle**: a morphism of circle pairs `f : P ⟶ Q` sends
`fibreCycle R P v w` to the cycle of the image of `v` in $E$ of `Q`. -/
theorem circleChains_map_fibreCycle {Q : CirclePair.{u}} (f : P ⟶ Q)
    (w : circle.orientation ⊤) :
    ((circleChains R).map f).f (-1) (fibreCycle R P v w) =
      fibreCycle R Q (TopPair.Hom.fst (forget.map (total.map f)) v) w := by
  have comm := ((borelChainMap (ModuleCat.{u} R)).naturality (𝟙 (ModuleCat.of R R) ×ₘ f)).symm
  have h₁ := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inl_v_map_f _ _ _ _ comm 0 (-1)
    (by norm_num)) (-orbitChain R (total.obj P) v w)
  have h₂ := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inr_f_map_f _ _ _ _ comm (-1))
    (fibrePointChain R P v w)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h₁
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h₂
  -- `h₁` and `h₂` are typed by the mapping cone and `map_add` by `(circleChains R).obj P`, which
  -- is that cone by definition (`circleChains_obj`, `bifunctor_obj`).
  rw [fibreCycle_apply, fibreCycle_apply, inl_v, inr_def, inl_v, inr_def, circleChains_map,
    bifunctor_map]
  refine (map_add _ _ _).trans (congrArg₂ (· + ·) (h₁.trans ?_) (h₂.trans ?_))
  · rw [map_neg]
    exact congrArg _ (congrArg Neg.neg (chainsFunctor_map_orbitChain (R := R) (total.map f) v w))
  · exact congrArg _ (chainsFunctor_map_fibrePointChain v f w)

end SymplecticGeometry.circleChains

end
