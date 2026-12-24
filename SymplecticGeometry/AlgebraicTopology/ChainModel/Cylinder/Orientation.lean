/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic

/-!
# The orientation modules of the strata `s × Δ¹` of the cylinder

Let `X` be a cell and `s` a stratum of `X`. The subcomplex of the stratum
`CylinderIdx.interval s` of the cylinder `X.cylinder` is the staircase product of the subcomplex
of `s` with the full complex `⊤` on `Fin 2`
(`SymplecticGeometry.PLCell.cylinder_subcomplex_interval`), and its dimension is `X.dim s + 1`.
So, as for products of cells (`SymplecticGeometry.PLCell.orientationProd`), its orientation module
is the tensor product of the orientation module of `s` with the module of integral relative top
cycles of `⊤` on `Fin 2`. The latter is free on the edge `[0, 1]` with coefficient `1`; fixing
this generator, the same for every `X` and `s`, identifies the orientation module of `s` with
that of `interval s` (`SymplecticGeometry.PLCell.orientationCylinderInterval`): an orientation
`z` of `s` goes to the Eilenberg–Zilber shuffle product of `z` with `[0, 1]`, the interval factor
second.

The incidence signs of the cylinder are read off the value of this isomorphism as a function on
finite sets of vertices (`SymplecticGeometry.PLCell.toFinsetFinsupp_orientationCylinderInterval`).

## Main definitions

* `PreAbstractSimplicialComplex.topCell`: the top cell, on all vertices, of the full complex `⊤`
  on a finite linearly ordered type.
* `PreAbstractSimplicialComplex.relativeTopCyclesTopEquiv`: the relative top cycles of that full
  complex as `ℤ`, with `1` going to the top cell.
* `PreAbstractSimplicialComplex.relativeTopCyclesCongrDegree`: the relative top cycles in two
  equal degrees, identified.
* `SymplecticGeometry.PLCell.orientationCylinderInterval`: the orientation module of `s` as that
  of `interval s` in the cylinder.

## Main results

* `PreAbstractSimplicialComplex.isPseudomanifold_top`,
  `PreAbstractSimplicialComplex.span_single_topCell_eq_relativeTopCycles`: the full complex on
  `k + 1` vertices is a pseudomanifold of dimension `k`, whose relative top cycles are spanned by
  its top cell, with coefficient `1`.
* `SymplecticGeometry.PLCell.orientationCylinderInterval_apply`: the isomorphism on an
  orientation `z`, as the image of `z ⊗ [0, 1]` under
  `PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv`.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_orientationCylinderInterval`: as a function on finite
  sets of vertices, the image of `z` is the signed staircase product of the function of `z` with
  the single function at `univ : Finset (Fin 2)` of value `1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1 and the
  proof of Lemma 8.7.7
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open TauCeti AbstractSimplicialComplex TensorProduct

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {k : ℕ}

/-- The full complex on a finite type with `k + 1` elements is a pseudomanifold of dimension
`k`: it is the simplex on all vertices. -/
theorem isPseudomanifold_top (h : Fintype.card ι = k + 1) :
    (⊤ : PreAbstractSimplicialComplex ι).IsPseudomanifold k :=
  simplex_univ (ι := ι) ▸ isPseudomanifold_simplex (by rwa [Finset.card_univ])

/-- The `k`-cell on all vertices of the full complex on a finite type with `k + 1` elements. -/
def topCell (h : Fintype.card ι = k + 1) :
    RealizationCell (addSingletons ι (⊤ : PreAbstractSimplicialComplex ι)) k :=
  addSingletonsCell (σ := Finset.univ)
    (simplex_univ (ι := ι) ▸
      self_mem_simplex.mpr (Finset.card_pos.mp (by rw [Finset.card_univ]; omega)))
    (by rwa [Finset.card_univ])

omit [LinearOrder ι] in
@[simp]
theorem topCell_val_val (h : Fintype.card ι = k + 1) : (topCell h).val.val = Finset.univ :=
  addSingletonsCell_val_val _ _

/-- The integral relative top cycles of the full complex on a finite type with `k + 1` elements
are spanned by its cell on all vertices, with coefficient `1`. -/
theorem span_single_topCell_eq_relativeTopCycles (h : Fintype.card ι = k + 1) :
    Submodule.span ℤ {Finsupp.single (topCell h) 1} =
      (⊤ : PreAbstractSimplicialComplex ι).relativeTopCycles ℤ k := by
  have hc : (Finset.univ : Finset ι).card = k + 1 := by rwa [Finset.card_univ]
  -- `⊤` is `simplex univ` only up to `simplex_univ`, which a rewrite cannot use here since the
  -- type of the chains depends on the complex; so prove the claim for every complex equal to
  -- `simplex univ`.
  have key : ∀ (L : PreAbstractSimplicialComplex ι) (_ : simplex Finset.univ = L)
      (hm : Finset.univ ∈ L),
      Submodule.span ℤ {Finsupp.single (addSingletonsCell hm hc) 1} =
        L.relativeTopCycles ℤ k := by
    rintro L rfl hm
    rw [eq_simplexTopCell (σ := addSingletonsCell hm hc) hc (by rwa [addSingletonsCell_val_val])]
    exact span_single_simplexTopCell_eq_relativeTopCycles hc
  exact key ⊤ simplex_univ _

/-- The integral relative top cycles of the full complex on a finite type with `k + 1` elements,
as `ℤ`: `n` goes to `n` times the cell on all vertices
(`PreAbstractSimplicialComplex.coe_relativeTopCyclesTopEquiv_apply`). -/
def relativeTopCyclesTopEquiv (h : Fintype.card ι = k + 1) :
    ℤ ≃ₗ[ℤ] (⊤ : PreAbstractSimplicialComplex ι).relativeTopCycles ℤ k :=
  LinearEquiv.toSpanNonzeroSingleton ℤ _ (Finsupp.single (topCell h) 1)
      (Finsupp.single_ne_zero.mpr one_ne_zero) ≪≫ₗ
    LinearEquiv.ofEq _ _ (span_single_topCell_eq_relativeTopCycles h)

/-- The image of `n` under `PreAbstractSimplicialComplex.relativeTopCyclesTopEquiv` is the chain
with coefficient `n` on the top cell. -/
@[simp]
theorem coe_relativeTopCyclesTopEquiv_apply (h : Fintype.card ι = k + 1) (n : ℤ) :
    (relativeTopCyclesTopEquiv h n : OrderedSimplicialChain _ ℤ k) =
      Finsupp.single (topCell h) n := by
  simp [relativeTopCyclesTopEquiv]

/-- As a function on finite sets of vertices, the image of `n` under
`PreAbstractSimplicialComplex.relativeTopCyclesTopEquiv` is `n` on the set of all vertices. -/
theorem toFinsetFinsupp_relativeTopCyclesTopEquiv_apply (h : Fintype.card ι = k + 1) (n : ℤ) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ k (relativeTopCyclesTopEquiv h n).val =
      Finsupp.single Finset.univ n := by
  rw [coe_relativeTopCyclesTopEquiv_apply, OrderedSimplicialChain.toFinsetFinsupp_single,
    topCell_val_val]

section CongrDegree

variable {α : Type*} [LinearOrder α] (K : PreAbstractSimplicialComplex α) (R : Type*) [Ring R]

/-- The relative top cycles of `K` in two equal degrees `m = n`, identified: the identity of
chains, read across the change of degree, which changes the type of the chains. -/
def relativeTopCyclesCongrDegree {m n : ℕ} (h : m = n) :
    K.relativeTopCycles R m ≃ₗ[R] K.relativeTopCycles R n := by
  subst h
  exact LinearEquiv.refl R _

variable {K R}

/-- The change of degree along `rfl` is the identity. -/
@[simp]
theorem relativeTopCyclesCongrDegree_rfl {m : ℕ} :
    K.relativeTopCyclesCongrDegree R (rfl : m = m) = LinearEquiv.refl R _ :=
  (rfl)

/-- The change of degree `PreAbstractSimplicialComplex.relativeTopCyclesCongrDegree` keeps the
function on finite sets of vertices of a chain. -/
@[simp]
theorem toFinsetFinsupp_relativeTopCyclesCongrDegree {m n : ℕ} (h : m = n)
    (z : K.relativeTopCycles R m) :
    OrderedSimplicialChain.toFinsetFinsupp R n (K.relativeTopCyclesCongrDegree R h z).val =
      OrderedSimplicialChain.toFinsetFinsupp R m z.val := by
  subst h
  rfl

end CongrDegree

end PreAbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

open PreAbstractSimplicialComplex OrderedSimplicialChain

universe u

variable {X : PLCell.{u}}

/-- The **orientation module of `s × Δ¹`**: for a stratum `s` of a cell `X`, the `ℤ`-linear
isomorphism from the orientation module of `s` to that of the stratum `interval s` of the
cylinder `X.cylinder` that sends `z` to the Eilenberg–Zilber shuffle product of `z` with the edge
`[0, 1]` of `Fin 2`, with coefficient `1`
(`PLCell.toFinsetFinsupp_orientationCylinderInterval`). It is
`PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv` for the subcomplex of
`s` and the full complex on `Fin 2`, whose staircase product is the subcomplex of `interval s`,
applied to `z ⊗ [0, 1]` (`PLCell.orientationCylinderInterval_apply`). -/
def orientationCylinderInterval (s : X.Idx) :
    X.orientation s ≃ₗ[ℤ] X.cylinder.orientation (CylinderIdx.interval s) :=
  -- The subcomplex of `interval s` is that of `cylinder_subcomplex_interval` by definition, and
  -- is matched by unification; its dimension is `X.dim s + 1` only after
  -- `cylinder_dim_interval`, so the degree is changed by `relativeTopCyclesCongrDegree`.
  LinearEquiv.ofEq _ _ (orientation_def s) ≪≫ₗ
    (TensorProduct.rid ℤ _).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl ℤ _)
      (relativeTopCyclesTopEquiv (ι := Fin 2) (k := 1) (Fintype.card_fin 2)) ≪≫ₗ
    (X.isPseudomanifold s).relativeTopCyclesTensorEquiv
      (isPseudomanifold_top (ι := Fin 2) (k := 1) (Fintype.card_fin 2)) ≪≫ₗ
    relativeTopCyclesCongrDegree _ ℤ (cylinder_dim_interval s).symm ≪≫ₗ
    LinearEquiv.ofEq _ _ (orientation_def (X := X.cylinder) (CylinderIdx.interval s)).symm

/-- `PLCell.orientationCylinderInterval` on an orientation `z` of `s`: the image of `z ⊗ [0, 1]`
under `PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv`, where `[0, 1]`
is the cell on all vertices of the full complex on `Fin 2` with coefficient `1`, read in degree
`X.cylinder.dim (interval s)` and in the orientation module of `interval s`. -/
theorem orientationCylinderInterval_apply (s : X.Idx) (z : X.orientation s) :
    X.orientationCylinderInterval s z =
      LinearEquiv.ofEq _ _ (orientation_def (X := X.cylinder) (CylinderIdx.interval s)).symm
        (((X.subcomplex s).orderedProdLex ⊤).relativeTopCyclesCongrDegree ℤ
          (cylinder_dim_interval s).symm
          ((X.isPseudomanifold s).relativeTopCyclesTensorEquiv
            (isPseudomanifold_top (ι := Fin 2) (k := 1) (Fintype.card_fin 2))
            (LinearEquiv.ofEq _ _ (orientation_def s) z ⊗ₜ
              relativeTopCyclesTopEquiv (ι := Fin 2) (k := 1) (Fintype.card_fin 2) 1))) :=
  (rfl)

/-- **The orientation of `s × Δ¹`, on vertices.** As a function on finite sets of vertices, the
image of an orientation `z` of `s` under `PLCell.orientationCylinderInterval` is the signed
staircase product of the function of `z` with the indicator of the edge
`univ : Finset (Fin 2)`. -/
theorem toFinsetFinsupp_orientationCylinderInterval (s : X.Idx) (z : X.orientation s) :
    toFinsetFinsupp ℤ (X.cylinder.dim (CylinderIdx.interval s))
        (X.orientationCylinderInterval s z).val =
      staircaseProd (toFinsetFinsupp ℤ (X.dim s) z.val)
        (Finsupp.single (Finset.univ (α := Fin 2)) 1) := by
  rw [orientationCylinderInterval_apply]
  -- `LinearEquiv.ofEq` keeps the chain; the subcomplex of `interval s` is the staircase product
  -- only by definition, so the lemmas are matched by unification.
  exact (toFinsetFinsupp_relativeTopCyclesCongrDegree _ _).trans
    ((IsPseudomanifold.toFinsetFinsupp_relativeTopCyclesTensorEquiv_tmul _ _ _ _).trans
      (congrArg _ (toFinsetFinsupp_relativeTopCyclesTopEquiv_apply (ι := Fin 2) (k := 1)
        (Fintype.card_fin 2) 1)))

end PLCell

end SymplecticGeometry

end
