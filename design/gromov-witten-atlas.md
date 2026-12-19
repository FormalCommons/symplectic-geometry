# Gromov–Witten atlas

This is the design of part 74 of `DESIGN.md`, *Gromov–Witten atlas*. It
states two items of #17329:

- *Thickened moduli spaces of stable maps* (`Q40JG`, statement `KS994@1`):
  the stable maps $\overline{\mathcal M}^\beta_{g,n}(X)$ up to
  isomorphism, with the Gromov topology; transversality of a map to a codimension-two
  divisor with boundary; the thickening data $A^{\rm GW}$; and for finite
  $I\subset A^{\rm GW}$ the spaces $\overline{\mathcal M}^\beta_{g,n}(X)_I$,
  with their groups, Kuranishi maps, footprint maps, and their regular loci.
- *Implicit atlas on the space of stable maps* (`3Q19D`, statement
  `ACZV4@1`): Tau Ceti's implicit-atlas axioms hold for these data, with
  virtual dimension $d=6g-6+2n+2m(1-g)+2\langle c_1(TX),\beta\rangle$, locally orientable,
  with a canonically trivial virtual orientation sheaf; and for $2g+n>2$
  the Gromov–Witten class, the image of the virtual fundamental class in
  $\overline{\mathcal M}_{g,n}\times X^n$, does not depend on $J$.

The source is Pardon [Pardon2016], §9: Definitions 9.1.1–9.1.3 (nodal
curves, $J$-holomorphic maps, the moduli space and its topology),
Definitions 9.2.1–9.2.5 (thickening data, transversality, thickened maps,
atlas data, regular locus), Proposition 9.2.6 (the gluing proposition),
Lemmas 9.2.7–9.2.9 (stabilization and the covering axiom), Theorem 9.2.10,
Definition 9.3.1 and Lemma 9.3.2 (the invariants and their independence of
$J$). The statements below were compared with the arXiv e-print of
arXiv:1309.2370 (the LaTeX source of its last version, of May 2016).

## Setting and conventions

- **Target.** `M` with `I : ModelWithCorners ℝ E H`, `[IsManifold I ∞ M]`,
  `[CompactSpace M]`, `[I.Boundaryless]`, `Module.finrank ℝ E = 2 * m`; a
  closed nondegenerate `ω : TauCeti.SmoothTwoForm I M`, as `DESIGN.md`
  gives symplectic manifolds; `J : TauCeti.SmoothAlmostComplexStructure I M`
  with `ω.Tames J` (Tau Ceti's `TauCeti.SmoothTwoForm.Tames`). The class
  $\beta$ lies in Tau Ceti's `TauCeti.secondHomology M`, integral singular
  homology, where Tau Ceti's classes of prestable maps live.
- **Families of structures.** Every file is written for a family
  `Jfam : P → TauCeti.SmoothAlmostComplexStructure I M` over a parameter
  space `P`, and a stable map remembers its parameter $p$. A file whose
  statements use smoothness in $p$ or tameness assumes
  `TauCeti.SmoothTwoForm.TamesSmoothFamily ω IP Jfam`: `Jfam` is the
  family of frozen structures of a smooth
  `TauCeti.ContMDiffAlmostComplexStructureFamily I M IP P ⊤`, and $\omega$
  tames each `Jfam p`. A file that uses neither takes any `Jfam`. The plan's spaces are the case `P = PUnit`; the
  independence of $J$ (Pardon, Lemma 9.3.2) uses `P = unitInterval` and
  the same construction, as the plan's proof says. Doing the construction
  once for families avoids proving each step twice.
- **Domain curves.** A nodal curve is Tau Ceti's presentation by flag
  pairs: finitely many compact connected Riemann surfaces `C i : Type`,
  `d : TauCeti.NodalGluing.FlagPairData ι Flag C`, and marks
  `m : TauCeti.NodalGluing.Marking d (N ⊕ R)`, ordered ones labelled by
  `N` and auxiliary ones by `R`. Bundled, this is Tau Ceti's
  `TauCeti.NodalGluing.AuxiliaryMarkedCurve 𝓘(ℂ) ∞ N R`, whose arrows are
  the mark-preserving isomorphisms `TauCeti.NodalGluing.AuxiliaryIso`
  (the groupoid `unorderedAuxiliaryIsomorphismGroupoid`,
  `AlgebraicGeometry/Curves/NodalGluing/AuxiliaryMarks.lean`). Its
  arithmetic genus is that of the dual graph with the genera
  `TauCeti.surfaceGenus (C i)`. Stable maps have `N = Fin n` and
  `R = Empty`, as in Tau Ceti's `TauCeti.effectiveClasses`
  (`Geometry/Symplectic/Manifold/PrestableMap/StableClasses.lean`), whose
  existential this part bundles into a structure.
- **Isomorphisms of maps.** Maps from marked curves to `M`, with the
  isomorphisms of curves that intertwine them, are the category of
  elements `(AuxiliaryMarkedCurve.mapFunctor 𝓘(ℂ) ∞ N R M).Elements` of
  Tau Ceti's `NodalGluing/MapGroupoid.lean`. Its arrows are built by
  `AuxiliaryMarkedCurve.mapHomMk`, and the automorphism group of an object
  is the isotropy group `TauCeti.NodalGluing.AuxiliaryAut.isotropy` of
  the map (`AuxiliaryMarkedCurve.autMulEquivIsotropy`). This part defines
  no isomorphisms of its own: those of stable maps are these arrows, and
  those of thickened maps are the arrows among them that also preserve
  the parameter, the vectors $e_\alpha$ and the maps $\phi_\alpha$. The
  extra marks of a thickened map are not added to its marking: Tau Ceti's
  `TauCeti.NodalGluing.Marking` asks its points to be distinct, while the
  sets $u^{-1}(D_\alpha)$ of two data may meet. An arrow that intertwines
  $u$ preserves each $u^{-1}(D_\alpha)$, so no condition on the extra
  marks is needed.
- **Maps.** A $J$-holomorphic map of type $(g,n)$ is Tau Ceti's
  `TauCeti.IsPrestableMap J d u`: smooth and pseudoholomorphic on every
  component, equal at the two points of each node. Its automorphisms are
  `TauCeti.NodalGluing.AuxiliaryAut.isotropy`, and it is stable when that
  group is finite; Tau Ceti's stability theorem
  `TauCeti.IsPrestableMap.finite_isotropy_iff` characterizes this. Its
  class $u_*[C]$ is `TauCeti.normalizationClass`.
- **Cauchy–Riemann operator.** $\bar\partial_Ju=\tfrac12(du+J\,du\,j)$, the
  half-normalized operator of Tau Ceti's
  `Geometry/Symplectic/JHolomorphic/Linearization.lean`, read on the
  normalization; its values at $z$ are the $j$-$J$-antilinear maps
  $T_zC\to T_{u(z)}M$, which is how this part reads
  $\Omega^{0,1}\otimes_{\mathbb C}u^*TX$. The factor $\tfrac12$ changes no
  statement, since the perturbations $\lambda_\alpha$ are arbitrary.
- **Coefficients and cohomology.** As the *Virtual techniques* conventions
  of `DESIGN.md` say: $\mathbb Q$ for the virtual class, Čech cohomology
  through Tau Ceti's K-sheaves.
- **Sizes.** The plan rigidifies the thickening data so that they form a
  set. In Lean a thickening datum is a structure whose fields include
  types in `Type`, so the index type $A^{\rm GW}$ lives in `Type 1`; Tau
  Ceti's `TauCeti.ImplicitAtlas` takes an index type in any universe. No
  rigidifying data are needed, and the index type is still defined without
  choices, so the atlas is canonical in the plan's sense.

## Decisions

### What the part proves and what it takes as hypotheses

The plan quotes four results from the source: Gromov compactness, the
Hausdorff property of the Gromov topology, the Deligne–Mumford spaces as
orbifolds, and the gluing proposition (Pardon, Proposition 9.2.6).

- **Deligne–Mumford spaces.** Neither Tau Ceti nor the library builds
  $\overline{\mathcal M}_{g,n}$ in positive genus, and *Stable curves*
  (part 72) builds only genus zero (decision 8 of
  `design/stable-curves.md`). This part works with Tau Ceti's marked nodal
  curves instead (`DomainCurve.lean`): it defines the set of stable
  curves of type $(g,n)$ up to isomorphism, the charts of item 4 of the
  thickening data as structures, the topology on stable curves that the
  charts induce, and the map that stabilizes a domain. What it cannot
  prove without the deformation theory of nodal curves is the
  `Prop`-valued structure `StableMap.DeligneMumfordHypothesis g n`: that
  charts exist around every curve, that each chart is an open embedding of
  its quotient, that the space is compact Hausdorff, and that forgetting
  the extra marks and stabilizing is continuous. It is a third hypothesis
  of the milestone theorems. ERRATA entry: *The Deligne–Mumford spaces
  are a hypothesis*.
- **Compactness and the Hausdorff property.** Neither Tau Ceti nor the
  library has Gromov compactness for stable maps of positive genus with
  nodal limits. Tau Ceti has its ingredients in part (energy quantization
  and bubbling sets, removable singularities, the finiteness of classes
  below an energy bound `TauCeti.exists_finset_forall_normalizationClass_mem`),
  but assembling them into compactness and uniqueness of limits in every
  genus is a project of its own. This part therefore states them as one
  hypothesis, the `Prop`-valued structure
  `StableMap.CompactnessHypothesis Jfam g n β`, saying that
  $\overline{\mathcal M}^\beta_{g,n}$ over `P` is compact and Hausdorff.
  The Hausdorff property is needed to build the atlas at all, since
  Tau Ceti's atlases ask every thickening to be Hausdorff and the empty
  index set has the moduli space itself; compactness is needed for the
  virtual class. The thickened spaces for $I\ne\varnothing$ are Hausdorff
  by construction (*Topologies*, below), so the hypothesis concerns only
  $I=\varnothing$. ERRATA entry: *Gromov compactness of stable maps is a
  hypothesis*.
- **Gluing.** The three statements of Pardon's Proposition 9.2.6 (openness
  of each regular locus $X_I^{\rm reg}$; the local product form of
  $s_{J\setminus I}$ above the preimage of $X_I^{\rm reg}$, in the expected
  dimension; and a canonical isomorphism between the orientation local
  system of $X_I^{\rm reg}$ and that of $E_I$) are the `Prop`-valued
  structure `StableMap.GluingHypothesis Jfam g n β`, stated for the
  thickened spaces defined here. The plan itself notes that a
  formalization can take this proposition as a hypothesis first, and
  Pardon proves it in his Appendix B, which this part does not formalize.
  Near a point with smooth domain the proposition is the implicit function
  theorem; that case is not split off, since the hypothesis is needed at
  nodal curves in any case. ERRATA entry: *The gluing proposition for
  stable maps is a hypothesis*.

All three are hypotheses of the milestone theorems, never fields of the atlas,
so that a later part that proves them discharges them without changing a
statement. Everything else in the plan's proof is proved here: the
compatibility axioms, freeness, the stabilization lemmas, the covering
axiom with its Fredholm argument, local orientability, the trivialization
of $\mathfrak o$ from the orientation part of the gluing hypothesis, and
the cobordism argument for the independence of $J$.

### Topologies

- **Thickened spaces, $I\ne\varnothing$.** A point of
  $\overline{\mathcal M}_I$ is determined by its parameter $p$, the image
  of its domain in
  $M\times\prod_{\alpha\in I}\overline{\mathcal C}_\alpha$ under
  $(u,(\phi_\alpha))$, and $(e_\alpha)$: the image is a fibre of the
  charts, which fixes the curve, and $u$ is the first coordinate. The
  parameter is needed: a constant map can be $J_p$-holomorphic for every
  $p$ with the same image and the same $e$, so without it the map is not
  injective once `P` has two points. The topology is the one induced by
  this injective map into
  `P × TopologicalSpace.Compacts (M × ∀ α : I, 𝒞 α) × E_I`, with Mathlib's
  Vietoris topology (`Topology/Sets/VietorisTopology.lean`), which agrees
  with the Hausdorff distance on a compact metric space
  (`Topology/UniformSpace/Closeds.lean`). This is Pardon's footnote to
  Definition 9.2.4 without a choice of metric, extended to families by the
  factor `P`; with `P` Hausdorff, it makes these spaces Hausdorff at once.
- **The moduli space, $I=\varnothing$.** Pardon defines the Gromov topology
  by a neighbourhood base: add marked points that kill the automorphisms,
  and take the maps whose graphs in $M\times\overline{\mathcal C}_{g,n+\ell}$
  are Hausdorff-close. The library defines it as the final topology of the
  footprint maps $\psi_{\varnothing\{\alpha\}}$ from the zero sets of the
  one-element thickened spaces, which uses a divisor instead of chosen
  points to pick the extra marks on nearby curves. `Gromov.lean` proves
  that the two agree under `DeligneMumfordHypothesis g n`, with the
  universal curve read through the charts of `DomainCurve.lean`: at every
  stable map, Pardon's sets form a basis of the neighbourhood filter
  (`StableMap.nhds_hasBasis_graph`), so the definition is the plan's.

### Regular locus

The plan defines regularity by the surjectivity of the vertical
linearization from $W^{k,p}$ to $W^{k-1,p}$, independent of $k$ and $p$.
The library defines it with the same operator on smooth sections: smooth
sections $\xi$ on the normalization that agree at the nodes, plus $E_I$,
onto the smooth antilinear forms. At a zero of the thickened equation the
derivative along a smooth family $u_t$ with $\dot u_0=\xi$ depends only on
$\xi$, so no connection is chosen. `Linearization.lean` proves that this
surjectivity is equivalent to the $W^{k,p}$ one for every $k\ge1$ and
$p\in(1,\infty)$ with $kp>2$ (`isRegular_iff_surjective_sobolev`), by
elliptic regularity, as in Pardon's proof of Lemma 9.2.9; the building
issue first looks for the regularity theorem in Tau Ceti
(`Geometry/Symplectic/JHolomorphic/Regularity.lean`,
`Geometry/Symplectic/Floer/Sobolev/`, `Analysis/Fredholm/`). So the
definition is the plan's, read through that theorem.

### Divisors

A compact codimension-two submanifold with boundary $D\subset M$ is given
by the sets $D$ and $\partial D$, for which a smooth embedding
$\iota\colon N\to M$ exists of a compact manifold `N : Type`, modelled on
any model with corners (Mathlib's half-space has no dimension zero), of
dimension $2m-2$, with $D=\iota(N)$ and $\partial D=\iota(\partial N)$
(`StableMap.Divisor`); the embedding is not part of the data.
Transversality $u\pitchfork D$ is Pardon's
Definition 9.2.2: $u$ misses $\partial D$, and at each $z\in u^{-1}(D)$,
which is neither a node nor a mark, $du(T_zC)+d\iota(T N)=T_{u(z)}M$
(`StableMap.IsTransverse`). The building issue reads Tau Ceti's
`TauCeti.IsTransverseAt` (`Geometry/Manifold/Transversality/Basic.lean`)
in charts before writing its own condition, and reuses it if it applies.

## Files

All files are under `SymplecticGeometry/Geometry/Symplectic/StableMap/`,
in the namespace `SymplecticGeometry`: the structure `StableMap` there,
and the declarations about it and about thickenings under
`SymplecticGeometry.StableMap`.

### `Basic.lean`

Stable maps and divisors. Imports Tau Ceti only; can start at once.

- `StableMap Jfam g n β`: a structure bundling a parameter `p : P`, a
  marked nodal curve `curve` and a map `u` from it, which form the object
  `toElements` of
  `(AuxiliaryMarkedCurve.mapFunctor 𝓘(ℂ) ∞ (Fin n) Empty M).Elements`, with the conditions of
  `TauCeti.effectiveClasses` on the components and the glued curve,
  `TauCeti.IsPrestableMap (Jfam p) d u`, arithmetic genus `g`, finite
  isotropy, and `TauCeti.normalizationClass = β`. API: `p`, `u`,
  `genus_eq`, `finite_isotropy`, `class_eq`.
- The groupoid of stable maps: an arrow is an arrow of the map groupoid
  between stable maps with the same parameter.
- `moduli Jfam g n β`, the quotient of the stable maps by
  `CategoryTheory.isIsomorphicSetoid` of that groupoid, the set
  $\overline{\mathcal M}^\beta_{g,n}$; `moduli.param` to `P`;
  `moduli.eval : moduli → (Fin n → M)`, the values at the marks.
  Milestone line: *Thickened moduli spaces of stable maps* (`Q40JG`,
  `KS994@1`), the moduli space of stable maps.
- `Divisor`, `IsTransverse`, with `transversePoints u D` finite
  (`finite_transversePoints`, from compactness and transversality),
  invariance under arrows of the map groupoid, and the
  milestone line for the transversality part.

### `DomainCurve.lean`

Stable domain curves, their charts and the Deligne–Mumford hypothesis
(*Decisions*). Imports Tau Ceti only; can start at once.

- `curveModuli g n r`: the stable objects of
  `AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) (Fin r)` (`IsStableDomainCurve g`:
  every component satisfies $2g_i-2+n_i>0$, so that the dual graph is
  stable in the sense of `TauCeti.DualGraph.IsStable`), with compact connected
  components, a connected glued curve and arithmetic genus `g`, up to
  isomorphism (`CategoryTheory.isIsomorphicSetoid`). Since an
  `AuxiliaryIso` may permute the auxiliary marks, this is
  $\overline{\mathcal M}_{g,n+r}/S_r$ as a set, and $\overline{\mathcal
  M}_{g,n}$ for `r = 0`. Stability is combinatorial, as for
  Deligne–Mumford and Knudsen, and not the finiteness of
  `TauCeti.NodalGluing.AuxiliaryAut.ordered`: in every genus the
  equivalence of the two needs analytic input, uniformization in genus
  0 and 1 and the Hurwitz finiteness theorem in higher genus, which
  neither Tau Ceti nor the library has. The library has it for curves
  whose components are given as biholomorphic to the Riemann sphere. In general,
  finiteness of the automorphisms of a stable curve follows from
  `DeligneMumfordHypothesis g n`: the curve is a fibre of a chart, whose
  finite group has its automorphisms as stabilizer.
- `CurveChart g n r`: the data of item 4 of the thickening data. A
  manifold `B` of real dimension $6g-6+2(n+r)$ with a smooth action of a
  finite group; a family over `B` of stable curves of type $(g, n+r)$,
  given by a Hausdorff total space that is a smooth manifold off the
  nodes, mapping properly onto `B`, whose fibre over `b` is the glued curve of a curve
  `fibre b`, with the complex structures of the fibres smooth in `b`.
  The identification of the glued curve of `fibre b` with the fibre
  over `b` is a homeomorphism that is holomorphic off the nodes for the
  complex structure that the fibre gets from the total space, so that
  `fibre b` changes with `b` only as the total space does. The `n + r`
  marks are smooth sections of the total space over `B` that avoid the
  nodes, and their values at `b` are the images of the marks of
  `fibre b`. It also has a
  lift of the action to the total space by isomorphisms of fibres; two
  fibres isomorphic exactly when their points lie in one orbit; stabilizers equal to the
  automorphism groups of the fibres (not necessarily effective, as for
  $\overline{\mathcal M}_{1,1}$); and the bundle of relative antilinear
  forms on the smooth locus. API: `classify : B → curveModuli g n r`,
  `classify_eq_iff`, `bijective_stabilizerToAut`.
- The topology on `curveModuli g n r`: the final topology of the maps
  `classify` of all charts.
- `AuxiliaryMarkedCurve.stabilize` (in `NodalGluing/ContractionStep.lean`): forget the
  auxiliary marks, if any (`TauCeti.NodalGluing.Marking.reindex`)
  and contract the unstable components one by one with Tau Ceti's
  contractions of tails and bridges (`NodalGluing/Contraction.lean`:
  `FlagPairData.deleteComponent`, `Marking.contractTail`,
  `FlagPairData.contractBridge`, `Marking.contractBridge`), for
  $2g+n>2$. The result is stable by the combinatorics of dual graphs alone:
  the contraction steps of curves are the stabilization steps of their
  dual graphs, and in the stable range a dual graph that admits no step is
  stable (Tau Ceti's `TauCeti.DualGraph.isStable_iff_forall_not_stabilizationStep`);
  no analytic input is needed. The class of the result does not depend on the order
  (`IsPrestableDomain.nonempty_hom_stabilize`), which gives
  `curveModuli.forgetStabilize (hr : 2 < 2 * g + n) : curveModuli g n r → curveModuli g n 0`.
- `DeligneMumfordHypothesis g n`: for every `r`, every
  point of `curveModuli g n r` is in the range of `classify` of some
  chart; for every chart, `classify` is an open map, and hence induces a
  homeomorphism from the quotient of `B` onto its range; and
  `curveModuli g n 0` is compact and Hausdorff, and `forgetStabilize`
  is continuous. The open-map clause can hold for every chart only
  because each chart has all of these: the dimension of `B`, a total
  space whose fibres carry the curves `fibre b` holomorphically, marks
  that are smooth sections, and an action that lifts to the total
  space. If the marks were only required pointwise, a trivial family
  with one mark moved by an arbitrary bijection of `B` would be a chart,
  and the topology would not be Hausdorff.

### `Linearization.lean`

The thickened Cauchy–Riemann operator on a fixed nodal curve and its
vertical linearization. Imports `Basic.lean` and Tau Ceti.

- `delbar (J) u z`: $\bar\partial_Ju$ at a point of the normalization, an
  antilinear map, from Tau Ceti's Cauchy–Riemann defect; `delbar_eq_zero_iff`
  with `TauCeti.IsPseudoholomorphic`.
- `IsRegularAt`: surjectivity of the vertical linearization of
  $\bar\partial_Ju+\sum_\alpha\eta_\alpha(u)$ at a zero, for a finite family
  of perturbations $\eta_\alpha$ depending smoothly on $u$ through moving
  marks, on smooth sections plus a finite-dimensional parameter space;
  `linearization_eq_of_eq` (independence of the family $u_t$ at a zero).
- `isRegular_iff_surjective_sobolev` (*Regular locus*, above).
- `finiteDimensional_cokernel`: the linearization on $W^{1,p}\to L^p$,
  $p>2$, is Fredholm (`ContinuousLinearMap.IsFredholm`), and
  `exists_finite_span_cokernel`: finitely many smooth forms supported away
  from the nodes and marks span its cokernel (density in $L^p$). These are
  the analytic inputs of Pardon's Lemma 9.2.9.

### `Thickening.lean`

The thickening data and the thickened spaces. Imports `Basic.lean`,
`DomainCurve.lean` and `Linearization.lean`.

- `Datum g n`: Pardon's Definition 9.2.1, the plan's six items: `divisor`,
  `r` with `two_mul_add_lt : 2 < 2 * g + n + r`, `chart : CurveChart g n r`,
  whose finite group is `Datum.Γ`, the representation
  `ρ : Representation ℝ Γ E` on a finite-dimensional `E`,
  and the equivariant linear `perturbation : E →ₗ[ℝ] _` into the smooth
  sections, on $\overline{\mathcal C}_\alpha\times M$, of the relative
  forms with values in `TM`, all real linear and not only antilinear ones,
  supported away from nodes and marks. Milestone line for $A^{\rm GW}$.
- `ThickenedMap Jfam β I` for `I : Finset (Datum g n)`: Pardon's
  Definition 9.2.3. Its curve and map are an object of the map groupoid
  with marks `Fin n` and `R = Empty`, as for stable maps. For each
  `α ∈ I` it has `e α`, transversality to the divisor of `α` with exactly
  `r α` points, a marking `m α : Marking d (Fin n ⊕ Fin (r α))` that
  extends the ordered marks by these points, a point `b α` of the base of
  the chart of `α` and an `AuxiliaryIso` `φ α` from `m α` to the fibre
  over `b α`; and the thickened equation. Each `α` has its own marking, so
  the extra points of two data may coincide. Its isomorphisms are the
  arrows of the map groupoid between thickened maps with the same
  parameter and the same `e` that intertwine the `φ α` on the glued
  curves. `thickened Jfam g n β I`, the classes with finite
  automorphism group, with the topology of *Topologies*
  (`isEmbedding_graph`, `t2Space_thickened` for `I ≠ ∅`) and
  `thickenedEmptyEquiv : thickened ∅ ≃ moduli`; the Gromov topology on
  `moduli`, the final topology of the maps $\psi_{\varnothing\{\alpha\}}$
  (*Topologies*), which `thickened ∅` takes through that equivalence.
  Milestone line.
- `act I : ((α : I) → Γ α) →* (thickened I ≃ₜ thickened I)`,
  `kuranishi I α`, `footprintMap (h : I ⊆ J)` on Tau Ceti's
  `TauCeti.kuranishiZeroSet`, and their simp lemmas
  (`kuranishi_act`, `kuranishi_footprintMap`, `footprintMap_self`,
  `footprintMap_footprintMap`, `range_footprintMap`), named as Tau Ceti's
  fields so that `ImplicitAtlas.lean` fills them directly.
- `regLocus I`: trivial automorphism group and `IsRegularAt`
  (Definition 9.2.5); `act_mem_regLocus`. Milestone line for the regular
  locus.

### `Gromov.lean`

The properties of the Gromov topology, and the hypotheses. Imports
`Thickening.lean`.

- `isOpen_range_footprintMap`, `isQuotientMap_footprintMap`: Pardon's
  homeomorphism axiom, from the stability of transverse intersections and
  the open-embedding part of `DeligneMumfordHypothesis g n`, which takes
  the place of the étaleness of orbifold charts (the plan's Step 1).
- `nhds_hasBasis_graph`: the agreement with Pardon's neighbourhood base.
- `CompactnessHypothesis Jfam g n β` and `GluingHypothesis Jfam g n β`
  (*Decisions*), with the boundary version of the product model when `P`
  is `unitInterval`, and the orientation part stated with the orientation
  sheaves of *Virtual fundamental class* (`OrientationSheaf.lean`).

### `Stabilization.lean`

Pardon's Lemmas 9.2.7–9.2.9. Imports `Thickening.lean`.

- `exists_divisor_isTransverse_of_injective_mfderiv` (Lemma 9.2.7): near a
  point where $du$ is injective there is a small divisor transverse to $u$
  meeting it near that point; from Sard's theorem (Tau Ceti's
  `Geometry/Manifold/Sard/`) and a local projection.
- `exists_divisor_stabilizes` (Lemma 9.2.8): a stable map has a divisor
  transverse to it whose preimage stabilizes the domain; uses
  `TauCeti.IsPrestableMap.finite_isotropy_iff` to see that unstable
  components are not constant, and Tau Ceti's injectivity of $du$ off a
  discrete set
  (`TauCeti.setOf_mfderiv_ne_zero_mem_codiscrete_of_isPseudoholomorphic`).
- `exists_datum_mem_footprint` (Lemma 9.2.9, the covering axiom): with a
  chart at the stabilized curve, which `DeligneMumfordHypothesis` gives, $E_\alpha=E_0\otimes\mathbb R[\Gamma_\alpha]$
  from `exists_finite_span_cokernel`, the point lies in the regular
  footprint of $\{\alpha\}$.

### `ImplicitAtlas.lean`

The atlas and the invariants. Imports `Gromov.lean`, `Stabilization.lean`
and *Virtual fundamental class*.

- `virtualDim m g n β : ℤ := 6 * g - 6 + 2 * n + 2 * m * (1 - g) + 2 * ⟨c₁, β⟩`,
  with $c_1$ the library's `TauCeti.SmoothTwoForm.IsNondegenerate.firstChernClass`
  of $\omega$, which is $c_1(TX,J)$ for every tame $J$, and the pairing with
  `TauCeti.secondHomology M` through the Kronecker map (Tau Ceti's
  `Algebra/Homology/Kronecker.lean`; the building issue first looks for
  the integer pairing in the library and Tau Ceti). The formula is used
  for every $(g,n)$, stable or not, as in the plan.
- `atlas (hdm : DeligneMumfordHypothesis g n) (hc : CompactnessHypothesis …)
  (hg : GluingHypothesis …) :
  TauCeti.ImplicitAtlas Datum.Γ Datum.E Datum.ρ (thickened …) act (moduli …)
  (virtualDim m g n β)` for `P = PUnit`; and `atlasWithBoundary`, a
  `TauCeti.ImplicitAtlasWithBoundary` of dimension `virtualDim m g n β + 1`
  for `P = unitInterval`, whose boundary atlas is the disjoint union
  `TauCeti.ImplicitAtlasWithBoundary.union` of *Virtual fundamental class*
  of the atlases at the two ends, both indexed by `Datum g n`
  (`boundaryAtlas_iso_union`). Milestone line on `atlas`,
  `atlas_isLocallyOrientable` and `orientationSheafTrivialization`:
  *Implicit atlas on the space of stable maps* (`3Q19D`, `ACZV4@1`), the
  first statement.
- `atlas_isLocallyOrientable`: from
  `TauCeti.ImplicitAtlas.isLocallyOrientable_of_forall_eq_one`: an element
  of $\Gamma_I$ fixing a regular point gives an automorphism of it, since
  the stabilizers of the charts are the automorphism groups of their
  fibres, and regular points have none.
- `orientationSheafTrivialization`: the virtual orientation sheaf of
  *Virtual fundamental class* is isomorphic to the constant sheaf, built
  from the orientation part of `GluingHypothesis`.
- `gromovWittenClass (h : 2 < 2 * g + n)`: the pushforward of the virtual
  fundamental class along `stabilizedEval : moduli → curveModuli g n 0 × (Fin n → M)`,
  which forgets the map and stabilizes the domain (`AuxiliaryMarkedCurve.stabilize` of
  `NodalGluing/ContractionStep.lean`), with `continuous_stabilizedEval` under
  `DeligneMumfordHypothesis g n`: on the zero set of a one-element
  thickening it is `forgetStabilize` of the chart point and the values at
  the marks.
- `gromovWittenClass_eq` (Lemma 9.3.2): for tame `J₀`, `J₁`, a smooth path
  of tame structures between them (through a compatible structure, along
  Tau Ceti's contraction
  `TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction`, which
  scales the Cayley coordinate linearly), and the three hypotheses for the
  path, the classes agree, by the disjoint-union and cobordism properties
  of *Virtual fundamental class*. Milestone line: the second statement.

## The Gromov–Witten class and its target

The plan puts the class in $H_d(\overline{\mathcal M}_{g,n}\times X^n;\mathbb Q)$.
The virtual fundamental class of *Virtual fundamental class* is a
functional on Čech cohomology, and its pushforward along a map to a
compact space $Y$ is a functional on the Čech cohomology of $Y$; it is a
homology class when $Y$ is a finite CW complex. No part of the library shows
this for $\overline{\mathcal M}_{g,n}\times X^n$, since no part
triangulates the Deligne–Mumford orbifolds. So `gromovWittenClass` is the
functional on $\check H^d(\overline{\mathcal M}_{g,n}\times X^n;\mathbb Q)$,
and its independence of $J$ is an equality of functionals. ERRATA entry:
*The Gromov–Witten class is a functional on Čech cohomology*.

## What the part uses

- **Tau Ceti.** Implicit atlases, with boundary, local orientability
  (`Topology/ImplicitAtlas/`); nodal curves by flag pairs and their
  isomorphisms (`AlgebraicGeometry/Curves/NodalGluing/`); prestable maps,
  their class, stability theorem and energy
  (`Geometry/Symplectic/Manifold/PrestableMap/`); pseudoholomorphic maps
  on Riemann surfaces (`Geometry/Symplectic/Manifold/JHolomorphic.lean`,
  `Geometry/Symplectic/JHolomorphic/RiemannSurface.lean`); the
  Cauchy–Riemann linearization (`Geometry/Symplectic/JHolomorphic/Linearization.lean`);
  transversality and Sard (`Geometry/Manifold/Transversality/`,
  `Geometry/Manifold/Sard/`); Fredholm operators (`Analysis/Fredholm/`
  and Mathlib's `Analysis/Normed/Operator/Fredholm/`).
- **Mathlib.** The Vietoris topology on compact sets, quotients,
  `Representation`, manifolds with boundary.
- **The library.** `TauCeti.SmoothTwoForm.IsNondegenerate.firstChernClass`
  (part 31); the merged *Energy of pseudoholomorphic curves* where a
  statement needs the energy of a map.
- ***Stable curves* (part 72).** Nothing. That part builds only genus
  zero (decision 8 of `design/stable-curves.md`); this part defines its
  curves, charts and stabilization in `DomainCurve.lean`, on Tau Ceti's
  nodal curves, and does not use the genus-zero trees.
- ***Virtual fundamental class* (part 68).** The orientation sheaves of
  manifolds and the virtual orientation sheaf with its characterizing
  isomorphisms on charts (`OrientationSheaf.lean`); the virtual
  fundamental class, the union of two atlases with one index set, and the
  class's disjoint-union and cobordism properties (`VirtualClass/Basic.lean`,
  `Topology/ImplicitAtlas/Union.lean`, `VirtualClass/Properties.lean`).

## Building issues

In order; each names what it waits for.

1. `Basic.lean`. Tau Ceti only; can start at once.
2. `Linearization.lean`, without `isRegular_iff_surjective_sobolev` and
   the Fredholm statements. Waits for 1.
3. `Linearization.lean`: the Sobolev comparison and the Fredholm and
   cokernel statements. Waits for 2; may be split again if Tau Ceti lacks
   elliptic regularity on closed Riemann surfaces.
4. `DomainCurve.lean`: `curveModuli`, `CurveChart`, the topology and
   `DeligneMumfordHypothesis` without its clause on `forgetStabilize`.
   Tau Ceti only; can start at once.
5. `DomainCurve.lean`: `forgetStabilize` and the last clause of
   `DeligneMumfordHypothesis`, with `AuxiliaryMarkedCurve.stabilize` in
   `NodalGluing/ContractionStep.lean`. Waits for 4.
6. `Thickening.lean`: `Datum`, thickened maps and spaces with their
   topology, actions, Kuranishi and footprint maps. Waits for 2, for
   `delbar`, and 4, for the charts.
7. `Thickening.lean`: the regular locus. Waits for 2 and 6.
8. `Gromov.lean`. Waits for 7, for the regular loci of the gluing
   hypothesis, and for `OrientationSheaf.lean` of
   *Virtual fundamental class* for the orientation part of the gluing
   hypothesis.
9. `Stabilization.lean`. Waits for 3 and 7.
10. `ImplicitAtlas.lean`: `virtualDim`, `atlas`, `atlasWithBoundary`,
    local orientability and the trivialization. Waits for 7, 8, 9 and
    `Topology/ImplicitAtlas/Union.lean` of *Virtual fundamental class*
    (#17430), for the boundary atlas of `atlasWithBoundary`.
11. `ImplicitAtlas.lean`: `stabilizedEval`, `gromovWittenClass` and
    `gromovWittenClass_eq`. Waits for 5, 10 and
    `VirtualClass/Properties.lean` of *Virtual fundamental class*.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on
  moduli spaces of pseudo-holomorphic curves*, Geom. Topol. 20 (2016),
  779–1034][Pardon2016], §9 and Appendix B.
