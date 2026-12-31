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
  rigidifying data are needed. The index type, the atlas and the class do
  depend on the family of charts `𝒰` that they take (*Which charts*).
  For Pardon's orbifold charts the index type is the plan's index set;
  that the atlas and the class do not depend on `𝒰` is not stated.
  ERRATA entry: *The Gromov–Witten atlas depends on a family of charts*.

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

  The hypothesis can hold for a target of dimension zero. There `M` is
  a finite set of points and $\beta=0$, and the empty set is a divisor
  (*Divisors*, below). For $2g+n>2$ (otherwise the moduli space is
  empty) and under `DeligneMumfordHypothesis g n`, the data with the
  empty divisor and no extra marks exist, their footprints cover the
  moduli space, and its Gromov topology is the plan's and not the
  discrete one: for $g=0$, $n=4$ the moduli space is
  $\overline{\mathcal M}_{0,4}\times M$ with its compact topology.
- **Gluing.** The three statements of Pardon's Proposition 9.2.6 (openness
  of each regular locus $X_I^{\rm reg}$; the local product form of
  $s_{J\setminus I}$ above the preimage of $X_I^{\rm reg}$, in the expected
  dimension; and a canonical isomorphism between the orientation local
  system of $X_I^{\rm reg}$ and that of $E_I$) are taken as assumptions,
  stated for the thickened spaces defined here. The plan itself notes that a
  formalization can take this proposition as a hypothesis first, and
  Pardon proves it in his Appendix B, which this part does not formalize.
  Near a point with smooth domain the proposition is the implicit function
  theorem; that case is not split off, since the hypothesis is needed at
  nodal curves in any case. The first two statements are the
  `Prop`-valued structure
  `StableMap.GluingHypothesis 𝒰 Jfam bdP d β` of `Gromov.lean`,
  stated for the data whose charts lie in a family `𝒰`, which stands
  for Pardon's orbifold charts; it is false for all charts with
  unfoldings (*Which charts*). The third is the orientation data
  `TauCeti.ImplicitAtlasWithBoundary.OrientationData` of
  `Topology/ImplicitAtlas/OrientationData.lean`, a structure over the
  atlas. It cannot sit in `Gromov.lean`: the library gives
  $X_I^{\rm reg}$ charts only through an atlas
  (`TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace`) and compares
  the orientation sheaves of two regular loci along a footprint map only
  in an atlas (`chartOrientationSheafIso` of *Virtual fundamental
  class*), and the atlas needs `GluingHypothesis`,
  `DeligneMumfordHypothesis` and the covering axiom of
  `Stabilization.lean`. It is data rather than a `Prop`, since the
  Gromov–Witten class depends on the orientation, and the independence of
  $J$ compares the classes of the two ends for the orientations that one
  path induces on them. ERRATA entry: *The gluing proposition for stable
  maps is a hypothesis*.

The hypotheses, `IsUnfoldingCover 𝒰` and `HasTransitions 𝒰` among them,
and the orientation
data are arguments of the
milestone theorems, never fields of the atlas, so that a later part that
proves them discharges them without changing a statement. Everything else
in the plan's proof is proved here: the compatibility axioms, freeness, the
stabilization lemmas, the covering axiom with its Fredholm argument, local
orientability, the trivialization of $\mathfrak o$ from the orientation
data, and the cobordism argument for the independence of $J$.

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
  factor `P`; with `P` and `M` Hausdorff, it makes these spaces Hausdorff
  at once. Closeness in this topology is closeness of the maps in `C⁰`,
  read on the fibres of the charts; closeness of their derivatives, which
  the homeomorphism axiom needs near the points sent into a divisor, is
  proved from the thickened equation (*`Gromov.lean`*, *The homeomorphism
  axiom*, steps 1 and 2).
- **The moduli space, $I=\varnothing$.** Pardon defines the Gromov topology
  by a neighbourhood base: add marked points that kill the automorphisms,
  and take the maps whose graphs in $M\times\overline{\mathcal C}_{g,n+\ell}$
  are Hausdorff-close. The library defines it as the final topology of the
  footprint maps $\psi_{\varnothing\{\alpha\}}$ from the zero sets of the
  one-element thickened spaces, which uses a divisor instead of chosen
  points to pick the extra marks on nearby curves. `Gromov.lean` proves
  that the two agree, with the universal curve read through the charts
  of `DomainCurve.lean`, under the hypotheses of *Every Gromov
  neighbourhood contains one of Pardon's sets* (*`Gromov.lean`*), which
  take a family of charts `𝒰`; the base is indexed by charts of `𝒰`
  with unfoldings and rigid data in them: at every
  stable map, Pardon's sets form a basis of the neighbourhood filter
  (`StableMap.nhds_hasBasis_graph`), so the definition is the plan's.

### Regular locus

The plan defines regularity by the surjectivity of the vertical
linearization from $W^{k,p}$ to $W^{k-1,p}$, independent of $k$ and $p$.
The library defines it with the same operator on smooth sections: smooth
sections $\xi$ on the normalization that agree at the nodes, plus $E_I$,
onto the smooth antilinear forms. At a zero of the thickened equation the
derivative along a smooth family $u_t$ with $\dot u_0=\xi$ depends only on
$\xi$, so no connection is chosen. `Sobolev/Regularity.lean` proves that this
surjectivity is equivalent to the $W^{k,p}$ one for every $k\ge1$ and
$p\in(1,\infty)$ with $kp>2$ (`isRegularAt_iff_surjective_sobolevL`), by
elliptic regularity, as in Pardon's proof of Lemma 9.2.9, at every point
where the linearization has a `LinearizationSplitting` (*Sobolev
realization*, below). Every point of a thickened space has one
(`ThickenedMap.linearizationSplitting`). So the definition is the plan's,
read through that theorem. The perturbation term at a point of a thickened
space is the one of *Moving marks*, below.

The structure is that of the point's parameter, `J := Jfam p`, and the
variation of `p` is not in the domain (the docstring of `IsRegularAt`
gives the reasons). This asks more than surjectivity in $(p,u,e)$; at a
regular point the operator with the $p$-direction is onto as well, so the
product model of `GluingHypothesis` over `P = unitInterval` has dimension
`virtualDim hω hF g n β + 1` there, and at the ends the regular points are
those of the atlases for `Jfam 0` and `Jfam 1`.

### Moving marks

In Pardon's Definition 9.2.5 the curve is fixed while $u$ and the
$e_\alpha$ vary, but the extra marks $u^{-1}(D_\alpha)$ move with $u$, and
$\phi_\alpha$ follows them, to a nearby fibre of the chart. The library
keeps this, rather than freezing $\phi_\alpha$: a frozen term leaves out a
finite-rank part of the linearization, and its regular locus is not
Pardon's in general.

- **What the charts must give.** To follow the marks, a chart must be
  universal at its fibres for moving the auxiliary marks on a fixed curve,
  the part of the universality of the Deligne–Mumford family that Pardon
  uses (§9.1): for the curve of `c.fibre b` with its auxiliary marks moved
  a little, there is a nearby base point and an isomorphism to its fibre,
  depending smoothly on the marks, and unique near the identity. This is
  narrower than the universal unfoldings of Robbin–Salamon
  [RobbinSalamon2006], which also cover deformations of the complex
  structure. It is the data `CurveChart.Unfolding c b`: an open
  set `U` of tuples of points of the normalization of `c.fibre b`, around
  the tuple of its auxiliary marks, of distinct points off the flag points
  and the ordered marks; a map `base` from `U` to `c.B`, smooth, with the
  marks' tuple sent to `b`; for each tuple `x ∈ U` an `AuxiliaryIso`
  `iso x` from the curve remarked by `x` to `c.fibre (base x)`, the
  identity at the marks' tuple; and smoothness of
  `(x, z) ↦ c.normalizationLift (base x) (iso x z)` on `U` times the
  normalization off the flag points; and continuity of
  `(x, z) ↦ c.fibreHomeomorph (base x) ⟦iso x z⟧` on all of `U` times the
  normalization, flag points included, which the smoothness does not
  give near a flag point, since it says nothing of how fast the image of
  `z` reaches the node as `x` varies; Pardon has it from the universal
  curve. A `CurveChart` need not have
  unfoldings: pulled back along a smooth homeomorphism of its base whose
  inverse is not smooth, a chart is still a chart, and need not have one
  where the inverse fails to be smooth. A chart with an unfolding at
  every point of its base satisfies the predicate
  `CurveChart.HasUnfoldings c`, and
  `DeligneMumfordHypothesis g n` asks for it only of the charts that its
  covering clause gives: `isUnfoldingCover_univ`, which is `IsUnfoldingCover` for
  the family of all charts, gives for every curve a chart through it with
  `HasUnfoldings`. Pardon has this from the
  universality of the Deligne–Mumford family and the étaleness of its
  charts, which the open-map clause alone does not give. ERRATA entry:
  *The Deligne–Mumford spaces are a hypothesis*. That two unfoldings at
  one point of any chart have the same `base` and `iso` near the marks'
  tuple is not assumed, since it follows from the fields of `CurveChart`
  (`CurveChart.unfolding_eventuallyEq`). At a tuple `x` near the marks'
  tuple, the second `iso x` after the inverse of the first is an
  isomorphism between two fibres, so by `nonempty_hom_fibre_iff` and
  `bijective_fibreIso` it is `fibreIso γ` for some `γ`, and by
  `smul_fibreHomeomorph` the second lift at `(x, z)` is `γ` applied to
  the first. At the marks' tuple both unfoldings are the identity, and
  every `γ ≠ 1` moves the image in `X` of some point `z_γ` of the
  normalization off the flag points: either `γ` moves `b`, or it lies
  in the stabilizer and induces an automorphism other than the identity
  (`stabilizerToAut_eq_iff`), and such points are dense in the fibre.
  The first lift at `(x, z_γ)` moved by `γ` and the second lift there
  are continuous in `x` and `X` is Hausdorff, so they still differ near
  the marks' tuple. As `Γ` is finite, near the marks' tuple only
  `γ = 1` is left, and there the bases and the isomorphisms agree. A
  `CurveChart` itself gets no new field, and neither does `Datum`: the
  atlas is indexed by the data whose chart lies in a given family of
  charts and has `HasUnfoldings` (*Which unfolding*, *Which charts*).
- **Pardon's term.** For unfoldings `w α` at the points `b α` of a
  thickened map `x`, `ThickenedMap.movingPullback x w α e u` is Pardon's
  $\lambda_\alpha(e)(\phi_\alpha,u)$ for a map `u` from the curve
  of `x`: the points of `u⁻¹(D_α)` near the extra marks of `x`, carried by
  `φ α` to the fibre, form a tuple `y ∈ U`, and the term is the pullback
  (`CurveChart.pullback`) along `iso y` after `φ α`. It has the plan's meaning
  only for `u` near `x.u`, where those points are transverse and unique;
  elsewhere it takes the value of the frozen term below, and no statement
  uses it there.
- **The term that `regLocus` uses.** A `Perturbation` has a value at every
  map and is differentiable along every smooth family, which a term that
  means something only near `x.u` is not, since a family may start where
  the marks cannot be followed. Regularity uses only the linearization at
  `(x.u, x.e)`. So `regLocus` uses the `Perturbation`
  `ThickenedMap.regPerturbation x w`, the sum of two terms, each of which
  depends on `u` only through finitely many values:
  - the frozen term, the antilinear parts for `J_p` at `u z` of the
    pullbacks of `e α` along the fixed `φ α`, which depends on `u` through
    `u z`; and
  - the mark term, which depends on `u` through its values `u x_k` at the
    extra marks `x_k` of `x`: in the extended chart of `M` at `x.u x_k`,
    cut off near that point, the displacement of `u x_k` is sent to
    $T_{x_k}C$ by minus the inverse of the isomorphism
    $T_{x_k}C\to T_{x.u\,x_k}M/T D_\alpha$ that transversality gives, so
    that the moved point stays on $D_\alpha$ to first order, and then to
    the derivative, at the marks' tuple and in the direction of the $k$-th
    mark carried by `φ α`, of the pullback of `e α` along `iso` after
    `φ α`; its antilinear part for `J_p` at `u z` is taken. It is linear
    in `e` and vanishes at `u = x.u`.

  Along every smooth family through `(x.u, x.e)` that respects the nodes,
  the derivative at `t = 0` of the sum of the antilinear parts of
  `movingPullback` equals that of `regPerturbation x w`
  (`ThickenedMap.sectionDeriv_movingPullback_eq`), so the two have the
  same linearization and the same regular points: the marks of $u_t$ are
  followed by the implicit function theorem, and the derivative is the
  frozen one plus the motion of the marks, by the chain rule through the
  smoothness of the unfolding.
- **Which unfolding.** `regLocus I` asks for some family of unfoldings at
  which the point is regular. A point where the chart of some `α ∈ I`
  has no unfolding at `b α` is therefore never regular, and if `I ⊆ J`
  with such a datum in `J \ I`, a regular point of `I` could have
  preimages in the footprint of `J` outside `regLocus J`, against Tau
  Ceti's field `mem_regLocus_of_footprintMap_mem`. So the atlas is
  indexed only by data whose chart satisfies `HasUnfoldings`, and
  `GluingHypothesis` speaks only of sets of such data; then every point
  has a family of unfoldings. These data are further restricted to a
  family of charts (*Which charts*). The covering argument keeps
  working, since that family is asked to cover with charts that have
  unfoldings (`IsUnfoldingCover`). By
  `CurveChart.unfolding_eventuallyEq`, any two families give the same terms
  near `x.u`, so the point is then regular for all of them
  (`mem_regLocus_iff_forall`). Isomorphic thickened maps have the same
  points `b α`, so the same unfoldings serve both, and the action of
  $\Gamma_I$ composes them with `CurveChart.fibreIso`, which gives
  `act_mem_regLocus`.
- **The splitting and the gluing hypothesis.** In
  `ThickenedMap.linearizationSplitting`, `point` is the extra marks of all
  data and `K` is the dependence on $\dot e$ through the frozen term plus
  the derivative of the mark term; `D i` collects $\bar\partial_J$ and the
  frozen term's dependence on `u z`. The regular loci of
  `GluingHypothesis` are those of `regLocus`, so the hypothesis is stated
  for this term, for sets of data of `UnfoldableDatum 𝒰` (*Which
  charts*).

### Which charts

`HasUnfoldings` asks for an unfolding at each point of the base
separately, and nothing ties the unfoldings at nearby points together.
That is not enough for the gluing hypothesis (#21934). Pull a genuine
chart back along a smooth homeomorphism of its base whose inverse is
not smooth, chosen so that moving the auxiliary marks on a fixed curve
still determines the new base point smoothly, point by point: the
result is a `CurveChart` with `HasUnfoldings`. But the derivative of
the base of its unfoldings in the marks need not stay bounded as the
base point varies. The mark term of `regPerturbation` carries that
derivative, so the linearization jumps: in the example of #21934
(genus 0, four marks, degree one in $\mathbb P^1$) regular points are
limits of points that are not regular, so `isOpen_regLocus` fails, and
the product charts that the second and third fields ask for fail too,
already for two such data. So `GluingHypothesis`, stated for all data
whose charts have unfoldings, is false, and every theorem that took it
would be vacuous.

- **The family of charts.** The atlas, the gluing hypothesis and the
  milestone theorems take a family
  `𝒰 : ∀ r, Set (CurveChart g n r)` as an argument, and are indexed by
  `UnfoldableDatum 𝒰`, the data whose chart lies in `𝒰` and has
  unfoldings. The covering argument needs, for every curve, a chart of
  `𝒰` with unfoldings through it: this is the `Prop`
  `StableMap.IsUnfoldingCover 𝒰` of `DeligneMumford.lean`, a further
  hypothesis of the milestone theorems. The homeomorphism axiom also asks
  that the charts of `𝒰` be universal for remarked fibres of any chart,
  `StableMap.HasTransitions 𝒰` of `StableMap/Transition.lean` (*`Gromov.lean`*,
  *The homeomorphism axiom*, step 4). Nothing else is asked of `𝒰`.
- **Why the hypotheses hold.** Take for `𝒰 r` the charts given by the
  orbifold charts of $\overline{\mathcal M}_{g,n+r}/S_r$ with the
  pullback of the universal curve: those of Pardon's Definition 9.2.1,
  item (iv), which the plan's item `KS994` takes as item 4 of the
  thickening data. These are charts in the sense of `CurveChart`
  (*`DomainCurve.lean`*), they cover, and they have unfoldings by the
  universality of the family, so `IsUnfoldingCover 𝒰` holds (the
  argument of the ERRATA entry *The Deligne–Mumford spaces are a
  hypothesis* for the covering clause). For `HasTransitions 𝒰` the
  universality of the Deligne–Mumford family is not enough by itself:
  it concerns holomorphic families, while the source chart is only a
  continuous family of curves, and continuity at the nodes is a further
  point. The argument, from adamtopaz's note on #22038, runs as follows.
  (1) Near the centre, fix an order of the new marks, and transport it to
  the auxiliary marks of the target fibre by `ψ₀`; choose finitely many
  further points in the smooth part of the central source fibre, enough
  to make each component stable and to kill every automorphism of the
  central curve, and extend them to disjoint local sections of the
  smooth locus. (2) The class of the marked and rigidified source fibre
  in the moduli space of curves with these labelled marks is continuous
  in `(b, y)`, by the argument for the continuity of classifying maps:
  convergence on compact sets away from the nodes and the model
  `zw = t` at them ([RobbinSalamon2006], §13, in the account of that
  note; not read for this design). (3) On the target, the map from the
  base together with the same number of points of the smooth part of the
  fibre to that moduli space is continuous, and injective near the
  transported centre: two points with the same class differ by an
  element of the chart's group (`nonempty_hom_fibre_iff`,
  `bijective_fibreIso`), and no non-trivial element fixes the
  rigidified tuple near the centre. Near a curve without automorphisms
  the moduli space is a manifold of the dimension of the source of this
  map, so invariance of domain gives a continuous local inverse.
  (4) Composing it with (2) gives the map to the target base and, by
  uniqueness of the isomorphism of rigidified curves, the arrows, equal
  to `ψ₀` at the centre; the extra points are then forgotten, which
  contracts no component. (5) Adding one more labelled point and
  repeating (2)–(4) shows that the image of a point of the total space is
  continuous away from the nodes and the marks. (6) At a node or a mark,
  separate the finitely many special points of the central target fibre
  by small neighbourhoods; properness of the projection keeps the rest of
  nearby target fibres away from them, and by (5) and connectedness of
  the slices of a small neighbourhood of the source point (discs, or
  the slices of the model `zw = t`) its image stays in the neighbourhood
  of the right special point. The data of `UnfoldableDatum 𝒰`
  are then Pardon's thickening data, and the thickened spaces and their
  regular loci are his (*Regular locus*, *Moving marks*), so the fields
  of `GluingHypothesis 𝒰` are his Proposition 9.2.6, proved in his
  Appendix B. On such a chart the marks move by a smooth map of the
  orbifold chart, jointly in the base point, which is what the example
  lacks; a chart of the example is not a chart of the orbifold, since
  the map from its base to the orbifold is a homeomorphism but not a
  diffeomorphism, so it is not in `𝒰`.
- **Other routes.** A condition on a single chart that is stronger than
  `HasUnfoldings`, such as unfoldings that are smooth jointly in the
  base point, does rule out the example, but the gluing proposition
  would then have to hold for every chart with that condition, which no
  source proves, and the condition says nothing of the directions that
  change the complex structure or smooth the nodes. The parameter
  `𝒰` assumes the proposition only where Pardon proves it. Shrinking the
  regular locus to its interior does not help either, since the product
  charts already fail (#21934).

### Sobolev realization

The vertical linearization of `Linearization.lean` is defined along
families, so it has no Sobolev extension of its own: the field
`Perturbation.exists_linearMap_sectionDeriv_eq` gives a linear map in the
variation, with no bound. Also, the derivative of $\eta$ alone is read in
the chart of $M$ at $u_0(z)$, so it changes with that chart; only its sum
with the derivative of $\bar\partial_J$ is intrinsic, and only at a zero.
So `Perturbation` stays as it is (no refactor), and the Sobolev statements
take, at the point $(u_0,e_0)$, the data
`LinearizationSplitting G d η u₀ e₀ hu₀` (`hu₀`: $u_0$ smooth on each
component), which write the linearization on realized pairs as
$$(\xi,\dot e)\mapsto D_i\,\xi|_{C_i}+K\bigl((\xi(x_j))_j,\dot e\bigr)
\quad\text{on }C_i,$$
an elliptic part plus a finite-rank part. This is the form of Pardon's
terms: $D_i$ collects $\bar\partial_J$ and the dependence of $\eta$ on
$u(z)$, and $K$ the dependence on $e$ and, through the extra marks
$u^{-1}(D_\alpha)$, on the values of $\xi$ at finitely many points.

- **Bundles and operators.** On the component $C_i$ the map
  `f i : C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯` is $u_0$ restricted (from `hu₀`), and
  `V i := (J.pullbackComplexStructure (f i)).Fiber` is Tau Ceti's complex
  bundle $f_i^*(TM,J)$, with complex model fibre `G`,
  `[Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]`. `D i` is a real
  Cauchy–Riemann operator on `V i` (`TauCeti.IsRealCauchyRiemannOperator`)
  that is smooth (`ContMDiffCovariantDerivativeOn G ∞ (D i) univ`), the two
  hypotheses of Tau Ceti's realizations. Tau Ceti's
  `TauCeti.linearizedCauchyRiemannOperator (f i) J` is one only where `f i`
  is pseudoholomorphic, which a zero of the thickened equation need not be.
- **The finite-rank part.** A finite set `point : Finset (Σ i, C i)`, and
  for each `i` a linear map `K i` from
  `(∀ x : point, TangentSpace I (u₀ x)) × E` to the smooth `V i`-valued
  one-forms on `C i` whose values are `(0,1)`-forms (`isZeroOneForm`), so
  into `TauCeti.smoothZeroOneSections G (V i)`. The parameter space is
  finite-dimensional in every Sobolev statement (`[FiniteDimensional ℝ E]`),
  as the spaces $E_\alpha$ of the thickening data are.
- **Spaces.** The components are finitely many (`[Fintype ι]`), compact and
  Hausdorff, and so are the flags (`[Finite Flag]`). On each component one
  takes any finite bundle atlas `A i : TauCeti.FiniteBundleAtlas ℂ (C i) G (V i)`
  (one exists, `TauCeti.FiniteBundleAtlas.nonempty`). The measure is
  `volume` on ℂ, the one of Tau Ceti's Morrey embedding over surfaces and
  of `TauCeti.smoothZeroOneSectionsToSobolev`. Order $k+1\ge1$ is
  `TauCeti.SobolevSection (A i) volume p (k + 1)`, and the forms of order
  $k$ are `TauCeti.zeroOneSobolevSections (A i) volume p k`, the spaces of
  `TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`; the plan's order $k$
  is `k + 1` here. Domain and codomain are products over the components.
- **Nodes.** For $2<(k+1)p$ every section of order $k+1$ is continuous
  (`TauCeti.SobolevSection.HasContinuousRepresentatives.of_two_lt_mul`) and
  evaluation at a point is continuous (`TauCeti.SobolevSection.evalL`).
  The domain is the closed subspace of pairs (sections, $\dot e$) whose
  sections take equal values at the two points of each flag, compared in
  `E'`, which is every tangent space of $M$ by definition; it has finite
  codimension, at most `Nat.card Flag * Module.finrank ℝ E'`.
- **Where splittings come from.** At a zero of $\bar\partial_J$ with
  $e_0=0$, the derivative of $\eta$ in $u$ vanishes, since $\eta$ is
  linear in $e$: `LinearizationSplitting.ofDelbarEqZero` takes `D i` to be
  Tau Ceti's `linearizedCauchyRiemannOperator (f i) J`, `point` empty and
  `K i (_, ė) = η u₀ ė` on `C i`, from the comparison of the linearization of
  $\bar\partial_J$ with Tau Ceti's operator (#19138). This is the case of
  Pardon's Lemma 9.2.9. At a point of `thickened I`,
  `ThickenedMap.linearizationSplitting` builds one for the perturbation of
  its data, with `point` the extra marks: `D i` is the linearization minus `K`,
  which is smooth because at a zero it can be read in one chart of $M$
  near each point, as in McDuff–Salamon [McDuffSalamon2012], Proposition
  3.1.1.

### Divisors

A compact codimension-two submanifold with boundary $D\subset M$ is given
by the sets $D$ and $\partial D$, for which a smooth embedding
$\iota\colon N\to M$ exists of a compact manifold `N : Type`, modelled on
any model with corners (Mathlib's half-space has no dimension zero), of
dimension $2m-2$ if it is nonempty, with $D=\iota(N)$ and
$\partial D=\iota(\partial N)$ (`StableMap.Divisor`); the embedding is
not part of the data. An empty `N` may have a model of any dimension, so
the empty set is a divisor for every $m$, $m=0$ included, where a
$0$-manifold has no codimension-two submanifold but the empty one.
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
- `moduli Jfam g n β`, the isomorphism classes of that groupoid
  (an abbreviation for `CategoryTheory.Groupoid.IsoClasses`), the set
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
  isomorphism (an abbreviation for `CategoryTheory.ObjectProperty.IsoClasses`
  of `IsStableDomainCurve g`). Since an
  `AuxiliaryIso` may permute the auxiliary marks, this is
  $\overline{\mathcal M}_{g,n+r}/S_r$ as a set, and $\overline{\mathcal
  M}_{g,n}$ for `r = 0`. Stability is combinatorial, as for
  Deligne–Mumford and Knudsen, and not the finiteness of
  `TauCeti.NodalGluing.AuxiliaryAut.ordered`: in every genus the
  equivalence of the two needs analytic input, uniformization in genus
  0 and 1 and the Hurwitz finiteness theorem in higher genus. Tau
  Ceti has both (`Diffeomorph.finite_fixingSubgroup_iff_eulerChar_lt`),
  so the library has the equivalence for every prestable domain, and a
  stable curve has finitely many automorphisms without
  `DeligneMumfordHypothesis g n`.
- `CurveChart g n r`: the data of item 4 of the thickening data. A
  manifold `B` of real dimension $6g-6+2(n+r)$ with a smooth action of a
  finite group; a family over `B` of stable curves of type $(g, n+r)$,
  given by a Hausdorff total space that is a smooth manifold off the
  nodes, mapping properly onto `B`, whose fibre over `b` is the glued curve of a curve
  `fibre b`, with the complex structures of the fibres smooth in `b`.
  At each node the family has the local model of a smoothed node
  (`NodalCurveFamily.exists_nodeChart`, in `StableMap/NodalCurveFamily.lean`,
  with `nodeModel` of `StableMap/NodeChart.lean`): over an open
  set $V$ of `B`, a neighbourhood of the node is homeomorphic to
  $\{(b,z,w) : b\in V,\ |z|<1,\ |w|<1,\ zw=t(b)\}$ for a smooth
  $t\colon V\to\mathbb C$, with the node at $z=w=0$, by a map whose
  coordinates $z,w$ are smooth off the nodes and holomorphic on the
  fibres, as for the universal curve over $\overline{\mathcal M}_{g,n}$.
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
  `classify` of all charts. Because of the local model at the nodes, the
  fibres of a chart near a point converge to the fibre there as curves
  converge in $\overline{\mathcal M}_{g,n+r}$: smoothly away from the
  nodes, with each node smoothed by a neck $zw=t$. So every `classify` is
  continuous for the Deligne–Mumford topology, and since the orbifold
  charts of $\overline{\mathcal M}_{g,n+r}/S_r$ with their universal
  families are charts here, the final topology is that topology.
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
- `DeligneMumfordHypothesis g n`, which moves to `DeligneMumford.lean`,
  where its covering clause also gives unfoldings (*Moving marks*): for
  every `r`, every
  point of `curveModuli g n r` is in the range of `classify` of some
  chart; for every chart, `classify` is an open map, and hence induces a
  homeomorphism from the quotient of `B` onto its range; and
  `curveModuli g n 0` is compact and Hausdorff, and `forgetStabilize`
  is continuous. The topology and the open-map clause concern every
  chart, and they hold for the Deligne–Mumford spaces only because each
  chart has all of these: the dimension of `B`, a total space whose
  fibres carry the curves `fibre b` holomorphically, the local model at
  the nodes, marks that are smooth sections, and an action that lifts to
  the total space. If the marks were only required pointwise, a trivial
  family with one mark moved by an arbitrary bijection of `B` would be a
  chart, and the topology would not be Hausdorff. Without the local
  model, one fibre of a chart could be changed by collapsing two disjoint
  compact sets in it (a subcurve with one further point, and a pair of
  points), leaving a chart whose fibre there is another stable curve of
  the same type and whose other fibres are unchanged; the two classifying
  maps would then agree off one point and differ at it, against the
  Hausdorff clause, and the same change makes the range of a chart
  through the new curve fail to be open (#20120, worked out for
  $g\ge2$, $n\ge3$). With the local model, the hypothesis holds of the
  Deligne–Mumford spaces, by an argument checked in #20246 and given in
  the entry of `ERRATA.md`, though not published in this form. Each `classify` is continuous for the
  classical topology: away from the node charts the family is smoothly
  trivial near a point, and cutting each neck $zw=t$ along
  $|z|=|w|=\sqrt{|t|}$ gives the deformations of [RobbinSalamon2006],
  Definitions 16.2–16.3, so the fibres converge by Theorem 16.6 there.
  Each `classify` is open by invariance of domain on the coarse space,
  with no lift of the chart to an orbifold chart $V/G$: by
  `nonempty_hom_fibre_iff` and `bijective_fibreIso`, `classify` is
  injective near a point whose stabilizer has least order nearby, and
  the order of a stabilizer is that of the automorphism group of the
  image; such a point maps to the dense connected manifold $R$ of curves
  whose automorphisms are those of the generic curve of $V/G$, since
  otherwise an open set of the base would inject into a fixed space of
  smaller dimension; `classify` is open over $R$, and a compact ball
  about any point, whose boundary misses the orbit of the point, has an
  image that contains $R$ and hence $V/G$ once $V/G$ misses the image of
  its boundary. The base is Hausdorff since the projection is proper and
  onto. So the topology given by all charts is the classical one, and
  the open-map clause holds. The covering clause holds with the
  orbifold charts, which have unfoldings by the universality of the
  Deligne–Mumford family ([RobbinSalamon2006], §§5–6, [Pardon2016],
  §§9.1–9.2); compactness and the Hausdorff property are
  [RobbinSalamon2006], Theorem 6.6 and Corollary 2.13; and forgetting a
  mark and stabilizing is the projection of the universal curve
  ([Pardon2016], §9.1), so `forgetStabilize` is continuous.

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

The Sobolev statements are in `Sobolev/Basic.lean` and
`Sobolev/Regularity.lean`, since this file is close to the limit of 1500
lines.

### `Sobolev/Basic.lean`

The Sobolev realization of the linearization (*Sobolev realization*,
above) and its Fredholm property. Imports `VerticalLinearization.lean`,
the comparison of #19138 and Tau Ceti's
`Geometry/Manifold/VectorBundle/Sobolev/CauchyRiemann/`.

- `LinearizationSplitting G d η u₀ e₀ hu₀`: a structure with fields `D`,
  `isRealCauchyRiemannOperator`, `contMDiffCovariantDerivativeOn`,
  `point`, `K`, `isZeroOneForm` and `linearization_eq`: along every smooth
  family through `(u₀, e₀)` that respects the nodes,
  `linearization η u e ⟨i, y⟩` is `fiberEquiv` of `D i` applied to the
  variation on `C i`, at `y`, plus `K i` of the values of the variation at
  the points and of `deriv e 0`, at `y`.
- `LinearizationSplitting.ofDelbarEqZero G (h : ∀ z, delbar J u₀ z = 0)
  (hη : ∀ i e, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v ↦
    (⟨u₀ ⟨i, v.proj⟩, η.toFun u₀ ⟨i, v.proj⟩ e v.snd⟩ : TangentBundle I M)) :
  LinearizationSplitting G d η u₀ 0 hu₀`, for `[I.Boundaryless]`.
- In `Sobolev/NodeSubspace.lean`, which this file imports:
  `sobolevDomain E A p k d hkp`, for
  `hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p`: the submodule of
  `(∀ i, SobolevSection (A i) volume p (k + 1)) × E` of the pairs whose
  sections agree at the nodes; `isClosed_sobolevDomain`.
- `LinearizationSplitting.sobolevL S A p k hkp :
  sobolevDomain E A p k d hkp →L[ℝ] ∀ i, zeroOneSobolevSections (A i) volume p k`,
  `(w, ė) ↦ fun i ↦ sobolevSuccL (D i) (w i) + K i (evaluations of w, ė)`,
  with `K`'s smooth forms read as Sobolev forms
  (`TauCeti.SobolevSection.ofContMDiffSection`); `sobolevL_apply`, and
  agreement with the linearization on realized pairs
  (`sobolevL_ofContMDiffSection`).
- `isFredholm_sobolevL [Finite ι] [Finite Flag] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) (hkp) :
  (S.sobolevL A p k hkp).IsFredholm` (Mathlib's
  `ContinuousLinearMap.IsFredholm`); the plan's $W^{1,p}\to L^p$, $p>2$, is
  `k = 0`. It is the product of Tau Ceti's `isFredholm_sobolevSuccL`
  (`TauCeti.Analysis.Fredholm.Pi`) on the sections, zero on `E`, composed
  with the inclusion of the node subspace, which is Fredholm as a closed
  subspace of finite codimension (`Submodule.isFredholm_subtypeL`,
  `ContinuousLinearMap.IsFredholm.comp`), plus the finite-rank part `K`
  (`ContinuousLinearMap.IsFredholm.add_hasFiniteRange`).
- `exists_finite_span_cokernel (hp : 2 < p) (hp_top : p ≠ ⊤)
  (Z : Set (Σ i, C i)) (hZ : Z.Finite)`: a `Finset` of families
  `∀ i, smoothZeroOneSections G (V i)` whose supports (`tsupport`) on each
  `C i` miss `Sigma.mk i ⁻¹' Z`, and whose Sobolev forms span a complement
  of the range of `S.sobolevL A p 0 _`: the range and their span together
  are everything. Taking for `Z` the points of the nodes and the marks
  gives forms supported away from them. Proof: the range is closed of
  finite codimension, and forms supported away from a finite set are
  dense in $L^p$, by `TauCeti.denseRange_smoothZeroOneSectionsToSobolev`
  and cut-offs near the points.

These are the analytic inputs of Pardon's Lemma 9.2.9.

### `Sobolev/Regularity.lean`

Imports `Sobolev/Basic.lean`.

- `LinearizationSplitting.isRegularAt_iff_surjective_sobolevL (A) (p) (k)
  (S : LinearizationSplitting G d η u₀ e₀ hu₀) (hp : 1 < p) (hp_top : p ≠ ⊤)
  (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p)
  (h0 : ∀ z, delbar J u₀ z + η.toFun u₀ z e₀ = 0)
  (hn : ∀ f, u₀ (fstPoint d f) = u₀ (sndPoint d f)) :
  IsRegularAt d η u₀ e₀ ↔ Function.Surjective (S.sobolevL A p k hkp)`,
  for finitely many components and nodes and `M` σ-compact, Hausdorff and
  boundaryless with finite-dimensional model. From
  `isRegularAt_iff` and `isRealizedAt_of_contMDiff`: smooth range regularity
  (`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiffSection_of_sobolevL_eq_ofContMDiffSection`
  and its version of order `k + 1`,
  `exists_contMDiffSection_of_sobolevSuccL_eq_ofContMDiffSection` in the
  library's `Sobolev/CauchyRiemann/HigherOrder.lean`) gives one
  direction, since `K` has smooth values; the closed range and the density
  of smooth forms
  (`TauCeti.dense_ofContMDiffSection_zeroOneSobolevSections`) give the other.

### `Thickening/Basic.lean`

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
  `Datum` and `CurveChart.pullback` are in `Thickening/Datum.lean`.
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
  `TauCeti.kuranishiZeroSet`, and their lemmas
  (`kuranishi_act`, `kuranishi_footprintMap`, `footprintMap_self`,
  `footprintMap_footprintMap`, `range_footprintMap`), named as Tau Ceti's
  fields so that `ImplicitAtlas.lean` fills them directly. `footprintMap`
  and its lemmas are in `Thickening/FootprintMap.lean`, and `kuranishi_act`
  is in `Thickening/Action.lean`; the topologies,
  `isEmbedding_graph`, `t2Space_thickened`, `act` and the continuity of
  `kuranishi` are in `Thickening/Topology.lean`.
- `thickened.param I : thickened Jfam g n β I → P`, the parameter of a
  class (`ObjectProperty.IsoClasses.lift` of `x.p`), in `Thickening/Topology.lean`, with
  `param_mk`, `param_act` (the action keeps it), `param_footprintMap`
  (footprint maps keep it) and `continuous_param`: for `I ≠ ∅` the first
  coordinate of `graph`, for `I = ∅` by `continuous_moduli_iff` and
  `param_footprintMap`. The boundary of a thickened space over a set of
  boundary parameters is its preimage (`Gromov.lean`, `ImplicitAtlas.lean`).

### `DeligneMumford.lean`

Imports `DomainCurve.lean`. `DeligneMumfordHypothesis` and its lemmas move
here from `DomainCurve.lean`, which is close to the limit of 1500 lines.

- `CurveChart.Unfolding c b` (*Moving marks*), with `base`, `iso`, the
  curve remarked by a tuple, the smoothness of the lift, and the joint
  continuity of the image in the total space, flag points included
  (`continuous_fibreHomeomorph_iso`).
- `CurveChart.unfolding_eventuallyEq`: for two unfoldings at one point
  `b` of any chart, eventually near the marks' tuple the two `base`
  agree and the two `iso` agree (after the `eqToHom` that the first
  equality gives); a theorem from the fields of `CurveChart`, with the
  proof of *Moving marks*, and no hypothesis.
- `CurveChart.HasUnfoldings c`: an unfolding at every point of the base.
- `DeligneMumfordHypothesis g n`, with `isUnfoldingCover_univ :
  IsUnfoldingCover fun _ ↦ Set.univ` giving, through every curve, a
  chart with `HasUnfoldings`, and otherwise the clauses of *Decisions*.
- `StableMap.IsUnfoldingCover (𝒰 : ∀ r, Set (CurveChart g n r)) : Prop`
  (*Which charts*): for every `r` and every `x : curveModuli g n r` there
  are `c ∈ 𝒰 r` with `c.HasUnfoldings` and `b : c.B` with
  `c.classify b = x`.

### `Thickening/Regular/`

The perturbation term of a thickened map and the regular locus. Imports
`Thickening/Basic.lean`, `InhomogeneousPerturbation.lean`, `DeligneMumford.lean`,
`PerturbationDeriv.lean` and the library's
`Geometry/Symplectic/Manifold/AlmostComplex/Inhomogeneous/Basic.lean`.

- `ThickenedMap.movingPullback`, a plain function of the map, in
  `Regular/MovingPullback/Basic.lean`, and `ThickenedMap.regPerturbation` and
  its two terms, as `Perturbation`s (*Moving marks*): the frozen term in
  `Regular/Basic.lean`, the mark term and `regPerturbation` in
  `Regular/MarkTerm/Basic.lean`. `ThickenedMap.sectionDeriv_movingPullback_eq`
  is in `Regular/RegPerturbationDeriv.lean`, which imports
  `Regular/MarkTerm/Basic.lean`.
- `regLocus I`: trivial automorphism group and `IsRegularAt` for
  `regPerturbation x w`, for some unfoldings `w`, with `J := Jfam p`
  (Definition 9.2.5); `mem_regLocus_iff_forall`, `act_mem_regLocus`.
  Milestone line for the regular locus.

### `Sobolev/Thickening.lean`

Imports `Sobolev/Basic.lean` and the files of `Thickening/Regular/`.

- `ThickenedMap.linearizationSplitting`: at a point of `thickened I`, a
  `LinearizationSplitting` of `regPerturbation x w`, the perturbation
  that `regLocus I` uses, with `point` the extra marks (*Sobolev
  realization*, *Moving marks*). With
  `isRegularAt_iff_surjective_sobolevL` it reads `regLocus I` as the plan's
  $W^{k,p}$ condition.

### `Gromov.lean`

The properties of the Gromov topology, and the hypotheses. Imports
the files of `Thickening/Regular/` and `Thickening/Unfoldable.lean`.

- `isOpen_range_footprintMap`, `isQuotientMap_footprintMap`: Pardon's
  homeomorphism axiom, for `h : A ⊆ B` whose data of `B \ A` have their
  charts in `𝒰`, under `HasTransitions 𝒰` and
  `TamesSmoothFamily ω IP Jfam`, which step 1 uses for the smoothness of
  `Jfam`; *The homeomorphism axiom*, below, gives the route.
  Their steps up to `PresentedMap.exists_transition_newMarkingIso` are in
  the new file `Thickening/FootprintHomeomorph.lean`, which imports
  `Thickening/FibreRegularity.lean`, `Thickening/Restrict.lean` and
  `StableMap/Transition.lean` and needs no regular locus, so that this
  file stays small; `thickened.exists_extend`, the later steps and the
  two theorems are in `Thickening/FootprintSection.lean`, which imports
  it. `ImplicitAtlas.lean` applies them to `↑I ⊆ ↑J` for
  `I J : Finset (UnfoldableDatum 𝒰)`, through
  `unfoldableFootprintMap`.
- `nhds_hasBasis_graph`: the agreement with Pardon's neighbourhood base.
  Its inclusion that needs analysis is
  `exists_graphSet_subset_of_mem_nhds`, in `Thickening/OfGraphDatum.lean`;
  *Every Gromov neighbourhood contains one of Pardon's sets*, below,
  gives the route.
- `CompactnessHypothesis Jfam g n β` (*Decisions*).
- **The index type of the atlas**, in `Thickening/Unfoldable.lean`, which
  imports `Thickening/Topology.lean` and `Thickening/Regular/RegLocus.lean`:
  for `𝒰 : ∀ r, Set (CurveChart g n r)`, `UnfoldableDatum 𝒰 :=
  {α : Datum g n // α.chart ∈ unfoldableCharts 𝒰 α.r}`, where
  `StableMap.unfoldableCharts 𝒰 r := {c ∈ 𝒰 r | c.HasUnfoldings}`
  (`DeligneMumford.lean`)
  (*Which unfolding*, *Which charts*), with
  `f := Function.Embedding.subtype _` and, for
  `I : Finset (UnfoldableDatum 𝒰)`, `↑I := I.map f`. The atlas and
  `GluingHypothesis` use the same data, so `ImplicitAtlas.lean` needs no
  conversion:
  - the thickened spaces `thickened Jfam g n β ↑I` themselves (no new
    type) and their regular loci `regLocus Jfam β ↑I`;
  - the obstruction spaces lifted to `Type 1`, the universe of the index
    type, the thickened spaces and `moduli`, since the orientation sheaves
    of `Topology/ImplicitAtlas/OrientationSheaf.lean`, `Topology/ImplicitAtlas/OverlapOrientation.lean` and
    `Topology/ImplicitAtlas/VirtualOrientationSheaf.lean` ask for all of them
    in one universe while `Datum.E` is in `Type`:
    `UnfoldableDatum.E α := ULift.{1} α.val.E`, with Mathlib's
    `ULift.normedAddCommGroup`, `ULift.normedSpace` and
    `Module.Finite.ulift`, and `UnfoldableDatum.ρ α`, the representation
    `α.val.ρ` carried across `ULift.moduleEquiv`
    (`α.val.ρ.transport ULift.moduleEquiv.symm`, Tau Ceti's `Representation.transport`);
  - `liftKuranishi J α : thickened Jfam g n β J → ULift.{1} α.val.E`, for
    `J : Finset (Datum g n)` and `α : J`, `ULift.up ∘ kuranishi J α`, with
    `kuranishiZeroSet_liftKuranishi`: its zero sets are those of
    `kuranishi`;
  - the Kuranishi maps and actions of the atlas are Tau Ceti's
    relabellings `TauCeti.ImplicitAtlas.relabelKuranishi f liftKuranishi`
    and `TauCeti.ImplicitAtlas.relabelAct f act`
    (`Topology/ImplicitAtlas/Subatlas.lean`), with no new name;
  - `unfoldableFootprintMap (h : I ⊆ J)`, of the same form as Tau Ceti's
    private `relabelFootprintMap`: `footprintMap (Finset.map_subset_map.2 h)`
    composed with the `Homeomorph.setCongr` of
    `kuranishiZeroSet_relabelKuranishi` and
    `kuranishiZeroSet_liftKuranishi`, which identify
    `kuranishiZeroSet (relabelKuranishi f liftKuranishi) I J` with
    `kuranishiZeroSet kuranishi ↑I ↑J`.

  Each new definition comes with the lemma that unfolds it, and the lemmas
  of `Thickening/Basic.lean` that Tau Ceti's fields ask for are transferred to
  these data.
- `GluingHypothesis 𝒰 Jfam bdP d β : Prop` (*Decisions*, *Which
  charts*), for a family of charts `𝒰`,
  `[TopologicalSpace P]`, a set `bdP : Set P` of boundary parameters and
  the dimension `d : ℤ` as an argument; `ImplicitAtlas.lean` takes it with
  `bdP := ∅` and `d := virtualDim hω hF g n β` for `P = PUnit`, and with
  `bdP := {0, 1}` and `d := virtualDim hω hF g n β + 1` for
  `P = unitInterval` (*Regular locus*), so `virtualDim` stays there. The
  boundary of `thickened Jfam g n β ↑J` is `thickened.param ↑J ⁻¹' bdP`.
  For `I J : Finset (UnfoldableDatum 𝒰)` its fields are:
  - `isOpen_regLocus : ∀ I, IsOpen (regLocus Jfam β ↑I)`;
  - `exists_openPartialHomeomorph`: for `h : I ⊆ J` and
    `x : kuranishiZeroSet (relabelKuranishi f liftKuranishi) I J` with
    `unfoldableFootprintMap h x ∈ regLocus Jfam β ↑I` and
    `thickened.param ↑J x.val ∉ bdP`, there are `N : ℕ` with
    `(N : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ)`
    and `e : OpenPartialHomeomorph (thickened Jfam g n β ↑J)
    (EuclideanSpace ℝ (Fin N) × ((α : ↥(J \ I)) → UnfoldableDatum.E α))`
    with `x.val ∈ e.source`, `∀ y ∈ e.source, thickened.param ↑J y ∉ bdP`,
    and `∀ y ∈ e.source,
    (e y).2 = kuranishiSdiff (relabelKuranishi f liftKuranishi) I J y`;
  - `exists_openPartialHomeomorph_halfSpace`: under the same hypotheses
    but with `thickened.param ↑J x.val ∈ bdP`, there are `N : ℕ` with
    `(N + 1 : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ)`
    and `e : OpenPartialHomeomorph (thickened Jfam g n β ↑J)
    (EuclideanHalfSpace (N + 1) × ((α : ↥(J \ I)) → UnfoldableDatum.E α))`
    with `x.val ∈ e.source`,
    `∀ y ∈ e.source, thickened.param ↑J y ∈ bdP ↔ (e y).1.val 0 = 0`, and
    the same last clause.

  These are Tau Ceti's fields `isOpen_regLocus` and
  `exists_openPartialHomeomorph` for these data, with the case split on
  the parameter of `x` in place of Tau Ceti's disjunction. For
  `bdP = ∅` the second field never applies, and the first, without its
  clause on `bdP`, is the field of `TauCeti.ImplicitAtlas`; for
  `bdP = {0, 1}` the two give the two cases of the field of
  `TauCeti.ImplicitAtlasWithBoundary` (the first with
  `Set.disjoint_left`). The orientation part of Pardon's proposition is
  `OrientationData` of `Topology/ImplicitAtlas/OrientationData.lean`
  (*Decisions*).

**The homeomorphism axiom.** Pardon's Step 1 gives openness and the
quotient property in a sentence each, from the stability of transverse
intersections and the étaleness of orbifold charts. The library proves
them for `A ≠ ∅` in steps 1–5 and reduces `A = ∅` to that case in step
6. Throughout, `thickened A` has the topology of *Topologies*: induced by
`graph` for `A ≠ ∅`, the final topology of the footprint maps from one
datum for `A = ∅`. `curveModuli g n r` has the library's final topology
of all `classify` maps, the one in which `CurveChart.continuous_classify`
and the open-map clause `isOpenMap_classify` hold; no step uses another
topology on curves, and smoothness in the base of a chart enters only
through the coefficients of the equation in step 1, where nothing is
differentiated in the base.

1. **Where closeness in `C¹` comes from.** The graph topology controls
   the images of the maps, which gives closeness in `C⁰` and nothing more
   (step 2). Closeness of derivatives near a point off the nodes is
   elliptic regularity for the thickened equation, with the complex
   structure of the domain moving along the chart. Pardon proves it in
   the proof of his Proposition B.11.5 ([Pardon2016]), by the
   Gromov–Schwarz lemma, bootstrapping and Arzelà–Ascoli, along his
   gluing construction. The library proves it instead through
   trivializations of the charts, as the theorem
   `PresentedMap.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport`,
   for `Jfam` the frozen family `K.freezeSmooth` of a smooth family `K`
   (`hJ`, a consequence of `TamesSmoothFamily ω IP Jfam`), with the
   parameter space `P` a manifold with model `IP`, `I.Boundaryless`, and
   `M` pseudo-metrizable. It takes no hypothesis on the charts of the
   data of `A`: no smoothness beyond the fields of `CurveChart` (below)
   and no metrizability of their total spaces (the first countability
   of presented maps, below). Neither do steps 2–5, so step 6 applies
   those steps to `{α}` for every datum `α`.
   What the analysis needs of a chart is that the lift of the
   normalization of a fibre be smooth off the flag points, and the
   fields of `CurveChart` say only that it is differentiable with
   complex linear differential. That is enough, for every chart:
   `CurveChart.contMDiffAt_normalizationLift`, in
   `StableMap/NormalizationLift.lean`, for `b : c.B` and `z` off the flag
   points, with no unfolding. Read in a trivialization `σ`
   (`NodalCurveFamily.exists_fibreChart`, in the list below), the fibre
   coordinate `ζ z' = (σ.symm (c.normalizationLift b z')).2` has,
   near `z`, a differential that is complex linear from `i` to the fibre
   structure `j_b` read in `σ`, which is smooth on the slice of the
   source of `σ` over `b` and squares to `−1`
   (`NodalCurveFamily.contDiffOn_verticalStructureInChart`,
   `NodalCurveFamily.verticalStructureInChart_apply_apply`). Tau Ceti's
   `TauCeti.Beltrami.exists_centered_smooth_isothermal_chart` gives a
   chart `e` at `ζ z`, smooth with smooth inverse, whose differential
   takes `j_b` to `i`. Then `e ∘ ζ` is real differentiable near `z` with
   differential commuting with `i`, so holomorphic there
   (`TauCeti.mdifferentiableAt_iff_mvfderiv_ofComplexManifold_apply`, as
   in `CurveChart.injective_verticalDeriv`), hence smooth (Tau Ceti's
   `TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt`), and
   `ζ = e.symm ∘ (e ∘ ζ)` near `z` is smooth; as `σ` is a
   diffeomorphism, so is the lift. The lemmas that took an unfolding
   only for this smoothness then take none (building issue 8k). Its
   statement uses:
   - `NodalCurveFamily.exists_fibreChart (y₀ : Y)`, in the new file
     `StableMap/FibreChart.lean` (imports `DomainCurve.lean`): open sets
     `V ∋ proj (incl y₀)` of the base and `D ⊆ ℂ` and `σ : B × ℂ → Y`
     with `y₀` in its image and `proj (incl (σ q)) = q.1` on `V ×ˢ D`,
     such that `σ` is a diffeomorphism of `V ×ˢ D` onto an open subset
     of `Y`: smooth there, an open embedding there, and with smooth
     inverse on its image, or what is the same, with invertible
     differential at every point of `V ×ˢ D`. The local normal form of a
     submersion gives this, from the field `isSubmersion_proj_comp_incl`
     (the building issue takes it from Tau Ceti or Mathlib). A smooth
     open embedding alone would not do: for
     `σ (b, (x, y)) = (b, (x³ + (Re b)² x, y))` in an affine coordinate
     of a fibre of `ℙ¹`, the transport below reads the identity map as
     `X ↦ X + (Re b)² ∛X`, which is not differentiable at `X = 0`. Only
     such `σ` are trivializations below. With `σ` and points `b₀, b ∈ V`,
     `PartialDiffeomorph.fiberTransport σ b`, in the new file
     `Geometry/Manifold/Submersion/FiberChart.lean`, carries the fibre over
     `b₀` to the fibre over `b`, on the image of `σ`: `y ↦ σ (b, (σ⁻¹ y).2)`, a
     diffeomorphism between open sets of the two fibres.
   - For a presented map `x` (step 3 of *Every Gromov neighbourhood
     contains one of Pardon's sets*), `PresentedMap.chartRead x α :
     α.val.chart.Y → M`: at a point `y` over `(x.presentation α).b` that is not a node,
     the first coordinate of the unique point of `x.chartImage` whose
     `α`-coordinate is `incl y`; elsewhere any fixed value.
     `PresentedMap.chartRead_eq_of_chartPoint_eq`: `x.chartRead α y = x.u z`
     when `(x.presentation α).chartPoint z = incl y`. A point `c` of `thickened A` is read
     through `thickened.toPresented A c`, whose point of the base
     `((thickened.toPresented A c).presentation α).b` is that of every representative
     (`thickened.b_presentation_toPresented_mk`). In
     `Thickening/ChartRead.lean`, which imports
     `Thickening/Presented.lean` and `StableMap/FibreChart.lean`.
   - `PresentedMap.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport`,
     in `Thickening/SliceRegularity.lean`, next to the new file
     `Thickening/FibreRegularity.lean`, which imports
     `Thickening/ChartRead.lean`: for `α ∈ A`, a presented map `x₀`, a
     trivialization `σ` as above with source `V ×ˢ D`, where
     `b₀ := (x₀.presentation α).b ∈ V`,
     an open set `Z` of the normalization of
     `x₀`, off the flag points, whose image under
     `lift` (`α.val.chart.normalizationLift b₀` after the map of
     normalizations that `(x₀.presentation α).φ` gives) lies in that of `σ`,
     the map `f (c, z) := c.chartRead α (fiberTransport σ
     ((c.presentation α).b) (lift z))` on `PresentedMap Jfam β A × Σ i, C i` has, at every
     `(x₀, z₀)` with `z₀ ∈ Z`, slices `f (c, ·)` differentiable near
     `(x₀, z₀)` whose derivatives, in tangent coordinates, are continuous
     at `(x₀, z₀)`. At `c = x₀` the slice is `x₀.u` near `z₀`, so its
     derivative at `z₀` is that of `x₀.u`, with no comparison of the
     normalization with the fibre needed.

   These are exactly the hypotheses `hd` and `hc` of the library's
   `exists_continuousOn_mem_range_transverse_continuation`, which takes a
   topological parameter; the theorem says nothing at the nodes, which
   transverse points avoid. Its proof runs along sequences `c k → x₀`,
   `z k → z₀` of presented maps and points: `PresentedMap Jfam β A` is
   first countable (the instance `PresentedMap.firstCountableTopology`,
   in `Thickening/Presented.lean`, for `[FirstCountableTopology P]` and
   `M` pseudo-metrizable, with no `A ≠ ∅`),
   since `graph` induces its topology from `P`, the compact subsets of
   `M × ∀ α : A, 𝒞 α` with the Vietoris topology, and `E_A`. A total
   space `𝒞 α` need not be metrizable, as the base of a chart is any
   manifold; but first countability of the space of compact subsets is
   local, and the total spaces are pseudo-metrizable near each compact set:
   - `TopologicalSpace.Compacts.firstCountableTopology_of_forall_isCompact`,
     in `Topology/Sets/VietorisTopology.lean`: if each compact subset of
     `X` lies in an open subset `U` with `Compacts U` first countable,
     then `Compacts X` is first countable. At `K ⊆ U`, the map
     `Compacts.map Subtype.val` from `Compacts U` is an open embedding
     (Mathlib's `Topology.IsOpenEmbedding.compacts_map`) whose image
     contains `K`. For `U` pseudo-metrizable, `Compacts U` is
     pseudo-metrizable (`TopologicalSpace.Compacts.pseudoMetrizableSpace`),
     hence first countable.
   - `IsLindelof.exists_isOpen_superset_pseudoMetrizableSpace`, in
     `Topology/Metrizable/Urysohn.lean`: in a `RegularSpace` (such
     as a locally compact Hausdorff space) where each point of `K` has a
     second countable open neighbourhood, the Lindelöf (for instance
     compact) set `K` lies in a pseudo-metrizable open set `U`. Such
     neighbourhoods give a second countable open `U ⊇ K`
     (`IsLindelof.exists_opens_secondCountableTopology`, in
     `Topology/Bases.lean`), which is, as a subspace, regular, so
     pseudo-metrizable (Mathlib's
     `PseudoMetrizableSpace.of_regularSpace_secondCountableTopology`).
   - `NodalCurveFamily.locallyCompactSpace` and
     `NodalCurveFamily.exists_isOpen_mem_secondCountableTopology`, in
     `StableMap/NodalCurveFamily.lean`, for a base modelled on a
     finite-dimensional space (as `CurveChartModel g n r` is) and, for
     the first, `[R1Space X]` (given by `[T2Space X]`, a field of
     `CurveChart`): the total space is locally compact, since `proj`
     is proper and the base is locally compact; and each point has a second countable open neighbourhood:
     at a smooth point, the image under `incl` of a chart domain of `Y`;
     at a node, the part of the domain of a node chart
     (`exists_nodeChart`) over a chart domain of the base, which the
     node chart embeds into a second countable space.

   Applied to the projections of a compact subset of
   `M × ∀ α : A, 𝒞 α`, with `U = M` for the factor `M`, these give an
   open box around it that is a finite product of pseudo-metrizable
   spaces. So `PresentedMap.firstCountableTopology` (through
   `firstCountableTopology_compacts_chart`), and with it steps 1–5,
   take no hypothesis on the total spaces of the charts (building issue
   8l); `pseudoMetrizableSpace_thickened` keeps its hypotheses, and no
   step uses it. The parts of the proof:
   - (a) **Graph coordinates.** On a disc around the point of the fibre of
      `α` over `z₀`, read through `σ`, write the point of `c` over `w` as
      `W_c w = (v, u)`: `u` is the map and `v = (v_γ)_{γ ∈ A}` are the
      `γ`-coordinates of the point, read in trivializations of the same
      kind of the charts of the `γ`; for `γ = α`, `v_α w = w`. Off the
      flag points no `γ`-coordinate is a node, so these trivializations
      exist, and all components converge locally uniformly along the
      sequence, by step 2.
   - (b) **One structure and no inhomogeneous term.** Let `j` be the fibre
      complex structures of the charts and `λ` the perturbation terms
      `λ_γ (e_γ)`, both read in these trivializations. Then
      `J̃ (w, h) = (j w, J (h + λ w) − λ (j w))` is `j ⊕ J` conjugated by
      the shear `(w, h) ↦ (w, h + λ w)`, so `J̃² = −1`. The `v_γ` are
      holomorphic, as restrictions of the isomorphisms `φ γ`, and the
      thickened equation says that `du + λ dv` is complex linear, so
      `W_c` is `J̃`-holomorphic, with no inhomogeneous term. `J̃` is
      smooth in the target point, the bases `(c.toPresented A).b γ`, the
      vectors `e γ` and the parameter `p`, because `Jfam`, the charts,
      the perturbations and the inverses of the trivializations are; it
      does not depend on the point of the domain, and along the sequence
      it converges in every `C^ℓ` on compact sets. In a coordinate patch
      of `M` at `x₀.u z₀`, cut off outside a compact set of the target
      that contains the images, it is a smooth field on `ℂ × V` for a
      real vector space `V`, as Tau Ceti's theorems take it; they ask
      `J̃² = −1` only along the maps.
   - (c) **A standard domain.** The structure of the domain disc is the
      structure `j_b` of the fibre over `b = (c.toPresented A).b α`, read
      through `σ`, smooth in `(b, w)`; so its Beltrami coefficients are
      Lipschitz on a common disc with one constant near `b₀` and converge
      uniformly.
      `TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn`
      (exponent `1`, after a reflection of `ℂ` if `σ` reverses the
      orientation of the fibres) gives isothermal charts `ε k → ε₀`,
      with derivatives converging uniformly, on one neighbourhood; on a
      smaller common disc their inverses converge in `C¹` too. Each
      `W_{c k} ∘ (ε k)⁻¹` is `C¹` and solves the equation of `J̃` with
      the standard structure, so it is a weak solution, with `η = 0`, by
      `TauCeti.isWeakCauchyRiemannOn_of_contDiffOn`.
   - (d) **Bounds on derivatives from closeness in `C⁰`.** A lemma on Tau
      Ceti's equation, public, in the new file
      `SymplecticGeometry/Analysis/Complex/CauchyRiemann/DerivativeBound.lean`,
      in the
      namespace `TauCeti`:
      `exists_norm_fderiv_le_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn`.
      For weak solutions `u n` on `Ω`, for `p > 2`, of
      `∂ₛu + J n ∂ₜu = 0`, with `J n` of class `C¹`, converging in `C¹`
      on compact sets and squaring to `−1` along the maps, that converge
      locally uniformly on `Ω`, the derivatives are bounded on every
      compact subset of `Ω`, uniformly in `n`. If not,
      `TauCeti.exists_tendsto_norm_fderiv_rescale_le`
      (`Analysis/Hofer.lean`), applied to `‖du n‖` near a point where they
      blow up, gives centres and radii;
      rescaled at the centres by the reciprocal of the norm of the
      derivative there, the maps solve the equation for rescaled
      structures, which converge in `C¹` on compact sets, on discs of
      radii tending to infinity, with derivative at most `2` and of norm
      `1` at `0`, and converge locally uniformly to a constant.
      `TauCeti.forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn`
      (`p = 3`, `ℓ = 1`, `η = 0`) makes them converge in `C¹` to that
      constant, against the norm `1` at `0`.
   - (e) **Convergence in `C¹`.** With these bounds
      `TauCeti.forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn`
      (`ℓ = 1`, `η = 0`) makes the whole sequence converge in `C¹` to
      `W_{c₀} ∘ ε₀⁻¹`, the limit in `C⁰`, with no passage to
      subsequences. Its component `v_α` is `(ε k)⁻¹`, so
      composing back with `ε k` the maps `f (c k, ·)` converge in `C¹`
      near `z₀`, read through `lift`, which gives the continuity of the
      derivatives at `(c₀, z₀)`. Each slice is smooth near `z₀`, since
      the maps of thickened maps are smooth and `σ` is a diffeomorphism.
2. **Closeness in `C⁰`**, proved, in `Thickening/ChartRead.lean`:
   `PresentedMap.continuous_b`, in `Thickening/Presented.lean`, since the
   image of `chartImage` under the projection to the base of `α` is the
   point `b α`, and the image of a compact set under a continuous map is
   continuous for the Vietoris topology; and
   `PresentedMap.continuousAt_chartRead_fiberTransport`: `f` above is
   continuous at `(c₀, z₀)`, and continuous in `c` at points near it (the
   hypotheses `hf` and `hfp` of the continuation lemma), from the upper
   half of the Vietoris topology, the continuity of `σ` and the fact
   that the `α`-coordinates of `chartImage c` fill the fibre over
   `(c.toPresented A).b α`,
   since `chartImage c₀` is the graph of a continuous function on the
   compact fibre. Also `PresentedMap.eventually_inter_subset`: for a
   closed `S ⊆ M × ((γ : A) → γ.val.chart.X)` and an open
   `W ⊆ α.val.chart.X` containing the `α`-coordinates of the points of
   `chartImage c₀` in `S`, eventually near `c₀` every point of
   `chartImage c` in `S` has its `α`-coordinate in `W` (the upper half of
   the Vietoris topology, applied to the complement of the points of `S`
   with `α`-coordinate off `W`).
3. **Transverse intersections persist** (`PresentedMap.exists_continuousOn_isTransverse`,
   in `Thickening/FootprintHomeomorph.lean`): for `α ∈ A` and a presented map
   `x₀` transverse to the divisor of a datum `β` with exactly `β.r`
   points, there are a neighbourhood `O` of `x₀` and continuous
   `ζ k : O → Y` of the chart of `α`, `k : Fin β.r`, such that every
   presented map `x ∈ O` is transverse to that divisor, and its
   points sent into it are exactly those with `α`-coordinates
   `incl (ζ k x)`, distinct, off the ordered marks and the nodes. For
   each `k`, the continuation lemma
   `exists_continuousOn_mem_range_transverse_continuation`
   (`Geometry/Manifold/Transversality/IntersectionContinuation.lean`),
   with parameter space the presented maps, the map `f` of step 1 at the
   `k`-th point, and `ι` an embedding of the divisor
   (`Divisor.Parametrization`), follows the point uniquely in a
   neighbourhood `W k` and keeps it transverse; the dimensions add up
   since the divisor has dimension `2m - 2`, and the point of the divisor
   is interior since `x₀.u` misses the boundary. Step 2 with `S` the
   divisor and `W` the union of the `W k` rules out other points, near
   the nodes and marks included, since `x₀.u` sends none of those into
   the divisor; the boundary stays missed by step 2 with `S` the
   boundary and `W = ∅`. This uses the same lemma as
   `Thickening/Regular/MovingPullback/Basic.lean`, whose
   `exists_contMDiffOn_mem_range_continuation_mfderiv` is its smooth
   case: the version with a topological parameter is the common
   generalization that the approving review of #20078 asked for, and no
   new implicit-function lemma is needed.
4. **The new marks give a point of the chart of `β`.** The curve of
   `c ∈ O` is the fibre of the chart of `α` over `(c.toPresented A).b α`,
   remarked by the tuple `ζ · c` with its auxiliary marks forgotten.
   `CurveChart.Unfolding` moves marks on one fixed curve, while here the
   curve moves along the chart of `α`, so the bridge is a new datum, the
   universality of the target chart for remarked fibres of any chart:
   - `CurveChart.fibreWithMarks c b y hy`, in the new file
     `StableMap/Transition.lean` (imports `DomainCurve.lean`): for
     `y : Fin r' → c.Y` over `b`, distinct and off the ordered marks
     (`hy : (b, y) ∈ c.newMarkPositions r'`), the curve `c.fibre b` with the
     ordered marks kept, its auxiliary marks dropped and the points of
     the normalization over the `y k` as auxiliary marks (marks
     `Fin n ⊕ Fin r'`).
   - `CurveChart.Transition c c' b₀ y₀ h₀ b'₀ ψ₀`, same file, for
     `c : CurveChart g n r`, `c' : CurveChart g n r'` and an
     `AuxiliaryIso` `ψ₀` from `c.fibreWithMarks b₀ y₀ h₀` to
     `c'.fibre b'₀`: an
     open neighbourhood `O` of `(b₀, y₀)` in the set of pairs `(b, y)`
     with every `y k` over `b`, distinct and off the ordered marks; a map
     `κ : O → c'.B` (the field `base`), continuous; for each
     `s ∈ O` an `AuxiliaryIso` `ψ s` (the field `iso`) from
     `c.fibreWithMarks s.1 s.2 _` to `c'.fibre (κ s)`, equal to `ψ₀` at
     `(b₀, y₀)` in the total space of `c'`, so that
     `κ (b₀, y₀) = b'₀` (`Transition.base_center`); and continuity of
     the image in the total space, `(s, x) ↦ c'.fibreHomeomorph (κ s)
     ((ψ s).toIso.gluedCurveHomeomorph ((c.fibreHomeomorph s.1).symm x))`
     on the pairs with `x` over `s.1`, nodes included. Only continuity is
     asked, so a chart pulled back along a homeomorphism of its base
     keeps its transitions.
   - `StableMap.HasTransitions (𝒰 : ∀ r, Set (CurveChart g n r)) : Prop`,
     same file: for every chart `c` and every `c' ∈ 𝒰 r'`, every `ψ₀` as
     above has a `Transition`. The target lies in `𝒰`, the source is any
     chart, since step 6 uses the final topology over all data. For
     Pardon's orbifold charts this follows from the universality of the
     Deligne–Mumford family by the argument of *Which charts*, and the
     milestone theorems take it as a further hypothesis, beside
     `IsUnfoldingCover 𝒰`. ERRATA entry: *The Gromov–Witten atlas
     depends on a family of charts*.
   With `ψ₀ := φ β` composed with the isomorphism that the arrow of
   `x₀` gives, `κ ((c.toPresented A).b α, ζ · c)` is the point `b β` of the
   extension of `c` and `ψ` gives `φ β`; this is
   `thickened.exists_extend` in `Thickening/FootprintSection.lean`.
   The open-map clause of
   `DeligneMumfordHypothesis` is not needed for this step: the transition
   gives the point of the base directly, and with it its continuity,
   which step 5 needs.
5. **`isOpen_range_footprintMap` and `isQuotientMap_footprintMap` for
   `A ≠ ∅`.** Let `d` be a point of the zero set with image `c₀`. For
   `c` near `c₀`, steps 3 and 4, one datum of `B \ A` after the other,
   give a thickened map over `B` that restricts to a representative of
   `c`, with `e β = 0` for `β ∈ B \ A`: the thickened equation holds
   since `Datum.pullback` is linear in the vector, and the automorphism
   group is finite since it is trivial, `B` being nonempty
   (`subsingleton_aut`). So the range is a neighbourhood of `c₀`, and
   it is open. Its class `s c` lies in the zero set, with `s c₀ = d`,
   and `s` is continuous at `c₀` (`thickened.continuousAt_extend`): its
   parameter, vectors and `A`-coordinates are those of `c`, and its
   `β`-coordinates are the images of the compact set `chartImage c`
   under the continuous map `Transition.fibreMap`, which
   depends continuously on `c` by step 3. So `s` is a continuous local
   section through `d`, every point of the zero set has one, and the
   footprint map is open onto its range: for `U` open and `d ∈ U`, the
   image of `U` contains `s⁻¹ U`. A continuous open surjection is a
   quotient map (Mathlib's `IsOpenMap.isQuotientMap`), with the
   continuity of the footprint maps of #22027. Since `ψ₀` is taken from
   `d` itself, the section passes through every point of a fibre of the
   footprint map, and neither the uniqueness of `ψ` near `ψ₀`, as in
   `CurveChart.unfolding_eventuallyEq`, nor a comparison of two choices
   is needed for the two theorems. Two choices of the isomorphisms
   `φ β` for `β ∈ B \ A` over one `c` differ by an element of `Γ β`:
   by `nonempty_hom_fibre_iff` the two points of the base lie in one
   orbit, `γ • b = b'`, and by `bijective_fibreIso` the second
   isomorphism is the first followed by `fibreIso γ b` and an
   automorphism of the fibre that the stabilizer of `b'` induces. This
   is Tau Ceti's field
   `TauCeti.ImplicitAtlas.Core.footprintMap_eq_footprintMap_iff` (the fibres
   of the footprint map are the orbits of the group of `B \ A`),
   `StableMap.footprintMap_eq_footprintMap_iff` in
   `Thickening/FootprintMap.lean`, which needs no topology.
6. **The case `A = ∅`.** A set is open in `thickened ∅` when its
   preimages under the footprint maps `ψ_{∅{α}}` from the zero sets of
   one datum are open (`continuous_moduli_iff`, or `isOpen_iSup_iff`
   with `isOpen_coinduced` on the definition). For `∅ ⊆ B` and any
   datum `α`, put `B' := insert α B`. The preimage under `ψ_{∅{α}}` of
   the range of `ψ_{∅B}` is the intersection of the zero set of `{α}`
   with the range of `ψ_{{α}B'}`: one inclusion is
   `footprintMap_footprintMap`; for the other, a point over `{α}` whose
   stable map is that of a point over `B` extends to `B'`, by carrying
   the data of `B.erase α` along the arrow of stable maps
   (`ThickenedMap.exists_restrict_eq_of_hom_restrict`, in
   `Thickening/Restrict.lean`: it glues a `B₁`- and a `B₂`-thickened
   map along an arrow between their restrictions to `A ⊆ B₁ ∩ B₂`,
   here `A = ∅`, `B₁ = {α}` and `B₂ = B`, whose union is `B'`), with no
   case split on `α ∈ B`.
   So the range of `ψ_{∅B}` is open by the case
   `{α} ⊆ B'`, whose data of `B' \ {α} ⊆ B` have their charts in `𝒰`;
   that case asks nothing of the chart of `α` (step 1), so it holds for
   every datum `α`, as the final topology over all data needs.
   For the quotient property, the range of `ψ_{∅B}` is
   open, so it carries the final topology of the restrictions of the
   `ψ_{∅{α}}` to the preimages of it; a set `U` of it whose preimage in
   the zero set of `B` is open has, by the cocycle condition, preimage
   under `ψ_{∅{α}}` equal to the image under `ψ_{{α}B'}` of the preimage
   of `U` in the zero set of `B'`, which is open since `ψ_{BB'}` is
   continuous (#22027) and `ψ_{{α}B'}` is open onto its open range
   (step 5). Only the theorems of step 5 and the lemmas named here are
   used, so the case `A = ∅` needs no analysis.

**Every Gromov neighbourhood contains one of Pardon's sets.** This is the
inclusion of `nhds_hasBasis_graph` that needs analysis: for a stable map
`x` and a neighbourhood `U` of its class in `moduli Jfam g n β`, there
are a chart `c : CurveChart g n ℓ`, a rigid datum `d : GraphDatum x c`
and `N ∈ 𝓝 d.graph` with `graphSet Jfam β c N ⊆ U`
(`StableMap/GraphNeighbourhood.lean`). The theorem is
`StableMap.exists_graphSet_subset_of_mem_nhds`, in the new file
`Thickening/OfGraphDatum.lean`, which imports
`StableMap/GraphNeighbourhood.lean`, `Thickening/OfStableMap.lean`,
`Thickening/FootprintHomeomorph.lean` and `Stabilization.lean`. The
idea: a stable map `y` whose graph in `c` is close to that of `x` is,
like a thickened map near a given one, a map with an isomorphism to a
fibre of a chart, close in the graph topology; steps 1–4 of *The
homeomorphism axiom* then put it, with the points that it sends into the
divisor of a datum `α` through `x`, in the zero set of `{α}`, close to a
point over `x`, and that point's preimage of `U` is open by the
definition of the Gromov topology.

1. **A datum through `x`.** `exists_divisor_stabilizes` gives a divisor
   `D` transverse to `x.u` and the marking `m₀` by the ordered marks and
   the points `z₀ k := m₀.point (.inr k)` that `x.u` sends into `D`;
   `IsUnfoldingCover.exists_auxiliaryIso` gives a chart `c₀` of `𝒰`
   and an `AuxiliaryIso` `ψ₀` from that marking to its fibre over a
   point `b'₀`. The datum is
   `α := Datum.ofPerturbationForms D h c₀ Fin.elim0`: neither the
   regularity nor the forms of `exists_datum_mem_footprint` are needed.
   The footprint map `ψ_{∅{α}}` into the moduli space is continuous
   (`continuous_thickenedEmptyEquiv_footprintMap`), so the
   preimage `V` of the interior of `U` under `ψ_{∅{α}}` is open in the
   zero set of `{α}`, and it contains every point over the class of `x`.
2. **A rigid datum of `x`.** `IsUnfoldingCover.exists_graphDatum_isRigid`
   gives `c` and a rigid `d`. Rigidity is part of what the theorem
   asserts; the proof does not use it, nor that `c` lies in `𝒰` or has
   unfoldings, since the analysis asks nothing of a chart (step 1 of
   *The homeomorphism axiom*) and `HasTransitions 𝒰` asks nothing of the
   source chart. Of the charts, only that of `α` must lie in `𝒰`.
3. **Presented maps.** Steps 1–3 of *The homeomorphism axiom* use, of a
   thickened map, its map, parameter, vectors, isomorphisms `φ γ` to the
   fibres of the charts and the thickened equation; they use neither the
   transversality to the divisors of the data, nor that the extra marks
   are the points sent into them, nor the finiteness of the automorphism
   group. A stable map with a datum in `c` has all of these for the one
   chart `c` and no perturbation, but it lies in no thickened space,
   since nothing ties its extra marks to a divisor, and that `y.u` meets
   the divisor of `α` transversally is what the analysis is for. So the
   chain is stated once, for a structure of which both are instances,
   and the statements for `thickened A` become its corollaries; the
   library keeps one copy of the analysis, and the alternative of
   proving it again for graph data from Tau Ceti's compactness theorems
   is not taken.
   - In `Thickening/Basic.lean`, ahead of `ThickenedMap`:
     `StableMap.PresentedMap Jfam β A`, the fields of `ThickenedMap`
     except `isTransverse` and `range_marking_point_inr`, so that the
     marking at `γ` is any marking by `Fin n ⊕ Fin γ.val.r` extending
     the ordered marks, with `PresentedMap.ext`,
     `PresentedMap.chartImage` and
     `PresentedMap.graph`, to
     `P × Compacts (M × ((γ : A) → γ.val.chart.X)) × ((γ : A) → γ.val.E)`,
     whose lift to the classes is `graph Jfam β A`.
     `ThickenedMap` extends `PresentedMap` with those two fields, so
     `ThickenedMap.toPresentedMap` is its projection and a thickened map
     has the points and image in the charts of its presented map.
   - In the new file `Thickening/Presented.lean`, which imports
     `Thickening/Topology.lean`: the topology of `PresentedMap` induced
     by `PresentedMap.graph`. No
     quotient by isomorphisms is taken: the analysis concerns one map at
     a time, and maps with the same graph are not told apart by the
     topology, so an open set of presented maps contains, with a map,
     every map with the same graph.
   - `PresentedMap.firstCountableTopology`, for
     `[FirstCountableTopology P]` and `M` pseudo-metrizable: the box
     argument of `firstCountableTopology_thickened` becomes the first
     countability of `Compacts (M × ((γ : A) → γ.val.chart.X))`, from
     which both follow.
   - `thickened.toPresented : thickened Jfam g n β A → PresentedMap Jfam β A`,
     a chosen representative followed by `toPresentedMap`, with
     `thickened.graph_toPresented` (its graph is `graph Jfam β A`)
     and, for `A ≠ ∅`, `thickened.continuous_toPresented`, as both
     topologies are induced by the same graph. A statement about every
     representative of every class in an open set of `thickened A`
     follows from one about the presented maps of the preimage, which
     contains every representative.
   - In `Thickening/OfGraphDatum.lean`, so that `Thickening/Presented.lean`
     and the files of the analysis do not import
     `StableMap/GraphNeighbourhood.lean`: for `c : CurveChart g n ℓ` and
     `h : 2 < 2 * g + n + ℓ`, the datum
     `δ₀ := Datum.ofPerturbationForms ∅ h c Fin.elim0` of
     `Stabilization.lean`, with the empty divisor and the empty family of
     perturbation forms; no new datum is defined. Its chart is `c` by
     `ofPerturbationForms_chart`, and its obstruction space
     `c.Γ → Fin 0 → ℝ` is a subsingleton, so its perturbation, a linear
     map from it, is zero.
     `GraphDatum.toPresentedMap d : PresentedMap Jfam β {δ₀}`,
     with vector `0` and the equation from `x.isPseudoholomorphic`, as in
     `ThickenedMap.ofStableMap`; and `GraphDatum.graph_toPresentedMap`:
     its graph is the image of `d.graph` under the homeomorphism of
     `P × Compacts (M × c.X)` onto the graph space of
     `{δ₀}` (`Homeomorph.piUnique` through `Compacts.map` in the second
     factor, and the unique point of the obstruction space). For
     a datum of `x`, `h` is `IsStableDomainCurve.two_lt_two_mul_add_add`
     for the fibre over `d.b`.
4. **Steps 1–3 for presented maps**, a refactor of existing files. The
   declarations of `Thickening/ChartRead.lean`,
   `Thickening/FibreRegularity.lean`, `Thickening/WeakSolution.lean` and
   `Thickening/SliceRegularity.lean`, and those of step 3 in
   `Thickening/FootprintHomeomorph.lean` (`newMarkPoint`, `newMarking`,
   `newMarkingIso` and their lemmas, `exists_continuousOn_isTransverse`,
   `exists_transition_newMarkingIso`), move from `thickened A` and
   `ThickenedMap` to `PresentedMap`, in its namespace and in the same
   files, with their proofs: `PresentedMap.chartRead`,
   `PresentedMap.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport`,
   `PresentedMap.exists_continuousOn_isTransverse`, and so on. The
   hypotheses `Finite (Aut x)` go, and each `_mk` form merges with its
   plain form, since the point is the map itself. The `thickened`
   versions are deleted, and their uses in
   `Thickening/FootprintSection.lean` read through
   `thickened.toPresented`. `Thickening/SkewStructure.lean` is already
   stated for any `A` and does not change.
5. **From a presented map to a one-datum thickened map.** In
   `Thickening/OfGraphDatum.lean`:
   - `PresentedMap.toThickenedMap`: for a presented map `y` over `A`
     whose perturbation terms vanish, a datum `δ`, the
     transversality of `y.u` to the divisor of `δ`, a marking whose
     extra points are the points sent there, a point `b` of the base of
     the chart of `δ` and an isomorphism to its fibre, the
     `ThickenedMap Jfam β {δ}` with these fields and vector `0`; its
     equation is that of `y`, whose perturbation term vanishes. Its
     automorphism group is finite (`ThickenedMap.subsingleton_aut`), and
     `thickenedEmptyEquiv_footprintMap_toThickenedMap`, as
     `thickenedEmptyEquiv_footprintMap_ofStableMap`: its footprint is
     the class of the stable map with the map and parameter of `y`, which
     for `y = d'.toPresentedMap` is the class of the stable map of `d'`.
   - `PresentedMap.exists_continuousAt_toThickenedMap`: for `A` whose
     data all have the zero perturbation, `γ₀ ∈ A`, `δ` with
     `δ.chart ∈ 𝒰 δ.r`, `HasTransitions 𝒰`, and a
     presented map `y₀` transverse to the divisor of `δ` with `z₀`, `m₀`
     and `ψ₀` as in step 1, there are an open `O ∋ y₀` and a map `s`
     from `PresentedMap Jfam β A` to the zero set of `{δ}`, continuous at
     `y₀`, such that for `y ∈ O`, `s y` is the class of a
     `toThickenedMap` of `y`. Its fields come from
     `PresentedMap.exists_transition_newMarkingIso` at `γ₀`: the marking
     `newMarking` at the points over `ζ · y`, the point `t.base` of the
     transition `t` at `((y.presentation γ₀).b, ζ · y)`, and the isomorphism
     `newMarkingIso` followed by `t.iso`. Continuity at `y₀`: the
     parameter is that of `y`, the vector is `0`, and the image in the
     chart of `δ` is the image of `y.chartImage` under
     `(m, q) ↦ (m, t.fibreMap (((y.presentation γ₀).b, ζ · y), q γ₀))`, defined
     and continuous on the pairs with `q γ₀` over `(y.presentation γ₀).b`, so
     `TopologicalSpace.Compacts.continuousAt_of_coe_eq_image_of_continuousWithinAt`
     applies, as in `thickened.continuousAt_extend`. The open-map clause
     of `DeligneMumfordHypothesis` and the unfoldings of either chart are
     not needed: the transition gives the point of the base and its
     continuity, as in step 4 of *The homeomorphism axiom*.
6. **The theorem.** `exists_graphSet_subset_of_mem_nhds`: with `α`, `V`,
   `z₀`, `m₀` and `ψ₀` of step 1, `d` of step 2 and
   `y₀ := d.toPresentedMap`, whose map is `x.u`, step 5 applies to
   `A = {δ₀}` (step 3) and `δ = α`. The class `s y₀` lies over the
   class of `x`, hence in `V`, so continuity at `y₀` gives a neighbourhood
   `W ⊆ O` of `y₀` with `s '' W ⊆ V`. As the topology of `PresentedMap`
   is induced, `W` contains the preimage of a neighbourhood `N'` of
   `y₀.graph`, and by `GraphDatum.graph_toPresentedMap` the preimage `N`
   of `N'` under the homeomorphism of step 3 is a neighbourhood of
   `d.graph`. If the class of `y` lies in `graphSet Jfam β c N`, then
   by `mk_mem_graphSet_iff` some datum `d'` of `y` has `d'.graph ∈ N`, so
   `d'.toPresentedMap ∈ W`, and the class of `y`, the footprint of
   `s d'.toPresentedMap ∈ V`, lies in the interior of `U`.

The theorem takes the hypotheses of `isOpen_range_footprintMap` (the
smooth family `hJ`, `HasTransitions 𝒰`, `F` finite-dimensional,
`I.Boundaryless`, `M` pseudo-metrizable and Hausdorff) and, for the
charts of steps 1 and 2, `IsUnfoldingCover 𝒰`.
It does not take
`DeligneMumfordHypothesis g n`, pseudo-metrizable total spaces of charts
(#24241) or unfoldings of every
datum (#24127): it uses the definition of the Gromov topology, not the
homeomorphism axiom for `A = ∅`, and of the charts only that of `α` lies
in `𝒰`. `IsUnfoldingCover 𝒰` goes beyond the hypotheses of
`isOpen_range_footprintMap`: `HasTransitions 𝒰` must hold for a family
that also covers the stable curves, and the family of all charts, which
covers them under `DeligneMumfordHypothesis g n`, need not have
transitions. The milestone theorems take both of `𝒰` already. ERRATA
entry: *The Gromov–Witten atlas depends on a family of charts*.

### `Stabilization.lean`

Pardon's Lemmas 9.2.7–9.2.9. Imports the files of
`Thickening/Regular/` and, for the covering axiom,
`Thickening/Unfoldable.lean`, `Sobolev/Regularity.lean` and the three
new files of its steps 3–5 below.

- `exists_divisor_isTransverse_of_injective_mfderiv` (Lemma 9.2.7): near a
  point where $du$ is injective there is a small divisor transverse to $u$
  meeting it near that point; a small sphere of a chart, chosen by
  parametric transversality (Tau Ceti's `Geometry/Manifold/Sard/`).
- `exists_divisor_stabilizes` (Lemma 9.2.8): a stable map has a divisor
  transverse to it whose preimage stabilizes the domain (for $m=0$ every
  component is constant, hence stable, and the empty divisor does); uses
  `exists_apply_ne_of_not_two_mul_surfaceGenus_sub_two_add_ncard_pos` to
  see that unstable components are not constant, and the injectivity of
  $du$ off a finite set of such a component
  (`finite_setOf_not_injective_mfderiv`).
- `exists_datum_mem_footprint` (Lemma 9.2.9, the covering axiom): every
  point of the moduli space is the footprint of a regular zero of the
  thickened space of a single datum of `UnfoldableDatum 𝒰`. The datum is
  built from the divisor of `exists_divisor_stabilizes`, a chart of `𝒰`
  through the stabilized curve, and an obstruction space
  $E_0\otimes\mathbb R[\Gamma_\alpha]$ whose forms span the cokernel of
  the linearization. Its proof is laid out in the seven steps below,
  which name the declarations, their files and their statements; their
  building issues are 9a–9g of *Building issues*. The steps follow the
  proof of Lemma 9.2.9 in [Pardon2016], compared with the LaTeX source
  of arXiv:1309.2370v6, and the plan's step on the covering axiom.

The standing assumptions of the covering axiom are
`[FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]`
(the last for `isRegularAt_of_surjective_sobolevL`; a compact `M` has
it) and `hF : Module.finrank ℝ F = 2 * m` of *Setting and conventions*,
which gives the complex model `G := Fin m → ℂ` with
`Fact (Module.finrank ℝ F = 2 * Module.finrank ℂ G)` that the Sobolev
statements take. `P` is a topological space, for the topology of the
thickened spaces in which the zero sets lie; nothing is asked of `Jfam`.

1. **The statement.** In `Stabilization.lean`, with `open scoped
   UnfoldableDatum`:

   ```
   theorem exists_datum_mem_footprint (hF : Module.finrank ℝ F = 2 * m)
       {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : IsUnfoldingCover 𝒰) (y : moduli Jfam g n β) :
       ∃ (α : UnfoldableDatum I M 𝒰) (x : 𝒵[Jfam, β] ∅ {α}),
         x.val ∈ regLocus Jfam β (({α} : Finset _).map (Function.Embedding.subtype _)) ∧
         thickenedEmptyEquiv Jfam g n β (unfoldableFootprintMap (Finset.empty_subset _) x) = y
   ```

   This is the field `TauCeti.ImplicitAtlas.Core.exists_footprintMap_eq`
   for the index type `UnfoldableDatum I M 𝒰`, with the witness
   `I := {α}`; the thickened space of `(∅ : Finset _).map _` is that of
   `∅` (`Finset.map_empty`). `ImplicitAtlas.lean` reads the field from
   it, with `thickenedEmptyHomeomorph` as `baseHomeomorph`, whose
   underlying map is `thickenedEmptyEquiv`. Pardon's lemma also gives a
   single datum, so the statement is his.
2. **The chart and the fibre isomorphism.** In `DeligneMumford.lean`,
   beside `IsUnfoldingCover`:
   `IsUnfoldingCover.exists_auxiliaryIso (h𝒰 : IsUnfoldingCover 𝒰)
   {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}
   (hC : IsStableDomainCurve g C) : ∃ c ∈ unfoldableCharts 𝒰 r, ∃ b : c.B,
   Nonempty (AuxiliaryIso 𝓘(ℂ) ∞ C.marking (c.fibre b).marking)`, by
   `CurveChart.classify_def` and `ObjectProperty.IsoClasses.mk_eq_mk_iff`.
   It is applied to the domain of the stable map marked by the marking `m'` of
   `exists_divisor_stabilizes`; the field `two_mul_add_lt` of the datum
   is `IsStableDomainCurve.two_lt_two_mul_add_add` of that curve.
3. **Extending forms to perturbations of the chart.** In the new file
   `StableMap/Thickening/Extension.lean` (imports `Thickening/Datum.lean`,
   `DeligneMumford.lean` and `StableMap/FibreChart.lean`):

   ```
   theorem CurveChart.exists_mem_perturbationForms_pullback_eq
       [∀ i, IsManifold 𝓘(ℝ, ℂ) ∞ (X i)] (c : CurveChart g n r) {b : c.B}
       {m : Marking d (Fin n ⊕ Fin r)} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
       {u : (Σ i, X i) → M} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : X i ↦ u ⟨i, y⟩)
       (s : ∀ z : Σ i, X i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u z))
       (hs : ∀ i, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
         fun v : TangentBundle 𝓘(ℝ, ℂ) (X i) ↦
           (⟨u ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M))
       (hZ : ∀ᶠ z in 𝓝ˢ (flagPointSet d ∪ range m.point), s z = 0) :
       ∃ η ∈ c.perturbationForms I M, ∀ z, c.pullback η φ u z = (s z : _ →ₗ[ℝ] _)
   ```

   for a nodal curve `d`, as in `CurveChart.pullback`; `d` is compact and
   Hausdorff because `φ` is a diffeomorphism onto the fibre. The pullback is `s` itself, not only its
   antilinear part, so for a `(0,1)`-form `s` the antilinear part is `s`
   too. The proof has two parts, each a building issue.
   - *Local pieces* (9c), for `s` supported in a small neighbourhood `W`
     of a point `z₀` off the flag points and the marks. Take a fibre
     chart `σ` at `y₀ := c.normalizationLift b (φ z₀)`
     (`NodalCurveFamily.exists_fibreChart`), shrunk so that its image
     misses the closed sets of nodes and marks of the family. The map
     `ζ : z ↦ (σ.symm (c.normalizationLift b (φ z))).2` is smooth near
     `z₀` (`CurveChart.contMDiffAt_normalizationLift`) with invertible
     differential, since `verticalDeriv` is
     injective there; Tau Ceti's inverse function theorem
     (`TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv`) gives a smooth
     local inverse `ζ⁻¹`. With the
     trivialization of `TM` at `u z₀` (`trivializationAt`) and a
     `SmoothBumpFunction` `ψ` at `u z₀` equal to `1` on `u '' W`, and a
     smooth function `χ` on the base with compact support in the base
     factor `V` of `σ.source = V ×ˢ D` and equal to `1` near `b`, put
     `η (y, q) v := χ (σ.symm y).1 • ψ q •
     τ_q (s (ζ⁻¹ w) ((dζ)⁻¹ (pr₂ (dσ⁻¹ v))))`,
     with `w := (σ.symm y).2`, `τ_q` the map from `T_{u (ζ⁻¹ w)} M` to
     `T_q M` through the trivialization, and `η` zero off the image of
     `σ`. Since `χ` has compact support in `V` and `s` in `W`, the
     support of `η` is a compact subset of the image of `σ`, so `η` is
     smooth across the boundary of that image; on the fibre over `b`,
     `χ = 1`. It is the restriction of a smooth section of `Hom(TY, TM)`
     near every point (`smoothRelativeForms`), vanishes near the nodes
     and the marks, and its pullback along `φ` is `s`, by
     `CurveChart.pullback_apply`. Statement:
     `CurveChart.eventually_exists_mem_perturbationForms_pullback_eq
     (hz₀ : z₀ ∉ flagPointSet d ∪ range m.point) :
     ∀ᶠ W in (𝓝 z₀).smallSets, ∀ s, hs s → (∀ z ∉ W, s z = 0) →
     ∃ η ∈ c.perturbationForms I M, ∀ z, c.pullback η φ u z = s z`,
     with `hs s` the smoothness hypothesis above.
   - *Gluing* (9d). The support of `s` is compact and misses the flag
     points and the marks; cover it by finitely many sets `W` of the
     local step, and split `s` by a smooth partition of unity of the
     normalization subordinate to them (Mathlib's
     `SmoothPartitionOfUnity`, on each component); each piece has a
     local extension, and the sum of these is the extension of `s`
     (`CurveChart.pullback_sum`, and `perturbationForms` is a
     submodule).
4. **The equivariant obstruction space.** In the new file
   `StableMap/Thickening/Equivariant.lean` (imported by
   `Thickening/Datum.lean`). Neither the library nor Tau Ceti has an
   action of the group of a chart on its smooth locus or on its relative
   forms; this file adds them.
   - `CurveChart.instMulActionY : MulAction c.Γ c.Y`, with `γ • y` the
     lift of `CurveChart.exists_contMDiff_smul_incl`, unique since
     `incl` is injective; lemmas `incl_smul_Y : c.family.incl (γ • y) =
     γ • c.family.incl y` and `contMDiff_smul_Y`, and
     `mfderiv_smul_Y_mem_verticalSpace`: the differential of `γ • ·`
     maps vertical vectors to vertical vectors, since the action covers
     that on the base.
   - `CurveChart.instDistribMulActionRelativeForms :
     DistribMulAction c.Γ (c.family.RelativeForms I M)`, by
     `(γ • η) (γ • y, q) w := η (y, q) (d(γ⁻¹ • ·) w)`; lemmas
     `smul_relativeForms_apply` and
     `smul_mem_perturbationForms`, from `smul_mem_smoothRelativeForms`
     and the invariance of the nodes and the marks of the family under
     the group (`smul_mem_nodes_iff`, from the action on the smooth locus,
     and `smul_mem_markSet_iff`, from `smul_fibreHomeomorph` and the fact
     that `fibreIso` preserves marks). `perturbationForms` then carries the
     restricted action.
   - The representation $V\otimes\mathbb R[\Gamma]$ on `c.Γ → V`,
     `γ • f = fun δ ↦ f (γ⁻¹ * δ)`, is Tau Ceti's
     `(Representation.trivial ℝ c.Γ V).funLeft c.Γ`. For a normed `V`,
     `c.Γ → V` is normed through `Fintype.ofFinite`.
   - `CurveChart.equivariantExtension (L : V →ₗ[ℝ] c.perturbationForms I M) :
     (c.Γ → V) →ₗ[ℝ] c.perturbationForms I M`,
     `f ↦ ∑ᶠ γ, γ • L (f γ)`, with
     `equivariantExtension_single_one : equivariantExtension L
     (Pi.single 1 v) = L v` and `isIntertwiningMap_equivariantExtension :
     IsIntertwiningMap ((trivial ℝ c.Γ V).funLeft c.Γ)
       (ofDistribMulAction ℝ c.Γ (c.perturbationForms I M))
       (equivariantExtension L)`, from the change
     of variable `δ ↦ γ * δ` in the sum.
5. **The thickened map.** In `Thickening/Basic.lean`, before
   `toThickenedMap`: `ThickenedMap.ofStableMap (x : StableMap Jfam g n β)
   (A : Finset (Datum I M g n))
   (hT : ∀ α : A, IsTransverse x.curve.marking x.u α.val.divisor)
   (m' : ∀ α : A, Marking x.curve.data (Fin n ⊕ Fin α.val.r))
   (hm₁ : ∀ α i, (m' α).point (.inl i) = x.curve.marking.point (.inl i))
   (hm₂ : ∀ α, Set.range (fun k ↦ (m' α).point (.inr k)) =
   transversePoints x.u α.val.divisor) (b : ∀ α : A, α.val.chart.B)
   (φ : ∀ α : A, AuxiliaryIso 𝓘(ℂ) ∞ (m' α) (α.val.chart.fibre (b α)).marking) :
   ThickenedMap Jfam β A`, with the parameter, curve and map of `x`,
   `e := 0`, and these markings, points and isomorphisms; the case used
   here is `A = {α}`, and `toThickenedMap` is the case `A = ∅`. The
   thickened equation holds since `delbar (Jfam x.p) x.u = 0` (`x` is
   pseudoholomorphic) and the perturbation of `0` is `0`
   (`map_zero`, `CurveChart.pullback_zero`). Lemma there:
   `ofStableMap_toPresentedMap`. In the new file
   `StableMap/Thickening/OfStableMap.lean` (imports
   `Thickening/FootprintMap.lean`): `ofStableMap_toStableMap` (its stable
   map is `x`), `ofStableMap_mem_kuranishiZeroSet` (its class lies in the
   zero set of `A' ⊆ A`), and
   `thickenedEmptyEquiv_footprintMap_ofStableMap`: the footprint of its
   class in `thickened ∅`, read by `thickenedEmptyEquiv`, is
   `Groupoid.IsoClasses.mk x`; the footprint map forgets the data
   (`Thickening/FootprintMap.lean`), and what is left is
   `x.toThickenedMap` (`thickenedEmptyEquiv_symm_mk`).
6. **The automorphism group.** In `Thickening/Basic.lean`, after
   `b_eq_of_hom`: `ThickenedMap.subsingleton_aut (x : ThickenedMap Jfam β A)
   (hA : A.Nonempty) : Subsingleton (Aut x)`. It holds for every
   thickened map over a nonempty set of data: for a datum `α` of `A`,
   an automorphism `f` satisfies `(x.presentation α).chartPoint (f w) = (x.presentation α).chartPoint w`
   (`chartPoint_map_hom_apply`); since `φ α` is an isomorphism and
   `fibreHomeomorph` is injective, the glued homeomorphism of `f` is the
   identity, so `f` is the identity (`Iso.gluedCurveHomeomorph_injective`,
   with the density of the complement of the flag points of a prestable
   domain, as in `CurveChart.iso_ext`; an arrow of thickened maps is
   determined by its arrow `homToElements` of the map groupoid). A
   subsingleton group is finite, which is the hypothesis of
   `ObjectProperty.IsoClasses.mk` for `thickened`.
7. **Regularity.** Two declarations.
   - In `Sobolev/Regularity.lean`:
     `LinearizationSplitting.surjective_sobolevL_ofDelbarEqZero
     (h : ∀ z, delbar J u₀ z = 0) (hη : …)
     (s : Finset (∀ i, smoothZeroOneSections G
       (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber))
     (hs : Codisjoint (S₀.sobolevL A p 0 hkp).range
       (Submodule.span ℝ ((fun σ i ↦ smoothZeroOneSectionsToSobolev (A i) p (σ i)) '' s)))
     (hK : ∀ σ ∈ s, ∃ e : E, ∀ i y v,
       (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y ((σ i).val y v) =
         η.toFun u₀ ⟨i, y⟩ e v) :
     Function.Surjective ((ofDelbarEqZero G h hη).sobolevL A p 0 hkp)`,
     with `hη` the hypothesis of `ofDelbarEqZero` and `S₀` the
     splitting `ofDelbarEqZero G h _` of the zero perturbation
     `(0 : Perturbation C E J)`, whose hypothesis `hη` is
     `Perturbation.contMDiff_zero_toFun_comp` (`Linearization.lean`):
     the operator parts `D i` of the two splittings are the same
     linearized operators, so the range for `η` contains that for the
     zero perturbation and the Sobolev forms of every `K i e`, hence each
     form of `s`; `hs` then gives `⊤`. `exists_finite_span_cokernel`
     for `S₀` gives `s` and `hs`, for `p := 3`, `k := 0` and `Z` the
     flag points and the marks of `m'`.
   - In `Stabilization.lean`, the regularity of the thickened map of
     step 5 at its own map and vectors: for `w` the unfoldings of
     `hc.unfolding b`, `IsRegularAt x'.curve.data (x'.regPerturbation w)
     x'.u x'.e`, for `x' := ThickenedMap.ofStableMap …` built with
     `α.E := c.Γ → (s → ℝ)`,
     `α.ρ := (trivial ℝ c.Γ (s → ℝ)).funLeft c.Γ` and
     `α.perturbation := equivariantExtension λ₀`, `λ₀` the linear map
     from `s → ℝ` sending the basis vector of `σ ∈ s` to the
     extension of step 3 of the form read from `σ` through
     `fiberEquiv` (the inverse of the reading in the proof of
     `isRegularAt_of_surjective_sobolevL`). By
     `isRegularAt_of_surjective_sobolevL` for the splitting
     `ofDelbarEqZero` of `x'.regPerturbation w` at `(x.u, 0)`: its
     hypothesis `hη` is `contMDiff_frozenPerturbation_toFun_comp` after
     `regPerturbation_toFun_u`; `h0` is
     `delbar_add_regPerturbation_eq_zero`; and `hK` of the lemma above
     holds with `e := Pi.single α (Pi.single 1 (Pi.single σ 1))`,
     by `equivariantExtension_single_one`, step 3, and the fact that a
     `(0,1)`-form is its own antilinear part. That this splitting is one
     of `regPerturbation`, with no term from the marks, is
     `Perturbation.sectionDeriv_eq_toFun_deriv_of_eq_zero`
     (`PerturbationDeriv.lean`), which `ofDelbarEqZero` uses at
     `e = 0`.

   The theorem then follows: by `mk_mem_regLocus_iff`, the class of
   `x'` is in the regular locus (step 6 and the regularity above), it is
   in the zero set (step 5), the datum lies in `UnfoldableDatum 𝒰` since
   its chart is in `unfoldableCharts 𝒰 α.r` (step 2), and its footprint
   is `y` (step 5, with `Groupoid.IsoClasses.mk` surjective).

### `ImplicitAtlas.lean`

The atlas and the invariants. Imports `Gromov.lean`, `Stabilization.lean`
and *Virtual fundamental class*.

- `virtualDim hω hF g n β : ℤ := 6 * g - 6 + 2 * n + 2 * m * (1 - g) + 2 * ⟨c₁, β⟩`,
  for `hω : ω.IsNondegenerate` and `hF : finrank ℝ E = 2 * m`, with $c_1$
  the library's `TauCeti.SmoothTwoForm.IsNondegenerate.firstChernClass`
  of $\omega$, which is $c_1(TX,J)$ for every tame $J$, and the pairing with
  `TauCeti.secondHomology M` through the Kronecker map (Tau Ceti's
  `Algebra/Homology/Kronecker.lean`; the building issue first looks for
  the integer pairing in the library and Tau Ceti). The formula is used
  for every $(g,n)$, stable or not, as in the plan.
- `atlas hω hF (hJ : ω.TamesSmoothFamily 𝓘(ℝ, PUnit) Jfam) (h𝒰 : IsUnfoldingCover 𝒰)
  (ht : HasTransitions 𝒰)
  (hc : CompactnessHypothesis …)
  (hg : GluingHypothesis 𝒰 Jfam ∅ (virtualDim hω hF g n β) β) :
  TauCeti.ImplicitAtlas (fun α ↦ α.val.chart.Γ) UnfoldableDatum.E
  UnfoldableDatum.ρ (fun I ↦ thickened … ↑I) (relabelAct f act) (moduli …)
  (virtualDim hω hF g n β)` for `P = PUnit`, indexed by the subtype
  `UnfoldableDatum 𝒰`, with the lifted obstruction spaces, the
  Kuranishi maps `relabelKuranishi f liftKuranishi` and the footprint maps
  `unfoldableFootprintMap` of `Thickening/Unfoldable.lean` (*Which
  unfolding*); and
  `atlasWithBoundary`, from
  `GluingHypothesis 𝒰 Jfam {0, 1} (virtualDim hω hF g n β + 1) β`, a
  `TauCeti.ImplicitAtlasWithBoundary` of dimension
  `virtualDim hω hF g n β + 1` for `P = unitInterval`, with boundaries the
  preimages of `{0, 1}` under `thickened.param`, whose boundary atlas
  is the disjoint union `TauCeti.ImplicitAtlasWithBoundary.union` of
  *Virtual fundamental class* of the atlases at the two ends, both indexed
  by that subtype
  (`boundaryAtlasIsoUnion`). Milestone line on `atlas`,
  `atlas_isLocallyOrientable` and `OrientationData.virtualOrientationSheafIso`:
  *Implicit atlas on the space of stable maps* (`3Q19D`, `ACZV4@1`), the
  first statement.
- `atlas_isLocallyOrientable (o : OrientationData
  (atlas …).toImplicitAtlasWithBoundary k) [Nontrivial k] (hΓ : …)`: the atlas is
  locally orientable, a consequence of the orientation data, as Pardon
  draws it from Proposition 9.2.6 (iii). Trivial stabilizers
  (`TauCeti.ImplicitAtlas.isLocallyOrientable_of_forall_eq_one`) are not
  available: an element of $\Gamma_I$ can fix a regular zero by moving the
  domain through an automorphism of the map that does not preserve the
  isomorphisms to the fibres, such as the deck involution $z\mapsto -z$
  of $u(z)=z^2$ on $\mathbb P^1$ for $D=\{1,4\}$ in a chart of the four
  points $\{\pm1,\pm2\}$ (#21934). The proof is
  `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_invariant_section`,
  planned in `Topology/ImplicitAtlas/LocallyOrientable/Boundary/Basic.lean`
  next to `isLocallyOrientable_iff_stalk` and added with building issue
  10, for any implicit atlas with boundary `𝒜`, `[Nontrivial k]` and
  `hΓ`: if for every `I` the sheaf of
  `regZeroSetOrientationEquivariantStructure 𝒜 k I` has a section over
  `Z_I` that is invariant under $\Gamma_I$ and whose germ spans the stalk
  at each point (what the fields `orientation` and
  `span_germ_orientation` below give), then `𝒜` is locally orientable. At a regular zero `x` fixed by
  `g`, the germ there is fixed by `g`. Since `k ⊗ o_(E_I)` is free of
  rank one, the stalk of the twisted sheaf at `x` is the module of linear
  maps `φ` from it to the stalk of `orientationSheaf k (X_I^reg)` at `x`,
  on which `g` acts by `φ ↦ σ_g ∘ φ ∘ τ(g⁻¹)`; a fixed vector spans it,
  so `g` fixes every `φ`, the condition of `isLocallyOrientable_iff_stalk`.
  `isLocallyOrientable_toImplicitAtlasWithBoundary_iff` then passes to
  `atlas`.
- `OrientationData 𝒜 k`, in `Topology/ImplicitAtlas/OrientationData.lean`
  under `TauCeti.ImplicitAtlasWithBoundary`, the orientation part of Pardon's
  Proposition 9.2.6 (*Decisions*), for a commutative ring `k : Type 1`
  (the universe of the index type, the thickened spaces, `moduli` and the
  lifted obstruction spaces `UnfoldableDatum.E` of
  `Thickening/Unfoldable.lean`, all of which the declarations of
  `Topology/ImplicitAtlas/OrientationSheaf.lean`, `Topology/ImplicitAtlas/OverlapOrientation.lean` and
  `Topology/ImplicitAtlas/VirtualOrientationSheaf.lean` ask for in the universe
  of `k`), and an
  implicit atlas with boundary `𝒜`, stated for any such atlas and used
  for `atlasWithBoundary`
  and `(atlas …).toImplicitAtlasWithBoundary` for `P = PUnit`. The regular
  locus $X_I^{\rm reg}$ has the charts
  `TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace` of the atlas's
  product model at `J = I`, half-space charts at the boundary, and the
  orientation line of `E_I` is Tau Ceti's `TauCeti.orientationModule` of
  `∀ α : I, UnfoldableDatum.E α` over `k`, with the action of $\Gamma_I$
  through `Representation.orientation`. A structure, with:
  - `orientation I`: a section over all of `Z_I`, invariant under
    $\Gamma_I$ (an element of `invariantSubmodule`,
    `mem_invariantSubmodule_regZeroSetOrientationEquivariantStructure_iff`),
    of the sheaf of
    `regZeroSetOrientationEquivariantStructure 𝒜 k I`, the orientation
    sheaf of $X_I^{\rm reg}$ tensored with the dual orientation line of
    `E_I`, restricted to the regular zero set `Z_I`;
  - `span_germ_orientation`: its germ at each point spans the stalk, so it
    is an isomorphism of $\mathfrak o_{X_I^{\rm reg}}$ with
    $\mathfrak o_{E_I}$ on `Z_I`;
  - `chartOrientationSheafIso_orientation`: for `h : I ⊆ J`,
    `chartOrientationSheafIso 𝒜 k h` maps the section of
    `chartOrientationSheaf 𝒜 k I` that `orientation I` gives
    (`invariantPushforwardObjEquiv`), restricted to $V_I\cap V_J$, to the
    restriction of the one that `orientation J` gives.

  Of Pardon's word "canonical" it records these three properties, which
  are what the trivialization uses, and nothing of how the isomorphism
  comes from the linearized operators; it is stated on `Z_I`, the part of
  $X_I^{\rm reg}$ that the virtual orientation sheaf uses.
- `OrientationData.virtualOrientationSheafIso (o : OrientationData 𝒜 k)`,
  in `Topology/ImplicitAtlas/OrientationData.lean`: the
  virtual orientation sheaf of *Virtual fundamental class* is isomorphic
  to the constant sheaf `k`, by the family of sections of the
  `chartOrientationSheaf 𝒜 k I` that `o` gives, which is compatible and
  generates every stalk.
- `OrientationData.restrictEnd (o : OrientationData (atlasWithBoundary …) k)
  (i : unitInterval) (hi : i = 0 ∨ i = 1)`: the orientation data of the
  atlas of `Jfam i` (`P = PUnit`), the end `i` of `boundaryAtlasIsoUnion`:
  the image of `o.orientation I` under `orientationSheafBoundaryMap` on
  $X_I^{\rm reg}$, whose boundary at `i` is the regular locus of that
  atlas (*Regular locus*), read through that identification, and negated
  at `i = 0`, since the boundary of `[0, 1]` is $\{1\}-\{0\}$.
- `gromovWittenClass (h : 2 < 2 * g + n)`, for orientation data
  `o : OrientationData (atlas …).toImplicitAtlasWithBoundary k` with
  `k := ULift.{1} ℚ`, the rational coefficients of *Coefficients and
  cohomology* in `Type 1`: the
  pushforward of the virtual fundamental class, with the trivialization
  `o.virtualOrientationSheafIso`, along
  `stabilizedEval : moduli → curveModuli g n 0 × (Fin n → M)`,
  which forgets the map and stabilizes the domain (`AuxiliaryMarkedCurve.stabilize` of
  `NodalGluing/ContractionStep.lean`), with `continuous_stabilizedEval` under
  `DeligneMumfordHypothesis g n`: on the zero set of a one-element
  thickening it is `forgetStabilize` of the chart point and the values at
  the marks.
- `gromovWittenClass_eq` (Lemma 9.3.2): for tame `J₀`, `J₁`, a smooth path
  of tame structures between them (through a compatible structure, along
  Tau Ceti's contraction
  `TauCeti.ContMDiffAlmostComplexStructure.tameCayleyContraction`, which
  scales the Cayley coordinate linearly), the hypotheses and
  orientation data `o` for the path, the classes of the two ends for the
  orientation data `o.restrictEnd 0 _` and `o.restrictEnd 1 _` agree,
  by the disjoint-union and cobordism properties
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
  and Mathlib's `Analysis/Normed/Operator/Fredholm/`); Sobolev sections,
  their Morrey embedding and the realizations of real Cauchy–Riemann
  operators (`Geometry/Manifold/VectorBundle/Sobolev/`).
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
  isomorphisms on charts
  (`AlgebraicTopology/Singular/LocalHomology/OrientationSheaf/Basic.lean` and
  `Topology/ImplicitAtlas/VirtualOrientationSheaf.lean`); the virtual
  fundamental class, the union of two atlases with one index set, and the
  class's disjoint-union and cobordism properties (`VirtualClass/Basic.lean`,
  `Topology/ImplicitAtlas/Union.lean`, `VirtualClass/Properties.lean`).

## Building issues

In order; each names what it waits for.

1. `Basic.lean`. Tau Ceti only; can start at once.
2. `Linearization.lean`, without `isRegularAt_iff_surjective_sobolevL` and
   the Fredholm statements. Waits for 1.
3. `Sobolev/Basic.lean`, then `Sobolev/Regularity.lean`: the Sobolev
   realization, the Fredholm and cokernel statements, and the Sobolev
   comparison. Waits for 2 and for the comparison of the linearization of
   $\bar\partial_J$ at a zero with Tau Ceti's operator (#19138);
   `Sobolev/Regularity.lean` waits for `Sobolev/Basic.lean`.
4. `DomainCurve.lean`: `curveModuli`, `CurveChart`, the topology and
   `DeligneMumfordHypothesis` without its clause on `forgetStabilize`.
   Tau Ceti only; can start at once.
5. `DomainCurve.lean`: `forgetStabilize` and the last clause of
   `DeligneMumfordHypothesis`, with `AuxiliaryMarkedCurve.stabilize` in
   `NodalGluing/ContractionStep.lean`. Waits for 4.
6. `Thickening/Basic.lean` and `Thickening/Datum.lean`: `Datum`, thickened maps
   and spaces with their topology, actions, Kuranishi and footprint maps. Waits for 2, for
   `delbar`, and 4, for the charts.
6a. `DeligneMumford.lean`: `CurveChart.Unfolding`, the theorem
    `CurveChart.unfolding_eventuallyEq` and `CurveChart.HasUnfoldings`,
    and `DeligneMumfordHypothesis` moved there, with `HasUnfoldings` in
    its covering clause.
    Waits for 5.
6b. `Thickening/Regular/`: `movingPullback`, the frozen term, the mark
    term and `regPerturbation`, with the fields of `Perturbation`. Waits
    for 6 and 6a.
6c. `Thickening/Regular/MovingPullback/Basic.lean`: following the marks along a
    smooth family, with the first-order motion in
    `Thickening/Regular/MarkTerm/Basic.lean`;
    `Thickening/Regular/RegPerturbationDeriv.lean`:
    `sectionDeriv_movingPullback_eq`.
    Waits for 6b.
7. `Thickening/Regular/`: the regular locus. Waits for 2 and 6c.
8. `Gromov.lean`, with `Thickening/Unfoldable.lean`. Waits for 7, for the
   regular loci of the gluing hypothesis.
8a. `StableMap/FibreChart.lean`: `NodalCurveFamily.exists_fibreChart`, and
    `Geometry/Manifold/Submersion/FiberChart.lean`: `fiberTransport` with its
    lemmas. Waits for 4.
8b. `StableMap/Transition.lean`: `CurveChart.fibreWithMarks`,
    `CurveChart.Transition` and `StableMap.HasTransitions`. Waits for 4.
8c. `Thickening/ChartRead.lean`: `chartBase`, `chartRead` and the lemmas
    of `C⁰` closeness (*The homeomorphism axiom*, the definitions of
    step 1, and step 2). Waits for 6 and 8a.
8d. `SymplecticGeometry/Analysis/Complex/CauchyRiemann/DerivativeBound.lean`:
    the bound on derivatives by rescaling (step 1, part (d)). Waits for nothing in
    this part.
8e. `Thickening/FibreRegularity.lean`: the graph coordinates, the
    structure `J̃` and the equation of `W_c` (step 1, parts (a)–(b)).
    Waits for 8c.
8f. `Thickening/FibreRegularity.lean`: the standard domain;
    `Thickening/SliceRegularity.lean`:
    `PresentedMap.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport`
    (step 1, parts (c) and (e)). Waits for 8d and 8e.
8g. `Thickening/FootprintHomeomorph.lean`: the persistence of transverse
    intersections, `PresentedMap.exists_continuousOn_isTransverse` (step 3). Waits
    for 8f.
8h. `Thickening/FootprintSection.lean`: `thickened.exists_extend`,
    `thickened.continuousAt_extend`, and both theorems for `A ≠ ∅`
    (steps 4–5). Waits for 8b, 8g and the continuity of the footprint
    maps (#22027).
8i. `Thickening/FootprintSection.lean`: the case `A = ∅` and both
    theorems for all `A` (step 6). Waits for 8h, 8k and 8l.
8j. `Thickening/FootprintMap.lean`: `footprintMap_eq_footprintMap_iff`
    (step 5, last part). Waits for 6.
8k. A refactor: `StableMap/NormalizationLift.lean`:
    `CurveChart.contMDiffAt_normalizationLift`, for every chart (step 1);
    the lemmas that take an unfolding or `HasUnfoldings` only for the
    smoothness of the lift, from `DeligneMumford.lean` to
    `Thickening/FootprintSection.lean` and `Thickening/Extension.lean`,
    lose that hypothesis, with every use. Waits for 8h.
8l. A refactor: the first countability of `thickened A` with no
    hypothesis on the total spaces of the charts (step 1):
    `TopologicalSpace.Compacts.firstCountableTopology_of_forall_isCompact`,
    `IsLindelof.exists_isOpen_superset_pseudoMetrizableSpace`,
    `NodalCurveFamily.locallyCompactSpace` and
    `NodalCurveFamily.exists_isOpen_mem_secondCountableTopology`; then
    `firstCountableTopology_thickened` and the lemmas of
    `Thickening/WeakSolution.lean`, `Thickening/SliceRegularity.lean`,
    `Thickening/FootprintHomeomorph.lean` and
    `Thickening/FootprintSection.lean` drop
    `[∀ γ : A, PseudoMetrizableSpace γ.val.chart.X]`, with every use.
    Waits for 8h.
8m. `Thickening/Presented.lean`: `PresentedMap`'s
    topology, `firstCountableTopology` and `thickened.toPresented`, with
    `PresentedMap`, its points, image in the charts and graph in
    `Thickening/Basic.lean`, extended by `ThickenedMap`, and
    `firstCountableTopology_thickened` moved here and proved through them
    (*Every Gromov neighbourhood contains one of Pardon's sets*, step 3).
    Waits for 8l.
8n. A refactor: `Thickening/ChartRead.lean` for presented maps (step 4),
    with every use read through `thickened.toPresented`. Waits for 8m.
8o. A refactor: `Thickening/FibreRegularity.lean` for presented maps
    (step 4). Waits for 8n.
8p. A refactor: `Thickening/WeakSolution.lean` and
    `Thickening/SliceRegularity.lean` for presented maps (step 4). Waits
    for 8o.
8q. A refactor: step 3 of *The homeomorphism axiom* in
    `Thickening/FootprintHomeomorph.lean` for presented maps (step 4).
    Waits for 8p.
8r. `Thickening/OfGraphDatum.lean`: `GraphDatum.toPresentedMap`, over
    `Datum.ofPerturbationForms ∅ h c Fin.elim0` (step 3),
    `PresentedMap.toThickenedMap`,
    `PresentedMap.exists_continuousAt_toThickenedMap` and
    `exists_graphSet_subset_of_mem_nhds` (steps 5 and 6); this is
    #24432. Waits for 8q and `StableMap/GraphNeighbourhood.lean`
    (#24430).
9. `Stabilization.lean`: Lemmas 9.2.7 and 9.2.8. Waits for 3 and 7.
   The covering axiom follows in 9a–9g (*`Stabilization.lean`*, steps
   1–7).
9a. `DeligneMumford.lean`: `IsUnfoldingCover` (#22538). Waits for 6a.
9b. `Thickening/Equivariant.lean`: the actions on the smooth locus and
    on the relative forms and `equivariantExtension`
    (step 4). Waits for 6.
9c. `Thickening/Extension.lean`: the local pieces of step 3. Waits for
    6, 6a and 8a.
9d. `Thickening/Extension.lean`: `exists_mem_perturbationForms_pullback_eq`,
    by a partition of unity (step 3). Waits for 9c.
9e. `Thickening/Basic.lean`: `ThickenedMap.subsingleton_aut` (step 6) and
    `ThickenedMap.ofStableMap` (step 5); `Thickening/OfStableMap.lean`:
    its footprint (step 5). Waits for 6.
9f. `Sobolev/Regularity.lean`:
    `LinearizationSplitting.surjective_sobolevL_ofDelbarEqZero` (step 7,
    first part). Waits for 3.
9g. `DeligneMumford.lean`: `IsUnfoldingCover.exists_auxiliaryIso`
    (step 2); `Stabilization.lean`: the regularity of step 7 and
    `exists_datum_mem_footprint` (step 1). Waits for 9, 9a, 9b, 9d, 9e
    and 9f.
10. `ImplicitAtlas.lean`: `virtualDim`, `atlas` and `atlasWithBoundary`
    over `UnfoldableDatum 𝒰`, local
    orientability, `OrientationData` (in
    `Topology/ImplicitAtlas/OrientationData.lean`) and the trivialization. Waits for
    7, 8, 8i, 8j, 9g, `Topology/ImplicitAtlas/OverlapOrientation.lean` and
    `Topology/ImplicitAtlas/VirtualOrientationSheaf.lean` of *Virtual fundamental class* (#17424), for `OrientationData`, and
    `Topology/ImplicitAtlas/Union.lean` of *Virtual fundamental class*
    (#17430), for the boundary atlas of `atlasWithBoundary`.
11. `ImplicitAtlas.lean`: `OrientationData.restrictEnd`,
    `stabilizedEval`, `gromovWittenClass` and `gromovWittenClass_eq`.
    Waits for 5, 10 and
    `VirtualClass/Properties.lean` of *Virtual fundamental class*.
12. `Sobolev/Thickening.lean`. Waits for 3 and 7.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on
  moduli spaces of pseudo-holomorphic curves*, Geom. Topol. 20 (2016),
  779–1034][Pardon2016], §9 and Appendix B.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic
  Topology*][McDuffSalamon2012], Proposition 3.1.1 and Appendix C.
* [J. W. Robbin and D. A. Salamon, *A construction of the Deligne–Mumford
  orbifold*, J. Eur. Math. Soc. 8 (2006), 611–699][RobbinSalamon2006],
  universal unfoldings.
