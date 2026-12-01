# Likely Errors in Papers

## 1. `hope.tex` — Sound and Complete Refinement for SSA with Substructural Effects

### Corrupted Content

| Line | Issue | Fix |
|------|-------|-----|
| 281–292 | Body text about strong Conway iteration operators is spliced into the middle of the `<concept_desc>` CCSXML tag. The tag should just contain `Theory of computation~Type theory` but instead contains a large chunk of paper content before the closing tag. | Remove the spliced content from the XML block. It appears to belong elsewhere in the paper (or in the full version `complete-refinement-ssa.tex`). |

### Typos

| Line | Issue | Fix |
|------|-------|-----|
| 357 | `Peephole rewrties` | `Peephole rewrites` |

---

## 2. `denotational-semantics-of-ssa.tex` — The Denotational Semantics of SSA

### Corrected expression equations and completeness

This is the maintained LaTeX source for the equality calculus in the expression
completeness theorem at `69a8126`, line 4408. The arXiv entry points to the
`debruijn-ssa` mechanization, whose artifact branch contains Lean. The separate
`complete-refinement-ssa.tex` submission presents directed substructural
refinement. The thesis LambdaIter chapter also presents a separate iterative
calculus. The repository and publication records identify no standalone
LambdaIter manuscript governing this theorem. [arXiv v2](https://arxiv.org/abs/2411.09347v2) · [artifact branch](https://github.com/imbrem/debruijn-ssa/tree/toplas-artifact)

- The rule figures now use the right summand type in `case`, both primed
  components in pair congruence, explicit primitive congruence, capture-avoiding
  substitution of the pure argument into the body in unary beta, and the
  product's two component types in `let1-let2`. In `let1-abort`, the scrutinee
  must be the premise `a : 0`; the printed `b` is a continuation under `y : A`.
  The corrected rule with `b = y`, bracketed by let eta, gives
  `abort a ≈ let x = a; abort x` even at an impure bound. The pinned Lean
  mechanization already uses this conversion in `Eqv.seq_zero` and
  `Eqv.packed_abort_den`. [Pinned rewrite](https://github.com/imbrem/debruijn-ssa/blob/316bd9a6511d165b5d1d0042956a72e0f5547091/DeBruijnSSA/BinSyntax/Syntax/Rewrite/Term/Step.lean#L28) · [Pinned abort calculation](https://github.com/imbrem/debruijn-ssa/blob/316bd9a6511d165b5d1d0042956a72e0f5547091/DeBruijnSSA/BinSyntax/Rewrite/Term/Compose/Sum.lean#L446)
- Silmaril's `PaperExpression.Wf` uses invariant types, a common upper effect
  bound, and bottom-annotated binders. The displayed manuscript contexts are
  the all-bottom instance. Its `Source.Eqv` uses a structurally initial pure
  slot for the initial rule. Such a slot gives a pure term of type `0` by
  destructuring a product or casing on a sum of initial types. Conversely,
  given any pure `e : 0`, let-bind it to a fresh variable, use initiality
  under that binder, and eliminate the let by pure beta on each side. Thus
  the written pure-witness form and the slot-based form generate the same
  initial equations. [Written typing](https://github.com/hiloopai/silmaril-lean/blob/570a0b75f62f4cab39908f86596e8f08d2ff1fa3/Silmaril/SSA/Isotope/LetIter/PaperExpression/Defs.lean#L70) · [Source equations](https://github.com/hiloopai/silmaril-lean/blob/570a0b75f62f4cab39908f86596e8f08d2ff1fa3/Silmaril/SSA/Isotope/LetIter/PaperExpression/Source/Defs.lean#L15)
- Native exact LetIter has a genuine missing equation. `closedReflection_fails`
  separates `abort (op true ())` from its sequenced form in the exact
  quotient despite equality of their categorical denotations. `AbortEquiv`
  adds the two orientations as typed primitive steps. The corrected written
  calculus derives them already. The thesis's pure let distribution over
  abort also gives the equation for a pure scrutinee by let eta. Its directed
  distribution rule carries a polarity, a mover premise, and an unrestricted
  effect quantity. The abort calculation here uses symmetric equality with
  no such refinement premises. [Native obstruction #2522](https://github.com/hiloopai/silmaril-lean/pull/2522) · [Repair #2670](https://github.com/hiloopai/silmaril-lean/pull/2670) · [Source derivation #2894](https://github.com/hiloopai/silmaril-lean/pull/2894) · [Thesis abort rules](https://github.com/imbrem/thesis/blob/69a8126f2d3eb6d32050e0bd9511251b33dbcea7/thesis/type-theoretic-ssa/lambda-iter/theory.typ#L723)
- The paper's expression models are distributive Freyd categories with a
  wide pure subcategory and shared finite coproducts, including the empty
  coproduct. The top-effect syntactic model takes the image of pure arrows
  under effect weakening as its wide pure subcategory. Native categorical
  validity theorems quantify over typing-coherent strong Elgot Freyd models
  with shared tensor, central unit, and pure interpretations of pure
  primitives. The first theorem uses the signature universe for objects and
  homs. The locally small version uses small signatures, `Type 1` objects
  and `Category.{0}` homs. Both allow arbitrary finite bound contexts and
  empty free context. The named variant additionally allows free contexts
  with all slots addressable by name. The conclusion is native `AbortEquiv`.
  [Same universe #2753](https://github.com/hiloopai/silmaril-lean/pull/2753) · [Locally small #2759](https://github.com/hiloopai/silmaril-lean/pull/2759) · [Named #2778](https://github.com/hiloopai/silmaril-lean/pull/2778)
- Fixed-bound packing and unpacking are inverse. Reflecting equality after
  weakening to top additionally requires injectivity on the packed hom-set.
  Native validity and reflection of individual native generators leave open
  proofs with above-bound or iterative intermediate terms. The mixed-signature
  conservativity theorems handle arbitrary native intermediates with two
  written endpoints at their original bound. #3163 covers atomic results,
  #3190 covers arbitrary result types, and #3201 covers arbitrary pure finite
  contexts. The first two require pure atomic inputs. All use decidable base
  sorts and finite-arity primitives with atomic arguments and either an
  atomic result or a binary sum of atomic payloads, with non-bottom sum
  instructions. Empty result endpoints are impossible at atomic inputs
  under these hypotheses. The two directions at top and at the original
  bound imply injectivity for the supported signature. General primitive
  profiles, including pure sum instructions and arbitrary compound or
  empty primitive endpoints, require a further source reflection argument
  or a direct proof of effect-weakening injectivity. [Fixed-effect quotient #2837](https://github.com/hiloopai/silmaril-lean/pull/2837) · [Atomic results #3163](https://github.com/hiloopai/silmaril-lean/pull/3163) · [Structured results #3190](https://github.com/hiloopai/silmaril-lean/pull/3190) · [Pure contexts #3201](https://github.com/hiloopai/silmaril-lean/pull/3201)
- The opt-in intrinsic API in #3218 exposes `abortClass_eq_iff` for
  `AbortEquiv pe` at fixed contexts, result type, and endpoint effect bound.
  The default thesis `Syn.setoid` uses exact `LocallyNameless.Eqv`.
  At bottom purity, `abortClass_ofLowering_eq_iff` restates #3201 as
  equality of intrinsic classes under the same hypotheses. Identifying
  these classes with the paper's syntactic expression model is a separate
  comparison. [Pinned intrinsic API](https://github.com/hiloopai/silmaril-lean/tree/936ebcfcb7d19c28387a3d2ac441da1770ff4b29/Silmaril/SSA/Isotope/LetIter/AbortSequence/Intrinsic)
- The native nonrepresentability theorem uses an iterate that makes a
  visible sum request, returning on a left reply and looping on a right
  reply. It has observable prefixes of unbounded length. Each candidate
  written expression has a finite visible-depth bound in the same model.
  This excludes a readback for that native endpoint. Source-to-source
  conservativity compares two endpoints in the image of the translation.
  [Nonrepresentability #3152](https://github.com/hiloopai/silmaril-lean/pull/3152)

### Entry-let sequencing for regions

The written region judgment in the equational-theory section has CFG eta at
arbitrary finite arity, as used by the written Regions completeness statement
(now Conjecture 5.15). An
explicit derivation now shows where label substitution weakens the block
table under the moved entry let. The legacy `debruijn-ssa` artifact also has
arbitrary-arity re-entry substitution in `Region.Eqv.cfg_eq_ucfg`. Standard
Silmaril `Paper.Eqv` is a selected exact region presentation with unary
literal CFG eta, unary codiagonal and structural uniformity, and
constructor-value guards on substitution. The obstruction concerns this
selected presentation. The written full region relation and the legacy
quotient both admit the entry-let derivation. The loop-free Expressions theorem
and the directed substructural refinement theorem have different judgments.
[Standard relation](https://github.com/hiloopai/silmaril-lean/blob/73957f930c001ac0b4d74abb8e5d6a00e947249c/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Defs.lean#L29) · [Legacy re-entry equation](https://github.com/imbrem/debruijn-ssa/blob/316bd9a6511d165b5d1d0042956a72e0f5547091/DeBruijnSSA/BinSyntax/Rewrite/Region/LSubst.lean#L682)

- Merged #4035 proves `flatRequest_ne_moved` and
  `flatRequest_arrow_ne_moved` for the two-transfer unit witness. Merged
  #4049 proves `flatRequest_denoteArrow_eq` and `denoteArrow_not_injective`
  for those same singleton classes. The model hypotheses are a strong
  Elgot Freyd functor between distributive categories with finite
  coproducts, a central unit, an equality-induced shared tensor comparison,
  exact type and instruction interpretations, and `RegionTypingCoherent`.
  The paper's categorical interpretation uses the wide pure subcategory
  with shared tensor. The mechanized claim uses its explicitly stated
  hypotheses. The separate one-transfer readback fixture from #3989 is
  outside the separation result. The public theorem
  `flatRequest_valid_and_arrow_ne_moved` packages validity over the locally
  small models and inequality in standard `Paper.TypeCategory`.
  [Non-derivability](https://github.com/hiloopai/silmaril-lean/blob/73957f930c001ac0b4d74abb8e5d6a00e947249c/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/EntryLet/Obstruction/Thms.lean#L46) · [Categorical reflection boundary](https://github.com/hiloopai/silmaril-lean/blob/96bd094b4bb229ef2e0fa076b0bfa55dbce27c25/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/EntryLet/Obstruction/Categorical/Thms.lean#L37) · [Public counterexample](https://github.com/hiloopai/silmaril-lean/blob/0bd37c2a1d67e6395089478d9f6d546ee81214b5/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/EntryLet/Obstruction/Categorical/Validity/Thms.lean#L14-L21)
- `denoteRegion_cfgEntryLet` proves soundness for arbitrary exactly typed
  tables. The opt-in `Paper.WithEntryLet` API merged in #4066
  uses the constructor-branch instance as its typed seed and closes it
  under contexts. The extension equates the witness. The structural
  uniformity proof for commuting squares in the extended quotient remains
  a term-model obligation.
  [Soundness at arbitrary arity](https://github.com/hiloopai/silmaril-lean/blob/96bd094b4bb229ef2e0fa076b0bfa55dbce27c25/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Dispatcher/Sequencing/EntryLet/Thms.lean#L36) · [Opt-in witness equality](https://github.com/hiloopai/silmaril-lean/blob/882c892e7e47db328ac917ce67ae8b9dfda36c1a/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithEntryLet/Example/Thms.lean#L27) · [Merged #4066](https://github.com/hiloopai/silmaril-lean/pull/4066)
- `WithEntryLet` still fails categorical reflection. The product witness
  destructures `(tick (), ())` at the entry of a two-label CFG whose local
  transfers carry `Unit` and then `Unit × Unit`. The input context is empty,
  the sole exit carries `Unit`, and all branch arguments are constructor
  values. `DestructureFixture.move_ne` separates the original region from
  the one with destructuring moved outside the CFG. `entryLet₂` derives
  that same equation in `WithBoundEntryEta` at arbitrary arity under exact
  typing. Its soundness makes the pair universally equal in the stated
  model class. `DestructureFixture.strict` also separates the original
  from its once-bound re-entry form in `WithEntryLet` while equating them
  in `WithBoundEntryEta`. The written rules derive product sequencing by
  lifting label substitution past both product binders.
  [Typed fixture](https://github.com/hiloopai/silmaril-lean/blob/0bd37c2a1d67e6395089478d9f6d546ee81214b5/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/EntryLet/Obstruction/Destructure/Defs.lean#L15-L36) · [Product sequencing](https://github.com/hiloopai/silmaril-lean/blob/0bd37c2a1d67e6395089478d9f6d546ee81214b5/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Comparison/Thms.lean#L60-L69) · [Separation theorems](https://github.com/hiloopai/silmaril-lean/blob/0bd37c2a1d67e6395089478d9f6d546ee81214b5/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Comparison/Thms.lean#L99-L111)
- The once-bound CFG eta seed is sound for arbitrary exactly typed entries
  and tables, and its contextual closure includes unary `WithEntryLet`.
  General reflection for `WithBoundEntryEta` on its own remains open. The
  repaired relation of Theorem 5.14, below, contains its seed.
  [Inclusion](https://github.com/hiloopai/silmaril-lean/blob/0bd37c2a1d67e6395089478d9f6d546ee81214b5/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Comparison/Thms.lean#L27-L31) · [Once-bound soundness](https://github.com/hiloopai/silmaril-lean/blob/0bd37c2a1d67e6395089478d9f6d546ee81214b5/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Thms.lean#L74-L96) · [Reflection scope](https://github.com/hiloopai/silmaril-lean/blob/0bd37c2a1d67e6395089478d9f6d546ee81214b5/docs/projects/ssa-categorical-reflection.md)

### Regions completeness theorem (Theorem 5.14)

The written Theorem 5.14 claimed completeness of the full written region rules
for `Th(·,·)` at pure contexts, and initiality of `Th(·,·)` among λSSA models.
That statement is not checked. The manuscript now states Theorem 5.14 as the
checked result below. The written statement is Conjecture 5.15, and its
appendix argument (C.7) is labelled a historical argument. All Lean links are
pinned to silmaril-lean
[`65e65e8`](https://github.com/hiloopai/silmaril-lean/tree/65e65e8d15f045d870f0cf38cfc19df898104930),
the merge of [#6773](https://github.com/hiloopai/silmaril-lean/pull/6773),
after [#6771](https://github.com/hiloopai/silmaril-lean/pull/6771) and
[#6772](https://github.com/hiloopai/silmaril-lean/pull/6772).

- **Relation.** `LambdaSSA.Complete.Eqv` is
  `WithCaseBind.WithBinaryLetReturn.Eqv` at purity annotation `false`, with
  every instruction effectful. It is the least relation that contains the
  default `Paper.Eqv` derivations and the exactly typed instances of the seeds
  `WithAdministrativeReturns.Step`, `WithGuardedTablePacking.Pack`,
  `WithPhaseUniformity.PhaseUniform`, `Paper.WithBoundEntryEta.Step`,
  `WithInstructionFreeDestructure.DestructureReturn`,
  `Paper.WithPairReturns.Step`, `BinaryLetBind.Step`,
  `WithSumSequencing.Step`, `Paper.WithCaseBind.Step` and
  `WithBinaryLetReturn.Step`. It is closed under the `Extension.Eqv`
  contextual rules: symmetry, transitivity, `let₁`, `let₂`, `case` and
  finite-arity `cfg` congruence, label substitution at value branches,
  branch-value substitution and label renaming. It is also closed under
  uniformity along `InstructionFreeReturn` state maps. The checked
  definitions are authoritative.
  [Complete relation](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Complete/Defs.lean#L32-L46) · [Contextual rules](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Defs.lean#L17-L44) · [Uniformity and least closure](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Singleton/Uniformity/Defs.lean#L24-L51) · [Final seed](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/WithPairReturns/WithBinaryLetBind/WithSumSequencing/WithCaseBind/WithBinaryLetReturn/Defs.lean#L28-L44)
- **Model class.** The unchanged `WithGuardedTablePacking.Valid` quantifies
  over functors `J : V ⥤ C` with `V C : Type 1` and `Category.{0}` homs. `V`
  is symmetric Cartesian monoidal with finite coproducts and a distributive
  tensor. `C` is symmetric and distributive premonoidal with finite
  coproducts and Elgot iteration. `J` is a strong Elgot Freyd functor with a
  central unit and an equality-induced shared tensor comparison. The model
  also has a `TypeModel`, an `InstructionModel` and `RegionTypingCoherent`.
  [Model class](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/Reflection/Defs.lean#L29-L44) · [Typing coherence](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Categorical/Defs.lean#L234-L239)
- **Theorem.** `Complete.eqv_iff_valid` (`τ Φ : Type`) and
  `Complete.eqv_iff_valid₁` (`τ : Type 1`, `Φ : Type`) state
  `Eqv Γ r s L ↔ Valid hr hs`. They hold for an arbitrary `TypeFormers τ`, for
  every exactly typed pair at any capture and ordered exit list, including
  nested CFGs, with no premise. `ofRegion_eq_iff_valid` and
  `ofRegion_eq_iff_valid₁` restate them on `Complete.Class`.
  `valid_of_eqv` and `sound` hold at every universe.
  [Soundness and completeness](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Complete/Thms.lean#L47-L97) · [Reflection at `Type 1`](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Witness/Region/Thms.lean#L90-L141) · [Reflection at `Type`](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Witness/Region/Small/Thms.lean#L35-L40)
- **Legacy `Paper.Eqv`.** The default relation is unchanged and not
  redefined. So are the `FreeCode` modules and the `LambdaSSA` aggregate,
  which does not import `Complete`. `Complete.eqv_of_paper` includes
  `Paper.Eqv`, and `Complete.Example.paper_lt_complete` makes the inclusion
  strict with the two-transfer `flatRequest`/`movedRequest` witness at
  `Ty Empty`, `Γ = L = [Unit]`. `FreeCode.Eqv` is the instance `τ = Ty κ`
  (`Complete.freeCode_eqv_iff`).
  [Inclusion](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Complete/Thms.lean#L38-L45) · [Strictness](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Complete/Example/Thms.lean#L57-L83) · [Free-code instance](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Complete/Thms.lean#L99-L108)
- **Typing coherence does not restrict the type formers.**
  `RegionTypingCoherent` is a hypothesis on each model that `Valid`
  quantifies over, not on `τ`. It shrinks the model class. The chosen term
  model of the final closure is coherent at arbitrary type formers
  (`binaryLetReturn_regionTypingCoherent`). Lifted to `Type 1` objects when
  `τ : Type`, it is in the class, and the reflection proof instantiates it.
  Over free codes every model is coherent (`RegionTypingCoherent.freeCodes`).
  Over `Card`, `Cardinal.not_forall_regionTypingCoherent` gives a
  non-coherent model with the other structure. That model is excluded, and
  the theorem says nothing about it. The theorem still applies at `Card`:
  `Complete.Example.ofRegion_swap_eq_braid` relates the swap typed through
  `2 × 2` and the braid typed through `1 × 4`.
  [Chosen-model coherence](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/WithInstructionFreeDestructure/Model/Readback/Witness/Region/Thms.lean#L100-L128) · [Free-code coherence](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Categorical/Coherence/FreeCodes/Thms.lean#L32-L37) · [Cardinal counterexample](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Categorical/Coherence/Cardinal/Thms.lean#L50-L65) · [Cardinal equation](https://github.com/hiloopai/silmaril-lean/blob/65e65e8d15f045d870f0cf38cfc19df898104930/Silmaril/SSA/Isotope/LambdaSSA/Complete/Example/Thms.lean#L34-L51)
- **Still unproved.** Conjecture 5.15: completeness of the written region
  rules, completeness for the λSSA models of Section 5, initiality of
  `Th(·,·)`, and the pure-context form. No inclusion between `Complete.Eqv`
  and the written relation is checked in either direction. The model class
  of `Valid` adds local smallness, a central unit, a shared tensor and
  region-typing coherence, and no equivalence with the paper's models is
  checked. The default `Paper.Eqv` is incomplete. Completeness of
  `WithEntryLet`, `WithBoundEntryEta` alone, or any other named closure is
  not claimed. The appendix argument cites the legacy `debruijn-ssa` region
  quotient, which is not compared with the written rules. The `where`-fusion
  derivability remark in Section 4 and the final step of the Böhm-Jacopini
  proof (Appendix C.3) appeal to the written statement and are conditional
  on Conjecture 5.15.

### Constructor-known Bit operand

The printed Regions rules derive the exact witness via region case binding,
`let1-op`, `let1-case`, the selected region case beta rule, and two pure
region let beta steps. This route uses the correctly printed region
substitution `[a/x]r`. It works independently of the reversed substitution
in the printed expression beta figure and the omitted primitive congruence.
The expression case rules already select the branch as a let, and the
artifact's `Term.InS.let1_beta` performs the corresponding substitution.
The region derivation also works with both exits packed, since the reply
continuations stay fixed throughout. [Pinned term rules](https://github.com/imbrem/debruijn-ssa/blob/316bd9a6511d165b5d1d0042956a72e0f5547091/DeBruijnSSA/BinSyntax/Rewrite/Term/Setoid.lean#L217)

- #4812 proves `packed_ne` in default `Paper.Eqv` for both primitive labels
  and both known tags of `Bit = 1 + 1`. The `ask` primitive has type
  `Bit → Bit + Bit`. The singleton input has type `1`; the primitive
  operand is closed. Both cases pass the actual reply payload to its
  ordered exit, then Lean's `packExits` uses `inl p` and `inr (inl p)`
  to tag the payload `p` in the single exit type `Bit + (Bit + 0)`. The
  separating observation preserves default equations and inspects the
  primitive operand before supplying a reply. This is a mismatch between
  default `Paper.Eqv` and the full printed region equations.
  [Exact separation](https://github.com/hiloopai/silmaril-lean/blob/1d214b1b8a075d7ff492a9a6f608f8fac4d77a3c/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithCaseBind/BitQuery/RequestTree/Readback/Decision/Obstruction/Thms.lean#L17)
- In merged #4836, `default_denote_not_faithful` uses the
  same pair at label `false` and tag `false`. The categorical witness and
  `closed_packed_eq` apply to both choices of each. The model functor and
  contextual lifting theorem use a strong Elgot Freyd functor between
  distributive categories with finite coproducts, exact type and fixed
  instruction interpretations, `RegionTypingCoherent`, a central unit, and
  an equality-induced shared tensor comparison. The direct common
  denotation witnesses exist before adding the last three assumptions.
  The focused `WithCaseOperandBeta.Step.reduce` seed compares the two
  operands under the same opcode and typed reply continuations. It repairs
  this witness in the opt-in quotient. Faithfulness of the extended
  quotient is a separate obligation.
  [Categorical proof and focused repair](https://github.com/hiloopai/silmaril-lean/blob/432e09c5ee11cc2371150ec94a3183766a6e5ecb/Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithCaseBind/BitQuery/RequestTree/Readback/Decision/WithCaseOperandBeta/Thms.lean#L90)
- #4805 instead separates sequencing of a computed primitive operand in
  `WithTripling`. #4812's Bit separation persists after adding just the
  returned-call sequencing seed to default Paper. CALCO 2019 Remark 15
  concerns total Conway iteration terms and the commutative identities.
  Its equational completeness comparison is between semantic classes of
  iteration models. The judgment here is equality of typed SSA regions
  with interpreted primitives.
  [Computed-call result #4805](https://github.com/hiloopai/silmaril-lean/pull/4805) · [CALCO article](https://doi.org/10.4230/LIPIcs.CALCO.2019.13) · [Remark 15 formalization](https://github.com/hiloopai/silmaril-lean/pull/2644)

### Typos/Spelling Errors

| Line | Issue | Fix |
|------|-------|-----|
| 287 | `progam` | `program` |
| 306 | `millenium` | `millennium` |
| 567 | `We can we intuitively` | `We can intuitively` (duplicate "we") |
| 568 | `it sunique definition site` | `its unique definition site` |
| 647 | `requring` | `requiring` |
| 1607 | `substititon` | `substitution` |
| 2637 | `auxilliary` | `auxiliary` |
| 3038 | `reased` | `erased` |
| 3381–3382 | `Kliesli` (x2) | `Kleisli` |
| 5405 | `oF` | `of` |
| 7641 | `substitututions` | `substitutions` |

### Grammar/Missing Words

| Line | Issue | Fix |
|------|-------|-----|
| 892 | `many of techniques` | `many of the techniques` |
| 1909 | `it's` (possessive) | `its` |
| 2215 | `it's` (possessive) | `its` |
| 2219 | `it's` (possessive) | `its` |
| 3385 | `In particularly` | `In particular` |
| 3762 | `An distributive` | `A distributive` |
| 4436 | `given by given by` | `given by` (duplicate) |
| 8819 | `that that` | `that` (duplicate) |

### Mathematical Errors

| Line | Issue | Fix |
|------|-------|-----|
| 1505 | Substitution lemma (d): `\lbsubst{[\gamma]\sigma}{\Delta}` | Context argument appears swapped; should use `\Gamma` |
| 1538 | `[\lupg{\Gamma}_\Xi]` | Should be `[\lupg{\gamma}_\Xi]` (lowercase gamma = substitution, not context) |
| 2613 | `(\lhyp{\kappa_j}{B_j},)_{j \in I}` | Index set should be `J`, not `I` |
| 4952 | `d_A + B` | Should be `d_{A + B}` (subscript should include whole sum type) |
| 5571 | `P \lor C` | Should be `P \lor Q` (consistent with surrounding text) |
| 5649 | `\pi_r` typed as returning `A` | Should return `B` — right projection from `A \otimes B` |
| 6279 | `[R \otimes \iota_r, R \otimes \iota_l]` | Likely swapped: `[R \otimes \iota_l, R \otimes \iota_r]` |
| 7815 | `[\gamma, x \mapsto x]c` | Should be `[\gamma, y \mapsto y]c` — this is the `y : B` branch |

### LaTeX Errors

| Line | Issue | Fix |
|------|-------|-----|
| 1261 | Double period `..` | Remove one period |
| 4020/4023 | `\wbranch{\ell_i}{x_i}{t_i},)_i` | Missing opening parenthesis |
| 6500 | Stray backslash: `; \alpha \` | Remove trailing backslash |
| 7595 | Unmatched closing `)` | Fix parenthesization |
| 8562/8567 | Missing `\dnt{...}` wrapper around `\hasty` | Add `\dnt{}` |
| 8683 | `;\iota_r` inside `\dnt{...}` | Should be outside: `\dnt{...};\iota_r` |

### Content Issues

| Line | Issue |
|------|-------|
| 4426 | Missing word: `Objects $|\ms{Th}(\Gamma, \ms{L})|$ types` — missing "are" |
| 5879 | Incomplete sentence: `Note that the base case...` appears cut off |
| 8258 | Incomplete sentence ending with `since` followed by new `\item` |

---

## 3. `complete-refinement-ssa.tex` — A Complete Refinement System for Substructural SSA

### Paper build compatibility

The papers use `thmtools` for named theorem restatements. LaTeX 2026-06-01
also creates sibling-counter aliases, conflicting with `thmtools`' alias setup
([upstream issue #75](https://github.com/muzimuzhi/thmtools/issues/75)). The shared
`paper-theorems.sty` compatibility wrapper retains theorem naming and restatement
hooks while leaving alias creation to the new kernel. Older formats retain the
original package behavior. This fixes the `\c@conjecture already defined` error
reported by PR CI before reaching the corrected refinement rules.

### Corrected refinement-rule formation

The following corrections were checked while mechanizing the written calculus.
Line numbers in this subsection refer to commit
`3691b30e7a4e2f9cd263a9f6701507329b457d6b`. They are applied to the
LaTeX source and the corresponding Typst imports; unrelated entries below
remain an audit ledger, not a claim that all listed issues are fixed.

| Rule / original lines | Correction | Reason |
|---|---|---|
| `let1-beta`, 1177–1188; `let1-beta^p`, 1414–1424 | Use `alquant(Gamma^q_l)` in the resource bound. | This is the context typing the substituted expression `a`; `Gamma^q_r` types the body. |
| Both beta rules | Require the body to type under the ordinary binder `x : A` as well as `x : A^q`. | The former constructs the let-expression; the latter justifies substitution at the specified usage. Neither premise subsumes the other for arbitrary signatures. |
| Symmetric `let1-beta`, 1182 | Replace the undefined unpolarized effect quantity by the meet of its positive and negative quantities. | The equation uses both directed beta rules. |
| `let1-beta^p`, 1418; `unif^p`, 1519; `simp-unif^p`, 3354 | Add polarity `p` to the mover relation. | The negative rule requires the dual mover, as specified by the effect-system definition and the surrounding beta discussion. |
| `unif^p`, 1538 | Change the result type of the `S`-state body from `C + A` to `C + S`. | Its recursive summand must be the loop state `S`. |
| `simp-unif^p`, 3372 | Change the result type of the `S`-state body from `B + A` to `B + S`. | Same state-type check as full uniformity. |
| Typst full and simplified uniformity | Restore the context-splitting, unrestricted-context, iterable-effect, and typing side conditions. | These were present in the LaTeX `where` clauses but omitted from the imports. |

The categorical Elgot definition is also made explicitly asymmetric: the left
loop body has effect `epsilon`, the simulation map has effect `eta`, and the
right loop body is unrestricted. Its mover premise is `eta rightmove^p epsilon`,
matching the written rule. The original wording about uniformity *of the
subcategory* can be read as bounding both loop bodies, which does not cover the
rule's unrestricted `b'` and exit continuation `c`. This correction strengthens
the categorical requirement to match the calculus; it is not asserted to follow
from the narrower condition. Effect membership is explicitly not closed under
refinement, so the missing bound cannot be inferred from the premise inequality.

The additional beta formation premise is substantive. Take a linear type `A`,
a pure primitive `f : 1 -> A`, `a = f ()`, and body `b = ()` with binder quantity
zero. The quantitative body and the corrected resource bound hold in the empty
outer context. But `let x = f (); ()` cannot type under the ordinary let rule:
its default binder `x : A` cannot be discarded. The signature definition places
no quantity compatibility restriction on primitives. Explicit ordinary-binder
body typing excludes this case without adding such a restriction.

A separate issue remains open: the literal substitution-cons premise can reject
identity substitutions. For linear `A` and target context `x : A^top`, it demands
`top <= alquant(x : A^top) = linear`. Thus closure under the printed pure
substitutions alone must not be used to infer arbitrary rewrite-rule weakening.
The formal development states structural stability separately. Changing the
substitution premise to an effective target quantity would require a separate
metatheory audit; this correction does not make that change.

### Corrected directed copying condition

The model definition's copying condition now requires only
`f ; Delta_B <=^p Delta_A ; (f left-tensor f)`. The additional equality with
the right evaluation order has been removed, and the syntactic-model proof's
use of directed beta now carries the relation `<=^p` instead of `=`. These
corrections are synchronized in the categorical and appendix Typst imports.

A single directed copying inequality does not itself imply that equality.
For monotone computations with inflationary natural-number state, evaluating
once and copying the result is pointwise below both repeated evaluation orders.
In particular, `tick(s) = (s, s + 1)` gives `((s, s), s + 1)` after one
evaluation, versus `((s, s + 1), s + 2)` and `((s + 1, s), s + 2)` for the two
orders. The latter are unequal and incomparable. This is a local counterexample
to the proposed implication, not a claim that an interpretation of the entire
iterative calculus in this state model has been established. Exchange requires
a separate hypothesis; the syntactic-model argument only supplies the directed
copy law. The corrected model class is correspondingly weaker. The native
refinement rules are unchanged.

### Typos/Spelling Errors

| Line | Issue | Fix |
|------|-------|-----|
| 279 | `Our type theory is very rich one` | `Our type theory is a very rich one` (missing "a") |
| 332 | `then substitution is then a valid` | `then substitution is a valid` (doubled "then") |
| 382 | `Furtheremore` | `Furthermore` |
| 384 | `occurences` | `occurrences` |
| 425 | `the more dependent the are` | `the more dependent they are` |
| 431 | `assigment` | `assignment` |
| 472 | `multplicative` | `multiplicative` |
| 829 | `Becaise` | `Because` |
| 843 | `behinds the` | `behind the` |
| 1218 | `is corresponds to` | `corresponds to` (extra "is") |
| 1697 | `correpond` | `correspond` |
| 1714 | `intepret` | `interpret` |
| 2262 | `intepret` | `interpret` |
| 3027 | `lineary` | `linearity` |
| 3160 | `guve` | `give` |
| 3573 | `partiuclar` | `particular` |
| 6122 | `Strengh` | `Strength` |
| 6272 | `requires us to distributive over` | `requires us to distribute over` |

### Mathematical Errors

| Line | Issue | Fix |
|------|-------|-----|
| 2085 | `\mc{C}_\epsilon \subseteq \mc{E}` | Should be `\mc{C}_\epsilon \subseteq \mc{C}` — subcategories of C, not the effect system E |
| 3083–3084 | `\lambda p . \ms{if}\;p \in s\;\ms{then}\;s \setminus p\;\ms{else}\;\ubeff` | Missing state parameter — `s` is used in body without being bound |
| 6115 | `h^\uparrow\;f \tref g ; B + h^\uparrow` | Missing semicolon: `h^\uparrow ; f \tref g ; B + h^\uparrow` |
| 6117 | Same: `h^\uparrow\;f \antitref ...` | `h^\uparrow ; f \antitref ...` |
| 6423 | `g ; [\ms{id}, h ; f_i] \supseteq ... = g^\dagger` | Should end with `g_{i+1}` not `g^\dagger` (this is an induction step; compare with correct equation on line 6414) |

### LaTeX Errors

| Line | Issue | Fix |
|------|-------|-----|
| 2146 | `as follows: \subiterexp{}:` | Remove redundant trailing `\subiterexp{}:` |
| 2259 | `to the the underlying` | `to the underlying` (doubled "the") |
| 4101 | `$((), y))$` | `$((), y)$` (extra closing paren) |
| 4199 | `$\letexpr{((u_1, u_2), (u_3, u_4)}{...$` | Missing closing paren in pattern: `((u_1, u_2), (u_3, u_4))` (also lines 4249, 4299) |
| 5024 | `$\dnt{lwk{\Gamma}{...}{...}}$` | Missing backslash: `$\dnt{\lwk{...}}$` (also line 5041) |
| 5026 | `and , we have that` | Incomplete — text missing between "and" and the comma |
| 5680 | `\lwk` macro has malformed brace grouping | Second argument not properly enclosed |
| 6121–6122 | `\item \emph{Strengh}:` appears after `\end{itemize}` | Strength item is outside the itemize environment — move `\end{itemize}` after line 6123 |

### Logical/Notation Inconsistencies

| Line | Issue |
|------|-------|
| 1769–1770 | Left/right unitor definitions swapped vs standard convention (same issue as in paper 1) |
| 1158 vs 1197 | Two different substitution notations used: prefix `[x/a]b` vs postfix `b[a/x]` |
| 6327 vs 6331 | Inconsistent subscript font for Brookes monad: `\ms{c}` vs `\mc{C}` |
