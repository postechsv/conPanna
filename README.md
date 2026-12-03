# conPanna

Prototype framework and tactics for constrained-pattern unification and narrowing.

- `conPanna/`:

```
conPanna/
|-- conPanna.lean                     root, imports everything
|
|-- Core/
|   |-- Rewriting.lean                patterns, rules, systems, steps
|   |-- Unification.lean              problems, unifiers, complete/sound
|   |-- Narrowing.lean                narrowing, post patterns
|   |-- Subsumption.lean              subsumption of patterns
|   `-- Tactic/
|       |-- Narrow.lean               narrow                       (user)
|       |-- Match.lean                maude_match                  (user)
|       |-- Unify.lean                maude_unify                  (narrow)
|       `-- DropEmpty.lean            drop_empty                   (narrow)
|
|-- Obligation/
|   |-- Later.lean                    deferred claims, their axiom
|   `-- Tactic/
|       |-- Obligations.lean          #obligations, #link, #claims (user)
|       `-- Defer.lean                later, later_claim           (narrow)
|
|-- Signature/
|   |-- README.md                     manual and tutorial
|   |-- Registry.lean                 generated sorts: names, ctors, ACU ops
|   `-- Tactic/
|       |-- QuotientModel.lean        assoc/comm/id, #quotient_model (user)
|       `-- Support/
|           `-- QuotientGen.lean      generating the quotient's declarations
|
|-- Maude/
|   |-- Module.lean                   a signature as a Maude module, rendered
|   `-- Tactic/
|       |-- DumpModel.lean            #dump_model                  (user)
|       `-- Support/
|           |-- ModuleOfType.lean     reading Lean types into a module
|           `-- Adapter.lean          calling Maude, encoding, decoding
|
`-- Certification/
    |-- README.md
    |-- Checker/                      TRUSTED
    |   |-- DeepTerm.lean             terms, model interface, laws
    |   |-- DeepCalculus.lean         the 7 rules, check
    |   |-- DeepEval.lean             evaluation lemmas
    |   |-- DeepSize.lean             size lemma
    |   |-- DeepAcuStep.lean          ACU step lemmas
    |   |-- DeepAcuSound.lean         ACU rule keeps all solutions
    |   |-- DioBound.lean             bound on minimal solutions
    |   |-- Bridge.lean               deep claim vs Lean goal
    |   |-- Completeness.lean         check = true -> complete P U
    |   `-- Soundness.lean            checkSound = true -> sound P U
    `-- Tactic/
        |-- Certify.lean              certify_comp, certify_sound  (user)
        `-- Support/
            |-- UdfParse.lean         reading certificates
            |-- UdfStore.lean         storing certificates
            |-- DeepModelGen.lean     deep model + laws
            `-- DeepCertBuild.lean    mirroring, building certificates
```

- `producer/` is the Maude side: it computes unifiers and derives certificates that
  Lean checks (see `producer/README.md`).
- `examples/` holds `Bakery/`, `PetriNet/` (generic place/transition nets in `Net.lean`,
  with instances `ReadersWriters/` and `Ticket/`), `Cham/` (a chemical abstract machine
  with membranes) and `CCS/` (CCS by reduction semantics), each split into the constructor
  model (`ctor.lean`), the rules (`rule.lean`), the top-down proof with deferred
  obligations (`proof.lean`), the obligations (`cert.lean`), and the linked theorems
  (`main.lean`).


Install Lean through [elan](https://github.com/leanprover/elan), then run:

```bash
lake build
```
