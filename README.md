# argumentation

[![CI](https://github.com/moenarch-research/argumentation/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/argumentation/actions/workflows/ci.yml)

Abstract argumentation after Dung, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/argumentation/)** · [all definitions and theorems](https://moenarch-research.github.io/argumentation/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`Argumentation.Basic`](Argumentation/Basic.lean) | argumentation frameworks; conflict-free, admissible, complete, preferred, stable and grounded extensions; the fundamental lemma; preferred extensions exist |
| [`Argumentation.Extensions`](Argumentation/Extensions.lean) | the grounded extension is the least complete one; the semilattice of complete extensions; finitary and well-founded frameworks; semi-stable extensions |
| [`Argumentation.Coherence`](Argumentation/Coherence.lean) | when every preferred extension is stable: Dung’s theorem on controversial arguments, Richardson’s theorem on odd cycles, and the cycles themselves |
| [`Argumentation.Labelling`](Argumentation/Labelling.lean) | labellings with in, out and undecided, and their correspondence with complete extensions |
| [`Argumentation.Finite`](Argumentation/Finite.lean) | decision procedures for finite frameworks, and the computed grounded extension with its proof |

For example:

```lean
theorem Admissible.fundamental (h : F.Admissible S) (ha : F.Acceptable S a)
    (hb : F.Acceptable S b) :
    F.Admissible (insert a S) ∧ F.Acceptable (insert a S) b

theorem wellFounded_unique (h : WellFounded F.attacks) :
    (F.Complete E ↔ E = F.grounded) ∧ (F.Preferred E ↔ E = F.grounded) ∧
      (F.Stable E ↔ E = F.grounded)

theorem exists_stable_cycle_iff (n : ℕ) : (∃ E, (cycle n).Stable E) ↔ Even n
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "Argumentation"
git = "https://github.com/moenarch-research/argumentation"
rev = "v0.1.0"
```

Then `import Argumentation`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

A framework is any type with any relation of attack. It may be infinite, and an argument may attack itself. Finiteness is assumed only where it is stated: for `Finite`, for the existence of semi-stable extensions, and for the theorem on frameworks without odd cycles.

Complete extensions are defined as admissible sets that contain what they defend. `complete_iff` shows that they are the conflict-free fixed points of the characteristic function.

The lists of extensions in `Finite` are found by going through all subsets. They are meant for small examples and proofs by `decide`, not as a solver.

Not covered: Dung’s instantiations of default logic, logic programming and n-person games, structured argumentation such as ASPIC+, and frameworks with preferences, values, supports or weights.

## Related work

* [formal-papers](https://github.com/google-deepmind/formal-papers), a large collection of formalised papers, has a module on Dung’s semantics (`PaperLib/Combinatorics/Digraph/Argumentation.lean`) with the fundamental lemma, preferred, stable and grounded extensions, and the well-founded case. It also relates stable extensions to kernels of directed graphs and treats symmetric attacks in detail, which this library does not. That module has no labellings, no theorem on odd cycles, and no decision procedures.
* [decaf](https://github.com/shah-anwar/decaf) formalises a kind of argumentation framework with records and choices, and translates it into finite frameworks of Dung. Its general theory is limited to what this translation needs.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests go through all 512 frameworks on three arguments and compare the number of extensions of each kind with the numbers from a separate Python program, which finds the complete extensions through labellings and is not part of this repository.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995)
* M. Richardson, *Solutions of irreflexive relations*, Annals of Mathematics 58 (1953)
* M. Caminada, *On the issue of reinstatement in argumentation*, in: Logics in Artificial Intelligence, JELIA 2006
* M. Caminada, *Semi-stable semantics*, in: Computational Models of Argument, COMMA 2006
* M. Caminada and D. Gabbay, *A logical account of formal argumentation*, Studia Logica 93 (2009)

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
