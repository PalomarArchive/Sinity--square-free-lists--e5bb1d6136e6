# Square-free words from adaptive lists

[Read the paper](square-free-lists.pdf) · [LaTeX source](square-free-lists.tex) · [Lean theorems](SquareFree.lean) · [Proof notes](proof.md) · [Ternary estimates](transfer/q.md)

A square is a nonempty block repeated immediately, as in the last four letters of `012020`. At each step you have a choice of three different letters. The list may depend on every letter chosen so far. How few square-free words of length *n* can such a rule leave?

**Giving the same three letters every time attains the minimum, for every length.** In particular, even an adversary choosing the next list after observing your choices cannot leave fewer square-free words than the number on a fixed three-letter alphabet.

This is a computer-assisted proof of the counting comparison suggested in [Rosenfeld (2021), p. 10](https://arxiv.org/pdf/2104.09965v2#page=10) and [Rosenfeld (2026), §8](https://arxiv.org/pdf/2611.26768#page=13). Its fixed-list specialization is the [Left to Solve problem](https://lefttosolve.com/p/square-free-words-from-three-letter-lists).

## Two consequences in Lean

* For lists fixed in advance, giving the same three letters every time is the only way to attain the minimum: `SquareFreeRigidity.unconditional` in [CheckChain.lean](CheckChain.lean).
* Let every vertex of a cycle with *n* vertices have a list of at least four colours, and let *T(m)* be the number of square-free words of length *m* on three letters. Then at least 4·*T*(*n* − 1) colourings from the lists are nonrepetitive: on no arc of 2*k* ≤ *n* vertices do the two halves have the same colours in the same order. This is `SquareFreeCycles.count` in [Cycles.lean](Cycles.lean). `SquareFreeCycles.adaptive_count` gives the same bound when the lists are revealed one vertex at a time, and `SquareFreeCycles.exists_colouring` says that such a colouring always exists. Existence alone also follows at once from Theorem 1.1 of [Rosenfeld (2026)](https://arxiv.org/abs/2611.26768).

## Verify the theorems in Lean

The [main file](SquareFree.lean) proves the fixed-list conjecture as `OMA.solution` and the adaptive version as `SquareFreeLists.adaptive`. [Check.lean](Check.lean) repeats the [catalogue definitions](https://github.com/lefttosolve2/open-math-agents/blob/a1b7838a4c0d924b38d9067664d5449f1b6970ab/statements/square-free-words-from-three-letter-lists.lean) in a fresh namespace and uses `OMA.solution` as the proof term for the original statement.

From a fresh clone with [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later, run

```sh
lake exe cache get
python3 build.py -j 2
```

The toolchain is Lean 4.37.1, and every Lean file uses the module system. [Challenge.lean](Challenge.lean) states all six theorems using Mathlib only, the first with the catalogue definitions, and [comparator.json](comparator.json) lets [Comparator](https://github.com/leanprover/comparator) check them against [Solution.lean](Solution.lean). The manifest pins Mathlib and its dependencies. The build script asks Lake for small batches in dependency order to limit simultaneous Lean processes. Use `-j 1` for a serial build. Repeating the command reuses finished modules. Budget hours for a full build. The final check prints

```text
'Catalogue.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeLists.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeRigidity.unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeCycles.adaptive_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeCycles.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeCycles.exists_colouring' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The 291 proof modules occupy about 425 MiB, largely integer witnesses. The charge table is stored as 686 distinct rows and their positions. The proof verifies their properties in the Lean kernel. It does not rely on the C++ or Python checkers, native evaluation, or an imported theorem about this problem.

| Where to start | What to look for |
|---|---|
| [Core](SquareFree/Core.lean) and [Adaptive](SquareFree/Adaptive.lean) | Comparison with ternary continuations and accounting for forbidden squares |
| [Final](SquareFree/Final.lean) | The actual certificate and the proof that it meets the comparison theorem's hypotheses |
| [ActualNumeric](SquareFree/ActualNumeric.lean) and [ActualPairs](SquareFree/ActualPairs.lean) | How the finite inequalities imply the required bounds |
| [QueryBatchAll](SquareFree/QueryBatchAll.lean) | Assembly of 66 batches of exact checks |

The Lean proof and the computational proof below use different finite representations. For instance Lean covers 2,076,168 rows, including auxiliary histories. The computational checkers can test the numerical argument separately without building Lean.

## The first new letter

[CheckChain.lean](CheckChain.lean) gives a second way to derive the fixed-list result. Suppose we have already written a square-free word using at most three letters. We can keep naming those letters by distinct digits until a fourth letter first appears. The induction reduces the comparison to two questions.

1. **Three letters.** Can we continue `012` in at least as many ways as `010` for each remaining length, using the same three letters?
2. **A fourth letter.** Suppose the prefix uses all three letters. After appending a fresh letter, do arbitrary future three-element lists give at least as many continuations as appending any one old letter and staying with the original alphabet?

The file proves both comparisons and combines them. It uses the verified tables directly and does not import the main theorem. The second comparison is a stronger statement about individual prefixes. The fresh-letter criterion and matching argument were proposed by @BeiningWu on the [Left to Solve problem desk](https://lefttosolve.com/p/square-free-words-from-three-letter-lists) on 19 December 2026.

The two comparisons are `SquareFreeLists.Rooted.h1` and `.h2`, and `.by_reduction` combines them. The same file proves Thue's theorem, that square-free words of every length on three letters exist, as `SquareFreeRigidity.ternaryCount_pos`.

## Reproduce the computations

Use Python 3.10 or newer and a C++20 compiler with unsigned 128-bit integers. There are no third-party Python packages. From this directory run

```sh
python3 verify.py
python3 independent/verify.py
```

The first command regenerates the two tables in a temporary directory, compares them byte for byte with the supplied files, and checks the inequalities. The second uses separate implementations against the supplied tables. Both commands compile temporary executables. They require assertions. Set `CXX` to the path or name of a different C++ compiler if desired.

| What is being checked | Primary calculation | Independent calculation |
|---|---|---|
| Reference counts and bounds | [Overlap states](transfer/q.cpp) and [rational bounds](transfer/q.py) | [Forbidden-pattern automaton](independent/dfa.cpp) and [interval check](independent/check.py) |
| Error payments | [Suffix tree](prices/fees.py) | [Direct enumeration](independent/prices.py) |
| All lengths, including the infinite tail | [In-place updates](words/bellman.cpp) with [exact scaling](words/bellman.py) | [Synchronous updates and final pair checks](independent/adaptive.cpp) with [separate scaling](independent/adaptive.py) |

The main checker should end with `PASS adaptive all horizons`. The second should end with `Adaptive verification passed`. The reported elapsed times are diagnostic. No proof comparison uses floating point.

The primary calculation verifies the following facts.

* [The reference table](transfer/q.json) contains 10,850 exact short counts for 217 histories and 434 interval endpoints controlling all later horizons.
* [The payment table](prices/first.txt) contains 2,580 pairs of upper bounds. Each line gives the reset length, offset, observed block length, base-four encoding, and two prices in millionths.
* The mixed graph has 1,627,781 states and 24,245,574 actions. Every short horizon passes. At stationary sweep 117, numbering from zero, **no entry decreases** and the minimum reset margin is 4,362,263 in units of 10⁻⁸.

An unchanged sweep proves the entire set of stationary inequalities at the same vector. The proof in the paper explains why this finite test suffices for every remaining length. The independent calculation also checks 130,905,636 admissible pairs at each of the two final transitions.

## Status and provenance

Lean verified all six theorems, including the finite inequalities. Every module was compiled from nothing in a fresh clone, with only Mathlib precompiled, in a little more than three hours. The computations above are independent implementations of the same mathematical argument. No human mathematical review or external certification is claimed.

Sinity directed the research and maintains this project. OpenAI Codex (GPT-6.3 Astra) and Claude Fable 5.2 agents developed and reviewed the argument. Codex agents wrote the formalization, implemented the checkers and prepared the text. Claude agents proved the uniqueness theorem for fixed lists, Thue's theorem and the theorems on cycles in Lean, and ported the proof to Lean 4.37.1.

The repository uses the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution of the formal problem. Cited works and dependencies retain their own licences.
