# OEIS A381054, checked in Lean 4

**Theorem.** For every n ≥ 9, A(n) = (⌊√n⌋ − 1)² exactly when n is prime.

Here A(n) is [OEIS A381054](https://oeis.org/A381054): the least k ≥ 1 such that ⌊√(nk / d(nk))⌋ − ⌊√(d(nk))⌋ = 1, where d(m) is the largest divisor of m that is at most √m.

The whole proof is checked by Lean 4 with Mathlib. No step is skipped: there is no `sorry` in any file. The written proof is in [proof.pdf](proof.pdf).

In Lean, the final statement is:

```lean
theorem A381054_conjecture (n : ℕ) (h9 : 9 ≤ n) :
    (A n : ℤ) = (⌊√(n : ℝ)⌋ - 1) ^ 2 ↔ n.Prime
```

## Check it yourself

Install [elan](https://github.com/leanprover/elan), then run this in the repo folder:

```sh
lake exe cache get
lake build
```

The first command downloads prebuilt Mathlib files. The build ends by printing the axioms behind each main result. For the theorem it prints:

```
'A381054.A381054_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. A skipped step would show up there as `sorryAx`. The full output of our run is in [build.log](build.log).

Versions: Lean 4.24.0, Mathlib v4.24.0.

## What is where

| File | Contents |
| --- | --- |
| `A381054/Defs.lean` | d, e, C and A, defined as in the written proof |
| `A381054/Finite.lean` | Part C: the 466 composites from 9 to 575 |
| `A381054/PartA.lean` | Part A: primes |
| `A381054/ClosestFactor.lean` | The closest-factor lemma |
| `A381054/PartB.lean` | Part B: composites from 576, Cases 1a, 1b and 2 |
| `A381054/Main.lean` | The theorem, and that the minimum A(n) exists |
| `A381054/NativeCheck.lean` | A second check of 9 to 575, not used by the theorem |
| `A381054/Axioms.lean` | Prints the axioms |

The finite cases use `decide +kernel`, so Lean's kernel checks them directly. `NativeCheck.lean` repeats them with `native_decide`, which also trusts the Lean compiler. That is why its results list two more axioms.

## Notes

- Built with AI help, including the Lean code.
- The last paragraph of `proof.pdf` was written before the Lean check and still calls it the next step. This repo is that check.
- This is a proof, with no claim to be the first. The OEIS page lists the statement as a conjecture, and a comment there says this case was "answered affirmatively" without giving a source (read on 26 December 2026).
- The proof has not had independent peer review.
