# Recursive Mutexes in Separation Logic (`arXiv:2601.22557`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Recursive Mutexes in Separation Logic*
- **Author(s)**: Ke Du, William Mansky, Paolo G. Giarrusso, Gregory Malecha
- **Copyright**: Copyright © 2026 Ke Du, William Mansky, Paolo G. Giarrusso, Gregory Malecha (original paper)
- **Source**: https://arxiv.org/abs/2601.22557v1 (`arXiv:2601.22557v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the separation logic specifications, soundness model, logically atomic derivation, fixed-argument reasoning principle, and Figure 1 running example (`class C`: `update_a`, `update_b`, `transfer`) from *Recursive Mutexes in Separation Logic* (`arXiv:2601.22557v1`).

Rather than postulating separation logic or Iris proof rules as axioms, we build a self-contained semantic model of concurrent separation logic from first principles in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unital Resource Algebras (`Algebra.lean`, `Resource.lean`)**: Fractional agreement algebras for shared heap cells and lock handles, an authoritative token algebra for standard non-recursive mutexes, and a per-thread reentrancy-count authoritative algebra `RMutexStateRA` for recursive mutexes, together with frame-preserving updates (`FramePreservingUpdate`).
2. **Step-Indexed Impredicative Separation Logic (`Logic.lean`)**: Structurally recursive step-indexed invariant worlds (`Pred`, `World`, `ValidWorld`) supporting impredicative invariants (`IProp.knowInv`) and affine BI connectives (`IProp.sep`, `IProp.wand`, `IProp.pointsTo`, `IProp.ex`, `IProp.pure`, etc.).
3. **Concurrent Heap Semantics & Adequacy (`Semantics.lean`)**: A shared-memory concurrent imperative language (`Cmd`, `Step`) with `load`, `store`, `cas`, `alloc`, `getTid`, `loop`, and explicit faulting (`fail`), lifted to an `m`-thread interleaving labelled transition system `threadPoolLTS m` built directly on upstream `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`), with semantic Hoare triples (`Hoare`), view shifts (`ViewShift`), logically atomic updates (`AtomicUpdate`), and end-to-end concurrent adequacy (`concurrent_adequacy`, `concurrent_adequacy_with_world`).
4. **Standard and Recursive Mutexes (`Mutex.lean`)**: Realistic CAS-based implementations of standard mutexes (`mutexNew`, `mutexLock`, `mutexUnlock`) and recursive mutexes (`rmutexNew`, `rmutexLock`, `rmutexUnlock`), logically atomic specifications (`rmutexLock_atomic_spec`, `rmutexUnlock_atomic_spec`), and derivation of the invariant-style Section 2 specifications, mutual exclusion, per-thread exclusivity, and borrowing/unborrowing rules.
5. **Fixed Arguments & `class C` Example (`FixedArgs.lean`)**: Parameterized ownership `holdsArg γ t n P a` (Section 3), guarded existential invariants `guardedInv P R`, uniform fixed-argument acquire/release rules, compositional verification of `update_a`, `update_b`, and `transfer` (Figure 1), global total-balance preservation (`transfer_preserves_totalBalance_spec`), an end-to-end two-thread concurrent adequacy proof (`concurrent_transfers_preserve_total_balance`), and unconditional non-degenerate witnesses (`recursive_mutex_nonvacuity_witness`).

## Module Structure

| Module | Role |
|---|---|
| `Papers.arxiv_2601_22557` (`Papers/arxiv_2601_22557.lean`) | Root umbrella re-exporting all modules |
| `Papers.arxiv_2601_22557.Algebra` (`Papers/arxiv_2601_22557/Algebra.lean`) | `URA`, `FramePreservingUpdate`, `PosRat`, `FracAgree`, `MutexTokenRA`, `RMutexStateRA` |
| `Papers.arxiv_2601_22557.Resource` (`Papers/arxiv_2601_22557/Resource.lean`) | Combined `Resource` URA, finite ghost support, lifted FPUs, fresh ghost allocation |
| `Papers.arxiv_2601_22557.Logic` (`Papers/arxiv_2601_22557/Logic.lean`) | Step-indexed `World`/`ValidWorld`, `IProp`, `Entails`, `BiEntails`, BI connectives & laws |
| `Papers.arxiv_2601_22557.Semantics` (`Papers/arxiv_2601_22557/Semantics.lean`) | `Cmd`, `Step`, `threadPoolLTS` (`Cslib.LTS`), `Safe`, `Hoare`, `AtomicUpdate`, `concurrent_adequacy` |
| `Papers.arxiv_2601_22557.Mutex` (`Papers/arxiv_2601_22557/Mutex.lean`) | Standard mutex & recursive mutex implementations, logically atomic specs, Section 2 specs |
| `Papers.arxiv_2601_22557.FixedArgs` (`Papers/arxiv_2601_22557/FixedArgs.lean`) | Section 3 `holdsArg`, Figure 1 `class C` verification, 2-thread concurrent adequacy & witnesses |

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2601_22557`.

| Source Paper Item (`main.tex`) | Lean Declaration |
|---|---|
| Section 2 (line 797): Standard mutex `lock` spec `{\ell ↦_q lock(P)} lock(\ell) {\ell ↦_q lock(P) ∗ holds(\ell) ∗ P}` | `mutexLock_spec` (`Mutex.lean`) |
| Section 2 (line 799): Standard mutex `unlock` spec `{\ell ↦_q lock(P) ∗ holds(\ell) ∗ P} unlock(\ell) {\ell ↦_q lock(P)}` | `mutexUnlock_spec` (`Mutex.lean`) |
| Section 2 (lines 795–800): Standard mutex creation, handle splitting, token exclusivity | `mutexNew_spec`, `isLock_split`, `lockHolds_exclusive` (`Mutex.lean`) |
| Section 2 (lines 803–806): Recursive mutex handle `\ell ↦_q rmutex γ P`, ownership `holds γ t n P`, retainer `held γ t n` | `isRMutex`, `holds`, `held`, `isRMutex_split`, `rmutexNew_spec` (`Mutex.lean`) |
| Section 2 (line 809): Mutual exclusion `holds γ t₁ n₁ P ∗ holds γ t₂ n₂ P ⊢ n₁ = 0 ∨ n₂ = 0` | `holds_mutex` (`Mutex.lean`) |
| Section 2 (line 812): Per-thread uniqueness `holds γ t n₁ P ∗ holds γ t n₂ P ⊢ False` | `holds_exclusive` (`Mutex.lean`) |
| Section 2 (lines 816–818): Uniform recursive `lock` spec `{\ell ↦_q rmutex γ P ∗ holds γ t n P} lock(\ell) {\ell ↦_q rmutex γ P ∗ holds γ t (n + 1) P}` | `rmutexLock_spec` (`Mutex.lean`) |
| Section 2 (lines 820–822): Uniform recursive `unlock` spec `{\ell ↦_q rmutex γ P ∗ holds γ t (n + 1) P} unlock(\ell) {\ell ↦_q rmutex γ P ∗ holds γ t n P}` | `rmutexUnlock_spec` (`Mutex.lean`) |
| Section 2 (lines 826–830): Borrowing/unborrowing `n > 0 ⇒ \ell ↦_q rmutex γ P ∗ holds γ t n P ⊣⊢ \ell ↦_q rmutex γ P ∗ P ∗ held γ t n` | `holds_borrow` (`Mutex.lean`) |
| Abstract & Section 4 (lines 718–720, 849): Logically atomic recursive mutex specs from which invariant-style specs are derived | `rmutexLock_atomic_spec`, `rmutexUnlock_atomic_spec`, `rmutexLock_held_zero_spec`, `rmutexLock_held_pos_spec`, `rmutexUnlock_held_one_spec`, `rmutexUnlock_held_succ_spec` (`Mutex.lean`) |
| Section 3 (line 836): Fixed-argument `holds γ t n P a` (ignoring `a` at `n = 0`, preserving `a` across `n > 0`) | `holdsArg`, `holdsArg_zero_ignore`, `holdsArg_mutex`, `holdsArg_exclusive`, `holdsArg_borrow`, `rmutexLock_arg_spec`, `rmutexUnlock_arg_spec`, `rmutexLock_argGuarded_spec`, `rmutexUnlock_argGuarded_spec` (`FixedArgs.lean`) |
| Figure 1 (lines 770–784) & Section 3 (line 838): `class C` methods and invariant `P(a, b) := balance_a ↦ a ∗ balance_b ↦ b` | `addAssign`, `updateA`, `updateB`, `transfer`, `classInv`, `totalBalanceInv` (`FixedArgs.lean`) |
| Section 3 (lines 841–845): `update_a(x)` spec preserving `n` and updating `(a, b) ↦ (a + x, b)` | `updateA_spec` (`FixedArgs.lean`) |
| Section 3 (line 846): `update_b(x)` spec preserving `n` and updating `(a, b) ↦ (a, b + x)` | `updateB_spec` (`FixedArgs.lean`) |
| Section 3 (line 846): `transfer(x)` spec preserving `balance_a + balance_b` compositionally via reentrant calls to `update_a` and `update_b` | `transfer_spec`, `updateA_reentrant_guarded_spec`, `updateB_reentrant_guarded_spec`, `transfer_preserves_totalBalance_spec` (`FixedArgs.lean`) |
| Soundness & concurrent adequacy (2 concurrent threads running `transfer` on shared `class C`) | `concurrent_adequacy`, `concurrent_adequacy_with_world` (`Semantics.lean`), `concurrent_transfers_preserve_total_balance`, `recursive_mutex_nonvacuity_witness` (`FixedArgs.lean`) |

## Upstream Dependencies

- **`Cslib.Foundations.Semantics.LTS.Basic`**: `Cslib.LTS` and `Cslib.LTS.MTr` are used directly to define the multi-threaded interleaving operational semantics (`threadPoolLTS`) and state the concurrent adequacy theorems (`concurrent_adequacy`, `concurrent_adequacy_with_world`, `concurrent_transfers_preserve_total_balance`).
- **`Mathlib`**: Standard algebraic and set-theoretic foundations (`CommMonoid`, `Rat` order, `Finset`, `Set.Finite`, `BigOperators`).

## Formalization Notes

- **Standard `unlock` precondition (`main.tex:799`)**: In `main.tex:799`, an extra closing brace appears after `\mathsf{lock}(P)` in the display of `unlock`; `mutexUnlock_spec` formalizes the intended precondition `\ell ↦_q lock(P) ∗ holds(\ell) ∗ P` matching the surrounding prose (`main.tex:801`).
- **Invariant parameter placement (`main.tex:803`, `816–829`)**: In `main.tex:803`, the fractional handle carries the lock invariant (`\ell ↦_q rmutex γ P`), while `main.tex:816–829` abbreviate the handle as `\ell ↦ rmutex γ q`. Here `isRMutex ℓ γ q P` ties the fractional handle to the lock invariant `P` in the step-indexed world, while `holds γ t n P` (and `holdsArg γ t n P a`) bundles `P` (or `P a`) with the retainer `held γ t n` whenever `n > 0`, giving direct bi-entailments for `holds_borrow` and `holdsArg_borrow`.
- **Logically atomic derivation (`main.tex:718–720`, `849`)**: Following the Abstract and Section 4, both the standard mutex specs (`mutexLock_spec`, `mutexUnlock_spec`) and the recursive mutex specs (`rmutexLock_spec`, `rmutexUnlock_spec`, and the fixed-argument rules in `FixedArgs.lean`) are derived from primitive logically atomic specifications (`rmutexLock_atomic_spec`, `rmutexUnlock_atomic_spec`) proved against concrete CAS-based implementations.
