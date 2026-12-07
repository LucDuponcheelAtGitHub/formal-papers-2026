# A characterization of Sophie Germain primes - II (`arXiv:2609.20208`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Paolo Leonetti, *A characterization of Sophie Germain primes - II* (`arXiv:2609.20208`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *A characterization of Sophie Germain primes - II*
- **Author(s)**: Paolo Leonetti
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.20208 (`arXiv:2609.20208v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: Formalizes 100% of the definitions, claims, and theorems in `main.tex` (`arXiv:2609.20208`), including complete proofs under standard Lean axioms of the cited odd characterization (`MR3786640`, Theorem 1.1), the cited partial even characterization (`MR3786640`, Theorem 1.2), the small base cases `n ∈ {2, ..., 7}` (`MR3786640`, Lemma 2.1), and the `n = 62` counterexample (`MR4932410`, Theorem 5.5) refuting `MR3786640`, Conjecture 1.3.
- **Canonical carriers**: Reuses `Nat.IsSophieGermainPrime` and `Nat.IsSafePrime` from `PaperLib.NumberTheory.GoldbachTwin.SophieGermain` along with `Mathlib` finite groups (`Equiv.Perm`), residue rings (`ZMod`), Chinese remainder equivalences (`ZMod.chineseRemainder`), Legendre symbols (`legendreSym`), Wilson's theorem (`ZMod.wilsons_lemma`), and squarefreeness (`Squarefree`).
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2609_20208.lean`: Top-level root module importing all components below.
- `Papers/arxiv_2609_20208/Defs.lean`: Definition of nice integers (`IsNice`), equivalences between `Fin n`, `Finset.Icc 1 n`, and `ZMod n` formulations, bridges to `Nat.IsSophieGermainPrime` and `Nat.IsSafePrime`, and direct verification for `2 ≤ n ≤ 7`.
- `Papers/arxiv_2609_20208/TwoCopiesAbelian.lean`: Proof of Claim 1 (`claim:twocopies`, `eq:multiset`) on quotient multisets `{α(x)x⁻¹} + {β(x)x⁻¹}` for arbitrary finite abelian groups.
- `Papers/arxiv_2609_20208/SquarefreeResidues.lean`: Proof of Claim 2 (`claim:squarefreeresidues`) constructing residue multipliers `ρ₁, ρ₂ : ZMod s → ZMod s` for squarefree `s`.
- `Papers/arxiv_2609_20208/ResidueObstructions.lean`: Prime-square counting obstructions, Legendre-symbol and CRT two-odd-prime obstructions, and primitive-root discrete-logarithm obstructions.
- `Papers/arxiv_2609_20208/OddSufficiency.lean`: Explicit CRT/primitive-root construction proving every safe prime is nice.
- `Papers/arxiv_2609_20208/OddCharacterization.lean`: Wilson's theorem necessity proof and full odd characterization (`thm:oddold`, `MR3786640` Theorem 1.1) for odd `n ≥ 5`.
- `Papers/arxiv_2609_20208/EvenCharacterization.lean`: Full even characterization (`thm:mainneweven` for `n ≥ 6` and abstract `n ≥ 4`), partial even theorem (`thm:evenold`, `MR3786640` Theorem 1.2), and the `n = 62` refutation of `MR3786640` Conjecture 1.3 (`MR4932410` Theorem 5.5).

## Result Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2609_20208.*`) |
|:--- |:--- |
| Sophie Germain & safe prime definitions (L121–122) | `Nat.IsSophieGermainPrime`, `Nat.IsSafePrime`, `isSafePrime_iff_odd_isSophieGermainPrime` |
| Nice integer definition (L123–124) | `IsNice`, `isNice_def`, `isNice_iff`, `isNice_iff_Icc_perm`, `isNice_iff_image_eq_univ` |
| Cited Theorem `thm:oddold` (`MR3786640`, Thm 1.1; L126–129) | `isNice_iff_isSafePrime_of_odd`, `isNice_iff_isSophieGermainPrime_of_odd`, `isNice_of_isSafePrime`, `isSafePrime_of_odd_isNice` |
| Cited Theorem `thm:evenold` (`MR3786640`, Thm 1.2; L132–135) | `exists_prime_squarefree_of_even_isNice`, `isNice_two_mul_of_isSafePrime_seven_le`, `even_isNice_partial_theorem` |
| Counterexample `n = 62` to `MR3786640` Conj 1.3 (`MR4932410`, Thm 5.5; L137) | `isNice_sixtyTwo`, `not_isSafePrime_sixtyTwo`, `not_isSafePrime_thirtyOne`, `counterexample_sixtyTwo`, `not_conjecture_safePrime_characterization` |
| Small cases `n ∈ {2, ..., 7}` (`MR3786640`, Lem 2.1; L139, L155) | `isNice_two` .. `isNice_seven`, `isNice_two_to_seven` |
| Theorem `thm:mainneweven` (L140–142; Abstract L112–113) | `isNice_iff_prime_and_squarefree_of_even_six_le`, `isNice_iff_prime_and_squarefree_of_even_four_le`, `isNice_two_mul_of_prime_squarefree` |
| Claim `claim:twocopies` / `eq:multiset` (L159–222) | `exists_subgroup_index_two_of_even_card`, `exists_perm_quotient_multiset_eq_two_copies`, `exists_perm_quotient_count_eq_two` |
| Claim `claim:squarefreeresidues` (L226–318) | `exists_maps_squarefree_zmod`, `exists_maps_squarefree_zmod_count` |
