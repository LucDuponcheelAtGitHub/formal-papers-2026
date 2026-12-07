# Folding the Dragon (`arXiv:2603.27302`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Folding the dragon* (typeset title: *Folding the Heighway dragon curve*)
by Ting-Wu Chang, Liang-Ting Chen, and Shin-Cheng Mu (`arXiv:2603.27302`).

Every definition, distributivity law, fold-duality theorem, and dragon-curve equivalence from
Sections 2–5 of `main.tex` is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Folding the dragon*
- **Author(s)**: Ting-Wu Chang, Liang-Ting Chen, Shin-Cheng Mu
- **Copyright**: Copyright © 2026 Ting-Wu Chang, Liang-Ting Chen, Shin-Cheng Mu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27302 (`arXiv:2603.27302`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

All declarations live in `namespace Papers.arxiv_2603_27302` across four modules:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_27302/Defs.lean` | Core types (`Turn`, `Curve`, `Rot`), `inv`, stream-list `interleave` (`▷`), alternating streams (`altStream`, `lr`, `rl`), `dragonU`, `dragonF`, `foldN`, generalized `unfoldOp`/`foldOp`/`genDragonU`/`genDragonF`, and infinite stream `dragon` |
| `Papers/arxiv_2603_27302/Interleave.lean` | Naturality of `(▷)`, `eq:interleave-inv`, `eq:interleave-cat`, `eq:interleave-reverse`, even/odd alternating-stream companions, and unconditional `eq:lr-interleave-distr` |
| `Papers/arxiv_2603_27302/DragonCurve.lean` | `foldN` universal property and characterizations, non-universality counterexample, length `2 ^ n - 1`, `eq:dragonF-rec`, equivalence `dragonU = dragonF`, concrete orders 1–4, and Section 5 infinite dragon stream fixed-point and prefix theorems |
| `Papers/arxiv_2603_27302/Generalization.lean` | Bird's second duality theorem (`Theorem 1`) in both unconditional (`second_duality`) and range-restricted biconditional (`second_duality_iff`) forms, duality requirements (`eq:2ndDualityCond`), generalized equivalence `genDragonU = genDragonF`, and specialization to `List.replicate n Rot.C` |

## Statement Correspondence (`main.tex`)

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2603_27302.*`) |
| :--- | :--- |
| `Turn`, `Curve`, `inv` (§2, L478–527) | `Turn`, `Curve`, `inv`, `inv_inv`, `inv_comp_inv` |
| `dragonU` (§2, L500–509) | `dragonU`, `dragonU_zero`, `dragonU_succ` |
| `(▷)`, `lr`, `rl`, `dragonF` (§2, L539–570) | `interleave` (`▷`), `altStream`, `lr`, `rl`, `lr_eq_cons`, `rl_eq_cons`, `dragonF` |
| Orders 0–4 (§2, L487–489) | `dragonU_zero`, `dragonU_one_eq`, `dragonU_two_eq`, `dragonU_three_eq`, `dragonU_four_eq` |
| `foldN`, universal property, and fold forms (§3, L584–620) | `foldN`, `foldN_eq_iterate`, `eq_foldN_iff`, `dragonU_eq_foldN`, `dragonF_eq_foldN`, `dragonF_eq_unfold_foldN`, `exists_interleave_lr_ne_unfold` |
| Eq. (1) `eq:dragonF-rec` (§3, L615–618, L749–803) | `dragonF_succ_eq_unfold` |
| `dragonU = dragonF` (§2–§3, L572, L612–645) | `dragonU_eq_dragonF_apply`, `dragonU_eq_dragonF` |
| Eq. (2) `eq:interleave-cat` & `rl` / alternating remark (§3, L677–704) | `interleave_altStream_append_of_odd`, `interleave_lr_append_of_odd`, `interleave_rl_append_of_odd` |
| Naturality of `(▷)` (§3, L706–709) | `interleave_naturality` |
| Eq. (3) `eq:interleave-inv` (§3, L712–716) | `interleave_map_of_involutive`, `interleave_map_inv` |
| Eq. (4) `eq:interleave-reverse` & `rl` remark (§3, L719–747) | `reverse_interleave_altStream_of_odd`, `reverse_interleave_lr_of_odd`, `reverse_interleave_rl_of_odd` |
| Length `2 ^ n - 1` and oddness (§3, L802–803) | `length_dragonF`, `odd_length_dragonF` |
| Eq. (5) `eq:lr-interleave-distr` (§3, L810–817) | `interleave_altStream_unfold_step`, `interleave_lr_distr` |
| `Rot`, `⊕_U`, `⊕_F`, generalized `dragonU`/`dragonF` (§4, L846–898) | `Rot`, `unfoldOp`, `foldOp`, `genDragonU`, `genDragonF` |
| Theorem 1 (Second duality theorem, Bird 1998 §4.6; §4, L906–911) | `second_duality`, `second_duality_iff` |
| First & second duality conditions `eq:2ndDualityCond` (§4, L917–940) | `unfoldOp_nil_eq_foldOp_nil`, `unfoldOp_foldOp_assoc`, `interleave_lr_distr_turn`, `interleave_rl_distr_turn` |
| Generalized `dragonU = dragonF` (§4, L901, L913–940) | `genDragonU_eq_genDragonF_apply`, `genDragonU_eq_genDragonF`, `genDragonU_replicate_C`, `genDragonF_replicate_C` |
| Infinite dragon stream `dragon = lr ▷ dragon` & finite prefixes (§5, L954–962) | `dragon`, `dragon_eq_interleave`, `eq_dragon_of_eq_interleave`, `take_dragon_eq_dragonF`, `take_length_dragon_eq_dragonF`, `take_length_dragon_eq_dragonU` |

## Design Notes

- Infinite streams (`Stream` in the paper) are represented using Mathlib's canonical `Stream'`
  (`Mathlib.Data.Stream.Defs`). Stream-list interleaving `(▷)` is defined directly on `Stream'`
  and `List` via `interleave` (with scoped notation `▷`), while stream-stream interleaving in
  Section 5 uses Mathlib's `Stream'.interleave`.
- Because Section 4 overloads the identifiers `dragonU` and `dragonF` from Section 2 (`ℕ → Curve`
  versus `List Rot → Curve`), the formalization uses `dragonU`/`dragonF` for the order-indexed
  constructions and `genDragonU`/`genDragonF` for the instruction-list generalizations, together
  with `genDragonU_replicate_C` and `genDragonF_replicate_C` recovering the Section 2 functions.
- Equation (5) (`eq:lr-interleave-distr`) and the Section 4 second duality condition
  (`eq:2ndDualityCond`) hold unconditionally for all finite curves `xs` (of both odd and even
  length); `Interleave.lean` establishes both odd-length and even-length forms of concatenation
  distributivity and reversal promotion to prove them in full generality. Moreover,
  `second_duality_iff` captures the sharper range-restricted biconditional characterization of
  Bird's second duality theorem (restricting `y` to the range of `List.foldl opL e`), while
  `unfoldOp_foldOp_assoc` proves the dragon-curve associativity condition unconditionally.
