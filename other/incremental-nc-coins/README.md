# Incremental Cyclic Latin Squares for Non-Empty `(n,q)`-Queens Solutions

Standalone Formal Papers Lean 4 package formalizing *Incremental cyclic Latin squares representing
non-empty `(n,q)`-queens solutions for `1 ≤ q ≤ n`* on top of
[`PaperLib.Combinatorics.LatinSquare.Basic`](https://github.com/google-deepmind/formal-papers).

## Source & Attribution

- **Authors:** Luc Duponcheel and Marc Duponcheel (2026)
- **Companion repository:** <https://github.com/LucDuponcheelAtGitHub/incremental-nc-coins-paper>
- **Palomar Lean repository:** <https://github.com/LucDuponcheelAtGitHub/incremental-nc-coins>
- **Original Lean repository** <https://github.com/NofanTasi/incremental-nc-coins-problem>
- **License:** Apache-2.0

## Structure

All modules live under `Papers/incremental_nc_coins/` in `namespace Papers.incremental_nc_coins`
and use the Lean 4 `module` system:

| Module | Contents |
|---|---|
| `Papers/incremental_nc_coins/Defs.lean` | Core predicates (`IsCyclic`, `IsIncremental`, `IsNQQueensSol`), `PaperLib` bridge (`cyclicLatinSquare`, `cyclicLatinSquare_eq_isotopicMap_add`, `exists_perm_of_isCyclic`), Theorem 1 (`incremental_latinSquare_represents_nqQueens`), and the injective-majorization principle (`exists_cyclic_incremental_of_majorants`). |
| `Papers/incremental_nc_coins/Families.lean` | Four infinite families `F_1–F_4` (`case_fam1`–`case_fam4`) covering all `4 ≤ n` except `n ∈ {4, 6, 8, 9, 15, 21}`. |
| `Papers/incremental_nc_coins/SmallCases.lean` | Small cyclic cases `n ∈ {8, 9, 15, 21}` (`case8`, `case9`, `case15`, `case21`) and explicit non-cyclic `LatinSquare` witnesses `sqr4` and `sqr6` (`isIncremental_sqr4`, `not_isCyclic_sqr4`, `isIncremental_sqr6`, `not_isCyclic_sqr6`). |
| `Papers/incremental_nc_coins/Main.lean` | Main existence theorems: Theorem 2 (`exists_cyclic_incremental_latinSquare`), Theorem 3 (`exists_incremental_latinSquare`), and Theorem 4 (`exists_incremental_latinSquare_representing_nqQueens`). |

## Formalization Notes

- Uses `IsLatinSquare`, `LatinSquare`, `LatinSquare.ofIsLatinRectangle`, `LatinSquare.add`,
  `LatinSquare.isotopicMap`, and `LatinSquare.rowEquiv` directly from
  `PaperLib.Combinatorics.LatinSquare.Basic`.
- Every proof compiles `sorry`-free with `0` warnings under standard Lean axioms.

## Building

```bash
lake exe cache get
lake build
```
