module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12912.DihedralBounds
public import Papers.arxiv_2610_12912.DihedralSmall

/-!
# Product Dominance of All Dihedral Groups `D_n` for `n ≥ 3`

Resolution of the Miller–Vissuet conjecture and Theorem 6.2 of Amit et al., *Product and Quotient
Set Dominance in Finite Groups* (`arXiv:2610.12912v1`), proving under standard Lean axioms that
every dihedral group `DihedralGroup n` with `3 ≤ n` is product-dominant
(`IsProductDominant (DihedralGroup n)`), by combining the Section 6.1 analytic dominance threshold
`61 ≤ n` (`isProductDominant_dihedralGroup_of_ge_61`) with the finite-range verification
`3 ≤ n ≤ 60` (`isProductDominant_dihedralGroup_of_Icc`).

## Main declarations

- `isProductDominant_dihedralGroup`: for every `n : ℕ` with `[NeZero n]` and `3 ≤ n`,
  `IsProductDominant (DihedralGroup n)`.
- `dihedral_dominance_classification`: complete classification across all `n ≥ 1`:
  `DihedralGroup 1` and `DihedralGroup 2` are balanced (`IsBalancedGroup`), whereas every
  `DihedralGroup n` with `3 ≤ n` is product-dominant (`IsProductDominant`).
- `dihedral_miller_vissuet_witness`: concrete joint instantiations across `n ∈ {3, 4, 30, 60, 61,
  62, 100}`.

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`):
- Section 1.1, `\label{conj:miller_vissuet}` (`lines 176–180`): `isProductDominant_dihedralGroup`,
  `dihedral_dominance_classification`.
- Section 6.1, `\label{thm:dihedralgroups}` (`lines 974–1014`) and Appendix A:
  `isProductDominant_dihedralGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12912

/-- Resolution of the Miller–Vissuet conjecture: every dihedral group `DihedralGroup n` of order
`2 * n` with `3 ≤ n` is product-dominant (`IsProductDominant (DihedralGroup n)`). -/
theorem isProductDominant_dihedralGroup {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    IsProductDominant (DihedralGroup n) := by
  rcases le_or_gt n 60 with hle | hgt
  · exact isProductDominant_dihedralGroup_of_Icc hn hle
  · exact isProductDominant_dihedralGroup_of_ge_61 hgt

/-- Complete product/quotient dominance classification for finite dihedral groups `DihedralGroup n`
(`n ≥ 1`): `DihedralGroup 1` and `DihedralGroup 2` are balanced, while `DihedralGroup n` is
product-dominant for every `n ≥ 3`. -/
theorem dihedral_dominance_classification :
    IsBalancedGroup (DihedralGroup 1) ∧
      IsBalancedGroup (DihedralGroup 2) ∧
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → IsProductDominant (DihedralGroup n) :=
  ⟨isBalancedGroup_dihedralGroup_one, isBalancedGroup_dihedralGroup_two,
    fun _ _ hn ↦ isProductDominant_dihedralGroup hn⟩

/-- Concrete instantiations of `isProductDominant_dihedralGroup` across small, boundary, and
analytic-regime dihedral orders (`n = 3, 4, 30, 60, 61, 62, 100`). -/
theorem dihedral_miller_vissuet_witness :
    IsProductDominant (DihedralGroup 3) ∧
      IsProductDominant (DihedralGroup 4) ∧
      IsProductDominant (DihedralGroup 30) ∧
      IsProductDominant (DihedralGroup 60) ∧
      IsProductDominant (DihedralGroup 61) ∧
      IsProductDominant (DihedralGroup 62) ∧
      IsProductDominant (DihedralGroup 100) :=
  ⟨isProductDominant_dihedralGroup (by decide),
    isProductDominant_dihedralGroup (by decide),
    isProductDominant_dihedralGroup (by decide),
    isProductDominant_dihedralGroup (by decide),
    isProductDominant_dihedralGroup (by decide),
    isProductDominant_dihedralGroup (by decide),
    isProductDominant_dihedralGroup (by decide)⟩

end Papers.arxiv_2610_12912
