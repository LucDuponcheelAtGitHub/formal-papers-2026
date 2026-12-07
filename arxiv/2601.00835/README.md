# On the Diophantine Problem Related to Power Circuits (`arXiv:2601.00835v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Alexander Rybalov,
*On the Diophantine problem related to power circuits* (`Rybalov.tex`, `arXiv:2601.00835v4`),
exported via [`Papers/arxiv_2601_00835.lean`](Papers/arxiv_2601_00835/).

## Formalization Notes

Formalizing Alexander Rybalov, *On the Diophantine problem related to power circuits*
(`Rybalov.tex`, `arXiv:2601.00835v4`, DOI `10.46298/jgcc.2026.18.1.17270`, JGCC 18(1), 2026-04-01)
in Lean 4 involves one minor codomain clarification in Section 2 concerning
$\lfloor \log_2 x \rfloor$ on $\mathbb{N}_{>1}$, together with two small formalization
clarifications.

---

### Note 1: Codomain of $\lfloor \log_2 x \rfloor$ in Lemma 2.6

1. **Source location**: Section 2, lines 152–153 (definition of Diophantine definability of a
   function in $\widetilde{N}$) and Lemma 2.6, lines 201–203 of `Rybalov.tex`.
2. **Codomain clarification**: Lines 152–153 define a function
   $f : \mathbb{N}_{>1}^k \to \mathbb{N}_{>1}$ (taking values in $\mathbb{N}_{>1}$) to be
   Diophantine definable in $\widetilde{N}$ when its graph is Diophantine definable in
   $\widetilde{N}$. Lemma 2.6 (lines 201–203) then states that the integer binary logarithm
   $x \mapsto \lfloor \log_2 x \rfloor$ for $x > 1$ is Diophantine definable in $\widetilde{N}$.
   At $x = 2 \in \mathbb{N}_{>1}$ (and likewise at $x = 3 \in \mathbb{N}_{>1}$),
   $\lfloor \log_2 2 \rfloor = 1 \in \mathbb{N}_{>0} \setminus \mathbb{N}_{>1}$, so the image of
   $x \mapsto \lfloor \log_2 x \rfloor$ on $\mathbb{N}_{>1}$ is $\mathbb{N}_{>0}$ rather than
   $\mathbb{N}_{>1}$.
3. **Boundary witnesses in Lean**:
   - `Papers.arxiv_2601_00835.floor_logb_two_two` (`⌊Real.logb 2 2⌋ = 1`) and
     `Papers.arxiv_2601_00835.not_one_lt_floorLogTwoGtOne_two`
     (`¬ (1 < floorLogTwoGtOne ⟨2, by decide⟩)`) in
     [`Papers/arxiv_2601_00835/Arithmetic.lean`](Papers/arxiv_2601_00835/Arithmetic.lean).
   - `Papers.arxiv_2601_00835.not_forall_one_lt_floorLogTwoGtOne`
     (`¬ ∀ x : {x : ℕ+ // 1 < x}, 1 < floorLogTwoGtOne x`) in
     [`Papers/arxiv_2601_00835/Definability.lean`](Papers/arxiv_2601_00835/Definability.lean).
4. **Formalized statement with $\mathbb{N}_{>0}$ codomain**:
   - Defining $\mathbb{N}_{>0}$-valued function Diophantine definability for maps
     $f : \mathbb{N}_{>1}^k \to \mathbb{N}_{>0}$ (`IsGtOneToPNatDiophantineFun`) and stating the
     graph directly on $\mathbb{N}_{>0}^2$ accommodates the $\mathbb{N}_{>0}$ codomain while
     keeping the exact defining formula
     $y = \lfloor \log_2 x \rfloor \iff (2^y \le x) \wedge (x < 2^{y+1})$ over
     $x > 1, y \in \mathbb{N}_{>0}$:
     - `Papers.arxiv_2601_00835.powerCircuitOp_le_and_lt_iff` and
       `Papers.arxiv_2601_00835.eq_floorLogTwoGtOne_iff` in
       [`Papers/arxiv_2601_00835/Arithmetic.lean`](Papers/arxiv_2601_00835/Arithmetic.lean).
     - `Papers.arxiv_2601_00835.isEqDiophantineDefinable_floorLogTwoGraph`,
       `Papers.arxiv_2601_00835.isDiophantineDefinable_floorLogTwoGraph`, and
       `Papers.arxiv_2601_00835.isGtOneToPNatDiophantineFun_floorLogTwo` in
       [`Papers/arxiv_2601_00835/Definability.lean`](Papers/arxiv_2601_00835/Definability.lean).
   - All downstream results — Lemma 2.7 (`sq_characterization_iff`, `isGtOneDiophantineFun_sq`),
     Lemma 2.8 (`mul_characterization_iff`, `isGtOneDiophantineFun_mul`), Theorem 2.9
     (`not_isDecidableDiophantine_powerCircuit`), and Corollary 2.10
     (`not_isAutomaticStructure_powerCircuit`) — remain completely unaffected, because
     $\mathrm{sq}(x) = x^2$ and $\mathrm{mul}(x, y) = xy$ map $\mathbb{N}_{>1}$ into
     $\mathbb{N}_{>1}$ and the existential logarithm witnesses in Lemma 2.7 range over
     $\mathbb{N}_{>0}$.

---

### Additional Clarifications

1. **Implicit positivity of `k` in Lemma 2.7 (lines 218–238)**: When rewriting
   $y + x = k x (x + 1)$ over $x, y \in \mathbb{N}_{>0}$, positivity $y > 0$ automatically excludes
   $k = 0$ (since $y + x \ge 2$), while the lower bound at $k \ge 4$ applies directly to
   $k x^2 + (k - 1) x \ge 4 x^2$. This is recorded in
   `Papers.arxiv_2601_00835.MemSqCandidateSet.eq_sq_or` in
   [`Papers/arxiv_2601_00835/Arithmetic.lean`](Papers/arxiv_2601_00835/Arithmetic.lean).
2. **Automaticity notion in Corollary 2.10 (lines 296–298)**: Both general automaticity
   (`FirstOrder.Language.IsAutomaticStructure`) and injective automaticity
   (`FirstOrder.Language.IsInjectiveAutomaticStructure`) are refuted unconditionally under standard
   Lean axioms via `not_isAutomaticStructure_powerCircuit` and
   `not_isInjectiveAutomaticStructure_powerCircuit` in
   [`Papers/arxiv_2601_00835/Undecidability.lean`](Papers/arxiv_2601_00835/Undecidability.lean).

## Source & Attribution

- **Title**: *On the Diophantine problem related to power circuits*
- **Author(s)**: Alexander Rybalov
- **Copyright**: Copyright © 2026 Alexander Rybalov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00835v4 (`arXiv:2601.00835v4`); DOI: https://doi.org/10.46298/jgcc.2026.18.1.17270; Journal of Groups, Complexity, Cryptology, Vol. 18, Issue 1 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Library Reuse

Built on canonical `Mathlib` types (`ℕ+`, `MvPolynomial`, `FirstOrder.Language`, `Real.logb`,
`ComputablePred`, `Primrec`) together with reusable theory from `PaperLib`
(`PaperLib.NumberTheory.Diophantine.DPRM`, `PaperLib.NumberTheory.Diophantine.QFArith`,
`PaperLib.ModelTheory.AutomaticStructure.Diophantine`, and
`PaperLib.ModelTheory.AutomaticStructure.KhoussainovNerode`).

## Module Architecture

| Module | Scope |
|:--- |:--- |
| [`Papers/arxiv_2601_00835/Arithmetic.lean`](Papers/arxiv_2601_00835/Arithmetic.lean) | Power-circuit operation `powerCircuitOp` (`x · 2^y`), Mersenne divisibility equivalence (Lemma 2.3), existential `ℕ+` characterizations of divisibility (Lemma 2.4), order (Lemma 2.5), binary logarithm floor `⌊log₂ x⌋` (Lemma 2.6), squaring (Lemma 2.7), and polarization multiplication (Lemma 2.8) |
| [`Papers/arxiv_2601_00835/Definability.lean`](Papers/arxiv_2601_00835/Definability.lean) | First-order language `powerCircuitLang`, canonical `ℕ+` structure `instStructurePowerCircuitPNat`, order elimination (`IsDiophantineDefinable ↔ IsEqDiophantineDefinable`), `ℕ_{>1}`-restricted definability, and Diophantine definability of `<`, `∣`, `⌊log₂ x⌋` (with `ℕ_{>0}` codomain), squaring, and multiplication |
| [`Papers/arxiv_2601_00835/RestrictedDP.lean`](Papers/arxiv_2601_00835/RestrictedDP.lean) | Cook/Turing reduction from `DP(ℕ)` to `DP(ℕ_{>k})` (Lemma 2.1) and undecidability of `DP(ℕ_{>k})` for every `k : ℕ` (Corollary 2.2) via `restrictedQuerySystems` and DPRM, `SkolemEq` coding, and primitive-recursive reduction of `DP(ℕ_{>1})` to Skolem form (`toSkolemSystem`) |
| [`Papers/arxiv_2601_00835/Undecidability.lean`](Papers/arxiv_2601_00835/Undecidability.lean) | Primitive-recursive pure-equational compilation `compileSkolemSystem`, Gödel-encoded reduction `encodeCompiledSkolemSystem`, undecidability of equational and general Diophantine problems over `ℕ+` (Theorem 2.9), undecidability of `completeTheory ℕ+`, non-automaticity via Khoussainov–Nerode (Corollary 2.10), and concrete witnesses |

## Source Correspondence Map

| Source item (`Rybalov.tex`, `arXiv:2601.00835v4`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Structure $\widetilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$ (`ll. 67, 95, 140, 269`) | `Arithmetic.lean`, `Definability.lean` | `powerCircuitOp`, `powerCircuitLang`, `instComputableLanguagePowerCircuitLang`, `instStructurePowerCircuitPNat` |
| Restricted problem $\mathcal{DP}(\mathbb{N}_{>k})$ & Lemma 2.1 (`ll. 118–134`) | `RestrictedDP.lean` | `IsRestrictedEqSolvable`, `IsRestrictedSystemSolvable`, `IsMvPolyRestrictedSystemSolvable`, `restrictedQuerySystems`, `primrec₂_restrictedQuerySystems`, `computable_restrictedQuerySystems`, `exists_eval_eq_iff_exists_mem_restrictedQuerySystems` |
| Corollary 2.2 (`ll. 136–138`, undecidability of $\mathcal{DP}(\mathbb{N}_{>k})$) | `RestrictedDP.lean` | `not_computablePred_isRestrictedSystemSolvable`, `not_computablePred_isRestrictedEqSolvable`, `exists_not_computablePred_exists_eval_gt_eq_zero`, `SkolemEq.not_computablePred_isSystemGtOneSolvable` |
| $\mathbb{N}_{>1}$-Diophantine definability (`ll. 145–153`) | `Definability.lean` | `IsGtOneDiophantineRel`, `IsGtOneDiophantineFun`, `IsGtOneToPNatDiophantineFun`, `isDiophantineDefinable_powerCircuit_iff_eq`, `isDecidableDiophantine_powerCircuit_iff_eq` |
| Lemma 2.3 (`ll. 157–173`, $m \mid n \iff 2^m - 1 \mid 2^n - 1$) | `Arithmetic.lean` | `dvd_iff_two_pow_sub_one_dvd`, `intCast_dvd_iff_two_pow_sub_one_dvd` |
| Lemma 2.4 (`ll. 176–185`, $x \mid y$) | `Arithmetic.lean`, `Definability.lean` | `dvd_iff_exists_powerCircuitOp_eq`, `isEqDiophantineDefinable_dvd`, `isDiophantineDefinable_dvd`, `isGtOneDiophantineRel_dvd` |
| Lemma 2.5 (`ll. 191–197`, $x < y$) | `Arithmetic.lean`, `Definability.lean` | `pnat_lt_iff_exists_add_eq`, `pnat_le_iff_exists_add_eq_add_one`, `isEqDiophantineDefinable_lt`, `isDiophantineDefinable_lt`, `isGtOneDiophantineRel_lt`, `isEqDiophantineDefinable_gt_one` |
| Lemma 2.6 (`ll. 201–210`, $\lfloor \log_2 x \rfloor$ for $x > 1$) | `Arithmetic.lean`, `Definability.lean` | `floorLogTwoGtOne`, `powerCircuitOp_le_and_lt_iff`, `eq_floorLogTwoGtOne_iff`, `isEqDiophantineDefinable_floorLogTwoGraph`, `isDiophantineDefinable_floorLogTwoGraph`, `isGtOneToPNatDiophantineFun_floorLogTwo`, `not_one_lt_floorLogTwoGtOne_two`, `not_forall_one_lt_floorLogTwoGtOne` |
| Lemma 2.7 (`ll. 212–254`, $x^2$ for $x > 1$) | `Arithmetic.lean`, `Definability.lean` | `MemMultipleConsecSet`, `MemSqCandidateSet`, `SqFilterPred`, `sq_characterization_iff`, `sqGtOne`, `isEqDiophantineDefinable_sqGraph`, `isDiophantineDefinable_sqGraph`, `isGtOneDiophantineFun_sq` |
| Lemma 2.8 (`ll. 256–265`, $xy$ for $x, y > 1$) | `Arithmetic.lean`, `Definability.lean` | `mul_characterization_iff`, `mulGtOne`, `mulGraphEqList`, `mulGraphEqList_spec`, `isEqDiophantineDefinable_mulGraph`, `isDiophantineDefinable_mulGraph`, `isGtOneDiophantineFun_mul` |
| Theorem 2.9 (`ll. 268–291`, Skolem reduction & undecidability of $\mathcal{DP}(\widetilde{N})$) | `RestrictedDP.lean`, `Undecidability.lean` | `SkolemEq`, `toSkolemSystem`, `isSystemGtOneSolvable_toSkolemSystem_iff`, `compiledSkolemArity`, `compileSkolemSystem`, `isEqSolvable_compileSkolemSystem_iff`, `encodeCompiledSkolemSystem`, `not_isDecidableEqDiophantine_powerCircuit`, `not_isDecidableDiophantine_powerCircuit` |
| Corollary 2.10 (`ll. 296–298`, non-automaticity of $\widetilde{N}$) | `Undecidability.lean` | `isUndecidable_completeTheory_powerCircuit`, `not_isAutomaticStructure_powerCircuit`, `not_isInjectiveAutomaticStructure_powerCircuit` |
| Non-vacuity and non-tautology witnesses | `RestrictedDP.lean`, `Undecidability.lean` | `exists_isRestrictedSystemSolvable`, `exists_not_isRestrictedSystemSolvable`, `SkolemEq.exists_isSystemGtOneSolvable`, `SkolemEq.exists_not_isSystemGtOneSolvable`, `exists_solvable_compiledSkolemSystem`, `exists_unsolvable_compiledSkolemSystem` |

*Scope note on Introduction citations*: Section 1 cites Matiyasevich / Davis–Putnam–Robinson
(`DPR`, `Mat`) and Khoussainov–Nerode (`KN`), both of which are proved and instantiated under
standard Lean axioms via `PaperLib.NumberTheory.Diophantine.DPRM` and
`PaperLib.ModelTheory.AutomaticStructure.KhoussainovNerode`. The historical references to
Semenov (`Sem`), Robinson (`Rob`), Beltjukov (`Bel`), Lipshitz (`Lip`), and Myasnikov–Ushakov–Won
(`MUW1`, `MUW2`) appear only as motivation and contrast in prose and are not invoked in any proof.
