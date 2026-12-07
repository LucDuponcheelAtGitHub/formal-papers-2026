module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Lu, Kenneth R. Brown, "Building codes
   with transversal CCZ using projective geometry and SAT solvers", arXiv:2610.09341 (v2),
   https://arxiv.org/abs/2610.09341. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.NestedCSSCode
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Shared Definitions for Transversal CCZ CSS Codes from Projective Geometry

Foundational definitions for the formalization of Lu and Brown (`arXiv:2610.09341v2`):

1. **Campbell–Howard (CH) nine parity conditions and multiplicity-free supports**:
   `SatisfiesCHK`, `SatisfiesCHKS`, `SatisfiesCHS`, `SatisfiesCH`, and `IsMultiplicityFree`
   (`\label{tab:exp-conditions}`, `\label{lem:exp-fiber}`).
2. **Column indicators, origin indicators, and subset monomials**:
   `colIndicator`, `originIndicator`, and `subsetMonomial`
   (`\label{def:exp-indicator}`, `\label{lem:exp-origin-indicator}`, `\label{eq:exp-bridge}`).
3. **Multi-qubit Hilbert space, logical states, diagonal Clifford corrections, and transversal
   `T/T^\dagger` patterns**:
   `QubitSpace`, `compKet`, `cosetLogicalKet`, `omega8`, `diagQubitOp`, `transversalT`, `physS`,
   `physZ`, `physCZ`, `globalPhaseOp`, `IsDiagCliffordProduct`, `IsDiagCliffordOp`,
   `IsSingleQubitDiagCliffordOp`, `cczPhaseSign`, `RealizesLogicalCCZ`, `IsSignVec`,
   `signedWeight`, `transversalTPattern`, `IsSingleQubitTransversalCCZ`, and `AdmitsTTdagCCZ`
   (`\label{eq:exp-logicalstate}`, `\label{eq:exp-FQT-CCZ}`, `\label{thm:exp-NS}`,
   `\label{eq:exp-sw}`, `\label{def:exp-CI}`).
4. **Subspace-complement stabilizers, `FG48`, and the `[[48, 3, 3]]` code `Q_48`**:
   `subspaceComplementPts`, `FGBlockCoord`, `subspaceComplementBlockMatrix`, `fg48Matrix`,
   `fg48Code`, `q48LabelMap`, `q48LogicalMatrix`, `q48CSSCode`, `q48PolyQ1`, `q48PolyQ2`,
   `q48FlipPoly`, `q48FlipVec`, and `q48SignVec`
   (`\label{def:exp-flatcomplement}`, `\label{cor:exp-blockform}`, `\label{eq:exp-blockform}`,
   `\label{tab:exp-labelmap}`, `\label{prop:exp-q48-tpattern}`).

## Main declarations

* `Papers.«arxiv-2610.09341».SatisfiesCHK`, `Papers.«arxiv-2610.09341».SatisfiesCHKS`,
  `Papers.«arxiv-2610.09341».SatisfiesCHS`, `Papers.«arxiv-2610.09341».SatisfiesCH`,
  `Papers.«arxiv-2610.09341».IsMultiplicityFree`.
* `Papers.«arxiv-2610.09341».colIndicator`, `Papers.«arxiv-2610.09341».originIndicator`,
  `Papers.«arxiv-2610.09341».subsetMonomial`.
* `Papers.«arxiv-2610.09341».QubitSpace`, `Papers.«arxiv-2610.09341».compKet`,
  `Papers.«arxiv-2610.09341».cosetLogicalKet`, `Papers.«arxiv-2610.09341».omega8`,
  `Papers.«arxiv-2610.09341».transversalT`, `Papers.«arxiv-2610.09341».IsDiagCliffordProduct`,
  `Papers.«arxiv-2610.09341».IsDiagCliffordOp`,
  `Papers.«arxiv-2610.09341».IsSingleQubitDiagCliffordOp`,
  `Papers.«arxiv-2610.09341».RealizesLogicalCCZ`, `Papers.«arxiv-2610.09341».signedWeight`,
  `Papers.«arxiv-2610.09341».transversalTPattern`,
  `Papers.«arxiv-2610.09341».IsSingleQubitTransversalCCZ`,
  `Papers.«arxiv-2610.09341».AdmitsTTdagCCZ`.
* `Papers.«arxiv-2610.09341».subspaceComplementPts`, `Papers.«arxiv-2610.09341».FGBlockCoord`,
  `Papers.«arxiv-2610.09341».subspaceComplementBlockMatrix`, `Papers.«arxiv-2610.09341».fg48Matrix`,
  `Papers.«arxiv-2610.09341».fg48Code`, `Papers.«arxiv-2610.09341».q48LabelMap`,
  `Papers.«arxiv-2610.09341».q48LogicalMatrix`, `Papers.«arxiv-2610.09341».q48CSSCode`,
  `Papers.«arxiv-2610.09341».q48FlipPoly`, `Papers.«arxiv-2610.09341».q48FlipVec`,
  `Papers.«arxiv-2610.09341».q48SignVec`.

## Source correspondence

* `arXiv:2610.09341v2`:
  * Section 1 (`sections/expedited_introduction.tex`): `\label{eq:exp-logicalstate}`,
    `\label{tab:exp-conditions}`.
  * Section 2 (`sections/expedited_fg48_spine.tex`): `\label{lem:exp-fiber}`,
    `\label{def:exp-flatcomplement}`, `\label{eq:exp-blockform}`, `\label{cor:exp-blockform}`.
  * Section 3 (`sections/expedited_criterion.tex`): `\label{def:exp-indicator}`,
    `\label{tab:exp-labelmap}`, `\label{eq:exp-sw}`, `\label{def:exp-CI}`, `\label{eq:exp-CI}`,
    `\label{eq:exp-tpattern}`.
  * Appendix A (`sections/expedited_appendix_artifacts.tex`): `\label{lem:exp-origin-indicator}`.
-/

public section

namespace Papers.arxiv_2610_09341

open InformationTheory Matrix TauCeti

/-! ### 1. Nine Campbell–Howard conditions and multiplicity-free supports -/

section CHConditions

variable {ι σ : Type*} [Fintype ι]

/-- Logical-only Campbell–Howard conditions **K1**, **K2**, and **K3** on a `3 × n` logical row
matrix `K` over `𝔽₂`: even row weights, even pairwise overlaps, and odd triple overlap. -/
def SatisfiesCHK (K : Matrix (Fin 3) ι (ZMod 2)) : Prop :=
  (∀ i : Fin 3, Even (hammingNorm (K.row i))) ∧
    (∀ i i' : Fin 3, i ≠ i' → Even (hammingNorm (K.row i * K.row i'))) ∧
    Odd (hammingNorm (K.row 0 * K.row 1 * K.row 2))

theorem satisfiesCHK_def (K : Matrix (Fin 3) ι (ZMod 2)) :
    SatisfiesCHK K =
      ((∀ i : Fin 3, Even (hammingNorm (K.row i))) ∧
        (∀ i i' : Fin 3, i ≠ i' → Even (hammingNorm (K.row i * K.row i'))) ∧
        Odd (hammingNorm (K.row 0 * K.row 1 * K.row 2))) := by rfl

@[simp]
theorem satisfiesCHK_iff {K : Matrix (Fin 3) ι (ZMod 2)} :
    SatisfiesCHK K ↔
      (∀ i : Fin 3, Even (hammingNorm (K.row i))) ∧
        (∀ i i' : Fin 3, i ≠ i' → Even (hammingNorm (K.row i * K.row i'))) ∧
        Odd (hammingNorm (K.row 0 * K.row 1 * K.row 2)) := by rfl

/-- Mixed logical-stabilizer Campbell–Howard conditions **KS1**, **KS2**, and **KS3** on `K` and
`S`: even pairwise `K_i ∧ S_l` overlaps, even `K_i ∧ K_{i'} ∧ S_l` overlaps, and even
`K_i ∧ S_l ∧ S_{l'}` overlaps. -/
def SatisfiesCHKS (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) : Prop :=
  (∀ (i : Fin 3) (l : σ), Even (hammingNorm (K.row i * S.row l))) ∧
    (∀ (i i' : Fin 3) (l : σ), i ≠ i' → Even (hammingNorm (K.row i * K.row i' * S.row l))) ∧
    (∀ (i : Fin 3) (l l' : σ), l ≠ l' → Even (hammingNorm (K.row i * S.row l * S.row l')))

theorem satisfiesCHKS_def (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    SatisfiesCHKS K S =
      ((∀ (i : Fin 3) (l : σ), Even (hammingNorm (K.row i * S.row l))) ∧
        (∀ (i i' : Fin 3) (l : σ), i ≠ i' →
          Even (hammingNorm (K.row i * K.row i' * S.row l))) ∧
        (∀ (i : Fin 3) (l l' : σ), l ≠ l' →
          Even (hammingNorm (K.row i * S.row l * S.row l')))) := by rfl

@[simp]
theorem satisfiesCHKS_iff {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} :
    SatisfiesCHKS K S ↔
      (∀ (i : Fin 3) (l : σ), Even (hammingNorm (K.row i * S.row l))) ∧
        (∀ (i i' : Fin 3) (l : σ), i ≠ i' →
          Even (hammingNorm (K.row i * K.row i' * S.row l))) ∧
        (∀ (i : Fin 3) (l l' : σ), l ≠ l' →
          Even (hammingNorm (K.row i * S.row l * S.row l'))) := by rfl

/-- Stabilizer-only Campbell–Howard conditions **S1**, **S2**, and **S3** on `S`: even row weights,
even pairwise overlaps, and even triple overlaps among distinct rows. -/
def SatisfiesCHS (S : Matrix σ ι (ZMod 2)) : Prop :=
  (∀ l : σ, Even (hammingNorm (S.row l))) ∧
    (∀ l l' : σ, l ≠ l' → Even (hammingNorm (S.row l * S.row l'))) ∧
    (∀ l l' l'' : σ, l ≠ l' → l ≠ l'' → l' ≠ l'' →
      Even (hammingNorm (S.row l * S.row l' * S.row l'')))

theorem satisfiesCHS_def (S : Matrix σ ι (ZMod 2)) :
    SatisfiesCHS S =
      ((∀ l : σ, Even (hammingNorm (S.row l))) ∧
        (∀ l l' : σ, l ≠ l' → Even (hammingNorm (S.row l * S.row l'))) ∧
        (∀ l l' l'' : σ, l ≠ l' → l ≠ l'' → l' ≠ l'' →
          Even (hammingNorm (S.row l * S.row l' * S.row l'')))) := by rfl

@[simp]
theorem satisfiesCHS_iff {S : Matrix σ ι (ZMod 2)} :
    SatisfiesCHS S ↔
      (∀ l : σ, Even (hammingNorm (S.row l))) ∧
        (∀ l l' : σ, l ≠ l' → Even (hammingNorm (S.row l * S.row l'))) ∧
        (∀ l l' l'' : σ, l ≠ l' → l ≠ l'' → l' ≠ l'' →
          Even (hammingNorm (S.row l * S.row l' * S.row l''))) := by rfl

/-- All nine Campbell–Howard conditions (**K1–K3**, **KS1–KS3**, **S1–S3**) on the stacked
generator matrix `G = [K; S]`. -/
def SatisfiesCH (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) : Prop :=
  SatisfiesCHK K ∧ SatisfiesCHKS K S ∧ SatisfiesCHS S

theorem satisfiesCH_def (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    SatisfiesCH K S = (SatisfiesCHK K ∧ SatisfiesCHKS K S ∧ SatisfiesCHS S) := by rfl

@[simp]
theorem satisfiesCH_iff {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} :
    SatisfiesCH K S ↔ SatisfiesCHK K ∧ SatisfiesCHKS K S ∧ SatisfiesCHS S := by rfl

theorem SatisfiesCH.k1 {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : SatisfiesCH K S) (i : Fin 3) : Even (hammingNorm (K.row i)) := h.1.1 i

theorem SatisfiesCH.k2 {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : SatisfiesCH K S) {i i' : Fin 3} (hne : i ≠ i') :
    Even (hammingNorm (K.row i * K.row i')) := h.1.2.1 i i' hne

theorem SatisfiesCH.k3 {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : SatisfiesCH K S) : Odd (hammingNorm (K.row 0 * K.row 1 * K.row 2)) := h.1.2.2

theorem SatisfiesCH.ks1 {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : SatisfiesCH K S) (i : Fin 3) (l : σ) : Even (hammingNorm (K.row i * S.row l)) :=
  h.2.1.1 i l

theorem SatisfiesCH.ks2 {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : SatisfiesCH K S) {i i' : Fin 3} (hne : i ≠ i') (l : σ) :
    Even (hammingNorm (K.row i * K.row i' * S.row l)) := h.2.1.2.1 i i' l hne

theorem SatisfiesCH.ks3 {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : SatisfiesCH K S) (i : Fin 3) {l l' : σ} (hne : l ≠ l') :
    Even (hammingNorm (K.row i * S.row l * S.row l')) := h.2.1.2.2 i l l' hne

theorem SatisfiesCH.s1 {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : SatisfiesCH K S) (l : σ) : Even (hammingNorm (S.row l)) := h.2.2.1 l

theorem SatisfiesCH.s2 {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : SatisfiesCH K S) {l l' : σ} (hne : l ≠ l') :
    Even (hammingNorm (S.row l * S.row l')) := h.2.2.2.1 l l' hne

theorem SatisfiesCH.s3 {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (h : SatisfiesCH K S) {l l' l'' : σ} (h12 : l ≠ l') (h13 : l ≠ l'') (h23 : l' ≠ l'') :
    Even (hammingNorm (S.row l * S.row l' * S.row l'')) := h.2.2.2.2 l l' l'' h12 h13 h23

end CHConditions

/-- A stacked generator matrix `G = [K; S]` has *multiplicity-free* support when no column has zero
syndrome `S.col j = 0` with nonzero logical label `K.col j ≠ 0`, and no two columns share the same
nonzero syndrome `S.col i = S.col j ≠ 0` with distinct logical labels `K.col i ≠ K.col j`. -/
def IsMultiplicityFree {ι κ σ : Type*} (K : Matrix κ ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    Prop :=
  (∀ j : ι, S.col j = 0 → K.col j = 0) ∧
    (∀ i j : ι, S.col i ≠ 0 → S.col i = S.col j → K.col i = K.col j)

theorem isMultiplicityFree_def {ι κ σ : Type*} (K : Matrix κ ι (ZMod 2))
    (S : Matrix σ ι (ZMod 2)) :
    IsMultiplicityFree K S =
      ((∀ j : ι, S.col j = 0 → K.col j = 0) ∧
        (∀ i j : ι, S.col i ≠ 0 → S.col i = S.col j → K.col i = K.col j)) := by rfl

@[simp]
theorem isMultiplicityFree_iff {ι κ σ : Type*} {K : Matrix κ ι (ZMod 2)}
    {S : Matrix σ ι (ZMod 2)} :
    IsMultiplicityFree K S ↔
      (∀ j : ι, S.col j = 0 → K.col j = 0) ∧
        (∀ i j : ι, S.col i ≠ 0 → S.col i = S.col j → K.col i = K.col j) := by rfl

/-! ### 2. Column indicators, origin indicators, and subset monomials -/

/-- The *column indicator* Boolean function `χ_M : (ρ → 𝔽₂) → 𝔽₂` of a binary matrix `M`, taking
value `1` on columns `Set.range M.col` and `0` elsewhere. -/
noncomputable def colIndicator {ρ ι : Type*} (M : Matrix ρ ι (ZMod 2)) : (ρ → ZMod 2) → ZMod 2 :=
  TauCeti.flatIndicator (ZMod 2) (Set.range M.col)

theorem colIndicator_def {ρ ι : Type*} (M : Matrix ρ ι (ZMod 2)) :
    colIndicator M = TauCeti.flatIndicator (ZMod 2) (Set.range M.col) := by rfl

@[simp]
theorem colIndicator_eq_one_iff {ρ ι : Type*} {M : Matrix ρ ι (ZMod 2)} {v : ρ → ZMod 2} :
    colIndicator M v = 1 ↔ v ∈ Set.range M.col :=
  TauCeti.flatIndicator_eq_one_iff

@[simp]
theorem colIndicator_eq_zero_iff {ρ ι : Type*} {M : Matrix ρ ι (ZMod 2)} {v : ρ → ZMod 2} :
    colIndicator M v = 0 ↔ v ∉ Set.range M.col :=
  TauCeti.flatIndicator_eq_zero_iff

/-- The *origin indicator* `δ₀(v) = ∏_{i=1}^m (1 + v_i)` on `𝔽₂^m`. -/
def originIndicator (m : ℕ) : (Fin m → ZMod 2) → ZMod 2 :=
  fun v ↦ ∏ i : Fin m, (1 + v i)

theorem originIndicator_def (m : ℕ) :
    originIndicator m = fun v ↦ ∏ i : Fin m, (1 + v i) := by rfl

@[simp]
theorem originIndicator_apply (m : ℕ) (v : Fin m → ZMod 2) :
    originIndicator m v = ∏ i : Fin m, (1 + v i) := by rfl

/-- The multilinear *subset monomial* `m_T(v) = ∏_{i ∈ T} v_i` on `(ρ → R)`. -/
def subsetMonomial {ρ R : Type*} [CommSemiring R] (T : Finset ρ) (v : ρ → R) : R :=
  ∏ i ∈ T, v i

theorem subsetMonomial_def {ρ R : Type*} [CommSemiring R] (T : Finset ρ) (v : ρ → R) :
    subsetMonomial T v = ∏ i ∈ T, v i := by rfl

@[simp]
theorem subsetMonomial_apply {ρ R : Type*} [CommSemiring R] (T : Finset ρ) (v : ρ → R) :
    subsetMonomial T v = ∏ i ∈ T, v i := by rfl

theorem subsetMonomial_empty {ρ R : Type*} [CommSemiring R] (v : ρ → R) :
    subsetMonomial (∅ : Finset ρ) v = 1 := by
  simp

/-! ### 3. Multi-qubit Hilbert space, logical states, diagonal Cliffords, and `T/T^\dagger` -/

/-- The `n`-qubit complex Hilbert space `ℂ^{2^|ι|}` indexed by computational basis strings
`ι → ZMod 2`, equipped with its canonical `L²` inner product. -/
abbrev QubitSpace (ι : Type*) :=
  EuclideanSpace ℂ (ι → ZMod 2)

/-- Computational basis ket `|v⟩ ∈ QubitSpace ι` for `v : ι → ZMod 2`. -/
noncomputable def compKet {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : QubitSpace ι :=
  EuclideanSpace.single v 1

theorem compKet_def {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    compKet v = EuclideanSpace.single v 1 := by rfl

@[simp]
theorem ofLp_compKet {ι : Type*} [Fintype ι] (v w : ι → ZMod 2) :
    (compKet v).ofLp w = if w = v then 1 else 0 := by
  rw [compKet_def]
  exact PiLp.single_apply 2 ℂ v 1 w

/-- Primitive eighth root of unity `ω = exp(2πi / 8) = exp(πi / 4) ∈ ℂ`. -/
noncomputable def omega8 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 8)

theorem omega8_def : omega8 = Complex.exp (2 * Real.pi * Complex.I / 8) := by rfl

/-- Diagonal linear operator on `QubitSpace ι` multiplying each computational basis ket `|v⟩` by
`φ v ∈ ℂ`. -/
noncomputable def diagQubitOp {ι : Type*} (φ : (ι → ZMod 2) → ℂ) :
    QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  (WithLp.linearEquiv 2 ℂ ((ι → ZMod 2) → ℂ)).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun v ↦ φ v • LinearMap.proj v) ∘ₗ
    (WithLp.linearEquiv 2 ℂ ((ι → ZMod 2) → ℂ)).toLinearMap

@[simp]
theorem ofLp_diagQubitOp_apply {ι : Type*} (φ : (ι → ZMod 2) → ℂ)
    (ψ : QubitSpace ι) (v : ι → ZMod 2) :
    (diagQubitOp φ ψ).ofLp v = φ v * ψ.ofLp v := by rfl

@[simp]
theorem diagQubitOp_compKet {ι : Type*} [Fintype ι] (φ : (ι → ZMod 2) → ℂ)
    (v : ι → ZMod 2) : diagQubitOp φ (compKet v) = φ v • compKet v := by
  ext w
  simp only [ofLp_diagQubitOp_apply, PiLp.smul_apply, smul_eq_mul, ofLp_compKet]
  split_ifs with hwv
  · subst hwv; ring
  · ring

@[simp]
theorem diagQubitOp_one {ι : Type*} :
    diagQubitOp (1 : (ι → ZMod 2) → ℂ) = LinearMap.id := by
  ext ψ v
  change (diagQubitOp 1 ψ).ofLp v = ψ.ofLp v
  simp

@[simp]
theorem diagQubitOp_comp {ι : Type*} (φ₁ φ₂ : (ι → ZMod 2) → ℂ) :
    diagQubitOp φ₁ ∘ₗ diagQubitOp φ₂ = diagQubitOp (φ₁ * φ₂) := by
  ext ψ v
  change (diagQubitOp φ₁ (diagQubitOp φ₂ ψ)).ofLp v = (diagQubitOp (φ₁ * φ₂) ψ).ofLp v
  simp [mul_assoc]

/-- Encoded CSS computational-basis state `|x_L⟩ = 2^{-s/2} ∑_{c ∈ x ᵥ* K + C₂} |c⟩` in
`QubitSpace ι` (`\label{eq:exp-logicalstate}`). -/
noncomputable def cosetLogicalKet {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (x : Fin 3 → ZMod 2) :
    QubitSpace ι :=
  let _dec := Classical.decEq ι
  ((Real.sqrt ((2 : ℝ) ^ (NestedCSSCode.ofStacked K S).xStabRank) : ℂ))⁻¹ •
    ∑ c : ι → ZMod 2,
      TauCeti.flatIndicator ℂ (S.generatedBy : Set (ι → ZMod 2)) (c - x ᵥ* K) • compKet c

theorem cosetLogicalKet_def {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (x : Fin 3 → ZMod 2) :
    cosetLogicalKet K S x =
      (let _dec := Classical.decEq ι
      ((Real.sqrt ((2 : ℝ) ^ (NestedCSSCode.ofStacked K S).xStabRank) : ℂ))⁻¹ •
        ∑ c : ι → ZMod 2,
          TauCeti.flatIndicator ℂ (S.generatedBy : Set (ι → ZMod 2)) (c - x ᵥ* K) • compKet c) :=
  by rfl

@[simp]
theorem ofLp_cosetLogicalKet_of_mem {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {x : Fin 3 → ZMod 2}
    {v : ι → ZMod 2} (hv : v - x ᵥ* K ∈ S.generatedBy) :
    (cosetLogicalKet K S x).ofLp v =
      ((Real.sqrt ((2 : ℝ) ^ (NestedCSSCode.ofStacked K S).xStabRank) : ℂ))⁻¹ := by
  classical
  rw [cosetLogicalKet_def]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, ofLp_compKet, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [TauCeti.flatIndicator_of_mem hv, mul_one]

@[simp]
theorem ofLp_cosetLogicalKet_of_notMem {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {x : Fin 3 → ZMod 2}
    {v : ι → ZMod 2} (hv : v - x ᵥ* K ∉ S.generatedBy) :
    (cosetLogicalKet K S x).ofLp v = 0 := by
  classical
  rw [cosetLogicalKet_def]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, ofLp_compKet, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [TauCeti.flatIndicator_of_notMem hv, mul_zero]

/-- Physical transversal `T^{\otimes n}` operator sending `|v⟩ ↦ ω^{|v|} |v⟩`. -/
noncomputable def transversalT {ι : Type*} [Fintype ι] : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  diagQubitOp fun v ↦ omega8 ^ hammingNorm v

theorem transversalT_def {ι : Type*} [Fintype ι] :
    (transversalT : QubitSpace ι →ₗ[ℂ] QubitSpace ι) =
      diagQubitOp fun v ↦ omega8 ^ hammingNorm v := by rfl

/-- Physical single-qubit phase gate `S_j = diag(1, ω²)` acting on qubit `j`. -/
noncomputable def physS {ι : Type*} (j : ι) : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  diagQubitOp fun v ↦ if v j = 0 then 1 else omega8 ^ 2

theorem physS_def {ι : Type*} (j : ι) :
    physS j = diagQubitOp fun v ↦ if v j = 0 then 1 else omega8 ^ 2 := by rfl

/-- Physical single-qubit Pauli `Z_j = diag(1, ω⁴)` acting on qubit `j`. -/
noncomputable def physZ {ι : Type*} (j : ι) : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  diagQubitOp fun v ↦ if v j = 0 then 1 else omega8 ^ 4

theorem physZ_def {ι : Type*} (j : ι) :
    physZ j = diagQubitOp fun v ↦ if v j = 0 then 1 else omega8 ^ 4 := by rfl

/-- Physical two-qubit controlled-`Z` gate `CZ_{j, j'} = diag(1, 1, 1, ω⁴)` on distinct qubits
`j ≠ j'`. -/
noncomputable def physCZ {ι : Type*} (j j' : ι) : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  diagQubitOp fun v ↦ if v j = 1 ∧ v j' = 1 then omega8 ^ 4 else 1

theorem physCZ_def {ι : Type*} (j j' : ι) :
    physCZ j j' = diagQubitOp fun v ↦ if v j = 1 ∧ v j' = 1 then omega8 ^ 4 else 1 := by rfl

/-- Global scalar phase operator `e^{i θ} I` on `QubitSpace ι`. -/
noncomputable def globalPhaseOp {ι : Type*} (θ : ℝ) :
    QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  Complex.exp (θ * Complex.I) • LinearMap.id

theorem globalPhaseOp_def {ι : Type*} (θ : ℝ) :
    (globalPhaseOp θ : QubitSpace ι →ₗ[ℂ] QubitSpace ι) =
      Complex.exp (θ * Complex.I) • LinearMap.id := by rfl

/-- Operators on `QubitSpace ι` expressible strictly as a finite product of single-qubit `S` gates
and two-qubit `CZ` gates on distinct qubits (`\label{thm:exp-NS}`(i)). -/
def IsDiagCliffordProduct {ι : Type*} (C : QubitSpace ι →ₗ[ℂ] QubitSpace ι) : Prop :=
  C ∈ Submonoid.closure
    ((Set.range (physS (ι := ι))) ∪ {U | ∃ j j' : ι, j ≠ j' ∧ U = physCZ j j'})

theorem isDiagCliffordProduct_def {ι : Type*}
    (C : QubitSpace ι →ₗ[ℂ] QubitSpace ι) :
    IsDiagCliffordProduct C =
      (C ∈ Submonoid.closure
        ((Set.range (physS (ι := ι))) ∪ {U | ∃ j j' : ι, j ≠ j' ∧ U = physCZ j j'})) := by rfl

/-- General diagonal Clifford operators on `QubitSpace ι`: products of global phases, single-qubit
`S` and `Z` gates, and two-qubit `CZ` gates on distinct qubits (`\label{thm:exp-NS}`(ii)). -/
def IsDiagCliffordOp {ι : Type*} (C : QubitSpace ι →ₗ[ℂ] QubitSpace ι) : Prop :=
  C ∈ Submonoid.closure
    ((Set.range (globalPhaseOp (ι := ι))) ∪ (Set.range (physS (ι := ι))) ∪
      (Set.range (physZ (ι := ι))) ∪ {U | ∃ j j' : ι, j ≠ j' ∧ U = physCZ j j'})

theorem isDiagCliffordOp_def {ι : Type*}
    (C : QubitSpace ι →ₗ[ℂ] QubitSpace ι) :
    IsDiagCliffordOp C =
      (C ∈ Submonoid.closure
        ((Set.range (globalPhaseOp (ι := ι))) ∪ (Set.range (physS (ι := ι))) ∪
          (Set.range (physZ (ι := ι))) ∪ {U | ∃ j j' : ι, j ≠ j' ∧ U = physCZ j j'})) := by rfl

/-- Single-qubit (non-entangling, `CZ`-free) diagonal Clifford operators on `QubitSpace ι`,
generated by global phases and single-qubit `S` and `Z` gates (`\label{prop:exp-nonnative47}`). -/
def IsSingleQubitDiagCliffordOp {ι : Type*}
    (C : QubitSpace ι →ₗ[ℂ] QubitSpace ι) : Prop :=
  C ∈ Submonoid.closure
    ((Set.range (globalPhaseOp (ι := ι))) ∪ (Set.range (physS (ι := ι))) ∪
      (Set.range (physZ (ι := ι))))

theorem isSingleQubitDiagCliffordOp_def {ι : Type*}
    (C : QubitSpace ι →ₗ[ℂ] QubitSpace ι) :
    IsSingleQubitDiagCliffordOp C =
      (C ∈ Submonoid.closure
        ((Set.range (globalPhaseOp (ι := ι))) ∪ (Set.range (physS (ι := ι))) ∪
          (Set.range (physZ (ι := ι))))) := by rfl

/-- Target three-qubit CCZ eigenvalue `(-1)^{x₁ x₂ x₃} ∈ {1, -1} ⊂ ℂ`. -/
def cczPhaseSign (x : Fin 3 → ZMod 2) : ℂ :=
  if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then -1 else 1

theorem cczPhaseSign_def (x : Fin 3 → ZMod 2) :
    cczPhaseSign x = if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then -1 else 1 := by rfl

@[simp]
theorem cczPhaseSign_apply (x : Fin 3 → ZMod 2) :
    cczPhaseSign x = if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then -1 else 1 := by rfl

/-- Integer indicator `x₁ x₂ x₃ ∈ {0, 1} ⊂ ℤ` of the all-ones logical input `(1, 1, 1)`. -/
def cczCubicBit (x : Fin 3 → ZMod 2) : ℤ :=
  if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then 1 else 0

theorem cczCubicBit_def (x : Fin 3 → ZMod 2) :
    cczCubicBit x = if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then 1 else 0 := by rfl

@[simp]
theorem cczCubicBit_apply (x : Fin 3 → ZMod 2) :
    cczCubicBit x = if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then 1 else 0 := by rfl

/-- A physical linear operator `U` on `QubitSpace ι` *realizes logical CCZ* on `G = [K; S]` if
`U |x_L⟩ = (-1)^{x₁ x₂ x₃} |x_L⟩` for all eight logical inputs `x ∈ 𝔽₂³`. -/
def RealizesLogicalCCZ {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2))
    (U : QubitSpace ι →ₗ[ℂ] QubitSpace ι) : Prop :=
  ∀ x : Fin 3 → ZMod 2, U (cosetLogicalKet K S x) = cczPhaseSign x • cosetLogicalKet K S x

theorem realizesLogicalCCZ_def {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2))
    (U : QubitSpace ι →ₗ[ℂ] QubitSpace ι) :
    RealizesLogicalCCZ K S U =
      (∀ x : Fin 3 → ZMod 2,
        U (cosetLogicalKet K S x) = cczPhaseSign x • cosetLogicalKet K S x) := by rfl

@[simp]
theorem realizesLogicalCCZ_iff {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    {U : QubitSpace ι →ₗ[ℂ] QubitSpace ι} :
    RealizesLogicalCCZ K S U ↔
      ∀ x : Fin 3 → ZMod 2,
        U (cosetLogicalKet K S x) = cczPhaseSign x • cosetLogicalKet K S x := by rfl

/-- Predicate that `Γ : ι → ℤ` is a sign vector in `{+1, -1}^ι` (`+1` for `T`, `-1` for
`T^\dagger`). -/
def IsSignVec {ι : Type*} (Γ : ι → ℤ) : Prop :=
  ∀ j : ι, Γ j = 1 ∨ Γ j = -1

theorem isSignVec_def {ι : Type*} (Γ : ι → ℤ) :
    IsSignVec Γ = (∀ j : ι, Γ j = 1 ∨ Γ j = -1) := by rfl

@[simp]
theorem isSignVec_iff {ι : Type*} {Γ : ι → ℤ} :
    IsSignVec Γ ↔ ∀ j : ι, Γ j = 1 ∨ Γ j = -1 := by rfl

/-- *Signed weight* `sw_Γ(v) = ∑_j Γ_j v_j ∈ ℤ` of a binary word `v : ι → ZMod 2` (`v_j ∈ {0, 1}`)
with respect to `Γ : ι → ℤ` (`\label{eq:exp-sw}`). -/
def signedWeight {ι : Type*} [Fintype ι] (Γ : ι → ℤ) (v : ι → ZMod 2) : ℤ :=
  ∑ j : ι, if v j = 0 then 0 else Γ j

theorem signedWeight_def {ι : Type*} [Fintype ι] (Γ : ι → ℤ) (v : ι → ZMod 2) :
    signedWeight Γ v = ∑ j : ι, if v j = 0 then 0 else Γ j := by rfl

@[simp]
theorem signedWeight_zero {ι : Type*} [Fintype ι] (Γ : ι → ℤ) :
    signedWeight Γ 0 = 0 := by
  simp [signedWeight_def]

/-- Physical single-qubit `T/T^\dagger` operator specified by `Γ : ι → ℤ`, multiplying `|v⟩` by
`ω^{sw_Γ(v)}`. -/
noncomputable def transversalTPattern {ι : Type*} [Fintype ι] (Γ : ι → ℤ) :
    QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  diagQubitOp fun v ↦ omega8 ^ signedWeight Γ v

theorem transversalTPattern_def {ι : Type*} [Fintype ι] (Γ : ι → ℤ) :
    transversalTPattern Γ = diagQubitOp fun v ↦ omega8 ^ signedWeight Γ v := by rfl

/-- Single-qubit transversal CCZ congruence condition `sw_Γ(x ᵥ* K + y ᵥ* S) ≡ 4 x₁ x₂ x₃ (mod 8)`
for all `x ∈ 𝔽₂³` and `y ∈ 𝔽₂^σ` (`\label{eq:exp-CI}`). -/
def IsSingleQubitTransversalCCZ {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (Γ : ι → ℤ) : Prop :=
  ∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
    signedWeight Γ (x ᵥ* K + y ᵥ* S) ≡ 4 * cczCubicBit x [ZMOD 8]

theorem isSingleQubitTransversalCCZ_def {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (Γ : ι → ℤ) :
    IsSingleQubitTransversalCCZ K S Γ =
      (∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
        signedWeight Γ (x ᵥ* K + y ᵥ* S) ≡ 4 * cczCubicBit x [ZMOD 8]) := by rfl

@[simp]
theorem isSingleQubitTransversalCCZ_iff {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} {Γ : ι → ℤ} :
    IsSingleQubitTransversalCCZ K S Γ ↔
      ∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
        signedWeight Γ (x ᵥ* K + y ᵥ* S) ≡ 4 * cczCubicBit x [ZMOD 8] := by rfl

/-- `G = [K; S]` *admits a `T/T^\dagger` implementation of CCZ* if there exists a sign vector
`Γ ∈ {±1}^ι` satisfying `IsSingleQubitTransversalCCZ K S Γ` (`\label{def:exp-CI}`). -/
def AdmitsTTdagCCZ {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) : Prop :=
  ∃ Γ : ι → ℤ, IsSignVec Γ ∧ IsSingleQubitTransversalCCZ K S Γ

theorem admitsTTdagCCZ_def {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    AdmitsTTdagCCZ K S = (∃ Γ : ι → ℤ, IsSignVec Γ ∧ IsSingleQubitTransversalCCZ K S Γ) := by rfl

@[simp]
theorem admitsTTdagCCZ_iff {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} :
    AdmitsTTdagCCZ K S ↔ ∃ Γ : ι → ℤ, IsSignVec Γ ∧ IsSingleQubitTransversalCCZ K S Γ := by rfl

/-! ### 4. Subspace-complement family, `FG48`, and the 48-qubit code `Q_48` -/

/-- The *subspace-complement* projective point set `PG(s - 1, 2) \ (P \ {0}) = (𝔽₂^s \ {0}) \ P`
attached to a linear subspace `P ≤ 𝔽₂^s` (`\label{def:exp-flatcomplement}`). -/
def subspaceComplementPts {s : ℕ} (P : Submodule (ZMod 2) (Fin s → ZMod 2)) :
    Set (Fin s → ZMod 2) :=
  {v : Fin s → ZMod 2 | v ≠ 0} \ (P : Set (Fin s → ZMod 2))

theorem subspaceComplementPts_def {s : ℕ} (P : Submodule (ZMod 2) (Fin s → ZMod 2)) :
    subspaceComplementPts P = {v : Fin s → ZMod 2 | v ≠ 0} \ (P : Set (Fin s → ZMod 2)) := by rfl

@[simp]
theorem mem_subspaceComplementPts_iff {s : ℕ} {P : Submodule (ZMod 2) (Fin s → ZMod 2)}
    {v : Fin s → ZMod 2} :
    v ∈ subspaceComplementPts P ↔ v ∉ P := by
  rw [subspaceComplementPts_def, Set.mem_sdiff, Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨fun h0 ↦ hv (h0 ▸ P.zero_mem), hv⟩⟩

/-- Block coordinates `(w, u) ∈ (𝔽₂^q \ {0}) × 𝔽₂^p` indexing the `(2^q - 1) · 2^p` columns of the
subspace-complement block matrix (`\label{cor:exp-blockform}`). -/
abbrev FGBlockCoord (p q : ℕ) : Type :=
  NonzeroBitVec q × (Fin p → ZMod 2)

/-- The canonical `(p + q) × ((2^q - 1) 2^p)` block generator matrix of the subspace-complement
code `PG(p + q - 1, 2) \ PG(p - 1, 2)`, whose top `p` rows list `u ∈ 𝔽₂^p` and whose bottom `q`
rows list the nonzero coset label `w ∈ 𝔽₂^q \ {0}` (`\label{cor:exp-blockform}`). -/
def subspaceComplementBlockMatrix (p q : ℕ) :
    Matrix (Fin (p + q)) (FGBlockCoord p q) (ZMod 2) :=
  Matrix.of fun r c ↦
    if h : r.val < p then c.2 ⟨r.val, h⟩
    else c.1.1 ⟨r.val - p, by omega⟩

theorem subspaceComplementBlockMatrix_def (p q : ℕ) :
    subspaceComplementBlockMatrix p q =
      Matrix.of fun r c ↦
        if h : r.val < p then c.2 ⟨r.val, h⟩
        else c.1.1 ⟨r.val - p, by omega⟩ := by rfl

@[simp]
theorem subspaceComplementBlockMatrix_apply_top {p q : ℕ} (i : Fin p) (c : FGBlockCoord p q) :
    subspaceComplementBlockMatrix p q (Fin.castAdd q i) c = c.2 i := by
  simp [subspaceComplementBlockMatrix_def, i.isLt]

@[simp]
theorem subspaceComplementBlockMatrix_apply_bot {p q : ℕ} (l : Fin q) (c : FGBlockCoord p q) :
    subspaceComplementBlockMatrix p q (Fin.natAdd p l) c = c.1.1 l := by
  simp [subspaceComplementBlockMatrix_def]

/-- Explicit `6 × 48` block generator matrix `S_{FG48}` of the solid-complement code **FG48**
(`(p, q) = (4, 2)`, `\label{eq:exp-blockform}`). -/
def fg48Matrix : Matrix (Fin 6) (FGBlockCoord 4 2) (ZMod 2) :=
  subspaceComplementBlockMatrix 4 2

theorem fg48Matrix_def : fg48Matrix = subspaceComplementBlockMatrix 4 2 := by rfl

/-- The `[48, 6, 24]` projective `8`-divisible classical code **FG48**. -/
def fg48Code : LinearCode (ZMod 2) (FGBlockCoord 4 2) :=
  fg48Matrix.generatedBy

theorem fg48Code_def : fg48Code = fg48Matrix.generatedBy := by rfl

/-- Quadratic logical label map `κ : FGBlockCoord 4 2 → (Fin 3 → ZMod 2)` of `Q_{48}` on the three
nonzero cosets `(1, 0)`, `(0, 1)`, and `(1, 1)` (`\label{tab:exp-labelmap}`). -/
def q48LabelMap (c : FGBlockCoord 4 2) : Fin 3 → ZMod 2 :=
  let u := c.2
  let w := c.1.1
  if w 0 = 1 ∧ w 1 = 0 then
    ![u 0 + u 2,
      1 + u 0 + u 1 + u 2 + u 3,
      1 + u 0 + u 0 * u 1 + u 0 * u 3 + u 2 * u 3]
  else if w 0 = 0 ∧ w 1 = 1 then
    ![1 + u 2,
      1 + u 0 + u 2 + u 0 * u 2 + u 0 * u 3,
      u 0 + u 0 * u 1 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3]
  else
    ![u 3,
      u 2 + u 3 + u 0 * u 2 + u 0 * u 3,
      u 0 + u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3]

theorem q48LabelMap_def (c : FGBlockCoord 4 2) :
    q48LabelMap c =
      (let u := c.2
      let w := c.1.1
      if w 0 = 1 ∧ w 1 = 0 then
        ![u 0 + u 2,
          1 + u 0 + u 1 + u 2 + u 3,
          1 + u 0 + u 0 * u 1 + u 0 * u 3 + u 2 * u 3]
      else if w 0 = 0 ∧ w 1 = 1 then
        ![1 + u 2,
          1 + u 0 + u 2 + u 0 * u 2 + u 0 * u 3,
          u 0 + u 0 * u 1 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3]
      else
        ![u 3,
          u 2 + u 3 + u 0 * u 2 + u 0 * u 3,
          u 0 + u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3]) := by rfl

/-- The `3 × 48` logical generator matrix `K` of `Q_{48}` (`\label{tab:exp-labelmap}`). -/
def q48LogicalMatrix : Matrix (Fin 3) (FGBlockCoord 4 2) (ZMod 2) :=
  Matrix.of fun i c ↦ q48LabelMap c i

theorem q48LogicalMatrix_def :
    q48LogicalMatrix = Matrix.of fun i c ↦ q48LabelMap c i := by rfl

@[simp]
theorem q48LogicalMatrix_apply (i : Fin 3) (c : FGBlockCoord 4 2) :
    q48LogicalMatrix i c = q48LabelMap c i := by rfl

/-- The `[[48, 3, 3]]` CSS quantum code `Q_{48}` with single-qubit transversal logical CCZ. -/
def q48CSSCode : NestedCSSCode (ZMod 2) (FGBlockCoord 4 2) :=
  NestedCSSCode.ofStacked q48LogicalMatrix fg48Matrix

theorem q48CSSCode_def : q48CSSCode = NestedCSSCode.ofStacked q48LogicalMatrix fg48Matrix := by rfl

/-- First quadratic block polynomial `Q₁(u)` in the closed-form flip pattern of `Q_{48}`
(`\label{eq:exp-tpattern}`). -/
def q48PolyQ1 (u : Fin 4 → ZMod 2) : ZMod 2 :=
  u 0 + u 1 + u 2 + u 0 * u 2 + u 1 * u 2 + u 1 * u 3

theorem q48PolyQ1_def (u : Fin 4 → ZMod 2) :
    q48PolyQ1 u = u 0 + u 1 + u 2 + u 0 * u 2 + u 1 * u 2 + u 1 * u 3 := by rfl

/-- Second quadratic block polynomial `Q₂(u)` in the closed-form flip pattern of `Q_{48}`
(`\label{eq:exp-tpattern}`). -/
def q48PolyQ2 (u : Fin 4 → ZMod 2) : ZMod 2 :=
  u 2 + u 3 + u 0 * u 1 + u 0 * u 3 + u 2 * u 3

theorem q48PolyQ2_def (u : Fin 4 → ZMod 2) :
    q48PolyQ2 u = u 2 + u 3 + u 0 * u 1 + u 0 * u 3 + u 2 * u 3 := by rfl

/-- Cubic flip-pattern polynomial `γ(u, w) = u₃ + w₁ Q₁(u) + w₂ Q₂(u)` of `Q_{48}`
(`\label{eq:exp-tpattern}`). -/
def q48FlipPoly (u : Fin 4 → ZMod 2) (w : Fin 2 → ZMod 2) : ZMod 2 :=
  u 2 + w 0 * q48PolyQ1 u + w 1 * q48PolyQ2 u

theorem q48FlipPoly_def (u : Fin 4 → ZMod 2) (w : Fin 2 → ZMod 2) :
    q48FlipPoly u w = u 2 + w 0 * q48PolyQ1 u + w 1 * q48PolyQ2 u := by rfl

/-- Evaluated binary flip vector `γ ∈ 𝔽₂^{48}` of `Q_{48}` (`0` for `T`, `1` for `T^\dagger`). -/
def q48FlipVec (c : FGBlockCoord 4 2) : ZMod 2 :=
  q48FlipPoly c.2 c.1.1

theorem q48FlipVec_def (c : FGBlockCoord 4 2) : q48FlipVec c = q48FlipPoly c.2 c.1.1 := by rfl

@[simp]
theorem q48FlipVec_apply (c : FGBlockCoord 4 2) : q48FlipVec c = q48FlipPoly c.2 c.1.1 := by rfl

/-- Sign vector `Γ_j = (-1)^{γ_j} ∈ {+1, -1}^{48}` specifying the `26 T + 22 T^\dagger` transversal
CCZ gate of `Q_{48}` (`\label{prop:exp-q48-tpattern}`). -/
def q48SignVec (c : FGBlockCoord 4 2) : ℤ :=
  if q48FlipVec c = 0 then 1 else -1

theorem q48SignVec_def (c : FGBlockCoord 4 2) :
    q48SignVec c = if q48FlipVec c = 0 then 1 else -1 := by rfl

@[simp]
theorem q48SignVec_apply (c : FGBlockCoord 4 2) :
    q48SignVec c = if q48FlipVec c = 0 then 1 else -1 := by rfl

end Papers.arxiv_2610_09341
