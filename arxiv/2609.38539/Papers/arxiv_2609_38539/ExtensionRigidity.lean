module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Tian,
"UCP Extension in Dimension Three", arXiv:2609.38539v1,
https://arxiv.org/abs/2609.38539. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2609_38539.StinespringBlockCommutation

/-!
# Scalar-Matrix Multiplicative-Domain Rigidity (Lemma 2.3)

This module completes the proof of Lemma 2.3 of James Tian,
*UCP Extension in Dimension Three* (`arXiv:2609.38539v1`, Section 2): for any UCP extension
$\Psi : M_{3r}(A) \to M_{3r}(B)$ of $\widehat{\phi} : R(S) \to M_{3r}(B)$, the entire scalar
matrix algebra $M_{3r}(\mathbb{C}) \otimes 1_A$ lies in the multiplicative domain of $\Psi$ and
$\Psi(z \otimes 1_A) = z \otimes 1_B$ for every $z \in M_{3r}(\mathbb{C})$. All declarations
live inside `namespace Papers.arxiv_2609_38539`.

## Main declarations

- `scalarStarAlgHom_mem_cstarMultiplicativeDomain_of_extends_reducedMap`: proves
  $M_{3r}(\mathbb{C}) \otimes 1_A \subset \mathrm{MD}(\Psi)$ for any UCP extension $\Psi$ of
  $\widehat{\phi}$.
- `eq_scalarStarAlgHom_of_extends_reducedMap`: proves $\Psi(z \otimes 1_A) = z \otimes 1_B$ for
  every $z \in M_{3r}(\mathbb{C})$.

## Source correspondence

Cites `ucp.tex` (`arXiv:2609.38539v1`):
- Lemma 2.3: `scalarStarAlgHom_mem_cstarMultiplicativeDomain_of_extends_reducedMap`,
  `eq_scalarStarAlgHom_of_extends_reducedMap`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38539

open CStarAlgebra CStarMatrix OperatorSubsystem
open scoped CStarAlgebra ComplexOrder Matrix

/-! ### Scalar-matrix multiplicative-domain rigidity -/

section ScalarRigidity

private lemma singleBlock_mem_md_and_map {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B} (hφ1 : φ 1 = 1)
    {Ψ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B}
    (hΨ : Ψ ∈ ucpExtensionSet (reducedSystem S) (reducedMap S φ))
    (i j : Fin 3) (a : CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) ℂ) :
    let r := reductionRank S
    blockThreeEquiv r A (singleBlock i j (scalarStarAlgHom (Fin r) A a)) ∈
        Ψ.cstarMultiplicativeDomain hΨ.1 ∧
      Ψ (blockThreeEquiv r A (singleBlock i j (scalarStarAlgHom (Fin r) A a))) =
        blockThreeEquiv r B (singleBlock i j (scalarStarAlgHom (Fin r) B a)) := by
  intro r
  have : NeZero r := ⟨by have := one_le_reductionRank S; omega⟩
  let eA := blockThreeEquiv r A
  let eB := blockThreeEquiv r B
  let MD := Ψ.cstarMultiplicativeDomain hΨ.1
  have hP (k : Fin 3) :
      Ψ (reducedBlockProj S k) = reducedBlockProjOf r B k ∧ reducedBlockProj S k ∈ MD :=
    blockProj_map_and_mem_md S hφ1 hΨ k
  -- Step 2a: V₀₁, V₀₂, V₁₂ ∈ MD and Ψ(V_{ij}) = V_{ij}
  let V01A : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A := eA (singleBlock 0 1 1)
  let V02A : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A := eA (singleBlock 0 2 1)
  let V12A : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A :=
    eA (singleBlock 1 2 (scalarStarAlgHom (Fin r) A (cyclicShift r)))
  let V01B : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) B := eB (singleBlock 0 1 1)
  let V02B : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) B := eB (singleBlock 0 2 1)
  let V12B : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) B :=
    eB (singleBlock 1 2 (scalarStarAlgHom (Fin r) B (cyclicShift r)))
  have hP_def (k : Fin 3) : reducedBlockProj S k = eA (singleBlock k k 1) :=
    reducedBlockProj_eq_reducedBlockProjOf S k
  have hQ_def (k : Fin 3) : reducedBlockProjOf r B k = eB (singleBlock k k 1) := rfl
  have hK_eq : Ψ (reducedBlock S) = reducedBlockMap S φ :=
    hΨ.2 ⟨reducedBlock S, reducedBlock_mem_reducedSystem S⟩
  have hV01_eq : V01A = reducedBlockProj S 0 * reducedBlock S * reducedBlockProj S 1 := by
    rw [hP_def 0, hP_def 1, reducedBlock_def S]; dsimp [V01A]
    rw [← map_mul, ← map_mul]
    refine congrArg eA ?_
    rw [singleBlock_compress]; ext p q; simp [reducedBlockRaw_apply]
  have hV02_eq : V02A = reducedBlockProj S 0 * reducedBlock S * reducedBlockProj S 2 := by
    rw [hP_def 0, hP_def 2, reducedBlock_def S]; dsimp [V02A]
    rw [← map_mul, ← map_mul]
    refine congrArg eA ?_
    rw [singleBlock_compress]; ext p q; simp [r, reducedBlockRaw_apply]
  have hV12_eq : V12A = reducedBlockProj S 1 * reducedBlock S * reducedBlockProj S 2 := by
    rw [hP_def 1, hP_def 2, reducedBlock_def S]; dsimp [V12A]
    rw [← map_mul, ← map_mul]
    refine congrArg eA ?_
    rw [singleBlock_compress]; ext p q; simp [r, reducedBlockRaw_apply]
  have hΨV01 : Ψ V01A = V01B := by
    rw [hV01_eq, Ψ.map_mul_of_mem_cstarMultiplicativeDomain_right hΨ.1 (hP 1).2,
      Ψ.map_mul_of_mem_cstarMultiplicativeDomain_left hΨ.1 (hP 0).2,
      (hP 0).1, (hP 1).1, hK_eq, hQ_def 0, hQ_def 1,
      ← eB.apply_symm_apply (reducedBlockMap S φ)]
    dsimp [V01B]; rw [← map_mul, ← map_mul]
    refine congrArg eB ?_
    rw [singleBlock_compress, blockThreeEquiv_symm_reducedBlockMap S hφ1]; rfl
  have hΨV02 : Ψ V02A = V02B := by
    rw [hV02_eq, Ψ.map_mul_of_mem_cstarMultiplicativeDomain_right hΨ.1 (hP 2).2,
      Ψ.map_mul_of_mem_cstarMultiplicativeDomain_left hΨ.1 (hP 0).2,
      (hP 0).1, (hP 2).1, hK_eq, hQ_def 0, hQ_def 2,
      ← eB.apply_symm_apply (reducedBlockMap S φ)]
    dsimp [V02B]; rw [← map_mul, ← map_mul]
    refine congrArg eB ?_
    rw [singleBlock_compress, blockThreeEquiv_symm_reducedBlockMap S hφ1]; rfl
  have hΨV12 : Ψ V12A = V12B := by
    rw [hV12_eq, Ψ.map_mul_of_mem_cstarMultiplicativeDomain_right hΨ.1 (hP 2).2,
      Ψ.map_mul_of_mem_cstarMultiplicativeDomain_left hΨ.1 (hP 1).2,
      (hP 1).1, (hP 2).1, hK_eq, hQ_def 1, hQ_def 2,
      ← eB.apply_symm_apply (reducedBlockMap S φ)]
    dsimp [V12B]; rw [← map_mul, ← map_mul]
    refine congrArg eB ?_
    rw [singleBlock_compress, blockThreeEquiv_symm_reducedBlockMap S hφ1]; rfl
  have hV01_md : V01A ∈ MD := by
    rw [CompletelyPositiveMap.mem_cstarMultiplicativeDomain_iff]
    refine ⟨?_, ?_⟩
    · have h1 : star V01A * V01A = reducedBlockProj S 1 := by
        rw [hP_def 1]; dsimp [V01A]
        rw [← map_star, ← map_mul, singleBlock_star_mul_same, star_one, mul_one]
      have h2 : star V01B * V01B = reducedBlockProjOf r B 1 := by
        rw [hQ_def 1]; dsimp [V01B]
        rw [← map_star, ← map_mul, singleBlock_star_mul_same, star_one, mul_one]
      rw [h1, (hP 1).1, hΨV01, h2]
    · have h1 : V01A * star V01A = reducedBlockProj S 0 := by
        rw [hP_def 0]; dsimp [V01A]
        rw [← map_star, ← map_mul, singleBlock_mul_star_same, star_one, mul_one]
      have h2 : V01B * star V01B = reducedBlockProjOf r B 0 := by
        rw [hQ_def 0]; dsimp [V01B]
        rw [← map_star, ← map_mul, singleBlock_mul_star_same, star_one, mul_one]
      rw [h1, (hP 0).1, hΨV01, h2]
  have hV02_md : V02A ∈ MD := by
    rw [CompletelyPositiveMap.mem_cstarMultiplicativeDomain_iff]
    refine ⟨?_, ?_⟩
    · have h1 : star V02A * V02A = reducedBlockProj S 2 := by
        rw [hP_def 2]; dsimp [V02A]
        rw [← map_star, ← map_mul, singleBlock_star_mul_same, star_one, mul_one]
      have h2 : star V02B * V02B = reducedBlockProjOf r B 2 := by
        rw [hQ_def 2]; dsimp [V02B]
        rw [← map_star, ← map_mul, singleBlock_star_mul_same, star_one, mul_one]
      rw [h1, (hP 2).1, hΨV02, h2]
    · have h1 : V02A * star V02A = reducedBlockProj S 0 := by
        rw [hP_def 0]; dsimp [V02A]
        rw [← map_star, ← map_mul, singleBlock_mul_star_same, star_one, mul_one]
      have h2 : V02B * star V02B = reducedBlockProjOf r B 0 := by
        rw [hQ_def 0]; dsimp [V02B]
        rw [← map_star, ← map_mul, singleBlock_mul_star_same, star_one, mul_one]
      rw [h1, (hP 0).1, hΨV02, h2]
  have hV12_md : V12A ∈ MD := by
    rw [CompletelyPositiveMap.mem_cstarMultiplicativeDomain_iff]
    refine ⟨?_, ?_⟩
    · have h1 : star V12A * V12A = reducedBlockProj S 2 := by
        rw [hP_def 2]; dsimp [V12A]
        rw [← map_star, ← map_mul, singleBlock_star_mul_same,
          ← map_star, ← map_mul, star_cyclicShift_mul_self, map_one]
      have h2 : star V12B * V12B = reducedBlockProjOf r B 2 := by
        rw [hQ_def 2]; dsimp [V12B]
        rw [← map_star, ← map_mul, singleBlock_star_mul_same,
          ← map_star, ← map_mul, star_cyclicShift_mul_self, map_one]
      rw [h1, (hP 2).1, hΨV12, h2]
    · have h1 : V12A * star V12A = reducedBlockProj S 1 := by
        rw [hP_def 1]; dsimp [V12A]
        rw [← map_star, ← map_mul, singleBlock_mul_star_same,
          ← map_star, ← map_mul, cyclicShift_mul_star_self, map_one]
      have h2 : V12B * star V12B = reducedBlockProjOf r B 1 := by
        rw [hQ_def 1]; dsimp [V12B]
        rw [← map_star, ← map_mul, singleBlock_mul_star_same,
          ← map_star, ← map_mul, cyclicShift_mul_star_self, map_one]
      rw [h1, (hP 1).1, hΨV12, h2]
  -- All 3×3 block units E_{kl} ⊗ I_r ∈ MD and fixed by Ψ
  have hunit_row0 (k : Fin 3) :
      eA (singleBlock 0 k 1) ∈ MD ∧ Ψ (eA (singleBlock 0 k 1)) = eB (singleBlock 0 k 1) := by
    fin_cases k
    · exact ⟨(hP 0).2, (hP 0).1⟩
    · exact ⟨hV01_md, hΨV01⟩
    · exact ⟨hV02_md, hΨV02⟩
  have hunit_col0 (k : Fin 3) :
      eA (singleBlock k 0 1) ∈ MD ∧ Ψ (eA (singleBlock k 0 1)) = eB (singleBlock k 0 1) := by
    have hstarA : star (eA (singleBlock 0 k 1)) = eA (singleBlock k 0 1) := by
      rw [← map_star, star_singleBlock, star_one]
    have hstarB : star (eB (singleBlock 0 k 1)) = eB (singleBlock k 0 1) := by
      rw [← map_star, star_singleBlock, star_one]
    rw [← hstarA, ← hstarB, Ψ.cstar_map_star]
    exact ⟨MD.star_mem' (hunit_row0 k).1, congrArg star (hunit_row0 k).2⟩
  -- Step 2b: Q₁ and V₀₁ V₁₂ V₀₂* belong to MD, hence all E₀₀ ⊗ a ∈ MD
  let Q1A : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A :=
    eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A (cornerProj r)))
  let Q1B : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) B :=
    eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B (cornerProj r)))
  have hQ1_eq : Q1A = reducedBlockProj S 0 * reducedBlock S * reducedBlockProj S 0 := by
    rw [hP_def 0, reducedBlock_def S]; dsimp [Q1A]
    rw [← map_mul, ← map_mul]
    refine congrArg eA ?_
    rw [singleBlock_compress]; ext p q; simp [r, reducedBlockRaw_apply]
  have hΨQ1 : Ψ Q1A = Q1B := by
    rw [hQ1_eq, Ψ.map_mul_of_mem_cstarMultiplicativeDomain_right hΨ.1 (hP 0).2,
      Ψ.map_mul_of_mem_cstarMultiplicativeDomain_left hΨ.1 (hP 0).2,
      (hP 0).1, hK_eq, hQ_def 0, ← eB.apply_symm_apply (reducedBlockMap S φ)]
    dsimp [Q1B]; rw [← map_mul, ← map_mul]
    refine congrArg eB ?_
    rw [singleBlock_compress, blockThreeEquiv_symm_reducedBlockMap S hφ1]; rfl
  have hQ1_md : Q1A ∈ MD := by
    refine Ψ.mem_cstarMultiplicativeDomain_of_isStarProjection hΨ.1 ?_ ?_
    · refine IsStarProjection.map ?_ eA.toStarAlgHom
      change IsStarProjection (singleBlock 0 0 (scalarStarAlgHom (Fin r) A (cornerProj r)))
      have hcp := (isStarProjection_cornerProj r).map (scalarStarAlgHom (Fin r) A)
      exact ⟨by rw [IsIdempotentElem, singleBlock_mul]; simp [hcp.isIdempotentElem.eq],
        by rw [IsSelfAdjoint, star_singleBlock, hcp.isSelfAdjoint.star_eq]⟩
    · rw [hΨQ1]
      refine IsStarProjection.map ?_ eB.toStarAlgHom
      change IsStarProjection (singleBlock 0 0 (scalarStarAlgHom (Fin r) B (cornerProj r)))
      have hcp := (isStarProjection_cornerProj r).map (scalarStarAlgHom (Fin r) B)
      exact ⟨by rw [IsIdempotentElem, singleBlock_mul]; simp [hcp.isIdempotentElem.eq],
        by rw [IsSelfAdjoint, star_singleBlock, hcp.isSelfAdjoint.star_eq]⟩
  let W1A : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A :=
    eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A (cyclicShift r)))
  let W1B : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) B :=
    eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B (cyclicShift r)))
  have hW1_eq : W1A = V01A * V12A * star V02A := by
    dsimp [W1A, V01A, V12A, V02A]
    rw [← map_star, ← map_mul, ← map_mul]
    refine congrArg eA ?_
    rw [star_singleBlock, star_one]; simp [singleBlock_mul]
  have hW1B_eq : W1B = V01B * V12B * star V02B := by
    dsimp [W1B, V01B, V12B, V02B]
    rw [← map_star, ← map_mul, ← map_mul]
    refine congrArg eB ?_
    rw [star_singleBlock, star_one]; simp [singleBlock_mul]
  have hW1_md : W1A ∈ MD := by
    rw [hW1_eq]
    exact MD.mul_mem (MD.mul_mem hV01_md hV12_md) (MD.star_mem' hV02_md)
  have hΨW1 : Ψ W1A = W1B := by
    rw [hW1_eq, Ψ.map_mul_of_mem_cstarMultiplicativeDomain_right hΨ.1 (MD.star_mem' hV02_md),
      Ψ.map_mul_of_mem_cstarMultiplicativeDomain_right hΨ.1 hV12_md,
      Ψ.cstar_map_star, hΨV01, hΨV12, hΨV02, hW1B_eq]
  -- Subalgebra of M_r(ℂ) whose (0,0)-block lift lies in MD and is fixed by Ψ
  let P00 (x : CStarMatrix (Fin r) (Fin r) ℂ) : Prop :=
    eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A x)) ∈ MD ∧
      Ψ (eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A x))) =
        eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B x))
  let R00 : StarSubalgebra ℂ (CStarMatrix (Fin r) (Fin r) ℂ) :=
    { carrier := { x | P00 x }
      mul_mem' := fun {x y} (hx : P00 x) (hy : P00 y) ↦ by
        change P00 (x * y); dsimp [P00]
        have hmulA : eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A (x * y))) =
            eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A x)) *
              eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A y)) := by
          rw [← map_mul, singleBlock_mul]; simp
        have hmulB : eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B (x * y))) =
            eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B x)) *
              eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B y)) := by
          rw [← map_mul, singleBlock_mul]; simp
        rw [hmulA, hmulB,
          Ψ.map_mul_of_mem_cstarMultiplicativeDomain_left hΨ.1 hx.1, hx.2, hy.2]
        exact ⟨MD.mul_mem hx.1 hy.1, rfl⟩
      one_mem' := by
        change P00 1; dsimp [P00]
        simpa [map_one] using ⟨(hP 0).2, (hP 0).1⟩
      add_mem' := fun {x y} (hx : P00 x) (hy : P00 y) ↦ by
        change P00 (x + y); dsimp [P00]
        have haddA : eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A (x + y))) =
            eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A x)) +
              eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A y)) := by
          rw [map_add, singleBlock_add, map_add]
        have haddB : eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B (x + y))) =
            eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B x)) +
              eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B y)) := by
          rw [map_add, singleBlock_add, map_add]
        rw [haddA, haddB, map_add, hx.2, hy.2]
        exact ⟨MD.add_mem hx.1 hy.1, rfl⟩
      zero_mem' := by
        change P00 0; dsimp [P00]
        simp [map_zero, singleBlock_zero]
      algebraMap_mem' := fun c ↦ by
        change P00 (algebraMap ℂ _ c); dsimp [P00]
        have halgA : eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A (algebraMap ℂ _ c))) =
            c • eA (singleBlock 0 0 1) := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, singleBlock_smul, map_smul]
        have halgB : eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B (algebraMap ℂ _ c))) =
            c • eB (singleBlock 0 0 1) := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, singleBlock_smul, map_smul]
        rw [halgA, halgB, map_smul, ← hP_def 0, ← hQ_def 0, (hP 0).1]
        exact ⟨MD.smul_mem (hP 0).2 c, rfl⟩
      star_mem' := fun {x} (hx : P00 x) ↦ by
        change P00 (star x); dsimp [P00]
        have hstarA : eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A (star x))) =
            star (eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A x))) := by
          rw [map_star, ← star_singleBlock, ← map_star]
        have hstarB : eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B (star x))) =
            star (eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B x))) := by
          rw [map_star, ← star_singleBlock, ← map_star]
        rw [hstarA, hstarB, Ψ.cstar_map_star, hx.2]
        exact ⟨MD.star_mem' hx.1, rfl⟩ }
  have hR00_top : R00 = ⊤ := by
    rw [eq_top_iff, ← adjoin_cornerProj_cyclicShift r]
    refine StarAlgebra.adjoin_le fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · exact ⟨hQ1_md, hΨQ1⟩
    · exact ⟨hW1_md, hΨW1⟩
  have ha00 : a ∈ R00 := hR00_top.symm ▸ trivial
  -- Conjugate E₀₀ ⊗ a to E_{ij} ⊗ a via E_{i0} ⊗ I_r and E_{0j} ⊗ I_r
  have hconjA : eA (singleBlock i j (scalarStarAlgHom (Fin r) A a)) =
      eA (singleBlock i 0 1) * eA (singleBlock 0 0 (scalarStarAlgHom (Fin r) A a)) *
        eA (singleBlock 0 j 1) := by
    rw [← map_mul, ← map_mul]; simp [singleBlock_mul]
  have hconjB : eB (singleBlock i j (scalarStarAlgHom (Fin r) B a)) =
      eB (singleBlock i 0 1) * eB (singleBlock 0 0 (scalarStarAlgHom (Fin r) B a)) *
        eB (singleBlock 0 j 1) := by
    rw [← map_mul, ← map_mul]; simp [singleBlock_mul]
  rw [hconjA, hconjB,
    Ψ.map_mul_of_mem_cstarMultiplicativeDomain_right hΨ.1 (hunit_row0 j).1,
    Ψ.map_mul_of_mem_cstarMultiplicativeDomain_left hΨ.1 (hunit_col0 i).1,
    (hunit_col0 i).2, ha00.2, (hunit_row0 j).2]
  exact ⟨MD.mul_mem (MD.mul_mem (hunit_col0 i).1 ha00.1) (hunit_row0 j).1, rfl⟩

private lemma blockThree_decomp {r : ℕ} (z : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) ℂ) :
    z = ∑ i : Fin 3, ∑ j : Fin 3,
      blockThreeEquiv r ℂ (singleBlock i j ((blockThreeEquiv r ℂ).symm z i j)) := by
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, singleBlock i j ((blockThreeEquiv r ℂ).symm z i j) =
      (blockThreeEquiv r ℂ).symm z := by
    ext i j k l
    simp only [CStarMatrix.sum_apply, singleBlock_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro j' _ hj'; simp [hj']
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
  have h := congrArg (blockThreeEquiv r ℂ) hsum
  rw [map_sum, (blockThreeEquiv r ℂ).apply_symm_apply] at h
  simpa [map_sum] using h.symm

private lemma scalarStarAlgHom_blockThree_decomp {r : ℕ} (A : Type*) [CStarAlgebra A]
    (z : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) ℂ) :
    scalarStarAlgHom (Fin (3 * r)) A z =
      ∑ i : Fin 3, ∑ j : Fin 3,
        blockThreeEquiv r A
          (singleBlock i j (scalarStarAlgHom (Fin r) A ((blockThreeEquiv r ℂ).symm z i j))) := by
  conv_lhs => rw [blockThree_decomp z]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hraw : (blockThreeEquiv r A).symm
      (scalarStarAlgHom (Fin (3 * r)) A
        (blockThreeEquiv r ℂ (singleBlock i j ((blockThreeEquiv r ℂ).symm z i j)))) =
      singleBlock i j (scalarStarAlgHom (Fin r) A ((blockThreeEquiv r ℂ).symm z i j)) := by
    ext a b p q
    simp only [blockThreeEquiv_symm_apply, scalarStarAlgHom_apply, blockThreeEquiv_apply,
      Equiv.symm_apply_apply, singleBlock_apply]
    split_ifs <;> simp
  have h := congrArg (blockThreeEquiv r A) hraw
  rwa [(blockThreeEquiv r A).apply_symm_apply] at h

/-- **Scalar-matrix multiplicative-domain rigidity** (Lemma 2.3, `ucp.tex:547-579`, first
conclusion): for any UCP extension `Ψ : M_{3r}(A) →CP M_{3r}(B)` of `reducedMap S φ`, the entire
scalar matrix algebra $M_{3r}(\mathbb{C}) \otimes 1_A$ is contained in the multiplicative domain of
`Ψ`. -/
theorem scalarStarAlgHom_mem_cstarMultiplicativeDomain_of_extends_reducedMap
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B} (hφ1 : φ 1 = 1)
    {Ψ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B}
    (hΨ : Ψ ∈ ucpExtensionSet (reducedSystem S) (reducedMap S φ))
    (z : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) ℂ) :
    scalarStarAlgHom (Fin (3 * (reductionRank S))) A z ∈
      Ψ.cstarMultiplicativeDomain hΨ.1 := by
  let r := reductionRank S
  change scalarStarAlgHom (Fin (3 * r)) A z ∈ Ψ.cstarMultiplicativeDomain hΨ.1
  rw [scalarStarAlgHom_blockThree_decomp A z]
  exact (Ψ.cstarMultiplicativeDomain hΨ.1).toSubmodule.sum_mem fun i _ ↦
    (Ψ.cstarMultiplicativeDomain hΨ.1).toSubmodule.sum_mem fun j _ ↦
      (singleBlock_mem_md_and_map S hφ1 hΨ i j ((blockThreeEquiv r ℂ).symm z i j)).1

/-- **Scalar-matrix multiplicative-domain rigidity** (Lemma 2.3, `ucp.tex:547-579`, second
conclusion): for any UCP extension `Ψ : M_{3r}(A) →CP M_{3r}(B)` of `reducedMap S φ`, `Ψ` acts as
the identity on scalar matrices: $\Psi(z \otimes 1_A) = z \otimes 1_B$ for every
$z \in M_{3r}(\mathbb{C})$. -/
theorem eq_scalarStarAlgHom_of_extends_reducedMap
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B} (hφ1 : φ 1 = 1)
    {Ψ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B}
    (hΨ : Ψ ∈ ucpExtensionSet (reducedSystem S) (reducedMap S φ))
    (z : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) ℂ) :
    Ψ (scalarStarAlgHom (Fin (3 * (reductionRank S))) A z) =
      scalarStarAlgHom (Fin (3 * (reductionRank S))) B z := by
  let r := reductionRank S
  change Ψ (scalarStarAlgHom (Fin (3 * r)) A z) = scalarStarAlgHom (Fin (3 * r)) B z
  rw [scalarStarAlgHom_blockThree_decomp A z, scalarStarAlgHom_blockThree_decomp B z, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦
    (singleBlock_mem_md_and_map S hφ1 hΨ i j ((blockThreeEquiv r ℂ).symm z i j)).2

end ScalarRigidity

end Papers.arxiv_2609_38539

end
