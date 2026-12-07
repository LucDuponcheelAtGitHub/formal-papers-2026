module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hoa Dinh, "Demailly's Conjecture in
   Quantum Language and Its Solution", arXiv:2609.05866 (v2), https://arxiv.org/abs/2609.05866.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05866.CoherentJets
public import Papers.arxiv_2609_05866.FrobeniusAmplification

import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Section 3 (Part 1): Apolar Coverage and Bosonic No-Dark-State Amplification

This module formalizes Section 3 (Part 1) and the apolar span characterization from Section 1
of Trung Hoa Dinh, *Fock-Space Geometry and Demailly's Conjecture* (`arXiv:2609.05866v2`), under
standard Lean axioms:

1. **Apolar orthogonal span and source coverage**:
   `fatPointIdeal_apolarOrthogonal_eq_range_jetPolySynthesis`, initial-degree bounds
   (`one_le_initialDegree_fatPointIdeal`, `le_initialDegree_fatPointIdeal`,
   `fatPointIdeal_deg_sub_one_eq_zero`), and the full-coverage identity `source_full_coverage`
   (`eq:sourcecoverage`).
2. **Lower-degree vanishing**: `eq_zero_of_deg_le_of_deg_eq_zero` and
   `le_initialDegree_fatPointIdeal_of_deg_eq_zero`.
3. **Bosonic no-dark-state amplification (`Theorem 3.1`)**:
   `amplified_fatPointIdeal_deg_eq_zero` and `thm_3_1_bosonic_amplification`.
-/

public section

namespace Papers.arxiv_2609_05866

open MvPolynomial

/-! ### 1. Apolar Orthogonal Span and Source Full-Coverage Identity -/

/-- The apolar orthogonal complement of `fatPointIdeal P m` in degree `d` equals the range of
`jetPolySynthesis`, i.e. `∑ i, L_{ψ_i}^{d - m_i + 1} S_{m_i - 1}`. -/
theorem fatPointIdeal_apolarOrthogonal_eq_range_jetPolySynthesis {n d : ℕ} {ι : Type*}
    [Fintype ι] {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    { q : homogeneousSubmodule (Fin (n + 1)) ℂ d |
        ∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d,
          f ∈ fatPointIdeal P m → fischerBilin (Fin (n + 1)) ℂ f q.1 = 0 } =
      (LinearMap.range (jetPolySynthesis n d m hdm ψ) :
        Set (homogeneousSubmodule (Fin (n + 1)) ℂ d)) := by
  rw [fatPointIdeal_apolarOrthogonal_eq_iSup_jet hψ hP hm,
    iSup_coherentJetSector_eq_map_range_jetPolySynthesis n d hm hdm ψ,
    ← Submodule.map_comp]
  have hcomp :
      (bosonicToPoly n d).toLinearMap.comp (polyToBosonic n d).toLinearMap = LinearMap.id := by
    ext1 x
    simp [← polyToBosonic_symm]
  rw [hcomp, Submodule.map_id]

/-- The one-particle linear form `L_ψ` is homogeneous of degree `1`. -/
theorem isHomogeneous_oneParticleLinearForm {n : ℕ} (ψ : OneParticleSpace n) :
    (oneParticleLinearForm ψ).IsHomogeneous 1 := by
  rw [oneParticleLinearForm_def]
  exact isHomogeneous_linearForm ψ.ofLp

/-- For `1 ≤ n`, a nonempty finite point set, and positive multiplicities `u`, the initial degree
of `fatPointIdeal P u` is at least `1`. -/
theorem one_le_initialDegree_fatPointIdeal {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Finite ι] [Nonempty ι]
    (P : ι → Projectivization K (Fin (n + 1) → K)) {u : ι → ℕ} (hu : ∀ i, 1 ≤ u i) :
    1 ≤ initialDegree (fatPointIdeal P u) :=
  initialDegree_pos_of_one_notMem
    (one_notMem_fatPointIdeal P ⟨Classical.arbitrary ι, hu _⟩)
    (exists_nonzero_homogeneous_mem_fatPointIdeal hn P u)

/-- Every multiplicity `u i` is bounded above by the initial degree of `fatPointIdeal P u`. -/
theorem le_initialDegree_fatPointIdeal {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Finite ι]
    (P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)) {u : ι → ℕ} (hu : ∀ i, 1 ≤ u i) :
    ∀ i, u i ≤ initialDegree (fatPointIdeal P u) := by
  intro i
  by_contra! hlt
  obtain ⟨f, hfI, hf0, hfhom⟩ :=
    exists_mem_initialDegree (exists_nonzero_homogeneous_mem_fatPointIdeal hn P u)
  have hf_sub : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (initialDegree (fatPointIdeal P u)) :=
    (mem_homogeneousSubmodule _ f).mpr hfhom
  exact hf0 (eq_zero_of_mem_fatPointIdeal_of_lt hf_sub hfI i (hu i) hlt)

/-- There is no nonzero homogeneous polynomial in `fatPointIdeal P u` in degree
`initialDegree (fatPointIdeal P u) - 1`. -/
theorem fatPointIdeal_deg_sub_one_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Finite ι] [Nonempty ι]
    (P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)) {u : ι → ℕ} (hu : ∀ i, 1 ≤ u i) :
    ∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (initialDegree (fatPointIdeal P u) - 1),
      f ∈ fatPointIdeal P u → f = 0 := by
  intro f hf hfI
  have ha : 1 ≤ initialDegree (fatPointIdeal P u) :=
    one_le_initialDegree_fatPointIdeal hn P hu
  exact eq_zero_of_lt_initialDegree hfI ((mem_homogeneousSubmodule _ f).mp hf) (by omega)

/-- Source full-coverage identity in existential polynomial form:
`S_A = ∑_i L_i^{a - u_i} S_{u_i - 1}` for `A = α(F_u) - 1`. -/
theorem source_full_coverage_exists {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)) {u : ι → ℕ} (hu : ∀ i, 1 ≤ u i) :
    ∀ g ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (initialDegree (fatPointIdeal P u) - 1),
      ∃ h : Π i, homogeneousSubmodule (Fin (n + 1)) ℂ (u i - 1),
        g = ∑ i, oneParticleLinearForm (unitRepOfProj (P i)) ^
          (initialDegree (fatPointIdeal P u) - u i) * (h i).1 := by
  have hle : ∀ i, u i ≤ initialDegree (fatPointIdeal P u) :=
    le_initialDegree_fatPointIdeal hn P hu
  have hdu : ∀ i, u i - 1 ≤ initialDegree (fatPointIdeal P u) - 1 :=
    fun i ↦ Nat.sub_le_sub_right (hle i) 1
  have hvanish := fatPointIdeal_deg_sub_one_eq_zero hn P hu
  have hsurj : Function.Surjective
      (jetPolySynthesis n (initialDegree (fatPointIdeal P u) - 1) u hdu
        (fun i ↦ unitRepOfProj (P i))) :=
    (fatPointIdeal_deg_eq_zero_iff_surjective_mul
      (fun i ↦ unitRepOfProj_ofLp_ne_zero (P i))
      (fun i ↦ mk_unitRepOfProj_eq (P i)) hu hdu).mp hvanish
  have hcov :=
    (surjective_jetPolySynthesis_iff n (initialDegree (fatPointIdeal P u) - 1) u hdu
      (fun i ↦ unitRepOfProj (P i))).mp hsurj
  intro g hg
  obtain ⟨h, hh⟩ := hcov g hg
  refine ⟨h, ?_⟩
  rw [hh]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : initialDegree (fatPointIdeal P u) - 1 - (u i - 1) =
      initialDegree (fatPointIdeal P u) - u i := by
    have := hu i
    have := hle i
    omega
  rw [hexp]

/-- Source full-coverage identity: the multiplication map
`Φ_A : (Π i, S_{A - r_i}) → S_A` is surjective for `A = α(F_u) - 1` and `r_i = α(F_u) - u_i`. -/
theorem source_full_coverage {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)) {u : ι → ℕ} (hu : ∀ i, 1 ≤ u i) :
    Function.Surjective
      (homogeneousMulMap
        (fun i ↦ oneParticleLinearForm (unitRepOfProj (P i)))
        (fun i ↦ isHomogeneous_oneParticleLinearForm (unitRepOfProj (P i)))
        (fun i ↦ initialDegree (fatPointIdeal P u) - u i)
        (initialDegree (fatPointIdeal P u) - 1)
        (fun i ↦ Nat.sub_le_sub_left (hu i) (initialDegree (fatPointIdeal P u)))) := by
  have hle : ∀ i, u i ≤ initialDegree (fatPointIdeal P u) :=
    le_initialDegree_fatPointIdeal hn P hu
  rw [surjective_homogeneousMulMap_iff_sum_span]
  intro g hg
  obtain ⟨h, hh⟩ := source_full_coverage_exists hn P hu g hg
  have hdeg : ∀ i, u i - 1 =
      initialDegree (fatPointIdeal P u) - 1 - (initialDegree (fatPointIdeal P u) - u i) := by
    intro i
    have := hu i
    have := hle i
    omega
  refine ⟨fun i ↦ ⟨(h i).1, hdeg i ▸ (h i).2⟩, hh⟩

/-! ### 2. Lower-Degree Vanishing Helper -/

/-- If an ideal `I` in `(n + 1)` variables over a field `K` has no nonzero homogeneous element of
degree `D`, then it has no nonzero homogeneous element of any degree `d ≤ D`. -/
theorem eq_zero_of_deg_le_of_deg_eq_zero {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) {d D : ℕ} (hd : d ≤ D)
    (hD : ∀ g ∈ homogeneousSubmodule (Fin (n + 1)) K D, g ∈ I → g = 0)
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) K d)
    (hfI : f ∈ I) : f = 0 := by
  let g : MvPolynomial (Fin (n + 1)) K := X (0 : Fin (n + 1)) ^ (D - d) * f
  have hg_hom : g ∈ homogeneousSubmodule (Fin (n + 1)) K D := by
    rw [mem_homogeneousSubmodule]
    have hX : (X (0 : Fin (n + 1)) ^ (D - d) : MvPolynomial (Fin (n + 1)) K).IsHomogeneous
        (D - d) := by
      simpa only [one_mul] using (isHomogeneous_X K (0 : Fin (n + 1))).pow (D - d)
    have hmul := hX.mul ((mem_homogeneousSubmodule d f).mp hf)
    rwa [Nat.sub_add_cancel hd] at hmul
  have hgI : g ∈ I := I.mul_mem_left _ hfI
  have hg0 : g = 0 := hD g hg_hom hgI
  have hXne : (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K) ^ (D - d) ≠ 0 :=
    pow_ne_zero (D - d) (X_ne_zero 0)
  exact (mul_eq_zero.mp hg0).resolve_left hXne

/-- If `1 ≤ n`, `[Finite ι]`, and `(fatPointIdeal P v)_D = 0`, then `D + 1 ≤ α(fatPointIdeal P v)`.
-/
theorem le_initialDegree_fatPointIdeal_of_deg_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (P : ι → Projectivization K (Fin (n + 1) → K)) (v : ι → ℕ) (D : ℕ)
    (hD : ∀ f ∈ homogeneousSubmodule (Fin (n + 1)) K D, f ∈ fatPointIdeal P v → f = 0) :
    D + 1 ≤ initialDegree (fatPointIdeal P v) := by
  obtain ⟨f, hfI, hf0, hfhom⟩ :=
    exists_mem_initialDegree (exists_nonzero_homogeneous_mem_fatPointIdeal hn P v)
  by_contra! hlt
  have hle : initialDegree (fatPointIdeal P v) ≤ D := by omega
  have hf_sub : f ∈ homogeneousSubmodule (Fin (n + 1)) K (initialDegree (fatPointIdeal P v)) :=
    (mem_homogeneousSubmodule _ f).mpr hfhom
  exact hf0 (eq_zero_of_deg_le_of_deg_eq_zero (fatPointIdeal P v) hle hD hf_sub hfI)

/-! ### 3. Theorem 3.1: Bosonic No-Dark-State Amplification -/

/-- **Bosonic no-dark-state amplification (full form)**: given `1 ≤ n`, nonempty
finite `P_i ∈ ℙ^n(ℂ)`, and positive multiplicities `u_i ≥ 1`, there exists a prime `p` such that
for every `q = p^e` and every `v_i ≥ max(1, q u_i + (n - 1)(q - 1))`, with
`D_q = q(α(F_u) - 1) + n(q - 1)`:
1. `(fatPointIdeal P v)_{D_q} = 0` (no dark state at particle number `D_q`);
2. `⨆ i, 𝒥_{D_q}(ψ_i, v_i) = ⊤` (full jet span in `ℋ_{D_q}`);
3. `α(fatPointIdeal P v) ≥ q α(F_u) + (n - 1)(q - 1)`. -/
theorem amplified_fatPointIdeal_deg_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Finite ι] [Nonempty ι]
    (P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)) {u : ι → ℕ} (hu : ∀ i, 1 ≤ u i) :
    ∃ p : ℕ, p.Prime ∧ ∀ (e : ℕ) (v : ι → ℕ),
      (∀ i, 1 ≤ v i) →
      (∀ i, p ^ e * u i + (n - 1) * (p ^ e - 1) ≤ v i) →
      (∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ
          (p ^ e * (initialDegree (fatPointIdeal P u) - 1) + n * (p ^ e - 1)),
        f ∈ fatPointIdeal P v → f = 0) ∧
      (⨆ i : ι, coherentJetSector n
        (p ^ e * (initialDegree (fatPointIdeal P u) - 1) + n * (p ^ e - 1))
        (unitRepOfProj (P i)) (v i) = ⊤) ∧
      p ^ e * initialDegree (fatPointIdeal P u) + (n - 1) * (p ^ e - 1) ≤
        initialDegree (fatPointIdeal P v) := by
  cases nonempty_fintype ι
  let a := initialDegree (fatPointIdeal P u)
  let A := a - 1
  let r : ι → ℕ := fun i ↦ a - u i
  let L : ι → MvPolynomial (Fin (n + 1)) ℂ := fun i ↦ oneParticleLinearForm (unitRepOfProj (P i))
  have hL : ∀ i, (L i).IsHomogeneous 1 := fun i ↦ isHomogeneous_oneParticleLinearForm _
  have ha_pos : 1 ≤ a := one_le_initialDegree_fatPointIdeal hn P hu
  have hle : ∀ i, u i ≤ a := le_initialDegree_fatPointIdeal hn P hu
  have hr : ∀ i, r i ≤ A := fun i ↦ Nat.sub_le_sub_left (hu i) a
  have hcov : Function.Surjective (homogeneousMulMap L hL r A hr) :=
    source_full_coverage hn P hu
  obtain ⟨p, hp, hamp⟩ := exists_prime_amplified_homogeneousMulMap_surjective L hL r A hr hcov
  refine ⟨p, hp, fun e v hv hv_bound ↦ ?_⟩
  let q := p ^ e
  let D_q := q * A + n * (q - 1)
  have hq_pos : 1 ≤ q := Nat.one_le_pow e p hp.pos
  have hDq_succ : D_q + 1 = q * a + (n - 1) * (q - 1) := by
    dsimp only [D_q, A]
    zify [ha_pos, hq_pos, hn]
    ring
  have hvanish : ∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ D_q, f ∈ fatPointIdeal P v → f = 0 := by
    by_cases hgt : ∃ i : ι, D_q < v i
    · obtain ⟨i, hi⟩ := hgt
      intro f hf hfI
      exact eq_zero_of_mem_fatPointIdeal_of_lt hf hfI i (hv i) hi
    · push Not at hgt
      have hDv : ∀ i, v i - 1 ≤ D_q := fun i ↦ le_trans (Nat.sub_le _ _) (hgt i)
      have he_le : ∀ i, D_q - (v i - 1) ≤ q * r i := by
        intro i
        have hqa_split : q * a = q * u i + q * r i := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (hle i)]
        have h1 : D_q + 1 = q * u i + q * r i + (n - 1) * (q - 1) := by
          rw [hDq_succ, hqa_split]
        have h2 : q * u i + (n - 1) * (q - 1) ≤ v i := hv_bound i
        have h3 := hv i
        have h4 := hgt i
        omega
      have hsurj_Dq := hamp e
      dsimp only at hsurj_Dq
      have hcov_Dq := (surjective_homogeneousMulMap_iff_sum_span L hL (fun i ↦ q * r i) D_q _).mp
        hsurj_Dq
      have hjet_surj : Function.Surjective
          (jetPolySynthesis n D_q v hDv (fun i ↦ unitRepOfProj (P i))) := by
        rw [surjective_jetPolySynthesis_iff]
        intro g hg
        obtain ⟨h, hh⟩ := hcov_Dq g hg
        have hqr_le : ∀ i, q * r i ≤ D_q := fun i ↦
          le_trans (Nat.mul_le_mul_left q (hr i)) (Nat.le_add_right _ _)
        refine ⟨fun i ↦ ⟨L i ^ (q * r i - (D_q - (v i - 1))) * (h i).1,
          (mem_homogeneousSubmodule (v i - 1) _).mpr (by
            have hpow : (L i ^ (q * r i - (D_q - (v i - 1)))).IsHomogeneous
                (q * r i - (D_q - (v i - 1))) := by
              simpa only [one_mul] using (hL i).pow _
            have hmul := hpow.mul ((mem_homogeneousSubmodule _ (h i).1).mp (h i).2)
            have hdeg_eq : q * r i - (D_q - (v i - 1)) + (D_q - q * r i) = v i - 1 := by
              have := he_le i
              have := hqr_le i
              have := hDv i
              omega
            rwa [hdeg_eq] at hmul)⟩, ?_⟩
        rw [hh]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [L]
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (he_le i)]
      exact (fatPointIdeal_deg_eq_zero_iff_surjective_mul
        (fun i ↦ unitRepOfProj_ofLp_ne_zero (P i))
        (fun i ↦ mk_unitRepOfProj_eq (P i)) hv hDv).mpr hjet_surj
  have hjet : ⨆ i : ι, coherentJetSector n D_q (unitRepOfProj (P i)) (v i) = ⊤ :=
    (fatPointIdeal_deg_eq_zero_iff_jet_eq_top
      (fun i ↦ unitRepOfProj_ofLp_ne_zero (P i))
      (fun i ↦ mk_unitRepOfProj_eq (P i)) hv).mp hvanish
  have hinit : q * a + (n - 1) * (q - 1) ≤ initialDegree (fatPointIdeal P v) := by
    rw [← hDq_succ]
    exact le_initialDegree_fatPointIdeal_of_deg_eq_zero hn P v D_q hvanish
  exact ⟨hvanish, hjet, hinit⟩

/-- **Bosonic no-dark-state amplification**:
there exists a prime `p` such that for every `q = p^e` and every positive multiplicity profile `v`
with `v_i ≥ q u_i + (n - 1)(q - 1)`, one has
`α(⋂_i I(P_i)^{v_i}) ≥ q α(F_u) + (n - 1)(q - 1)`, and `(F_v)_{D_q} = 0` for
`D_q = q(α(F_u) - 1) + n(q - 1)`. -/
theorem thm_3_1_bosonic_amplification {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Finite ι] [Nonempty ι]
    (P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)) {u : ι → ℕ} (hu : ∀ i, 1 ≤ u i) :
    ∃ p : ℕ, p.Prime ∧ ∀ (e : ℕ) (v : ι → ℕ),
      (∀ i, 1 ≤ v i) →
      (∀ i, p ^ e * u i + (n - 1) * (p ^ e - 1) ≤ v i) →
      p ^ e * initialDegree (fatPointIdeal P u) + (n - 1) * (p ^ e - 1) ≤
          initialDegree (fatPointIdeal P v) ∧
        (∀ f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ
            (p ^ e * (initialDegree (fatPointIdeal P u) - 1) + n * (p ^ e - 1)),
          f ∈ fatPointIdeal P v → f = 0) := by
  obtain ⟨p, hp, hamp⟩ := amplified_fatPointIdeal_deg_eq_zero hn P hu
  exact ⟨p, hp, fun e v hv hbound ↦ ⟨(hamp e v hv hbound).2.2, (hamp e v hv hbound).1⟩⟩

end Papers.arxiv_2609_05866
