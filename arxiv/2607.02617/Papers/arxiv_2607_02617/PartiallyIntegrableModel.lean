module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Thibeault, Benjamin Claveau,
   Antoine Allard, Patrick Desrosiers, "Operator-theoretic approach to the partial integration
   of randomly coupled phase oscillators", arXiv:2607.02617, https://arxiv.org/abs/2607.02617.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02617.ModularGraph
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Monomial Eigenfunctions and Conserved Cross-Ratios of Kuramoto Networks

Formalizes Section II.A and Section II.B of `arXiv:2607.02617` under standard Lean axioms:
rotating-frame evolution of monomial eigenfunctions, row-symmetrizability equivalence, both
directions of the monomial-motif characterization (`itm:1.1`–`itm:1.4`), joint `𝔰𝔩₂` Witt
invariance of cross-ratios, and both directions of the conserved cross-ratio characterization
(`itm:2.1`–`itm:2.3`).
-/

public section

namespace Papers.arxiv_2607_02617

open Complex Matrix
open scoped ComplexConjugate

/-! ### Monomial Koopman eigenfunctions and row-symmetrizability -/

section
variable {V : Type*}

section
variable [Fintype V]

/-- Partial derivative of `phaseMonomial μ` along phase coordinate `j`. -/
theorem hasDerivAt_phaseMonomial_coordUpdate (μ θ : V → ℝ) (j : V) :
    HasDerivAt (fun s : ℝ ↦ phaseMonomial μ (coordUpdate θ j s))
      (Complex.I * (μ j : ℂ) * phaseMonomial μ θ) (θ j) := by
  classical
  have hsum (s : ℝ) : (∑ k : V, (μ k : ℂ) * ((coordUpdate θ j s k : ℝ) : ℂ)) =
      (μ j : ℂ) * (s : ℂ) + ∑ k ∈ Finset.univ.erase j, (μ k : ℂ) * (θ k : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), coordUpdate_same]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
      rw [coordUpdate_ne _ _ (Finset.ne_of_mem_erase hk)])
  have hid : HasDerivAt (fun s : ℝ ↦ (μ j : ℂ) * (s : ℂ)) (μ j : ℂ) (θ j) := by
    simpa using ((hasDerivAt_id (θ j)).ofReal_comp).const_mul (μ j : ℂ)
  have hexp := ((hid.add_const (∑ k ∈ Finset.univ.erase j, (μ k : ℂ) * (θ k : ℂ))).const_mul
    Complex.I).cexp
  exact (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp [phaseMonomial_apply, hsum s])).congr_deriv (by simp [phaseMonomial_apply]; ring)

/-- Coordinatewise differentiability of `phaseMonomial μ`. -/
theorem differentiableAt_phaseMonomial_coordUpdate (μ θ : V → ℝ) (j : V) :
    DifferentiableAt ℝ (fun s : ℝ ↦ phaseMonomial μ (coordUpdate θ j s)) (θ j) :=
  (hasDerivAt_phaseMonomial_coordUpdate μ θ j).differentiableAt

/-- Coordinate derivative formula for `phaseMonomial μ`. -/
theorem deriv_phaseMonomial_coordUpdate (μ θ : V → ℝ) (j : V) :
    deriv (fun s : ℝ ↦ phaseMonomial μ (coordUpdate θ j s)) (θ j) =
      Complex.I * (μ j : ℂ) * phaseMonomial μ θ :=
  (hasDerivAt_phaseMonomial_coordUpdate μ θ j).deriv

private theorem phaseKoopmanGen_phaseMonomial_eq (G : KuramotoGraph V) (μ θ : V → ℝ) :
    phaseKoopmanGen G (phaseMonomial μ) θ =
      (Complex.I * ∑ j : V, (μ j : ℂ) * (kuramotoPhaseVec G θ j : ℂ)) * phaseMonomial μ θ := by
  rw [phaseKoopmanGen_apply]; simp_rw [deriv_phaseMonomial_coordUpdate]
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise velocity characterization of a monomial phase Koopman eigenfunction. -/
theorem isPhaseKoopmanEigenfunction_phaseMonomial_iff (G : KuramotoGraph V) (μ : V → ℝ) (lam : ℂ) :
    IsPhaseKoopmanEigenfunction G (phaseMonomial μ) lam ↔
      ∀ θ : V → ℝ, Complex.I * ∑ j : V, (μ j : ℂ) * (kuramotoPhaseVec G θ j : ℂ) = lam := by
  rw [isPhaseKoopmanEigenfunction_iff]
  exact ⟨fun ⟨_, heq⟩ θ ↦ mul_right_cancel₀ (phaseMonomial_ne_zero μ θ)
      (by rw [← phaseKoopmanGen_phaseMonomial_eq, heq θ]),
    fun h ↦ ⟨differentiableAt_phaseMonomial_coordUpdate μ,
      fun θ ↦ by rw [phaseKoopmanGen_phaseMonomial_eq, h θ]⟩⟩

/-- Linear time evolution of `∑ j, μ j * θ t j` along a Kuramoto trajectory when
`phaseMonomial μ` has eigenvalue `i * ωtilde`. -/
theorem linearPhase_eq_add_of_eigenfunction (G : KuramotoGraph V) (μ : V → ℝ) (ωtilde : ℝ)
    (heig : IsPhaseKoopmanEigenfunction G (phaseMonomial μ) (Complex.I * (ωtilde : ℂ)))
    {θ : ℝ → V → ℝ}
    (hθ : ∀ (t : ℝ) (j : V), HasDerivAt (fun s ↦ θ s j) (kuramotoPhaseVec G (θ t) j) t)
    (t : ℝ) : ∑ j : V, μ j * θ t j = ωtilde * t + ∑ j : V, μ j * θ 0 j := by
  have hvel (s : ℝ) : ∑ j : V, μ j * kuramotoPhaseVec G (θ s) j = ωtilde :=
    Complex.ofReal_injective (by
      simpa using mul_left_cancel₀ Complex.I_ne_zero
        ((isPhaseKoopmanEigenfunction_phaseMonomial_iff G μ _).mp heig (θ s)))
  have hg (s : ℝ) : HasDerivAt (fun r ↦ (∑ j : V, μ j * θ r j) - ωtilde * r) 0 s := by
    have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hθ s j).const_mul (μ j)).sub
      (by simpa using (hasDerivAt_id s).const_mul ωtilde)
    rwa [hvel s, sub_self] at hs
  linarith [is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0]

/-- Agreement of the linear phase observable with the uncoupled trajectory `ω_j t + θ_j(0)`. -/
theorem linearPhase_eq_uncoupled_of_eigenfunction (G : KuramotoGraph V) (μ : V → ℝ)
    (heig : IsPhaseKoopmanEigenfunction G (phaseMonomial μ)
      (Complex.I * ((∑ j : V, μ j * G.natFreq j : ℝ) : ℂ))) {θ : ℝ → V → ℝ}
    (hθ : ∀ (t : ℝ) (j : V), HasDerivAt (fun s ↦ θ s j) (kuramotoPhaseVec G (θ t) j) t)
    (t : ℝ) : ∑ j : V, μ j * θ t j = ∑ j : V, μ j * (G.natFreq j * t + θ 0 j) := by
  rw [linearPhase_eq_add_of_eigenfunction G μ (∑ j : V, μ j * G.natFreq j) heig hθ t]
  simp only [Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc]

/-- Exponential rotation `phaseMonomial μ (θ t) = phaseMonomial μ (θ 0) * exp (i ωtilde t)`. -/
theorem phaseMonomial_eq_mul_exp_of_eigenfunction (G : KuramotoGraph V) (μ : V → ℝ) (ωtilde : ℝ)
    (heig : IsPhaseKoopmanEigenfunction G (phaseMonomial μ) (Complex.I * (ωtilde : ℂ)))
    {θ : ℝ → V → ℝ}
    (hθ : ∀ (t : ℝ) (j : V), HasDerivAt (fun s ↦ θ s j) (kuramotoPhaseVec G (θ t) j) t)
    (t : ℝ) : phaseMonomial μ (θ t) =
      phaseMonomial μ (θ 0) * Complex.exp (Complex.I * (ωtilde : ℂ) * (t : ℂ)) := by
  have hlinC : (∑ j : V, (μ j : ℂ) * (θ t j : ℂ)) =
      (ωtilde : ℂ) * (t : ℂ) + ∑ j : V, (μ j : ℂ) * (θ 0 j : ℂ) := by
    exact_mod_cast linearPhase_eq_add_of_eigenfunction G μ ωtilde heig hθ t
  rw [phaseMonomial_apply, phaseMonomial_apply, hlinC, mul_add, Complex.exp_add, mul_comm,
    mul_assoc]

end

private def isValidChain (W : Matrix V V ℝ) (M : Finset V) : V → List V → Prop
  | u, [] => u ∈ M
  | u, v :: rest => u ∈ M ∧ W u v ≠ 0 ∧ isValidChain W M v rest

private def chainLast : V → List V → V
  | u, [] => u
  | _, v :: rest => chainLast v rest

private def chainProd (W : Matrix V V ℝ) : V → List V → ℝ
  | _, [] => 1
  | u, v :: rest => W u v * chainProd W v rest

private theorem chainProd_ne_zero {W : Matrix V V ℝ} {M : Finset V}
    (hW : ∀ j ∈ M, ∀ k ∈ M, W k j ≠ 0 → W j k ≠ 0) {u : V} {p : List V}
    (hp : isValidChain W M u p) : chainProd W u p ≠ 0 ∧ chainProd Wᵀ u p ≠ 0 := by
  induction p generalizing u with
  | nil => exact ⟨one_ne_zero, one_ne_zero⟩
  | cons v rest ih =>
    have hv : v ∈ M := by cases rest with | nil => exact hp.2.2 | cons _ _ => exact hp.2.2.1
    exact ⟨mul_ne_zero hp.2.1 (ih hp.2.2).1, mul_ne_zero (hW v hv u hp.1 hp.2.1) (ih hp.2.2).2⟩

private theorem chain_append {W : Matrix V V ℝ} {M : Finset V} {u : V} {p q : List V}
    (hp : isValidChain W M u p) (hq : isValidChain W M (chainLast u p) q) :
    isValidChain W M u (p ++ q) ∧ chainLast u (p ++ q) = chainLast (chainLast u p) q ∧
      ∀ A, chainProd A u (p ++ q) = chainProd A u p * chainProd A (chainLast u p) q := by
  induction p generalizing u with
  | nil => exact ⟨hq, rfl, fun _ ↦ (one_mul _).symm⟩
  | cons v rest ih =>
    obtain ⟨h1, h2, h3⟩ := ih hp.2.2 hq
    exact ⟨⟨hp.1, hp.2.1, h1⟩, h2, fun A ↦ by simp [chainProd, chainLast, h3 A, mul_assoc]⟩

private theorem chain_reverse {W : Matrix V V ℝ} {M : Finset V}
    (hsymm : ∀ j ∈ M, ∀ k ∈ M, W k j ≠ 0 → W j k ≠ 0) {u : V} {p : List V}
    (hp : isValidChain W M u p) :
    ∃ q, isValidChain W M (chainLast u p) q ∧ chainLast (chainLast u p) q = u ∧
      chainProd W (chainLast u p) q = chainProd Wᵀ u p ∧
      chainProd Wᵀ (chainLast u p) q = chainProd W u p := by
  induction p generalizing u with
  | nil => exact ⟨[], hp, rfl, rfl, rfl⟩
  | cons v rest ih =>
    obtain ⟨q, hq, hlast, hf, hb⟩ := ih hp.2.2
    have hv : v ∈ M := by cases rest with | nil => exact hp.2.2 | cons _ _ => exact hp.2.2.1
    have hstep_u : isValidChain W M (chainLast (chainLast v rest) q) [u] := by
      rw [hlast]; change v ∈ M ∧ W v u ≠ 0 ∧ u ∈ M; exact ⟨hv, hsymm v hv u hp.1 hp.2.1, hp.1⟩
    obtain ⟨h1, h2, h3⟩ := chain_append hq hstep_u
    exact ⟨q ++ [u], h1, by simpa [hlast, chainLast] using h2,
      by dsimp only [chainLast]; rw [h3 W, hf, hlast]; simp [chainProd, mul_comm],
      by dsimp only [chainLast]; rw [h3 Wᵀ, hb, hlast]; simp [chainProd, mul_comm]⟩

private theorem chain_closed_prod_eq {W : Matrix V V ℝ} {M : Finset V}
    (hcyc : ∀ (n : ℕ) (seq : Fin (n + 1) → V), (∀ r, seq r ∈ M) →
      (∏ r, W (seq r) (seq (r + 1))) = ∏ r, W (seq (r + 1)) (seq r))
    {u : V} {p : List V} (hp : isValidChain W M u p) (hclosed : chainLast u p = u) :
    chainProd W u p = chainProd Wᵀ u p := by
  have hprod (A : Matrix V V ℝ) (x : V) (l : List V) :
      chainProd A x l = ∏ r : Fin l.length, A ((x :: l).get r.castSucc) (l.get r) := by
    induction l generalizing x with
    | nil => simp [chainProd]
    | cons y ys ih =>
      exact ((Fin.prod_univ_succ fun r : Fin (ys.length + 1) ↦
        A ((x :: y :: ys).get r.castSucc) ((y :: ys).get r)).trans
        (by simp [chainProd, ih y])).symm
  have hmem {x : V} {l : List V} (hxl : isValidChain W M x l) :
      ∀ i : Fin (x :: l).length, (x :: l).get i ∈ M := by
    induction l generalizing x with
    | nil => intro i; fin_cases i; exact hxl
    | cons _ _ ih => intro i; exact Fin.cases hxl.1 (ih hxl.2.2) i
  have hlast_eq (x y : V) (ys : List V) :
      chainLast x (y :: ys) = (y :: ys).get ⟨ys.length, by simp⟩ := by
    induction ys generalizing x y with | nil => rfl | cons z zs ih => exact ih y z
  cases p with
  | nil => rfl
  | cons v rest =>
    rw [hprod W, hprod Wᵀ]
    let seq : Fin (rest.length + 1) → V := fun r ↦ (u :: v :: rest).get r.castSucc
    have hsucc (r : Fin (rest.length + 1)) : seq (r + 1) = (v :: rest).get r := by
      by_cases hl : r = Fin.last rest.length
      · subst hl; rw [show (Fin.last rest.length + 1 : Fin (rest.length + 1)) = 0 from
          Fin.ext (by rw [Fin.val_add_one]; simp)]
        exact hclosed.symm.trans (hlast_eq u v rest)
      · have hv1 : (r + 1 : Fin (rest.length + 1)).1 = r.1 + 1 := by
          rw [Fin.val_add_one, ite_eq_right_iff.mpr fun h ↦ absurd h hl]
        dsimp only [seq]; simp only [Fin.val_castSucc, hv1, List.get_eq_getElem]; rfl
    have hc := hcyc rest.length seq fun r ↦ hmem hp r.castSucc
    simp only [hsucc] at hc; exact hc

private noncomputable def constructRowSymmDiag (W : Matrix V V ℝ) (M : Finset V) (j : V) : ℝ := by
  classical
  exact if hj : j ∈ M then
    let hP : ∃ u, ∃ p, isValidChain W M u p ∧ chainLast u p = j := ⟨j, [], hj, rfl⟩
    chainProd W hP.choose hP.choose_spec.choose / chainProd Wᵀ hP.choose hP.choose_spec.choose
  else 0

private theorem constructRowSymmDiag_spec (W : Matrix V V ℝ) (M : Finset V)
    (hsymm : ∀ j ∈ M, ∀ k ∈ M, W k j ≠ 0 → W j k ≠ 0)
    (hcyc : ∀ (n : ℕ) (seq : Fin (n + 1) → V), (∀ r, seq r ∈ M) →
      (∏ r, W (seq r) (seq (r + 1))) = ∏ r, W (seq (r + 1)) (seq r)) :
    (∀ j, constructRowSymmDiag W M j ≠ 0 ↔ j ∈ M) ∧ ∀ j ∈ M, ∀ k ∈ M,
      constructRowSymmDiag W M j * W j k = constructRowSymmDiag W M k * W k j := by
  classical
  refine ⟨fun j ↦ ?_, fun j hj k hk ↦ ?_⟩
  · by_cases hj : j ∈ M
    · simp only [constructRowSymmDiag, hj, ↓reduceDIte, iff_true]
      have hp := (@Exists.choose_spec V (fun u ↦ ∃ p, isValidChain W M u p ∧ chainLast u p = j)
        ⟨j, [], hj, rfl⟩).choose_spec.1
      exact div_ne_zero (chainProd_ne_zero hsymm hp).1 (chainProd_ne_zero hsymm hp).2
    · simp [constructRowSymmDiag, hj]
  · by_cases hW : W j k = 0
    · simp [hW, show W k j = 0 by by_contra hne; exact hsymm j hj k hk hne hW]
    · have hWk : W k j ≠ 0 := hsymm k hk j hj hW
      have hstep {u a b : V} (ha : a ∈ M) (hb : b ∈ M) (hWab : W a b ≠ 0) {p : List V}
          (hp : isValidChain W M u p) (hl : chainLast u p = a) :
          isValidChain W M u (p ++ [b]) ∧ chainLast u (p ++ [b]) = b ∧
            ∀ A, chainProd A u (p ++ [b]) = chainProd A u p * A a b := by
        have hab_chain : isValidChain W M (chainLast u p) [b] := by
          rw [hl]; change a ∈ M ∧ W a b ≠ 0 ∧ b ∈ M; exact ⟨ha, hWab, hb⟩
        obtain ⟨h1, h2, h3⟩ := chain_append hp hab_chain
        exact ⟨h1, by simpa [hl, chainLast] using h2, fun A ↦ by rw [h3 A, hl]; simp [chainProd]⟩
      let Pj : V → Prop := fun u ↦ ∃ p, isValidChain W M u p ∧ chainLast u p = j
      let Pk : V → Prop := fun u ↦ ∃ p, isValidChain W M u p ∧ chainLast u p = k
      have hPeq : Pj = Pk := by
        ext u; refine ⟨fun ⟨p, hp, hl⟩ ↦ ?_, fun ⟨p, hp, hl⟩ ↦ ?_⟩
        · obtain ⟨h1, h2, _⟩ := hstep hj hk hW hp hl; exact ⟨p ++ [k], h1, h2⟩
        · obtain ⟨h1, h2, _⟩ := hstep hk hj hWk hp hl; exact ⟨p ++ [j], h1, h2⟩
      let hPj : ∃ u, Pj u := ⟨j, [], hj, rfl⟩; let hPk : ∃ u, Pk u := ⟨k, [], hk, rfl⟩
      let u := hPj.choose
      have hu : hPk.choose = u := by dsimp only [u, hPj, hPk]; congr 1; exact hPeq.symm
      have hpj_ex : ∃ p, isValidChain W M u p ∧ chainLast u p = j := hPj.choose_spec
      have hpk_ex : ∃ p, isValidChain W M u p ∧ chainLast u p = k := by
        have h := hPk.choose_spec; dsimp only [Pk] at h; rwa [hu] at h
      obtain ⟨hpj, hlj⟩ := hpj_ex.choose_spec; obtain ⟨hpk, hlk⟩ := hpk_ex.choose_spec
      obtain ⟨hpjk, hljk, hprodjk⟩ := hstep hj hk hW hpj hlj
      obtain ⟨q, hq, hql, hfq, hbq⟩ := chain_reverse hsymm hpk
      obtain ⟨hcl_v, hcl_l, hcl_p⟩ := chain_append hpjk (by simpa only [hljk, hlk] using hq)
      have heq := chain_closed_prod_eq hcyc hcl_v (by rw [hcl_l, hljk, ← hlk]; exact hql)
      rw [hcl_p W, hcl_p Wᵀ, hprodjk W, hprodjk Wᵀ, hljk, ← hlk, hfq, hbq, hlk] at heq
      have hdj : constructRowSymmDiag W M j =
          chainProd W u hpj_ex.choose / chainProd Wᵀ u hpj_ex.choose := by
        simp only [constructRowSymmDiag, hj, ↓reduceDIte]; rfl
      have hdk : constructRowSymmDiag W M k =
          chainProd W u hpk_ex.choose / chainProd Wᵀ u hpk_ex.choose := by
        simp only [constructRowSymmDiag, hk, ↓reduceDIte, Pk, hu]
      rw [hdj, hdk]; simp only [Matrix.transpose_apply] at heq
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff
        (chainProd_ne_zero hsymm hpj).2 (chainProd_ne_zero hsymm hpk).2]
      linear_combination heq

private theorem cycle_balance_of_rowSymm (W : Matrix V V ℝ) (M : Finset V) {d : V → ℝ}
    (hd : ∀ j ∈ M, d j ≠ 0) (hsymm : ∀ j ∈ M, ∀ k ∈ M, d j * W j k = d k * W k j)
    (n : ℕ) (seq : Fin (n + 1) → V) (hseq : ∀ r, seq r ∈ M) :
    (∏ r, W (seq r) (seq (r + 1))) = ∏ r, W (seq (r + 1)) (seq r) := by
  have hd_eq : (∏ r, d (seq (r + 1))) = ∏ r, d (seq r) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (n + 1))) fun r ↦ d (seq r)
  apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hd (seq r) (hseq r))
  calc (∏ r, d (seq r)) * ∏ r, W (seq r) (seq (r + 1))
    _ = ∏ r, (d (seq r) * W (seq r) (seq (r + 1))) := Finset.prod_mul_distrib.symm
    _ = ∏ r, (d (seq (r + 1)) * W (seq (r + 1)) (seq r)) :=
          Finset.prod_congr rfl fun r _ ↦ hsymm (seq r) (hseq r) (seq (r + 1)) (hseq (r + 1))
    _ = (∏ r, d (seq r)) * ∏ r, W (seq (r + 1)) (seq r) := by rw [Finset.prod_mul_distrib, hd_eq]

/-- Equivalence between support symmetry plus cycle balance and row-symmetrizability of the
weight submatrix on `M`. -/
theorem rowSymmetrizable_iff_support_and_cycle (G : KuramotoGraph V) (M : Finset V) :
    ((∀ j ∈ M, ∀ k ∈ M, G.weight k j ≠ 0 → G.weight j k ≠ 0) ∧
      ∀ (n : ℕ) (seq : Fin (n + 1) → V), (∀ r : Fin (n + 1), seq r ∈ M) →
        (∏ r : Fin (n + 1), G.weight (seq r) (seq (r + 1))) =
          ∏ r : Fin (n + 1), G.weight (seq (r + 1)) (seq r)) ↔
    ∃ d : V → ℝ, (∀ j ∈ M, d j ≠ 0) ∧
      ∀ j ∈ M, ∀ k ∈ M, d j * G.weight j k = d k * G.weight k j :=
  ⟨fun ⟨hsymm, hcyc⟩ ↦
    let ⟨hne, hbal⟩ := constructRowSymmDiag_spec G.weight M hsymm hcyc
    ⟨constructRowSymmDiag G.weight M, fun j hj ↦ (hne j).mpr hj, hbal⟩,
  fun ⟨_, hd, hsymm⟩ ↦
    ⟨fun j hj k hk hWkj ↦ right_ne_zero_of_mul (hsymm j hj k hk ▸ mul_ne_zero (hd k hk) hWkj),
      cycle_balance_of_rowSymm G.weight M hd hsymm⟩⟩

/-- Sum of a skew-symmetric function over a square `S × S` vanishes. -/
theorem sum_skew_eq_zero (S : Finset V) {g : V → V → ℝ}
    (h : ∀ j ∈ S, ∀ k ∈ S, g j k = -g k j) : (∑ j ∈ S, ∑ k ∈ S, g j k) = 0 := by
  have hs : (∑ j ∈ S, ∑ k ∈ S, g j k) = -(∑ j ∈ S, ∑ k ∈ S, g j k) := by
    conv_lhs => rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ h j hj k hk,
      Finset.sum_comm]
    simp [Finset.sum_neg_distrib]
  linarith

section
variable [Fintype V]

private theorem monomial_interaction_sum_const {G : KuramotoGraph V} {μ : V → ℝ} {lam : ℂ}
    (heig : IsPhaseKoopmanEigenfunction G (phaseMonomial μ) lam) :
    (∀ j k : V, j ≠ k → ∀ x : ℝ, μ j * G.weight j k * Real.sin (x - G.phaseLag j k) =
        μ k * G.weight k j * Real.sin (x + G.phaseLag k j)) ∧
      lam = Complex.I * ∑ j : V, (μ j : ℂ) * (G.natFreq j : ℂ) := by
  classical
  let T : (V → ℝ) → V → V → ℝ :=
    fun θ a b ↦ μ a * G.weight a b * Real.sin (θ b - θ a - G.phaseLag a b)
  let S : (V → ℝ) → ℝ := fun θ ↦ ∑ a : V, ∑ b : V, T θ a b
  have hS_lam (θ : V → ℝ) :
      Complex.I * (((∑ j, μ j * G.natFreq j : ℝ) : ℂ) + (S θ : ℂ)) = lam := by
    have hphase := (isPhaseKoopmanEigenfunction_phaseMonomial_iff G μ lam).mp heig θ
    rw [← hphase]; congr 1
    push_cast [S, T, kuramotoPhaseVec_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
      mul_assoc]; rfl
  have hS_const (θ₁ θ₂ : V → ℝ) : S θ₁ = S θ₂ := Complex.ofReal_injective
    (add_left_cancel (mul_left_cancel₀ Complex.I_ne_zero ((hS_lam θ₁).trans (hS_lam θ₂).symm)))
  let sh : (V → ℝ) → V → V → ℝ := fun θ j ↦ coordUpdate θ j (θ j + Real.pi)
  have hsh (j : V) (θ : V → ℝ) (a b : V) : T θ a b - T (sh θ j) a b =
      (if a = j then 2 * T θ j b else 0) + (if b = j then 2 * T θ a j else 0) := by
    by_cases hab : a = b
    · subst hab
      have h0 (φ : V → ℝ) : T φ a a = 0 := by simp [T, G.diag_weight a]
      rw [h0 θ, h0 (sh θ j), sub_zero]
      by_cases h : a = j
      · subst h; simp [h0 θ]
      · simp [h]
    · by_cases haj : a = j
      · subst haj; have hbj : b ≠ a := Ne.symm hab
        simp only [sh, T, coordUpdate_same, coordUpdate_ne _ _ hbj, ↓reduceIte, hbj, add_zero]
        rw [show θ b - (θ a + Real.pi) - G.phaseLag a b =
          (θ b - θ a - G.phaseLag a b) - Real.pi by ring, Real.sin_sub_pi]; ring
      · by_cases hbj : b = j
        · subst hbj
          simp only [sh, T, coordUpdate_same, coordUpdate_ne _ _ haj, ↓reduceIte, haj, zero_add]
          rw [show θ b + Real.pi - θ a - G.phaseLag a b =
            (θ b - θ a - G.phaseLag a b) + Real.pi by ring, Real.sin_add_pi]; ring
        · simp [sh, T, coordUpdate_ne _ _ haj, coordUpdate_ne _ _ hbj, haj, hbj]
  have hrow_col (j : V) (θ : V → ℝ) : ∑ b : V, (T θ j b + T θ b j) = 0 := by
    have hsub : S θ - S (sh θ j) = 2 * ∑ b : V, (T θ j b + T θ b j) := by
      simp only [S, ← Finset.sum_sub_distrib, hsh j θ, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun a b ↦ if a = j then 2 * T θ j b else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← mul_add,
        ← Finset.sum_add_distrib]
    linarith [hS_const θ (sh θ j)]
  have hpair_raw {j k : V} (hjk : j ≠ k) (θ : V → ℝ) : T θ j k + T θ k j = 0 := by
    have hdiff : (∑ b : V, (T θ j b + T θ b j)) -
        (∑ b : V, (T (sh θ k) j b + T (sh θ k) b j)) = 2 * (T θ j k + T θ k j) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k (fun b _ hbk ↦ by
        simp [sh, T, coordUpdate_ne _ _ hjk, coordUpdate_ne _ _ hbk])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp only [sh, T, coordUpdate_same, coordUpdate_ne _ _ hjk]
      rw [show θ k + Real.pi - θ j - G.phaseLag j k =
          (θ k - θ j - G.phaseLag j k) + Real.pi by ring,
        show θ j - (θ k + Real.pi) - G.phaseLag k j =
          (θ j - θ k - G.phaseLag k j) - Real.pi by ring,
        Real.sin_add_pi, Real.sin_sub_pi]; ring
    linarith [hrow_col j θ, hrow_col j (sh θ k)]
  have hpair (j k : V) (hjk : j ≠ k) (x : ℝ) :
      μ j * G.weight j k * Real.sin (x - G.phaseLag j k) =
        μ k * G.weight k j * Real.sin (x + G.phaseLag k j) := by
    have h := hpair_raw hjk (coordUpdate (fun _ ↦ 0) k x)
    simp only [T, coordUpdate_same, coordUpdate_ne _ _ hjk, sub_zero, zero_sub] at h
    rw [show -x - G.phaseLag k j = -(x + G.phaseLag k j) by ring, Real.sin_neg] at h; linarith
  have hS0 : S (fun _ ↦ 0) = 0 := sum_skew_eq_zero Finset.univ fun a _ b _ ↦ by
    by_cases hab : a = b
    · subst hab; simp [T, G.diag_weight a]
    · exact eq_neg_of_add_eq_zero_left (hpair_raw hab (fun _ ↦ 0))
  refine ⟨hpair, ?_⟩
  have h0 := hS_lam (fun _ ↦ 0); rw [hS0, Complex.ofReal_zero, add_zero] at h0
  rw [← h0]; push_cast; rfl

/-- Necessary eigenvalue `lam = i ∑_j μ_j ω_j` of any monomial Koopman eigenfunction. -/
theorem monomialEigenvalue_eq (G : KuramotoGraph V) (μ : V → ℝ) (lam : ℂ)
    (heig : IsPhaseKoopmanEigenfunction G (phaseMonomial μ) lam) :
    lam = Complex.I * ∑ j : V, (μ j : ℂ) * (G.natFreq j : ℂ) :=
  (monomial_interaction_sum_const heig).2

/-- Necessary and sufficient structural characterization of a vertex subset `M ⊆ V` with phase
lags in `(-π/2, π/2)` supporting a monomial Koopman eigenfunction of support `M`. -/
theorem exists_monomialEigenfunction_iff_isMonomialMotif (G : KuramotoGraph V) (M : Finset V)
    (hα : ∀ j ∈ M, ∀ k ∈ M, |G.phaseLag j k| < Real.pi / 2) :
    (∃ (μ : V → ℝ) (lam : ℂ),
      (∀ j : V, μ j ≠ 0 ↔ j ∈ M) ∧ IsPhaseKoopmanEigenfunction G (phaseMonomial μ) lam) ↔
      IsMonomialMotif G M := by
  classical
  refine ⟨fun ⟨μ, _, hsupp, heig⟩ ↦ ?_, fun hmotif ↦ ?_⟩
  · obtain ⟨hpair, _⟩ := monomial_interaction_sum_const heig
    have hsource (j) (hj : j ∈ M) (k) (hk : k ∉ M) : G.weight j k = 0 := by
      have hx := hpair j k (fun h ↦ hk (h ▸ hj)) (G.phaseLag j k + Real.pi / 2)
      rw [show G.phaseLag j k + Real.pi / 2 - G.phaseLag j k = Real.pi / 2 by ring,
        Real.sin_pi_div_two, mul_one, not_not.mp ((not_iff_not.mpr (hsupp k)).mpr hk),
        zero_mul, zero_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_left ((hsupp j).mpr hj)
    have hsymm (j) (hj : j ∈ M) (k) (hk : k ∈ M) (hWkj : G.weight k j ≠ 0) :
        G.weight j k ≠ 0 := by
      by_cases hjk : j = k
      · exact hjk ▸ hWkj
      · have hx := hpair j k hjk (-G.phaseLag k j + Real.pi / 2)
        rw [show -G.phaseLag k j + Real.pi / 2 + G.phaseLag k j = Real.pi / 2 by ring,
          Real.sin_pi_div_two, mul_one] at hx
        exact right_ne_zero_of_mul (left_ne_zero_of_mul
          (hx.symm ▸ mul_ne_zero ((hsupp k).mpr hk) hWkj))
    have hskew (j) (hj : j ∈ M) (k) (hk : k ∈ M) (hjk : j ≠ k) (hWjk : G.weight j k ≠ 0) :
        G.phaseLag j k = -G.phaseLag k j := by
      have hx := hpair j k hjk (G.phaseLag j k)
      rw [sub_self, Real.sin_zero, mul_zero] at hx
      have hsin0 := (mul_eq_zero.mp hx.symm).resolve_left
        (mul_ne_zero ((hsupp k).mpr hk) (hsymm k hk j hj hWjk))
      have habs := (abs_add_le _ _).trans_lt
        ((add_lt_add (hα j hj k hk) (hα k hk j hj)).trans_eq (add_halves Real.pi))
      rcases lt_trichotomy (G.phaseLag j k + G.phaseLag k j) 0 with hlt | heq | hgt
      · have hp :=
          Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [(abs_lt.mp habs).1])
        rw [Real.sin_neg, hsin0] at hp; linarith
      · linarith
      · linarith [Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp habs).2]
    have hbal (j) (hj : j ∈ M) (k) (hk : k ∈ M) : μ j * G.weight j k = μ k * G.weight k j := by
      by_cases hjk : j = k
      · subst hjk; rfl
      · by_cases hWjk : G.weight j k = 0
        · simp [hWjk, show G.weight k j = 0 by by_contra hne; exact hsymm j hj k hk hne hWjk]
        · have hx := hpair j k hjk (G.phaseLag j k + Real.pi / 2)
          rwa [show G.phaseLag j k + Real.pi / 2 - G.phaseLag j k = Real.pi / 2 by ring,
            show G.phaseLag j k + Real.pi / 2 + G.phaseLag k j = Real.pi / 2 by
              linarith [hskew j hj k hk hjk hWjk], Real.sin_pi_div_two, mul_one, mul_one] at hx
    exact ⟨hsource, hsymm,
      cycle_balance_of_rowSymm G.weight M (fun j hj ↦ (hsupp j).mpr hj) hbal, hskew⟩
  · obtain ⟨hsupp, hbal⟩ :=
      constructRowSymmDiag_spec G.weight M hmotif.weight_symm_support hmotif.cycle_balance
    let μ := constructRowSymmDiag G.weight M
    refine ⟨μ, Complex.I * ∑ j : V, (μ j : ℂ) * (G.natFreq j : ℂ), hsupp, ?_⟩
    rw [isPhaseKoopmanEigenfunction_phaseMonomial_iff]; intro θ; congr 1
    have hsumM (q : V → ℝ) : (∑ j, μ j * q j) = ∑ j ∈ M, μ j * q j :=
      (Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ by
        dsimp only [μ]; rw [not_not.mp ((not_iff_not.mpr (hsupp j)).mpr hj), zero_mul]).symm
    have hreal : ∑ j, μ j * kuramotoPhaseVec G θ j = ∑ j, μ j * G.natFreq j := by
      have hexp (j) (hj : j ∈ M) : μ j * kuramotoPhaseVec G θ j = μ j * G.natFreq j +
          ∑ k ∈ M, μ j * G.weight j k * Real.sin (θ k - θ j - G.phaseLag j k) := by
        rw [kuramotoPhaseVec_apply, mul_add, Finset.mul_sum]; simp_rw [← mul_assoc]; congr 1
        exact (Finset.sum_subset (Finset.subset_univ M) fun k _ hk ↦ by
          simp [hmotif.source_out j hj k hk]).symm
      rw [hsumM, hsumM, Finset.sum_congr rfl hexp, Finset.sum_add_distrib,
        sum_skew_eq_zero M fun j hj k hk ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [G.diag_weight j]
          · by_cases hW : G.weight j k = 0
            · simp [hW, show G.weight k j = 0 by
                by_contra hne; exact hmotif.weight_symm_support j hj k hk hne hW]
            · rw [show θ k - θ j - G.phaseLag j k = -(θ j - θ k - G.phaseLag k j) by
                linarith [hmotif.phaseLag_skew j hj k hk hjk hW],
                Real.sin_neg, mul_neg, hbal j hj k hk], add_zero]
    exact_mod_cast hreal

end

/-! ### Conserved cross-ratios and `𝔰𝔩₂` Witt invariance -/

private theorem hasDerivAt_oscillatorCrossRatio_first {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) {z : V → ℂ} (hzcb : z c ≠ z b) (hzda : z d ≠ z a) :
    HasDerivAt (fun w : ℂ ↦ oscillatorCrossRatio a b c d (coordUpdate z a w))
      ((z d - z b) * (z c - z b) * (z c - z d) / ((z c - z b) * (z d - z a)) ^ 2) (z a) := by
  have hp : HasDerivAt (fun w : ℂ ↦ -(z d - z b) * w + z c * (z d - z b)) (-(z d - z b)) (z a) :=
    by simpa using ((hasDerivAt_id (z a)).const_mul (-(z d - z b))).add_const (z c * (z d - z b))
  have hq : HasDerivAt (fun w : ℂ ↦ -(z c - z b) * w + z d * (z c - z b)) (-(z c - z b)) (z a) :=
    by simpa using ((hasDerivAt_id (z a)).const_mul (-(z c - z b))).add_const (z d * (z c - z b))
  have hfun : (fun w : ℂ ↦ oscillatorCrossRatio a b c d (coordUpdate z a w)) = fun w : ℂ ↦
      (-(z d - z b) * w + z c * (z d - z b)) / (-(z c - z b) * w + z d * (z c - z b)) := by
    ext w; simp only [oscillatorCrossRatio_apply, coordUpdate_same, coordUpdate_ne _ _ hac.symm,
      coordUpdate_ne _ _ hab.symm, coordUpdate_ne _ _ had.symm]; ring
  have hD : -(z c - z b) * z a + z d * (z c - z b) ≠ 0 := by
    convert mul_ne_zero (sub_ne_zero.mpr hzcb) (sub_ne_zero.mpr hzda) using 1; ring
  rw [hfun]; convert hp.div hq hD using 1; ring

private theorem hasDerivAt_oscillatorCrossRatio_coord {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {z : V → ℂ} (hzcb : z c ≠ z b) (hzda : z d ≠ z a) (j : V) :
    HasDerivAt (fun w : ℂ ↦ oscillatorCrossRatio a b c d (coordUpdate z j w))
      (by
        classical
        let D := (z c - z b) * (z d - z a)
        exact if j = a then (z d - z b) * (z c - z b) * (z c - z d) / D ^ 2
        else if j = b then (z c - z a) * (z d - z a) * (z d - z c) / D ^ 2
        else if j = c then (z d - z b) * (z d - z a) * (z a - z b) / D ^ 2
        else if j = d then (z c - z a) * (z c - z b) * (z b - z a) / D ^ 2 else 0) (z j) := by
  classical
  by_cases hja : j = a
  · subst hja; simp only [↓reduceIte]
    exact hasDerivAt_oscillatorCrossRatio_first hab hac had hzcb hzda
  · by_cases hjb : j = b
    · subst hjb; simp only [hja, ↓reduceIte]
      rw [show (fun w ↦ oscillatorCrossRatio a j c d (coordUpdate z j w)) =
          fun w ↦ oscillatorCrossRatio j a d c (coordUpdate z j w) by
        ext w; rw [oscillatorCrossRatio_def, oscillatorCrossRatio_def, Field.crossRatio_swap_pairs]]
      convert hasDerivAt_oscillatorCrossRatio_first hab.symm hbd hbc hzda hzcb using 1; ring
    · by_cases hjc : j = c
      · subst hjc; simp only [hja, hjb, ↓reduceIte]
        rw [show (fun w ↦ oscillatorCrossRatio a b j d (coordUpdate z j w)) =
            fun w ↦ oscillatorCrossRatio j d a b (coordUpdate z j w) by
          ext w; rw [oscillatorCrossRatio_def, oscillatorCrossRatio_def, Field.crossRatio_reverse]]
        convert hasDerivAt_oscillatorCrossRatio_first hcd hac.symm hbc.symm hzda.symm hzcb.symm
          using 1; ring
      · by_cases hjd : j = d
        · subst hjd; simp only [hja, hjb, hjc, ↓reduceIte]
          rw [show (fun w ↦ oscillatorCrossRatio a b c j (coordUpdate z j w)) =
              fun w ↦ oscillatorCrossRatio j c b a (coordUpdate z j w) by
            ext w; rw [oscillatorCrossRatio_def, oscillatorCrossRatio_def,
              Field.crossRatio_swap_both]]
          convert hasDerivAt_oscillatorCrossRatio_first hcd.symm hbd.symm had.symm hzcb.symm
            hzda.symm using 1; ring
        · simp only [hja, hjb, hjc, hjd, ↓reduceIte]
          rw [show (fun w ↦ oscillatorCrossRatio a b c d (coordUpdate z j w)) =
            fun _ ↦ oscillatorCrossRatio a b c d z by
              ext w; simp [oscillatorCrossRatio_apply, coordUpdate_ne _ _ (Ne.symm hja),
                coordUpdate_ne _ _ (Ne.symm hjb), coordUpdate_ne _ _ (Ne.symm hjc),
                coordUpdate_ne _ _ (Ne.symm hjd)]]
          exact hasDerivAt_const (z j) _

private theorem sum_quadratic_deriv_oscillatorCrossRatio {C : Finset V} {a b c d : V}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {z : V → ℂ} (hzcb : z c ≠ z b) (hzda : z d ≠ z a)
    (c₀ c₁ c₂ : ℂ) : (∑ j ∈ C, (c₀ + c₁ * z j + c₂ * z j ^ 2) *
      deriv (fun w : ℂ ↦ oscillatorCrossRatio a b c d (coordUpdate z j w)) (z j)) = 0 := by
  classical
  have hderiv := fun j ↦
    (hasDerivAt_oscillatorCrossRatio_coord hab hac had hbc hbd hcd hzcb hzda j).deriv
  have hsub : ({a, b, c, d} : Finset V) ⊆ C := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton,
      hderiv a, hderiv b, hderiv c, hderiv d]
    simp only [↓reduceIte, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]; ring
  · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hderiv j]; simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]

/-- Invariance of `oscillatorCrossRatio a b c d` under `wittSubsetOp C (-1)`. -/
theorem wittSubsetOp_neg_one_oscillatorCrossRatio (C : Finset V) {a b c d : V}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {z : V → ℂ} (hzcb : z c ≠ z b) (hzda : z d ≠ z a) :
    wittSubsetOp C (-1) (oscillatorCrossRatio a b c d) z = 0 := by
  simpa [wittSubsetOp_apply, wittCoordOp_apply] using
    sum_quadratic_deriv_oscillatorCrossRatio ha hb hc hd hab hac had hbc hbd hcd hzcb hzda 1 0 0

/-- Invariance of `oscillatorCrossRatio a b c d` under `wittSubsetOp C 0`. -/
theorem wittSubsetOp_zero_oscillatorCrossRatio (C : Finset V) {a b c d : V}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {z : V → ℂ} (hzcb : z c ≠ z b) (hzda : z d ≠ z a) :
    wittSubsetOp C 0 (oscillatorCrossRatio a b c d) z = 0 := by
  simpa [wittSubsetOp_apply, wittCoordOp_apply] using
    sum_quadratic_deriv_oscillatorCrossRatio ha hb hc hd hab hac had hbc hbd hcd hzcb hzda 0 1 0

/-- Invariance of `oscillatorCrossRatio a b c d` under `wittSubsetOp C 1`. -/
theorem wittSubsetOp_one_oscillatorCrossRatio (C : Finset V) {a b c d : V}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {z : V → ℂ} (hzcb : z c ≠ z b) (hzda : z d ≠ z a) :
    wittSubsetOp C 1 (oscillatorCrossRatio a b c d) z = 0 := by
  simpa [wittSubsetOp_apply, wittCoordOp_apply, (by norm_num : (1 : ℤ) + 1 = 2), zpow_two] using
    sum_quadratic_deriv_oscillatorCrossRatio ha hb hc hd hab hac had hbc hbd hcd hzcb hzda 0 0 1

/-- Unit-circle identity `conj w * w ^ 2 = w` for `‖w‖ = 1`. -/
theorem conj_mul_sq_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : conj w * w ^ 2 = w := by
  have h1 : conj w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
  calc conj w * w ^ 2 = (conj w * w) * w := by ring
    _ = w := by rw [h1, one_mul]

section
variable [Fintype V]

/-- Pairwise interaction sum formula for `kuramotoComplexVec A z j`. -/
theorem kuramotoComplexVec_eq_sum (A : Matrix V V ℂ) (z : V → ℂ) (j : V) :
    kuramotoComplexVec A z j =
      ∑ k : V, (A j k * z k - conj (A j k) * conj (z k) * z j ^ 2) := by
  simp [kuramotoComplexVec_apply, kuramotoOrderField_apply, map_sum, Finset.sum_mul,
    Finset.sum_sub_distrib, mul_assoc]

/-- Coordinate derivative expansion of `koopmanGen A f z`. -/
theorem koopmanGen_eq_sum_kuramotoComplexVec (A : Matrix V V ℂ) (f : (V → ℂ) → ℂ) (z : V → ℂ) :
    koopmanGen A f z = ∑ j : V, kuramotoComplexVec A z j *
      deriv (fun w : ℂ ↦ f (coordUpdate z j w)) (z j) := by
  rw [koopmanGen_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kuramotoComplexVec_apply, wittCoordOp_apply, wittCoordOp_apply,
    show (-1 : ℤ) + 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, zpow_zero, zpow_two]
  ring

private theorem kuramotoComplexVec_torusPoint_eq (G : KuramotoGraph V) (θ : V → ℝ) (j : V) :
    kuramotoComplexVec (interactionMatrix G) (torusPoint θ) j =
      Complex.I * (kuramotoPhaseVec G θ j : ℂ) * torusPoint θ j := by
  classical
  rw [kuramotoComplexVec_eq_sum, kuramotoPhaseVec_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hdiag : interactionMatrix G j j * torusPoint θ j -
      conj (interactionMatrix G j j) * conj (torusPoint θ j) * torusPoint θ j ^ 2 =
      Complex.I * (G.natFreq j : ℂ) * torusPoint θ j := by
    rw [interactionMatrix_diag, mul_assoc _ (conj (torusPoint θ j)),
      conj_mul_sq_of_norm_eq_one (norm_torusPoint θ j)]; simp [div_eq_mul_inv, map_ofNat]; ring
  have herase : ∑ k ∈ Finset.univ.erase j,
      (interactionMatrix G j k * torusPoint θ k -
        conj (interactionMatrix G j k) * conj (torusPoint θ k) * torusPoint θ j ^ 2) =
      ∑ k : V, Complex.I * ((G.weight j k : ℂ) *
        (Real.sin (θ k - θ j - G.phaseLag j k) : ℂ)) * torusPoint θ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      show Complex.I * ((G.weight j j : ℂ) * (Real.sin (θ j - θ j - G.phaseLag j j) : ℂ)) *
        torusPoint θ j = 0 by simp [G.diag_weight j], zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    let Δθ : ℝ := θ k - θ j - G.phaseLag j k
    rw [interactionMatrix_offDiag G hjk, map_mul, map_mul, ← Complex.exp_conj,
      show conj (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat], Complex.conj_ofReal,
      show conj (-Complex.I * (G.phaseLag j k : ℂ)) = Complex.I * (G.phaseLag j k : ℂ) by simp]
    have h1 : Complex.exp (-Complex.I * (G.phaseLag j k : ℂ)) * torusPoint θ k =
        torusPoint θ j * Complex.exp ((Δθ : ℂ) * Complex.I) := by
      rw [torusPoint_apply, torusPoint_apply, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp [Δθ]; push_cast; ring
    have h2 : Complex.exp (Complex.I * (G.phaseLag j k : ℂ)) *
        conj (torusPoint θ k) * torusPoint θ j ^ 2 =
        torusPoint θ j * Complex.exp (((-Δθ : ℝ) : ℂ) * Complex.I) := by
      rw [conj_torusPoint, torusPoint_apply, sq, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [Δθ]; push_cast; ring
    have hsin : Complex.exp ((Δθ : ℂ) * Complex.I) -
        Complex.exp (((-Δθ : ℝ) : ℂ) * Complex.I) = 2 * Complex.I * (Real.sin Δθ : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast; simp; ring
    linear_combination (1 / 2 : ℂ) * (G.weight j k : ℂ) * h1 -
      (1 / 2 : ℂ) * (G.weight j k : ℂ) * h2 +
      (1 / 2 : ℂ) * (G.weight j k : ℂ) * torusPoint θ j * hsin
  rw [hdiag, herase]; push_cast
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]

private theorem phaseKoopmanGen_comp_torusPoint_eq (G : KuramotoGraph V) (f : (V → ℂ) → ℂ)
    (θ : V → ℝ) (hf : ∀ j : V, DifferentiableAt ℂ
      (fun w : ℂ ↦ f (coordUpdate (torusPoint θ) j w)) (torusPoint θ j)) :
    phaseKoopmanGen G (f ∘ torusPoint) θ = koopmanGen (interactionMatrix G) f (torusPoint θ) := by
  rw [phaseKoopmanGen_apply, koopmanGen_eq_sum_kuramotoComplexVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (torusPoint θ j * Complex.I) (θ j) := by
    simpa [torusPoint_apply] using (((hasDerivAt_id (θ j)).ofReal_comp).const_mul Complex.I).cexp
  have hcomp := HasDerivAt.scomp_of_eq (θ j) (hf j).hasDerivAt hexp (torusPoint_apply θ j)
  have hfun : (fun s : ℝ ↦ (f ∘ torusPoint) (coordUpdate θ j s)) =
      (fun w : ℂ ↦ f (coordUpdate (torusPoint θ) j w)) ∘
        (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) := by
    ext s; simp [Function.comp_apply, torusPoint_coordUpdate]
  rw [hfun, hcomp.deriv, smul_eq_mul, kuramotoComplexVec_torusPoint_eq]; ring

/-- Separated complex Kuramoto vector field on any motif satisfying `IsCrossRatioMotif`. -/
theorem IsCrossRatioMotif.kuramotoComplexVec_eq {G : KuramotoGraph V} {C : Finset V} {𝒜 : V → ℂ}
    (hm : IsCrossRatioMotif (interactionMatrix G) G.natFreq C 𝒜) {j ℓ : V} (hj : j ∈ C)
    (hℓ : ℓ ∈ C) {z : V → ℂ} (hzj : ‖z j‖ = 1) :
    kuramotoComplexVec (interactionMatrix G) z j =
      Complex.I * ((G.natFreq ℓ - 2 * (𝒜 ℓ).im : ℝ) : ℂ) * z j +
        ∑ k : V, (𝒜 k * z k - conj (𝒜 k) * conj (z k) * z j ^ 2) := by
  classical
  let Ω : ℝ := G.natFreq ℓ - 2 * (𝒜 ℓ).im
  have hωj : G.natFreq j = Ω + 2 * (𝒜 j).im := by linarith [hm.shifted_freq_eq j hj ℓ hℓ]
  rw [kuramotoComplexVec_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hdiag : interactionMatrix G j j * z j -
      conj (interactionMatrix G j j) * conj (z j) * z j ^ 2 =
      Complex.I * (Ω : ℂ) * z j + (𝒜 j * z j - conj (𝒜 j) * conj (z j) * z j ^ 2) := by
    rw [interactionMatrix_diag, mul_assoc _ (conj (z j)), conj_mul_sq_of_norm_eq_one hzj, hωj,
      mul_assoc _ (conj (z j)), conj_mul_sq_of_norm_eq_one hzj]
    have him : 2 * Complex.I * ((𝒜 j).im : ℂ) = 𝒜 j - conj (𝒜 j) :=
      Complex.ext (by simp) (by simp; ring)
    push_cast
    calc (Complex.I * ((Ω : ℂ) + 2 * ((𝒜 j).im : ℂ)) / 2) * z j -
          conj (Complex.I * ((Ω : ℂ) + 2 * ((𝒜 j).im : ℂ)) / 2) * z j =
        Complex.I * (Ω : ℂ) * z j + (2 * Complex.I * ((𝒜 j).im : ℂ)) * z j := by
          simp [div_eq_mul_inv, map_ofNat]; ring
      _ = Complex.I * (Ω : ℂ) * z j + (𝒜 j * z j - conj (𝒜 j) * z j) := by rw [him]; ring
  have herase : ∑ k ∈ Finset.univ.erase j,
      (interactionMatrix G j k * z k - conj (interactionMatrix G j k) * conj (z k) * z j ^ 2) =
      ∑ k ∈ Finset.univ.erase j, (𝒜 k * z k - conj (𝒜 k) * conj (z k) * z j ^ 2) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkj : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [if hkC : k ∈ C then hm.internal_coupling j hj k hkC hkj
        else hm.external_coupling j hj k hkC]
  rw [hdiag, herase, add_assoc]; congr 1
  exact Finset.add_sum_erase Finset.univ
    (fun k ↦ 𝒜 k * z k - conj (𝒜 k) * conj (z k) * z j ^ 2) (Finset.mem_univ j)

end

private theorem isCrossRatioMotif_of_quadruple [DecidableEq V] {A : Matrix V V ℂ} {ω : V → ℝ}
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hq : IsCrossRatioQuadruple A ω a b c d) :
    ∃ 𝒜 : V → ℂ, IsCrossRatioMotif A ω ({a, b, c, d} : Finset V) 𝒜 := by
  let 𝒜 : V → ℂ := fun k ↦ if k = a then A b a else A a k
  have hA (j) (hj : j ∈ ({a, b, c, d} : Finset V)) (k) (hjk : j ≠ k) : A j k = 𝒜 k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    by_cases hka : k = a
    · subst hka; simp only [𝒜, ↓reduceIte]
      rcases hj with rfl | rfl | rfl | rfl
      · exact absurd rfl hjk
      · rfl
      · exact hq.out_a.1.symm
      · exact (hq.out_a.1.trans hq.out_a.2).symm
    · simp only [𝒜, hka, ↓reduceIte]
      rcases hj with rfl | rfl | rfl | rfl
      · rfl
      · by_cases hkb : k = j; · exact absurd hkb.symm hjk
        by_cases hkc : k = c; · subst hkc; exact hq.out_c.1.symm
        by_cases hkd : k = d; · subst hkd; exact hq.out_d.1.symm
        exact (hq.incoming_ext k hka hkb hkc hkd).1.symm
      · by_cases hkb : k = b; · subst hkb; exact hq.out_b.1.symm
        by_cases hkc : k = j; · exact absurd hkc.symm hjk
        by_cases hkd : k = d; · subst hkd; exact (hq.out_d.1.trans hq.out_d.2).symm
        have he := hq.incoming_ext k hka hkb hkc hkd; exact (he.1.trans he.2.1).symm
      · by_cases hkb : k = b; · subst hkb; exact (hq.out_b.1.trans hq.out_b.2).symm
        by_cases hkc : k = c; · subst hkc; exact (hq.out_c.1.trans hq.out_c.2).symm
        by_cases hkd : k = j; · exact absurd hkd.symm hjk
        have he := hq.incoming_ext k hka hkb hkc hkd
        exact ((he.1.trans he.2.1).trans he.2.2).symm
  have hfreq (u) (hu : u ∈ ({a, b, c, d} : Finset V)) :
      ω u - 2 * (𝒜 u).im = ω a - 2 * (𝒜 a).im := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rfl
    · simp only [𝒜, hab.symm, ↓reduceIte]; exact hq.shifted_freq.1.symm
    · simp only [𝒜, hac.symm, ↓reduceIte]; linarith [hq.shifted_freq.1, hq.shifted_freq.2.1]
    · simp only [𝒜, had.symm, ↓reduceIte]
      linarith [hq.shifted_freq.1, hq.shifted_freq.2.1, hq.shifted_freq.2.2]
  exact ⟨𝒜,
    { internal_coupling := fun j hj k _ hjk ↦ hA j hj k hjk
      external_coupling := fun j hj k hk ↦ hA j hj k fun h ↦ hk (h ▸ hj)
      shifted_freq_eq := fun j hj k hk ↦ (hfreq j hj).trans (hfreq k hk).symm }⟩

section
variable [Fintype V]

private def CrossRatioConserved (G : KuramotoGraph V) (a b c d : V) : Prop :=
  ∀ θ : V → ℝ, torusPoint θ a ≠ torusPoint θ b → torusPoint θ a ≠ torusPoint θ c →
    torusPoint θ a ≠ torusPoint θ d → torusPoint θ b ≠ torusPoint θ c →
    torusPoint θ b ≠ torusPoint θ d → torusPoint θ c ≠ torusPoint θ d →
    phaseKoopmanGen G (oscillatorCrossRatio a b c d ∘ torusPoint) θ = 0

private theorem crossRatioConserved_of_map {G : KuramotoGraph V}
    {a b c d a' b' c' d' : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d')
    (hbc' : b' ≠ c') (hbd' : b' ≠ d') (hcd' : c' ≠ d') (g : ℂ → ℂ)
    (hdiff : ∀ θ : V → ℝ,
      torusPoint θ a ≠ torusPoint θ b → torusPoint θ a ≠ torusPoint θ c →
      torusPoint θ a ≠ torusPoint θ d → torusPoint θ b ≠ torusPoint θ c →
      torusPoint θ b ≠ torusPoint θ d → torusPoint θ c ≠ torusPoint θ d →
      DifferentiableAt ℂ g (oscillatorCrossRatio a b c d (torusPoint θ)) ∧
      ∀ j : V, ∀ᶠ w in nhds (torusPoint θ j),
        oscillatorCrossRatio a' b' c' d' (coordUpdate (torusPoint θ) j w) =
          g (oscillatorCrossRatio a b c d (coordUpdate (torusPoint θ) j w)))
    (hperm : ∀ θ : V → ℝ,
      torusPoint θ a' ≠ torusPoint θ b' → torusPoint θ a' ≠ torusPoint θ c' →
      torusPoint θ a' ≠ torusPoint θ d' → torusPoint θ b' ≠ torusPoint θ c' →
      torusPoint θ b' ≠ torusPoint θ d' → torusPoint θ c' ≠ torusPoint θ d' →
      torusPoint θ a ≠ torusPoint θ b ∧ torusPoint θ a ≠ torusPoint θ c ∧
      torusPoint θ a ≠ torusPoint θ d ∧ torusPoint θ b ≠ torusPoint θ c ∧
      torusPoint θ b ≠ torusPoint θ d ∧ torusPoint θ c ≠ torusPoint θ d)
    (h : CrossRatioConserved G a b c d) : CrossRatioConserved G a' b' c' d' := by
  intro θ h1 h2 h3 h4 h5 h6
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := hperm θ h1 h2 h3 h4 h5 h6
  obtain ⟨hg, hev⟩ := hdiff θ ha1 ha2 ha3 ha4 ha5 ha6
  have h0 := h θ ha1 ha2 ha3 ha4 ha5 ha6
  have hd1 := fun j ↦ (hasDerivAt_oscillatorCrossRatio_coord hab hac had hbc hbd hcd
    ha4.symm ha3.symm j).differentiableAt
  have hd2 := fun j ↦ (hasDerivAt_oscillatorCrossRatio_coord hab' hac' had' hbc' hbd' hcd'
    h4.symm h3.symm j).differentiableAt
  rw [phaseKoopmanGen_comp_torusPoint_eq G _ θ hd1, koopmanGen_eq_sum_kuramotoComplexVec] at h0
  rw [phaseKoopmanGen_comp_torusPoint_eq G _ θ hd2, koopmanGen_eq_sum_kuramotoComplexVec]
  let z := torusPoint θ
  have hterm (j : V) :
      deriv (fun w ↦ oscillatorCrossRatio a' b' c' d' (coordUpdate z j w)) (z j) =
      deriv g (oscillatorCrossRatio a b c d z) *
        deriv (fun w ↦ oscillatorCrossRatio a b c d (coordUpdate z j w)) (z j) := by
    rw [Filter.EventuallyEq.deriv_eq (hev j)]
    have hg' : HasDerivAt g (deriv g (oscillatorCrossRatio a b c d z))
        (oscillatorCrossRatio a b c d (coordUpdate z j (z j))) := by
      rw [coordUpdate_self]; exact hg.hasDerivAt
    exact (hg'.comp (z j) (hd1 j).hasDerivAt).deriv
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [hterm j, mul_left_comm], ← Finset.mul_sum, h0,
    mul_zero]

private theorem crossRatioConserved_swap12 {G : KuramotoGraph V}
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h : CrossRatioConserved G a b c d) : CrossRatioConserved G b a c d :=
  crossRatioConserved_of_map hab hac had hbc hbd hcd hab.symm hbc hbd hac had hcd Inv.inv
    (fun θ _ hac' had' hbc' hbd' _ ↦ ⟨differentiableAt_inv (by
        rw [oscillatorCrossRatio_apply]
        exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac'.symm) (sub_ne_zero.mpr hbd'.symm))
          (mul_ne_zero (sub_ne_zero.mpr hbc'.symm) (sub_ne_zero.mpr had'.symm))),
      fun j ↦ Filter.Eventually.of_forall fun w ↦ by
        rw [oscillatorCrossRatio_def, oscillatorCrossRatio_def,
          Field.crossRatio_swap_first_third]⟩)
    (fun _ hba hbc' hbd' hac' had' hcd' ↦ ⟨hba.symm, hac', had', hbc', hbd', hcd'⟩) h

private theorem crossRatioConserved_swap34 {G : KuramotoGraph V}
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h : CrossRatioConserved G a b c d) : CrossRatioConserved G a b d c := by
  have h1 := crossRatioConserved_swap12 hab hac had hbc hbd hcd h
  intro θ hab' had' hac' hbd' hbc' hdc'
  rw [show oscillatorCrossRatio a b d c = oscillatorCrossRatio b a c d by
    ext z; rw [oscillatorCrossRatio_def, oscillatorCrossRatio_def, Field.crossRatio_swap_pairs]]
  exact h1 θ hab'.symm hbc' hbd' hac' had' hdc'.symm

private theorem crossRatioConserved_swap23 {G : KuramotoGraph V}
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h : CrossRatioConserved G a b c d) : CrossRatioConserved G a c b d := by
  classical
  refine crossRatioConserved_of_map hab hac had hbc hbd hcd hac hab had hbc.symm hcd hbd (1 - ·)
    (fun θ _ _ had' hbc' _ _ ↦ ⟨(differentiableAt_const 1).sub differentiableAt_id, fun j ↦ by
      have hcont (x : V) : ContinuousAt (fun w ↦ coordUpdate (torusPoint θ) j w x)
          (torusPoint θ j) := by
        by_cases hx : x = j
        · subst hx; simp only [coordUpdate_same]; exact continuousAt_id
        · simp only [coordUpdate_ne _ _ hx]; exact continuousAt_const
      filter_upwards [((hcont d).sub (hcont a)).eventually_ne
          (by dsimp only [Pi.sub_apply]; rw [coordUpdate_self]; exact sub_ne_zero.mpr had'.symm),
        ((hcont c).sub (hcont b)).eventually_ne
          (by dsimp only [Pi.sub_apply]; rw [coordUpdate_self]; exact sub_ne_zero.mpr hbc'.symm)]
        with w hda hcb
      rw [oscillatorCrossRatio_def, oscillatorCrossRatio_def]
      exact Field.crossRatio_swap_third_fourth (sub_ne_zero.mp hda) (sub_ne_zero.mp hcb)⟩)
    (fun _ hac' hab' had' hcb' hcd' hbd' ↦ ⟨hab', hac', had', hcb'.symm, hbd', hcd'⟩) h

omit [Fintype V] in
private theorem torusPoint_re_im (θ : V → ℝ) (j : V) :
    (torusPoint θ j).re = Real.cos (θ j) ∧ (torusPoint θ j).im = Real.sin (θ j) := by
  rw [torusPoint_apply, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im]; exact ⟨by ring, by ring⟩

private theorem crossRatioConserved_pair_ac {G : KuramotoGraph V}
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h : CrossRatioConserved G a b c d) :
    (∀ k : V, k ≠ a → k ≠ c → interactionMatrix G c k = interactionMatrix G a k) ∧
      G.natFreq c - 2 * (interactionMatrix G a c).im =
        G.natFreq a - 2 * (interactionMatrix G c a).im := by
  classical
  let A := interactionMatrix G
  let P (φ : V → ℝ) : ℂ :=
    let z := torusPoint φ; let v := kuramotoComplexVec A z
    v a * (z d - z b) * (z c - z b) * (z c - z d) +
      v b * (z c - z a) * (z d - z a) * (z d - z c) +
      v c * (z d - z b) * (z d - z a) * (z a - z b) +
      v d * (z c - z a) * (z c - z b) * (z b - z a)
  have hP0 (φ : V → ℝ) (hab' : torusPoint φ a ≠ torusPoint φ b)
      (hac' : torusPoint φ a ≠ torusPoint φ c) (had' : torusPoint φ a ≠ torusPoint φ d)
      (hbc' : torusPoint φ b ≠ torusPoint φ c) (hbd' : torusPoint φ b ≠ torusPoint φ d)
      (hcd' : torusPoint φ c ≠ torusPoint φ d) : P φ = 0 := by
    let z := torusPoint φ; have h0 := h φ hab' hac' had' hbc' hbd' hcd'
    have hderiv := fun j ↦
      (hasDerivAt_oscillatorCrossRatio_coord hab hac had hbc hbd hcd hbc'.symm had'.symm j).deriv
    rw [phaseKoopmanGen_comp_torusPoint_eq G _ φ fun j ↦
      (hasDerivAt_oscillatorCrossRatio_coord hab hac had hbc hbd hcd
        hbc'.symm had'.symm j).differentiableAt, koopmanGen_eq_sum_kuramotoComplexVec] at h0
    have hsum4 : (∑ j, kuramotoComplexVec A z j *
        deriv (fun w ↦ oscillatorCrossRatio a b c d (coordUpdate z j w)) (z j)) =
        ∑ j ∈ ({a, b, c, d} : Finset V), kuramotoComplexVec A z j *
          deriv (fun w ↦ oscillatorCrossRatio a b c d (coordUpdate z j w)) (z j) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hderiv j]; simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
    rw [hsum4, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton, hderiv a, hderiv b, hderiv c, hderiv d] at h0
    simp only [↓reduceIte, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] at h0
    have hcb : z c - z b ≠ 0 := sub_ne_zero.mpr hbc'.symm
    have hda : z d - z a ≠ 0 := sub_ne_zero.mpr had'.symm
    have h0' : P φ / ((z c - z b) * (z d - z a)) ^ 2 = 0 := by
      rw [← h0]; dsimp [P, z]; field_simp [hcb, hda]; ring
    exact (div_eq_zero_iff.mp h0').resolve_right (pow_ne_zero 2 (mul_ne_zero hcb hda))
  have hcoincide (θ₀ : V → ℝ) (ha0 : θ₀ a = 0) (hc0 : θ₀ c = 0)
      (hb1 : torusPoint θ₀ b ≠ 1) (hd1 : torusPoint θ₀ d ≠ 1)
      (hbd0 : torusPoint θ₀ b ≠ torusPoint θ₀ d) :
      kuramotoComplexVec A (torusPoint θ₀) c = kuramotoComplexVec A (torusPoint θ₀) a := by
    let Q (w : ℂ) : ℂ :=
      let z := coordUpdate (torusPoint θ₀) a w; let v := kuramotoComplexVec A z
      v a * (z d - z b) * (z c - z b) * (z c - z d) +
        v b * (z c - z a) * (z d - z a) * (z d - z c) +
        v c * (z d - z b) * (z d - z a) * (z a - z b) +
        v d * (z c - z a) * (z c - z b) * (z b - z a)
    have hQ_eq (r : ℝ) : Q (Complex.exp (Complex.I * (r : ℂ))) = P (coordUpdate θ₀ a r) := by
      simp only [Q, P, torusPoint_coordUpdate]
    have hQ_cont : Continuous fun r : ℝ ↦ Q (Complex.exp (Complex.I * (r : ℂ))) := by
      have hcoord (j : V) : Continuous fun r : ℝ ↦
          coordUpdate (torusPoint θ₀) a (Complex.exp (Complex.I * (r : ℂ))) j := by
        by_cases hja : j = a
        · subst hja; simp only [coordUpdate_same]; fun_prop
        · simp only [coordUpdate_ne _ _ hja]; exact continuous_const
      have hv (j : V) : Continuous fun r : ℝ ↦
          kuramotoComplexVec A (coordUpdate (torusPoint θ₀) a (Complex.exp (Complex.I * (r : ℂ))))
            j := by
        simp only [kuramotoComplexVec_apply, kuramotoOrderField_apply]
        have h1 : Continuous fun r : ℝ ↦ ∑ k : V,
            A j k * coordUpdate (torusPoint θ₀) a (Complex.exp (Complex.I * (r : ℂ))) k := by
          fun_prop
        exact h1.sub ((Complex.continuous_conj.comp h1).mul ((hcoord j).pow 2))
      dsimp only [Q]; fun_prop
    have hza1 : torusPoint θ₀ a = 1 := by simp [torusPoint_apply, ha0]
    have hzc1 : torusPoint θ₀ c = 1 := by simp [torusPoint_apply, hc0]
    have hza_tend : Filter.Tendsto (fun r : ℝ ↦ torusPoint (coordUpdate θ₀ a r) a)
        (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhds 1) := by
      have hcont : Continuous fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ)) := by fun_prop
      simpa [torusPoint_apply] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 Real.pi)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo Real.pi_pos.ne ▸ ⟨le_rfl, Real.pi_pos.le⟩)
    have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioo 0 Real.pi), P (coordUpdate θ₀ a r) = 0 := by
      filter_upwards [self_mem_nhdsWithin, hza_tend.eventually_ne hb1.symm,
        hza_tend.eventually_ne hd1.symm] with r hr hb hd
      have ha_ne_1 : torusPoint (coordUpdate θ₀ a r) a ≠ 1 := fun h1 ↦ by
        have him := congr_arg Complex.im h1
        rw [(torusPoint_re_im _ a).2, coordUpdate_same, Complex.one_im] at him
        linarith [Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2]
      have hzb : torusPoint (coordUpdate θ₀ a r) b = torusPoint θ₀ b := by
        simp [torusPoint_apply, coordUpdate_ne _ _ hab.symm]
      have hzc : torusPoint (coordUpdate θ₀ a r) c = 1 := by
        simp [torusPoint_apply, coordUpdate_ne _ _ hac.symm, hc0]
      have hzd : torusPoint (coordUpdate θ₀ a r) d = torusPoint θ₀ d := by
        simp [torusPoint_apply, coordUpdate_ne _ _ had.symm]
      exact hP0 _ (hzb ▸ hb) (hzc ▸ ha_ne_1) (hzd ▸ hd) (hzb ▸ hzc ▸ hb1) (hzb ▸ hzd ▸ hbd0)
        (hzc ▸ hzd ▸ hd1.symm)
    have hP0_lim : P θ₀ = 0 := by
      have hQ1 : Q 1 = P θ₀ := by dsimp [Q, P]; rw [← hza1, coordUpdate_self]
      have ht : Filter.Tendsto (fun r : ℝ ↦ P (coordUpdate θ₀ a r))
          (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhds (P θ₀)) := by
        simpa only [hQ_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hQ1] using
          (hQ_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 Real.pi))
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm))
    have hfac :
        (kuramotoComplexVec A (torusPoint θ₀) a - kuramotoComplexVec A (torusPoint θ₀) c) *
        ((torusPoint θ₀ d - torusPoint θ₀ b) * (torusPoint θ₀ c - torusPoint θ₀ b) *
        (torusPoint θ₀ c - torusPoint θ₀ d)) = 0 := by
      rw [← hP0_lim]; dsimp [P]; rw [hza1, hzc1]; ring
    have hnz : (torusPoint θ₀ d - torusPoint θ₀ b) * (torusPoint θ₀ c - torusPoint θ₀ b) *
        (torusPoint θ₀ c - torusPoint θ₀ d) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hbd0.symm)
        (sub_ne_zero.mpr (hzc1 ▸ hb1.symm))) (sub_ne_zero.mpr (hzc1 ▸ hd1.symm))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hnz)).symm
  let Δ : V → ℂ := fun r ↦ A c r - A a r
  have hdiff_sum (θ₀ : V → ℝ) (ha0 : θ₀ a = 0) (hc0 : θ₀ c = 0)
      (hb1 : torusPoint θ₀ b ≠ 1) (hd1 : torusPoint θ₀ d ≠ 1)
      (hbd0 : torusPoint θ₀ b ≠ torusPoint θ₀ d) :
      ∑ r, (Δ r * torusPoint θ₀ r - conj (Δ r) * conj (torusPoint θ₀ r)) = 0 := by
    have hv := sub_eq_zero.mpr (hcoincide θ₀ ha0 hc0 hb1 hd1 hbd0)
    rw [kuramotoComplexVec_eq_sum, kuramotoComplexVec_eq_sum,
      show torusPoint θ₀ c = 1 by simp [torusPoint_apply, hc0],
      show torusPoint θ₀ a = 1 by simp [torusPoint_apply, ha0], ← Finset.sum_sub_distrib] at hv
    rw [← hv]; refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [Δ, map_sub]; ring
  have ne_im {z w : ℂ} (h : z.im ≠ w.im) : z ≠ w := fun e ↦ h (congr_arg Complex.im e)
  let θ_ref := coordUpdate (coordUpdate (fun _ : V ↦ (0 : ℝ)) b Real.pi) d (-Real.pi / 2)
  have href_a : θ_ref a = 0 := by simp [θ_ref, coordUpdate_ne _ _ had, coordUpdate_ne _ _ hab]
  have href_c : θ_ref c = 0 := by
    simp [θ_ref, coordUpdate_ne _ _ hcd, coordUpdate_ne _ _ hbc.symm]
  have href_b : (torusPoint θ_ref b).re = -1 ∧ (torusPoint θ_ref b).im = 0 := by
    rw [(torusPoint_re_im _ b).1, (torusPoint_re_im _ b).2]; simp [θ_ref, coordUpdate_ne _ _ hbd]
  have href_d : (torusPoint θ_ref d).im = -1 := by
    rw [(torusPoint_re_im _ d).2]; simp [θ_ref, neg_div]
  have hvalid (k : V) (hka : k ≠ a) (hkc : k ≠ c) (s : ℝ) (hs : 0 < Real.sin s) :
      let θ := coordUpdate θ_ref k s
      θ a = 0 ∧ θ c = 0 ∧ torusPoint θ b ≠ 1 ∧ torusPoint θ d ≠ 1 ∧
        torusPoint θ b ≠ torusPoint θ d := by
    dsimp only
    have hdim : (torusPoint (coordUpdate θ_ref k s) d).im = if k = d then Real.sin s else -1 := by
      rw [(torusPoint_re_im _ d).2]; by_cases hkd : k = d
      · subst hkd; simp
      · simp [θ_ref, hkd, coordUpdate_ne _ _ (Ne.symm hkd), neg_div]
    have hd1 : torusPoint (coordUpdate θ_ref k s) d ≠ 1 :=
      ne_im (by rw [hdim, Complex.one_im]; split_ifs <;> linarith)
    refine ⟨by simp [coordUpdate_ne _ _ hka.symm, href_a],
      by simp [coordUpdate_ne _ _ hkc.symm, href_c], ?_, hd1, ?_⟩
    · by_cases hkb : k = b
      · subst hkb; exact ne_im (by
          rw [(torusPoint_re_im _ k).2, coordUpdate_same, Complex.one_im]; linarith)
      · exact fun e ↦ by
          have hre := congr_arg Complex.re e
          rw [(torusPoint_re_im _ b).1, coordUpdate_ne _ _ (Ne.symm hkb),
            ← (torusPoint_re_im _ b).1, href_b.1, Complex.one_re] at hre
          norm_num at hre
    · by_cases hkb : k = b
      · subst hkb; exact ne_im (by
          rw [(torusPoint_re_im _ k).2, coordUpdate_same, hdim]; split_ifs with h
          · exact absurd h hbd
          · linarith)
      · exact ne_im (by
          rw [(torusPoint_re_im _ b).2, coordUpdate_ne _ _ (Ne.symm hkb),
            ← (torusPoint_re_im _ b).2, href_b.2, hdim]; split_ifs <;> linarith)
  have hall_out (k : V) (hka : k ≠ a) (hkc : k ≠ c) : Δ k = 0 := by
    have him_eq (s₁ s₂ : ℝ) (hs₁ : 0 < Real.sin s₁) (hs₂ : 0 < Real.sin s₂) :
        (Δ k * (torusPoint (coordUpdate θ_ref k s₁) k -
          torusPoint (coordUpdate θ_ref k s₂) k)).im = 0 := by
      obtain ⟨ha1, hc1, hb1, hd1, hbd1⟩ := hvalid k hka hkc s₁ hs₁
      obtain ⟨ha2, hc2, hb2, hd2, hbd2⟩ := hvalid k hka hkc s₂ hs₂
      have hsub := sub_eq_zero.mpr
        ((hdiff_sum _ ha1 hc1 hb1 hd1 hbd1).trans (hdiff_sum _ ha2 hc2 hb2 hd2 hbd2).symm)
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Finset.sum_eq_zero fun r hr ↦ by
          simp [torusPoint_apply, coordUpdate_ne _ _ (Finset.ne_of_mem_erase hr)],
        add_zero] at hsub
      have him := congr_arg Complex.im hsub
      simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.zero_im] at him
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im]; linarith
    have hs6 : 0 < Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
    have him0 : (Δ k).im = 0 := by
      have h1 := him_eq (Real.pi / 6) (Real.pi - Real.pi / 6) hs6 (by rwa [Real.sin_pi_sub])
      have hdiff : torusPoint (coordUpdate θ_ref k (Real.pi / 6)) k -
          torusPoint (coordUpdate θ_ref k (Real.pi - Real.pi / 6)) k =
          (2 * Real.cos (Real.pi / 6) : ℝ) := by
        apply Complex.ext
        · rw [Complex.sub_re, (torusPoint_re_im _ k).1, (torusPoint_re_im _ k).1,
            coordUpdate_same, coordUpdate_same, Real.cos_pi_sub, Complex.ofReal_re]; ring
        · rw [Complex.sub_im, (torusPoint_re_im _ k).2, (torusPoint_re_im _ k).2,
            coordUpdate_same, coordUpdate_same, Real.sin_pi_sub, Complex.ofReal_im, sub_self]
      rw [hdiff, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h1
      have hcos : 0 < Real.cos (Real.pi / 6) := by rw [Real.cos_pi_div_six]; positivity
      exact (mul_eq_zero.mp h1).resolve_right (by positivity)
    have hre0 : (Δ k).re = 0 := by
      have h2 := him_eq (Real.pi / 2) (Real.pi / 6) (by rw [Real.sin_pi_div_two]; norm_num) hs6
      have hre : (torusPoint (coordUpdate θ_ref k (Real.pi / 2)) k -
          torusPoint (coordUpdate θ_ref k (Real.pi / 6)) k).im = 1 / 2 := by
        rw [Complex.sub_im, (torusPoint_re_im _ k).2, (torusPoint_re_im _ k).2, coordUpdate_same,
          coordUpdate_same, Real.sin_pi_div_two, Real.sin_pi_div_six]; norm_num
      rw [Complex.mul_im, him0, zero_mul, add_zero, hre] at h2; linarith
    exact Complex.ext hre0 him0
  refine ⟨fun k hka hkc ↦ sub_eq_zero.mp (hall_out k hka hkc), ?_⟩
  have href := hdiff_sum θ_ref href_a href_c
    (fun e ↦ by
      have := congr_arg Complex.re e; rw [href_b.1, Complex.one_re] at this; norm_num at this)
    (ne_im (by rw [href_d, Complex.one_im]; norm_num))
    (ne_im (by rw [href_b.2, href_d]; norm_num))
  have hsum_ac : (∑ r, (Δ r * torusPoint θ_ref r - conj (Δ r) * conj (torusPoint θ_ref r))) =
      (Δ a - conj (Δ a)) + (Δ c - conj (Δ c)) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({a, c} : Finset V))]
    · rw [Finset.sum_insert (by simp [hac]), Finset.sum_singleton,
        show torusPoint θ_ref a = 1 by simp [torusPoint_apply, href_a],
        show torusPoint θ_ref c = 1 by simp [torusPoint_apply, href_c]]; simp
    · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [hall_out r hr.1 hr.2]
  rw [hsum_ac] at href
  have him := congr_arg Complex.im href
  have hAa : (A a a).im = G.natFreq a / 2 := by simp [A, interactionMatrix_diag]
  have hAc : (A c c).im = G.natFreq c / 2 := by simp [A, interactionMatrix_diag]
  simp only [Δ, Complex.add_im, Complex.sub_im, Complex.conj_im, Complex.zero_im, hAa, hAc] at him
  linarith

/-- Necessary and sufficient structural characterization for the cross-ratio of four pairwise
distinct oscillators `a, b, c, d` to be conserved along the Kuramoto flow on `𝕋^V`. -/
theorem conserved_oscillatorCrossRatio_iff_isCrossRatioQuadruple (G : KuramotoGraph V) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∀ θ : V → ℝ,
      torusPoint θ a ≠ torusPoint θ b → torusPoint θ a ≠ torusPoint θ c →
      torusPoint θ a ≠ torusPoint θ d → torusPoint θ b ≠ torusPoint θ c →
      torusPoint θ b ≠ torusPoint θ d → torusPoint θ c ≠ torusPoint θ d →
      phaseKoopmanGen G (oscillatorCrossRatio a b c d ∘ torusPoint) θ = 0) ↔
      IsCrossRatioQuadruple (interactionMatrix G) G.natFreq a b c d := by
  classical
  refine ⟨fun h ↦ ?_, fun hq θ hab' hac' had' hbc' hbd' hcd' ↦ ?_⟩
  · have h_abcd := crossRatioConserved_pair_ac hab hac had hbc hbd hcd h
    have h_acbd := crossRatioConserved_pair_ac hac hab had hbc.symm hcd hbd
      (crossRatioConserved_swap23 hab hac had hbc hbd hcd h)
    have h_abdc := crossRatioConserved_pair_ac hab had hac hbd hbc hcd.symm
      (crossRatioConserved_swap34 hab hac had hbc hbd hcd h)
    have h_bacd := crossRatioConserved_pair_ac hab.symm hbc hbd hac had hcd
      (crossRatioConserved_swap12 hab hac had hbc hbd hcd h)
    have h_badc := crossRatioConserved_pair_ac hab.symm hbd hbc had hac hcd.symm
      (crossRatioConserved_swap34 hab.symm hbc hbd hac had hcd
        (crossRatioConserved_swap12 hab hac had hbc hbd hcd h))
    have hca := h_bacd.1 a hab hac
    have hda := h_badc.1 a hab had
    exact
      { out_a := ⟨hca.symm, hca.trans hda.symm⟩
        out_b := ⟨(h_abcd.1 b hab.symm hbc).symm,
          (h_abcd.1 b hab.symm hbc).trans (h_abdc.1 b hab.symm hbd).symm⟩
        out_c := ⟨(h_acbd.1 c hac.symm hbc.symm).symm,
          (h_acbd.1 c hac.symm hbc.symm).trans (h_abdc.1 c hac.symm hcd).symm⟩
        out_d := ⟨(h_acbd.1 d had.symm hbd.symm).symm,
          (h_acbd.1 d had.symm hbd.symm).trans (h_abcd.1 d had.symm hcd.symm).symm⟩
        incoming_ext := fun k hka hkb hkc hkd ↦
          ⟨(h_acbd.1 k hka hkb).symm, (h_acbd.1 k hka hkb).trans (h_abcd.1 k hka hkc).symm,
            (h_abcd.1 k hka hkc).trans (h_abdc.1 k hka hkd).symm⟩
        shifted_freq := ⟨h_acbd.2.symm,
          by linarith [h_acbd.2, h_abcd.2, congr_arg Complex.im hca],
          by linarith [h_abcd.2, h_abdc.2, congr_arg Complex.im hca, congr_arg Complex.im hda]⟩ }
  · obtain ⟨𝒜, hm⟩ := isCrossRatioMotif_of_quadruple hab hac had hq
    let z := torusPoint θ
    rw [phaseKoopmanGen_comp_torusPoint_eq G _ θ fun j ↦
      (hasDerivAt_oscillatorCrossRatio_coord hab hac had hbc hbd hcd
        hbc'.symm had'.symm j).differentiableAt, koopmanGen_eq_sum_kuramotoComplexVec]
    let C4 : Finset V := {a, b, c, d}
    have hsumC : (∑ j, kuramotoComplexVec (interactionMatrix G) z j *
        deriv (fun w ↦ oscillatorCrossRatio a b c d (coordUpdate z j w)) (z j)) =
        ∑ j ∈ C4, kuramotoComplexVec (interactionMatrix G) z j *
          deriv (fun w ↦ oscillatorCrossRatio a b c d (coordUpdate z j w)) (z j) := by
      symm; refine Finset.sum_subset (Finset.subset_univ C4) fun j _ hj ↦ ?_
      have hd := (hasDerivAt_oscillatorCrossRatio_coord hab hac had hbc hbd hcd
        hbc'.symm had'.symm j).deriv
      simp only [C4, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hd]; simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
    let ρ : ℂ := ∑ k, 𝒜 k * z k
    let Ω : ℝ := G.natFreq a - 2 * (𝒜 a).im
    have hvC (j) (hj : j ∈ C4) : kuramotoComplexVec (interactionMatrix G) z j =
        ρ + Complex.I * (Ω : ℂ) * z j + (-conj ρ) * z j ^ 2 := by
      rw [hm.kuramotoComplexVec_eq hj (by simp [C4] : a ∈ C4) (norm_torusPoint θ j),
        show ∑ k, (𝒜 k * z k - conj (𝒜 k) * conj (z k) * z j ^ 2) = ρ - conj ρ * z j ^ 2 by
          simp [ρ, map_sum, Finset.sum_mul, Finset.sum_sub_distrib, mul_assoc]]; dsimp [Ω]; ring
    rw [hsumC, Finset.sum_congr rfl fun j hj ↦ by rw [hvC j hj]]
    exact sum_quadratic_deriv_oscillatorCrossRatio (by simp [C4]) (by simp [C4]) (by simp [C4])
      (by simp [C4]) hab hac had hbc hbd hcd hbc'.symm had'.symm ρ (Complex.I * (Ω : ℂ)) (-conj ρ)

end
end

end Papers.arxiv_2607_02617
