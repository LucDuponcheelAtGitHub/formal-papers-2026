module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, "Primal-Dual
   algorithms for Abstract convex functions with respect to quadratic functions",
   arXiv:2601.07076, https://arxiv.org/abs/2601.07076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07076.ProximalOperator

/-!
# Fully `\Phi_{lsc}^\mathbb{R}`-Subdifferential Primal-Dual Algorithm

Formalization of Section 4.2 of Bednarczuk and Tran, *Primal-Dual algorithms for Abstract convex
functions with respect to quadratic functions* (`arXiv:2601.07076v1`, lines 806–817 and
1047–1145), studying Algorithm 3 using `\Phi_{lsc}^\mathbb{R}`-subdifferentials on both the
primal objective `f` and the quadratic conjugate `g^*_\Phi`.

## Main declarations

* `Papers.arxiv_2601_07076.alg3Lagrangian`, `Papers.arxiv_2601_07076.IsAlg3Saddle`,
  `Papers.arxiv_2601_07076.isAlg3Saddle_iff_mem_subdifferential`: Lagrangian, saddle-point
  predicate, and KKT subdifferential characterization (`\eqref{prob: DCP L=Id}`,
  `\eqref{eq: kkt full lsc L=Id}`).
* `Papers.arxiv_2601_07076.IsAlg3Seq`, `Papers.arxiv_2601_07076.IsAlg3Seq.monotone_fst`,
  `Papers.arxiv_2601_07076.IsAlg3Seq.isProper_primal`,
  `Papers.arxiv_2601_07076.IsAlg3Seq.isProper_quadConjugate`: Algorithm 3 predicate
  (`\label{alg: lsc Chambolle-Pock full L=Id v2}`, `\eqref{eq: proximal update conjugate v2}`) and
  basic monotonicity/properness consequences.
* `Papers.arxiv_2601_07076.alg3_lagrangian_sum_le_of_le`,
  `Papers.arxiv_2601_07076.alg3_bounded`:
  Theorem 4.3(i) and (ii).

## Source correspondence

Read against `main_v2.tex` (806–817, 1047–1145):
* `\label{prob: DCP L=Id}` & `\label{eq: kkt full lsc L=Id}` (809–817): `alg3Lagrangian`,
  `IsAlg3Saddle`, `isAlg3Saddle_iff_mem_subdifferential`.
* `\label{alg: lsc Chambolle-Pock full L=Id v2}` & `\eqref{eq: proximal update conjugate v2}`
  (1082–1101): `IsAlg3Seq`, `IsAlg3Seq.monotone_fst`, `IsAlg3Seq.isProper_primal`,
  `IsAlg3Seq.isProper_quadConjugate`.
* `\label{thm: pd full lsc prox convergence v1}` (1107–1137): `alg3_lagrangian_sum_le_of_le` (i),
  `alg3_bounded` (ii); see `FullQuadSubdiffConvergence.lean` for (iii) and witnesses.

## Formalization Notes

1. **Dual step size and index typos** (1090, 1120, 1130, 1134–1135): Line 1090 prints `\gamma` for
   the dual step size `\tau` used in Theorem 4.3 (1115–1120, 1130); line 1120 prints
   `\|u_n - u_{n+1}\|^4` inside `\sum_{i=0}^N`; line 1130 prints `(a_i - a_{i+1})^2` inside the
   `\forall n \in \mathbb{N}` condition; line 1134 prints `1 - \sqrt{\sigma\tau} + 2\sigma\bar{a}_i`
   under `\lim_{n\to\infty}`; line 1135 cites `\eqref{eq: kkt condition lsc convex}` instead of
   `\eqref{eq: kkt full lsc L=Id}` (816).
2. **Omitted upper bound `a_{N+1} ≤ a` in (i) and `\tau\sqrt{\sigma\tau} < 1` in (ii)–(iii)**
   (1109–1132): Theorem 4.3(i) requires `a_{N+1} ≤ a` (so `a - a_{i+1} ≥ 0` for `i ≤ N` via
   monotonicity of `a_k`; without it, the sum inequality can fail even at `N = 0`). Theorem
   4.3(ii)–(iii) require `\tau\sqrt{\sigma\tau} < 1`, but do not require `a_n ≤ a^*` (if
   `a_m > a^*`, the `hu_step` inequality yields a tail bound with coefficient
   `\sqrt{\tau\sqrt{\sigma\tau}}` for `n ≥ m`).
3. **Uniform gap, boundedness, and Cauchy regularity of `(\bar{a}_n)`** (1133–1136): Theorem
   4.3(iii) requires a uniform gap `\sqrt{\sigma\tau} + c ≤ 1 + 2\sigma\bar{a}_n` (`c > 0`),
   boundedness of `(\bar{a}_n)`, `\bar{a}_n - \bar{a}_{n+1} \to 0`, `LowerSemicontinuous f`, and
   `TauCeti.IsProper g`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2601_07076

/-! ### Lagrangian saddle points and KKT characterization -/

section SaddlePoint

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The Lagrangian `\mathcal{L}(x, \phi) = f(x) + \phi(x) - g^*_\Phi(\phi)` for
`\eqref{prob: DCP L=Id}`. -/
def alg3Lagrangian (f g : X → EReal) (x : X) (φ : WithLp 2 (ℝ × X)) : EReal :=
  f x + (quadEval φ x : EReal) - quadConjugate g φ

theorem alg3Lagrangian_def (f g : X → EReal) :
    alg3Lagrangian f g = fun x φ ↦ f x + (quadEval φ x : EReal) - quadConjugate g φ := rfl

@[simp, grind =]
theorem alg3Lagrangian_apply (f g : X → EReal) (x : X) (φ : WithLp 2 (ℝ × X)) :
    alg3Lagrangian f g x φ = f x + (quadEval φ x : EReal) - quadConjugate g φ := rfl

/-- Saddle-point predicate for `alg3Lagrangian f g`: `f xHat ≠ ⊤`, `quadConjugate g φHat ≠ ⊤`, and
`alg3Lagrangian f g xHat φ ≤ alg3Lagrangian f g xHat φHat ≤ alg3Lagrangian f g x φHat`. -/
def IsAlg3Saddle (f g : X → EReal) (xHat : X) (φHat : WithLp 2 (ℝ × X)) : Prop :=
  f xHat ≠ ⊤ ∧ quadConjugate g φHat ≠ ⊤ ∧
    ∀ x φ, alg3Lagrangian f g xHat φ ≤ alg3Lagrangian f g xHat φHat ∧
      alg3Lagrangian f g xHat φHat ≤ alg3Lagrangian f g x φHat

theorem isAlg3Saddle_def (f g : X → EReal) (xHat : X) (φHat : WithLp 2 (ℝ × X)) :
    IsAlg3Saddle f g xHat φHat ↔ f xHat ≠ ⊤ ∧ quadConjugate g φHat ≠ ⊤ ∧
      ∀ x φ, alg3Lagrangian f g xHat φ ≤ alg3Lagrangian f g xHat φHat ∧
        alg3Lagrangian f g xHat φHat ≤ alg3Lagrangian f g x φHat := Iff.rfl

@[simp, grind =]
theorem isAlg3Saddle_iff {f g : X → EReal} {xHat : X} {φHat : WithLp 2 (ℝ × X)} :
    IsAlg3Saddle f g xHat φHat ↔ f xHat ≠ ⊤ ∧ quadConjugate g φHat ≠ ⊤ ∧
      ∀ x φ, alg3Lagrangian f g xHat φ ≤ alg3Lagrangian f g xHat φHat ∧
        alg3Lagrangian f g xHat φHat ≤ alg3Lagrangian f g x φHat := Iff.rfl

private lemma isProper_quadConjugate_of_ne_top {g : X → EReal} (hg : TauCeti.IsProper g)
    {φ₀ : WithLp 2 (ℝ × X)} (hφ₀ : quadConjugate g φ₀ ≠ ⊤) :
    TauCeti.IsProper (quadConjugate g) :=
  TauCeti.isProper_iff.2
    ⟨fun φ ↦ quadConjugate_ne_bot hg.exists_ne_top.choose_spec φ, φ₀, hφ₀⟩

private lemma alg3Lagrangian_eq_coe {f g : X → EReal} (hbot_f : ∀ z, f z ≠ ⊥)
    (hbot_g : ∀ ψ, quadConjugate g ψ ≠ ⊥) {u : X} {ψ : WithLp 2 (ℝ × X)}
    (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) :
    alg3Lagrangian f g u ψ =
      (((f u).toReal + quadEval ψ u - (quadConjugate g ψ).toReal : ℝ) : EReal) := by
  simp only [alg3Lagrangian_apply]
  conv_lhs => rw [← EReal.coe_toReal hu (hbot_f u), ← EReal.coe_toReal hψ (hbot_g ψ)]
  rw [← EReal.coe_add, ← EReal.coe_sub]

private lemma alg3Lagrangian_sub_eq_toReal {f g : X → EReal} (hbot_f : ∀ z, f z ≠ ⊥)
    (hbot_g : ∀ ψ, quadConjugate g ψ ≠ ⊥) {u w : X} {ψ χ : WithLp 2 (ℝ × X)}
    (hu : f u ≠ ⊤) (hw : f w ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) (hχ : quadConjugate g χ ≠ ⊤) :
    alg3Lagrangian f g u χ - alg3Lagrangian f g w ψ =
      (((alg3Lagrangian f g u χ).toReal - (alg3Lagrangian f g w ψ).toReal : ℝ) : EReal) := by
  rw [alg3Lagrangian_eq_coe hbot_f hbot_g hu hχ, alg3Lagrangian_eq_coe hbot_f hbot_g hw hψ,
    EReal.toReal_coe, EReal.toReal_coe, ← EReal.coe_sub]

private lemma alg3Lagrangian_sub_eq_top {f g : X → EReal} (hbot_f : ∀ z, f z ≠ ⊥)
    (hbot_g : ∀ ψ, quadConjugate g ψ ≠ ⊥) {u w : X} {ψ χ : WithLp 2 (ℝ × X)}
    (hw : f w ≠ ⊤) (hχ : quadConjugate g χ ≠ ⊤)
    (hinf : f u = ⊤ ∨
      quadConjugate g ψ = ⊤) : alg3Lagrangian f g u χ - alg3Lagrangian f g w ψ = ⊤ := by
  simp only [alg3Lagrangian_apply]
  have hχ_c : quadConjugate g χ = ((quadConjugate g χ).toReal : EReal) :=
    (EReal.coe_toReal hχ (hbot_g χ)).symm
  have hw_c : f w = ((f w).toReal : EReal) := (EReal.coe_toReal hw (hbot_f w)).symm
  rcases hinf with hu | hψ
  · rw [hu, EReal.top_add_coe, hχ_c, EReal.top_sub_coe]
    rcases eq_or_ne (quadConjugate g ψ) ⊤ with hψ' | hψ'
    · rw [hψ', EReal.sub_top, EReal.top_sub_bot]
    · conv_lhs => rhs; rhs; rw [← EReal.coe_toReal hψ' (hbot_g ψ)]
      rw [hw_c, ← EReal.coe_add, ← EReal.coe_sub, EReal.top_sub_coe]
  · rw [hw_c, hψ, ← EReal.coe_add, EReal.sub_top]
    rcases eq_or_ne (f u) ⊤ with hu' | hu'
    · rw [hu', EReal.top_add_coe, hχ_c, EReal.top_sub_coe, EReal.top_sub_bot]
    · conv_lhs => lhs; lhs; rw [← EReal.coe_toReal hu' (hbot_f u)]
      rw [hχ_c, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_sub_bot]

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∑ i ∈ s, (u i : EReal)) = ((∑ i ∈ s, u i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

/-- KKT subdifferential characterization `\eqref{eq: kkt full lsc L=Id}` of saddle points for
proper functionals `f` and `g`. -/
theorem isAlg3Saddle_iff_mem_subdifferential {f g : X → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) {xHat : X} {φHat : WithLp 2 (ℝ × X)} :
    IsAlg3Saddle f g xHat φHat ↔
      -φHat ∈ quadSubdifferential f xHat ∧ xHat ∈ primalSubdifferential (quadConjugate g) φHat := by
  have hg_bot : ∀ φ, quadConjugate g φ ≠ ⊥ :=
    fun φ ↦ quadConjugate_ne_bot hg.exists_ne_top.choose_spec φ
  constructor
  · intro hsad
    refine ⟨(mem_quadSubdifferential_iff_forall_toReal_add_le hf.ne_bot hsad.1).2 fun x hx ↦ ?_,
      ⟨hg_bot φHat, hsad.2.1, fun φ ↦ ?_⟩⟩
    · have hle := (hsad.2.2 x φHat).2
      rw [alg3Lagrangian_eq_coe hf.ne_bot hg_bot hsad.1 hsad.2.1,
        alg3Lagrangian_eq_coe hf.ne_bot hg_bot hx hsad.2.1, EReal.coe_le_coe_iff] at hle
      simp only [quadEval_neg]; linarith
    · rcases eq_or_ne (quadConjugate g φ) ⊤ with hφ | hφ
      · rw [hφ]; exact le_top
      · have hle := (hsad.2.2 xHat φ).1
        rw [alg3Lagrangian_eq_coe hf.ne_bot hg_bot hsad.1 hφ,
          alg3Lagrangian_eq_coe hf.ne_bot hg_bot hsad.1 hsad.2.1, EReal.coe_le_coe_iff] at hle
        rw [← EReal.coe_toReal hsad.2.1 (hg_bot φHat), ← EReal.coe_toReal hφ (hg_bot φ),
          ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  · rintro ⟨hprimal, hdual⟩; refine ⟨hprimal.2.1, hdual.2.1, fun x φ ↦ ⟨?_, ?_⟩⟩
    · rcases eq_or_ne (quadConjugate g φ) ⊤ with hφ | hφ
      · simp only [alg3Lagrangian_apply, hφ, EReal.sub_top]; exact bot_le
      · have hle := hdual.2.2 φ
        rw [← EReal.coe_toReal hdual.2.1 (hg_bot φHat), ← EReal.coe_toReal hφ (hg_bot φ),
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        rw [alg3Lagrangian_eq_coe hf.ne_bot hg_bot hprimal.2.1 hφ,
          alg3Lagrangian_eq_coe hf.ne_bot hg_bot hprimal.2.1 hdual.2.1, EReal.coe_le_coe_iff]
        linarith
    · rcases eq_or_ne (f x) ⊤ with hx | hx
      · simp only [alg3Lagrangian_apply, hx, EReal.top_add_coe,
        EReal.top_sub hdual.2.1]; exact le_top
      · have hle := (mem_quadSubdifferential_iff_forall_toReal_add_le hf.ne_bot hprimal.2.1).1
          hprimal x hx
        simp only [quadEval_neg] at hle
        rw [alg3Lagrangian_eq_coe hf.ne_bot hg_bot hprimal.2.1 hdual.2.1,
          alg3Lagrangian_eq_coe hf.ne_bot hg_bot hx hdual.2.1, EReal.coe_le_coe_iff]; linarith

end SaddlePoint

/-! ### Algorithm 3 sequence predicate and basic properties -/

section Alg3Defs

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Sequence predicate for Algorithm 3:
`\Phi_{lsc}^\mathbb{R}`-subdifferential dual update (`\eqref{eq: proximal update conjugate v2}`)
with step size `τ`, quadratic parameter increment bound `‖u_n - u_{n+1}‖ ^ 2 ≤ a_{n+1} - a_n`,
admissibility `-1 ≤ 2 * σ * aBar n`, and coupled `\Phi_{lsc}^\mathbb{R}`-subdifferential primal
update. -/
def IsAlg3Seq (f g : X → EReal) (τ σ : ℝ)
    (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X)) (aBar : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, τ⁻¹ • ((WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2) ∈
      primalSubdifferential
        (fun ψ ↦ quadConjugate g ψ -
          ((⟪ψ, (2 : ℝ) • quadLift (x n) -
            quadLift (Nat.casesOn n (x 0) x)⟫_ℝ : ℝ) : EReal))
        (φ (n + 1))) ∧
    (∀ n : ℕ, ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 ≤
      (WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1) ∧
    (∀ n : ℕ, -1 ≤ 2 * σ * aBar n) ∧
    (∀ n : ℕ, (WithLp.toLp 2 (aBar n, (σ⁻¹ + 2 * aBar n) • x n) -
        WithLp.toLp 2 (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1))) - φ (n + 1) ∈
      quadSubdifferential f (x (n + 1)))

theorem isAlg3Seq_def (f g : X → EReal) (τ σ : ℝ) (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X))
    (aBar : ℕ → ℝ) : IsAlg3Seq f g τ σ x φ aBar ↔
      (∀ n : ℕ, τ⁻¹ • ((WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2) ∈
          primalSubdifferential (fun ψ ↦ quadConjugate g ψ -
            ((⟪ψ, (2 : ℝ) • quadLift (x n) -
              quadLift (Nat.casesOn n (x 0) x)⟫_ℝ : ℝ) : EReal)) (φ (n + 1))) ∧
        (∀ n : ℕ, ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 ≤
          (WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1) ∧
        (∀ n : ℕ, -1 ≤ 2 * σ * aBar n) ∧
        (∀ n : ℕ, (WithLp.toLp 2 (aBar n, (σ⁻¹ + 2 * aBar n) • x n) -
            WithLp.toLp 2 (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1))) - φ (n + 1) ∈
          quadSubdifferential f (x (n + 1))) := Iff.rfl

@[simp, grind =]
theorem isAlg3Seq_iff {f g : X → EReal} {τ σ : ℝ} {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)}
    {aBar : ℕ → ℝ} : IsAlg3Seq f g τ σ x φ aBar ↔
      (∀ n : ℕ, τ⁻¹ • ((WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2) ∈
          primalSubdifferential (fun ψ ↦ quadConjugate g ψ -
            ((⟪ψ, (2 : ℝ) • quadLift (x n) -
              quadLift (Nat.casesOn n (x 0) x)⟫_ℝ : ℝ) : EReal)) (φ (n + 1))) ∧
        (∀ n : ℕ, ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 ≤
          (WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1) ∧
        (∀ n : ℕ, -1 ≤ 2 * σ * aBar n) ∧
        (∀ n : ℕ, (WithLp.toLp 2 (aBar n, (σ⁻¹ + 2 * aBar n) • x n) -
            WithLp.toLp 2 (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1))) - φ (n + 1) ∈
          quadSubdifferential f (x (n + 1))) := Iff.rfl

/-- Along any `IsAlg3Seq`, the quadratic curvature sequence `n ↦ (WithLp.ofLp (φ n)).1` is
monotone non-decreasing. -/
theorem IsAlg3Seq.monotone_fst {f g : X → EReal} {τ σ : ℝ}
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) :
    Monotone (fun n : ℕ ↦ (WithLp.ofLp (φ n)).1) :=
  monotone_nat_of_le_succ fun n ↦ by
    linarith [sq_nonneg ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖, halg.2.1 n]

/-- Every `IsAlg3Seq` forces the primal objective `f` to be proper. -/
theorem IsAlg3Seq.isProper_primal {f g : X → EReal} {τ σ : ℝ}
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) : TauCeti.IsProper f := by
  have hsub := mem_quadSubdifferential_iff.1 (halg.2.2.2 0)
  refine TauCeti.isProper_iff.2 ⟨fun z hbot ↦ ?_, x 1, hsub.2.1⟩
  have hle := hsub.2.2 z; rw [hbot, le_bot_iff, EReal.add_eq_bot_iff] at hle
  exact hle.elim hsub.1 (EReal.coe_ne_bot _)

/-- Every `IsAlg3Seq` forces the quadratic conjugate `quadConjugate g` to be proper. -/
theorem IsAlg3Seq.isProper_quadConjugate {f g : X → EReal} {τ σ : ℝ}
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) : TauCeti.IsProper (quadConjugate g) := by
  have hsub := mem_primalSubdifferential_iff.1 (halg.1 0)
  have hne_bot : ∀ ψ : WithLp 2 (ℝ × X), quadConjugate g ψ ≠ ⊥ := fun ψ hbot ↦ by
    have hle := hsub.2.2 ψ
    rw [hbot, EReal.bot_sub, le_bot_iff, EReal.add_eq_bot_iff] at hle
    exact hle.elim hsub.1 (EReal.coe_ne_bot _)
  have hne_top : quadConjugate g (φ 1) ≠ ⊤ := fun htop ↦ by
    have h2 := hsub.2.1; dsimp only at h2
    rw [htop, EReal.top_sub_coe] at h2; exact h2 rfl
  exact TauCeti.isProper_iff.2 ⟨hne_bot, φ 1, hne_top⟩

end Alg3Defs

/-! ### Theorem 4.3(i): Finite-sum Lagrangian lower bound -/

section Theorem4_3_i

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma sum_Ico_telescoping {m N : ℕ} (hm : m ≤ N) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico m (N + 1), (F (n + 1) - F n) = F (N + 1) - F m := by
  induction N, hm using Nat.le_induction with
  | base => rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
  | succ k hk ih => rw [Finset.sum_Ico_succ_top (Nat.le_succ_of_le hk), ih]; ring

private lemma sum_Ico_succ_split {m N : ℕ} (hm : m ≤ N) (D : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico m (N + 1), D n = D m + ∑ n ∈ Finset.Ico m N, D (n + 1) := by
  induction N, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (Nat.le_succ_of_le hk), ih, Finset.sum_Ico_succ_top hk]; ring

private lemma young_quad_inner_bound {σ τ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (u v : X) :
    -(Real.sqrt (σ * τ) / (2 * τ) * ‖v‖ ^ 2 + Real.sqrt (σ * τ) / (2 * σ) * ‖u‖ ^ 2) ≤
      ⟪u, v⟫_ℝ := by
  have h1 := abs_real_inner_le_norm u v
  have hid : Real.sqrt (σ * τ) / 2 * (‖v‖ / Real.sqrt τ - ‖u‖ / Real.sqrt σ) ^ 2 =
      Real.sqrt (σ * τ) / (2 * τ) * ‖v‖ ^ 2 +
        Real.sqrt (σ * τ) / (2 * σ) * ‖u‖ ^ 2 - ‖u‖ * ‖v‖ := by
    rw [Real.sqrt_mul hσ.le τ, sub_sq, div_pow, div_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hσ.le]
    field_simp [hτ.ne', hσ.ne']; ring
  linarith [(abs_le.1 h1).1, show 0 ≤ Real.sqrt (σ * τ) / 2 *
    (‖v‖ / Real.sqrt τ - ‖u‖ / Real.sqrt σ) ^ 2 by positivity]

theorem alg3_primal_succ_ne_top {f g : X → EReal} {τ σ : ℝ}
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) (n : ℕ) : f (x (n + 1)) ≠ ⊤ :=
  (mem_quadSubdifferential_iff.1 (halg.2.2.2 n)).2.1

theorem alg3_dual_succ_ne_top {f g : X → EReal} {τ σ : ℝ}
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) (n : ℕ) : quadConjugate g (φ (n + 1)) ≠ ⊤ := fun htop ↦ by
  have h2 := (mem_primalSubdifferential_iff.1 (halg.1 n)).2.1; dsimp only at h2
  rw [htop, EReal.top_sub_coe] at h2; exact h2 rfl

/-- Previous primal iterate `x_{n-1}` with `x_{-1} = x_0`. -/
def alg3Prev {X : Type*} (x : ℕ → X) (n : ℕ) : X := Nat.casesOn n (x 0) x

theorem alg3Prev_def {X : Type*} (x : ℕ → X) :
    alg3Prev x = fun n ↦ Nat.casesOn n (x 0) x := rfl

@[simp, grind =]
theorem alg3Prev_apply {X : Type*} (x : ℕ → X) (n : ℕ) :
    alg3Prev x n = Nat.casesOn n (x 0) x := rfl

@[simp]
theorem alg3Prev_zero {X : Type*} (x : ℕ → X) : alg3Prev x 0 = x 0 := rfl

@[simp]
theorem alg3Prev_succ {X : Type*} (x : ℕ → X) (n : ℕ) : alg3Prev x (n + 1) = x n := rfl

private abbrev alg3StepCoreLhs (τ σ : ℝ) (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X)) (aBar : ℕ → ℝ)
    (u : X) (ψ : WithLp 2 (ℝ × X)) (n : ℕ) : ℝ :=
  (1 / (2 * σ) + aBar (n + 1)) * ‖u - x (n + 1)‖ ^ 2 - (1 / (2 * σ) + aBar n) * ‖u - x n‖ ^ 2 -
    ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (n + 1))).1) / τ ^ 2 *
      ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 +
    (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 -
    Real.sqrt (σ * τ) / (2 * τ) * ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2 +
    (1 / (2 * τ) * (‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 -
      ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ n)).2‖ ^ 2)) +
    ((quadEval (φ (n + 1) - ψ) (x (n + 1)) - quadEval (φ (n + 1) - ψ) (x n)) -
      (quadEval (φ n - ψ) (x n) - quadEval (φ n - ψ) (alg3Prev x n))) +
    (1 / (2 * σ) + aBar n) * ‖x n - x (n + 1)‖ ^ 2 + Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / Real.sqrt τ +
        (‖alg3Prev x n‖ ^ 2 - ‖x n‖ ^ 2) / Real.sqrt σ) ^ 2 -
    Real.sqrt (σ * τ) / (2 * σ) * (‖alg3Prev x n‖ ^ 2 - ‖x n‖ ^ 2) ^ 2 -
    Real.sqrt (σ * τ) / (2 * σ) * ‖alg3Prev x n - x n‖ ^ 2

private lemma alg3_step_core {f g : X → EReal} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) {u : X} {ψ : WithLp 2 (ℝ × X)}
    (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) (n : ℕ) :
    alg3StepCoreLhs τ σ x φ aBar u ψ n ≤
      (alg3Lagrangian f g u (φ (n + 1))).toReal - (alg3Lagrangian f g (x (n + 1)) ψ).toReal := by
  have hf := halg.isProper_primal; have hgStar := halg.isProper_quadConjugate
  have hx1_top := alg3_primal_succ_ne_top halg n; have hφ1_top := alg3_dual_succ_ne_top halg n
  set a := (WithLp.ofLp ψ).1; set v := (WithLp.ofLp ψ).2
  set a₀ := (WithLp.ofLp (φ n)).1; set u₀ := (WithLp.ofLp (φ n)).2
  set a₁ := (WithLp.ofLp (φ (n + 1))).1; set u₁ := (WithLp.ofLp (φ (n + 1))).2
  let w_n : X := τ⁻¹ • (u₀ - u₁)
  let lift_n : WithLp 2 (ℝ × X) := (2 : ℝ) • quadLift (x n) - quadLift (alg3Prev x n)
  have hdual := (mem_primalSubdifferential_iff.1 (halg.1 n)).2.2 ψ
  have hd_sub : ∀ {χ}, quadConjugate g χ ≠ ⊤ → quadConjugate g χ - ((⟪χ, lift_n⟫_ℝ : ℝ) : EReal) =
      (((quadConjugate g χ).toReal - ⟪χ, lift_n⟫_ℝ : ℝ) : EReal) := fun hχ ↦ by
    conv_lhs => lhs; rw [← EReal.coe_toReal hχ (hgStar.ne_bot _)]
    rw [← EReal.coe_sub]
  change quadConjugate g (φ (n + 1)) - ((⟪φ (n + 1), lift_n⟫_ℝ : ℝ) : EReal) +
      ((quadEval ψ w_n - quadEval (φ (n + 1)) w_n : ℝ) : EReal) ≤
    quadConjugate g ψ - ((⟪ψ, lift_n⟫_ℝ : ℝ) : EReal) at hdual
  rw [hd_sub hφ1_top, hd_sub hψ, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdual
  have hprimal := (mem_quadSubdifferential_iff_forall_toReal_add_le hf.ne_bot hx1_top).1
    (halg.2.2.2 n) u hu
  let φp₀ : WithLp 2 (ℝ × X) := WithLp.toLp 2 (aBar n, (σ⁻¹ + 2 * aBar n) • x n)
  let φp₁ : WithLp 2 (ℝ × X) := WithLp.toLp 2 (aBar (n + 1), (σ⁻¹ + 2 * aBar (n + 1)) • x (n + 1))
  change (f (x (n + 1))).toReal + (quadEval (φp₀ - φp₁ - φ (n + 1)) u -
      quadEval (φp₀ - φp₁ - φ (n + 1)) (x (n + 1))) ≤ (f u).toReal at hprimal
  rw [quadEval_sub (φp₀ - φp₁) (φ (n + 1)) u, quadEval_sub (φp₀ - φp₁) (φ (n + 1)) (x (n + 1)),
    sub_sub_sub_comm, quadEval_duality_sub_eq (γ := σ) (x₀ := x n) (x := x (n + 1)) (z := u)
      (φ₀ := φp₀) (φ := φp₁) rfl rfl, norm_sub_rev (x (n + 1)) (x n), ← one_div (2 * σ)] at hprimal
  have hq_step : quadEval ψ w_n - quadEval (φ (n + 1)) w_n = -(a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2 +
      (2 * τ)⁻¹ * (‖v - u₁‖ ^ 2 - ‖v - u₀‖ ^ 2 + ‖u₀ - u₁‖ ^ 2) := by
    have hpol := norm_sub_sq_real (v - u₁) (u₀ - u₁)
    rw [show v - u₁ - (u₀ - u₁) = v - u₀ by abel] at hpol
    have hinner : ⟪v - u₁, w_n⟫_ℝ = (2 * τ)⁻¹ * (‖v - u₁‖ ^ 2 - ‖v - u₀‖ ^ 2 + ‖u₀ - u₁‖ ^ 2) := by
      simp only [w_n, real_inner_smul_right]
      rw [show ⟪v - u₁, u₀ - u₁⟫_ℝ = (‖v - u₁‖ ^ 2 - ‖v - u₀‖ ^ 2 + ‖u₀ - u₁‖ ^ 2) / 2 by linarith]
      field_simp [hτ.ne']
    have hwn_sq : ‖w_n‖ ^ 2 = τ⁻¹ ^ 2 * ‖u₀ - u₁‖ ^ 2 := by
      simp only [w_n, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [quadEval_apply]
    change -a * ‖w_n‖ ^ 2 + ⟪v, w_n⟫_ℝ - (-a₁ * ‖w_n‖ ^ 2 + ⟪u₁, w_n⟫_ℝ) = _
    rw [show -a * ‖w_n‖ ^ 2 + ⟪v, w_n⟫_ℝ - (-a₁ * ‖w_n‖ ^ 2 + ⟪u₁, w_n⟫_ℝ) =
      -(a - a₁) * ‖w_n‖ ^ 2 + ⟪v - u₁, w_n⟫_ℝ by rw [inner_sub_left]; ring, hwn_sq, hinner]
    field_simp [hτ.ne']
  have hlift_id : ⟪ψ, lift_n⟫_ℝ - ⟪φ (n + 1), lift_n⟫_ℝ = 2 * quadEval ψ (x n) -
      quadEval ψ (alg3Prev x n) - 2 * quadEval (φ (n + 1)) (x n) +
      quadEval (φ (n + 1)) (alg3Prev x n) := by
    simp only [lift_n, inner_sub_right, inner_smul_right, ← quadEval_eq_inner]; ring
  have hcoup : quadEval (φ (n + 1)) (x (n + 1)) - quadEval ψ (x (n + 1)) +
      2 * quadEval ψ (x n) - quadEval ψ (alg3Prev x n) - 2 * quadEval (φ (n + 1)) (x n) +
      quadEval (φ (n + 1)) (alg3Prev x n) = ((quadEval (φ (n + 1) - ψ) (x (n + 1)) -
        quadEval (φ (n + 1) - ψ) (x n)) - (quadEval (φ n - ψ) (x n) -
        quadEval (φ n - ψ) (alg3Prev x n))) + (quadEval (φ (n + 1) - φ n) (alg3Prev x n) -
        quadEval (φ (n + 1) - φ n) (x n)) := by simp only [quadEval_sub]; ring
  have hmid : quadEval (φ (n + 1) - φ n) (alg3Prev x n) - quadEval (φ (n + 1) - φ n) (x n) =
      (a₀ - a₁) * (‖alg3Prev x n‖ ^ 2 - ‖x n‖ ^ 2) + ⟪u₁ - u₀, alg3Prev x n - x n⟫_ℝ := by
    rw [quadEval_sub, quadEval_sub]; simp only [quadEval_apply, inner_sub_left,
      inner_sub_right]; ring
  have hyoung := young_quad_inner_bound hτ hσ (alg3Prev x n - x n) (u₁ - u₀)
  rw [norm_sub_rev u₁ u₀, real_inner_comm] at hyoung
  have hsq_comp : Real.sqrt (σ * τ) / 2 * ((a₀ - a₁) / Real.sqrt τ +
      (‖alg3Prev x n‖ ^ 2 - ‖x n‖ ^ 2) / Real.sqrt σ) ^ 2 - Real.sqrt (σ * τ) / (2 * σ) *
      (‖alg3Prev x n‖ ^ 2 - ‖x n‖ ^ 2) ^ 2 - Real.sqrt (σ * τ) / (2 * τ) * (a₀ - a₁) ^ 2 =
      (a₀ - a₁) * (‖alg3Prev x n‖ ^ 2 - ‖x n‖ ^ 2) := by
    rw [add_sq, div_pow, div_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hσ.le, Real.sqrt_mul hσ.le τ]
    field_simp [hτ.ne', hσ.ne', (Real.sqrt_pos.2 hτ).ne', (Real.sqrt_pos.2 hσ).ne']; ring
  rw [alg3Lagrangian_eq_coe hf.ne_bot hgStar.ne_bot hu hφ1_top,
    alg3Lagrangian_eq_coe hf.ne_bot hgStar.ne_bot hx1_top hψ, EReal.toReal_coe, EReal.toReal_coe]
  rw [hq_step] at hdual; dsimp only [φp₀, φp₁, WithLp.ofLp_toLp] at hprimal
  have h1 : (2 * τ)⁻¹ * ‖u₀ - u₁‖ ^ 2 - Real.sqrt (σ * τ) / (2 * τ) * ‖u₀ - u₁‖ ^ 2 =
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖u₀ - u₁‖ ^ 2 := by field_simp [hτ.ne']
  have hneg : -(a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2 = -((a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2) := by ring
  simp only [← one_div] at hdual h1; dsimp only [alg3StepCoreLhs]; linarith

theorem alg3_step_lagrangian_toReal_le {f g : X → EReal} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) {u : X} {ψ : WithLp 2 (ℝ × X)}
    (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) {n : ℕ}
    (ha_le : (WithLp.ofLp (φ (n + 1))).1 ≤ (WithLp.ofLp ψ).1) :
    (1 / (2 * σ) + aBar (n + 1)) * ‖u - x (n + 1)‖ ^ 2 -
      (1 / (2 * σ) + aBar n) * ‖u - x n‖ ^ 2 +
      (1 / (2 * τ ^ 2) * (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2 -
        ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ n)).1) ^ 2) +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 +
        1 / (2 * τ ^ 2) * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 4 -
        Real.sqrt (σ * τ) / (2 * τ) *
          ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2) +
      (1 / (2 * τ) * (‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 -
        ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ n)).2‖ ^ 2)) +
      ((quadEval (φ (n + 1) - ψ) (x (n + 1)) - quadEval (φ (n + 1) - ψ) (x n)) -
        (quadEval (φ n - ψ) (x n) - quadEval (φ n - ψ) (alg3Prev x n))) +
      (1 / (2 * σ) + aBar n) * ‖x n - x (n + 1)‖ ^ 2 +
      Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) / Real.sqrt τ +
          (‖alg3Prev x n‖ ^ 2 - ‖x n‖ ^ 2) / Real.sqrt σ) ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * (‖alg3Prev x n‖ ^ 2 - ‖x n‖ ^ 2) ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * ‖alg3Prev x n - x n‖ ^ 2 ≤
      (alg3Lagrangian f g u (φ (n + 1))).toReal - (alg3Lagrangian f g (x (n + 1)) ψ).toReal := by
  have hcore := alg3_step_core hτ hσ halg hu hψ n
  dsimp only [alg3StepCoreLhs] at hcore
  set a := (WithLp.ofLp ψ).1; set a₀ := (WithLp.ofLp (φ n)).1; set u₀ := (WithLp.ofLp (φ n)).2
  set a₁ := (WithLp.ofLp (φ (n + 1))).1; set u₁ := (WithLp.ofLp (φ (n + 1))).2
  have ha_pol : 1 / (2 * τ ^ 2) * ((a - a₁) ^ 2 - (a - a₀) ^ 2 + (a₀ - a₁) ^ 2) ≤
      -(a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (halg.2.1 n) (sub_nonneg.2 ha_le)
    have hne : τ ≠ 0 := hτ.ne'
    calc 1 / (2 * τ ^ 2) * ((a - a₁) ^ 2 - (a - a₀) ^ 2 + (a₀ - a₁) ^ 2)
        = -(a - a₁) / τ ^ 2 * (a₁ - a₀) := by field_simp [hne]; ring
      _ ≤ -(a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2 := by
          rw [neg_div, neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hmul (sq_nonneg τ)
  have hd4_le : 1 / (2 * τ ^ 2) * ‖u₀ - u₁‖ ^ 4 ≤ 1 / (2 * τ ^ 2) * (a₀ - a₁) ^ 2 := by
    have hsq := pow_le_pow_left₀ (sq_nonneg ‖u₀ - u₁‖) (halg.2.1 n) 2
    exact mul_le_mul_of_nonneg_left (by nlinarith [show (a₁ - a₀) ^ 2 = (a₀ - a₁) ^ 2 by ring,
      show (‖u₀ - u₁‖ ^ 2) ^ 2 = ‖u₀ - u₁‖ ^ 4 by ring]) (by positivity)
  have hneg : -(a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2 = -((a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2) := by ring
  linarith

omit [InnerProductSpace ℝ X] in
/-- Per-step dissipation quantity for Algorithm 3 telescoping bounds. -/
def alg3StepDiss (τ σ : ℝ) (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X)) (aBar : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
    Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 +
    Real.sqrt (σ * τ) / 2 * (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) /
      Real.sqrt τ + (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
    (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2 +
    1 / (2 * τ ^ 2) * ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 4 -
    Real.sqrt (σ * τ) / (2 * τ) * ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2

omit [InnerProductSpace ℝ X] in
theorem alg3StepDiss_def (τ σ : ℝ) (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X)) (aBar : ℕ → ℝ) :
    alg3StepDiss τ σ x φ aBar = fun i ↦
      ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 +
        Real.sqrt (σ * τ) / 2 * (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) /
          Real.sqrt τ + (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2 +
        1 / (2 * τ ^ 2) * ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 4 -
        Real.sqrt (σ * τ) / (2 * τ) *
          ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2 := rfl

omit [InnerProductSpace ℝ X] in
@[simp, grind =]
theorem alg3StepDiss_apply (τ σ : ℝ) (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X)) (aBar : ℕ → ℝ)
    (i : ℕ) : alg3StepDiss τ σ x φ aBar i =
      ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 +
        Real.sqrt (σ * τ) / 2 * (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) /
          Real.sqrt τ + (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2 +
        1 / (2 * τ ^ 2) * ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 4 -
        Real.sqrt (σ * τ) / (2 * τ) *
          ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2 := rfl

private abbrev alg3IcoStepIn (τ σ : ℝ) (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X)) (aBar : ℕ → ℝ)
    (u : X) (ψ : WithLp 2 (ℝ × X)) (c_a : ℝ) (extra : ℕ → ℝ) (i : ℕ) : ℝ :=
  alg3StepCoreLhs τ σ x φ aBar u ψ i +
    ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (i + 1))).1) / τ ^ 2 *
      ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2 +
    Real.sqrt (σ * τ) / (2 * τ) * ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2 +
    c_a / (2 * τ ^ 2) * (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2 -
      ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ i)).1) ^ 2) + extra i

private abbrev alg3IcoSumLhs (τ σ : ℝ) (x : ℕ → X) (φ : ℕ → WithLp 2 (ℝ × X)) (aBar : ℕ → ℝ)
    (u : X) (ψ : WithLp 2 (ℝ × X)) (m N : ℕ) (c_a : ℝ) (extra : ℕ → ℝ) : ℝ :=
  (1 / (2 * σ) + aBar (N + 1)) * ‖u - x (N + 1)‖ ^ 2 - (1 / (2 * σ) + aBar m) * ‖u - x m‖ ^ 2 +
    (c_a - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
      ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 -
    c_a / (2 * τ ^ 2) * ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ m)).1) ^ 2 +
    (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 -
    1 / (2 * τ) * ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ m)).2‖ ^ 2 +
    Real.sqrt (σ * τ) / 2 * (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
      (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 -
    (quadEval (φ m - ψ) (x m) - quadEval (φ m - ψ) (alg3Prev x m)) -
    Real.sqrt (σ * τ) / (2 * σ) * (‖alg3Prev x m‖ ^ 2 - ‖x m‖ ^ 2) ^ 2 -
    Real.sqrt (σ * τ) / (2 * σ) * ‖alg3Prev x m - x m‖ ^ 2 +
    ∑ i ∈ Finset.Ico m (N + 1),
      (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 +
        Real.sqrt (σ * τ) / 2 * (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) /
          Real.sqrt τ + (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2 + extra i)

private lemma alg3_Ico_telescoping_core {f g : X → EReal} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    {u : X} {ψ : WithLp 2 (ℝ × X)} {m N : ℕ} (hm : m ≤ N) (c_a : ℝ) (extra : ℕ → ℝ)
    (hstep : ∀ i ∈ Finset.Ico m (N + 1), alg3IcoStepIn τ σ x φ aBar u ψ c_a extra i ≤
      (alg3Lagrangian f g u (φ (i + 1))).toReal - (alg3Lagrangian f g (x (i + 1)) ψ).toReal) :
    alg3IcoSumLhs τ σ x φ aBar u ψ m N c_a extra ≤ ∑ i ∈ Finset.Ico m (N + 1),
      ((alg3Lagrangian f g u (φ (i + 1))).toReal - (alg3Lagrangian f g (x (i + 1)) ψ).toReal) := by
  have hsum := Finset.sum_le_sum hstep
  let Fx : ℕ → ℝ := fun k ↦ (1 / (2 * σ) + aBar k) * ‖u - x k‖ ^ 2
  let Fa : ℕ → ℝ := fun k ↦ c_a / (2 * τ ^ 2) * ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ k)).1) ^ 2
  let Fu : ℕ → ℝ := fun k ↦ 1 / (2 * τ) * ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ k)).2‖ ^ 2
  let Fc : ℕ → ℝ := fun k ↦ quadEval (φ k - ψ) (x k) - quadEval (φ k - ψ) (alg3Prev x k)
  let Dx : ℕ → ℝ := fun k ↦ Real.sqrt (σ * τ) / (2 * σ) * (‖alg3Prev x k‖ ^ 2 - ‖x k‖ ^ 2) ^ 2 +
    Real.sqrt (σ * τ) / (2 * σ) * ‖alg3Prev x k - x k‖ ^ 2
  let Rx : ℕ → ℝ := fun k ↦ ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar k) * ‖x k - x (k + 1)‖ ^ 2 -
    Real.sqrt (σ * τ) / (2 * σ) * (‖x k‖ ^ 2 - ‖x (k + 1)‖ ^ 2) ^ 2
  let Q : ℕ → ℝ := fun k ↦ Real.sqrt (σ * τ) / 2 *
    (((WithLp.ofLp (φ k)).1 - (WithLp.ofLp (φ (k + 1))).1) / Real.sqrt τ +
      (‖alg3Prev x k‖ ^ 2 - ‖x k‖ ^ 2) / Real.sqrt σ) ^ 2 +
    (1 - Real.sqrt (σ * τ)) / (2 * τ) *
      ‖(WithLp.ofLp (φ k)).2 - (WithLp.ofLp (φ (k + 1))).2‖ ^ 2 + extra k
  have hsum_in : (Fx (N + 1) - Fx m) + (Fa (N + 1) - Fa m) + (Fu (N + 1) - Fu m) +
      (Fc (N + 1) - Fc m) + ((∑ n ∈ Finset.Ico m (N + 1), (1 / (2 * σ) + aBar n) *
        ‖x n - x (n + 1)‖ ^ 2) - ∑ n ∈ Finset.Ico m (N + 1), Dx n) +
      ∑ n ∈ Finset.Ico m (N + 1), Q n ≤ ∑ i ∈ Finset.Ico m (N + 1), ((alg3Lagrangian f g u
        (φ (i + 1))).toReal - (alg3Lagrangian f g (x (i + 1)) ψ).toReal) := by
    refine hsum.trans_eq' ?_
    simp only [← sum_Ico_telescoping hm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      dsimp only [Fx, Fa, Fu, Fc, Dx, Q, alg3IcoStepIn, alg3StepCoreLhs]; rw [alg3Prev_succ]; ring
  have hP_diff : (∑ n ∈ Finset.Ico m N, (1 / (2 * σ) + aBar n) * ‖x n - x (n + 1)‖ ^ 2) -
      ∑ n ∈ Finset.Ico m N, Dx (n + 1) = ∑ n ∈ Finset.Ico m N, Rx n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [Dx, Rx, alg3Prev]; field_simp [hσ.ne']; ring
  have hyoung := young_quad_inner_bound hτ hσ (x (N + 1) - x N)
    ((WithLp.ofLp (φ (N + 1))).2 - (WithLp.ofLp ψ).2)
  rw [norm_sub_rev ((WithLp.ofLp (φ (N + 1))).2) ((WithLp.ofLp ψ).2)] at hyoung
  have hFc_top : Fc (N + 1) = ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) *
      (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) +
      ⟪x (N + 1) - x N, (WithLp.ofLp (φ (N + 1))).2 - (WithLp.ofLp ψ).2⟫_ℝ := by
    dsimp only [Fc, alg3Prev]; rw [quadEval_sub, quadEval_sub, real_inner_comm]
    simp only [quadEval_apply, inner_sub_left, inner_sub_right]; ring
  have hsq_top : Fa (N + 1) + Fu (N + 1) +
      ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) * (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) -
      Real.sqrt (σ * τ) / (2 * τ) * ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * ‖x (N + 1) - x N‖ ^ 2 =
      (c_a - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
        ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) *
        ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 +
      Real.sqrt (σ * τ) / 2 * (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
        (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * ‖x (N + 1) - x N‖ ^ 2 := by
    dsimp only [Fa, Fu]
    rw [add_sq, div_pow, div_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hσ.le, Real.sqrt_mul hσ.le τ]
    field_simp [hτ.ne', hσ.ne', (Real.sqrt_pos.2 hτ).ne', (Real.sqrt_pos.2 hσ).ne']; ring
  have hN_top : (1 / (2 * σ) + aBar N) * ‖x N - x (N + 1)‖ ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * ‖x (N + 1) - x N‖ ^ 2 = Rx N := by
    dsimp only [Rx]; rw [norm_sub_rev (x (N + 1)) (x N),
      show (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) ^ 2 = (‖x N‖ ^ 2 - ‖x (N + 1)‖ ^ 2) ^ 2 by ring]
    field_simp [hσ.ne']; ring
  have hsum_eq : ∑ i ∈ Finset.Ico m (N + 1), (Rx i + Q i) =
      (∑ i ∈ Finset.Ico m (N + 1), Rx i) + ∑ n ∈ Finset.Ico m (N + 1), Q n :=
    Finset.sum_add_distrib
  rw [sum_Ico_succ_split hm Dx, Finset.sum_Ico_succ_top (f := fun n ↦
    (1 / (2 * σ) + aBar n) * ‖x n - x (n + 1)‖ ^ 2) hm] at hsum_in
  dsimp only [alg3IcoSumLhs]
  rw [show ∑ i ∈ Finset.Ico m (N + 1), _ = ∑ i ∈ Finset.Ico m (N + 1), (Rx i + Q i) from
    Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Rx, Q]; ring, hsum_eq,
    Finset.sum_Ico_succ_top (f := Rx) hm]
  dsimp only [Fx, Fa, Fu, Fc, Dx] at hsum_in hyoung hFc_top hsq_top hP_diff ⊢; linarith

theorem alg3_Ico_lagrangian_sum_toReal_le {f g : X → EReal} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) {u : X} {ψ : WithLp 2 (ℝ × X)}
    (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) {m N : ℕ} (hm : m ≤ N)
    (ha_le : (WithLp.ofLp (φ (N + 1))).1 ≤ (WithLp.ofLp ψ).1) :
    (1 / (2 * σ) + aBar (N + 1)) * ‖u - x (N + 1)‖ ^ 2 - (1 / (2 * σ) + aBar m) * ‖u - x m‖ ^ 2 +
      (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
        ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 -
      1 / (2 * τ ^ 2) * ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ m)).1) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) *
        ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 -
      1 / (2 * τ) * ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ m)).2‖ ^ 2 +
      Real.sqrt (σ * τ) / 2 * (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
        (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 -
      (quadEval (φ m - ψ) (x m) - quadEval (φ m - ψ) (alg3Prev x m)) -
      Real.sqrt (σ * τ) / (2 * σ) * (‖alg3Prev x m‖ ^ 2 - ‖x m‖ ^ 2) ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * ‖alg3Prev x m - x m‖ ^ 2 +
      ∑ i ∈ Finset.Ico m (N + 1), alg3StepDiss τ σ x φ aBar i ≤ ∑ i ∈ Finset.Ico m (N + 1),
        ((alg3Lagrangian f g u (φ (i + 1))).toReal - (alg3Lagrangian f g (x (i +
          1)) ψ).toReal) := by
  have hcore := alg3_Ico_telescoping_core (f := f) (g := g) hτ hσ (x := x) (φ := φ) (aBar := aBar)
    (u := u) (ψ := ψ) hm 1 (fun i ↦
      1 / (2 * τ ^ 2) * ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 4 -
        Real.sqrt (σ * τ) / (2 * τ) * ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2)
    fun i hi ↦ by
      dsimp only [alg3IcoStepIn, alg3StepCoreLhs]
      exact (alg3_step_lagrangian_toReal_le hτ hσ halg hu hψ
        ((halg.monotone_fst (Nat.succ_le_of_lt (Finset.mem_Ico.1 hi).2)).trans ha_le)).trans_eq'
          (by ring)
  dsimp only [alg3IcoSumLhs] at hcore; refine hcore.trans_eq' ?_
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [alg3StepDiss]; ring

/-- **Theorem 4.3(i)** (`\eqref{eq: full lsc lagrange summable final form v1}`): finite-sum
Lagrangian lower bound for any `(u, ψ)` satisfying `(WithLp.ofLp (φ (N + 1))).1 ≤
  (WithLp.ofLp ψ).1`. -/
theorem alg3_lagrangian_sum_le_of_le {f g : X → EReal} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) (u : X) (ψ : WithLp 2 (ℝ × X)) (N : ℕ)
    (ha : (WithLp.ofLp (φ (N + 1))).1 ≤ (WithLp.ofLp ψ).1) :
    (((1 / (2 * σ) + aBar (N + 1)) * ‖u - x (N + 1)‖ ^ 2 -
        (1 / (2 * σ) + aBar 0) * ‖u - x 0‖ ^ 2 + (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
          ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 -
        1 / (2 * τ ^ 2) * ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ 0)).1) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 -
        1 / (2 * τ) * ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ 0)).2‖ ^ 2 +
        Real.sqrt (σ * τ) / 2 * (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
          (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 +
        ∑ i ∈ Finset.range (N + 1), (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) *
            ‖x i - x (i + 1)‖ ^ 2 - Real.sqrt (σ * τ) / (2 * σ) *
            (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 + Real.sqrt (σ * τ) / 2 *
            (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
              (‖(Nat.casesOn i (x 0) x : X)‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
          (1 - Real.sqrt (σ * τ)) / (2 * τ) *
            ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2 +
          1 / (2 * τ ^ 2) * ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 4 -
          Real.sqrt (σ * τ) / (2 * τ) *
            ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2) : ℝ) : EReal) ≤
      ∑ i ∈ Finset.range (N + 1),
        (alg3Lagrangian f g u (φ (i + 1)) - alg3Lagrangian f g (x (i + 1)) ψ) := by
  have hf := halg.isProper_primal; have hgStar := halg.isProper_quadConjugate
  by_cases hfin : f u ≠ ⊤ ∧ quadConjugate g ψ ≠ ⊤
  · have hsum_eq : ∑ i ∈ Finset.range (N + 1),
        (alg3Lagrangian f g u (φ (i + 1)) - alg3Lagrangian f g (x (i + 1)) ψ) =
        ((∑ i ∈ Finset.range (N + 1), ((alg3Lagrangian f g u (φ (i + 1))).toReal -
          (alg3Lagrangian f g (x (i + 1)) ψ).toReal) : ℝ) : EReal) := by
      rw [← coe_sum_ereal]
      exact Finset.sum_congr rfl fun i _ ↦ alg3Lagrangian_sub_eq_toReal hf.ne_bot hgStar.ne_bot
        hfin.1 (alg3_primal_succ_ne_top halg i) hfin.2 (alg3_dual_succ_ne_top halg i)
    rw [hsum_eq, EReal.coe_le_coe_iff]
    have hIco := alg3_Ico_lagrangian_sum_toReal_le hτ hσ halg hfin.1 hfin.2 (Nat.zero_le N) ha
    simp only [Nat.Ico_zero_eq_range, alg3Prev_zero, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hIco
    refine hIco.trans_eq' ?_; dsimp only [alg3StepDiss, alg3Prev]; congr 1; ring
  · rw [not_and_or, not_ne_iff, not_ne_iff] at hfin
    have hne : ∀ m : ℕ, ∑ _i ∈ Finset.range m, (⊤ : EReal) ≠ ⊥ := fun m ↦ by
      induction m with | zero => simp | succ k ih =>
        rw [Finset.sum_range_succ]; exact EReal.add_ne_bot_iff.2 ⟨ih, by simp⟩
    conv_rhs => rw [Finset.sum_congr rfl fun i _ ↦ alg3Lagrangian_sub_eq_top hf.ne_bot
      hgStar.ne_bot (alg3_primal_succ_ne_top halg i) (alg3_dual_succ_ne_top halg i) hfin,
      Finset.sum_range_succ, EReal.add_top_of_ne_bot (hne N)]
    exact le_top

end Theorem4_3_i

/-! ### Theorem 4.3(ii): Boundedness of primal-dual iterates -/

section Theorem4_3_ii

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem alg3_sqrt_mul_lt_one {σ τ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hστ : σ * τ < 1) :
    Real.sqrt (σ * τ) < 1 :=
  lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [Real.sq_sqrt (by positivity)]; nlinarith)

omit [InnerProductSpace ℝ X] in
theorem x_step_term_nonneg {σ τ aBar_i : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hx_step : (1 + 2 * σ * aBar_i) / Real.sqrt (σ * τ) ≥ 1 + (‖(0 : X)‖ + ‖(0 : X)‖) ^ 2) :
    0 ≤ 1 / (2 * σ) + aBar_i := by
  have hsqrt_pos : 0 < Real.sqrt (σ * τ) := Real.sqrt_pos.2 (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hx_step hsqrt_pos.le
  rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
  rw [show 1 / (2 * σ) + aBar_i = (1 + 2 * σ * aBar_i) / (2 * σ) by field_simp [hσ.ne']]
  exact div_nonneg (by nlinarith [sq_nonneg (‖(0 : X)‖ + ‖(0 : X)‖)]) (by positivity)

omit [InnerProductSpace ℝ X] in
theorem x_step_dissipation_nonneg {σ τ aBar_i : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (u v : X)
    (hx_step : (1 + 2 * σ * aBar_i) / Real.sqrt (σ * τ) ≥ 1 + (‖u‖ + ‖v‖) ^ 2) :
    0 ≤ ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar_i) * ‖u - v‖ ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt (σ * τ) := Real.sqrt_pos.2 (by positivity)
  have h1 : Real.sqrt (σ * τ) * (1 + (‖u‖ + ‖v‖) ^ 2) ≤ 1 + 2 * σ * aBar_i := by
    have hmul := mul_le_mul_of_nonneg_right hx_step hsqrt_pos.le
    rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul; linarith
  have hcoeff : Real.sqrt (σ * τ) / (2 * σ) * (‖u‖ + ‖v‖) ^ 2 ≤
      (1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar_i := by
    rw [show (1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar_i =
        (1 + 2 * σ * aBar_i - Real.sqrt (σ * τ)) / (2 * σ) by field_simp [hσ.ne']; ring,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hnorm_diff : (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 * ‖u - v‖ ^ 2 := by
    have hsq : (‖u‖ - ‖v‖) ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [← sq_abs (‖u‖ - ‖v‖)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le u v) 2
    rw [show (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 = (‖u‖ + ‖v‖) ^ 2 * (‖u‖ - ‖v‖) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖u - v‖),
    mul_le_mul_of_nonneg_left hnorm_diff (show 0 ≤ Real.sqrt (σ * τ) / (2 * σ) by positivity)]

theorem u_step_dissipation_nonneg {σ τ da du : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hu_step : τ⁻¹ * du ^ 4 ≥ Real.sqrt (σ * τ) * da ^ 2) :
    0 ≤ 1 / (2 * τ ^ 2) * du ^ 4 - Real.sqrt (σ * τ) / (2 * τ) * da ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_left hu_step (show 0 ≤ (2 * τ)⁻¹ by positivity)
  have heq1 : Real.sqrt (σ * τ) / (2 * τ) * da ^ 2 = (2 * τ)⁻¹ * (Real.sqrt (σ * τ) * da ^ 2) := by
    field_simp [hτ.ne']
  have heq2 : (2 * τ)⁻¹ * (τ⁻¹ * du ^ 4) = 1 / (2 * τ ^ 2) * du ^ 4 := by field_simp [hτ.ne']
  linarith

theorem alg3_saddle_gap_toReal_nonpos {f g : X → EReal} {τ σ : ℝ}
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) {xHat : X} {φHat : WithLp 2 (ℝ × X)}
    (hsad : IsAlg3Saddle f g xHat φHat) (n : ℕ) :
    (alg3Lagrangian f g xHat (φ (n + 1))).toReal -
      (alg3Lagrangian f g (x (n + 1)) φHat).toReal ≤ 0 := by
  have hf := halg.isProper_primal; have hgStar := halg.isProper_quadConjugate
  have h1 := alg3Lagrangian_eq_coe hf.ne_bot hgStar.ne_bot hsad.1 (alg3_dual_succ_ne_top halg n)
  have h2 := alg3Lagrangian_eq_coe hf.ne_bot hgStar.ne_bot (alg3_primal_succ_ne_top halg n) hsad.2.1
  have hle : alg3Lagrangian f g xHat (φ (n + 1)) ≤ alg3Lagrangian f g (x (n + 1)) φHat :=
    (hsad.2.2 (x (n + 1)) (φ (n + 1))).1.trans (hsad.2.2 (x (n + 1)) (φ (n + 1))).2
  rw [h1, h2, EReal.coe_le_coe_iff] at hle; rw [h1, h2, EReal.toReal_coe,
    EReal.toReal_coe]; linarith

theorem alg3_dissipation_sum_bound {f g : X → EReal} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) {xHat : X} {φHat : WithLp 2 (ℝ × X)}
    (hsad : IsAlg3Saddle f g xHat φHat)
    (ha_upper : ∀ n : ℕ, (WithLp.ofLp (φ n)).1 ≤ (WithLp.ofLp φHat).1)
    (hu_step : ∀ n : ℕ,
      τ⁻¹ * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 4 ≥
        Real.sqrt (σ * τ) * ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2)
    (N : ℕ) :
    (1 / (2 * σ) + aBar (N + 1)) * ‖xHat - x (N + 1)‖ ^ 2 +
      (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
        ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) *
        ‖(WithLp.ofLp φHat).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 +
      ∑ i ∈ Finset.range (N + 1),
        (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
          Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) +
      ∑ i ∈ Finset.range (N + 1), (Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
            (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2) +
      ∑ i ∈ Finset.range (N + 1), ((1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2) ≤
      (1 / (2 * σ) + aBar 0) * ‖xHat - x 0‖ ^ 2 +
        1 / (2 * τ ^ 2) * ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ 0)).1) ^ 2 +
        1 / (2 * τ) * ‖(WithLp.ofLp φHat).2 - (WithLp.ofLp (φ 0)).2‖ ^ 2 := by
  have hIco := alg3_Ico_lagrangian_sum_toReal_le hτ hσ halg hsad.1 hsad.2.1 (Nat.zero_le N)
    (ha_upper (N + 1))
  simp only [Nat.Ico_zero_eq_range, alg3Prev_zero, sub_self, norm_zero, zero_pow two_ne_zero,
    mul_zero] at hIco
  have hgap : ∑ i ∈ Finset.range (N + 1), ((alg3Lagrangian f g xHat (φ (i + 1))).toReal -
      (alg3Lagrangian f g (x (i + 1)) φHat).toReal) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ alg3_saddle_gap_toReal_nonpos halg hsad i
  have hbnd_sq : 0 ≤ Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
        (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 := by positivity
  have hu_sum_nn : 0 ≤ ∑ i ∈ Finset.range (N + 1),
      (1 / (2 * τ ^ 2) * ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 4 -
        Real.sqrt (σ * τ) / (2 * τ) *
          ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ u_step_dissipation_nonneg hτ hσ (hu_step i)
  simp only [alg3StepDiss_apply, alg3Prev, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    at hIco hu_sum_nn hgap ⊢; linarith

private lemma sqrt_sub_self_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < Real.sqrt x - x :=
  sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg x) (by rw [Real.sq_sqrt hx0.le]; nlinarith))

private lemma norm_le_of_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E] {a b : E}
    {c C : ℝ} (hc : 0 < c) (h : c * ‖a - b‖ ^ 2 ≤ C) : ‖b‖ ≤ ‖a‖ + Real.sqrt (C / c) :=
  (by simpa using norm_sub_le a (a - b) : ‖b‖ ≤ ‖a‖ + ‖a - b‖).trans
    (add_le_add le_rfl (Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).2 h)))

theorem alg3_Ico_dissipation_bound_exists {f g : X → EReal} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hτστ : τ * Real.sqrt (σ * τ) < 1)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    (halg : IsAlg3Seq f g τ σ x φ aBar) {xStar : X} {φStar : WithLp 2 (ℝ × X)}
    (hsad : IsAlg3Saddle f g xStar φStar)
    (hu_step : ∀ n : ℕ,
      τ⁻¹ * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 4 ≥
        Real.sqrt (σ * τ) * ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2) :
    ∃ m : ℕ, ∃ ca C : ℝ, 0 < ca ∧ 0 ≤ C ∧ ∀ N ≥ m,
      (1 / (2 * σ) + aBar (N + 1)) * ‖xStar - x (N + 1)‖ ^ 2 +
        ca * ((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp φStar).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 +
        ∑ i ∈ Finset.Ico m (N + 1),
          (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
            Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) +
        ∑ i ∈ Finset.Ico m (N + 1), (Real.sqrt (σ * τ) / 2 *
            (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
              (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2) +
        ∑ i ∈ Finset.Ico m (N + 1), ((1 - Real.sqrt (σ * τ)) / (2 * τ) *
            ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2) ≤ C := by
  have hsqrt_pos : 0 < Real.sqrt (σ * τ) := Real.sqrt_pos.2 (by positivity)
  by_cases h_upper : ∀ n : ℕ, (WithLp.ofLp (φ n)).1 ≤ (WithLp.ofLp φStar).1
  · set C₀ : ℝ := (1 / (2 * σ) + aBar 0) * ‖xStar - x 0‖ ^ 2 +
      1 / (2 * τ ^ 2) * ((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ 0)).1) ^ 2 +
      1 / (2 * τ) * ‖(WithLp.ofLp φStar).2 - (WithLp.ofLp (φ 0)).2‖ ^ 2
    refine ⟨0, (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2), max C₀ 0,
      div_pos (sub_pos.2 hτστ) (by positivity), le_max_right _ _, fun N _ ↦ ?_⟩
    rw [Nat.Ico_zero_eq_range]
    exact (alg3_dissipation_sum_bound hτ hσ halg hsad h_upper hu_step N).trans (le_max_left _ _)
  · push Not at h_upper; obtain ⟨m, hm_gt⟩ := h_upper
    set c_a : ℝ := Real.sqrt (τ * Real.sqrt (σ * τ))
    have hca_pos : 0 < (c_a - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) :=
      div_pos (sqrt_sub_self_pos (by positivity) hτστ) (by positivity)
    set C_m : ℝ := (1 / (2 * σ) + aBar m) * ‖xStar - x m‖ ^ 2 +
      c_a / (2 * τ ^ 2) * ((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ m)).1) ^ 2 +
      1 / (2 * τ) * ‖(WithLp.ofLp φStar).2 - (WithLp.ofLp (φ m)).2‖ ^ 2 +
      (quadEval (φ m - φStar) (x m) - quadEval (φ m - φStar) (alg3Prev x m)) +
      Real.sqrt (σ * τ) / (2 * σ) * (‖alg3Prev x m‖ ^ 2 - ‖x m‖ ^ 2) ^ 2 +
      Real.sqrt (σ * τ) / (2 * σ) * ‖alg3Prev x m - x m‖ ^ 2
    refine ⟨m, (c_a - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2), max C_m 0, hca_pos, le_max_right _ _,
      fun N hmN ↦ ?_⟩
    have hIco := alg3_Ico_telescoping_core (f := f) (g := g) hτ hσ (x := x) (φ := φ) (aBar := aBar)
      (u := xStar) (ψ := φStar) hmN c_a
      (fun i ↦ (c_a / (2 * τ ^ 2) - Real.sqrt (σ * τ) / (2 * τ)) *
        ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2)
      fun i hi ↦ by
        have hcore := alg3_step_core hτ hσ halg hsad.1 hsad.2.1 i
        dsimp only [alg3StepCoreLhs] at hcore; dsimp only [alg3IcoStepIn, alg3StepCoreLhs]
        set a := (WithLp.ofLp φStar).1; set a₀ := (WithLp.ofLp (φ i)).1
        set u₀ := (WithLp.ofLp (φ i)).2; set a₁ := (WithLp.ofLp (φ (i + 1))).1
        set u₁ := (WithLp.ofLp (φ (i + 1))).2
        have ha_ge : a ≤ a₁ :=
          hm_gt.le.trans (halg.monotone_fst (Nat.le_succ_of_le (Finset.mem_Ico.1 hi).1))
        have hc_le : c_a * (a₁ - a₀) ≤ ‖u₀ - u₁‖ ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left (hu_step i) hτ.le
          rw [mul_inv_cancel_left₀ hτ.ne'] at hmul
          have hsq : (c_a * (a₁ - a₀)) ^ 2 ≤ (‖u₀ - u₁‖ ^ 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have h1 : (a₁ - a₀) ^ 2 = (a₀ - a₁) ^ 2 := by ring
            have h2 : (‖u₀ - u₁‖ ^ 2) ^ 2 = ‖u₀ - u₁‖ ^ 4 := by ring
            nlinarith
          exact le_of_sq_le_sq hsq (sq_nonneg _)
        have ha_pol : c_a / (2 * τ ^ 2) * ((a - a₁) ^ 2 - (a - a₀) ^ 2 + (a₀ - a₁) ^ 2) ≤
            -(a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2 := by
          rw [show c_a / (2 * τ ^ 2) * ((a - a₁) ^ 2 - (a - a₀) ^ 2 + (a₀ - a₁) ^ 2) =
              (a₁ - a) / τ ^ 2 * (c_a * (a₁ - a₀)) by field_simp [hτ.ne']; ring,
            show -(a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2 = (a₁ - a) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2 by ring,
            div_mul_eq_mul_div, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (sub_nonneg.2 ha_ge))
            (sq_nonneg τ)
        have hneg : -(a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2 = -((a - a₁) / τ ^ 2 * ‖u₀ - u₁‖ ^ 2) := by
          ring
        linarith
    have hca_eq : c_a / (2 * τ ^ 2) - Real.sqrt (σ * τ) / (2 * τ) =
        (c_a - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) := by field_simp [hτ.ne']
    have hgap : ∑ i ∈ Finset.Ico m (N + 1), ((alg3Lagrangian f g xStar (φ (i + 1))).toReal -
        (alg3Lagrangian f g (x (i + 1)) φStar).toReal) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ alg3_saddle_gap_toReal_nonpos halg hsad i
    have hextra_nn : 0 ≤ ∑ i ∈ Finset.Ico m (N + 1),
        ((c_a / (2 * τ ^ 2) - Real.sqrt (σ * τ) / (2 * τ)) *
          ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ by rw [hca_eq]; exact mul_nonneg hca_pos.le (sq_nonneg _)
    dsimp only [alg3IcoSumLhs] at hIco; simp only [Finset.sum_add_distrib] at hIco
    exact le_trans (by dsimp only [C_m]; linarith [show 0 ≤ Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
        (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 by positivity]) (le_max_left _ _)

/-- **Theorem 4.3(ii)**: boundedness of `(x_n)` and `(φ_n)` under existence of a saddle point
`(xStar, φStar)`, `0 < τ`, `0 < σ`, `σ * τ < 1`, `τ * Real.sqrt (σ * τ) < 1`, and the step-size
conditions `\eqref{eq: alg2 ass boundedness v1}`. -/
theorem alg3_bounded {f g : X → EReal} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hστ : σ * τ < 1) (hτστ : τ * Real.sqrt (σ * τ) < 1)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    {xStar : X} {φStar : WithLp 2 (ℝ × X)} (hsad : IsAlg3Saddle f g xStar φStar)
    (hx_step : ∀ n : ℕ,
      (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ) ≥ 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2)
    (hu_step : ∀ n : ℕ,
      τ⁻¹ * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 4 ≥
        Real.sqrt (σ * τ) * ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2)
    (halg : IsAlg3Seq f g τ σ x φ aBar) :
    ∃ R : ℝ, ∀ n : ℕ, ‖x n‖ ≤ R ∧ ‖φ n‖ ≤ R := by
  have hsqrt_pos : 0 < Real.sqrt (σ * τ) := Real.sqrt_pos.2 (by positivity)
  have hsqrt_lt : Real.sqrt (σ * τ) < 1 := alg3_sqrt_mul_lt_one hτ hσ hστ
  have hcx_pos : 0 < Real.sqrt (σ * τ) / (2 * σ) := by positivity
  have hcu_pos : 0 < (1 - Real.sqrt (σ * τ)) / (2 * τ) := by positivity
  obtain ⟨m, ca, C, hca_pos, _, hbound⟩ :=
    alg3_Ico_dissipation_bound_exists hτ hσ hτστ halg hsad hu_step
  let R₀ : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos m)⟩
    fun k ↦ max ‖x k‖ ‖φ k‖
  let hx_bnd : ℝ := ‖xStar‖ + Real.sqrt (C / (Real.sqrt (σ * τ) / (2 * σ)))
  let ha_bnd : ℝ := |(WithLp.ofLp φStar).1| + Real.sqrt (C / ca)
  let hu_bnd : ℝ := ‖(WithLp.ofLp φStar).2‖ + Real.sqrt (C / ((1 - Real.sqrt (σ * τ)) / (2 * τ)))
  refine ⟨max R₀ (max hx_bnd (ha_bnd + hu_bnd)), fun n ↦ ?_⟩
  by_cases hn : n ≤ m
  · have hle := Finset.le_sup' (fun k ↦ max ‖x k‖ ‖φ k‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    exact ⟨(le_max_left _ _).trans (hle.trans (le_max_left _ _)),
      (le_max_right _ _).trans (hle.trans (le_max_left _ _))⟩
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hbd := hbound N (by omega)
    have h0x : Real.sqrt (σ * τ) / (2 * σ) * ‖xStar - x (N + 1)‖ ^ 2 ≤
        (1 / (2 * σ) + aBar (N + 1)) * ‖xStar - x (N + 1)‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (hx_step (N + 1)) hsqrt_pos.le
      rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
      rw [show 1 / (2 * σ) + aBar (N + 1) = (1 + 2 * σ * aBar (N + 1)) / (2 * σ) by
        field_simp [hσ.ne']]
      have hsq_nn : 0 ≤ (‖x (N + 1)‖ + ‖x (N + 2)‖) ^ 2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith) (by positivity)) (sq_nonneg _)
    have hs1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.Ico m (N + 1)) ↦
      x_step_dissipation_nonneg hτ hσ _ _ (hx_step i)
    have hs2 : 0 ≤ ∑ i ∈ Finset.Ico m (N + 1), (Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
          (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hs3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.Ico m (N + 1)) ↦
      mul_nonneg hcu_pos.le (sq_nonneg ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖)
    have h1x : 0 ≤ ca * ((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 := by positivity
    have h1u : 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) *
        ‖(WithLp.ofLp φStar).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 := by positivity
    have h1z : 0 ≤ Real.sqrt (σ * τ) / (2 * σ) * ‖xStar - x (N + 1)‖ ^ 2 := by positivity
    have hx_tri : ‖x (N + 1)‖ ≤ hx_bnd := norm_le_of_mul_norm_sub_sq hcx_pos (by linarith)
    have ha_abs : |(WithLp.ofLp (φ (N + 1))).1| ≤ ha_bnd := by
      simpa only [Real.norm_eq_abs] using norm_le_of_mul_norm_sub_sq (a := (WithLp.ofLp φStar).1)
        (b := (WithLp.ofLp (φ (N + 1))).1) hca_pos (by simpa only [Real.norm_eq_abs, sq_abs] using
          (by linarith : ca * ((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 ≤ C))
    have hu_norm : ‖(WithLp.ofLp (φ (N + 1))).2‖ ≤ hu_bnd :=
      norm_le_of_mul_norm_sub_sq hcu_pos (by linarith)
    have hφ_norm : ‖φ (N + 1)‖ ≤ ha_bnd + hu_bnd := by
      have ha_nn : 0 ≤ ha_bnd := (abs_nonneg _).trans ha_abs
      have hu_nn : 0 ≤ hu_bnd := (norm_nonneg _).trans hu_norm
      refine (abs_le_of_sq_le_sq' ?_ (add_nonneg ha_nn hu_nn)).2
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
      exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (ha_abs : |(φ (N + 1)).fst| ≤ _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hu_norm : ‖(φ (N + 1)).snd‖ ≤ _) 2)).trans
        (by nlinarith [mul_nonneg ha_nn hu_nn])
    exact ⟨hx_tri.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hφ_norm.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Theorem4_3_ii

end Papers.arxiv_2601_07076

end
