module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
   Gulistan Iskenderoglu, and Stephen Coombes, "Phase oscillator networks with multiple and
   state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
   arXiv:2609.08619 (v1), https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08619.RingPatterns

/-!
# Conjugacy-Exhaustive $D_6$ $(H, K)$ Classification for Table 1 and Lemma 1

Formalizes the complete up-to-conjugacy enumeration of all $D_6$ subgroup pairs $(H, K)$
satisfying Lemma 1 of Appendix C (`ChaosPaperPhaseDelays.tex:812–820`) and Table 1 of Section IV.B
(`ChaosPaperPhaseDelays.tex:464, 499–529`) in Jolly, Nicks, Ruschel, Iskenderoglu, and Coombes
(`arXiv:2609.08619v1`):

1. **Pairwise non-conjugacy of the $14 + 3$ classes**: `SubgroupPairConjugate`, `d6ExcludedH`,
   `d6ExcludedK`, `d6Lemma1H`, `d6Lemma1K`, and `d6Lemma1_pairwise_not_conjugate`.
2. **Lemma 1 soundness**: every one of the 17 pairs satisfies Lemma 1(a) (isotropy subgroup on
   $\mathbb{R}^6$ and on $(\mathbb{R}^m)^6$ for $m \ge 2$), Lemma 1(b) ($K \trianglelefteq H$ with
   $H/K$ cyclic), and Lemma 1(c) (2-orbit dichotomy $H = K \vee H = N(K)$).
3. **Complete subgroup-lattice & conjugacy exhaustiveness**: every subgroup of $D_6$ is one of 16
   explicit subgroups (`all16Subgroup`), excluding the 3 non-isotropy subgroups ($\mathbb{Z}_6$,
   $\mathbb{Z}_3$, and the transitive edge-reflection $D_3$ subgroup $\langle \rho^2,
   \kappa\rho\rangle$), yielding `lemma1_subgroup_pairs_exhaustive`: any pair $(H, K)$ satisfying
   Lemma 1(a)–(b) is conjugate in $D_6$ to one of the 14 Table 1 rows or one of the 3 excluded
   $1:2$ classes.
4. **1:1 phase-locked exhaustiveness**: `lemma1_oneToOne_exhaustive` proves that for any continuous
   $2\pi$-periodic $1:1$ phase-locked trajectory $X_i(t) = s(t + \phi_i)$ with minimal period
   $2\pi$, $(H(X), K(X))$ is conjugate in $D_6$ to one of the 14 Table 1 pairs.

## Main declarations

- `Papers.arxiv_2609_08619.SubgroupPairConjugate`
- `Papers.arxiv_2609_08619.d6ExcludedH`, `Papers.arxiv_2609_08619.d6ExcludedK`
- `Papers.arxiv_2609_08619.d6Lemma1H`, `Papers.arxiv_2609_08619.d6Lemma1K`
- `Papers.arxiv_2609_08619.d6Lemma1_pairwise_not_conjugate`
- `Papers.arxiv_2609_08619.d6Lemma1_satisfies_lemma1`
- `Papers.arxiv_2609_08619.lemma1_subgroup_pairs_exhaustive`
- `Papers.arxiv_2609_08619.lemma1_oneToOne_exhaustive`
- `Papers.arxiv_2609_08619.lemma1_oneToOne_exhaustive_euclidean`
-/

public section

namespace Papers.arxiv_2609_08619

/-! ### Subgroup-pair conjugacy and the 17 Lemma 1 classes -/

section ConjugacyClasses

/-- Two subgroup pairs $(H_1, K_1)$ and $(H_2, K_2)$ of `d6PermGroup` are conjugate in $D_6$ if
there exists $g \in D_6$ such that $g H_1 g^{-1} = H_2$ and $g K_1 g^{-1} = K_2$. -/
def SubgroupPairConjugate (H₁ K₁ H₂ K₂ : Subgroup d6PermGroup) : Prop :=
  ∃ g : d6PermGroup,
    H₁.map (MulAut.conj g).toMonoidHom = H₂ ∧ K₁.map (MulAut.conj g).toMonoidHom = K₂

theorem subgroupPairConjugate_iff (H₁ K₁ H₂ K₂ : Subgroup d6PermGroup) :
    SubgroupPairConjugate H₁ K₁ H₂ K₂ ↔
      ∃ g : d6PermGroup,
        H₁.map (MulAut.conj g).toMonoidHom = H₂ ∧ K₁.map (MulAut.conj g).toMonoidHom = K₂ :=
  Iff.rfl

theorem subgroupPairConjugate_refl (H K : Subgroup d6PermGroup) :
    SubgroupPairConjugate H K H K :=
  ⟨1, by ext; simp, by ext; simp⟩

theorem subgroupPairConjugate_symm {H₁ K₁ H₂ K₂ : Subgroup d6PermGroup}
    (h : SubgroupPairConjugate H₁ K₁ H₂ K₂) :
    SubgroupPairConjugate H₂ K₂ H₁ K₁ := by
  rcases h with ⟨g, rfl, rfl⟩
  refine ⟨g⁻¹, ?_, ?_⟩
  · ext x
    simp only [Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [mul_assoc] using hy
    · intro hx; exact ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩
  · ext x
    simp only [Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [mul_assoc] using hy
    · intro hx; exact ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩

theorem subgroupPairConjugate_trans {H₁ K₁ H₂ K₂ H₃ K₃ : Subgroup d6PermGroup}
    (h₁₂ : SubgroupPairConjugate H₁ K₁ H₂ K₂) (h₂₃ : SubgroupPairConjugate H₂ K₂ H₃ K₃) :
    SubgroupPairConjugate H₁ K₁ H₃ K₃ := by
  rcases h₁₂ with ⟨g₁, rfl, rfl⟩
  rcases h₂₃ with ⟨g₂, rfl, rfl⟩
  refine ⟨g₂ * g₁, ?_, ?_⟩
  · ext x; simp only [Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g₁ * y * g₁⁻¹, ⟨y, hy, rfl⟩, by simp [mul_assoc]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by simp [mul_assoc]⟩
  · ext x; simp only [Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g₁ * y * g₁⁻¹, ⟨y, hy, rfl⟩, by simp [mul_assoc]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by simp [mul_assoc]⟩

/-- The three $(H, K)$ conjugacy classes satisfying Lemma 1 that are excluded from Table 1
because they only occur as $1:2$ frequency-doubled states:
0. $(\mathbb{Z}_2(\kappa), \mathbf{1})$;
1. $(\mathbb{Z}_2 \times \mathbb{Z}_2, \mathbb{Z}_2(\rho^3))$;
2. $(\mathbb{Z}_2 \times \mathbb{Z}_2, \mathbb{Z}_2(\kappa\rho))$. -/
def d6ExcludedH : Fin 3 → Subgroup d6PermGroup
  | 0 => d6SubgroupZ2Vert
  | 1 => d6SubgroupZ2xZ2Vert
  | 2 => d6SubgroupZ2xZ2Edge

theorem d6ExcludedH_eq (idx : Fin 3) :
    d6ExcludedH idx =
      match idx with
      | 0 => d6SubgroupZ2Vert
      | 1 => d6SubgroupZ2xZ2Vert
      | 2 => d6SubgroupZ2xZ2Edge := by
  fin_cases idx <;> rfl

/-- Spatial symmetry subgroup $K$ for the three excluded $1:2$ classes (`idx : Fin 3`). -/
def d6ExcludedK : Fin 3 → Subgroup d6PermGroup
  | 0 => ⊥
  | 1 => d6SubgroupZ2Rot3
  | 2 => d6SubgroupZ2Edge

theorem d6ExcludedK_eq (idx : Fin 3) :
    d6ExcludedK idx =
      match idx with
      | 0 => ⊥
      | 1 => d6SubgroupZ2Rot3
      | 2 => d6SubgroupZ2Edge := by
  fin_cases idx <;> rfl

/-- Combined list of all 17 $(H, K)$ conjugacy classes satisfying Lemma 1: indices `0..13` are
Table 1 rows `#1..#14`, and indices `14..16` are the three excluded $1:2$ classes. -/
def d6Lemma1H (i : Fin 17) : Subgroup d6PermGroup :=
  if h : i.val < 14 then d6PatternH ⟨i.val, h⟩ else d6ExcludedH ⟨i.val - 14, by omega⟩

/-- Spatial symmetry subgroup $K$ for the 17 Lemma 1 conjugacy classes (`i : Fin 17`). -/
def d6Lemma1K (i : Fin 17) : Subgroup d6PermGroup :=
  if h : i.val < 14 then d6PatternK ⟨i.val, h⟩ else d6ExcludedK ⟨i.val - 14, by omega⟩

end ConjugacyClasses

/-! ### Boolean encoding of all 16 subgroups of $D_6$ -/

section BoolSubgroups

private lemma zmod6_cases (i : ZMod 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private def dToBF : DihedralGroup 6 → Bool × Fin 6
  | .r i => (false, ⟨i.val, ZMod.val_lt i⟩)
  | .sr i => (true, ⟨i.val, ZMod.val_lt i⟩)

private def bFToD : Bool × Fin 6 → DihedralGroup 6
  | (false, j) => .r (j.val : ZMod 6)
  | (true, j) => .sr (j.val : ZMod 6)

private lemma bFToD_dToBF (g : DihedralGroup 6) : bFToD (dToBF g) = g := by
  rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma dToBF_bFToD (x : Bool × Fin 6) : dToBF (bFToD x) = x := by
  rcases x with ⟨b, j⟩; cases b <;> fin_cases j <;> rfl

private def bFMul : Bool × Fin 6 → Bool × Fin 6 → Bool × Fin 6
  | (false, i), (false, j) => (false, i + j)
  | (false, i), (true, j) => (true, j - i)
  | (true, i), (false, j) => (true, i + j)
  | (true, i), (true, j) => (false, j - i)

private def bFInv : Bool × Fin 6 → Bool × Fin 6
  | (false, i) => (false, -i)
  | (true, i) => (true, i)

private def bFPow : Bool × Fin 6 → ℕ → Bool × Fin 6
  | _, 0 => (false, 0)
  | x, n + 1 => bFMul (bFPow x n) x

private def bFConj (g x : Bool × Fin 6) : Bool × Fin 6 :=
  bFMul (bFMul g x) (bFInv g)

private lemma dToBF_mul (a b : DihedralGroup 6) : dToBF (a * b) = bFMul (dToBF a) (dToBF b) := by
  rcases a with i | i <;> rcases b with j | j
  all_goals rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma dToBF_inv (a : DihedralGroup 6) : dToBF a⁻¹ = bFInv (dToBF a) := by
  rcases a with i | i
  all_goals rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma dToBF_pow (a : DihedralGroup 6) (n : ℕ) : dToBF (a ^ n) = bFPow (dToBF a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, dToBF_mul, ih, bFPow]

private lemma dToBF_conj (g x : DihedralGroup 6) :
    dToBF (g * x * g⁻¹) = bFConj (dToBF g) (dToBF x) := by
  rw [dToBF_mul, dToBF_mul, dToBF_inv, bFConj]

private def all16Pred (k : Fin 16) : Bool × Fin 6 → Bool :=
  match k.val with
  | 0 => fun _ ↦ true
  | 1 => fun | (false, _) => true | (true, _) => false
  | 2 => fun | (_, j) => j == 0 || j == 2 || j == 4
  | 3 => fun | (false, j) => j == 0 || j == 2 || j == 4 | (true, j) => j == 1 || j == 3 || j == 5
  | 4 => fun | (_, j) => j == 0 || j == 3
  | 5 => fun | (false, j) => j == 0 || j == 3 | (true, j) => j == 1 || j == 4
  | 6 => fun | (false, j) => j == 0 || j == 3 | (true, j) => j == 2 || j == 5
  | 7 => fun | (false, j) => j == 0 || j == 2 || j == 4 | (true, _) => false
  | 8 => fun | (false, j) => j == 0 || j == 3 | (true, _) => false
  | 9 => fun | (false, j) => j == 0 | (true, j) => j == 0
  | 10 => fun | (false, j) => j == 0 | (true, j) => j == 1
  | 11 => fun | (false, j) => j == 0 | (true, j) => j == 2
  | 12 => fun | (false, j) => j == 0 | (true, j) => j == 3
  | 13 => fun | (false, j) => j == 0 | (true, j) => j == 4
  | 14 => fun | (false, j) => j == 0 | (true, j) => j == 5
  | _ => fun | (false, j) => j == 0 | (true, _) => false

private lemma all16Pred_one (k : Fin 16) : all16Pred k (false, 0) = true :=
  (by decide : ∀ k : Fin 16, all16Pred k (false, 0) = true) k

private lemma all16Pred_mul (k : Fin 16) (a b : Bool × Fin 6) :
    all16Pred k a = true → all16Pred k b = true → all16Pred k (bFMul a b) = true :=
  (by decide : ∀ (k : Fin 16) (a b : Bool × Fin 6),
    all16Pred k a = true → all16Pred k b = true → all16Pred k (bFMul a b) = true) k a b

private lemma all16Pred_inv (k : Fin 16) (a : Bool × Fin 6) :
    all16Pred k a = true → all16Pred k (bFInv a) = true :=
  (by decide : ∀ (k : Fin 16) (a : Bool × Fin 6),
    all16Pred k a = true → all16Pred k (bFInv a) = true) k a

private def all16Subgroup (k : Fin 16) : Subgroup d6PermGroup :=
  Subgroup.map dihedralSixEquivD6PermGroup.toMonoidHom
    { carrier := {g | all16Pred k (dToBF g) = true}
      one_mem' := all16Pred_one k
      mul_mem' := fun {a b} ha hb ↦ by
        change all16Pred k (dToBF (a * b)) = true
        rw [dToBF_mul]
        exact all16Pred_mul k _ _ ha hb
      inv_mem' := fun {a} ha ↦ by
        change all16Pred k (dToBF a⁻¹) = true
        rw [dToBF_inv]
        exact all16Pred_inv k _ ha }

private lemma mem_all16Subgroup_iff (k : Fin 16) (g : DihedralGroup 6) :
    dihedralSixEquivD6PermGroup g ∈ all16Subgroup k ↔ all16Pred k (dToBF g) = true := by
  simp only [all16Subgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_mk]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (dihedralSixEquivD6PermGroup.injective hyx) ▸ hy,
    fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma d6_element_cases (γ : d6PermGroup) :
    ∃ g : DihedralGroup 6, γ = dihedralSixEquivD6PermGroup g :=
  ⟨dihedralSixEquivD6PermGroup.symm γ, (dihedralSixEquivD6PermGroup.apply_symm_apply γ).symm⟩

private lemma d6Subgroup_mem_eq_of_pred (S : Subgroup d6PermGroup) (k : Fin 16)
    (h : ∀ g : DihedralGroup 6, dihedralSixEquivD6PermGroup g ∈ S ↔ all16Pred k (dToBF g) = true) :
    S = all16Subgroup k := by
  ext γ
  obtain ⟨g, rfl⟩ := d6_element_cases γ
  rw [h g, mem_all16Subgroup_iff]

private lemma d6_r_one_mem_iff_all (S : Subgroup d6PermGroup)
    (h1 : dihedralSixEquivD6PermGroup (.r 1) ∈ S) (i : ZMod 6) :
    dihedralSixEquivD6PermGroup (.r i) ∈ S := by
  have hi : (.r i : DihedralGroup 6) = (.r 1) ^ i.val := by
    rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
  rw [hi, map_pow]
  exact pow_mem h1 _

private lemma d6_sr_of_r_one (S : Subgroup d6PermGroup)
    (h1 : dihedralSixEquivD6PermGroup (.r 1) ∈ S)
    {j : ZMod 6} (hj : dihedralSixEquivD6PermGroup (.sr j) ∈ S) (i : ZMod 6) :
    dihedralSixEquivD6PermGroup (.sr i) ∈ S := by
  have hi : (.sr i : DihedralGroup 6) = .sr j * .r (i - j) := by
    rw [DihedralGroup.sr_mul_r, add_sub_cancel]
  rw [hi, map_mul]
  exact mul_mem hj (d6_r_one_mem_iff_all S h1 _)

private lemma exists_all16Subgroup_eq (S : Subgroup d6PermGroup) :
    ∃ k : Fin 16, S = all16Subgroup k := by
  let inS (g : DihedralGroup 6) : Prop := dihedralSixEquivD6PermGroup g ∈ S
  have h1S : inS (.r 0) := by
    change dihedralSixEquivD6PermGroup 1 ∈ S; rw [map_one]; exact one_mem _
  have hmul_sr_sr : ∀ a b : ZMod 6, inS (.sr a) → inS (.sr b) → inS (.r (b - a)) := by
    intro a b ha hb
    have h : (.r (b - a) : DihedralGroup 6) = .sr a * .sr b := by rw [DihedralGroup.sr_mul_sr]
    change dihedralSixEquivD6PermGroup (.r (b - a)) ∈ S
    rw [h, map_mul]; exact mul_mem ha hb
  have hr2_iff_r4 : inS (.r 2) ↔ inS (.r 4) := by
    have h4 : (.r 4 : DihedralGroup 6) = (.r 2)⁻¹ := by decide
    have h2 : (.r 2 : DihedralGroup 6) = (.r 4)⁻¹ := by decide
    exact ⟨fun hx ↦ by
        change dihedralSixEquivD6PermGroup (.r 4) ∈ S
        rw [h4, map_inv]; exact inv_mem hx,
      fun hx ↦ by
        change dihedralSixEquivD6PermGroup (.r 2) ∈ S
        rw [h2, map_inv]; exact inv_mem hx⟩
  have hr1_iff_r5 : inS (.r 1) ↔ inS (.r 5) := by
    have h5 : (.r 5 : DihedralGroup 6) = (.r 1)⁻¹ := by decide
    have h1 : (.r 1 : DihedralGroup 6) = (.r 5)⁻¹ := by decide
    exact ⟨fun hx ↦ by
        change dihedralSixEquivD6PermGroup (.r 5) ∈ S
        rw [h5, map_inv]; exact inv_mem hx,
      fun hx ↦ by
        change dihedralSixEquivD6PermGroup (.r 1) ∈ S
        rw [h1, map_inv]; exact inv_mem hx⟩
  by_cases hr1 : inS (.r 1)
  · by_cases hsr : ∃ j : ZMod 6, inS (.sr j)
    · obtain ⟨j, hj⟩ := hsr
      refine ⟨0, d6Subgroup_mem_eq_of_pred S 0 fun g ↦ ?_⟩
      rcases g with i | i
      · exact iff_of_true (d6_r_one_mem_iff_all S hr1 i) (by simp [all16Pred])
      · exact iff_of_true (d6_sr_of_r_one S hr1 hj i) (by simp [all16Pred])
    · push Not at hsr
      refine ⟨1, d6Subgroup_mem_eq_of_pred S 1 fun g ↦ ?_⟩
      rcases g with i | i
      · exact iff_of_true (d6_r_one_mem_iff_all S hr1 i) (by simp [all16Pred, dToBF])
      · exact iff_of_false (hsr i) (by simp [all16Pred, dToBF])
  · have hr5 : ¬ inS (.r 5) := fun h ↦ hr1 (hr1_iff_r5.mpr h)
    by_cases hr2 : inS (.r 2)
    · have hr4 : inS (.r 4) := hr2_iff_r4.mp hr2
      have hr3 : ¬ inS (.r 3) := fun h3 ↦ by
        have h : (.r 1 : DihedralGroup 6) = .r 3 * .r 4 := by decide
        apply hr1; change dihedralSixEquivD6PermGroup (.r 1) ∈ S
        rw [h, map_mul]; exact mul_mem h3 hr4
      by_cases heven : inS (.sr 0) ∨ inS (.sr 2) ∨ inS (.sr 4)
      · have hs0 : inS (.sr 0) := by
          rcases heven with h | h | h
          · exact h
          · have heq : (.sr 0 : DihedralGroup 6) = .sr 2 * .r 4 := by decide
            change dihedralSixEquivD6PermGroup (.sr 0) ∈ S; rw [heq, map_mul]; exact mul_mem h hr4
          · have heq : (.sr 0 : DihedralGroup 6) = .sr 4 * .r 2 := by decide
            change dihedralSixEquivD6PermGroup (.sr 0) ∈ S; rw [heq, map_mul]; exact mul_mem h hr2
        have hs2 : inS (.sr 2) := by
          have heq : (.sr 2 : DihedralGroup 6) = .sr 0 * .r 2 := by decide
          change dihedralSixEquivD6PermGroup (.sr 2) ∈ S; rw [heq, map_mul]; exact mul_mem hs0 hr2
        have hs4 : inS (.sr 4) := by
          have heq : (.sr 4 : DihedralGroup 6) = .sr 0 * .r 4 := by decide
          change dihedralSixEquivD6PermGroup (.sr 4) ∈ S; rw [heq, map_mul]; exact mul_mem hs0 hr4
        have hnotodd : ∀ k : ZMod 6, (k = 1 ∨ k = 3 ∨ k = 5) → ¬ inS (.sr k) := by
          intro k hk hsk
          have hbad := hmul_sr_sr 0 k hs0 hsk; rw [sub_zero] at hbad
          rcases hk with rfl | rfl | rfl <;> contradiction
        refine ⟨2, d6Subgroup_mem_eq_of_pred S 2 fun g ↦ ?_⟩
        rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact iff_of_true h1S (by decide)
        · exact iff_of_false hr1 (by decide)
        · exact iff_of_true hr2 (by decide)
        · exact iff_of_false hr3 (by decide)
        · exact iff_of_true hr4 (by decide)
        · exact iff_of_false hr5 (by decide)
        · exact iff_of_true hs0 (by decide)
        · exact iff_of_false (hnotodd 1 (by decide)) (by decide)
        · exact iff_of_true hs2 (by decide)
        · exact iff_of_false (hnotodd 3 (by decide)) (by decide)
        · exact iff_of_true hs4 (by decide)
        · exact iff_of_false (hnotodd 5 (by decide)) (by decide)
      · push Not at heven
        by_cases hodd : inS (.sr 1) ∨ inS (.sr 3) ∨ inS (.sr 5)
        · have hs1 : inS (.sr 1) := by
            rcases hodd with h | h | h
            · exact h
            · have heq : (.sr 1 : DihedralGroup 6) = .sr 3 * .r 4 := by decide
              change dihedralSixEquivD6PermGroup (.sr 1) ∈ S; rw [heq, map_mul]; exact mul_mem h hr4
            · have heq : (.sr 1 : DihedralGroup 6) = .sr 5 * .r 2 := by decide
              change dihedralSixEquivD6PermGroup (.sr 1) ∈ S; rw [heq, map_mul]; exact mul_mem h hr2
          have hs3 : inS (.sr 3) := by
            have heq : (.sr 3 : DihedralGroup 6) = .sr 1 * .r 2 := by decide
            change dihedralSixEquivD6PermGroup (.sr 3) ∈ S; rw [heq, map_mul]; exact mul_mem hs1 hr2
          have hs5 : inS (.sr 5) := by
            have heq : (.sr 5 : DihedralGroup 6) = .sr 1 * .r 4 := by decide
            change dihedralSixEquivD6PermGroup (.sr 5) ∈ S; rw [heq, map_mul]; exact mul_mem hs1 hr4
          refine ⟨3, d6Subgroup_mem_eq_of_pred S 3 fun g ↦ ?_⟩
          rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
          · exact iff_of_true h1S (by decide)
          · exact iff_of_false hr1 (by decide)
          · exact iff_of_true hr2 (by decide)
          · exact iff_of_false hr3 (by decide)
          · exact iff_of_true hr4 (by decide)
          · exact iff_of_false hr5 (by decide)
          · exact iff_of_false heven.1 (by decide)
          · exact iff_of_true hs1 (by decide)
          · exact iff_of_false heven.2.1 (by decide)
          · exact iff_of_true hs3 (by decide)
          · exact iff_of_false heven.2.2 (by decide)
          · exact iff_of_true hs5 (by decide)
        · push Not at hodd
          refine ⟨7, d6Subgroup_mem_eq_of_pred S 7 fun g ↦ ?_⟩
          rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
          · exact iff_of_true h1S (by decide)
          · exact iff_of_false hr1 (by decide)
          · exact iff_of_true hr2 (by decide)
          · exact iff_of_false hr3 (by decide)
          · exact iff_of_true hr4 (by decide)
          · exact iff_of_false hr5 (by decide)
          · exact iff_of_false heven.1 (by decide)
          · exact iff_of_false hodd.1 (by decide)
          · exact iff_of_false heven.2.1 (by decide)
          · exact iff_of_false hodd.2.1 (by decide)
          · exact iff_of_false heven.2.2 (by decide)
          · exact iff_of_false hodd.2.2 (by decide)
    · have hr4 : ¬ inS (.r 4) := fun h ↦ hr2 (hr2_iff_r4.mpr h)
      by_cases hr3 : inS (.r 3)
      · have hrot : ∀ i : ZMod 6, inS (.r i) ↔ (i = 0 ∨ i = 3) := fun i ↦ by
          rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
          · exact iff_of_true h1S (by decide)
          · exact iff_of_false hr1 (by decide)
          · exact iff_of_false hr2 (by decide)
          · exact iff_of_true hr3 (by decide)
          · exact iff_of_false hr4 (by decide)
          · exact iff_of_false hr5 (by decide)
        have hsr_add3 : ∀ a : ZMod 6, inS (.sr a) → inS (.sr (a + 3)) := fun a ha ↦ by
          have heq : (.sr (a + 3) : DihedralGroup 6) = .sr a * .r 3 := by
            rw [DihedralGroup.sr_mul_r]
          change dihedralSixEquivD6PermGroup (.sr (a + 3)) ∈ S
          rw [heq, map_mul]; exact mul_mem ha hr3
        have hsr_excl : ∀ a b : ZMod 6, b ≠ a → b ≠ a + 3 → inS (.sr a) → ¬ inS (.sr b) := by
          intro a b h1 h2 ha hb
          have hbad := hmul_sr_sr a b ha hb
          have hsub : b - a ≠ 0 ∧ b - a ≠ 3 := by
            refine ⟨sub_ne_zero.mpr h1, fun h3 ↦ h2 ?_⟩
            calc b = (b - a) + a := (sub_add_cancel b a).symm
              _ = 3 + a := by rw [h3]
              _ = a + 3 := add_comm _ _
          exact absurd ((hrot (b - a)).mp hbad) (not_or.mpr hsub)
        by_cases hs0 : inS (.sr 0)
        · have hs3 := hsr_add3 0 hs0
          refine ⟨4, d6Subgroup_mem_eq_of_pred S 4 fun g ↦ ?_⟩
          rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
          · exact iff_of_true h1S (by decide)
          · exact iff_of_false hr1 (by decide)
          · exact iff_of_false hr2 (by decide)
          · exact iff_of_true hr3 (by decide)
          · exact iff_of_false hr4 (by decide)
          · exact iff_of_false hr5 (by decide)
          · exact iff_of_true hs0 (by decide)
          · exact iff_of_false (hsr_excl 0 1 (by decide) (by decide) hs0) (by decide)
          · exact iff_of_false (hsr_excl 0 2 (by decide) (by decide) hs0) (by decide)
          · exact iff_of_true hs3 (by decide)
          · exact iff_of_false (hsr_excl 0 4 (by decide) (by decide) hs0) (by decide)
          · exact iff_of_false (hsr_excl 0 5 (by decide) (by decide) hs0) (by decide)
        · by_cases hs1 : inS (.sr 1)
          · have hs4 := hsr_add3 1 hs1
            refine ⟨5, d6Subgroup_mem_eq_of_pred S 5 fun g ↦ ?_⟩
            rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact iff_of_true h1S (by decide)
            · exact iff_of_false hr1 (by decide)
            · exact iff_of_false hr2 (by decide)
            · exact iff_of_true hr3 (by decide)
            · exact iff_of_false hr4 (by decide)
            · exact iff_of_false hr5 (by decide)
            · exact iff_of_false (hsr_excl 1 0 (by decide) (by decide) hs1) (by decide)
            · exact iff_of_true hs1 (by decide)
            · exact iff_of_false (hsr_excl 1 2 (by decide) (by decide) hs1) (by decide)
            · exact iff_of_false (hsr_excl 1 3 (by decide) (by decide) hs1) (by decide)
            · exact iff_of_true hs4 (by decide)
            · exact iff_of_false (hsr_excl 1 5 (by decide) (by decide) hs1) (by decide)
          · by_cases hs2 : inS (.sr 2)
            · have hs5 := hsr_add3 2 hs2
              refine ⟨6, d6Subgroup_mem_eq_of_pred S 6 fun g ↦ ?_⟩
              rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
              · exact iff_of_true h1S (by decide)
              · exact iff_of_false hr1 (by decide)
              · exact iff_of_false hr2 (by decide)
              · exact iff_of_true hr3 (by decide)
              · exact iff_of_false hr4 (by decide)
              · exact iff_of_false hr5 (by decide)
              · exact iff_of_false (hsr_excl 2 0 (by decide) (by decide) hs2) (by decide)
              · exact iff_of_false (hsr_excl 2 1 (by decide) (by decide) hs2) (by decide)
              · exact iff_of_true hs2 (by decide)
              · exact iff_of_false (hsr_excl 2 3 (by decide) (by decide) hs2) (by decide)
              · exact iff_of_false (hsr_excl 2 4 (by decide) (by decide) hs2) (by decide)
              · exact iff_of_true hs5 (by decide)
            · have hs3 : ¬ inS (.sr 3) := fun h ↦ hs0 (by
                simpa [show (3 + 3 : ZMod 6) = 0 by decide] using hsr_add3 3 h)
              have hs4 : ¬ inS (.sr 4) := fun h ↦ hs1 (by
                simpa [show (4 + 3 : ZMod 6) = 1 by decide] using hsr_add3 4 h)
              have hs5 : ¬ inS (.sr 5) := fun h ↦ hs2 (by
                simpa [show (5 + 3 : ZMod 6) = 2 by decide] using hsr_add3 5 h)
              refine ⟨8, d6Subgroup_mem_eq_of_pred S 8 fun g ↦ ?_⟩
              rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
              · exact iff_of_true h1S (by decide)
              · exact iff_of_false hr1 (by decide)
              · exact iff_of_false hr2 (by decide)
              · exact iff_of_true hr3 (by decide)
              · exact iff_of_false hr4 (by decide)
              · exact iff_of_false hr5 (by decide)
              · exact iff_of_false hs0 (by decide)
              · exact iff_of_false hs1 (by decide)
              · exact iff_of_false hs2 (by decide)
              · exact iff_of_false hs3 (by decide)
              · exact iff_of_false hs4 (by decide)
              · exact iff_of_false hs5 (by decide)
      · have hrot : ∀ i : ZMod 6, inS (.r i) ↔ i = 0 := fun i ↦ by
          rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
          · exact iff_of_true h1S (by decide)
          · exact iff_of_false hr1 (by decide)
          · exact iff_of_false hr2 (by decide)
          · exact iff_of_false hr3 (by decide)
          · exact iff_of_false hr4 (by decide)
          · exact iff_of_false hr5 (by decide)
        have hsr_uniq : ∀ a b : ZMod 6, a ≠ b → inS (.sr a) → ¬ inS (.sr b) := by
          intro a b hab ha hb
          exact hab (sub_eq_zero.mp ((hrot (b - a)).mp (hmul_sr_sr a b ha hb))).symm
        by_cases hsr : ∃ j : ZMod 6, inS (.sr j)
        · obtain ⟨j, hj⟩ := hsr
          rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
          · refine ⟨9, d6Subgroup_mem_eq_of_pred S 9 fun g ↦ ?_⟩
            rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact iff_of_true h1S (by decide)
            · exact iff_of_false hr1 (by decide)
            · exact iff_of_false hr2 (by decide)
            · exact iff_of_false hr3 (by decide)
            · exact iff_of_false hr4 (by decide)
            · exact iff_of_false hr5 (by decide)
            · exact iff_of_true hj (by decide)
            · exact iff_of_false (hsr_uniq 0 1 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 0 2 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 0 3 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 0 4 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 0 5 (by decide) hj) (by decide)
          · refine ⟨10, d6Subgroup_mem_eq_of_pred S 10 fun g ↦ ?_⟩
            rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact iff_of_true h1S (by decide)
            · exact iff_of_false hr1 (by decide)
            · exact iff_of_false hr2 (by decide)
            · exact iff_of_false hr3 (by decide)
            · exact iff_of_false hr4 (by decide)
            · exact iff_of_false hr5 (by decide)
            · exact iff_of_false (hsr_uniq 1 0 (by decide) hj) (by decide)
            · exact iff_of_true hj (by decide)
            · exact iff_of_false (hsr_uniq 1 2 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 1 3 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 1 4 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 1 5 (by decide) hj) (by decide)
          · refine ⟨11, d6Subgroup_mem_eq_of_pred S 11 fun g ↦ ?_⟩
            rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact iff_of_true h1S (by decide)
            · exact iff_of_false hr1 (by decide)
            · exact iff_of_false hr2 (by decide)
            · exact iff_of_false hr3 (by decide)
            · exact iff_of_false hr4 (by decide)
            · exact iff_of_false hr5 (by decide)
            · exact iff_of_false (hsr_uniq 2 0 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 2 1 (by decide) hj) (by decide)
            · exact iff_of_true hj (by decide)
            · exact iff_of_false (hsr_uniq 2 3 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 2 4 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 2 5 (by decide) hj) (by decide)
          · refine ⟨12, d6Subgroup_mem_eq_of_pred S 12 fun g ↦ ?_⟩
            rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact iff_of_true h1S (by decide)
            · exact iff_of_false hr1 (by decide)
            · exact iff_of_false hr2 (by decide)
            · exact iff_of_false hr3 (by decide)
            · exact iff_of_false hr4 (by decide)
            · exact iff_of_false hr5 (by decide)
            · exact iff_of_false (hsr_uniq 3 0 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 3 1 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 3 2 (by decide) hj) (by decide)
            · exact iff_of_true hj (by decide)
            · exact iff_of_false (hsr_uniq 3 4 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 3 5 (by decide) hj) (by decide)
          · refine ⟨13, d6Subgroup_mem_eq_of_pred S 13 fun g ↦ ?_⟩
            rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact iff_of_true h1S (by decide)
            · exact iff_of_false hr1 (by decide)
            · exact iff_of_false hr2 (by decide)
            · exact iff_of_false hr3 (by decide)
            · exact iff_of_false hr4 (by decide)
            · exact iff_of_false hr5 (by decide)
            · exact iff_of_false (hsr_uniq 4 0 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 4 1 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 4 2 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 4 3 (by decide) hj) (by decide)
            · exact iff_of_true hj (by decide)
            · exact iff_of_false (hsr_uniq 4 5 (by decide) hj) (by decide)
          · refine ⟨14, d6Subgroup_mem_eq_of_pred S 14 fun g ↦ ?_⟩
            rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact iff_of_true h1S (by decide)
            · exact iff_of_false hr1 (by decide)
            · exact iff_of_false hr2 (by decide)
            · exact iff_of_false hr3 (by decide)
            · exact iff_of_false hr4 (by decide)
            · exact iff_of_false hr5 (by decide)
            · exact iff_of_false (hsr_uniq 5 0 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 5 1 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 5 2 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 5 3 (by decide) hj) (by decide)
            · exact iff_of_false (hsr_uniq 5 4 (by decide) hj) (by decide)
            · exact iff_of_true hj (by decide)
        · push Not at hsr
          refine ⟨15, d6Subgroup_mem_eq_of_pred S 15 fun g ↦ ?_⟩
          rcases g with i | i <;> rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
          · exact iff_of_true h1S (by decide)
          · exact iff_of_false hr1 (by decide)
          · exact iff_of_false hr2 (by decide)
          · exact iff_of_false hr3 (by decide)
          · exact iff_of_false hr4 (by decide)
          · exact iff_of_false hr5 (by decide)
          · exact iff_of_false (hsr 0) (by decide)
          · exact iff_of_false (hsr 1) (by decide)
          · exact iff_of_false (hsr 2) (by decide)
          · exact iff_of_false (hsr 3) (by decide)
          · exact iff_of_false (hsr 4) (by decide)
          · exact iff_of_false (hsr 5) (by decide)

end BoolSubgroups

/-! ### Pairwise non-conjugacy, Lemma 1 soundness, and full exhaustiveness -/

section Exhaustiveness

private def d6Lemma1HIdx (i : Fin 17) : Fin 16 :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 6
  | 4 => 14
  | 5 => 4
  | 6 => 9
  | 7 => 1
  | 8 => 8
  | 9 => 1
  | 10 => 7
  | 11 => 14
  | 12 => 8
  | 13 => 15
  | 14 => 9
  | 15 => 4
  | _ => 6

private def d6Lemma1KIdx (i : Fin 17) : Fin 16 :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 6
  | 4 => 14
  | 5 => 9
  | 6 => 9
  | 7 => 8
  | 8 => 8
  | 9 => 15
  | 10 => 15
  | 11 => 15
  | 12 => 15
  | 13 => 15
  | 14 => 15
  | 15 => 8
  | _ => 14

private lemma d6Subgroup_eq_all16 :
    (⊤ : Subgroup d6PermGroup) = all16Subgroup 0 ∧
    d6SubgroupZ6 = all16Subgroup 1 ∧
    d6SubgroupS13 = all16Subgroup 2 ∧
    d6SubgroupZ2xZ2Vert = all16Subgroup 4 ∧
    d6SubgroupZ2xZ2Edge = all16Subgroup 6 ∧
    d6SubgroupZ3 = all16Subgroup 7 ∧
    d6SubgroupZ2Rot3 = all16Subgroup 8 ∧
    d6SubgroupZ2Vert = all16Subgroup 9 ∧
    d6SubgroupZ2Edge = all16Subgroup 14 ∧
    (⊥ : Subgroup d6PermGroup) = all16Subgroup 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine d6Subgroup_mem_eq_of_pred ⊤ 0 fun g ↦ ?_; simp [all16Pred]
  · refine d6Subgroup_mem_eq_of_pred d6SubgroupZ6 1 fun g ↦ ?_
    constructor
    · intro hg
      have hle : d6SubgroupZ6 ≤ all16Subgroup 1 := (Subgroup.closure_le (all16Subgroup 1)).mpr (by
        rintro x rfl
        simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_r_one, mem_all16Subgroup_iff]
        decide)
      exact (mem_all16Subgroup_iff 1 g).mp (hle hg)
    · intro hg
      have hg' : ∃ j : ZMod 6, g = .r j := by
        rcases g with j | j
        · exact ⟨j, rfl⟩
        · simp [all16Pred, dToBF] at hg
      rcases hg' with ⟨j, rfl⟩
      exact d6_r_one_mem_iff_all d6SubgroupZ6
        (dihedralSixEquivD6PermGroup_r_one ▸ Subgroup.subset_closure rfl) j
  · refine d6Subgroup_mem_eq_of_pred d6SubgroupS13 2 fun g ↦ ?_
    constructor
    · intro hg
      have hle : d6SubgroupS13 ≤ all16Subgroup 2 :=
        (Subgroup.closure_le (all16Subgroup 2)).mpr (by
        rintro x (rfl | rfl)
        · simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_r_one, ← map_pow,
            mem_all16Subgroup_iff]; decide
        · simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_sr_zero,
            mem_all16Subgroup_iff]; decide)
      exact (mem_all16Subgroup_iff 2 g).mp (hle hg)
    · intro hg
      have hr2 : dihedralSixEquivD6PermGroup (.r 2) ∈ d6SubgroupS13 := by
        have h : (.r 2 : DihedralGroup 6) = (.r 1) ^ 2 := by decide
        rw [h, map_pow, dihedralSixEquivD6PermGroup_r_one]
        exact Subgroup.subset_closure (by simp)
      have hs0 : dihedralSixEquivD6PermGroup (.sr 0) ∈ d6SubgroupS13 := by
        rw [dihedralSixEquivD6PermGroup_sr_zero]; exact Subgroup.subset_closure (by simp)
      rcases g with j | j <;> rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (.r 0 : DihedralGroup 6) = 1 from rfl, map_one]; exact one_mem _
      · exfalso; revert hg; decide
      · exact hr2
      · exfalso; revert hg; decide
      · rw [show (.r 4 : DihedralGroup 6) = (.r 2) ^ 2 by decide, map_pow]; exact pow_mem hr2 2
      · exfalso; revert hg; decide
      · exact hs0
      · exfalso; revert hg; decide
      · rw [show (.sr 2 : DihedralGroup 6) = .sr 0 * .r 2 by decide, map_mul]; exact mul_mem hs0 hr2
      · exfalso; revert hg; decide
      · rw [show (.sr 4 : DihedralGroup 6) = .sr 0 * (.r 2) ^ 2 by decide, map_mul, map_pow]
        exact mul_mem hs0 (pow_mem hr2 2)
      · exfalso; revert hg; decide
  · refine d6Subgroup_mem_eq_of_pred d6SubgroupZ2xZ2Vert 4 fun g ↦ ?_
    constructor
    · intro hg
      have hle : d6SubgroupZ2xZ2Vert ≤ all16Subgroup 4 :=
        (Subgroup.closure_le (all16Subgroup 4)).mpr (by
        rintro x (rfl | rfl)
        · simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_r_one, ← map_pow,
            mem_all16Subgroup_iff]; decide
        · simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_sr_zero,
            mem_all16Subgroup_iff]; decide)
      exact (mem_all16Subgroup_iff 4 g).mp (hle hg)
    · intro hg
      have hr3 : dihedralSixEquivD6PermGroup (.r 3) ∈ d6SubgroupZ2xZ2Vert := by
        have h : (.r 3 : DihedralGroup 6) = (.r 1) ^ 3 := by decide
        rw [h, map_pow, dihedralSixEquivD6PermGroup_r_one]
        exact Subgroup.subset_closure (by simp)
      have hs0 : dihedralSixEquivD6PermGroup (.sr 0) ∈ d6SubgroupZ2xZ2Vert := by
        rw [dihedralSixEquivD6PermGroup_sr_zero]; exact Subgroup.subset_closure (by simp)
      rcases g with j | j <;> rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (.r 0 : DihedralGroup 6) = 1 from rfl, map_one]; exact one_mem _
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exact hr3
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exact hs0
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · rw [show (.sr 3 : DihedralGroup 6) = .sr 0 * .r 3 by decide, map_mul]; exact mul_mem hs0 hr3
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
  · refine d6Subgroup_mem_eq_of_pred d6SubgroupZ2xZ2Edge 6 fun g ↦ ?_
    constructor
    · intro hg
      have hle : d6SubgroupZ2xZ2Edge ≤ all16Subgroup 6 :=
        (Subgroup.closure_le (all16Subgroup 6)).mpr (by
        rintro x (rfl | rfl)
        · simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_r_one, ← map_pow,
            mem_all16Subgroup_iff]; decide
        · simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_sr_five,
            mem_all16Subgroup_iff]; decide)
      exact (mem_all16Subgroup_iff 6 g).mp (hle hg)
    · intro hg
      have hr3 : dihedralSixEquivD6PermGroup (.r 3) ∈ d6SubgroupZ2xZ2Edge := by
        have h : (.r 3 : DihedralGroup 6) = (.r 1) ^ 3 := by decide
        rw [h, map_pow, dihedralSixEquivD6PermGroup_r_one]
        exact Subgroup.subset_closure (by simp)
      have hs5 : dihedralSixEquivD6PermGroup (.sr 5) ∈ d6SubgroupZ2xZ2Edge := by
        rw [dihedralSixEquivD6PermGroup_sr_five]; exact Subgroup.subset_closure (by simp)
      rcases g with j | j <;> rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (.r 0 : DihedralGroup 6) = 1 from rfl, map_one]; exact one_mem _
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exact hr3
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · rw [show (.sr 2 : DihedralGroup 6) = .sr 5 * .r 3 by decide, map_mul]; exact mul_mem hs5 hr3
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exact hs5
  · refine d6Subgroup_mem_eq_of_pred d6SubgroupZ3 7 fun g ↦ ?_
    constructor
    · intro hg
      have hle : d6SubgroupZ3 ≤ all16Subgroup 7 := (Subgroup.closure_le (all16Subgroup 7)).mpr (by
        rintro x rfl
        simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_r_one, ← map_pow,
          mem_all16Subgroup_iff]; decide)
      exact (mem_all16Subgroup_iff 7 g).mp (hle hg)
    · intro hg
      have hr2 : dihedralSixEquivD6PermGroup (.r 2) ∈ d6SubgroupZ3 := by
        have h : (.r 2 : DihedralGroup 6) = (.r 1) ^ 2 := by decide
        rw [h, map_pow, dihedralSixEquivD6PermGroup_r_one]; exact Subgroup.subset_closure rfl
      rcases g with j | j <;> rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (.r 0 : DihedralGroup 6) = 1 from rfl, map_one]; exact one_mem _
      · exfalso; revert hg; decide
      · exact hr2
      · exfalso; revert hg; decide
      · rw [show (.r 4 : DihedralGroup 6) = (.r 2) ^ 2 by decide, map_pow]; exact pow_mem hr2 2
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
  · refine d6Subgroup_mem_eq_of_pred d6SubgroupZ2Rot3 8 fun g ↦ ?_
    constructor
    · intro hg
      have hle : d6SubgroupZ2Rot3 ≤ all16Subgroup 8 :=
        (Subgroup.closure_le (all16Subgroup 8)).mpr (by
        rintro x rfl
        simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_r_one, ← map_pow,
          mem_all16Subgroup_iff]; decide)
      exact (mem_all16Subgroup_iff 8 g).mp (hle hg)
    · intro hg
      have hr3 : dihedralSixEquivD6PermGroup (.r 3) ∈ d6SubgroupZ2Rot3 := by
        have h : (.r 3 : DihedralGroup 6) = (.r 1) ^ 3 := by decide
        rw [h, map_pow, dihedralSixEquivD6PermGroup_r_one]; exact Subgroup.subset_closure rfl
      rcases g with j | j <;> rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (.r 0 : DihedralGroup 6) = 1 from rfl, map_one]; exact one_mem _
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exact hr3
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
  · refine d6Subgroup_mem_eq_of_pred d6SubgroupZ2Vert 9 fun g ↦ ?_
    constructor
    · intro hg
      have hle : d6SubgroupZ2Vert ≤ all16Subgroup 9 :=
        (Subgroup.closure_le (all16Subgroup 9)).mpr (by
        rintro x rfl
        simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_sr_zero,
          mem_all16Subgroup_iff]; decide)
      exact (mem_all16Subgroup_iff 9 g).mp (hle hg)
    · intro hg
      have hs0 : dihedralSixEquivD6PermGroup (.sr 0) ∈ d6SubgroupZ2Vert := by
        rw [dihedralSixEquivD6PermGroup_sr_zero]; exact Subgroup.subset_closure rfl
      rcases g with j | j <;> rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (.r 0 : DihedralGroup 6) = 1 from rfl, map_one]; exact one_mem _
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exact hs0
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
  · refine d6Subgroup_mem_eq_of_pred d6SubgroupZ2Edge 14 fun g ↦ ?_
    constructor
    · intro hg
      have hle : d6SubgroupZ2Edge ≤ all16Subgroup 14 :=
        (Subgroup.closure_le (all16Subgroup 14)).mpr (by
        rintro x rfl
        simp only [SetLike.mem_coe, ← dihedralSixEquivD6PermGroup_sr_five,
          mem_all16Subgroup_iff]; decide)
      exact (mem_all16Subgroup_iff 14 g).mp (hle hg)
    · intro hg
      have hs5 : dihedralSixEquivD6PermGroup (.sr 5) ∈ d6SubgroupZ2Edge := by
        rw [dihedralSixEquivD6PermGroup_sr_five]; exact Subgroup.subset_closure rfl
      rcases g with j | j <;> rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (.r 0 : DihedralGroup 6) = 1 from rfl, map_one]; exact one_mem _
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exfalso; revert hg; decide
      · exact hs5
  · refine d6Subgroup_mem_eq_of_pred ⊥ 15 fun g ↦ ?_
    rw [Subgroup.mem_bot, EmbeddingLike.map_eq_one_iff]
    rcases g with j | j <;> rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

private lemma d6Lemma1H_eq_all16 (i : Fin 17) : d6Lemma1H i = all16Subgroup (d6Lemma1HIdx i) := by
  have h := d6Subgroup_eq_all16
  rcases i with ⟨i, hi⟩
  interval_cases i
  all_goals first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 |
    exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.1 |
    exact h.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2

private lemma d6Lemma1K_eq_all16 (i : Fin 17) : d6Lemma1K i = all16Subgroup (d6Lemma1KIdx i) := by
  have h := d6Subgroup_eq_all16
  rcases i with ⟨i, hi⟩
  interval_cases i
  all_goals first | exact h.1 | exact h.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.2.1 |
    exact h.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2

private lemma all16_conj_eq_iff (a b : Fin 16) (g : DihedralGroup 6) :
    (all16Subgroup a).map (MulAut.conj (dihedralSixEquivD6PermGroup g)).toMonoidHom =
        all16Subgroup b ↔
      ∀ x : Bool × Fin 6, all16Pred a x = all16Pred b (bFConj (dToBF g) x) := by
  constructor
  · intro h x
    have hiff : all16Pred a (dToBF (bFToD x)) = true ↔
        all16Pred b (dToBF (g * bFToD x * g⁻¹)) = true := by
      have hmem : dihedralSixEquivD6PermGroup (g * bFToD x * g⁻¹) ∈
          (all16Subgroup a).map (MulAut.conj (dihedralSixEquivD6PermGroup g)).toMonoidHom ↔
          dihedralSixEquivD6PermGroup (g * bFToD x * g⁻¹) ∈ all16Subgroup b := by
        rw [h]
      rw [mem_all16Subgroup_iff] at hmem
      have hlhs : dihedralSixEquivD6PermGroup (g * bFToD x * g⁻¹) ∈
          (all16Subgroup a).map (MulAut.conj (dihedralSixEquivD6PermGroup g)).toMonoidHom ↔
          all16Pred a (dToBF (bFToD x)) = true := by
        simp only [Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hy' : y = dihedralSixEquivD6PermGroup (bFToD x) := by
            have hinj := (MulAut.conj (dihedralSixEquivD6PermGroup g)).injective
            apply hinj; simpa [MulAut.conj_apply] using hyx
          subst hy'
          exact (mem_all16Subgroup_iff a (bFToD x)).mp hy
        · intro ha
          exact ⟨dihedralSixEquivD6PermGroup (bFToD x),
            (mem_all16Subgroup_iff a (bFToD x)).mpr ha, rfl⟩
      rw [hlhs] at hmem
      exact hmem
    rw [dToBF_bFToD, dToBF_conj, dToBF_bFToD] at hiff
    exact Bool.eq_iff_iff.mpr hiff
  · intro h
    ext γ
    obtain ⟨y, rfl⟩ := d6_element_cases γ
    rw [mem_all16Subgroup_iff]
    simp only [Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨z, hz, hzy⟩
      obtain ⟨u, rfl⟩ := d6_element_cases z
      rw [mem_all16Subgroup_iff] at hz
      have hyu : y = g * u * g⁻¹ := by
        apply dihedralSixEquivD6PermGroup.injective
        rw [map_mul, map_mul, map_inv, hzy]
      rw [hyu, dToBF_conj, ← h (dToBF u)]
      exact hz
    · intro hb
      refine ⟨dihedralSixEquivD6PermGroup (g⁻¹ * y * g), ?_, ?_⟩
      · rw [mem_all16Subgroup_iff]
        have hconj := h (dToBF (g⁻¹ * y * g))
        rw [← dToBF_conj, show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at hconj
        rw [hconj]; exact hb
      · rw [← map_inv, ← map_mul, ← map_mul]; exact congrArg _ (by group)

private lemma all16PairConjugate_iff (a₁ b₁ a₂ b₂ : Fin 16) :
    SubgroupPairConjugate (all16Subgroup a₁) (all16Subgroup b₁)
        (all16Subgroup a₂) (all16Subgroup b₂) ↔
      ∃ g : Bool × Fin 6,
        (∀ x : Bool × Fin 6, all16Pred a₁ x = all16Pred a₂ (bFConj g x)) ∧
        (∀ x : Bool × Fin 6, all16Pred b₁ x = all16Pred b₂ (bFConj g x)) := by
  constructor
  · rintro ⟨γ, hH, hK⟩
    obtain ⟨g, rfl⟩ := d6_element_cases γ
    exact ⟨dToBF g, (all16_conj_eq_iff a₁ a₂ g).mp hH, (all16_conj_eq_iff b₁ b₂ g).mp hK⟩
  · rintro ⟨g, hH, hK⟩
    refine ⟨dihedralSixEquivD6PermGroup (bFToD g), ?_, ?_⟩
    · exact (all16_conj_eq_iff a₁ a₂ (bFToD g)).mpr (by simpa [dToBF_bFToD] using hH)
    · exact (all16_conj_eq_iff b₁ b₂ (bFToD g)).mpr (by simpa [dToBF_bFToD] using hK)

/-- Pairwise non-conjugacy of all 17 Lemma 1 $(H, K)$ classes (the 14 Table 1 $1:1$ rows and the
3 excluded $1:2$ classes) in `d6PermGroup`. -/
theorem d6Lemma1_pairwise_not_conjugate :
    ∀ i j : Fin 17, i ≠ j →
      ¬ SubgroupPairConjugate (d6Lemma1H i) (d6Lemma1K i) (d6Lemma1H j) (d6Lemma1K j) := by
  intro i j hij hconj
  rw [d6Lemma1H_eq_all16 i, d6Lemma1K_eq_all16 i, d6Lemma1H_eq_all16 j, d6Lemma1K_eq_all16 j,
    all16PairConjugate_iff] at hconj
  have hdec : ∀ (i j : Fin 17), i ≠ j →
      ¬ ∃ g : Bool × Fin 6,
        (∀ x : Bool × Fin 6, all16Pred (d6Lemma1HIdx i) x =
          all16Pred (d6Lemma1HIdx j) (bFConj g x)) ∧
        (∀ x : Bool × Fin 6, all16Pred (d6Lemma1KIdx i) x =
          all16Pred (d6Lemma1KIdx j) (bFConj g x)) := by decide
  exact hdec i j hij hconj

private def isIsotropyIdx (k : Fin 16) : Bool :=
  match k.val with
  | 1 | 3 | 7 => false
  | _ => true

private lemma all16_nonIsotropy_excluded {E : Type*} (v₀ : Fin 6 → E) (k : Fin 16)
    (hk : isIsotropyIdx k = false) : all16Subgroup k ≠ spatialStabilizer v₀ := by
  rcases k with ⟨k, hk_lt⟩
  interval_cases k <;> simp only [isIsotropyIdx] at hk <;> cases hk
  · change all16Subgroup 1 ≠ spatialStabilizer v₀
    have hZ6 : d6SubgroupZ6 = Subgroup.zpowers hexRotG := by rw [Subgroup.zpowers_eq_closure]; rfl
    rw [← d6Subgroup_eq_all16.2.1, hZ6]
    exact zpowers_hexRot_not_spatialStabilizer E v₀
  · intro heq
    have hconst : ∀ i : Fin 6, v₀ i = v₀ 0 := by
      have step : ∀ a b : Fin 6,
          (∃ g : DihedralGroup 6, all16Pred 3 (dToBF g) = true ∧
            (dihedralSixToPerm g)⁻¹ b = a) → v₀ a = v₀ b := by
        rintro a b ⟨g, hg, rfl⟩
        have hmemS : dihedralSixEquivD6PermGroup g ∈ spatialStabilizer v₀ :=
          heq ▸ (mem_all16Subgroup_iff 3 g).mpr hg
        rw [mem_spatialStabilizer_iff] at hmemS
        have h1 := congr_fun hmemS b
        rw [permAct_apply] at h1
        exact h1
      have h2 : v₀ 2 = v₀ 0 := step 2 0 ⟨.r 4, by decide, by decide⟩
      have h4 : v₀ 4 = v₀ 0 := step 4 0 ⟨.r 2, by decide, by decide⟩
      have h1 : v₀ 1 = v₀ 0 := step 1 0 ⟨.sr 5, by decide, by decide⟩
      have h3 : v₀ 3 = v₀ 0 := step 3 0 ⟨.sr 3, by decide, by decide⟩
      have h5 : v₀ 5 = v₀ 0 := step 5 0 ⟨.sr 1, by decide, by decide⟩
      intro i; fin_cases i <;> first | rfl | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    have htop : spatialStabilizer v₀ = ⊤ := by
      rw [eq_top_iff]; intro γ _
      rw [mem_spatialStabilizer_iff]; funext t
      rw [permAct_apply]
      rw [hconst _, hconst t]
    have hmem : dihedralSixEquivD6PermGroup (.r 1) ∈ all16Subgroup 3 := by
      change dihedralSixEquivD6PermGroup (.r 1) ∈ all16Subgroup ⟨3, hk_lt⟩
      rw [heq, htop]; exact Subgroup.mem_top _
    rw [mem_all16Subgroup_iff] at hmem
    revert hmem; decide
  · change all16Subgroup 7 ≠ spatialStabilizer v₀
    have hZ3 : d6SubgroupZ3 = Subgroup.zpowers (hexRotG ^ 2) := by
      rw [Subgroup.zpowers_eq_closure]; rfl
    rw [← d6Subgroup_eq_all16.2.2.2.2.2.1, hZ3]
    exact zpowers_hexRot_sq_not_spatialStabilizer E v₀

private lemma isNormal_all16_iff (hIdx kIdx : Fin 16) :
    (∀ x ∈ all16Subgroup kIdx, ∀ g ∈ all16Subgroup hIdx, g * x * g⁻¹ ∈ all16Subgroup kIdx) ↔
      (∀ x : Bool × Fin 6, all16Pred kIdx x = true →
        ∀ g : Bool × Fin 6, all16Pred hIdx g = true →
          all16Pred kIdx (bFConj g x) = true) := by
  constructor
  · intro h x hx g hg
    have hmem := h (dihedralSixEquivD6PermGroup (bFToD x))
      ((mem_all16Subgroup_iff kIdx _).mpr (by rwa [dToBF_bFToD]))
      (dihedralSixEquivD6PermGroup (bFToD g))
      ((mem_all16Subgroup_iff hIdx _).mpr (by rwa [dToBF_bFToD]))
    rw [← map_inv, ← map_mul, ← map_mul, mem_all16Subgroup_iff, dToBF_conj,
      dToBF_bFToD, dToBF_bFToD] at hmem
    exact hmem
  · intro h γ hγ δ hδ
    obtain ⟨x, rfl⟩ := d6_element_cases γ
    obtain ⟨g, rfl⟩ := d6_element_cases δ
    rw [mem_all16Subgroup_iff] at hγ hδ
    rw [← map_inv, ← map_mul, ← map_mul, mem_all16Subgroup_iff, dToBF_conj]
    exact h _ hγ _ hδ

private lemma isCyclic_quot_all16_iff (hIdx kIdx : Fin 16)
    (_hle : all16Subgroup kIdx ≤ all16Subgroup hIdx)
    [hnorm : ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx)).Normal] :
    IsCyclic ((all16Subgroup hIdx) ⧸ ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx))) ↔
      ∃ g : Bool × Fin 6, all16Pred hIdx g = true ∧
        ∀ x : Bool × Fin 6, all16Pred hIdx x = true →
          ∃ n : Fin 12, all16Pred kIdx (bFMul x (bFInv (bFPow g n.val))) = true := by
  constructor
  · intro hcyc
    obtain ⟨qgen, hqgen⟩ := hcyc.exists_generator
    obtain ⟨γgen, hγgen⟩ := QuotientGroup.mk_surjective qgen
    let q0 : (all16Subgroup hIdx) ⧸ ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx)) :=
      QuotientGroup.mk γgen
    have hq0_gen : ∀ q : (all16Subgroup hIdx) ⧸
        ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx)), q ∈ Subgroup.zpowers q0 := by
      simpa only [q0, hγgen] using hqgen
    obtain ⟨ggen, hggen⟩ := d6_element_cases γgen.1
    refine ⟨dToBF ggen, (mem_all16Subgroup_iff hIdx ggen).mp (hggen ▸ γgen.2), fun x hx ↦ ?_⟩
    have hxH : dihedralSixEquivD6PermGroup (bFToD x) ∈ all16Subgroup hIdx :=
      (mem_all16Subgroup_iff hIdx _).mpr (by rwa [dToBF_bFToD])
    obtain ⟨k, hk⟩ := hq0_gen (QuotientGroup.mk ⟨dihedralSixEquivD6PermGroup (bFToD x), hxH⟩)
    have hcard_le : Nat.card ((all16Subgroup hIdx) ⧸
        ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx))) ≤ 12 := by
      calc Nat.card ((all16Subgroup hIdx) ⧸
              ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx)))
          ≤ Nat.card (all16Subgroup hIdx) := by
            have := Subgroup.card_eq_card_quotient_mul_card_subgroup
              ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx))
            exact Nat.le_of_dvd Nat.card_pos ⟨_, this⟩
        _ ≤ Nat.card d6PermGroup := by
            have := Subgroup.card_subgroup_dvd_card (all16Subgroup hIdx)
            exact Nat.le_of_dvd (by rw [card_d6PermGroup]; norm_num) (card_d6PermGroup ▸ this)
        _ = 12 := card_d6PermGroup
    have hord_pos : 0 < orderOf q0 := orderOf_pos q0
    have hord_le : orderOf q0 ≤ 12 := by
      rw [← Nat.card_zpowers]
      exact (Nat.le_of_dvd Nat.card_pos
        (Subgroup.card_subgroup_dvd_card (Subgroup.zpowers q0))).trans hcard_le
    let m : ℕ := (k % (orderOf q0 : ℤ)).toNat
    have hm_lt : m < 12 := by
      have hmod_nonneg : 0 ≤ k % (orderOf q0 : ℤ) :=
        Int.emod_nonneg k (Int.natCast_ne_zero.mpr hord_pos.ne')
      have hmod_lt : k % (orderOf q0 : ℤ) < (orderOf q0 : ℤ) :=
        Int.emod_lt_of_pos k (Int.natCast_pos.mpr hord_pos)
      omega
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    have hpow_eq : q0 ^ (m : ℤ) = q0 ^ k := by
      have hm_eq : (m : ℤ) = k % (orderOf q0 : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hord_pos.ne'))
      rw [hm_eq]
      exact zpow_mod_orderOf q0 k
    rw [zpow_natCast] at hpow_eq
    have hmk : QuotientGroup.mk (γgen ^ m) =
        (QuotientGroup.mk ⟨dihedralSixEquivD6PermGroup (bFToD x), hxH⟩ :
          (all16Subgroup hIdx) ⧸ ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx))) := by
      change q0 ^ m = _
      change q0 ^ k = _ at hk
      rw [hpow_eq, hk]
    have hmem : (⟨dihedralSixEquivD6PermGroup (bFToD x), hxH⟩ : all16Subgroup hIdx) *
        (γgen ^ m)⁻¹ ∈ (all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx) := by
      rw [← div_eq_mul_inv]
      exact QuotientGroup.eq_iff_div_mem.mp hmk.symm
    change dihedralSixEquivD6PermGroup (bFToD x) * (γgen.1 ^ m)⁻¹ ∈ all16Subgroup kIdx at hmem
    rw [hggen, ← map_pow, ← map_inv, ← map_mul, mem_all16Subgroup_iff, dToBF_mul, dToBF_inv,
      dToBF_pow, dToBF_bFToD] at hmem
    exact hmem
  · rintro ⟨g, hg, hgen⟩
    have hgH : dihedralSixEquivD6PermGroup (bFToD g) ∈ all16Subgroup hIdx :=
      (mem_all16Subgroup_iff hIdx _).mpr (by rwa [dToBF_bFToD])
    let qg : (all16Subgroup hIdx) ⧸ ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx)) :=
      QuotientGroup.mk ⟨dihedralSixEquivD6PermGroup (bFToD g), hgH⟩
    refine ⟨⟨qg, fun q ↦ ?_⟩⟩
    obtain ⟨γsub, rfl⟩ := QuotientGroup.mk_surjective q
    rcases γsub with ⟨γ, hγ⟩
    obtain ⟨x, rfl⟩ := d6_element_cases γ
    have hxH : dihedralSixEquivD6PermGroup x ∈ all16Subgroup hIdx := hγ
    rw [mem_all16Subgroup_iff] at hγ
    obtain ⟨n, hn⟩ := hgen (dToBF x) hγ
    refine ⟨(n.val : ℤ), ?_⟩
    change qg ^ (n.val : ℤ) = QuotientGroup.mk ⟨dihedralSixEquivD6PermGroup x, hxH⟩
    rw [zpow_natCast]
    change (QuotientGroup.mk ⟨dihedralSixEquivD6PermGroup (bFToD g), hgH⟩ :
        (all16Subgroup hIdx) ⧸ ((all16Subgroup kIdx).subgroupOf (all16Subgroup hIdx))) ^ n.val =
      QuotientGroup.mk ⟨dihedralSixEquivD6PermGroup x, hxH⟩
    rw [← QuotientGroup.mk_pow, eq_comm, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
    change dihedralSixEquivD6PermGroup x *
      (dihedralSixEquivD6PermGroup (bFToD g) ^ n.val)⁻¹ ∈ all16Subgroup kIdx
    rw [← map_pow, ← map_inv, ← map_mul, mem_all16Subgroup_iff, dToBF_mul, dToBF_inv, dToBF_pow,
      dToBF_bFToD]
    exact hn

private theorem all16_lemma1_exhaustive_dec :
    ∀ hIdx kIdx : Fin 16,
      isIsotropyIdx kIdx = true →
      (∀ x : Bool × Fin 6, all16Pred kIdx x = true → all16Pred hIdx x = true) →
      (∀ x : Bool × Fin 6, all16Pred kIdx x = true →
        ∀ g : Bool × Fin 6, all16Pred hIdx g = true →
          all16Pred kIdx (bFConj g x) = true) →
      (∃ g : Bool × Fin 6, all16Pred hIdx g = true ∧
        ∀ x : Bool × Fin 6, all16Pred hIdx x = true →
          ∃ n : Fin 12, all16Pred kIdx (bFMul x (bFInv (bFPow g n.val))) = true) →
      ∃ m : Fin 17, ∃ g : Bool × Fin 6,
        (∀ x : Bool × Fin 6, all16Pred hIdx x = all16Pred (d6Lemma1HIdx m) (bFConj g x)) ∧
        (∀ x : Bool × Fin 6, all16Pred kIdx x = all16Pred (d6Lemma1KIdx m) (bFConj g x)) := by
  decide

/-- **Complete conjugacy-exhaustiveness of Lemma 1**: for any type $E$ and any pair of subgroups
$(H, K)$ of $D_6$ satisfying Lemma 1(a)–(b) ($K$ is an isotropy subgroup for the $D_6$ permutation
action on `Fin 6 → E`, $K \trianglelefteq H$, and $H / K$ is cyclic), $(H, K)$ is conjugate in
$D_6$ to either one of the 14 Table 1 $1:1$ rows (`d6PatternH row`, `d6PatternK row`) or one of the
3 excluded $1:2$ pairs (`d6ExcludedH idx`, `d6ExcludedK idx`). -/
theorem lemma1_subgroup_pairs_exhaustive
    {E : Type*} (v₀ : Fin 6 → E) {H K : Subgroup d6PermGroup}
    (hiso : K = spatialStabilizer v₀)
    (hKH : K ≤ H)
    (hNorm : (K.subgroupOf H).Normal)
    (hCyc : IsCyclic (H ⧸ K.subgroupOf H)) :
    (∃ row : Fin 14, SubgroupPairConjugate H K (d6PatternH row) (d6PatternK row)) ∨
      (∃ idx : Fin 3, SubgroupPairConjugate H K (d6ExcludedH idx) (d6ExcludedK idx)) := by
  obtain ⟨hIdx, rfl⟩ := exists_all16Subgroup_eq H
  obtain ⟨kIdx, rfl⟩ := exists_all16Subgroup_eq K
  have hk_iso : isIsotropyIdx kIdx = true := by
    by_contra hfalse
    have hk_f : isIsotropyIdx kIdx = false := Bool.eq_false_iff.mpr hfalse
    exact all16_nonIsotropy_excluded v₀ kIdx hk_f hiso
  have hk_le : ∀ x : Bool × Fin 6, all16Pred kIdx x = true → all16Pred hIdx x = true := by
    intro x hx
    have hmem := hKH ((mem_all16Subgroup_iff kIdx _).mpr (by rwa [dToBF_bFToD]))
    rw [mem_all16Subgroup_iff, dToBF_bFToD] at hmem
    exact hmem
  have hk_norm : ∀ x : Bool × Fin 6, all16Pred kIdx x = true →
      ∀ g : Bool × Fin 6, all16Pred hIdx g = true → all16Pred kIdx (bFConj g x) = true := by
    refine (isNormal_all16_iff hIdx kIdx).mp fun x hx g hg ↦ ?_
    have hconj := hNorm.conj_mem ⟨x, hKH hx⟩ hx ⟨g, hg⟩
    simpa [Subgroup.mem_subgroupOf] using hconj
  have hcyc_dec := (@isCyclic_quot_all16_iff hIdx kIdx hKH hNorm).mp hCyc
  obtain ⟨m, hconj⟩ := all16_lemma1_exhaustive_dec hIdx kIdx hk_iso hk_le hk_norm hcyc_dec
  have hconj' : SubgroupPairConjugate (all16Subgroup hIdx) (all16Subgroup kIdx)
      (d6Lemma1H m) (d6Lemma1K m) := by
    rw [d6Lemma1H_eq_all16 m, d6Lemma1K_eq_all16 m, all16PairConjugate_iff]
    exact hconj
  by_cases hm : m.val < 14
  · left; exact ⟨⟨m.val, hm⟩, by simpa only [d6Lemma1H, d6Lemma1K, hm, ↓reduceDIte] using hconj'⟩
  · right
    have hm' : ¬ m.val < 14 := hm
    exact ⟨⟨m.val - 14, by omega⟩,
      by simpa only [d6Lemma1H, d6Lemma1K, hm', ↓reduceDIte] using hconj'⟩

private def all16WitnessVec (m : ℕ) : Fin 6 → ℕ :=
  match m with
  | 0 => ![0, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 1, 0, 1]
  | 2 => ![0, 1, 0, 1, 0, 1]
  | 3 => ![0, 0, 1, 0, 0, 1]
  | 4 => ![0, 0, 1, 2, 2, 1]
  | 5 => ![0, 1, 2, 3, 2, 1]
  | 6 => ![0, 1, 2, 3, 2, 1]
  | 7 => ![0, 1, 2, 0, 1, 2]
  | 8 => ![0, 1, 2, 0, 1, 2]
  | 9 => ![0, 1, 2, 3, 4, 5]
  | 10 => ![0, 1, 2, 3, 4, 5]
  | 11 => ![0, 1, 2, 3, 4, 5]
  | 12 => ![0, 1, 2, 3, 4, 5]
  | 13 => ![0, 1, 2, 3, 4, 5]
  | 14 => ![0, 1, 2, 3, 4, 5]
  | 15 => ![0, 1, 2, 0, 1, 2]
  | _ => ![0, 0, 1, 2, 2, 1]

private lemma all16_lemma1_witness_dec :
    ∀ (i : Fin 17) (g : Bool × Fin 6),
      all16Pred (d6Lemma1KIdx i) g = true ↔
        ∀ j : Fin 6,
          all16WitnessVec i.val ((dihedralSixToPerm (bFToD g))⁻¹ j) =
            all16WitnessVec i.val j := by
  decide

/-- Soundness of all 17 Lemma 1 $(H, K)$ classes: every one of the 14 Table 1 rows and 3 excluded
$1:2$ classes satisfies Lemma 1(a) (spatial isotropy on $\mathbb{R}^6$ and on $(\mathbb{R}^m)^6$
for $m \ge 2$), Lemma 1(b) ($K \trianglelefteq H$ with $H / K$ cyclic), and Lemma 1(c)
(2-orbit dichotomy $H = K \vee H = N(K)$). -/
theorem d6Lemma1_satisfies_lemma1 (i : Fin 17) :
    (∃ v₀ : Fin 6 → ℝ, d6Lemma1K i = spatialStabilizer v₀) ∧
    (∀ m : ℕ, 2 ≤ m → ∃ v₀ : Fin 6 → EuclideanSpace ℝ (Fin m),
      d6Lemma1K i = spatialStabilizer v₀) ∧
    (d6Lemma1K i ≤ d6Lemma1H i) ∧
    ((d6Lemma1K i).subgroupOf (d6Lemma1H i)).Normal ∧
    (∀ [((d6Lemma1K i).subgroupOf (d6Lemma1H i)).Normal],
      IsCyclic ((d6Lemma1H i) ⧸ ((d6Lemma1K i).subgroupOf (d6Lemma1H i)))) ∧
    (Module.finrank ℝ (fixedPointSubspace (E := ℝ) (d6Lemma1K i)) = 2 →
      d6Lemma1H i = d6Lemma1K i ∨
        d6Lemma1H i = Subgroup.normalizer (d6Lemma1K i : Set d6PermGroup)) := by
  have hK_le_H' : all16Subgroup (d6Lemma1KIdx i) ≤ all16Subgroup (d6Lemma1HIdx i) := by
    intro γ hγ
    obtain ⟨g, rfl⟩ := d6_element_cases γ
    rw [mem_all16Subgroup_iff] at hγ ⊢
    have hdec : ∀ (i : Fin 17) (x : Bool × Fin 6),
        all16Pred (d6Lemma1KIdx i) x = true → all16Pred (d6Lemma1HIdx i) x = true := by decide
    exact hdec i _ hγ
  have hnorm' :
      ((all16Subgroup (d6Lemma1KIdx i)).subgroupOf (all16Subgroup (d6Lemma1HIdx i))).Normal := by
    constructor
    rintro ⟨k, hkH⟩ hk ⟨h, hh⟩
    have hdec : ∀ (i : Fin 17) (x : Bool × Fin 6), all16Pred (d6Lemma1KIdx i) x = true →
        ∀ g : Bool × Fin 6, all16Pred (d6Lemma1HIdx i) g = true →
          all16Pred (d6Lemma1KIdx i) (bFConj g x) = true := by decide
    exact (isNormal_all16_iff _ _).mpr (hdec i) k hk h hh
  have hcyc' := (@isCyclic_quot_all16_iff _ _ hK_le_H' hnorm').mpr (by
    have hdec : ∀ i : Fin 17, ∃ g : Bool × Fin 6, all16Pred (d6Lemma1HIdx i) g = true ∧
        ∀ x : Bool × Fin 6, all16Pred (d6Lemma1HIdx i) x = true →
          ∃ n : Fin 12,
            all16Pred (d6Lemma1KIdx i) (bFMul x (bFInv (bFPow g n.val))) = true := by decide
    exact hdec i)
  have hK_le_H : d6Lemma1K i ≤ d6Lemma1H i := by
    rw [d6Lemma1H_eq_all16 i, d6Lemma1K_eq_all16 i]; exact hK_le_H'
  have hnorm : ((d6Lemma1K i).subgroupOf (d6Lemma1H i)).Normal := by
    constructor
    rintro ⟨k, hkH⟩ hk ⟨h, hh⟩
    have h1 : k ∈ all16Subgroup (d6Lemma1KIdx i) := (d6Lemma1K_eq_all16 i) ▸ hk
    have h2 : h ∈ all16Subgroup (d6Lemma1HIdx i) := (d6Lemma1H_eq_all16 i) ▸ hh
    have hres := hnorm'.conj_mem ⟨k, hK_le_H' h1⟩ h1 ⟨h, h2⟩
    change h * k * h⁻¹ ∈ d6Lemma1K i
    rw [d6Lemma1K_eq_all16 i]; exact hres
  have hcyc : ∀ [((d6Lemma1K i).subgroupOf (d6Lemma1H i)).Normal],
      IsCyclic ((d6Lemma1H i) ⧸ ((d6Lemma1K i).subgroupOf (d6Lemma1H i))) := by
    intro hN
    have hbij : ((all16Subgroup (d6Lemma1HIdx i)) ⧸
          ((all16Subgroup (d6Lemma1KIdx i)).subgroupOf (all16Subgroup (d6Lemma1HIdx i)))) ≃*
        ((d6Lemma1H i) ⧸ ((d6Lemma1K i).subgroupOf (d6Lemma1H i))) := by
      have hH := (d6Lemma1H_eq_all16 i).symm
      have hK := (d6Lemma1K_eq_all16 i).symm
      refine MulEquiv.ofBijective
        (QuotientGroup.map _ _ (MulEquiv.subgroupCongr hH).toMonoidHom ?_) ?_
      · intro x hx
        simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.subgroupCongr_apply,
          Subgroup.mem_subgroupOf] at hx ⊢
        rw [d6Lemma1K_eq_all16 i]; exact hx
      · constructor
        · intro a b hab
          obtain ⟨⟨xa, hxa⟩, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨⟨xb, hxb⟩, rfl⟩ := QuotientGroup.mk_surjective b
          have hab' :
              (QuotientGroup.mk (s := (d6Lemma1K i).subgroupOf (d6Lemma1H i))
                ⟨xa, hH ▸ hxa⟩) =
              QuotientGroup.mk ⟨xb, hH ▸ hxb⟩ := hab
          rw [QuotientGroup.eq] at hab' ⊢
          change xa⁻¹ * xb ∈ d6Lemma1K i at hab'
          rw [d6Lemma1K_eq_all16 i] at hab'; exact hab'
        · intro q
          obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
          refine ⟨QuotientGroup.mk ⟨x, hH.symm ▸ hx⟩, rfl⟩
    exact isCyclic_of_surjective hbij hbij.surjective
  have hiso_real : ∃ v₀ : Fin 6 → ℝ, d6Lemma1K i = spatialStabilizer v₀ := by
    refine ⟨fun j ↦ (all16WitnessVec i.val j : ℝ), ?_⟩
    rw [d6Lemma1K_eq_all16 i]
    ext γ
    obtain ⟨g, rfl⟩ := d6_element_cases γ
    rw [mem_all16Subgroup_iff, mem_spatialStabilizer_iff]
    have hcoe : ((dihedralSixEquivD6PermGroup g : d6PermGroup) : Equiv.Perm (Fin 6)) =
        dihedralSixToPerm g := rfl
    simp only [funext_iff, permAct_apply, hcoe, Nat.cast_inj]
    simpa only [bFToD_dToBF] using all16_lemma1_witness_dec i (dToBF g)
  obtain ⟨v₀, hv₀⟩ := hiso_real
  have hiso_euc : ∀ m : ℕ, 2 ≤ m →
      ∃ v₁ : Fin 6 → EuclideanSpace ℝ (Fin m), d6Lemma1K i = spatialStabilizer v₁ := by
    intro m hm
    let embed : ℝ → EuclideanSpace ℝ (Fin m) := fun r ↦
      (WithLp.equiv 2 (Fin m → ℝ)).symm (fun k ↦ if k.val = 0 then r else 0)
    have hinj : Function.Injective embed := fun a b hab ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, by omega⟩) hab
      simpa [embed] using h0
    refine ⟨fun j ↦ embed (v₀ j), ?_⟩
    rw [hv₀]
    ext γ
    simp only [mem_spatialStabilizer_iff, funext_iff, permAct_apply]
    exact forall_congr' fun j ↦ hinj.eq_iff.symm
  refine ⟨⟨v₀, hv₀⟩, hiso_euc, hK_le_H, hnorm, hcyc, fun hdim ↦ ?_⟩
  have hleN : d6Lemma1H i ≤ Subgroup.normalizer (d6Lemma1K i : Set d6PermGroup) := by
    intro h hh
    rw [Subgroup.mem_normalizer_iff]
    intro k
    constructor <;> intro hk
    · have hk' := hnorm.conj_mem ⟨k, hK_le_H hk⟩ hk ⟨h, hh⟩
      simpa [Subgroup.mem_subgroupOf] using hk'
    · have hk' := hnorm.conj_mem ⟨h * k * h⁻¹, hK_le_H hk⟩ hk ⟨h⁻¹, inv_mem hh⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hk'
      have hsimp : h⁻¹ * (h * k * h⁻¹) * h⁻¹⁻¹ = k := by group
      rwa [hsimp] at hk'
  exact subgroup_eq_self_or_normalizer_of_isotropy_of_finrank_eq_two hv₀ hdim hK_le_H hleN

private lemma excluded_not_conjugate_oneToOne
    {E : Type*} {s : ℝ → E}
    (hmin : ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ¬ Function.Periodic s θ)
    (hper : Function.Periodic s (2 * Real.pi)) (ϕ : Fin 6 → ℝ) (idx : Fin 3) :
    ¬ SubgroupPairConjugate
        (spatioTemporalSubgroup (fun t i ↦ s (t + ϕ i)))
        (spatialSymmetrySubgroup (fun t i ↦ s (t + ϕ i)))
        (d6ExcludedH idx) (d6ExcludedK idx) := by
  let X : ℝ → Fin 6 → E := fun t i ↦ s (t + ϕ i)
  rintro ⟨g, hgH, hgK⟩
  have hfix_transfer : ∀ δ ∈ d6ExcludedH idx, ∀ i₀ : Fin 6,
      (δ : Equiv.Perm (Fin 6)) i₀ = i₀ → δ ∈ d6ExcludedK idx := by
    intro δ hδ i₀ hfix
    rw [← hgH, Subgroup.mem_map] at hδ
    obtain ⟨γ, hγH, rfl⟩ := hδ
    have hγfix : (γ : Equiv.Perm (Fin 6)) ((g : Equiv.Perm (Fin 6))⁻¹ i₀) =
        (g : Equiv.Perm (Fin 6))⁻¹ i₀ := by
      have h1 : ((MulAut.conj g γ : d6PermGroup) : Equiv.Perm (Fin 6)) i₀ = i₀ := hfix
      change (g : Equiv.Perm (Fin 6)) ((γ : Equiv.Perm (Fin 6))
        ((g : Equiv.Perm (Fin 6))⁻¹ i₀)) = i₀ at h1
      exact ((g : Equiv.Perm (Fin 6)).eq_symm_apply).mpr h1
    have hγK : γ ∈ spatialSymmetrySubgroup X :=
      mem_spatialSymmetrySubgroup_of_fixed_of_oneToOne hmin hper ϕ hγH hγfix
    rw [← hgK, Subgroup.mem_map]
    exact ⟨γ, hγK, rfl⟩
  rcases idx with ⟨idx, hidx⟩
  interval_cases idx
  · have hmem : hexReflVertG ∈ d6ExcludedK 0 :=
      hfix_transfer hexReflVertG (Subgroup.subset_closure rfl) 0 (by simp)
    rw [d6ExcludedK, Subgroup.mem_bot] at hmem
    have h0 := congr_arg (fun γ : d6PermGroup ↦ (γ : Equiv.Perm (Fin 6)) 1) hmem
    simp only [coe_hexReflVertG, hexReflVert_apply, Subgroup.coe_one, Equiv.Perm.one_apply] at h0
    revert h0; decide
  · have hmem : hexReflVertG ∈ d6ExcludedK 1 :=
      hfix_transfer hexReflVertG (Subgroup.subset_closure (by simp)) 0 (by simp)
    rw [d6ExcludedK, d6Subgroup_eq_all16.2.2.2.2.2.2.1, ← dihedralSixEquivD6PermGroup_sr_zero,
      mem_all16Subgroup_iff] at hmem
    revert hmem; decide
  · have hmemH : hexRotG ^ 3 * hexReflEdgeG ∈ d6ExcludedH 2 :=
      mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    have hfix2 : ((hexRotG ^ 3 * hexReflEdgeG : d6PermGroup) : Equiv.Perm (Fin 6)) 2 = 2 := by
      simp [Subgroup.coe_mul, hexRot_pow_apply]
    have hmem : hexRotG ^ 3 * hexReflEdgeG ∈ d6ExcludedK 2 :=
      hfix_transfer (hexRotG ^ 3 * hexReflEdgeG) hmemH 2 hfix2
    have h2 : hexRotG ^ 3 * hexReflEdgeG = dihedralSixEquivD6PermGroup (.sr 2) := by
      have hs : (.sr 2 : DihedralGroup 6) = (.r 1) ^ 3 * .sr 5 := by decide
      rw [hs, map_mul, map_pow, dihedralSixEquivD6PermGroup_r_one,
        dihedralSixEquivD6PermGroup_sr_five]
    rw [d6ExcludedK, d6Subgroup_eq_all16.2.2.2.2.2.2.2.2.1, h2, mem_all16Subgroup_iff] at hmem
    revert hmem; decide

/-- **Table 1 $1:1$ conjugacy-exhaustiveness**: for any continuous $2\pi$-periodic $1:1$
phase-locked trajectory $X_i(t) = s(t + \phi_i)$ into a Hausdorff infinite state space $E$ whose
waveform $s$ has minimal period $2\pi$, the spatio-temporal/spatial symmetry pair $(H(X), K(X))$
is conjugate in $D_6$ to one of the 14 Table 1 rows (`d6PatternH row`, `d6PatternK row`). -/
theorem lemma1_oneToOne_exhaustive
    {E : Type*} [TopologicalSpace E] [T2Space E] [Infinite E] {s : ℝ → E}
    (ϕ : Fin 6 → ℝ)
    (hcont : Continuous fun t : ℝ ↦ fun i : Fin 6 ↦ s (t + ϕ i))
    (hmin : ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ¬ Function.Periodic s θ)
    (hper : Function.Periodic s (2 * Real.pi)) :
    ∃ row : Fin 14, SubgroupPairConjugate
      (spatioTemporalSubgroup (fun t i ↦ s (t + ϕ i)))
      (spatialSymmetrySubgroup (fun t i ↦ s (t + ϕ i)))
      (d6PatternH row) (d6PatternK row) := by
  let X : ℝ → Fin 6 → E := fun t i ↦ s (t + ϕ i)
  have hXper : Function.Periodic X (2 * Real.pi) := fun t ↦ by
    ext i
    change s (t + 2 * Real.pi + ϕ i) = s (t + ϕ i)
    rw [show t + 2 * Real.pi + ϕ i = (t + ϕ i) + 2 * Real.pi by ring, hper]
  obtain ⟨v₀, hv₀⟩ := exists_isotropy_eq_spatialSymmetrySubgroup X
  have hKH : spatialSymmetrySubgroup X ≤ spatioTemporalSubgroup X :=
    spatialSymmetrySubgroup_le_spatioTemporalSubgroup X
  have hNorm : ((spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X)).Normal :=
    spatialSymmetrySubgroup_normal_in_spatioTemporal X
  have hCyc : IsCyclic ((spatioTemporalSubgroup X) ⧸
      ((spatialSymmetrySubgroup X).subgroupOf (spatioTemporalSubgroup X))) :=
    isCyclic_spatioTemporal_quot_spatial hcont hXper
  rcases lemma1_subgroup_pairs_exhaustive v₀ hv₀ hKH hNorm hCyc with h14 | ⟨idx, hexcl⟩
  · exact h14
  · exact absurd hexcl (excluded_not_conjugate_oneToOne hmin hper ϕ idx)

/-- **Table 1 $1:1$ conjugacy-exhaustiveness on $(\mathbb{R}^m)^6$ ($m \ge 2$)**: specialization of
`Papers.arxiv_2609_08619.lemma1_oneToOne_exhaustive` to the oscillator state space
`EuclideanSpace ℝ (Fin m)` from Appendix C (`ChaosPaperPhaseDelays.tex:800`). -/
theorem lemma1_oneToOne_exhaustive_euclidean
    {m : ℕ} (hm : 2 ≤ m) {s : ℝ → EuclideanSpace ℝ (Fin m)}
    (hs : Continuous s)
    (hmin : ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ¬ Function.Periodic s θ)
    (hper : Function.Periodic s (2 * Real.pi)) (ϕ : Fin 6 → ℝ) :
    ∃ row : Fin 14, SubgroupPairConjugate
      (spatioTemporalSubgroup (fun t i ↦ s (t + ϕ i)))
      (spatialSymmetrySubgroup (fun t i ↦ s (t + ϕ i)))
      (d6PatternH row) (d6PatternK row) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', hm'⟩
  subst hm'
  have hcont : Continuous fun t : ℝ ↦ fun i : Fin 6 ↦ s (t + ϕ i) :=
    continuous_pi fun i ↦ hs.comp (continuous_id.add continuous_const)
  exact lemma1_oneToOne_exhaustive ϕ hcont hmin hper

end Exhaustiveness

end Papers.arxiv_2609_08619
