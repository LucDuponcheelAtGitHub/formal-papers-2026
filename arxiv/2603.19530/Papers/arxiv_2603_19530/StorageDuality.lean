module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Cote, Andy Sun, "On Locational Marginal
   Emissions in Electricity Markets: A Two-Layered Dispatch Mechanism and Its Fundamental
   Theorems", arXiv:2603.19530v1, https://arxiv.org/abs/2603.19530v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19530.StorageModel
import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Strong Duality and Lexicographic Equivalence for the Multi-Period Storage Model

Unconditional LP strong duality for the multi-period storage DC-OPF and
the Combined Storage Model, together with
the exact equivalence between the Combined Storage Model and lexicographic (two-layered) storage
dispatch from `arXiv:2603.19530v1`:

1. **Storage DC-OPF Strong Duality**:
   `storageDCOPF_strong_duality_of_primalOptimal` and `storageDCOPF_cost_eq_dualObj_of_optimal`,
   proved via
   `LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal`.
2. **Lexicographic Storage Dispatch & Combined Storage Model**:
   `StorageLexDCOPFOptimal`, `exists_storageCombinedFeasible_iff_storageDCOPFOptimal`,
   `exists_storageCombinedOptimal_iff_storageLexDCOPFOptimal`,
   `StorageCombinedOptimal.storageDCOPFOptimal`, and
   `StorageCombinedOptimal.storageLexDCOPFOptimal`.
3. **Combined Storage Model Strong Duality**:
   `storageCombined_strong_duality_of_primalOptimal` and
   `storageCombined_emissions_eq_dualObj_of_optimal`.

## Main declarations

- `Papers.arxiv_2603_19530.storageDCOPF_strong_duality_of_primalOptimal`,
  `Papers.arxiv_2603_19530.storageDCOPF_cost_eq_dualObj_of_optimal`.
- `Papers.arxiv_2603_19530.StorageLexDCOPFOptimal`,
  `Papers.arxiv_2603_19530.storageLexDCOPFOptimal_def`,
  `Papers.arxiv_2603_19530.storageLexDCOPFOptimal_iff`,
  `Papers.arxiv_2603_19530.exists_storageCombinedFeasible_iff_storageDCOPFOptimal`,
  `Papers.arxiv_2603_19530.exists_storageCombinedOptimal_iff_storageLexDCOPFOptimal`,
  `Papers.arxiv_2603_19530.StorageCombinedOptimal.storageDCOPFOptimal`,
  `Papers.arxiv_2603_19530.StorageCombinedOptimal.storageLexDCOPFOptimal`.
- `Papers.arxiv_2603_19530.storageCombined_strong_duality_of_primalOptimal`,
  `Papers.arxiv_2603_19530.storageCombined_emissions_eq_dualObj_of_optimal`.

## Source correspondence

- `managment_science_paper.tex` (`arXiv:2603.19530v1`):
  `Section 4`,
  `Appendix B` (`Eq. (Combined Storage Dual)`).

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2603_19530

/-! ### Private Summation, Boundary, and Equality-Inequality LP Helpers -/

section PrivateLPHelpers

private lemma sum_ite_neg {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    (∑ a : α, if p a then -f a else 0) = -(∑ a : α, if p a then f a else 0) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma sum_ite_and_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (c : α → β → ℝ) (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, (if p a ∧ q b then c a b else 0) * f a b) =
      ∑ a : α, if p a then (∑ b : β, if q b then c a b * f a b else 0) else 0 :=
  Finset.sum_congr rfl fun a _ ↦ by by_cases ha : p a <;> simp [ha, ite_mul]

private lemma sum_ite_castSucc_eq_succ {H : ℕ} (f : Fin H → ℝ) (t : Fin H) :
    (∑ u : Fin H, if u.castSucc = t.succ then f u else 0) =
      if h : t.val + 1 < H then f ⟨t.val + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t.val + 1, h⟩]
    · simp [Fin.ext_iff]
    · intro u _ hne
      have : u.castSucc ≠ t.succ := fun heq ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using heq))
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    have : u.castSucc ≠ t.succ := fun heq ↦
      h ((by simpa [Fin.ext_iff] using heq : u.val = t.val + 1) ▸ u.isLt)
    simp [this]

private lemma sum_ite_val_succ_eq_right {H : ℕ} (f : Fin H → ℝ) (t : Fin H) :
    (∑ t' : Fin H, if t.val + 1 = t'.val then f t' else 0) =
      if h : t.val + 1 < H then f ⟨t.val + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t.val + 1, h⟩]
    · simp
    · intro t' _ hne
      have : t.val + 1 ≠ t'.val := fun heq ↦ hne (Fin.ext heq.symm)
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun t' _ ↦ ?_
    have : t.val + 1 ≠ t'.val := fun heq ↦ h (heq.symm ▸ t'.isLt)
    simp [this]

private lemma sum_ite_val_succ_eq_left {H : ℕ} (f : Fin H → ℝ) (t : Fin H) :
    (∑ u : Fin H, if u.val + 1 = t.val then f u else 0) = Fin.cases (0 : ℝ) f t.castSucc := by
  cases H with
  | zero => exact Fin.elim0 t
  | succ n =>
    refine Fin.cases (by simp) (fun k ↦ ?_) t
    rw [Finset.sum_eq_single k.castSucc]
    · simp only [Fin.val_castSucc, Fin.val_succ, ↓reduceIte, ← Fin.succ_castSucc, Fin.cases_succ]
    · intro u _ hne
      have hval : u.val ≠ k.val := fun heq ↦ hne (Fin.ext (by simpa using heq))
      simp [hval]
    · intro habs; exact absurd (Finset.mem_univ _) habs

private def mkEqIneqMat {E I V : Type*} (A : E → V → ℝ) (B : I → V → ℝ) :
    Matrix ((Bool × E) ⊕ I) V ℝ :=
  Matrix.of fun r v ↦ match r with
    | .inl (true, e) => A e v | .inl (false, e) => -A e v | .inr q => B q v

private def mkEqIneqRhs {E I : Type*} (bE : E → ℝ) (bI : I → ℝ) : ((Bool × E) ⊕ I) → ℝ
  | .inl (true, e) => bE e | .inl (false, e) => -bE e | .inr q => bI q

private lemma mkEqIneq_primal_iff {E I V : Type*} [Fintype V]
    (A : E → V → ℝ) (B : I → V → ℝ) (bE : E → ℝ) (bI : I → ℝ) (v : V → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (mkEqIneqMat A B) (mkEqIneqRhs bE bI) v ↔
      (∀ e, ∑ u, A e u * v u = bE e) ∧ (∀ q, bI q ≤ ∑ u, B q u * v u) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  have hm : ∀ r, (mkEqIneqMat A B *ᵥ v) r = match r with
      | .inl (true, e) => ∑ u, A e u * v u
      | .inl (false, e) => -(∑ u, A e u * v u)
      | .inr q => ∑ u, B q u * v u := fun r ↦ by
    rcases r with ⟨b, e⟩ | q
    · cases b <;> simp [Matrix.mulVec, dotProduct, mkEqIneqMat, Finset.sum_neg_distrib]
    · rfl
  constructor
  · intro h
    refine ⟨fun e ↦ ?_, fun q ↦ ?_⟩
    · have h1 := h (.inl (true, e)); have h2 := h (.inl (false, e))
      rw [hm] at h1 h2; simp only [mkEqIneqRhs] at h1 h2; linarith
    · have h1 := h (.inr q); rw [hm] at h1; simpa only [mkEqIneqRhs] using h1
  · rintro ⟨hE, hI⟩ r; rw [hm]
    rcases r with ⟨b, e⟩ | q
    · cases b <;> simp only [mkEqIneqRhs, hE e, le_refl]
    · exact hI q

private lemma mkEqIneq_transpose_mulVec {E I V : Type*} [Fintype E] [Fintype I]
    (A : E → V → ℝ) (B : I → V → ℝ) (y : ((Bool × E) ⊕ I) → ℝ) (v : V) :
    ((mkEqIneqMat A B)ᵀ *ᵥ y) v =
      (∑ e : E, A e v * (y (.inl (true, e)) - y (.inl (false, e)))) +
        ∑ q : I, B q v * y (.inr q) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Fintype.sum_bool, Matrix.transpose_apply, mkEqIneqMat, Matrix.of_apply]; ring

private lemma mkEqIneq_rhs_dot {E I : Type*} [Fintype E] [Fintype I]
    (bE : E → ℝ) (bI : I → ℝ) (y : ((Bool × E) ⊕ I) → ℝ) :
    mkEqIneqRhs bE bI ⬝ᵥ y =
      (∑ e : E, bE e * (y (.inl (true, e)) - y (.inl (false, e)))) +
        ∑ q : I, bI q * y (.inr q) := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Fintype.sum_bool, mkEqIneqRhs]; ring

end PrivateLPHelpers

/-! ### Storage DC-OPF Strong Duality via Unrestricted Inequality LP Reduction -/

section StorageDCOPFStrongDuality

private inductive SDVar (N G L S : Type*) (H : ℕ)
  | gen (g : G) (t : Fin H) | flow (l : L) (t : Fin H) | angle (i : N) (t : Fin H)
  | charge (s : S) (t : Fin H) | discharge (s : S) (t : Fin H) | soc (s : S) (k : Fin (H + 1))

private inductive SDEqRow (N L S : Type*) (H : ℕ)
  | kvl (l : L) (t : Fin H) | fb (i : N) (t : Fin H) | soc0 (s : S) | socLink (s : S) (t : Fin H)

private inductive SDIneqRow (G L S : Type*) (H : ℕ)
  | fMax (l : L) (t : Fin H) | fMin (l : L) (t : Fin H)
  | pMax (g : G) (t : Fin H) | pMin (g : G) (t : Fin H)
  | eMax (s : S) (t : Fin H) | eMin (s : S) (t : Fin H)
  | chMin (s : S) (t : Fin H) | disMin (s : S) (t : Fin H)

private def sdVarEquiv (N G L S : Type*) (H : ℕ) :
    SDVar N G L S H ≃
      ((Fin H × G) ⊕ (Fin H × L) ⊕ (Fin H × N)) ⊕
        ((Fin H × S) ⊕ (Fin H × S) ⊕ (Fin (H + 1) × S)) where
  toFun
    | .gen g t => .inl (.inl (t, g)) | .flow l t => .inl (.inr (.inl (t, l)))
    | .angle i t => .inl (.inr (.inr (t, i))) | .charge s t => .inr (.inl (t, s))
    | .discharge s t => .inr (.inr (.inl (t, s))) | .soc s k => .inr (.inr (.inr (k, s)))
  invFun
    | .inl (.inl (t, g)) => .gen g t | .inl (.inr (.inl (t, l))) => .flow l t
    | .inl (.inr (.inr (t, i))) => .angle i t | .inr (.inl (t, s)) => .charge s t
    | .inr (.inr (.inl (t, s))) => .discharge s t | .inr (.inr (.inr (k, s))) => .soc s k
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl

private def sdEqRowEquiv (N L S : Type*) (H : ℕ) :
    SDEqRow N L S H ≃ (Fin H × L) ⊕ (Fin H × N) ⊕ S ⊕ (Fin H × S) where
  toFun
    | .kvl l t => .inl (t, l) | .fb i t => .inr (.inl (t, i))
    | .soc0 s => .inr (.inr (.inl s)) | .socLink s t => .inr (.inr (.inr (t, s)))
  invFun
    | .inl (t, l) => .kvl l t | .inr (.inl (t, i)) => .fb i t
    | .inr (.inr (.inl s)) => .soc0 s | .inr (.inr (.inr (t, s))) => .socLink s t
  left_inv r := by cases r <;> rfl
  right_inv r := by rcases r with ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ <;> rfl

private def sdIneqRowEquiv (G L S : Type*) (H : ℕ) :
    SDIneqRow G L S H ≃
      ((Fin H × L) ⊕ (Fin H × L)) ⊕ ((Fin H × G) ⊕ (Fin H × G)) ⊕
        ((Fin H × S) ⊕ (Fin H × S)) ⊕ ((Fin H × S) ⊕ (Fin H × S)) where
  toFun
    | .fMax l t => .inl (.inl (t, l)) | .fMin l t => .inl (.inr (t, l))
    | .pMax g t => .inr (.inl (.inl (t, g))) | .pMin g t => .inr (.inl (.inr (t, g)))
    | .eMax s t => .inr (.inr (.inl (.inl (t, s)))) | .eMin s t => .inr (.inr (.inl (.inr (t, s))))
    | .chMin s t => .inr (.inr (.inr (.inl (t, s))))
    | .disMin s t => .inr (.inr (.inr (.inr (t, s))))
  invFun
    | .inl (.inl (t, l)) => .fMax l t | .inl (.inr (t, l)) => .fMin l t
    | .inr (.inl (.inl (t, g))) => .pMax g t | .inr (.inl (.inr (t, g))) => .pMin g t
    | .inr (.inr (.inl (.inl (t, s)))) => .eMax s t | .inr (.inr (.inl (.inr (t, s)))) => .eMin s t
    | .inr (.inr (.inr (.inl (t, s)))) => .chMin s t
    | .inr (.inr (.inr (.inr (t, s)))) => .disMin s t
  left_inv r := by cases r <;> rfl
  right_inv r := by
    rcases r with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;>
      rfl

private local instance instFintypeSDVar {N G L S : Type*} {H : ℕ}
    [Fintype N] [Fintype G] [Fintype L] [Fintype S] : Fintype (SDVar N G L S H) :=
  Fintype.ofEquiv _ (sdVarEquiv N G L S H).symm

private local instance instFintypeSDEqRow {N L S : Type*} {H : ℕ}
    [Fintype N] [Fintype L] [Fintype S] : Fintype (SDEqRow N L S H) :=
  Fintype.ofEquiv _ (sdEqRowEquiv N L S H).symm

private local instance instFintypeSDIneqRow {G L S : Type*} {H : ℕ}
    [Fintype G] [Fintype L] [Fintype S] : Fintype (SDIneqRow G L S H) :=
  Fintype.ofEquiv _ (sdIneqRowEquiv G L S H).symm

variable {N G L S : Type*} {H : ℕ}

private lemma sum_sdVar [Fintype N] [Fintype G] [Fintype L] [Fintype S]
    (f : SDVar N G L S H → ℝ) :
    ∑ v : SDVar N G L S H, f v =
      (∑ t : Fin H, ∑ g : G, f (.gen g t)) + (∑ t : Fin H, ∑ l : L, f (.flow l t)) +
        (∑ t : Fin H, ∑ i : N, f (.angle i t)) + (∑ t : Fin H, ∑ s : S, f (.charge s t)) +
        (∑ t : Fin H, ∑ s : S, f (.discharge s t)) +
        ∑ k : Fin (H + 1), ∑ s : S, f (.soc s k) := by
  rw [Fintype.sum_equiv (sdVarEquiv N G L S H) f (f ∘ (sdVarEquiv N G L S H).symm)
    (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Function.comp_apply, sdVarEquiv,
    Equiv.coe_fn_symm_mk]; ring

private lemma sum_sdEqRow [Fintype N] [Fintype L] [Fintype S] (f : SDEqRow N L S H → ℝ) :
    ∑ r : SDEqRow N L S H, f r =
      (∑ t : Fin H, ∑ l : L, f (.kvl l t)) + (∑ t : Fin H, ∑ i : N, f (.fb i t)) +
        (∑ s : S, f (.soc0 s)) + ∑ t : Fin H, ∑ s : S, f (.socLink s t) := by
  rw [Fintype.sum_equiv (sdEqRowEquiv N L S H) f (f ∘ (sdEqRowEquiv N L S H).symm)
    (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Function.comp_apply, sdEqRowEquiv,
    Equiv.coe_fn_symm_mk]; ring

private lemma sum_sdIneqRow [Fintype G] [Fintype L] [Fintype S] (f : SDIneqRow G L S H → ℝ) :
    ∑ r : SDIneqRow G L S H, f r =
      (∑ t : Fin H, ∑ l : L, f (.fMax l t)) + (∑ t : Fin H, ∑ l : L, f (.fMin l t)) +
        (∑ t : Fin H, ∑ g : G, f (.pMax g t)) + (∑ t : Fin H, ∑ g : G, f (.pMin g t)) +
        (∑ t : Fin H, ∑ s : S, f (.eMax s t)) + (∑ t : Fin H, ∑ s : S, f (.eMin s t)) +
        (∑ t : Fin H, ∑ s : S, f (.chMin s t)) + ∑ t : Fin H, ∑ s : S, f (.disMin s t) := by
  rw [Fintype.sum_equiv (sdIneqRowEquiv G L S H) f (f ∘ (sdIneqRowEquiv G L S H).symm)
    (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Function.comp_apply, sdIneqRowEquiv,
    Equiv.coe_fn_symm_mk]; ring

private noncomputable def sdEqMat [DecidableEq N] [DecidableEq L] [DecidableEq S]
    (net : StorageGridNetwork N G L S H) : SDEqRow N L S H → SDVar N G L S H → ℝ
  | .kvl l t, .flow l' t' => if t = t' ∧ l = l' then 1 else 0
  | .kvl l t, .angle i t' => (if t = t' ∧ net.lineFrom l = i then -net.admittance l else 0) +
      (if t = t' ∧ net.lineTo l = i then net.admittance l else 0)
  | .fb i t, .gen g t' => if t = t' ∧ net.genBus g = i then 1 else 0
  | .fb i t, .flow l t' =>
      (if t = t' ∧ net.lineFrom l = i then -1 else 0) + (if t = t' ∧ net.lineTo l = i then 1 else 0)
  | .fb i t, .charge s t' => if t = t' ∧ net.storBus s = i then -1 else 0
  | .fb i t, .discharge s t' => if t = t' ∧ net.storBus s = i then 1 else 0
  | .soc0 s, .soc s' k => if (0 : Fin (H + 1)) = k ∧ s = s' then 1 else 0
  | .socLink s t, .charge s' t' => if t = t' ∧ s = s' then net.eta else 0
  | .socLink s t, .discharge s' t' => if t = t' ∧ s = s' then -net.eta⁻¹ else 0
  | .socLink s t, .soc s' k =>
      (if t.castSucc = k ∧ s = s' then 1 else 0) + (if t.succ = k ∧ s = s' then -1 else 0)
  | _, _ => 0

private def sdIneqMat (N : Type*) [DecidableEq G] [DecidableEq L] [DecidableEq S] :
    SDIneqRow G L S H → SDVar N G L S H → ℝ
  | .fMax l t, .flow l' t' => if t = t' ∧ l = l' then -1 else 0
  | .fMin l t, .flow l' t' => if t = t' ∧ l = l' then 1 else 0
  | .pMax g t, .gen g' t' => if t = t' ∧ g = g' then -1 else 0
  | .pMin g t, .gen g' t' => if t = t' ∧ g = g' then 1 else 0
  | .eMax s t, .soc s' k => if t.succ = k ∧ s = s' then -1 else 0
  | .eMin s t, .soc s' k => if t.succ = k ∧ s = s' then 1 else 0
  | .chMin s t, .charge s' t' => if t = t' ∧ s = s' then 1 else 0
  | .disMin s t, .discharge s' t' => if t = t' ∧ s = s' then 1 else 0
  | _, _ => 0

private def sdIneqSign : SDIneqRow G L S H → ℝ
  | .fMax _ _ | .pMax _ _ | .eMax _ _ => -1 | _ => 1

private def sdEqRhs (load : N → Fin H → ℝ) : SDEqRow N L S H → ℝ
  | .fb i t => load i t | _ => 0

private def sdIneqRhs (net : StorageGridNetwork N G L S H) : SDIneqRow G L S H → ℝ
  | .fMax l _ => -net.fMax l | .fMin l _ => -net.fMax l | .pMax g t => -net.pMax g t
  | .pMin g t => net.pMin g t | .eMax s _ => -net.eMax s | _ => 0

private def sdCost (net : StorageGridNetwork N G L S H) : SDVar N G L S H → ℝ
  | .gen g _ => net.cost g | _ => 0

private def sdToVar (x : StorageDCOPFPrimal N G L S H) : SDVar N G L S H → ℝ
  | .gen g t => x.gen g t | .flow l t => x.flow l t | .angle i t => x.angle i t
  | .charge s t => x.charge s t | .discharge s t => x.discharge s t | .soc s k => x.soc s k

private def varToSDPrimal (v : SDVar N G L S H → ℝ) : StorageDCOPFPrimal N G L S H :=
  ⟨fun g t ↦ v (.gen g t), fun l t ↦ v (.flow l t), fun i t ↦ v (.angle i t),
    fun s t ↦ v (.charge s t), fun s t ↦ v (.discharge s t), fun s k ↦ v (.soc s k)⟩

private def mulToSDDual (y : ((Bool × SDEqRow N L S H) ⊕ SDIneqRow G L S H) → ℝ) :
    StorageDCOPFDual N G L S H :=
  ⟨fun l t ↦ -(y (.inl (true, .kvl l t)) - y (.inl (false, .kvl l t))),
    fun i t ↦ y (.inl (true, .fb i t)) - y (.inl (false, .fb i t)),
    fun l t ↦ -y (.inr (.fMax l t)), fun l t ↦ y (.inr (.fMin l t)),
    fun g t ↦ -y (.inr (.pMax g t)), fun g t ↦ y (.inr (.pMin g t)),
    fun s t ↦ y (.inl (true, .socLink s t)) - y (.inl (false, .socLink s t)),
    fun s t ↦ -y (.inr (.eMax s t)), fun s t ↦ y (.inr (.eMin s t)),
    fun s t ↦ y (.inr (.chMin s t)), fun s t ↦ y (.inr (.disMin s t))⟩

section SDProofs
variable [Fintype N] [Fintype G] [Fintype L] [Fintype S]

private lemma sdEqMat_eval [DecidableEq N] [DecidableEq L] [DecidableEq S]
    (net : StorageGridNetwork N G L S H) (v : SDVar N G L S H → ℝ) (e : SDEqRow N L S H) :
    ∑ u : SDVar N G L S H, sdEqMat net e u * v u =
      match e with
      | .kvl l t => v (.flow l t) - net.admittance l *
          (v (.angle (net.lineFrom l) t) - v (.angle (net.lineTo l) t))
      | .fb i t => (∑ g : G with net.genBus g = i, v (.gen g t)) -
          (∑ l : L with net.lineFrom l = i, v (.flow l t)) +
          (∑ l : L with net.lineTo l = i, v (.flow l t)) -
          ∑ s : S with net.storBus s = i, (v (.charge s t) - v (.discharge s t))
      | .soc0 s => v (.soc s 0)
      | .socLink s t => v (.soc s t.castSucc) + net.eta * v (.charge s t) -
          net.eta⁻¹ * v (.discharge s t) - v (.soc s t.succ) := by
  rw [sum_sdVar]
  cases e with
  | kvl l t =>
    simp only [sdEqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, add_mul,
      Finset.sum_add_distrib, sum_ite_and_mul, one_mul, neg_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; ring
  | fb i t =>
    simp only [sdEqMat, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
      Finset.sum_add_distrib, sum_ite_and_mul, one_mul, neg_one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_filter, sum_ite_neg]
    simp only [← Finset.sum_filter, Finset.sum_sub_distrib]; ring
  | soc0 s =>
    simp only [sdEqMat, zero_mul, Finset.sum_const_zero, zero_add, sum_ite_and_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | socLink s t =>
    simp only [sdEqMat, zero_mul, Finset.sum_const_zero, zero_add, add_mul,
      Finset.sum_add_distrib, sum_ite_and_mul, one_mul, neg_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; ring

private lemma sdIneqMat_eval [DecidableEq G] [DecidableEq L] [DecidableEq S]
    (v : SDVar N G L S H → ℝ) (q : SDIneqRow G L S H) :
    ∑ u : SDVar N G L S H, sdIneqMat N q u * v u =
      match q with
      | .fMax l t => -v (.flow l t) | .fMin l t => v (.flow l t)
      | .pMax g t => -v (.gen g t) | .pMin g t => v (.gen g t)
      | .eMax s t => -v (.soc s t.succ) | .eMin s t => v (.soc s t.succ)
      | .chMin s t => v (.charge s t) | .disMin s t => v (.discharge s t) := by
  rw [sum_sdVar]
  cases q <;>
    simp only [sdIneqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_ite_and_mul,
      one_mul, neg_one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sdCol_eval [DecidableEq N] [DecidableEq G] [DecidableEq L] [DecidableEq S]
    (net : StorageGridNetwork N G L S H) (q : SDEqRow N L S H → ℝ) (yI : SDIneqRow G L S H → ℝ) :
    (∀ g t, (∑ e, sdEqMat net e (.gen g t) * q e) + (∑ r, sdIneqMat N r (.gen g t) * yI r) =
        q (.fb (net.genBus g) t) - yI (.pMax g t) + yI (.pMin g t)) ∧
      (∀ l t, (∑ e, sdEqMat net e (.flow l t) * q e) + (∑ r, sdIneqMat N r (.flow l t) * yI r) =
        q (.kvl l t) - q (.fb (net.lineFrom l) t) + q (.fb (net.lineTo l) t) -
          yI (.fMax l t) + yI (.fMin l t)) ∧
      (∀ i t, (∑ e, sdEqMat net e (.angle i t) * q e) + (∑ r, sdIneqMat N r (.angle i t) * yI r) =
        -(∑ l : L with net.lineFrom l = i, net.admittance l * q (.kvl l t)) +
          ∑ l : L with net.lineTo l = i, net.admittance l * q (.kvl l t)) ∧
      (∀ s t, (∑ e, sdEqMat net e (.charge s t) * q e) +
          (∑ r, sdIneqMat N r (.charge s t) * yI r) =
        -q (.fb (net.storBus s) t) + net.eta * q (.socLink s t) + yI (.chMin s t)) ∧
      (∀ s t, (∑ e, sdEqMat net e (.discharge s t) * q e) +
          (∑ r, sdIneqMat N r (.discharge s t) * yI r) =
        q (.fb (net.storBus s) t) - net.eta⁻¹ * q (.socLink s t) + yI (.disMin s t)) ∧
      (∀ s (t : Fin H), (∑ e, sdEqMat net e (.soc s t.succ) * q e) +
          (∑ r, sdIneqMat N r (.soc s t.succ) * yI r) =
        nextAlpha (fun s' u ↦ q (.socLink s' u)) s t - q (.socLink s t) -
          yI (.eMax s t) + yI (.eMin s t)) := by
  refine ⟨fun g t ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · rw [sum_sdEqRow, sum_sdIneqRow]
    simp only [sdEqMat, sdIneqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_ite_and_mul, one_mul, neg_one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  · rw [sum_sdEqRow, sum_sdIneqRow]
    simp only [sdEqMat, sdIneqMat, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
      Finset.sum_add_distrib, sum_ite_and_mul, one_mul, neg_one_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  · rw [sum_sdEqRow, sum_sdIneqRow]
    simp only [sdEqMat, sdIneqMat, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
      Finset.sum_add_distrib, sum_ite_and_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sum_ite_neg, Finset.sum_filter]
  · rw [sum_sdEqRow, sum_sdIneqRow]
    simp only [sdEqMat, sdIneqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_ite_and_mul, one_mul, neg_one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  · rw [sum_sdEqRow, sum_sdIneqRow]
    simp only [sdEqMat, sdIneqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_ite_and_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  · rw [sum_sdEqRow, sum_sdIneqRow]
    simp only [sdEqMat, sdIneqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, add_mul,
      Finset.sum_add_distrib, (Fin.succ_ne_zero t).symm, false_and, ↓reduceIte, sum_ite_and_mul,
      one_mul, neg_one_mul, Fin.succ_inj, Finset.sum_ite_eq', Finset.mem_univ,
      sum_ite_castSucc_eq_succ, nextAlpha_def]; ring

private lemma sdRhs_dot (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (q : SDEqRow N L S H → ℝ) (yI : SDIneqRow G L S H → ℝ) :
    (∑ e : SDEqRow N L S H, sdEqRhs load e * q e) +
        (∑ r : SDIneqRow G L S H, sdIneqRhs net r * yI r) =
      (∑ t : Fin H, ∑ i : N, q (.fb i t) * load i t) +
        (∑ t : Fin H, ∑ l : L, (-yI (.fMax l t) - yI (.fMin l t)) * net.fMax l) +
        (∑ t : Fin H, ∑ g : G, (-yI (.pMax g t)) * net.pMax g t) +
        (∑ t : Fin H, ∑ g : G, yI (.pMin g t) * net.pMin g t) +
        ∑ t : Fin H, ∑ s : S, (-yI (.eMax s t)) * net.eMax s := by
  rw [sum_sdEqRow, sum_sdIneqRow]
  simp only [sdEqRhs, sdIneqRhs, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_mul,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp_rw [mul_comm _ (load _ _), mul_comm _ (net.fMax _), mul_comm _ (net.pMax _ _),
    mul_comm _ (net.pMin _ _), mul_comm _ (net.eMax _)]; ring

private lemma sdMat_primal_iff [DecidableEq N] [DecidableEq G] [DecidableEq L] [DecidableEq S]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ) (v : SDVar N G L S H → ℝ) :
    ((∀ e, ∑ u, sdEqMat net e u * v u = sdEqRhs load e) ∧
        (∀ q, sdIneqRhs net q ≤ ∑ u, sdIneqMat N q u * v u)) ↔
      StorageDCOPFFeasible net load (varToSDPrimal v) := by
  rw [storageDCOPFFeasible_iff]
  constructor
  · rintro ⟨hE, hI⟩
    refine ⟨fun l t ↦ ?_, fun i t ↦ ?_, fun l t ↦ ?_, fun l t ↦ ?_, fun g t ↦ ?_, fun g t ↦ ?_,
      fun s ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
    · have h1 := hE (.kvl l t); rw [sdEqMat_eval] at h1
      simp only [sdEqRhs, varToSDPrimal] at h1 ⊢; linarith
    · have h1 := hE (.fb i t); rw [sdEqMat_eval] at h1
      simp only [sdEqRhs, varToSDPrimal] at h1 ⊢; linarith
    · have h1 := hI (.fMax l t); rw [sdIneqMat_eval] at h1
      simp only [sdIneqRhs, varToSDPrimal] at h1 ⊢; linarith
    · have h1 := hI (.fMin l t); rw [sdIneqMat_eval] at h1
      simp only [sdIneqRhs, varToSDPrimal] at h1 ⊢; linarith
    · have h1 := hI (.pMax g t); rw [sdIneqMat_eval] at h1
      simp only [sdIneqRhs, varToSDPrimal] at h1 ⊢; linarith
    · have h1 := hI (.pMin g t); rw [sdIneqMat_eval] at h1
      simp only [sdIneqRhs, varToSDPrimal] at h1 ⊢; linarith
    · simpa [sdEqMat_eval, sdEqRhs, varToSDPrimal] using hE (.soc0 s)
    · simpa [sdIneqMat_eval, sdIneqRhs, varToSDPrimal] using hI (.eMin s t)
    · have h1 := hI (.eMax s t); rw [sdIneqMat_eval] at h1
      simp only [sdIneqRhs, varToSDPrimal] at h1 ⊢; linarith
    · simpa [sdEqMat_eval, sdEqRhs, varToSDPrimal] using hE (.socLink s t)
    · simpa [sdIneqMat_eval, sdIneqRhs, varToSDPrimal] using hI (.chMin s t)
    · simpa [sdIneqMat_eval, sdIneqRhs, varToSDPrimal] using hI (.disMin s t)
  · rintro ⟨hkvl, hfb, hfmax, hfmin, hpmax, hpmin, hsoc0, hemin, hemax, hsoclink, hch, hdis⟩
    simp only [varToSDPrimal] at hkvl hfb hfmax hfmin hpmax hpmin
    simp only [varToSDPrimal] at hsoc0 hemin hemax hsoclink hch hdis
    refine ⟨fun e ↦ ?_, fun q ↦ ?_⟩
    · rw [sdEqMat_eval]; cases e with
      | kvl l t => simp only [sdEqRhs]; linarith [hkvl l t]
      | fb i t => simp only [sdEqRhs]; linarith [hfb i t]
      | soc0 s => exact hsoc0 s | socLink s t => exact hsoclink s t
    · rw [sdIneqMat_eval]; cases q with
      | fMax l t => simp only [sdIneqRhs]; linarith [hfmax l t]
      | fMin l t => simp only [sdIneqRhs]; linarith [hfmin l t]
      | pMax g t => simp only [sdIneqRhs]; linarith [hpmax g t]
      | pMin g t => simp only [sdIneqRhs]; linarith [hpmin g t]
      | eMax s t => simp only [sdIneqRhs]; linarith [hemax s t]
      | eMin s t => simp only [sdIneqRhs]; linarith [hemin s t]
      | chMin s t => simp only [sdIneqRhs]; linarith [hch s t]
      | disMin s t => simp only [sdIneqRhs]; linarith [hdis s t]

private lemma sdMat_dual_of_feasible [DecidableEq N] [DecidableEq G] [DecidableEq L] [DecidableEq S]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    {y : ((Bool × SDEqRow N L S H) ⊕ SDIneqRow G L S H) → ℝ}
    (hy : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (mkEqIneqMat (sdEqMat net) (sdIneqMat N)) (sdCost net) y) :
    StorageDCOPFDualFeasible net (mulToSDDual y) ∧
      storageDCOPFDualObj net load (mulToSDDual y) =
        mkEqIneqRhs (sdEqRhs load) (sdIneqRhs net) ⬝ᵥ y := by
  rcases LinearProgramming.isUnrestrictedIneqDualFeasible_iff.mp hy with ⟨hAt, hy0⟩
  let q : SDEqRow N L S H → ℝ := fun e ↦ y (.inl (true, e)) - y (.inl (false, e))
  rcases sdCol_eval net q (fun r ↦ y (.inr r)) with ⟨cG, cF, cA, cC, cD, cS⟩
  rw [storageDCOPFDualFeasible_iff]
  refine ⟨⟨fun g t ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_,
      fun l t ↦ neg_nonpos.mpr (hy0 (.inr (.fMax l t))), fun l t ↦ hy0 (.inr (.fMin l t)),
      fun g t ↦ neg_nonpos.mpr (hy0 (.inr (.pMax g t))), fun g t ↦ hy0 (.inr (.pMin g t)),
      fun s t ↦ neg_nonpos.mpr (hy0 (.inr (.eMax s t))), fun s t ↦ hy0 (.inr (.eMin s t)),
      fun s t ↦ hy0 (.inr (.chMin s t)), fun s t ↦ hy0 (.inr (.disMin s t))⟩, ?_⟩
  · have h := congrFun hAt (.gen g t); rw [mkEqIneq_transpose_mulVec, cG] at h
    simp only [mulToSDDual, sdCost, q] at h ⊢; linarith
  · have h := congrFun hAt (.flow l t); rw [mkEqIneq_transpose_mulVec, cF] at h
    simp only [mulToSDDual, sdCost, q] at h ⊢; linarith
  · have h := congrFun hAt (.angle i t); rw [mkEqIneq_transpose_mulVec, cA] at h
    simp only [mulToSDDual, sdCost, q, mul_neg, Finset.sum_neg_distrib] at h ⊢; linarith
  · have h := congrFun hAt (.charge s t); rw [mkEqIneq_transpose_mulVec, cC] at h
    simp only [mulToSDDual, sdCost, q] at h ⊢; linarith
  · have h := congrFun hAt (.discharge s t); rw [mkEqIneq_transpose_mulVec, cD] at h
    simp only [mulToSDDual, sdCost, q] at h ⊢; linarith
  · have h := congrFun hAt (.soc s t.succ); rw [mkEqIneq_transpose_mulVec, cS] at h
    simp only [mulToSDDual, sdCost, q] at h ⊢; linarith
  · rw [storageDCOPFDualObj_def, mkEqIneq_rhs_dot, sdRhs_dot]; rfl

/-- **Strong duality for the multi-period storage DC-OPF (`Eq. (DCOPF Storage Model)`)**: every
primal optimal dispatch `x` admits an optimal dual solution `d` satisfying
`storageCost net x = storageDCOPFDualObj net load d`. -/
theorem storageDCOPF_strong_duality_of_primalOptimal [DecidableEq N]
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} (hx : StorageDCOPFOptimal net load x) :
    ∃ d : StorageDCOPFDual N G L S H, StorageDCOPFDualOptimal net load d ∧
      storageCost net x = storageDCOPFDualObj net load d := by
  classical
  rcases (storageDCOPFOptimal_iff net load x).mp hx with ⟨hxfeas, hxmin⟩
  have hprim : LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (mkEqIneqMat (sdEqMat net) (sdIneqMat N)) (mkEqIneqRhs (sdEqRhs load) (sdIneqRhs net))
      (sdCost net) (sdToVar x) := by
    refine ⟨(mkEqIneq_primal_iff ..).mpr ((sdMat_primal_iff net load (sdToVar x)).mpr hxfeas),
      fun v' hv' ↦ ?_⟩
    have hopt := hxmin (varToSDPrimal v')
      ((sdMat_primal_iff net load v').mp ((mkEqIneq_primal_iff ..).mp hv'))
    simpa only [storageCost_def, sdCost, dotProduct, sum_sdVar, zero_mul, Finset.sum_const_zero,
      add_zero, sdToVar, varToSDPrimal] using hopt
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal hprim
  obtain ⟨hd_feas, hd_obj⟩ := sdMat_dual_of_feasible net load hy.isUnrestrictedIneqDualFeasible
  have hcost_eq : storageCost net x = storageDCOPFDualObj net load (mulToSDDual y) := by
    rw [hd_obj, hEq]
    simp only [storageCost_def, sdCost, dotProduct, sum_sdVar, zero_mul, Finset.sum_const_zero,
      add_zero, sdToVar]
  exact ⟨mulToSDDual y, storageDCOPFDualOptimal_of_eq_cost hxfeas hd_feas hcost_eq, hcost_eq⟩

/-- **Zero duality gap for arbitrary storage DC-OPF optima**: any primal optimal dispatch `x` and
any dual optimal multiplier tuple `d` achieve equal primal and dual objectives. -/
theorem storageDCOPF_cost_eq_dualObj_of_optimal [DecidableEq N]
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hx : StorageDCOPFOptimal net load x) (hd : StorageDCOPFDualOptimal net load d) :
    storageCost net x = storageDCOPFDualObj net load d := by
  obtain ⟨dStar, hdStar, hEq⟩ := storageDCOPF_strong_duality_of_primalOptimal hx
  rcases (storageDCOPFOptimal_iff net load x).mp hx with ⟨hxfeas, _⟩
  rcases (storageDCOPFDualOptimal_iff net load d).mp hd with ⟨hdfeas, hdmax⟩
  rcases (storageDCOPFDualOptimal_iff net load dStar).mp hdStar with ⟨hdStarfeas, _⟩
  exact le_antisymm (hEq ▸ hdmax dStar hdStarfeas) (storageDCOPF_weak_duality hxfeas hdfeas)

end SDProofs
end StorageDCOPFStrongDuality

/-! ### Lexicographic Storage Dispatch and Combined Storage Model Equivalence -/

section StorageLexEquivalence
variable {N G L S : Type*} {H : ℕ}

/-- Lexicographic (two-layered) multi-period storage DC-OPF optimality: `x` minimizes total
generation cost and, among all cost-optimal storage dispatches, minimizes total carbon emissions
`storageEmissions net x`. -/
def StorageLexDCOPFOptimal [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) : Prop :=
  StorageDCOPFOptimal net load x ∧
    ∀ x', StorageDCOPFOptimal net load x' → storageEmissions net x ≤ storageEmissions net x'

lemma storageLexDCOPFOptimal_def [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) :
    StorageLexDCOPFOptimal net load x =
      (StorageDCOPFOptimal net load x ∧
        ∀ x', StorageDCOPFOptimal net load x' →
          storageEmissions net x ≤ storageEmissions net x') := by rfl

@[grind =]
lemma storageLexDCOPFOptimal_iff [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (x : StorageDCOPFPrimal N G L S H) :
    StorageLexDCOPFOptimal net load x ↔
      (StorageDCOPFOptimal net load x ∧
        ∀ x', StorageDCOPFOptimal net load x' →
          storageEmissions net x ≤ storageEmissions net x') := by rfl

variable [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]

/-- A multi-period storage dispatch `x` extends to a Combined Storage Model feasible pair `(x, d)`
if and only if `x` is optimal for the multi-period storage DC-OPF. -/
theorem exists_storageCombinedFeasible_iff_storageDCOPFOptimal
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} :
    (∃ d : StorageDCOPFDual N G L S H, StorageCombinedFeasible net load x d) ↔
      StorageDCOPFOptimal net load x := by
  refine ⟨fun ⟨_, h⟩ ↦ h.storageDCOPFOptimal, fun hx ↦ ?_⟩
  obtain ⟨d, hd, hEq⟩ := storageDCOPF_strong_duality_of_primalOptimal hx
  exact ⟨d, (storageCombinedFeasible_iff net load x d).mpr
    ⟨((storageDCOPFOptimal_iff net load x).mp hx).1,
      ((storageDCOPFDualOptimal_iff net load d).mp hd).1, sub_nonpos.mpr hEq.le⟩⟩

/-- A multi-period storage dispatch `x` extends to a Combined Storage Model optimal pair `(x, d)`
if and only if `x` is lexicographically optimal (`StorageLexDCOPFOptimal`). -/
theorem exists_storageCombinedOptimal_iff_storageLexDCOPFOptimal
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} :
    (∃ d : StorageDCOPFDual N G L S H, StorageCombinedOptimal net load x d) ↔
      StorageLexDCOPFOptimal net load x := by
  constructor
  · rintro ⟨d, hopt⟩
    rcases (storageCombinedOptimal_iff net load x d).mp hopt with ⟨hf, hmin⟩
    refine ⟨hf.storageDCOPFOptimal, fun x' hx' ↦ ?_⟩
    obtain ⟨d', hd'⟩ := exists_storageCombinedFeasible_iff_storageDCOPFOptimal.mpr hx'
    exact hmin x' d' hd'
  · rintro ⟨hx, hmin⟩
    obtain ⟨d, hd⟩ := exists_storageCombinedFeasible_iff_storageDCOPFOptimal.mpr hx
    exact ⟨d, (storageCombinedOptimal_iff net load x d).mpr
      ⟨hd, fun x' d' h' ↦ hmin x' h'.storageDCOPFOptimal⟩⟩

/-- The primal dispatch `x` of any Combined Storage Model optimal pair `(x, d)` is optimal for the
multi-period storage DC-OPF. -/
theorem StorageCombinedOptimal.storageDCOPFOptimal
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hopt : StorageCombinedOptimal net load x d) :
    StorageDCOPFOptimal net load x :=
  ((storageCombinedOptimal_iff net load x d).mp hopt).1.storageDCOPFOptimal

/-- The primal dispatch `x` of any Combined Storage Model optimal pair `(x, d)` is
lexicographically optimal (`StorageLexDCOPFOptimal`). -/
theorem StorageCombinedOptimal.storageLexDCOPFOptimal
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hopt : StorageCombinedOptimal net load x d) :
    StorageLexDCOPFOptimal net load x :=
  exists_storageCombinedOptimal_iff_storageLexDCOPFOptimal.mp ⟨d, hopt⟩

end StorageLexEquivalence

/-! ### Combined Storage Model Strong Duality
(`Eq. (Combined Storage Model)`, `Eq. (Combined Storage Dual)`) -/

section StorageCombinedStrongDuality

attribute [local instance] instFintypeSDVar instFintypeSDEqRow instFintypeSDIneqRow

private inductive SDDualVar (N G L S : Type*) (H : ℕ)
  | z (l : L) (t : Fin H) | pi (i : N) (t : Fin H) | alpha (s : S) (t : Fin H)
  | ineq (r : SDIneqRow G L S H)

private inductive SDDualEqRow (N G L S : Type*) (H : ℕ)
  | dGen (g : G) (t : Fin H) | dLine (l : L) (t : Fin H) | dAng (i : N) (t : Fin H)
  | dCh (s : S) (t : Fin H) | dDis (s : S) (t : Fin H) | dSoc (s : S) (t : Fin H)

private def sdDualVarEquiv (N G L S : Type*) (H : ℕ) :
    SDDualVar N G L S H ≃ (Fin H × L) ⊕ (Fin H × N) ⊕ (Fin H × S) ⊕ SDIneqRow G L S H where
  toFun
    | .z l t => .inl (t, l) | .pi i t => .inr (.inl (t, i))
    | .alpha s t => .inr (.inr (.inl (t, s))) | .ineq r => .inr (.inr (.inr r))
  invFun
    | .inl (t, l) => .z l t | .inr (.inl (t, i)) => .pi i t
    | .inr (.inr (.inl (t, s))) => .alpha s t | .inr (.inr (.inr r)) => .ineq r
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl

private def sdDualEqRowEquiv (N G L S : Type*) (H : ℕ) :
    SDDualEqRow N G L S H ≃
      ((Fin H × G) ⊕ (Fin H × L) ⊕ (Fin H × N)) ⊕
        ((Fin H × S) ⊕ (Fin H × S) ⊕ (Fin H × S)) where
  toFun
    | .dGen g t => .inl (.inl (t, g)) | .dLine l t => .inl (.inr (.inl (t, l)))
    | .dAng i t => .inl (.inr (.inr (t, i))) | .dCh s t => .inr (.inl (t, s))
    | .dDis s t => .inr (.inr (.inl (t, s))) | .dSoc s t => .inr (.inr (.inr (t, s)))
  invFun
    | .inl (.inl (t, g)) => .dGen g t | .inl (.inr (.inl (t, l))) => .dLine l t
    | .inl (.inr (.inr (t, i))) => .dAng i t | .inr (.inl (t, s)) => .dCh s t
    | .inr (.inr (.inl (t, s))) => .dDis s t | .inr (.inr (.inr (t, s))) => .dSoc s t
  left_inv r := by cases r <;> rfl
  right_inv r := by
    rcases r with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl

private local instance instFintypeSDDualVar {N G L S : Type*} {H : ℕ}
    [Fintype N] [Fintype G] [Fintype L] [Fintype S] : Fintype (SDDualVar N G L S H) :=
  Fintype.ofEquiv _ (sdDualVarEquiv N G L S H).symm

private local instance instFintypeSDDualEqRow {N G L S : Type*} {H : ℕ}
    [Fintype N] [Fintype G] [Fintype L] [Fintype S] : Fintype (SDDualEqRow N G L S H) :=
  Fintype.ofEquiv _ (sdDualEqRowEquiv N G L S H).symm

variable {N G L S : Type*} {H : ℕ}

private lemma sum_sdDualVar [Fintype N] [Fintype G] [Fintype L] [Fintype S]
    (f : SDDualVar N G L S H → ℝ) :
    ∑ w : SDDualVar N G L S H, f w =
      (∑ t : Fin H, ∑ l : L, f (.z l t)) + (∑ t : Fin H, ∑ i : N, f (.pi i t)) +
        (∑ t : Fin H, ∑ s : S, f (.alpha s t)) + ∑ r : SDIneqRow G L S H, f (.ineq r) := by
  rw [Fintype.sum_equiv (sdDualVarEquiv N G L S H) f (f ∘ (sdDualVarEquiv N G L S H).symm)
    (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Function.comp_apply, sdDualVarEquiv,
    Equiv.coe_fn_symm_mk]; ring

private lemma sum_sdDualEqRow [Fintype N] [Fintype G] [Fintype L] [Fintype S]
    (f : SDDualEqRow N G L S H → ℝ) :
    ∑ e : SDDualEqRow N G L S H, f e =
      (∑ t : Fin H, ∑ g : G, f (.dGen g t)) + (∑ t : Fin H, ∑ l : L, f (.dLine l t)) +
        (∑ t : Fin H, ∑ i : N, f (.dAng i t)) + (∑ t : Fin H, ∑ s : S, f (.dCh s t)) +
        (∑ t : Fin H, ∑ s : S, f (.dDis s t)) + ∑ t : Fin H, ∑ s : S, f (.dSoc s t) := by
  rw [Fintype.sum_equiv (sdDualEqRowEquiv N G L S H) f (f ∘ (sdDualEqRowEquiv N G L S H).symm)
    (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Function.comp_apply, sdDualEqRowEquiv,
    Equiv.coe_fn_symm_mk]; ring

private noncomputable def sdDualEqMat [DecidableEq N] [DecidableEq G] [DecidableEq L]
    [DecidableEq S] (net : StorageGridNetwork N G L S H) :
    SDDualEqRow N G L S H → SDDualVar N G L S H → ℝ
  | .dGen g t, .ineq (.pMax g' t') => if t = t' ∧ g = g' then 1 else 0
  | .dGen g t, .ineq (.pMin g' t') => if t = t' ∧ g = g' then 1 else 0
  | .dGen g t, .pi i t' => if t = t' ∧ net.genBus g = i then 1 else 0
  | .dLine l t, .z l' t' => if t = t' ∧ l = l' then -1 else 0
  | .dLine l t, .ineq (.fMax l' t') => if t = t' ∧ l = l' then 1 else 0
  | .dLine l t, .ineq (.fMin l' t') => if t = t' ∧ l = l' then 1 else 0
  | .dLine l t, .pi i t' =>
      (if t = t' ∧ net.lineFrom l = i then -1 else 0) + (if t = t' ∧ net.lineTo l = i then 1 else 0)
  | .dAng i t, .z l t' => (if t = t' ∧ net.lineFrom l = i then net.admittance l else 0) +
      (if t = t' ∧ net.lineTo l = i then -net.admittance l else 0)
  | .dCh s t, .pi i t' => if t = t' ∧ net.storBus s = i then -1 else 0
  | .dCh s t, .alpha s' t' => if t = t' ∧ s = s' then net.eta else 0
  | .dCh s t, .ineq (.chMin s' t') => if t = t' ∧ s = s' then 1 else 0
  | .dDis s t, .pi i t' => if t = t' ∧ net.storBus s = i then 1 else 0
  | .dDis s t, .alpha s' t' => if t = t' ∧ s = s' then -net.eta⁻¹ else 0
  | .dDis s t, .ineq (.disMin s' t') => if t = t' ∧ s = s' then 1 else 0
  | .dSoc s t, .ineq (.eMax s' t') => if t = t' ∧ s = s' then 1 else 0
  | .dSoc s t, .ineq (.eMin s' t') => if t = t' ∧ s = s' then 1 else 0
  | .dSoc s t, .alpha s' t' =>
      (if t.val + 1 = t'.val ∧ s = s' then 1 else 0) + (if t = t' ∧ s = s' then -1 else 0)
  | _, _ => 0

private def sdDualIneqMat (N : Type*) [DecidableEq (SDIneqRow G L S H)] :
    SDIneqRow G L S H → SDDualVar N G L S H → ℝ
  | q, .ineq q' => if q = q' then sdIneqSign q else 0 | _, _ => 0

private def sdDualObjCoeff (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ) :
    SDDualVar N G L S H → ℝ
  | .pi i t => load i t | .ineq r => sdIneqSign r * sdIneqRhs net r | _ => 0

private def sdDualEqRhs (net : StorageGridNetwork N G L S H) : SDDualEqRow N G L S H → ℝ
  | .dGen g _ => net.cost g | _ => 0

private abbrev SCVar (N G L S : Type*) (H : ℕ) := SDVar N G L S H ⊕ SDDualVar N G L S H
private abbrev SCEqRow (N G L S : Type*) (H : ℕ) := SDEqRow N L S H ⊕ SDDualEqRow N G L S H
private abbrev SCIneqRow (G L S : Type*) (H : ℕ) :=
  SDIneqRow G L S H ⊕ SDIneqRow G L S H ⊕ Unit

private noncomputable def scEqMat [DecidableEq N] [DecidableEq G] [DecidableEq L] [DecidableEq S]
    (net : StorageGridNetwork N G L S H) : SCEqRow N G L S H → SCVar N G L S H → ℝ
  | .inl e, .inl v => sdEqMat net e v | .inr e, .inr w => sdDualEqMat net e w | _, _ => 0

private def scIneqMat [DecidableEq G] [DecidableEq L] [DecidableEq S]
    [DecidableEq (SDIneqRow G L S H)]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ) :
    SCIneqRow G L S H → SCVar N G L S H → ℝ
  | .inl q, .inl v => sdIneqMat N q v | .inr (.inl q), .inr w => sdDualIneqMat N q w
  | .inr (.inr ()), .inl v => -sdCost net v | .inr (.inr ()), .inr w => sdDualObjCoeff net load w
  | _, _ => 0

private def scEqRhs (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ) :
    SCEqRow N G L S H → ℝ
  | .inl e => sdEqRhs load e | .inr e => sdDualEqRhs net e

private def scIneqRhs (net : StorageGridNetwork N G L S H) : SCIneqRow G L S H → ℝ
  | .inl q => sdIneqRhs net q | _ => 0

private def scCost (net : StorageGridNetwork N G L S H) : SCVar N G L S H → ℝ
  | .inl (.gen g _) => net.sigma g | _ => 0

private def sdDualToVar (d : StorageDCOPFDual N G L S H) : SDDualVar N G L S H → ℝ
  | .z l t => d.z l t | .pi i t => d.pi i t | .alpha s t => d.alpha s t
  | .ineq (.fMax l t) => d.rhoPos l t | .ineq (.fMin l t) => d.rhoNeg l t
  | .ineq (.pMax g t) => d.gammaPos g t | .ineq (.pMin g t) => d.gammaNeg g t
  | .ineq (.eMax s t) => d.betaPos s t | .ineq (.eMin s t) => d.betaNeg s t
  | .ineq (.chMin s t) => d.tauPos s t | .ineq (.disMin s t) => d.tauNeg s t

private def varToSDDual (w : SDDualVar N G L S H → ℝ) : StorageDCOPFDual N G L S H :=
  ⟨fun l t ↦ w (.z l t), fun i t ↦ w (.pi i t),
    fun l t ↦ w (.ineq (.fMax l t)), fun l t ↦ w (.ineq (.fMin l t)),
    fun g t ↦ w (.ineq (.pMax g t)), fun g t ↦ w (.ineq (.pMin g t)),
    fun s t ↦ w (.alpha s t),
    fun s t ↦ w (.ineq (.eMax s t)), fun s t ↦ w (.ineq (.eMin s t)),
    fun s t ↦ w (.ineq (.chMin s t)), fun s t ↦ w (.ineq (.disMin s t))⟩

private def scToVar (x : StorageDCOPFPrimal N G L S H) (d : StorageDCOPFDual N G L S H) :
    SCVar N G L S H → ℝ :=
  Sum.elim (sdToVar x) (sdDualToVar d)

private def mulToStorageCombinedDual
    (y : ((Bool × SCEqRow N G L S H) ⊕ SCIneqRow G L S H) → ℝ) :
    StorageCombinedDual N G L S H where
  pZ l t := y (.inl (true, .inl (.kvl l t))) - y (.inl (false, .inl (.kvl l t)))
  pPi i t := y (.inl (true, .inl (.fb i t))) - y (.inl (false, .inl (.fb i t)))
  pRhoPos l t := -y (.inr (.inl (.fMax l t)))
  pRhoNeg l t := y (.inr (.inl (.fMin l t)))
  pGammaPos g t := -y (.inr (.inl (.pMax g t)))
  pGammaNeg g t := y (.inr (.inl (.pMin g t)))
  pAlpha s t := y (.inl (true, .inl (.socLink s t))) - y (.inl (false, .inl (.socLink s t)))
  pBetaPos s t := -y (.inr (.inl (.eMax s t)))
  pBetaNeg s t := y (.inr (.inl (.eMin s t)))
  pTauPos s t := y (.inr (.inl (.chMin s t)))
  pTauNeg s t := y (.inr (.inl (.disMin s t)))
  pO := -y (.inr (.inr (.inr ())))
  pPG g t := y (.inl (true, .inr (.dGen g t))) - y (.inl (false, .inr (.dGen g t)))
  pF l t := y (.inl (true, .inr (.dLine l t))) - y (.inl (false, .inr (.dLine l t)))
  pTheta i t := y (.inl (true, .inr (.dAng i t))) - y (.inl (false, .inr (.dAng i t)))
  pCh s t := y (.inl (true, .inr (.dCh s t))) - y (.inl (false, .inr (.dCh s t)))
  pDis s t := y (.inl (true, .inr (.dDis s t))) - y (.inl (false, .inr (.dDis s t)))
  pE s k := Fin.cases 0
    (fun t ↦ y (.inl (true, .inr (.dSoc s t))) - y (.inl (false, .inr (.dSoc s t)))) k

section SCProofs
variable [Fintype N] [Fintype G] [Fintype L] [Fintype S]

private lemma sdDualEqMat_eval [DecidableEq N] [DecidableEq G] [DecidableEq L] [DecidableEq S]
    (net : StorageGridNetwork N G L S H) (w : SDDualVar N G L S H → ℝ)
    (e : SDDualEqRow N G L S H) :
    ∑ u : SDDualVar N G L S H, sdDualEqMat net e u * w u =
      match e with
      | .dGen g t => w (.ineq (.pMax g t)) + w (.ineq (.pMin g t)) + w (.pi (net.genBus g) t)
      | .dLine l t => -w (.z l t) + w (.ineq (.fMax l t)) + w (.ineq (.fMin l t)) -
          w (.pi (net.lineFrom l) t) + w (.pi (net.lineTo l) t)
      | .dAng i t => (∑ l : L with net.lineFrom l = i, net.admittance l * w (.z l t)) -
          ∑ l : L with net.lineTo l = i, net.admittance l * w (.z l t)
      | .dCh s t => -w (.pi (net.storBus s) t) + net.eta * w (.alpha s t) + w (.ineq (.chMin s t))
      | .dDis s t => w (.pi (net.storBus s) t) - net.eta⁻¹ * w (.alpha s t) +
          w (.ineq (.disMin s t))
      | .dSoc s t => w (.ineq (.eMax s t)) + w (.ineq (.eMin s t)) +
          nextAlpha (fun s' t' ↦ w (.alpha s' t')) s t - w (.alpha s t) := by
  rw [sum_sdDualVar, sum_sdIneqRow]
  cases e with
  | dGen g t =>
    simp only [sdDualEqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_ite_and_mul,
      one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  | dLine l t =>
    simp only [sdDualEqMat, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
      Finset.sum_add_distrib, sum_ite_and_mul, one_mul, neg_one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; ring
  | dAng i t =>
    simp only [sdDualEqMat, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
      Finset.sum_add_distrib, sum_ite_and_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, sum_ite_neg, Finset.sum_filter]; ring
  | dCh s t =>
    simp only [sdDualEqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_ite_and_mul,
      one_mul, neg_one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | dDis s t =>
    simp only [sdDualEqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_ite_and_mul,
      one_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  | dSoc s t =>
    simp only [sdDualEqMat, zero_mul, Finset.sum_const_zero, add_zero, zero_add, add_mul,
      Finset.sum_add_distrib, sum_ite_and_mul, one_mul, neg_one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sum_ite_val_succ_eq_right, nextAlpha_def]; ring

private lemma sdDualIneqMat_eval [DecidableEq (SDIneqRow G L S H)]
    (w : SDDualVar N G L S H → ℝ) (q : SDIneqRow G L S H) :
    ∑ u : SDDualVar N G L S H, sdDualIneqMat N q u * w u = sdIneqSign q * w (.ineq q) := by
  rw [sum_sdDualVar]
  simp only [sdDualIneqMat, zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sdDualObjCoeff_eval (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (w : SDDualVar N G L S H → ℝ) :
    ∑ u : SDDualVar N G L S H, sdDualObjCoeff net load u * w u =
      storageDCOPFDualObj net load (varToSDDual w) := by
  rw [sum_sdDualVar, sum_sdIneqRow, storageDCOPFDualObj_def]
  simp only [sdDualObjCoeff, sdIneqSign, sdIneqRhs, varToSDDual, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, sub_mul, neg_mul, one_mul, neg_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp_rw [mul_comm (load _ _) _, mul_comm (net.fMax _) _, mul_comm (net.pMax _ _) _,
    mul_comm (net.pMin _ _) _, mul_comm (net.eMax _) _]; ring

private lemma sdDualCol_eval [DecidableEq N] [DecidableEq G] [DecidableEq L] [DecidableEq S]
    [DecidableEq (SDIneqRow G L S H)]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    (q : SDDualEqRow N G L S H → ℝ) (yI : SDIneqRow G L S H → ℝ) (yOpt : ℝ)
    (w : SDDualVar N G L S H) :
    (∑ e : SDDualEqRow N G L S H, sdDualEqMat net e w * q e) +
        (∑ r : SDIneqRow G L S H, sdDualIneqMat N r w * yI r) +
        sdDualObjCoeff net load w * yOpt =
      match w with
      | .z l t => -q (.dLine l t) + net.admittance l *
          (q (.dAng (net.lineFrom l) t) - q (.dAng (net.lineTo l) t))
      | .pi i t => (∑ g : G with net.genBus g = i, q (.dGen g t)) -
          (∑ l : L with net.lineFrom l = i, q (.dLine l t)) +
          (∑ l : L with net.lineTo l = i, q (.dLine l t)) -
          (∑ s : S with net.storBus s = i, (q (.dCh s t) - q (.dDis s t))) + load i t * yOpt
      | .alpha s t => net.eta * q (.dCh s t) - net.eta⁻¹ * q (.dDis s t) +
          Fin.cases 0 (fun u ↦ q (.dSoc s u)) t.castSucc - q (.dSoc s t)
      | .ineq r => (match r with
          | .fMax l t | .fMin l t => q (.dLine l t)
          | .pMax g t | .pMin g t => q (.dGen g t)
          | .eMax s t | .eMin s t => q (.dSoc s t)
          | .chMin s t => q (.dCh s t) | .disMin s t => q (.dDis s t)) +
        sdIneqSign r * yI r + sdIneqSign r * sdIneqRhs net r * yOpt := by
  rw [sum_sdDualEqRow]
  cases w with
  | z l t =>
    simp only [sdDualEqMat, sdDualIneqMat, sdDualObjCoeff, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, add_mul, Finset.sum_add_distrib, sum_ite_and_mul, neg_mul, one_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  | pi i t =>
    simp only [sdDualEqMat, sdDualIneqMat, sdDualObjCoeff, zero_mul, Finset.sum_const_zero,
      add_zero, add_mul, Finset.sum_add_distrib, sum_ite_and_mul, one_mul, neg_one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_ite_neg, Finset.sum_filter]
    simp only [← Finset.sum_filter, Finset.sum_sub_distrib]; ring
  | alpha s t =>
    simp only [sdDualEqMat, sdDualIneqMat, sdDualObjCoeff, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, add_mul, Finset.sum_add_distrib, sum_ite_and_mul, one_mul, neg_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_ite_val_succ_eq_left]; ring
  | ineq r =>
    have hI : (∑ r' : SDIneqRow G L S H, sdDualIneqMat N r' (.ineq r) * yI r') =
        sdIneqSign r * yI r := by
      simp only [sdDualIneqMat, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hI]
    cases r <;>
      simp only [sdDualEqMat, sdDualObjCoeff, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        sum_ite_and_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma scMat_primal_iff [DecidableEq N] [DecidableEq G] [DecidableEq L] [DecidableEq S]
    [DecidableEq (SDIneqRow G L S H)]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ) (u : SCVar N G L S H → ℝ) :
    ((∀ e, ∑ x, scEqMat net e x * u x = scEqRhs net load e) ∧
        (∀ q, scIneqRhs net q ≤ ∑ x, scIneqMat net load q x * u x)) ↔
      StorageCombinedFeasible net load (varToSDPrimal (u ∘ .inl)) (varToSDDual (u ∘ .inr)) := by
  let v := u ∘ .inl; let w := u ∘ .inr
  have hOptEval : (∑ x : SDVar N G L S H, -sdCost net x * u (.inl x)) +
      (∑ x : SDDualVar N G L S H, sdDualObjCoeff net load x * u (.inr x)) =
      storageDCOPFDualObj net load (varToSDDual w) - storageCost net (varToSDPrimal v) := by
    have h1 : (∑ x : SDVar N G L S H, -sdCost net x * u (.inl x)) =
        -storageCost net (varToSDPrimal v) := by
      rw [sum_sdVar, storageCost_def]
      simp only [sdCost, varToSDPrimal, v, Function.comp_apply, neg_zero, zero_mul,
        Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
    have h2 : (∑ x : SDDualVar N G L S H, sdDualObjCoeff net load x * u (.inr x)) =
        storageDCOPFDualObj net load (varToSDDual w) := sdDualObjCoeff_eval net load w
    rw [h1, h2]; ring
  rw [Sum.forall, Sum.forall, Sum.forall, storageCombinedFeasible_iff,
    ← sdMat_primal_iff net load v, storageDCOPFDualFeasible_iff]
  simp only [Unique.forall_iff, Fintype.sum_sum_type, scEqMat, scIneqMat, scEqRhs, scIneqRhs,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, hOptEval]
  change ((∀ e, ∑ x, sdEqMat net e x * v x = sdEqRhs load e) ∧
      (∀ e, ∑ x, sdDualEqMat net e x * w x = sdDualEqRhs net e)) ∧
      ((∀ q, sdIneqRhs net q ≤ ∑ x, sdIneqMat N q x * v x) ∧
      (∀ q, 0 ≤ ∑ x, sdDualIneqMat N q x * w x) ∧
      0 ≤ storageDCOPFDualObj net load (varToSDDual w) - storageCost net (varToSDPrimal v)) ↔ _
  simp only [sdDualIneqMat_eval]
  constructor
  · rintro ⟨⟨hPE, hDE⟩, ⟨hPI, hDI, hOpt⟩⟩
    refine ⟨⟨hPE, hPI⟩, ⟨fun g t ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_,
        fun s t ↦ ?_, fun l t ↦ ?_, fun l t ↦ ?_, fun g t ↦ ?_, fun g t ↦ ?_, fun s t ↦ ?_,
        fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩, by linarith⟩
    · simpa [sdDualEqMat_eval, sdDualEqRhs, varToSDDual, w] using hDE (.dGen g t)
    · simpa [sdDualEqMat_eval, sdDualEqRhs, varToSDDual, w] using hDE (.dLine l t)
    · simpa [sdDualEqMat_eval, sdDualEqRhs, varToSDDual, w] using hDE (.dAng i t)
    · simpa [sdDualEqMat_eval, sdDualEqRhs, varToSDDual, w] using hDE (.dCh s t)
    · simpa [sdDualEqMat_eval, sdDualEqRhs, varToSDDual, w] using hDE (.dDis s t)
    · simpa [sdDualEqMat_eval, sdDualEqRhs, varToSDDual, w] using hDE (.dSoc s t)
    · simpa [sdIneqSign, varToSDDual, w] using hDI (.fMax l t)
    · simpa [sdIneqSign, varToSDDual, w] using hDI (.fMin l t)
    · simpa [sdIneqSign, varToSDDual, w] using hDI (.pMax g t)
    · simpa [sdIneqSign, varToSDDual, w] using hDI (.pMin g t)
    · simpa [sdIneqSign, varToSDDual, w] using hDI (.eMax s t)
    · simpa [sdIneqSign, varToSDDual, w] using hDI (.eMin s t)
    · simpa [sdIneqSign, varToSDDual, w] using hDI (.chMin s t)
    · simpa [sdIneqSign, varToSDDual, w] using hDI (.disMin s t)
  · rintro ⟨⟨hPE, hPI⟩, ⟨hdg, hdl, hda, hdch, hddis, hdsoc, hdrp, hdrn, hdgp, hdgn, hdbp, hdbn,
      hdtp, hdtn⟩, hOpt⟩
    simp only [varToSDDual] at hdg hdl hda hdch hddis hdsoc hdrp hdrn hdgp hdgn hdbp hdbn hdtp hdtn
    refine ⟨⟨hPE, fun e ↦ ?_⟩, ⟨hPI, fun q ↦ ?_, by linarith⟩⟩
    · rw [sdDualEqMat_eval]; cases e with
      | dGen g t => exact hdg g t | dLine l t => exact hdl l t | dAng i t => exact hda i t
      | dCh s t => exact hdch s t | dDis s t => exact hddis s t | dSoc s t => exact hdsoc s t
    · cases q with
      | fMax l t => simp only [sdIneqSign]; linarith [hdrp l t]
      | fMin l t => simp only [sdIneqSign]; linarith [hdrn l t]
      | pMax g t => simp only [sdIneqSign]; linarith [hdgp g t]
      | pMin g t => simp only [sdIneqSign]; linarith [hdgn g t]
      | eMax s t => simp only [sdIneqSign]; linarith [hdbp s t]
      | eMin s t => simp only [sdIneqSign]; linarith [hdbn s t]
      | chMin s t => simp only [sdIneqSign]; linarith [hdtp s t]
      | disMin s t => simp only [sdIneqSign]; linarith [hdtn s t]

private lemma scMat_dual_of_feasible [DecidableEq N] [DecidableEq G] [DecidableEq L] [DecidableEq S]
    [DecidableEq (SDIneqRow G L S H)]
    (net : StorageGridNetwork N G L S H) (load : N → Fin H → ℝ)
    {y : ((Bool × SCEqRow N G L S H) ⊕ SCIneqRow G L S H) → ℝ}
    (hy : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (mkEqIneqMat (scEqMat net) (scIneqMat net load)) (scCost net) y) :
    StorageCombinedDualFeasible net load (mulToStorageCombinedDual y) ∧
      storageCombinedDualObj net load (mulToStorageCombinedDual y) =
        mkEqIneqRhs (scEqRhs net load) (scIneqRhs net) ⬝ᵥ y := by
  rcases LinearProgramming.isUnrestrictedIneqDualFeasible_iff.mp hy with ⟨hAt, hy0⟩
  let qP : SDEqRow N L S H → ℝ := fun e ↦ y (.inl (true, .inl e)) - y (.inl (false, .inl e))
  let qD : SDDualEqRow N G L S H → ℝ := fun e ↦ y (.inl (true, .inr e)) - y (.inl (false, .inr e))
  let yIP : SDIneqRow G L S H → ℝ := fun r ↦ y (.inr (.inl r))
  let yID : SDIneqRow G L S H → ℝ := fun r ↦ y (.inr (.inr (.inl r)))
  let yOpt : ℝ := y (.inr (.inr (.inr ())))
  have hcolP : ∀ v, (∑ e, sdEqMat net e v * qP e) + (∑ r, sdIneqMat N r v * yIP r) +
      (-sdCost net v) * yOpt = scCost net (.inl v) := fun v ↦ by
    have h := congrFun hAt (.inl v)
    rw [mkEqIneq_transpose_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at h
    simp only [Fintype.sum_unique, scEqMat, scIneqMat, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add] at h; linarith
  have hcolD : ∀ w, (∑ e, sdDualEqMat net e w * qD e) + (∑ r, sdDualIneqMat N r w * yID r) +
      sdDualObjCoeff net load w * yOpt = 0 := fun w ↦ by
    have h := congrFun hAt (.inr w)
    rw [mkEqIneq_transpose_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at h
    simp only [Fintype.sum_unique, scEqMat, scIneqMat, scCost, zero_mul, Finset.sum_const_zero,
      zero_add] at h; linarith
  rcases sdCol_eval net qP yIP with ⟨cG, cF, cA, cC, cD, cS⟩
  have hIneq : ∀ r, (match r with
        | .fMax l t | .fMin l t => qD (.dLine l t) | .pMax g t | .pMin g t => qD (.dGen g t)
        | .eMax s t | .eMin s t => qD (.dSoc s t)
        | .chMin s t => qD (.dCh s t) | .disMin s t => qD (.dDis s t)) +
      sdIneqSign r * yID r + sdIneqSign r * sdIneqRhs net r * yOpt = 0 := fun r ↦ by
    have h := hcolD (.ineq r); rwa [sdDualCol_eval] at h
  rw [storageCombinedDualFeasible_iff]
  refine ⟨⟨fun g t ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_,
      fun l t ↦ ?_, fun i t ↦ ?_, fun s ↦ rfl, fun s t ↦ ?_,
      fun l t ↦ neg_nonpos.mpr (hy0 (.inr (.inl (.fMax l t)))),
      fun l t ↦ hy0 (.inr (.inl (.fMin l t))),
      fun g t ↦ neg_nonpos.mpr (hy0 (.inr (.inl (.pMax g t)))),
      fun g t ↦ hy0 (.inr (.inl (.pMin g t))),
      fun s t ↦ neg_nonpos.mpr (hy0 (.inr (.inl (.eMax s t)))),
      fun s t ↦ hy0 (.inr (.inl (.eMin s t))),
      fun s t ↦ hy0 (.inr (.inl (.chMin s t))), fun s t ↦ hy0 (.inr (.inl (.disMin s t))),
      neg_nonpos.mpr (hy0 (.inr (.inr (.inr ())))),
      fun g t ↦ ?_, fun g t ↦ ?_, fun l t ↦ ?_, fun l t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_,
      fun s t ↦ ?_, fun s t ↦ ?_⟩, ?_⟩
  · have h := hcolP (.gen g t); rw [cG] at h
    simp only [mulToStorageCombinedDual, scCost, sdCost, qP, yIP, yOpt] at h ⊢; linarith
  · have h := hcolP (.flow l t); rw [cF] at h
    simp only [mulToStorageCombinedDual, scCost, sdCost, qP, yIP, yOpt] at h ⊢; linarith
  · have h := hcolP (.angle i t); rw [cA] at h
    simp only [mulToStorageCombinedDual, scCost, sdCost, qP, yOpt] at h ⊢; linarith
  · have h := hcolP (.charge s t); rw [cC] at h
    simp only [mulToStorageCombinedDual, scCost, sdCost, qP, yIP, yOpt] at h ⊢; linarith
  · have h := hcolP (.discharge s t); rw [cD] at h
    simp only [mulToStorageCombinedDual, scCost, sdCost, qP, yIP, yOpt] at h ⊢; linarith
  · have h := hcolP (.soc s t.succ); rw [cS] at h
    simp only [mulToStorageCombinedDual, scCost, sdCost, qP, yIP, yOpt] at h ⊢; linarith
  · have h := hcolD (.z l t); rw [sdDualCol_eval] at h
    simp only [mulToStorageCombinedDual, qD] at h ⊢; linarith
  · have h := hcolD (.pi i t); rw [sdDualCol_eval] at h
    simp only [mulToStorageCombinedDual, qD, yOpt] at h ⊢; linarith
  · have h := hcolD (.alpha s t); rw [sdDualCol_eval] at h
    simp only [mulToStorageCombinedDual, Fin.cases_succ, qD] at h ⊢; linarith
  · have h := hIneq (.pMax g t); have hnn := hy0 (.inr (.inr (.inl (.pMax g t))))
    simp only [mulToStorageCombinedDual, sdIneqSign, sdIneqRhs, qD, yID, yOpt] at h ⊢; linarith
  · have h := hIneq (.pMin g t); have hnn := hy0 (.inr (.inr (.inl (.pMin g t))))
    simp only [mulToStorageCombinedDual, sdIneqSign, sdIneqRhs, qD, yID, yOpt] at h ⊢; linarith
  · have h := hIneq (.fMax l t); have hnn := hy0 (.inr (.inr (.inl (.fMax l t))))
    simp only [mulToStorageCombinedDual, sdIneqSign, sdIneqRhs, qD, yID, yOpt] at h ⊢; linarith
  · have h := hIneq (.fMin l t); have hnn := hy0 (.inr (.inr (.inl (.fMin l t))))
    simp only [mulToStorageCombinedDual, sdIneqSign, sdIneqRhs, qD, yID, yOpt] at h ⊢; linarith
  · have h := hIneq (.eMax s t); have hnn := hy0 (.inr (.inr (.inl (.eMax s t))))
    simp only [mulToStorageCombinedDual, sdIneqSign, sdIneqRhs, Fin.cases_succ, qD, yID,
      yOpt] at h ⊢
    linarith
  · have h := hIneq (.eMin s t); have hnn := hy0 (.inr (.inr (.inl (.eMin s t))))
    simp only [mulToStorageCombinedDual, sdIneqSign, sdIneqRhs, Fin.cases_succ, qD, yID] at h ⊢
    linarith
  · have h := hIneq (.chMin s t); have hnn := hy0 (.inr (.inr (.inl (.chMin s t))))
    simp only [mulToStorageCombinedDual, sdIneqSign, sdIneqRhs, qD, yID] at h ⊢; linarith
  · have h := hIneq (.disMin s t); have hnn := hy0 (.inr (.inr (.inl (.disMin s t))))
    simp only [mulToStorageCombinedDual, sdIneqSign, sdIneqRhs, qD, yID] at h ⊢; linarith
  · rw [storageCombinedDualObj_def, mkEqIneq_rhs_dot, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [scEqRhs, scIneqRhs, zero_mul, Finset.sum_const_zero, add_zero]
    have hPrim := sdRhs_dot net load qP yIP
    have hDual : (∑ e : SDDualEqRow N G L S H, sdDualEqRhs net e * qD e) =
        ∑ t : Fin H, ∑ g : G, qD (.dGen g t) * net.cost g := by
      rw [sum_sdDualEqRow]; simp only [sdDualEqRhs, zero_mul, Finset.sum_const_zero, add_zero]
      simp_rw [mul_comm (net.cost _)]
    change _ = ((∑ e, sdEqRhs load e * qP e) + ∑ e, sdDualEqRhs net e * qD e) +
      ∑ r, sdIneqRhs net r * yIP r
    rw [hDual]; simp only [mulToStorageCombinedDual, qP, qD, yIP] at hPrim ⊢; linarith

/-- **Strong duality for the Combined Storage Model
(`Eq. (Combined Storage Model)`, `Eq. (Combined Storage Dual)`)**: every optimal Combined Storage
Model solution `(x, d)` admits an optimal Combined Storage Model dual `p` satisfying
`storageEmissions net x = storageCombinedDualObj net load p`. -/
theorem storageCombined_strong_duality_of_primalOptimal [DecidableEq N]
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hopt : StorageCombinedOptimal net load x d) :
    ∃ p : StorageCombinedDual N G L S H, StorageCombinedDualOptimal net load p ∧
      storageEmissions net x = storageCombinedDualObj net load p := by
  classical
  rcases (storageCombinedOptimal_iff net load x d).mp hopt with ⟨hfeas, hmin⟩
  have hprim : LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (mkEqIneqMat (scEqMat net) (scIneqMat net load))
      (mkEqIneqRhs (scEqRhs net load) (scIneqRhs net)) (scCost net) (scToVar x d) := by
    refine ⟨(mkEqIneq_primal_iff ..).mpr ((scMat_primal_iff net load (scToVar x d)).mpr hfeas),
      fun u' hu' ↦ ?_⟩
    have hle := hmin (varToSDPrimal (u' ∘ .inl)) (varToSDDual (u' ∘ .inr))
      ((scMat_primal_iff net load u').mp ((mkEqIneq_primal_iff ..).mp hu'))
    simpa only [storageEmissions_def, scCost, dotProduct, Fintype.sum_sum_type, sum_sdVar,
      zero_mul, Finset.sum_const_zero, add_zero, scToVar, Sum.elim_inl, sdToVar,
      varToSDPrimal, Function.comp_apply] using hle
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal hprim
  obtain ⟨hp_feas, hp_obj⟩ := scMat_dual_of_feasible net load hy.isUnrestrictedIneqDualFeasible
  have hem_eq : storageEmissions net x =
      storageCombinedDualObj net load (mulToStorageCombinedDual y) := by
    rw [hp_obj, hEq]
    simp only [storageEmissions_def, scCost, dotProduct, Fintype.sum_sum_type, sum_sdVar,
      zero_mul, Finset.sum_const_zero, add_zero, scToVar, Sum.elim_inl, sdToVar]
  exact ⟨mulToStorageCombinedDual y,
    storageCombinedDualOptimal_of_eq_emissions hfeas hp_feas hem_eq, hem_eq⟩

/-- **Zero duality gap for arbitrary Combined Storage Model optima**: any primal optimal pair
`(x, d)` and any dual optimal multiplier tuple `p` achieve equal primal emissions and dual
objective. -/
theorem storageCombined_emissions_eq_dualObj_of_optimal [DecidableEq N]
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hopt : StorageCombinedOptimal net load x d)
    (hp : StorageCombinedDualOptimal net load p) :
    storageEmissions net x = storageCombinedDualObj net load p := by
  obtain ⟨pStar, hpStar, hEq⟩ := storageCombined_strong_duality_of_primalOptimal hopt
  rcases (storageCombinedOptimal_iff net load x d).mp hopt with ⟨hfeas, _⟩
  rcases (storageCombinedDualOptimal_iff net load p).mp hp with ⟨hpfeas, hpmax⟩
  rcases (storageCombinedDualOptimal_iff net load pStar).mp hpStar with ⟨hpStarfeas, _⟩
  exact le_antisymm (hEq ▸ hpmax pStar hpStarfeas) (storageCombined_weak_duality hfeas hpfeas)

end SCProofs
end StorageCombinedStrongDuality

end Papers.arxiv_2603_19530
