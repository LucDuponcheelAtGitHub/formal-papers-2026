module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jichao Jiang, Cristian McGee, El Houcine
   Bergou, HanQin Cai, Aritra Dutta, "TACO: Ternary Absolute-max Column-wise One-sparse
   Optimizer for LLM Fine-Tuning", arXiv:2610.02199 (v2), https://arxiv.org/abs/2610.02199.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02199.Continuation

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Sequential Layerwise Deep-Network Equivalence (`rmk:layerwise`)

This module formalizes the sequential layerwise network remark (`rmk:layerwise`) of
`arXiv:2610.02199v2`, extending the continuation equivalence between practical TACO and the
zero-epsilon Adam proxy inductively across sequential layerwise fine-tuning of a depth-$L$ neural
network.

## Main declarations

* `layerwiseHidden`, `layerwiseLoss`, `layerwiseSuffix`, `layerwiseStagePhi`: forward-pass hidden
  activations $h_0 = x$, $h_{\ell} = \sigma_{\ell}(W^{(\ell)} h_{\ell - 1})$, network objective,
  and stage-$\ell$ outer loss holding all other layers fixed.
* `layerwiseLoss_update_eq`, `differentiable_layerwiseStagePhi`: stage-wise coherent factorization
  and differentiability of $\phi_\ell$.
* `layerwise_taco_adam_equiv`: inductive proof across $\ell = 1, \dots, L$ that practical TACO and
  the Adam proxy reach identical intermediate and final networks and produce identical layer
  activations.

## Source correspondence

* `Appendix.tex` lines 222–235.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_02199

section LayerwiseExtension

/-- Forward pass activations `h_0 = x`, `h_{j+1} = σ_j (W^{(j)} h_j)` for a depth-`L` multilayer
network. -/
def layerwiseHidden {L : ℕ} {dims : Fin (L + 1) → Type*} [∀ j, Fintype (dims j)]
    (σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ)
    (x : dims 0 → ℝ) :
    (j : ℕ) → (hj : j ≤ L) → (dims ⟨j, Nat.lt_succ_of_le hj⟩ → ℝ)
  | 0, _ => x
  | j + 1, hj =>
    let l : Fin L := ⟨j, hj⟩
    σ l (W l *ᵥ layerwiseHidden σ W x j (Nat.le_of_lt hj))

/-- End-to-end objective `loss (h_L)` of the depth-`L` network. -/
def layerwiseLoss {L : ℕ} {dims : Fin (L + 1) → Type*} [∀ j, Fintype (dims j)]
    (loss : (dims ⟨L, Nat.lt_succ_self L⟩ → ℝ) → ℝ)
    (σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ) (x : dims 0 → ℝ) : ℝ :=
  loss (layerwiseHidden σ W x L le_rfl)

/-- Suffix forward evaluation after layer `l` mapping pre-activation `v = W^{(l)} h_{l-1}` to
layer `l + 1 + k`. -/
def layerwiseSuffix {L : ℕ} {dims : Fin (L + 1) → Type*} [∀ j, Fintype (dims j)]
    (σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ)
    (l : Fin L) (v : dims l.succ → ℝ) :
    (k : ℕ) → (hk : l.val + 1 + k ≤ L) →
      (dims ⟨l.val + 1 + k, Nat.lt_succ_of_le hk⟩ → ℝ)
  | 0, _ => σ l v
  | k + 1, hk =>
    let idx : Fin L := ⟨l.val + 1 + k, hk⟩
    σ idx (W idx *ᵥ layerwiseSuffix σ W l v k (Nat.le_of_lt hk))

/-- Stage-`l` outer objective `φ_l(v)` obtained by holding all layers other than `l` fixed. -/
def layerwiseStagePhi {L : ℕ} {dims : Fin (L + 1) → Type*} [∀ j, Fintype (dims j)]
    (loss : (dims ⟨L, Nat.lt_succ_self L⟩ → ℝ) → ℝ)
    (σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ)
    (l : Fin L) (v : dims l.succ → ℝ) : ℝ :=
  let hfin : (⟨l.val + 1 + (L - (l.val + 1)),
      Nat.lt_succ_of_le (Nat.add_sub_of_le l.isLt).le⟩ : Fin (L + 1)) =
      ⟨L, Nat.lt_succ_self L⟩ :=
    Fin.ext (Nat.add_sub_of_le l.isLt)
  loss (hfin ▸ layerwiseSuffix σ W l v (L - (l.val + 1)) (Nat.add_sub_of_le l.isLt).le)

private lemma layerwiseHidden_update_le {L : ℕ} {dims : Fin (L + 1) → Type*}
    [∀ j, Fintype (dims j)] (σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ)
    (l : Fin L) (M : Matrix (dims l.succ) (dims l.castSucc) ℝ) (x : dims 0 → ℝ)
    {j : ℕ} (hj : j ≤ L) (hle : j ≤ l.val) :
    layerwiseHidden σ (Function.update W l M) x j hj = layerwiseHidden σ W x j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let r : Fin L := ⟨j, hj⟩
    have hne : r ≠ l := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [r] at hv
      omega
    dsimp only [layerwiseHidden]
    rw [Function.update_of_ne hne, ih (Nat.le_of_lt hj) (Nat.le_of_lt hle)]

private lemma layerwiseHidden_update_suffix {L : ℕ} {dims : Fin (L + 1) → Type*}
    [∀ j, Fintype (dims j)] (σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ)
    (l : Fin L) (M : Matrix (dims l.succ) (dims l.castSucc) ℝ) (x : dims 0 → ℝ)
    (k : ℕ) (hk : l.val + 1 + k ≤ L) :
    layerwiseHidden σ (Function.update W l M) x (l.val + 1 + k) hk =
      layerwiseSuffix σ W l (M *ᵥ layerwiseHidden σ W x l.val l.isLt.le) k hk := by
  induction k with
  | zero =>
    rcases l with ⟨lv, hlv⟩
    dsimp only [layerwiseHidden, layerwiseSuffix]
    have hprev := layerwiseHidden_update_le σ W ⟨lv, hlv⟩ M x (Nat.le_of_lt hk) le_rfl
    change σ ⟨lv, hlv⟩ (Function.update W ⟨lv, hlv⟩ M ⟨lv, hlv⟩ *ᵥ
        layerwiseHidden σ (Function.update W ⟨lv, hlv⟩ M) x lv (Nat.le_of_lt hk)) =
      σ ⟨lv, hlv⟩ (M *ᵥ layerwiseHidden σ W x lv hlv.le)
    rw [hprev, Function.update_self]
  | succ k ih =>
    let idx : Fin L := ⟨l.val + 1 + k, hk⟩
    have hne : idx ≠ l := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [idx] at hv
      omega
    change σ idx (Function.update W l M idx *ᵥ
        layerwiseHidden σ (Function.update W l M) x (l.val + 1 + k) (Nat.le_of_lt hk)) =
      σ idx (W idx *ᵥ layerwiseSuffix σ W l (M *ᵥ layerwiseHidden σ W x l.val l.isLt.le) k
        (Nat.le_of_lt hk))
    rw [Function.update_of_ne hne, ih (Nat.le_of_lt hk)]

private lemma layerwiseHidden_eq_cast {L : ℕ} {dims : Fin (L + 1) → Type*}
    [∀ j, Fintype (dims j)] (σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ) (x : dims 0 → ℝ)
    {j₁ j₂ : ℕ} (h1 : j₁ ≤ L) (h2 : j₂ ≤ L) (heq : j₁ = j₂) :
    (Fin.ext heq : (⟨j₁, Nat.lt_succ_of_le h1⟩ : Fin (L + 1)) =
        ⟨j₂, Nat.lt_succ_of_le h2⟩) ▸ layerwiseHidden σ W x j₁ h1 =
      layerwiseHidden σ W x j₂ h2 := by
  subst heq
  rfl

/-- Stage factorization when holding all layers other than `l` fixed: varying only layer `l` gives
`F_l(M) = φ_l(M *ᵥ h_l)` where `h_l` is the fixed input activation to layer `l`. -/
theorem layerwiseLoss_update_eq {L : ℕ} {dims : Fin (L + 1) → Type*} [∀ j, Fintype (dims j)]
    (loss : (dims ⟨L, Nat.lt_succ_self L⟩ → ℝ) → ℝ)
    (σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ) (x : dims 0 → ℝ) (l : Fin L)
    (M : Matrix (dims l.succ) (dims l.castSucc) ℝ) :
    layerwiseLoss loss σ (Function.update W l M) x =
      layerwiseStagePhi loss σ W l (M *ᵥ layerwiseHidden σ W x l.val l.isLt.le) := by
  unfold layerwiseLoss layerwiseStagePhi
  congr 1
  rw [← layerwiseHidden_update_suffix]
  exact (layerwiseHidden_eq_cast σ (Function.update W l M) x
    (Nat.add_sub_of_le l.isLt).le le_rfl (Nat.add_sub_of_le l.isLt)).symm

private lemma differentiable_mulVec {m n : Type*} [Fintype n]
    (W : Matrix m n ℝ) : Differentiable ℝ (fun v : n → ℝ ↦ W *ᵥ v) := by
  let T : (n → ℝ) →ₗ[ℝ] (m → ℝ) := Matrix.mulVecLin W
  exact (⟨T, T.continuous_of_finiteDimensional⟩ : (n → ℝ) →L[ℝ] (m → ℝ)).differentiable

private lemma differentiable_finCast_comp {N : ℕ} {β : Type*} [NormedAddCommGroup β]
    [NormedSpace ℝ β] {α : Fin N → Type*} {a b : Fin N} (h : a = b)
    {f : β → (α a → ℝ)} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun v : β ↦ (h ▸ f v : α b → ℝ)) := by
  subst h
  exact hf

private lemma differentiable_layerwiseSuffix {L : ℕ} {dims : Fin (L + 1) → Type*}
    [∀ j, Fintype (dims j)]
    {σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ)} (hσ : ∀ l, Differentiable ℝ (σ l))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ) (l : Fin L)
    (k : ℕ) (hk : l.val + 1 + k ≤ L) :
    Differentiable ℝ (fun v : dims l.succ → ℝ ↦ layerwiseSuffix σ W l v k hk) := by
  induction k with
  | zero => exact hσ l
  | succ k ih =>
    let idx : Fin L := ⟨l.val + 1 + k, hk⟩
    exact (hσ idx).comp ((differentiable_mulVec (W idx)).comp (ih (Nat.le_of_lt hk)))

/-- Differentiability of `layerwiseStagePhi` whenever `loss` and all `σ l` are differentiable. -/
theorem differentiable_layerwiseStagePhi {L : ℕ} {dims : Fin (L + 1) → Type*}
    [∀ j, Fintype (dims j)] {loss : (dims ⟨L, Nat.lt_succ_self L⟩ → ℝ) → ℝ}
    (hloss : Differentiable ℝ loss)
    {σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ)} (hσ : ∀ l, Differentiable ℝ (σ l))
    (W : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ) (l : Fin L) :
    Differentiable ℝ (layerwiseStagePhi loss σ W l) := by
  unfold layerwiseStagePhi
  exact hloss.comp (differentiable_finCast_comp _
    (differentiable_layerwiseSuffix hσ W l (L - (l.val + 1)) (Nat.add_sub_of_le l.isLt).le))

/-- Sequential layerwise equivalence of practical TACO and the zero-epsilon Adam proxy on a
depth-`L` network with differentiable activations and loss: if at each stage `s = 0, ..., L - 1`
practical TACO and the Adam proxy both converge from the shared layer weights to limits attaining
the same pre-activation `u★_s`, then every intermediate network `WTaco s = WAdam s` coincides, and
the final trained networks `WTaco L = WAdam L` and all hidden activations agree. -/
theorem layerwise_taco_adam_equiv {L : ℕ} {dims : Fin (L + 1) → Type*} [∀ j, Fintype (dims j)]
    [∀ j, Nonempty (dims j)] [∀ j, LinearOrder (dims j)]
    {loss : (dims ⟨L, Nat.lt_succ_self L⟩ → ℝ) → ℝ} (hloss : Differentiable ℝ loss)
    {σ : ∀ l : Fin L, (dims l.succ → ℝ) → (dims l.succ → ℝ)} (hσ : ∀ l, Differentiable ℝ (σ l))
    (x : dims 0 → ℝ) (W₀ : ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ)
    (k : Fin L → ℕ) (μ : Fin L → ℝ) {β₁ β₂ : ℝ}
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (η_taco η_adam : Fin L → ℕ → ℝ)
    (WTaco WAdam : ℕ → ∀ l : Fin L, Matrix (dims l.succ) (dims l.castSucc) ℝ)
    (ustar : ∀ l : Fin L, dims l.succ → ℝ)
    (hinit_taco : WTaco 0 = W₀) (hinit_adam : WAdam 0 = W₀)
    (hstage : ∀ (s : ℕ) (hs : s < L),
      let l : Fin L := ⟨s, hs⟩
      ∃ W_TACO_l W_Adam_l : Matrix (dims l.succ) (dims l.castSucc) ℝ,
        Filter.Tendsto
          (practicalTacoWeight (k l) (μ l)
            (fun M ↦ layerwiseLoss loss σ (Function.update (WTaco s) l M) x)
            (η_taco l) (WTaco s l)) Filter.atTop (𝓝 W_TACO_l) ∧
        W_TACO_l *ᵥ layerwiseHidden σ (WTaco s) x s hs.le = ustar l ∧
        Filter.Tendsto
          (adamProxyWeight β₁ β₂
            (fun M ↦ layerwiseLoss loss σ (Function.update (WAdam s) l M) x)
            (η_adam l) (WAdam s l)) Filter.atTop (𝓝 W_Adam_l) ∧
        W_Adam_l *ᵥ layerwiseHidden σ (WAdam s) x s hs.le = ustar l ∧
        WTaco (s + 1) = Function.update (WTaco s) l W_TACO_l ∧
        WAdam (s + 1) = Function.update (WAdam s) l W_Adam_l) :
    (∀ s ≤ L, WTaco s = WAdam s) ∧
      (∀ (j : ℕ) (hj : j ≤ L),
        layerwiseHidden σ (WTaco L) x j hj = layerwiseHidden σ (WAdam L) x j hj) := by
  have hmatch : ∀ s ≤ L, WTaco s = WAdam s := by
    intro s hsL
    induction s with
    | zero => exact hinit_taco.trans hinit_adam.symm
    | succ s ih =>
      have hs : s < L := hsL
      have hWs : WTaco s = WAdam s := ih (Nat.le_of_lt hs)
      obtain ⟨W_TACO_l, W_Adam_l, hT_lim, hT_out, hA_lim, hA_out, hT_upd, hA_upd⟩ := hstage s hs
      let l : Fin L := ⟨s, hs⟩
      let W := WTaco s
      let z := layerwiseHidden σ W x s hs.le
      let φ := layerwiseStagePhi loss σ W l
      have hφ : Differentiable ℝ φ := differentiable_layerwiseStagePhi hloss hσ W l
      have hobj_taco : (fun M ↦ layerwiseLoss loss σ (Function.update (WTaco s) l M) x) =
          (fun M ↦ φ (M *ᵥ z)) := by
        ext M; exact layerwiseLoss_update_eq loss σ W x l M
      have hobj_adam : (fun M ↦ layerwiseLoss loss σ (Function.update (WAdam s) l M) x) =
          (fun M ↦ φ (M *ᵥ z)) := by
        ext M; rw [← hWs]; exact layerwiseLoss_update_eq loss σ W x l M
      rw [hobj_taco] at hT_lim
      rw [hobj_adam, ← hWs] at hA_lim
      have hWeq : W_TACO_l = W_Adam_l := by
        by_cases hz : z = 0
        · rw [hz] at hT_lim hA_lim
          have hT_lim' : Filter.Tendsto (fun _ : ℕ ↦ W l) Filter.atTop (𝓝 W_TACO_l) :=
            hT_lim.congr fun t ↦
              practicalTacoWeight_const_of_vec_zero (k l) (μ l) φ (η_taco l) (W l) t
          have hA_lim' : Filter.Tendsto (fun _ : ℕ ↦ W l) Filter.atTop (𝓝 W_Adam_l) :=
            hA_lim.congr fun t ↦
              adamProxyWeight_const_of_vec_zero β₁ β₂ φ (η_adam l) (W l) t
          exact (tendsto_nhds_unique hT_lim' tendsto_const_nhds).trans
            (tendsto_nhds_unique hA_lim' tendsto_const_nhds).symm
        · change W_TACO_l *ᵥ z = ustar l at hT_out
          have hA_out' : W_Adam_l *ᵥ z = ustar l := by rwa [← hWs] at hA_out
          exact (taco_adam_continuation_equiv hφ hz (W l) (ustar l) (k l) (μ l)
            hβ1_0 hβ1_1 hβ2_0 hβ2_1 (η_taco l) (η_adam l) hT_lim hT_out hA_lim hA_out').2.2.1
      rw [hT_upd, hA_upd, ← hWs, hWeq]
  refine ⟨hmatch, fun j hj ↦ ?_⟩
  rw [hmatch L le_rfl]

end LayerwiseExtension

end Papers.arxiv_2610_02199
