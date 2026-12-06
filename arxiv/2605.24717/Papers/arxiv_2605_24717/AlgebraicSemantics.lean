module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Giuseppe Greco,
   Alessandra Palmigiano, Mario Piazza, Andrea Sabatini, "Refutation calculi for lattice-based
   logics: from display to tableaux", arXiv:2605.24717, https://arxiv.org/abs/2605.24717.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteLattice.Lemmas
public import Papers.arxiv_2605_24717.Syntax

/-!
# Complete Algebraic Semantics and Soundness for Display LE-Calculi

This module develops the complete algebraic semantics of basic normal lattice-expansion logics
($\mathbf{L}_{\mathrm{LE}}$), their fully residuated expansions ($\mathbf{L}_{\mathrm{LE}}^*$), and
their proper display calculi ($\mathrm{D.LE}$ and cut-free $\underline{\mathrm{D.LE}}$) from
`arXiv:2605.24717`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_24717.CompleteLEAlgebra`, `CompleteLEAlgebra.sharpF`,
  `CompleteLEAlgebra.flatG`, `CompleteLEAlgebra.toExpanded`: complete $\mathcal{L}$-algebras,
  canonical coordinatewise residuals/Galois-adjoints, and canonical $\mathcal{L}^*$-expansions.
- `Papers.arxiv_2605_24717.botTopAlgebra`, `boolConstAlgebra`, `kripkeBinaryAlgebra`: extremal
  $(\bot, \top)$-algebras (including on `Bool`) and Kripke powerset complex algebras.
- `Papers.arxiv_2605_24717.CompleteLEAlgebra.evalFormula`, `CompleteLEAlgebra.evalStruct`,
  `Sequent.ValidIn`, `Sequent.Valid`: algebraic evaluation and soundness of $\mathrm{D.LE}$,
  $\underline{\mathrm{D.LE}}$, $\mathbf{L}_{\mathrm{LE}}$, and $\mathbf{L}_{\mathrm{LE}}^*$.

## Source correspondence

- Section 2, Preliminaries (Footnote `footnote:complete algebras` and soundness of $\mathrm{D.LE}$
  w.r.t. complete $\mathcal{L}$-algebras): `CompleteLEAlgebra`, `CompleteLEAlgebra.sharpF`,
  `CompleteLEAlgebra.flatG`, `CompleteLEAlgebra.toExpanded`, `DLEDeriv.validIn`, `DLEDeriv.valid`.
- Section 4, Soundness and completeness (extremal two-element Boolean interpretations in Theorem 1
  `thm:soundness`): `botTopAlgebra`, `boolConstAlgebra`, `Sequent.not_valid_of_bool`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24717

universe u v w

/-! ### Complete $\mathcal{L}$-algebras, normality, and canonical residuation -/

/-- A complete $\mathcal{L}$-algebra over a complete lattice `α`, equipping each $f \in \mathcal{F}$
and $g \in \mathcal{G}$ with operations preserving or reversing arbitrary suprema and infima in each
coordinate according to $\varepsilon_f$ and $\varepsilon_g$. -/
structure CompleteLEAlgebra {F G : Type*} (L : LESignature F G) (α : Type*)
    [CompleteLattice α] where
  /-- Algebraic operation $f^{\mathbb{A}}$ for $f \in \mathcal{F}$. -/
  opF : (f : F) → (Fin (L.arityF f) → α) → α
  /-- Algebraic operation $g^{\mathbb{A}}$ for $g \in \mathcal{G}$. -/
  opG : (g : G) → (Fin (L.arityG g) → α) → α
  /-- Complete join-preservation in coordinates $i$ with $\varepsilon_f(i) = 1$. -/
  opF_sSup_pos : ∀ (f : F) (i : Fin (L.arityF f)), L.epsF f i = .pos →
    ∀ (args : Fin (L.arityF f) → α) (S : Set α),
      opF f (updateArg args i (sSup S)) = ⨆ x ∈ S, opF f (updateArg args i x)
  /-- Complete meet-reversal in coordinates $i$ with $\varepsilon_f(i) = \partial$. -/
  opF_sInf_dual : ∀ (f : F) (i : Fin (L.arityF f)), L.epsF f i = .dual →
    ∀ (args : Fin (L.arityF f) → α) (S : Set α),
      opF f (updateArg args i (sInf S)) = ⨆ x ∈ S, opF f (updateArg args i x)
  /-- Complete meet-preservation in coordinates $j$ with $\varepsilon_g(j) = 1$. -/
  opG_sInf_pos : ∀ (g : G) (j : Fin (L.arityG g)), L.epsG g j = .pos →
    ∀ (args : Fin (L.arityG g) → α) (S : Set α),
      opG g (updateArg args j (sInf S)) = ⨅ x ∈ S, opG g (updateArg args j x)
  /-- Complete join-reversal in coordinates $j$ with $\varepsilon_g(j) = \partial$. -/
  opG_sSup_dual : ∀ (g : G) (j : Fin (L.arityG g)), L.epsG g j = .dual →
    ∀ (args : Fin (L.arityG g) → α) (S : Set α),
      opG g (updateArg args j (sSup S)) = ⨅ x ∈ S, opG g (updateArg args j x)

private theorem updateArg_comm {α : Sort*} {n : ℕ} (v : Fin n → α) {i j : Fin n} (h : i ≠ j)
    (x y : α) : updateArg (updateArg v i x) j y = updateArg (updateArg v j y) i x := by
  funext k; by_cases h₁ : k = j <;> by_cases h₂ : k = i <;> simp_all

private theorem eq_of_forall_le_iff {α : Type*} [PartialOrder α] {x y : α}
    (h : ∀ c : α, x ≤ c ↔ y ≤ c) : x = y := le_antisymm ((h y).mpr le_rfl) ((h x).mp le_rfl)
private theorem eq_of_forall_ge_iff {α : Type*} [PartialOrder α] {x y : α}
    (h : ∀ c : α, c ≤ x ↔ c ≤ y) : x = y := le_antisymm ((h x).mp le_rfl) ((h y).mpr le_rfl)
private theorem biSup_pair {α : Type*} [CompleteLattice α] (f : α → α) (a b : α) :
    (⨆ x ∈ ({a, b} : Set α), f x) = f a ⊔ f b :=
  le_antisymm (iSup₂_le <| by rintro x (rfl | rfl) <;> [exact le_sup_left; exact le_sup_right])
    (sup_le (le_iSup₂_of_le a (by simp) le_rfl) (le_iSup₂_of_le b (by simp) le_rfl))
private theorem biInf_pair {α : Type*} [CompleteLattice α] (f : α → α) (a b : α) :
    (⨅ x ∈ ({a, b} : Set α), f x) = f a ⊓ f b :=
  le_antisymm (le_inf (iInf₂_le_of_le a (by simp) le_rfl) (iInf₂_le_of_le b (by simp) le_rfl))
    (le_iInf₂ <| by rintro x (rfl | rfl) <;> [exact inf_le_left; exact inf_le_right])

private theorem multi_coord_rel {α : Type*} {n : ℕ} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {Fop : (Fin n → α) → α} {eps : Fin n → Polarity}
    (hstep : ∀ (i : Fin n) (args : Fin n → α) {a b : α},
      turnstilePol R (eps i) a b → R (Fop (updateArg args i a)) (Fop (updateArg args i b)))
    {u v : Fin n → α} (h : ∀ k, turnstilePol R (eps k) (u k) (v k)) : R (Fop u) (Fop v) := by
  let interp (m : ℕ) (k : Fin n) : α := if k.val < m then v k else u k
  suffices ∀ m ≤ n, R (Fop u) (Fop (interp m)) by
    have hfin : interp n = v := by funext k; simp [interp, k.is_lt]
    exact hfin ▸ this n le_rfl
  intro m hm; induction m with
  | zero => have h0 : interp 0 = u := by funext k; simp [interp]
            exact h0 ▸ hrefl (Fop u)
  | succ m ih =>
    have hmn : m < n := Nat.lt_of_succ_le hm
    let idx : Fin n := ⟨m, hmn⟩
    have hupd : interp (m + 1) = updateArg (interp m) idx (v idx) := by
      funext k
      by_cases hk : k = idx
      · subst hk; simp [interp, idx]
      · have : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
        have hiff : (k.val < m + 1) ↔ (k.val < m) := by omega
        simp [interp, hk, hiff]
    have hcur : interp m idx = u idx := by simp [interp, idx]
    have hstep' := hstep idx (interp m) (h idx)
    rw [← hcur, updateArg_eq_self] at hstep'; rw [hupd]; exact htrans (ih (Nat.le_of_lt hmn)) hstep'

/-- Simultaneous coordinatewise monotonicity of $f \in \mathcal{F}$ in
$\mathbf{L}_{\mathrm{LE}}$. -/
theorem BasicLEDeriv.monoF_all {F G AtProp : Type*} {L : LESignature F G} (f : F)
    {u v : Fin (L.arityF f) → Formula L AtProp}
    (h : ∀ k, turnstilePol (BasicLEDeriv L) (L.epsF f k) (u k) (v k)) :
    BasicLEDeriv L (.opF f u) (.opF f v) :=
  multi_coord_rel BasicLEDeriv.refl BasicLEDeriv.trans (BasicLEDeriv.monoF f) h

/-- Simultaneous coordinatewise monotonicity of $g \in \mathcal{G}$ in
$\mathbf{L}_{\mathrm{LE}}$. -/
theorem BasicLEDeriv.monoG_all {F G AtProp : Type*} {L : LESignature F G} (g : G)
    {u v : Fin (L.arityG g) → Formula L AtProp}
    (h : ∀ k, turnstilePol (BasicLEDeriv L) (L.epsG g k) (u k) (v k)) :
    BasicLEDeriv L (.opG g u) (.opG g v) :=
  multi_coord_rel BasicLEDeriv.refl BasicLEDeriv.trans (BasicLEDeriv.monoG g) h

section CompleteLEAlgebraAPI
variable {F G : Type*} {L : LESignature F G} {α : Type*} [CompleteLattice α]
  (alg : CompleteLEAlgebra L α)

/-- Preservation of $\bot$ in monotone coordinates of $f \in \mathcal{F}$. -/
theorem CompleteLEAlgebra.opF_bot_pos (f : F) (i : Fin (L.arityF f)) (h : L.epsF f i = .pos)
    (args : Fin (L.arityF f) → α) : alg.opF f (updateArg args i ⊥) = ⊥ := by
  simpa using alg.opF_sSup_pos f i h args ∅
/-- Reversal of $\top$ to $\bot$ in antitone coordinates of $f \in \mathcal{F}$. -/
theorem CompleteLEAlgebra.opF_top_dual (f : F) (i : Fin (L.arityF f)) (h : L.epsF f i = .dual)
    (args : Fin (L.arityF f) → α) : alg.opF f (updateArg args i ⊤) = ⊥ := by
  simpa using alg.opF_sInf_dual f i h args ∅
/-- Preservation of $\top$ in monotone coordinates of $g \in \mathcal{G}$. -/
theorem CompleteLEAlgebra.opG_top_pos (g : G) (j : Fin (L.arityG g)) (h : L.epsG g j = .pos)
    (args : Fin (L.arityG g) → α) : alg.opG g (updateArg args j ⊤) = ⊤ := by
  simpa using alg.opG_sInf_pos g j h args ∅
/-- Reversal of $\bot$ to $\top$ in antitone coordinates of $g \in \mathcal{G}$. -/
theorem CompleteLEAlgebra.opG_bot_dual (g : G) (j : Fin (L.arityG g)) (h : L.epsG g j = .dual)
    (args : Fin (L.arityG g) → α) : alg.opG g (updateArg args j ⊥) = ⊤ := by
  simpa using alg.opG_sSup_dual g j h args ∅

/-- Binary join preservation in monotone coordinates of $f \in \mathcal{F}$. -/
theorem CompleteLEAlgebra.opF_sup_pos (f : F) (i : Fin (L.arityF f)) (h : L.epsF f i = .pos)
    (args : Fin (L.arityF f) → α) (a b : α) : alg.opF f (updateArg args i (a ⊔ b)) =
      alg.opF f (updateArg args i a) ⊔ alg.opF f (updateArg args i b) := by
  rw [← sSup_pair, alg.opF_sSup_pos f i h args {a, b}, biSup_pair]
/-- Binary meet-to-join reversal in antitone coordinates of $f \in \mathcal{F}$. -/
theorem CompleteLEAlgebra.opF_inf_dual (f : F) (i : Fin (L.arityF f)) (h : L.epsF f i = .dual)
    (args : Fin (L.arityF f) → α) (a b : α) : alg.opF f (updateArg args i (a ⊓ b)) =
      alg.opF f (updateArg args i a) ⊔ alg.opF f (updateArg args i b) := by
  rw [← sInf_pair, alg.opF_sInf_dual f i h args {a, b}, biSup_pair]
/-- Binary meet preservation in monotone coordinates of $g \in \mathcal{G}$. -/
theorem CompleteLEAlgebra.opG_inf_pos (g : G) (j : Fin (L.arityG g)) (h : L.epsG g j = .pos)
    (args : Fin (L.arityG g) → α) (a b : α) : alg.opG g (updateArg args j (a ⊓ b)) =
      alg.opG g (updateArg args j a) ⊓ alg.opG g (updateArg args j b) := by
  rw [← sInf_pair, alg.opG_sInf_pos g j h args {a, b}, biInf_pair]
/-- Binary join-to-meet reversal in antitone coordinates of $g \in \mathcal{G}$. -/
theorem CompleteLEAlgebra.opG_sup_dual (g : G) (j : Fin (L.arityG g)) (h : L.epsG g j = .dual)
    (args : Fin (L.arityG g) → α) (a b : α) : alg.opG g (updateArg args j (a ⊔ b)) =
      alg.opG g (updateArg args j a) ⊓ alg.opG g (updateArg args j b) := by
  rw [← sSup_pair, alg.opG_sSup_dual g j h args {a, b}, biInf_pair]

/-- Single-coordinate polarized monotonicity of $f \in \mathcal{F}$. -/
theorem CompleteLEAlgebra.opF_mono (f : F) (i : Fin (L.arityF f))
    (args : Fin (L.arityF f) → α) {a b : α} (h : turnstilePol (· ≤ ·) (L.epsF f i) a b) :
    alg.opF f (updateArg args i a) ≤ alg.opF f (updateArg args i b) := by
  cases hpol : L.epsF f i with
  | pos => rw [hpol, turnstilePol_pos] at h
           rw [← sup_eq_right.mpr h, alg.opF_sup_pos f i hpol]; exact le_sup_left
  | dual => rw [hpol, turnstilePol_dual] at h
            rw [← inf_eq_right.mpr h, alg.opF_inf_dual f i hpol]; exact le_sup_left

/-- Single-coordinate polarized monotonicity of $g \in \mathcal{G}$. -/
theorem CompleteLEAlgebra.opG_mono (g : G) (j : Fin (L.arityG g))
    (args : Fin (L.arityG g) → α) {a b : α} (h : turnstilePol (· ≤ ·) (L.epsG g j) a b) :
    alg.opG g (updateArg args j a) ≤ alg.opG g (updateArg args j b) := by
  cases hpol : L.epsG g j with
  | pos => rw [hpol, turnstilePol_pos] at h
           rw [← inf_eq_left.mpr h, alg.opG_inf_pos g j hpol]; exact inf_le_right
  | dual => rw [hpol, turnstilePol_dual] at h
            rw [← sup_eq_left.mpr h, alg.opG_sup_dual g j hpol]; exact inf_le_right

/-- Simultaneous polarized monotonicity of $f \in \mathcal{F}$ across all coordinates. -/
theorem CompleteLEAlgebra.opF_mono_all (f : F) {u v : Fin (L.arityF f) → α}
    (h : ∀ k, turnstilePol (· ≤ ·) (L.epsF f k) (u k) (v k)) : alg.opF f u ≤ alg.opF f v :=
  multi_coord_rel (fun _ ↦ le_rfl) le_trans (alg.opF_mono f) h
/-- Simultaneous polarized monotonicity of $g \in \mathcal{G}$ across all coordinates. -/
theorem CompleteLEAlgebra.opG_mono_all (g : G) {u v : Fin (L.arityG g) → α}
    (h : ∀ k, turnstilePol (· ≤ ·) (L.epsG g k) (u k) (v k)) : alg.opG g u ≤ alg.opG g v :=
  multi_coord_rel (fun _ ↦ le_rfl) le_trans (alg.opG_mono g) h

/-- Canonical coordinatewise residual / Galois-adjoint $f^\sharp_i$ on a complete
$\mathcal{L}$-algebra. -/
@[expose] def CompleteLEAlgebra.sharpF (f : F) (i : Fin (L.arityF f))
    (passive : Fin (L.arityF f) → α) (b : α) : α :=
  match L.epsF f i with
  | .pos => sSup { x : α | alg.opF f (updateArg passive i x) ≤ b }
  | .dual => sInf { x : α | alg.opF f (updateArg passive i x) ≤ b }

/-- Canonical coordinatewise residual / Galois-adjoint $g^\flat_j$ on a complete
$\mathcal{L}$-algebra. -/
@[expose] def CompleteLEAlgebra.flatG (g : G) (j : Fin (L.arityG g))
    (passive : Fin (L.arityG g) → α) (a : α) : α :=
  match L.epsG g j with
  | .pos => sInf { y : α | a ≤ alg.opG g (updateArg passive j y) }
  | .dual => sSup { y : α | a ≤ alg.opG g (updateArg passive j y) }

theorem CompleteLEAlgebra.sharpF_def_pos (f : F) (i : Fin (L.arityF f)) (h : L.epsF f i = .pos)
    (passive : Fin (L.arityF f) → α) (b : α) :
    alg.sharpF f i passive b = sSup { x : α | alg.opF f (updateArg passive i x) ≤ b } := by
  simp [CompleteLEAlgebra.sharpF, h]
theorem CompleteLEAlgebra.sharpF_def_dual (f : F) (i : Fin (L.arityF f)) (h : L.epsF f i = .dual)
    (passive : Fin (L.arityF f) → α) (b : α) :
    alg.sharpF f i passive b = sInf { x : α | alg.opF f (updateArg passive i x) ≤ b } := by
  simp [CompleteLEAlgebra.sharpF, h]
theorem CompleteLEAlgebra.flatG_def_pos (g : G) (j : Fin (L.arityG g)) (h : L.epsG g j = .pos)
    (passive : Fin (L.arityG g) → α) (a : α) :
    alg.flatG g j passive a = sInf { y : α | a ≤ alg.opG g (updateArg passive j y) } := by
  simp [CompleteLEAlgebra.flatG, h]
theorem CompleteLEAlgebra.flatG_def_dual (g : G) (j : Fin (L.arityG g)) (h : L.epsG g j = .dual)
    (passive : Fin (L.arityG g) → α) (a : α) :
    alg.flatG g j passive a = sSup { y : α | a ≤ alg.opG g (updateArg passive j y) } := by
  simp [CompleteLEAlgebra.flatG, h]

/-- `sharpF` depends on `passive` only at coordinates distinct from `i`. -/
theorem CompleteLEAlgebra.sharpF_congr (f : F) (i : Fin (L.arityF f))
    {p₁ p₂ : Fin (L.arityF f) → α} (hp : ∀ k, k ≠ i → p₁ k = p₂ k) (b : α) :
    alg.sharpF f i p₁ b = alg.sharpF f i p₂ b := by
  have hupd : ∀ x, updateArg p₁ i x = updateArg p₂ i x := fun x ↦ by
    funext k; by_cases hk : k = i
    · subst hk; simp
    · simp [hk, hp k hk]
  simp only [CompleteLEAlgebra.sharpF, hupd]

/-- `flatG` depends on `passive` only at coordinates distinct from `j`. -/
theorem CompleteLEAlgebra.flatG_congr (g : G) (j : Fin (L.arityG g))
    {p₁ p₂ : Fin (L.arityG g) → α} (hp : ∀ k, k ≠ j → p₁ k = p₂ k) (a : α) :
    alg.flatG g j p₁ a = alg.flatG g j p₂ a := by
  have hupd : ∀ y, updateArg p₁ j y = updateArg p₂ j y := fun y ↦ by
    funext k; by_cases hk : k = j
    · subst hk; simp
    · simp [hk, hp k hk]
  simp only [CompleteLEAlgebra.flatG, hupd]

@[simp, grind =] theorem CompleteLEAlgebra.sharpF_updateArg_self (f : F) (i : Fin (L.arityF f))
    (passive : Fin (L.arityF f) → α) (z b : α) :
    alg.sharpF f i (updateArg passive i z) b = alg.sharpF f i passive b :=
  alg.sharpF_congr f i (fun k hk ↦ updateArg_ne passive i k z hk) b
@[simp, grind =] theorem CompleteLEAlgebra.flatG_updateArg_self (g : G) (j : Fin (L.arityG g))
    (passive : Fin (L.arityG g) → α) (z a : α) :
    alg.flatG g j (updateArg passive j z) a = alg.flatG g j passive a :=
  alg.flatG_congr g j (fun k hk ↦ updateArg_ne passive j k z hk) a

/-- Exact residuation and Galois-adjunction law for `sharpF`:
$f(\overline{a}[x]_i) \leq b \iff x \leq^{\varepsilon_f(i)} f^\sharp_i(\overline{a}[b]_i)$. -/
theorem CompleteLEAlgebra.opF_le_iff_sharpF (f : F) (i : Fin (L.arityF f))
    (passive : Fin (L.arityF f) → α) (x b : α) :
    alg.opF f (updateArg passive i x) ≤ b ↔
      turnstilePol (· ≤ ·) (L.epsF f i) x (alg.sharpF f i passive b) := by
  let S : Set α := { z : α | alg.opF f (updateArg passive i z) ≤ b }
  cases hpol : L.epsF f i with
  | pos =>
    rw [alg.sharpF_def_pos f i hpol, turnstilePol_pos]; refine ⟨fun h ↦ le_sSup h, fun h ↦ ?_⟩
    have hm := alg.opF_mono f i passive (a := x) (b := sSup S) (by simpa [hpol] using h)
    rw [alg.opF_sSup_pos f i hpol] at hm; exact hm.trans (iSup₂_le fun _ hz ↦ hz)
  | dual =>
    rw [alg.sharpF_def_dual f i hpol, turnstilePol_dual]; refine ⟨fun h ↦ sInf_le h, fun h ↦ ?_⟩
    have hm := alg.opF_mono f i passive (a := x) (b := sInf S) (by simpa [hpol] using h)
    rw [alg.opF_sInf_dual f i hpol] at hm; exact hm.trans (iSup₂_le fun _ hz ↦ hz)

/-- Exact residuation and Galois-adjunction law for `flatG`:
$a \leq g(\overline{b}[y]_j) \iff g^\flat_j(\overline{b}[a]_j) \leq^{\varepsilon_g(j)} y$. -/
theorem CompleteLEAlgebra.le_opG_iff_flatG (g : G) (j : Fin (L.arityG g))
    (passive : Fin (L.arityG g) → α) (a y : α) :
    a ≤ alg.opG g (updateArg passive j y) ↔
      turnstilePol (· ≤ ·) (L.epsG g j) (alg.flatG g j passive a) y := by
  let S : Set α := { z : α | a ≤ alg.opG g (updateArg passive j z) }
  cases hpol : L.epsG g j with
  | pos =>
    rw [alg.flatG_def_pos g j hpol, turnstilePol_pos]; refine ⟨fun h ↦ sInf_le h, fun h ↦ ?_⟩
    have hm := alg.opG_mono g j passive (a := sInf S) (b := y) (by simpa [hpol] using h)
    rw [alg.opG_sInf_pos g j hpol] at hm; exact (le_iInf₂ fun z (hz : z ∈ S) ↦ hz).trans hm
  | dual =>
    rw [alg.flatG_def_dual g j hpol, turnstilePol_dual]; refine ⟨fun h ↦ le_sSup h, fun h ↦ ?_⟩
    have hm := alg.opG_mono g j passive (a := sSup S) (b := y) (by simpa [hpol] using h)
    rw [alg.opG_sSup_dual g j hpol] at hm; exact (le_iInf₂ fun z (hz : z ∈ S) ↦ hz).trans hm

/-- Extremal universal bound for `sharpF` via `turnstilePol`. -/
theorem CompleteLEAlgebra.turnstilePol_sharpF_of_forall (f : F) (i : Fin (L.arityF f))
    (passive : Fin (L.arityF f) → α) (b c : α)
    (h : ∀ x : α, alg.opF f (updateArg passive i x) ≤ b → turnstilePol (· ≤ ·) (L.epsF f i) x c) :
    turnstilePol (· ≤ ·) (L.epsF f i) (alg.sharpF f i passive b) c := by
  cases hpol : L.epsF f i with
  | pos => rw [alg.sharpF_def_pos f i hpol]; exact sSup_le fun x hx ↦ by simpa [hpol] using h x hx
  | dual => rw [alg.sharpF_def_dual f i hpol]; exact le_sInf fun x hx ↦ by simpa [hpol] using h x hx

/-- Extremal universal bound for `flatG` via `turnstilePol`. -/
theorem CompleteLEAlgebra.turnstilePol_flatG_of_forall (g : G) (j : Fin (L.arityG g))
    (passive : Fin (L.arityG g) → α) (a c : α)
    (h : ∀ y : α, a ≤ alg.opG g (updateArg passive j y) → turnstilePol (· ≤ ·) (L.epsG g j) c y) :
    turnstilePol (· ≤ ·) (L.epsG g j) c (alg.flatG g j passive a) := by
  cases hpol : L.epsG g j with
  | pos => rw [alg.flatG_def_pos g j hpol]; exact le_sInf fun y hy ↦ by simpa [hpol] using h y hy
  | dual => rw [alg.flatG_def_dual g j hpol]; exact sSup_le fun y hy ↦ by simpa [hpol] using h y hy

private theorem sharpF_dual_iff {f : F} {j : Fin (L.arityF f)} (hj : L.epsF f j = .dual)
    (u : Fin (L.arityF f) → α) (c : α) :
    alg.sharpF f j u (u j) ≤ c ↔ alg.opF f (updateArg u j c) ≤ u j := by
  rw [alg.opF_le_iff_sharpF, hj]; rfl
private theorem flatG_pos_iff {g : G} {h₀ : Fin (L.arityG g)} (hp : L.epsG g h₀ = .pos)
    (u : Fin (L.arityG g) → α) (c : α) :
    alg.flatG g h₀ u (u h₀) ≤ c ↔ u h₀ ≤ alg.opG g (updateArg u h₀ c) := by
  rw [alg.le_opG_iff_flatG, hp]; rfl
private theorem sharpF_pos_iff {f : F} {i : Fin (L.arityF f)} (hi : L.epsF f i = .pos)
    (u : Fin (L.arityF f) → α) (c : α) :
    c ≤ alg.sharpF f i u (u i) ↔ alg.opF f (updateArg u i c) ≤ u i := by
  rw [alg.opF_le_iff_sharpF, hi]; rfl
private theorem flatG_dual_iff {g : G} {k₀ : Fin (L.arityG g)} (hk : L.epsG g k₀ = .dual)
    (u : Fin (L.arityG g) → α) (c : α) :
    c ≤ alg.flatG g k₀ u (u k₀) ↔ u k₀ ≤ alg.opG g (updateArg u k₀ c) := by
  rw [alg.le_opG_iff_flatG, hk]; rfl

private theorem sharpF_sSup_pos {f : F} {j : Fin (L.arityF f)} (hj : L.epsF f j = .dual)
    (k : Fin (L.arityF f)) (hpol : L.expanded.epsF (.sharp f j hj) k = .pos)
    (args : Fin (L.arityF f) → α) (S : Set α) :
    alg.sharpF f j (updateArg args k (sSup S)) (updateArg args k (sSup S) j) =
      ⨆ x ∈ S, alg.sharpF f j (updateArg args k x) (updateArg args k x j) := by
  have hkj : k ≠ j := by rintro rfl; simp at hpol
  have hfk : L.epsF f k = .pos := by simpa [hkj, hj] using hpol
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [sharpF_dual_iff alg hj, iSup₂_le_iff]; simp_rw [sharpF_dual_iff alg hj]
  rw [updateArg_ne _ _ _ _ hkj.symm, updateArg_comm _ hkj, alg.opF_sSup_pos f k hfk, iSup₂_le_iff]
  exact forall₂_congr fun _ _ ↦ by rw [updateArg_comm _ hkj.symm, updateArg_ne _ _ _ _ hkj.symm]

private theorem sharpF_sInf_dual {f : F} {j : Fin (L.arityF f)} (hj : L.epsF f j = .dual)
    (k : Fin (L.arityF f)) (hpol : L.expanded.epsF (.sharp f j hj) k = .dual)
    (args : Fin (L.arityF f) → α) (S : Set α) :
    alg.sharpF f j (updateArg args k (sInf S)) (updateArg args k (sInf S) j) =
      ⨆ x ∈ S, alg.sharpF f j (updateArg args k x) (updateArg args k x j) := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [sharpF_dual_iff alg hj, iSup₂_le_iff]; simp_rw [sharpF_dual_iff alg hj]
  by_cases hkj : k = j
  · subst hkj; simp only [updateArg_self, updateArg_idem, le_sInf_iff]
  · have hfk : L.epsF f k = .dual := by simpa [hkj, hj] using hpol
    rw [updateArg_ne _ _ _ _ (Ne.symm hkj), updateArg_comm _ hkj, alg.opF_sInf_dual f k hfk,
      iSup₂_le_iff]
    exact forall₂_congr fun _ _ ↦ by
      rw [updateArg_comm _ (Ne.symm hkj), updateArg_ne _ _ _ _ (Ne.symm hkj)]

private theorem flatG_sSup_pos {g : G} {h₀ : Fin (L.arityG g)} (hp : L.epsG g h₀ = .pos)
    (k : Fin (L.arityG g)) (hpol : L.expanded.epsF (.flat g h₀ hp) k = .pos)
    (args : Fin (L.arityG g) → α) (S : Set α) :
    alg.flatG g h₀ (updateArg args k (sSup S)) (updateArg args k (sSup S) h₀) =
      ⨆ x ∈ S, alg.flatG g h₀ (updateArg args k x) (updateArg args k x h₀) := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [flatG_pos_iff alg hp, iSup₂_le_iff]; simp_rw [flatG_pos_iff alg hp]
  by_cases hkh : k = h₀
  · subst hkh; simp only [updateArg_self, updateArg_idem, sSup_le_iff]
  · have hgk : L.epsG g k = .dual := by
      have := (L.expanded_epsF_flat_ne g h₀ k hp hkh).symm.trans hpol
      cases h : L.epsG g k <;> simp_all
    rw [updateArg_ne _ _ _ _ (Ne.symm hkh), updateArg_comm _ hkh, alg.opG_sSup_dual g k hgk,
      le_iInf₂_iff]
    exact forall₂_congr fun _ _ ↦ by
      rw [updateArg_comm _ (Ne.symm hkh), updateArg_ne _ _ _ _ (Ne.symm hkh)]

private theorem flatG_sInf_dual {g : G} {h₀ : Fin (L.arityG g)} (hp : L.epsG g h₀ = .pos)
    (k : Fin (L.arityG g)) (hpol : L.expanded.epsF (.flat g h₀ hp) k = .dual)
    (args : Fin (L.arityG g) → α) (S : Set α) :
    alg.flatG g h₀ (updateArg args k (sInf S)) (updateArg args k (sInf S) h₀) =
      ⨆ x ∈ S, alg.flatG g h₀ (updateArg args k x) (updateArg args k x h₀) := by
  have hkh : k ≠ h₀ := by rintro rfl; simp at hpol
  have hgk : L.epsG g k = .pos := by
    have := (L.expanded_epsF_flat_ne g h₀ k hp hkh).symm.trans hpol
    cases h : L.epsG g k <;> simp_all
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [flatG_pos_iff alg hp, iSup₂_le_iff]; simp_rw [flatG_pos_iff alg hp]
  rw [updateArg_ne _ _ _ _ hkh.symm, updateArg_comm _ hkh, alg.opG_sInf_pos g k hgk, le_iInf₂_iff]
  exact forall₂_congr fun _ _ ↦ by rw [updateArg_comm _ hkh.symm, updateArg_ne _ _ _ _ hkh.symm]

private theorem sharpF_sInf_pos {f : F} {i : Fin (L.arityF f)} (hi : L.epsF f i = .pos)
    (k : Fin (L.arityF f)) (hpol : L.expanded.epsG (.sharp f i hi) k = .pos)
    (args : Fin (L.arityF f) → α) (S : Set α) :
    alg.sharpF f i (updateArg args k (sInf S)) (updateArg args k (sInf S) i) =
      ⨅ x ∈ S, alg.sharpF f i (updateArg args k x) (updateArg args k x i) := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [sharpF_pos_iff alg hi, le_iInf₂_iff]; simp_rw [sharpF_pos_iff alg hi]
  by_cases hki : k = i
  · subst hki; simp only [updateArg_self, updateArg_idem, le_sInf_iff]
  · have hfk : L.epsF f k = .dual := by
      have := (L.expanded_epsG_sharp_ne f i k hi hki).symm.trans hpol
      cases h : L.epsF f k <;> simp_all
    rw [updateArg_ne _ _ _ _ (Ne.symm hki), updateArg_comm _ hki, alg.opF_sInf_dual f k hfk,
      iSup₂_le_iff]
    exact forall₂_congr fun _ _ ↦ by
      rw [updateArg_comm _ (Ne.symm hki), updateArg_ne _ _ _ _ (Ne.symm hki)]

private theorem sharpF_sSup_dual {f : F} {i : Fin (L.arityF f)} (hi : L.epsF f i = .pos)
    (k : Fin (L.arityF f)) (hpol : L.expanded.epsG (.sharp f i hi) k = .dual)
    (args : Fin (L.arityF f) → α) (S : Set α) :
    alg.sharpF f i (updateArg args k (sSup S)) (updateArg args k (sSup S) i) =
      ⨅ x ∈ S, alg.sharpF f i (updateArg args k x) (updateArg args k x i) := by
  have hki : k ≠ i := by rintro rfl; simp at hpol
  have hfk : L.epsF f k = .pos := by
    have := (L.expanded_epsG_sharp_ne f i k hi hki).symm.trans hpol
    cases h : L.epsF f k <;> simp_all
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [sharpF_pos_iff alg hi, le_iInf₂_iff]; simp_rw [sharpF_pos_iff alg hi]
  rw [updateArg_ne _ _ _ _ hki.symm, updateArg_comm _ hki, alg.opF_sSup_pos f k hfk, iSup₂_le_iff]
  exact forall₂_congr fun _ _ ↦ by rw [updateArg_comm _ hki.symm, updateArg_ne _ _ _ _ hki.symm]

private theorem flatG_sInf_pos {g : G} {k₀ : Fin (L.arityG g)} (hk : L.epsG g k₀ = .dual)
    (k : Fin (L.arityG g)) (hpol : L.expanded.epsG (.flat g k₀ hk) k = .pos)
    (args : Fin (L.arityG g) → α) (S : Set α) :
    alg.flatG g k₀ (updateArg args k (sInf S)) (updateArg args k (sInf S) k₀) =
      ⨅ x ∈ S, alg.flatG g k₀ (updateArg args k x) (updateArg args k x k₀) := by
  have hkk : k ≠ k₀ := by rintro rfl; simp at hpol
  have hgk : L.epsG g k = .pos := by simpa [hkk, hk] using hpol
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [flatG_dual_iff alg hk, le_iInf₂_iff]; simp_rw [flatG_dual_iff alg hk]
  rw [updateArg_ne _ _ _ _ hkk.symm, updateArg_comm _ hkk, alg.opG_sInf_pos g k hgk, le_iInf₂_iff]
  exact forall₂_congr fun _ _ ↦ by rw [updateArg_comm _ hkk.symm, updateArg_ne _ _ _ _ hkk.symm]

private theorem flatG_sSup_dual {g : G} {k₀ : Fin (L.arityG g)} (hk : L.epsG g k₀ = .dual)
    (k : Fin (L.arityG g)) (hpol : L.expanded.epsG (.flat g k₀ hk) k = .dual)
    (args : Fin (L.arityG g) → α) (S : Set α) :
    alg.flatG g k₀ (updateArg args k (sSup S)) (updateArg args k (sSup S) k₀) =
      ⨅ x ∈ S, alg.flatG g k₀ (updateArg args k x) (updateArg args k x k₀) := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [flatG_dual_iff alg hk, le_iInf₂_iff]; simp_rw [flatG_dual_iff alg hk]
  by_cases hkk : k = k₀
  · subst hkk; simp only [updateArg_self, updateArg_idem, sSup_le_iff]
  · have hgk : L.epsG g k = .dual := by simpa [hkk, hk] using hpol
    rw [updateArg_ne _ _ _ _ (Ne.symm hkk), updateArg_comm _ hkk, alg.opG_sSup_dual g k hgk,
      le_iInf₂_iff]
    exact forall₂_congr fun _ _ ↦ by
      rw [updateArg_comm _ (Ne.symm hkk), updateArg_ne _ _ _ _ (Ne.symm hkk)]

/-- Every complete $\mathcal{L}$-algebra canonically expands to a complete $\mathcal{L}^*$-algebra
on `L.expanded` by interpreting $f^\sharp_i$ and $g^\flat_j$ as `alg.sharpF` and `alg.flatG`. -/
@[expose] def CompleteLEAlgebra.toExpanded : CompleteLEAlgebra L.expanded α where
  opF fexp := match fexp with
    | .prim f => alg.opF f
    | .sharp f j _ => fun args ↦ alg.sharpF f j args (args j)
    | .flat g h₀ _ => fun args ↦ alg.flatG g h₀ args (args h₀)
  opG gexp := match gexp with
    | .prim g => alg.opG g
    | .sharp f i _ => fun args ↦ alg.sharpF f i args (args i)
    | .flat g k₀ _ => fun args ↦ alg.flatG g k₀ args (args k₀)
  opF_sSup_pos := by intro fexp; cases fexp with
    | prim f => exact alg.opF_sSup_pos f
    | sharp _ _ hj => exact sharpF_sSup_pos alg hj
    | flat _ _ hp => exact flatG_sSup_pos alg hp
  opF_sInf_dual := by intro fexp; cases fexp with
    | prim f => exact alg.opF_sInf_dual f
    | sharp _ _ hj => exact sharpF_sInf_dual alg hj
    | flat _ _ hp => exact flatG_sInf_dual alg hp
  opG_sInf_pos := by intro gexp; cases gexp with
    | prim g => exact alg.opG_sInf_pos g
    | sharp _ _ hi => exact sharpF_sInf_pos alg hi
    | flat _ _ hk => exact flatG_sInf_pos alg hk
  opG_sSup_dual := by intro gexp; cases gexp with
    | prim g => exact alg.opG_sSup_dual g
    | sharp _ _ hi => exact sharpF_sSup_dual alg hi
    | flat _ _ hk => exact flatG_sSup_dual alg hk

@[simp, grind =] theorem CompleteLEAlgebra.toExpanded_opF_prim (f : F)
    (args : Fin (L.expanded.arityF (.prim f)) → α) :
    alg.toExpanded.opF (.prim f) args = alg.opF f args := rfl
@[simp, grind =] theorem CompleteLEAlgebra.toExpanded_opF_sharp (f : F) (j : Fin (L.arityF f))
    (hj : L.epsF f j = .dual) (args : Fin (L.expanded.arityF (.sharp f j hj)) → α) :
    alg.toExpanded.opF (.sharp f j hj) args = alg.sharpF f j args (args j) := rfl
@[simp, grind =] theorem CompleteLEAlgebra.toExpanded_opF_flat (g : G) (h₀ : Fin (L.arityG g))
    (hp : L.epsG g h₀ = .pos) (args : Fin (L.expanded.arityF (.flat g h₀ hp)) → α) :
    alg.toExpanded.opF (.flat g h₀ hp) args = alg.flatG g h₀ args (args h₀) := rfl
@[simp, grind =] theorem CompleteLEAlgebra.toExpanded_opG_prim (g : G)
    (args : Fin (L.expanded.arityG (.prim g)) → α) :
    alg.toExpanded.opG (.prim g) args = alg.opG g args := rfl
@[simp, grind =] theorem CompleteLEAlgebra.toExpanded_opG_sharp (f : F) (i : Fin (L.arityF f))
    (hi : L.epsF f i = .pos) (args : Fin (L.expanded.arityG (.sharp f i hi)) → α) :
    alg.toExpanded.opG (.sharp f i hi) args = alg.sharpF f i args (args i) := rfl
@[simp, grind =] theorem CompleteLEAlgebra.toExpanded_opG_flat (g : G) (k₀ : Fin (L.arityG g))
    (hk : L.epsG g k₀ = .dual) (args : Fin (L.expanded.arityG (.flat g k₀ hk)) → α) :
    alg.toExpanded.opG (.flat g k₀ hk) args = alg.flatG g k₀ args (args k₀) := rfl

end CompleteLEAlgebraAPI

/-! ### Concrete complete $\mathcal{L}$-algebras -/

/-- Extremal complete $\mathcal{L}$-algebra on any complete lattice `β` interpreting every
$f \in \mathcal{F}$ constantly as $\bot$ and every $g \in \mathcal{G}$ constantly as $\top$. -/
@[expose] def botTopAlgebra {F G : Type*} (L : LESignature F G) (β : Type*) [CompleteLattice β] :
    CompleteLEAlgebra L β where
  opF _ _ := ⊥
  opG _ _ := ⊤
  opF_sSup_pos _ _ _ _ _ := by simp
  opF_sInf_dual _ _ _ _ _ := by simp
  opG_sInf_pos _ _ _ _ _ := by simp
  opG_sSup_dual _ _ _ _ _ := by simp

@[simp, grind =] theorem botTopAlgebra_opF {F G : Type*} (L : LESignature F G) (β : Type*)
    [CompleteLattice β] (f : F) (args : Fin (L.arityF f) → β) :
    (botTopAlgebra L β).opF f args = ⊥ := rfl
@[simp, grind =] theorem botTopAlgebra_opG {F G : Type*} (L : LESignature F G) (β : Type*)
    [CompleteLattice β] (g : G) (args : Fin (L.arityG g) → β) :
    (botTopAlgebra L β).opG g args = ⊤ := rfl
@[simp, grind =] theorem botTopAlgebra_sharpF {F G : Type*} (L : LESignature F G) (β : Type*)
    [CompleteLattice β] (f : F) (i : Fin (L.arityF f)) (passive : Fin (L.arityF f) → β) (b : β) :
    (botTopAlgebra L β).sharpF f i passive b = if L.epsF f i = .pos then ⊤ else ⊥ := by
  cases h : L.epsF f i <;> simp [CompleteLEAlgebra.sharpF, h]
@[simp, grind =] theorem botTopAlgebra_flatG {F G : Type*} (L : LESignature F G) (β : Type*)
    [CompleteLattice β] (g : G) (j : Fin (L.arityG g)) (passive : Fin (L.arityG g) → β) (a : β) :
    (botTopAlgebra L β).flatG g j passive a = if L.epsG g j = .pos then ⊥ else ⊤ := by
  cases h : L.epsG g j <;> simp [CompleteLEAlgebra.flatG, h]

/-- Concrete two-element complete $\mathcal{L}$-algebra on `Bool` interpreting every
$f \in \mathcal{F}$ constantly as `false` ($\bot$) and every $g \in \mathcal{G}$ constantly as
`true` ($\top$). -/
noncomputable abbrev boolConstAlgebra {F G : Type*} (L : LESignature F G) :
    CompleteLEAlgebra L Bool := botTopAlgebra L Bool

/-- Concrete powerset Kripke complex algebra on `Set W` for `binaryExampleSig` (where $f$ has
order-type $(1, \partial)$ and $g$ has order-type $(\partial, 1)$) induced by ternary relations
`Rf` and `Rg`. -/
@[expose] def kripkeBinaryAlgebra {W : Type*} (Rf Rg : W → W → W → Prop) :
    CompleteLEAlgebra binaryExampleSig (Set W) where
  opF _ args := { w | ∃ x ∈ args ⟨0, show 0 < 2 by decide⟩,
    ∃ y, y ∉ args ⟨1, show 1 < 2 by decide⟩ ∧ Rf w x y }
  opG _ args := { w | ∀ x ∈ args ⟨0, show 0 < 2 by decide⟩,
    ∀ y, Rg w x y → y ∈ args ⟨1, show 1 < 2 by decide⟩ }
  opF_sSup_pos := by
    rintro _ ⟨i, hi_lt⟩ hi args S; match i, hi_lt with
    | 0, _ =>
      ext w; simp only [updateArg_self, Set.sSup_eq_sUnion, Set.mem_sUnion,
        Set.mem_ofPred_eq, Set.iSup_eq_iUnion, Set.mem_iUnion]
      exact ⟨fun ⟨x, ⟨A, hA, hx⟩, y, hy, hr⟩ ↦ ⟨A, hA, x, hx, y, hy, hr⟩,
        fun ⟨A, hA, x, hx, y, hy, hr⟩ ↦ ⟨x, ⟨A, hA, hx⟩, y, hy, hr⟩⟩
    | 1, _ => nomatch hi
    | _ + 2, h => nomatch h
  opF_sInf_dual := by
    rintro _ ⟨i, hi_lt⟩ hi args S; match i, hi_lt with
    | 0, _ => nomatch hi
    | 1, _ =>
      ext w; simp only [updateArg_self, Set.sInf_eq_sInter, Set.mem_sInter, not_forall,
        Set.mem_ofPred_eq, Set.iSup_eq_iUnion, Set.mem_iUnion]
      exact ⟨fun ⟨x, hx, y, ⟨A, hA, hy⟩, hr⟩ ↦ ⟨A, hA, x, hx, y, hy, hr⟩,
        fun ⟨A, hA, x, hx, y, hy, hr⟩ ↦ ⟨x, hx, y, ⟨A, hA, hy⟩, hr⟩⟩
    | _ + 2, h => nomatch h
  opG_sInf_pos := by
    rintro _ ⟨j, hj_lt⟩ hj args S; match j, hj_lt with
    | 0, _ => nomatch hj
    | 1, _ =>
      ext w; simp only [updateArg_self, Set.sInf_eq_sInter, Set.mem_sInter,
        Set.mem_ofPred_eq, Set.iInf_eq_iInter, Set.mem_iInter]
      exact ⟨fun h A hA x hx y hr ↦ h x hx y hr A hA, fun h x hx y hr A hA ↦ h A hA x hx y hr⟩
    | _ + 2, h => nomatch h
  opG_sSup_dual := by
    rintro _ ⟨j, hj_lt⟩ hj args S; match j, hj_lt with
    | 0, _ =>
      ext w; simp only [updateArg_self, Set.sSup_eq_sUnion, Set.mem_sUnion,
        Set.mem_ofPred_eq, Set.iInf_eq_iInter, Set.mem_iInter]
      exact ⟨fun h A hA x hx y hr ↦ h x ⟨A, hA, hx⟩ y hr,
        fun h x ⟨A, hA, hx⟩ y hr ↦ h A hA x hx y hr⟩
    | 1, _ => nomatch hj
    | _ + 2, h => nomatch h

/-- Non-triviality witness for `kripkeBinaryAlgebra` on `Set Bool`: `opF` is neither constantly
$\emptyset$ nor constantly `Set.univ`. -/
theorem kripkeBinaryAlgebra_nontrivial :
    let alg := kripkeBinaryAlgebra (W := Bool)
      (fun w x y ↦ w = (x && !y)) (fun w x y ↦ (w && x) ≤ y)
    alg.opF () (fun _ ↦ {true}) = {true} ∧ alg.opF () (fun _ ↦ ∅) = ∅ := by
  refine ⟨?_, ?_⟩ <;> ext w <;> cases w <;> simp [kripkeBinaryAlgebra]

/-! ### Formula, structure, and sequent evaluation and soundness -/

/-- Homomorphic extension of a variable assignment `v : AtProp → α` to $\mathcal{L}_{\mathrm{LE}}$
formulas in a complete $\mathcal{L}$-algebra `alg`. -/
@[expose] def CompleteLEAlgebra.evalFormula {F G AtProp : Type*} {L : LESignature F G} {α : Type*}
    [CompleteLattice α] (alg : CompleteLEAlgebra L α) (v : AtProp → α) : Formula L AtProp → α
  | .var p => v p
  | .bot => ⊥
  | .top => ⊤
  | .inf φ ψ => alg.evalFormula v φ ⊓ alg.evalFormula v ψ
  | .sup φ ψ => alg.evalFormula v φ ⊔ alg.evalFormula v ψ
  | .opF f args => alg.opF f (fun k ↦ alg.evalFormula v (args k))
  | .opG g args => alg.opG g (fun k ↦ alg.evalFormula v (args k))

/-- Algebraic interpretation of display structures in a complete $\mathcal{L}$-algebra `alg`. -/
@[expose] def CompleteLEAlgebra.evalStruct {F G AtProp : Type*} {L : LESignature F G} {α : Type*}
    [CompleteLattice α] (alg : CompleteLEAlgebra L α) (v : AtProp → α) :
    ∀ {s : Side}, Struct L AtProp s → α
  | _, .fml _ φ => alg.evalFormula v φ
  | _, .unit .prec => ⊤
  | _, .unit .succ => ⊥
  | _, .hatF f args => alg.opF f (fun k ↦ alg.evalStruct v (args k))
  | _, .checkG g args => alg.opG g (fun k ↦ alg.evalStruct v (args k))
  | _, .sharpF f i passive active =>
    alg.sharpF f i (fun k ↦ if hk : k = i then ⊥ else alg.evalStruct v (passive k hk))
      (alg.evalStruct v active)
  | _, .flatG g j passive active =>
    alg.flatG g j (fun k ↦ if hk : k = j then ⊥ else alg.evalStruct v (passive k hk))
      (alg.evalStruct v active)

/-- Satisfaction of a sequent $\Pi \vdash \Sigma$ in `alg` under assignment `v`. -/
@[expose] def Sequent.ValidIn {F G AtProp : Type*} {L : LESignature F G} {α : Type*}
    [CompleteLattice α] (alg : CompleteLEAlgebra L α) (v : AtProp → α)
    (S : Sequent L AtProp) : Prop :=
  alg.evalStruct v S.lhs ≤ alg.evalStruct v S.rhs

/-- Algebraic validity of a sequent $\Pi \vdash \Sigma$ across all complete $\mathcal{L}$-algebras
(in the canonical universe `max u v w` generated by the signature and atomic propositions). -/
@[expose] def Sequent.Valid {F : Type u} {G : Type v} {AtProp : Type w} (L : LESignature F G)
    (S : Sequent L AtProp) : Prop :=
  ∀ (α : Type (max u v w)) [CompleteLattice α] (alg : CompleteLEAlgebra L α) (v : AtProp → α),
    Sequent.ValidIn alg v S

section EvalAndSoundnessAPI
variable {F G AtProp : Type*} {L : LESignature F G} {α : Type*} [CompleteLattice α]
  (alg : CompleteLEAlgebra L α) (v : AtProp → α)

@[simp, grind =] theorem CompleteLEAlgebra.evalFormula_var (p : AtProp) :
    alg.evalFormula v (.var p) = v p := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalFormula_bot : alg.evalFormula v .bot = ⊥ := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalFormula_top : alg.evalFormula v .top = ⊤ := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalFormula_inf (φ ψ : Formula L AtProp) :
    alg.evalFormula v (.inf φ ψ) = alg.evalFormula v φ ⊓ alg.evalFormula v ψ := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalFormula_sup (φ ψ : Formula L AtProp) :
    alg.evalFormula v (.sup φ ψ) = alg.evalFormula v φ ⊔ alg.evalFormula v ψ := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalFormula_opF (f : F)
    (args : Fin (L.arityF f) → Formula L AtProp) :
    alg.evalFormula v (.opF f args) = alg.opF f (fun k ↦ alg.evalFormula v (args k)) := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalFormula_opG (g : G)
    (args : Fin (L.arityG g) → Formula L AtProp) :
    alg.evalFormula v (.opG g args) = alg.opG g (fun k ↦ alg.evalFormula v (args k)) := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalStruct_fml (s : Side) (φ : Formula L AtProp) :
    alg.evalStruct v (.fml s φ) = alg.evalFormula v φ := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalStruct_unit_prec :
    alg.evalStruct v (.unit .prec : PrecStruct L AtProp) = ⊤ := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalStruct_unit_succ :
    alg.evalStruct v (.unit .succ : SuccStruct L AtProp) = ⊥ := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalStruct_hatF (f : F)
    (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec)) :
    alg.evalStruct v (.hatF f args) = alg.opF f (fun k ↦ alg.evalStruct v (args k)) := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalStruct_checkG (g : G)
    (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ)) :
    alg.evalStruct v (.checkG g args) = alg.opG g (fun k ↦ alg.evalStruct v (args k)) := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalStruct_sharpF (f : F) (i : Fin (L.arityF f))
    (passive : (k : Fin (L.arityF f)) → k ≠ i → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (active : SuccStruct L AtProp) :
    alg.evalStruct v (.sharpF f i passive active) =
      alg.sharpF f i (fun k ↦ if hk : k = i then ⊥ else alg.evalStruct v (passive k hk))
        (alg.evalStruct v active) := rfl
@[simp, grind =] theorem CompleteLEAlgebra.evalStruct_flatG (g : G) (j : Fin (L.arityG g))
    (passive : (k : Fin (L.arityG g)) → k ≠ j → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (active : PrecStruct L AtProp) :
    alg.evalStruct v (.flatG g j passive active) =
      alg.flatG g j (fun k ↦ if hk : k = j then ⊥ else alg.evalStruct v (passive k hk))
        (alg.evalStruct v active) := rfl

theorem Sequent.validIn_def (S : Sequent L AtProp) :
    Sequent.ValidIn alg v S ↔ alg.evalStruct v S.lhs ≤ alg.evalStruct v S.rhs := by
  cases S; rfl
@[simp, grind =] theorem Sequent.validIn_mk (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    Sequent.ValidIn alg v ⟨X, Y⟩ ↔ alg.evalStruct v X ≤ alg.evalStruct v Y := Iff.rfl
@[simp, grind =] theorem Sequent.validIn_ofPol (e : Polarity)
    (u : Struct L AtProp (Side.act e .prec)) (w : Struct L AtProp (Side.act e .succ)) :
    Sequent.ValidIn alg v (Sequent.ofPol e u w) ↔
      turnstilePol (· ≤ ·) e (alg.evalStruct v u) (alg.evalStruct v w) := by cases e <;> rfl

/-- Evaluation of substituted formulas equals evaluation under the substituted valuation. -/
theorem CompleteLEAlgebra.evalFormula_subst (σ : AtProp → Formula L AtProp)
    (φ : Formula L AtProp) : alg.evalFormula v (Formula.subst σ φ) =
      alg.evalFormula (fun p ↦ alg.evalFormula v (σ p)) φ := by
  induction φ with
  | var _ | bot | top => rfl
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | opF _ _ ih | opG _ _ ih => simp [ih]

/-- Evaluation of embedded basic formulas in `alg.toExpanded` agrees with `alg.evalFormula`. -/
@[simp, grind =] theorem CompleteLEAlgebra.evalFormula_toExpanded (φ : Formula L AtProp) :
    alg.toExpanded.evalFormula v φ.toExpanded = alg.evalFormula v φ := by
  induction φ with
  | var _ | bot | top => rfl
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | opF f args ih =>
    change alg.opF f (fun k ↦ alg.toExpanded.evalFormula v (args k).toExpanded) = _; simp [ih]
  | opG g args ih =>
    change alg.opG g (fun k ↦ alg.toExpanded.evalFormula v (args k).toExpanded) = _; simp [ih]

/-- Bidirectional soundness of single-step display postulates in `alg`. -/
theorem DisplayStep.validIn_iff {S₁ S₂ : Sequent L AtProp} (h : DisplayStep S₁ S₂) :
    Sequent.ValidIn alg v S₁ ↔ Sequent.ValidIn alg v S₂ := by
  cases h with
  | hatFToSharpF f i args Y =>
    simp only [Sequent.validIn_mk, CompleteLEAlgebra.evalStruct_hatF, Sequent.validIn_ofPol,
      CompleteLEAlgebra.evalStruct_sharpF]
    rw [alg.sharpF_congr f i (p₂ := fun k ↦ alg.evalStruct v (args k)) (fun k hk ↦ by simp [hk]),
      ← alg.opF_le_iff_sharpF, updateArg_eq_self]
  | sharpFToHatF f i passive X Y =>
    have hp : (fun k ↦ alg.evalStruct v (plugF i passive X k)) =
        updateArg (fun k ↦ if hk : k = i then ⊥ else alg.evalStruct v (passive k hk)) i
          (alg.evalStruct v X) := by
      funext k; by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    simp only [Sequent.validIn_ofPol, CompleteLEAlgebra.evalStruct_sharpF, Sequent.validIn_mk,
      CompleteLEAlgebra.evalStruct_hatF, hp, alg.opF_le_iff_sharpF]
  | checkGToFlatG g j X args =>
    simp only [Sequent.validIn_mk, CompleteLEAlgebra.evalStruct_checkG, Sequent.validIn_ofPol,
      CompleteLEAlgebra.evalStruct_flatG]
    rw [alg.flatG_congr g j (p₂ := fun k ↦ alg.evalStruct v (args k)) (fun k hk ↦ by simp [hk]),
      ← alg.le_opG_iff_flatG, updateArg_eq_self]
  | flatGToCheckG g j X passive Y =>
    have hp : (fun k ↦ alg.evalStruct v (plugG j passive Y k)) =
        updateArg (fun k ↦ if hk : k = j then ⊥ else alg.evalStruct v (passive k hk)) j
          (alg.evalStruct v Y) := by
      funext k; by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    simp only [Sequent.validIn_ofPol, CompleteLEAlgebra.evalStruct_flatG, Sequent.validIn_mk,
      CompleteLEAlgebra.evalStruct_checkG, hp, alg.le_opG_iff_flatG]

/-- Display-equivalent sequents have identical algebraic satisfaction in every complete
$\mathcal{L}$-algebra. -/
theorem DisplayEquiv.validIn_iff {S₁ S₂ : Sequent L AtProp} (h : DisplayEquiv S₁ S₂) :
    Sequent.ValidIn alg v S₁ ↔ Sequent.ValidIn alg v S₂ := by
  induction h with
  | rel _ _ hs => exact hs.validIn_iff alg v
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Soundness of the full proper display calculus $\mathrm{D.LE}$ in any complete
$\mathcal{L}$-algebra (across arbitrary universes). -/
theorem DLEDeriv.validIn {S : Sequent L AtProp} (h : DLEDeriv L S) : Sequent.ValidIn alg v S := by
  induction h with
  | idVar _ | topR | botL => exact le_rfl
  | cut _ _ ih₁ ih₂ => exact le_trans ih₁ ih₂
  | display hs _ ih => exact (hs.validIn_iff alg v).mp ih
  | topW _ _ ih => exact le_top.trans ih
  | botW _ _ ih => exact ih.trans bot_le
  | topL _ ih | botR _ ih | opFL _ _ _ ih | opGR _ _ _ ih => exact ih
  | infL1 _ _ ih => exact inf_le_left.trans ih
  | infL2 _ _ ih => exact inf_le_right.trans ih
  | infR _ _ ih₁ ih₂ => exact le_inf ih₁ ih₂
  | supL _ _ ih₁ ih₂ => exact sup_le ih₁ ih₂
  | supR1 _ _ ih => exact ih.trans le_sup_left
  | supR2 _ _ ih => exact ih.trans le_sup_right
  | opGL g _ _ _ ih => exact alg.opG_mono_all g fun k ↦ by simpa using ih k
  | opFR f _ _ _ ih => exact alg.opF_mono_all f fun k ↦ by simpa using ih k

/-- Soundness of cut-free $\underline{\mathrm{D.LE}}$ in any complete $\mathcal{L}$-algebra. -/
theorem DLECutFreeDeriv.validIn {S : Sequent L AtProp} (h : DLECutFreeDeriv L S) :
    Sequent.ValidIn alg v S := h.toDLEDeriv.validIn alg v
/-- Soundness of $\mathbf{L}_{\mathrm{LE}}$ in any complete $\mathcal{L}$-algebra. -/
theorem BasicLEDeriv.validIn {φ ψ : Formula L AtProp} (h : BasicLEDeriv L φ ψ) :
    alg.evalFormula v φ ≤ alg.evalFormula v ψ := h.toDLEDeriv.validIn alg v

private theorem eval_primF_upd (f : F) (args : Fin (L.arityF f) → Formula L.expanded AtProp)
    (i : Fin (L.arityF f)) (χ : Formula L.expanded AtProp) :
    alg.toExpanded.evalFormula v (.opF (.prim f) (updateArg args i χ)) =
      alg.opF f (updateArg (fun k ↦ alg.toExpanded.evalFormula v (args k)) i
        (alg.toExpanded.evalFormula v χ)) := by
  change alg.opF f (fun k ↦ alg.toExpanded.evalFormula v (updateArg args i χ k)) = _
  congr 1; funext k; by_cases hk : k = i
  · subst hk; simp
  · simp [hk]
private theorem eval_primG_upd (g : G) (args : Fin (L.arityG g) → Formula L.expanded AtProp)
    (j : Fin (L.arityG g)) (χ : Formula L.expanded AtProp) :
    alg.toExpanded.evalFormula v (.opG (.prim g) (updateArg args j χ)) =
      alg.opG g (updateArg (fun k ↦ alg.toExpanded.evalFormula v (args k)) j
        (alg.toExpanded.evalFormula v χ)) := by
  change alg.opG g (fun k ↦ alg.toExpanded.evalFormula v (updateArg args j χ k)) = _
  congr 1; funext k; by_cases hk : k = j
  · subst hk; simp
  · simp [hk]
private theorem eval_sharpG_upd (f : F) (i : Fin (L.arityF f)) (hi : L.epsF f i = .pos)
    (args : Fin (L.arityF f) → Formula L.expanded AtProp) (ψ : Formula L.expanded AtProp) :
    alg.toExpanded.evalFormula v (.opG (.sharp f i hi) (updateArg args i ψ)) =
      alg.sharpF f i (fun k ↦ alg.toExpanded.evalFormula v (args k))
        (alg.toExpanded.evalFormula v ψ) := by
  change alg.sharpF f i (fun k ↦ alg.toExpanded.evalFormula v (updateArg args i ψ k))
    (alg.toExpanded.evalFormula v (updateArg args i ψ i)) = _
  rw [updateArg_self]; exact alg.sharpF_congr f i (fun k hk ↦ by simp [hk]) _
private theorem eval_sharpF_upd (f : F) (j : Fin (L.arityF f)) (hj : L.epsF f j = .dual)
    (args : Fin (L.arityF f) → Formula L.expanded AtProp) (ψ : Formula L.expanded AtProp) :
    alg.toExpanded.evalFormula v (.opF (.sharp f j hj) (updateArg args j ψ)) =
      alg.sharpF f j (fun k ↦ alg.toExpanded.evalFormula v (args k))
        (alg.toExpanded.evalFormula v ψ) := by
  change alg.sharpF f j (fun k ↦ alg.toExpanded.evalFormula v (updateArg args j ψ k))
    (alg.toExpanded.evalFormula v (updateArg args j ψ j)) = _
  rw [updateArg_self]; exact alg.sharpF_congr f j (fun k hk ↦ by simp [hk]) _
private theorem eval_flatF_upd (g : G) (h₀ : Fin (L.arityG g)) (hp : L.epsG g h₀ = .pos)
    (args : Fin (L.arityG g) → Formula L.expanded AtProp) (φ : Formula L.expanded AtProp) :
    alg.toExpanded.evalFormula v (.opF (.flat g h₀ hp) (updateArg args h₀ φ)) =
      alg.flatG g h₀ (fun k ↦ alg.toExpanded.evalFormula v (args k))
        (alg.toExpanded.evalFormula v φ) := by
  change alg.flatG g h₀ (fun k ↦ alg.toExpanded.evalFormula v (updateArg args h₀ φ k))
    (alg.toExpanded.evalFormula v (updateArg args h₀ φ h₀)) = _
  rw [updateArg_self]; exact alg.flatG_congr g h₀ (fun k hk ↦ by simp [hk]) _
private theorem eval_flatG_upd (g : G) (k₀ : Fin (L.arityG g)) (hk : L.epsG g k₀ = .dual)
    (args : Fin (L.arityG g) → Formula L.expanded AtProp) (φ : Formula L.expanded AtProp) :
    alg.toExpanded.evalFormula v (.opG (.flat g k₀ hk) (updateArg args k₀ φ)) =
      alg.flatG g k₀ (fun k ↦ alg.toExpanded.evalFormula v (args k))
        (alg.toExpanded.evalFormula v φ) := by
  change alg.flatG g k₀ (fun k ↦ alg.toExpanded.evalFormula v (updateArg args k₀ φ k))
    (alg.toExpanded.evalFormula v (updateArg args k₀ φ k₀)) = _
  rw [updateArg_self]; exact alg.flatG_congr g k₀ (fun k hk ↦ by simp [hk]) _

/-- Soundness of the fully residuated logic $\mathbf{L}_{\mathrm{LE}}^*$ in the canonical
expansion `alg.toExpanded` of any complete $\mathcal{L}$-algebra `alg`. -/
theorem ResiduatedLEDeriv.validIn {φ ψ : Formula L.expanded AtProp}
    (h : ResiduatedLEDeriv L φ ψ) :
    alg.toExpanded.evalFormula v φ ≤ alg.toExpanded.evalFormula v ψ := by
  have evalUpd : ∀ {n : ℕ} (w : AtProp → α) (args : Fin n → Formula L.expanded AtProp)
      (i : Fin n) (χ : Formula L.expanded AtProp),
      (fun k ↦ alg.toExpanded.evalFormula w (updateArg args i χ k)) =
        updateArg (fun k ↦ alg.toExpanded.evalFormula w (args k)) i
          (alg.toExpanded.evalFormula w χ) := by
    intro n w args i χ; funext k; by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  induction h generalizing v with
  | botL _ => exact bot_le
  | refl _ => exact le_rfl
  | topR _ => exact le_top
  | supR1 _ _ => exact le_sup_left
  | supR2 _ _ => exact le_sup_right
  | infL1 _ _ => exact inf_le_left
  | infL2 _ _ => exact inf_le_right
  | opFDistr f i _ _ _ =>
    simp only [CompleteLEAlgebra.evalFormula_opF, CompleteLEAlgebra.evalFormula_sup, evalUpd]
    cases hpol : L.expanded.epsF f i with
    | pos => exact (alg.toExpanded.opF_sup_pos f i hpol _ _ _).le
    | dual => exact (alg.toExpanded.opF_inf_dual f i hpol _ _ _).le
  | opFBot f i _ =>
    simp only [CompleteLEAlgebra.evalFormula_opF, CompleteLEAlgebra.evalFormula_bot, evalUpd]
    cases hpol : L.expanded.epsF f i with
    | pos => exact (alg.toExpanded.opF_bot_pos f i hpol _).le
    | dual => exact (alg.toExpanded.opF_top_dual f i hpol _).le
  | opGDistr g j _ _ _ =>
    simp only [CompleteLEAlgebra.evalFormula_opG, CompleteLEAlgebra.evalFormula_inf, evalUpd]
    cases hpol : L.expanded.epsG g j with
    | pos => exact (alg.toExpanded.opG_inf_pos g j hpol _ _ _).ge
    | dual => exact (alg.toExpanded.opG_sup_dual g j hpol _ _ _).ge
  | opGTop g j _ =>
    simp only [CompleteLEAlgebra.evalFormula_opG, CompleteLEAlgebra.evalFormula_top, evalUpd]
    cases hpol : L.expanded.epsG g j with
    | pos => exact (alg.toExpanded.opG_top_pos g j hpol _).ge
    | dual => exact (alg.toExpanded.opG_bot_dual g j hpol _).ge
  | trans _ _ ih₁ ih₂ => exact le_trans (ih₁ v) (ih₂ v)
  | subst σ _ ih =>
    rw [alg.toExpanded.evalFormula_subst, alg.toExpanded.evalFormula_subst]
    exact ih (fun p ↦ alg.toExpanded.evalFormula v (σ p))
  | infR _ _ ih₁ ih₂ => exact le_inf (ih₁ v) (ih₂ v)
  | supL _ _ ih₁ ih₂ => exact sup_le (ih₁ v) (ih₂ v)
  | monoF f i _ _ ih =>
    have h := ih v; simp only [CompleteLEAlgebra.evalFormula_opF, evalUpd]
    exact alg.toExpanded.opF_mono f i _ (by cases hpol : L.expanded.epsF f i <;> simp_all)
  | monoG g j _ _ ih =>
    have h := ih v; simp only [CompleteLEAlgebra.evalFormula_opG, evalUpd]
    exact alg.toExpanded.opG_mono g j _ (by cases hpol : L.expanded.epsG g j <;> simp_all)
  | resFPosMp f i hi _ _ ih =>
    have h := ih v; rw [eval_primF_upd] at h; rw [eval_sharpG_upd]
    simpa [hi] using (alg.opF_le_iff_sharpF f i _ _ _).mp h
  | resFPosMpr f i hi _ _ ih =>
    have h := ih v; rw [eval_sharpG_upd] at h; rw [eval_primF_upd]
    exact (alg.opF_le_iff_sharpF f i _ _ _).mpr (by simpa [hi] using h)
  | resFDualMp f j hj _ _ ih =>
    have h := ih v; rw [eval_primF_upd] at h; rw [eval_sharpF_upd]
    simpa [hj] using (alg.opF_le_iff_sharpF f j _ _ _).mp h
  | resFDualMpr f j hj _ _ ih =>
    have h := ih v; rw [eval_sharpF_upd] at h; rw [eval_primF_upd]
    exact (alg.opF_le_iff_sharpF f j _ _ _).mpr (by simpa [hj] using h)
  | resGPosMp g h₀ hp _ _ ih =>
    have h := ih v; rw [eval_primG_upd] at h; rw [eval_flatF_upd]
    simpa [hp] using (alg.le_opG_iff_flatG g h₀ _ _ _).mp h
  | resGPosMpr g h₀ hp _ _ ih =>
    have h := ih v; rw [eval_flatF_upd] at h; rw [eval_primG_upd]
    exact (alg.le_opG_iff_flatG g h₀ _ _ _).mpr (by simpa [hp] using h)
  | resGDualMp g k₀ hk _ _ ih =>
    have h := ih v; rw [eval_primG_upd] at h; rw [eval_flatG_upd]
    simpa [hk] using (alg.le_opG_iff_flatG g k₀ _ _ _).mp h
  | resGDualMpr g k₀ hk _ _ ih =>
    have h := ih v; rw [eval_flatG_upd] at h; rw [eval_primG_upd]
    exact (alg.le_opG_iff_flatG g k₀ _ _ _).mpr (by simpa [hk] using h)

end EvalAndSoundnessAPI

private theorem botTopAlgebra_ulift_evalFormula.{u₁, u₂} {F G AtProp : Type*}
    {L : LESignature F G} {α : Type u₁} [CompleteLattice α] (v : AtProp → α)
    (φ : Formula L AtProp) :
    (botTopAlgebra L (ULift.{u₂, u₁} α)).evalFormula (fun p ↦ ULift.up (v p)) φ =
      ULift.up ((botTopAlgebra L α).evalFormula v φ) := by
  induction φ with
  | var _ => rfl
  | bot | top | opF _ _ _ | opG _ _ _ => apply ULift.down_injective; simp
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => apply ULift.down_injective; simp [ih₁, ih₂]

private theorem botTopAlgebra_ulift_evalStruct.{u₁, u₂} {F G AtProp : Type*}
    {L : LESignature F G} {α : Type u₁} [CompleteLattice α] (v : AtProp → α) {s : Side}
    (X : Struct L AtProp s) :
    (botTopAlgebra L (ULift.{u₂, u₁} α)).evalStruct (fun p ↦ ULift.up (v p)) X =
      ULift.up ((botTopAlgebra L α).evalStruct v X) := by
  cases X with
  | fml _ φ => exact botTopAlgebra_ulift_evalFormula v φ
  | unit s => cases s <;> (apply ULift.down_injective; simp)
  | hatF _ _ | checkG _ _ => apply ULift.down_injective; simp
  | sharpF f i _ _ =>
    simp only [CompleteLEAlgebra.evalStruct_sharpF, botTopAlgebra_sharpF]
    split_ifs <;> rfl
  | flatG g j _ _ =>
    simp only [CompleteLEAlgebra.evalStruct_flatG, botTopAlgebra_flatG]
    split_ifs <;> rfl

/-- Soundness of $\mathrm{D.LE}$ with respect to `Sequent.Valid`. -/
theorem DLEDeriv.valid {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}
    {S : Sequent L AtProp} (h : DLEDeriv L S) : Sequent.Valid L S := fun _ _ alg v ↦ h.validIn alg v
/-- Soundness of cut-free $\underline{\mathrm{D.LE}}$ with respect to `Sequent.Valid`. -/
theorem DLECutFreeDeriv.valid {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}
    {S : Sequent L AtProp} (h : DLECutFreeDeriv L S) : Sequent.Valid L S := h.toDLEDeriv.valid
/-- Soundness of $\mathbf{L}_{\mathrm{LE}}$ with respect to `Sequent.Valid`. -/
theorem BasicLEDeriv.valid {F : Type u} {G : Type v} {AtProp : Type w} {L : LESignature F G}
    {φ ψ : Formula L AtProp} (h : BasicLEDeriv L φ ψ) :
    Sequent.Valid L ⟨.fml .prec φ, .fml .succ ψ⟩ := h.toDLEDeriv.valid

/-- Refutation criterion via `boolConstAlgebra`: if `S` fails in `boolConstAlgebra L` under some
Boolean valuation `v`, then `S` is not algebraically valid. -/
theorem Sequent.not_valid_of_bool {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {S : Sequent L AtProp} (v : AtProp → Bool)
    (h : ¬ Sequent.ValidIn (boolConstAlgebra L) v S) : ¬ Sequent.Valid L S := by
  intro hval; apply h
  have hl := hval (ULift.{max u v w, 0} Bool) (botTopAlgebra L _) (fun p ↦ ULift.up (v p))
  rw [Sequent.validIn_def, botTopAlgebra_ulift_evalStruct.{0, max u v w} v S.lhs,
    botTopAlgebra_ulift_evalStruct.{0, max u v w} v S.rhs] at hl
  exact hl

end Papers.arxiv_2605_24717
