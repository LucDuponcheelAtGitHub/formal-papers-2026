module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.Cores

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic

/-!
# Figure 1 and Appendix C: Arithmetic Certificate for the 300-Point Patch

Formalizes and kernel-verifies the explicit 300-point arithmetic patch for $d = r = q = 2$ and
$R = \sqrt{2}$ from Figure 1 (`\label{fig:markings}`, lines 473–640) and Appendix C
(`\label{app:checks}`, lines 5187–5284, together with `anc/verify_markings.py` and
`anc/verification_output.txt`) of Francesco Cellarosi, *Density of large holes among power-free
lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- **Patch geometry & CRT construction**: `vec2`, `patchA`, `patchB`, `patchM`, `patchBase`,
  `patchTranslate`, `patchCoordGcd`, `patchDomain`, `targetLeft`, `targetRight`, `targetCorridor`,
  `targetTail`, `targetT`, `patchPrimes`, `patchM_eq_prod`, `patchAB_crt`, `patchAB_crt_unique`.
- **300-point classification & gcd distribution**: `patchNonRFree`, `card_patchDomain`,
  `card_patchNonRFree`, `card_patchRFree`, `mem_nonRFreeSet_iff_mem_patchNonRFree`,
  `patch_nonRFree_eq`, `patch_rFree_gcd_counts`.
- **The 58-point connected component $H$**: `componentH0`, `card_componentH0`,
  `patchComponentH`, `patchComponentH_verts`, `patchComponentH_finite`,
  `patchComponentH_ncard`.
- **$\sqrt{2}$-window, 16-point core, two deep components, edge counts, and representatives**:
  `mem_windowFinset_two_two_sqrt_two`, `coreLeft0`, `coreRight0`, `coreH0`,
  `coreSet_patchComponentH`, `deepSet_inter_patch_eq_coreSet`, `patchDeepLeft`, `patchDeepRight`,
  `patchDeepLeft_verts`, `patchDeepRight_verts`, `patchDeepLeft_ne_patchDeepRight`,
  `card_edges_coreLeft0`, `card_edges_coreRight0`, `repSet_inter_patchComponentH`,
  `deepRepSet_inter_patchComponentH`, `repSet_ssubset_deepRepSet_sqrt_two`,
  `deepRepSet_ssubset_deepSet_sqrt_two`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:figure-target-pattern-step-1}`–`\label{eq:figure-target-pattern}`:
  `targetLeft`, `targetRight`, `targetCorridor`, `targetTail`, `targetT`, `card_targetT`.
- `\label{eq:figure-crt}`: `patchPrimes`, `patchM`, `patchA`, `patchB`, `patchM_eq_prod`,
  `patchAB_crt`, `patchAB_crt_unique`.
- `\label{eq:figure-invisible-patch}` & gcd table (L5219–5234): `patchDomain`, `patchNonRFree`,
  `mem_nonRFreeSet_iff_mem_patchNonRFree`, `patch_nonRFree_eq`, `patch_rFree_gcd_counts`.
- `\label{eq:figure-component}`: `componentH0`, `patchComponentH`, `patchComponentH_verts`,
  `patchComponentH_ncard`.
- `\label{eq:figure-core}`–`\label{eq:figure-deep-patch}` & Figure 1:
  `mem_windowFinset_two_two_sqrt_two`, `coreSet_patchComponentH`, `patchDeepLeft_verts`,
  `patchDeepRight_verts`, `card_edges_coreLeft0`, `card_edges_coreRight0`,
  `repSet_inter_patchComponentH`, `deepRepSet_inter_patchComponentH`,
  `deepSet_inter_patch_eq_coreSet`, `repSet_ssubset_deepRepSet_sqrt_two`,
  `deepRepSet_ssubset_deepSet_sqrt_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Finset
open scoped Function

/-! ### Coordinate embedding and exact 232-digit CRT parameters -/

section PatchSetup

/-- Embed a planar integer pair $(x, y) \in \mathbb{Z} \times \mathbb{Z}$ into
$\mathbb{Z}^2 = \mathrm{Fin}\,2 \to \mathbb{Z}$. -/
def vec2 (x y : ℤ) : Fin 2 → ℤ := fun i ↦ if i.1 = 0 then x else y

theorem vec2_def (x y : ℤ) : vec2 x y = fun i ↦ if i.1 = 0 then x else y := by rfl

@[simp, grind =]
theorem vec2_zero (x y : ℤ) : vec2 x y 0 = x := by simp [vec2_def]

@[simp, grind =]
theorem vec2_one (x y : ℤ) : vec2 x y 1 = y := by simp [vec2_def]

theorem vec2_injective : Function.Injective (fun v : ℤ × ℤ ↦ vec2 v.1 v.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp only [vec2_zero, vec2_one] at h0 h1
  exact Prod.ext h0 h1

theorem vec2_add (x₁ y₁ x₂ y₂ : ℤ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp

theorem eq_vec2 (z : Fin 2 → ℤ) : z = vec2 (z 0) (z 1) := by
  ext i; fin_cases i <;> simp

theorem toLex_vec2_le_iff (x₁ y₁ x₂ y₂ : ℤ) :
    toLex (vec2 x₁ y₁) ≤ toLex (vec2 x₂ y₂) ↔ x₁ < x₂ ∨ (x₁ = x₂ ∧ y₁ ≤ y₂) := by
  rw [le_iff_eq_or_lt]
  constructor
  · rintro (heq | ⟨i, hlt, hgt⟩)
    · have heq' := toLex.injective heq
      have h0 := congrFun heq' 0; have h1 := congrFun heq' 1
      simp only [vec2_zero, vec2_one] at h0 h1
      exact Or.inr ⟨h0, h1.le⟩
    · fin_cases i
      · exact Or.inl (by simpa using hgt)
      · exact Or.inr ⟨by simpa using hlt 0 (by decide), (by simpa using hgt : y₁ < y₂).le⟩
  · rintro (hx | ⟨rfl, hy⟩)
    · exact Or.inr ⟨0, fun j hj ↦ absurd hj (by omega), by simpa using hx⟩
    · rcases eq_or_lt_of_le hy with rfl | hlt
      · exact Or.inl rfl
      · refine Or.inr ⟨1, fun j hj ↦ ?_, by simpa using hlt⟩
        have hj0 : j = 0 := by fin_cases j <;> simp_all
        subst hj0; simp

/-- The 55 consecutive primes from $23$ through $307$. -/
def patchPrimes : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
   113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
   223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

theorem patchPrimes_def : patchPrimes =
    [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
     113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
     223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] := by rfl

/-- The CRT modulus $M = \prod_{j=1}^{55} p_j^2 \approx 4.18 \times 10^{231}$. -/
def patchM : ℕ :=
  ((4184361802174948624684542733535150707439690477610949 * 10 ^ 60 +
    996085152515872583025742340424547640096983554308685343339974) * 10 ^ 60 +
    582726551865686261317491296554347456260974738540680759399133) * 10 ^ 60 +
    78762636519866940957559819373790041204627630811571886548169

/-- The horizontal CRT offset $A \in [0, M)$ (232 decimal digits). -/
def patchA : ℕ :=
  ((1690473891672427763643040874026490221622201564422800 * 10 ^ 60 +
    218206742953870244769308417819413769478507812493245536621168) * 10 ^ 60 +
    101802540478771490872260001296039315731661582025763238467029) * 10 ^ 60 +
    90100032192016095378356358749348002239986816139742217738540

/-- The vertical CRT offset $B \in [0, M)$ (232 decimal digits). -/
def patchB : ℕ :=
  ((3986313793842479757951775004049455524431346985446618 * 10 ^ 60 +
    637873845309786039210115009628962848873058911005006612740758) * 10 ^ 60 +
    267066504680826498357363732076930130378447529260213564520129) * 10 ^ 60 +
    7678589488534989520227273448882555022298908703419696181388

/-- The base lattice point $(A, B) \in \mathbb{Z}^2$. -/
def patchBase : Fin 2 → ℤ := vec2 (patchA : ℤ) (patchB : ℤ)

/-- Translation map $v \mapsto (A + v_1, B + v_2)$ from offset coordinates to $\mathbb{Z}^2$. -/
def patchTranslate (v : ℤ × ℤ) : Fin 2 → ℤ := patchBase + vec2 v.1 v.2

theorem patchTranslate_def (v : ℤ × ℤ) : patchTranslate v = patchBase + vec2 v.1 v.2 := by rfl

theorem patchTranslate_eq_vec2 (v : ℤ × ℤ) :
    patchTranslate v = vec2 ((patchA : ℤ) + v.1) ((patchB : ℤ) + v.2) := by
  rw [patchTranslate_def, patchBase, vec2_add]

theorem patchTranslate_injective : Function.Injective patchTranslate := by
  intro u v h
  rw [patchTranslate_eq_vec2, patchTranslate_eq_vec2] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [vec2_zero, vec2_one] at h0 h1
  exact Prod.ext (by omega) (by omega)

/-- Coordinate gcd $\gcd(|A + v_1|, |B + v_2|)$ for an offset $v = (v_1, v_2)$. -/
def patchCoordGcd (v : ℤ × ℤ) : ℕ :=
  Nat.gcd ((patchA : ℤ) + v.1).natAbs ((patchB : ℤ) + v.2).natAbs

theorem patchCoordGcd_def (v : ℤ × ℤ) :
    patchCoordGcd v = Nat.gcd ((patchA : ℤ) + v.1).natAbs ((patchB : ℤ) + v.2).natAbs := by rfl

private lemma finset_univ_gcd_patchTranslate (v : ℤ × ℤ) :
    Finset.univ.gcd (fun i : Fin 2 ↦ (patchTranslate v i).natAbs) = patchCoordGcd v := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.gcd_insert, Finset.gcd_singleton, patchCoordGcd_def, patchTranslate_eq_vec2]
  simp; rfl

/-- The plotted offset domain $D = [-3, 16]_{\mathbb{Z}} \times [-3, 11]_{\mathbb{Z}}$ ($300$
points). -/
def patchDomain : Finset (ℤ × ℤ) := Finset.Icc (-3 : ℤ) 16 ×ˢ Finset.Icc (-3 : ℤ) 11

/-- Left target block $T_{\mathrm{Left}} = [0, 4]_{\mathbb{Z}}^2 \setminus \{(0, 4), (4, 4)\}$. -/
def targetLeft : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) 4 ×ˢ Finset.Icc (0 : ℤ) 4) \ {(0, 4), (4, 4)}

/-- Right target block $T_{\mathrm{Right}} = ([9, 13]_{\mathbb{Z}} \times [4, 8]_{\mathbb{Z}})
\setminus \{(9, 8), (13, 4)\}$. -/
def targetRight : Finset (ℤ × ℤ) :=
  (Finset.Icc (9 : ℤ) 13 ×ˢ Finset.Icc (4 : ℤ) 8) \ {(9, 8), (13, 4)}

/-- Corridor target sites $T_{\mathrm{Corridor}}$. -/
def targetCorridor : Finset (ℤ × ℤ) := {(5, 2), (6, 2), (6, 3), (6, 4), (7, 4), (8, 4)}

/-- Tail target sites $T_{\mathrm{Tail}}$. -/
def targetTail : Finset (ℤ × ℤ) := {(11, 9), (11, 10), (12, 10)}

/-- The 55 prescribed target sites $T = T_{\mathrm{Left}} \cup T_{\mathrm{Right}} \cup
T_{\mathrm{Corridor}} \cup T_{\mathrm{Tail}}$. -/
def targetT : Finset (ℤ × ℤ) := targetLeft ∪ targetRight ∪ targetCorridor ∪ targetTail

/-- The 55 target sites enumerated in lexicographic order (first coordinate first). -/
def targetTList : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
   (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4),
   (4, 0), (4, 1), (4, 2), (4, 3), (5, 2), (6, 2), (6, 3), (6, 4), (7, 4), (8, 4),
   (9, 4), (9, 5), (9, 6), (9, 7), (10, 4), (10, 5), (10, 6), (10, 7), (10, 8),
   (11, 4), (11, 5), (11, 6), (11, 7), (11, 8), (11, 9), (11, 10),
   (12, 4), (12, 5), (12, 6), (12, 7), (12, 8), (12, 10),
   (13, 5), (13, 6), (13, 7), (13, 8)]

private def xRange : List ℤ :=
  [-3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

private def yRange : List ℤ := [-3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

private lemma mem_xRange_iff (x : ℤ) : x ∈ xRange ↔ x ∈ Finset.Icc (-3 : ℤ) 16 := by
  simp [xRange, Finset.mem_Icc]; omega

private lemma mem_yRange_iff (y : ℤ) : y ∈ yRange ↔ y ∈ Finset.Icc (-3 : ℤ) 11 := by
  simp [yRange, Finset.mem_Icc]; omega

private lemma xRange_nodup : xRange.Nodup := by decide
private lemma yRange_nodup : yRange.Nodup := by decide
private lemma xRange_toFinset : xRange.toFinset = Finset.Icc (-3 : ℤ) 16 := by
  ext x; simp [mem_xRange_iff]
private lemma yRange_toFinset : yRange.toFinset = Finset.Icc (-3 : ℤ) 11 := by
  ext y; simp [mem_yRange_iff]

private lemma forall_patchDomain_of_ranges {P : ℤ → ℤ → Bool}
    (h : xRange.all (fun x ↦ yRange.all (fun y ↦ P x y)) = true) :
    ∀ v ∈ patchDomain, P v.1 v.2 = true := by
  rintro ⟨x, y⟩ hv
  simp only [patchDomain, Finset.mem_product] at hv
  exact List.all_eq_true.mp (List.all_eq_true.mp h x ((mem_xRange_iff x).mpr hv.1))
    y ((mem_yRange_iff y).mpr hv.2)

private lemma card_filter_patchDomain (P : ℤ × ℤ → Bool) :
    (patchDomain.filter (fun v ↦ P v = true)).card =
      (xRange.map (fun x ↦ (yRange.map (fun y ↦ if P (x, y) then 1 else 0)).sum)).sum := by
  rw [Finset.card_filter, patchDomain, ← xRange_toFinset, ← yRange_toFinset, Finset.sum_product]
  simp_rw [← List.sum_toFinset _ yRange_nodup]
  rw [← List.sum_toFinset _ xRange_nodup]

private def inPatchDomain (v : ℤ × ℤ) : Bool :=
  decide (-3 ≤ v.1) && decide (v.1 ≤ 16) && decide (-3 ≤ v.2) && decide (v.2 ≤ 11)

private lemma mem_patchDomain_iff {v : ℤ × ℤ} : v ∈ patchDomain ↔ inPatchDomain v = true := by
  simp [patchDomain, inPatchDomain, and_assoc]

private def inTargetT (v : ℤ × ℤ) : Bool :=
  (decide (0 ≤ v.1) && decide (v.1 ≤ 4) && decide (0 ≤ v.2) && decide (v.2 ≤ 4) &&
    !(v == (0, 4)) && !(v == (4, 4))) ||
  (decide (9 ≤ v.1) && decide (v.1 ≤ 13) && decide (4 ≤ v.2) && decide (v.2 ≤ 8) &&
    !(v == (9, 8)) && !(v == (13, 4))) ||
  (v == (5, 2) || v == (6, 2) || v == (6, 3) || v == (6, 4) || v == (7, 4) || v == (8, 4)) ||
  (v == (11, 9) || v == (11, 10) || v == (12, 10))

private lemma mem_targetT_iff {v : ℤ × ℤ} : v ∈ targetT ↔ inTargetT v = true := by
  simp [targetT, targetLeft, targetRight, targetCorridor, targetTail, inTargetT,
    and_assoc, or_assoc]; tauto

private lemma targetT_eq_filter : targetT = patchDomain.filter (fun v ↦ inTargetT v = true) := by
  ext v
  simp only [Finset.mem_filter, mem_targetT_iff, mem_patchDomain_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  rcases v with ⟨x, y⟩
  simp only [inTargetT, inPatchDomain, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne, Prod.mk.injEq] at h ⊢
  omega

private def listChainBool {α : Type*} (r : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => r a b && listChainBool r (b :: l)

private lemma pairwise_of_listChainBool {α : Type*} {R : α → α → Prop} {r : α → α → Bool}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hr : ∀ a b, r a b = true → R a b) :
    ∀ l : List α, listChainBool r l = true → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [listChainBool, Bool.and_eq_true] at h
    have htail := pairwise_of_listChainBool htrans hr (b :: l) h.2
    have hab : R a b := hr a b h.1
    refine List.Pairwise.cons (fun c hc ↦ ?_) htail
    rcases List.mem_cons.mp hc with rfl | hcl
    · exact hab
    · exact htrans a b c hab ((List.pairwise_cons.mp htail).1 c hcl)

private def smallPrimes17 : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def isPrimeLe307 (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (smallPrimes17.any (fun p ↦ p == n) || smallPrimes17.all (fun p ↦ n % p != 0))

private lemma prime_iff_isPrimeLe307 {n : ℕ} (hn : n ≤ 307) :
    n.Prime ↔ isPrimeLe307 n = true := by
  have hsmall_prime : ∀ p ∈ smallPrimes17, p.Prime := by decide
  have hle17 : ∀ p ≤ 17, p.Prime → p ∈ smallPrimes17 := by decide
  simp only [isPrimeLe307, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · intro hnp
    refine ⟨hnp.two_le, ?_⟩
    by_cases h17 : n ≤ 17
    · exact Or.inl ⟨n, hle17 n h17 hnp, rfl⟩
    · refine Or.inr fun p hp hmod ↦ ?_
      have hp' := hsmall_prime p hp
      have hp_le17 : p ≤ 17 := by simp [smallPrimes17] at hp; omega
      rcases (Nat.dvd_prime hnp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · exact hp'.ne_one rfl
      · omega
  · rintro ⟨hn2, ⟨p, hp, rfl⟩ | hnodiv⟩
    · exact hsmall_prime p hp
    · by_contra hnot
      have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hdiv : n.minFac ≤ n / n.minFac := Nat.minFac_le_div (by omega) hnot
      have hmul : n.minFac * n.minFac ≤ n := (Nat.le_div_iff_mul_le hmin_p.pos).mp hdiv
      have hmin_le17 : n.minFac ≤ 17 := by nlinarith
      exact hnodiv n.minFac (hle17 n.minFac hmin_le17 hmin_p)
        (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

theorem card_patchDomain : patchDomain.card = 300 := by
  simp [patchDomain, Finset.card_product, Int.card_Icc]

theorem card_targetT : targetT.card = 55 := by
  rw [targetT_eq_filter, card_filter_patchDomain]; decide

theorem targetTList_spec :
    targetTList.length = 55 ∧
      targetTList.toFinset = targetT ∧
      targetTList.Pairwise (fun u v ↦ u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)) := by
  have hlen : targetTList.length = 55 := rfl
  have hpair : targetTList.Pairwise (fun u v ↦ u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)) := by
    refine pairwise_of_listChainBool
      (r := fun u v ↦ decide (u.1 < v.1) || (decide (u.1 = v.1) && decide (u.2 < v.2)))
      (fun a b c hab hbc ↦ by omega) (fun a b h ↦ by simpa using h) targetTList (by decide)
  have hnodup : targetTList.Nodup := hpair.imp (fun {a b} h hab ↦ by subst hab; omega)
  have hsub : targetTList.toFinset ⊆ targetT := by
    have hall : targetTList.all inTargetT = true := by decide
    intro v hv
    exact mem_targetT_iff.mpr (List.all_eq_true.mp hall v (List.mem_toFinset.mp hv))
  have hcard : targetT.card ≤ targetTList.toFinset.card := by
    rw [card_targetT, List.toFinset_card_of_nodup hnodup, hlen]
  exact ⟨hlen, Finset.eq_of_subset_of_card_le hsub hcard, hpair⟩

/-- The list `patchPrimes` consists of exactly the 55 consecutive primes from $23$ to $307$. -/
theorem patchPrimes_spec :
    patchPrimes.length = 55 ∧
      patchPrimes.Pairwise (· < ·) ∧
      (∀ p ∈ patchPrimes, p.Prime) ∧
      (∀ n ∈ Finset.Icc 23 307, n.Prime ↔ n ∈ patchPrimes) := by
  have hlen : patchPrimes.length = 55 := rfl
  have hpair : patchPrimes.Pairwise (· < ·) :=
    pairwise_of_listChainBool (R := (· < ·)) (r := fun a b ↦ decide (a < b))
      (fun _ _ _ h1 h2 ↦ lt_trans h1 h2) (fun _ _ h ↦ of_decide_eq_true h) patchPrimes (by decide)
  have hprime : ∀ p ∈ patchPrimes, p.Prime := by
    have hall : patchPrimes.all (fun p ↦ decide (p ≤ 307) && isPrimeLe307 p) = true := by decide
    intro p hp
    have h := List.all_eq_true.mp hall p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (prime_iff_isPrimeLe307 h.1).mpr h.2
  have hiff : ∀ n ∈ Finset.Icc 23 307, n.Prime ↔ n ∈ patchPrimes := by
    have hblocks : ([0, 1, 2, 3, 4] : List ℕ).all (fun i ↦
        (List.range 60).all (fun j ↦
          let n := 23 + 60 * i + j
          decide (307 < n) || (isPrimeLe307 n == patchPrimes.any (fun p ↦ p == n)))) = true := by
      decide
    intro n hn
    simp only [Finset.mem_Icc] at hn
    let i := (n - 23) / 60
    let j := (n - 23) % 60
    have hi : i ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp [i]; omega
    have hj : j ∈ List.range 60 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hblocks i hi) j hj
    have hn_eq : 23 + 60 * i + j = n := by dsimp [i, j]; omega
    rw [hn_eq] at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with hgt | heq
    · omega
    · rw [prime_iff_isPrimeLe307 hn.2, heq]
      simp only [List.any_eq_true, beq_iff_eq]
      exact ⟨fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hp, fun hmem ↦ ⟨n, hmem, rfl⟩⟩
  exact ⟨hlen, hpair, hprime, hiff⟩

/-- Exact product identity $M = \prod_{j=1}^{55} p_j^2$ and 232-digit bounds on $A, B, M$. -/
theorem patchM_eq_prod :
    patchM = (patchPrimes.map (fun p ↦ p ^ 2)).prod ∧
      patchA < patchM ∧ patchB < patchM ∧
      10 ^ 231 ≤ patchA ∧ patchA < 10 ^ 232 ∧
      10 ^ 231 ≤ patchB ∧ patchB < 10 ^ 232 ∧
      418 * 10 ^ 229 ≤ patchM ∧ patchM < 419 * 10 ^ 229 := by
  decide

/-- Exact CRT congruences (`eq:figure-crt`):
$A \equiv -x_j \pmod{p_j^2}$ and $B \equiv -y_j \pmod{p_j^2}$ for all $1 \le j \le 55$. -/
theorem patchAB_crt :
    ∀ (j : ℕ) (hj : j < 55),
      let p := patchPrimes[j]'(by rw [patchPrimes_spec.1]; exact hj)
      let t := targetTList[j]'(by rw [targetTList_spec.1]; exact hj)
      ((p : ℤ) ^ 2 ∣ (patchA : ℤ) + t.1) ∧ ((p : ℤ) ^ 2 ∣ (patchB : ℤ) + t.2) := by
  have hcheck : (List.zip patchPrimes targetTList).all (fun pt ↦
      ((patchA : ℤ) + pt.2.1) % ((pt.1 : ℤ) ^ 2) == 0 &&
      ((patchB : ℤ) + pt.2.2) % ((pt.1 : ℤ) ^ 2) == 0) = true := by decide
  intro j hj
  have hlen_zip : (List.zip patchPrimes targetTList).length = 55 := by decide
  have hmem : (patchPrimes[j]'(by rw [patchPrimes_spec.1]; exact hj),
      targetTList[j]'(by rw [targetTList_spec.1]; exact hj)) ∈
      List.zip patchPrimes targetTList := by
    have hget : (List.zip patchPrimes targetTList)[j]'(by omega) =
        (patchPrimes[j]'(by rw [patchPrimes_spec.1]; exact hj),
         targetTList[j]'(by rw [targetTList_spec.1]; exact hj)) :=
      List.getElem_zip
    rw [← hget]
    exact List.getElem_mem _
  have hall := List.all_eq_true.mp hcheck _ hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  exact ⟨Int.dvd_of_emod_eq_zero hall.1, Int.dvd_of_emod_eq_zero hall.2⟩

/-- Uniqueness of $A, B \in [0, M)$ satisfying the 55 CRT congruences (`eq:figure-crt`). -/
theorem patchAB_crt_unique {a b : ℕ} (ha : a < patchM) (hb : b < patchM)
    (hcrt : ∀ (j : ℕ) (hj : j < 55),
      let p := patchPrimes[j]'(by rw [patchPrimes_spec.1]; exact hj)
      let t := targetTList[j]'(by rw [targetTList_spec.1]; exact hj)
      ((p : ℤ) ^ 2 ∣ (a : ℤ) + t.1) ∧ ((p : ℤ) ^ 2 ∣ (b : ℤ) + t.2)) :
    a = patchA ∧ b = patchB := by
  have hM_finset : (patchM : ℤ) = ∏ p ∈ patchPrimes.toFinset, ((p : ℤ) ^ 2) := by
    have hnodup : patchPrimes.Nodup := patchPrimes_spec.2.1.imp (fun h ↦ ne_of_lt h)
    have hprod_eq : patchM = ∏ p ∈ patchPrimes.toFinset, p ^ 2 := by
      rw [patchM_eq_prod.1, ← List.prod_toFinset _ hnodup]
    exact_mod_cast hprod_eq
  have hcop : Set.Pairwise (patchPrimes.toFinset : Set ℕ)
      (fun p q ↦ IsCoprime ((p : ℤ) ^ 2) ((q : ℤ) ^ 2)) := by
    intro p hp q hq hpq
    have hp' := patchPrimes_spec.2.2.1 p (List.mem_toFinset.mp hp)
    have hq' := patchPrimes_spec.2.2.1 q (List.mem_toFinset.mp hq)
    have hnat := ((Nat.coprime_primes hp' hq').mpr hpq).pow 2 2
    simpa using hnat.isCoprime
  have huniq_one : ∀ x y : ℕ, x < patchM → y < patchM →
      (∀ p ∈ patchPrimes.toFinset, ((p : ℤ) ^ 2 ∣ (x : ℤ) - (y : ℤ))) → x = y := by
    intro x y hx hy hdvd
    have hM_dvd : (patchM : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
      rw [hM_finset]; exact Finset.prod_dvd_of_coprime hcop hdvd
    obtain ⟨k, hk⟩ := hM_dvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    exact_mod_cast sub_eq_zero.mp hk
  have hdvd_a : ∀ p ∈ patchPrimes.toFinset, ((p : ℤ) ^ 2 ∣ (a : ℤ) - (patchA : ℤ)) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
    have hj55 : j < 55 := by rwa [← patchPrimes_spec.1]
    have h1 := (hcrt j hj55).1
    have h2 := (patchAB_crt j hj55).1
    simpa [add_sub_add_right_eq_sub] using dvd_sub h1 h2
  have hdvd_b : ∀ p ∈ patchPrimes.toFinset, ((p : ℤ) ^ 2 ∣ (b : ℤ) - (patchB : ℤ)) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
    have hj55 : j < 55 := by rwa [← patchPrimes_spec.1]
    have h1 := (hcrt j hj55).2
    have h2 := (patchAB_crt j hj55).2
    simpa [add_sub_add_right_eq_sub] using dvd_sub h1 h2
  exact ⟨huniq_one a patchA ha patchM_eq_prod.2.1 hdvd_a,
    huniq_one b patchB hb patchM_eq_prod.2.2.1 hdvd_b⟩

end PatchSetup

/-! ### Complete 300-point classification and coordinate-gcd distribution -/

section PatchClassification

/-- The 66 non-$2$-free offset sites in $D$:
$T \cup (D \cap (4\mathbb{Z})^2) \cup \{(-1, 4)\}$ (`eq:figure-invisible-patch`). -/
def patchNonRFree : Finset (ℤ × ℤ) :=
  targetT ∪ patchDomain.filter (fun v ↦ (4 : ℤ) ∣ v.1 ∧ (4 : ℤ) ∣ v.2) ∪ {(-1, 4)}

private def inPatchNonRFree (v : ℤ × ℤ) : Bool :=
  inTargetT v || (inPatchDomain v && decide ((4 : ℤ) ∣ v.1) && decide ((4 : ℤ) ∣ v.2)) ||
    (v == (-1, 4))

private lemma mem_patchNonRFree_iff {v : ℤ × ℤ} :
    v ∈ patchNonRFree ↔ inPatchNonRFree v = true := by
  simp [patchNonRFree, inPatchNonRFree, mem_targetT_iff, mem_patchDomain_iff,
    and_assoc, or_assoc]; tauto

theorem patchNonRFree_subset_patchDomain : patchNonRFree ⊆ patchDomain := by
  intro v hv
  rw [mem_patchNonRFree_iff] at hv
  rw [mem_patchDomain_iff]
  simp only [inPatchNonRFree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with (ht | ⟨⟨hD, _⟩, _⟩) | rfl
  · exact (Finset.mem_filter.mp (targetT_eq_filter ▸ mem_targetT_iff.mpr ht)).1 |>
      mem_patchDomain_iff.mp
  · exact hD
  · decide

private lemma patchNonRFree_eq_filter :
    patchNonRFree = patchDomain.filter (fun v ↦ inPatchNonRFree v = true) := by
  ext v
  simp only [Finset.mem_filter, mem_patchNonRFree_iff]
  exact ⟨fun h ↦ ⟨patchNonRFree_subset_patchDomain (mem_patchNonRFree_iff.mpr h), h⟩, fun h ↦ h.2⟩

private lemma patchRFree_eq_filter :
    patchDomain \ patchNonRFree = patchDomain.filter (fun v ↦ !inPatchNonRFree v = true) := by
  ext v
  simp [mem_patchNonRFree_iff]

theorem card_patchNonRFree : patchNonRFree.card = 66 := by
  rw [patchNonRFree_eq_filter, card_filter_patchDomain]; decide

theorem card_patchRFree : (patchDomain \ patchNonRFree).card = 234 := by
  rw [patchRFree_eq_filter, card_filter_patchDomain]; decide

private def smallSquarefreeGcds : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 34]

private def witnessPrimes : List ℕ := 2 :: 3 :: patchPrimes

private lemma witnessPrimes_prime : ∀ p ∈ witnessPrimes, p.Prime := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact Nat.prime_two
  · rcases List.mem_cons.mp hp' with rfl | hp''
    · exact Nat.prime_three
    · exact patchPrimes_spec.2.2.1 p hp''

private lemma smallSquarefreeGcds_no_prime_sq_dvd {g : ℕ} (hg : g ∈ smallSquarefreeGcds)
    {p : ℕ} (hp : p.Prime) : ¬ p ^ 2 ∣ g := by
  have hg_pos : 0 < g := by
    have : smallSquarefreeGcds.all (fun n ↦ decide (0 < n)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this g hg)
  have hg_le : g ≤ 34 := by
    have : smallSquarefreeGcds.all (fun n ↦ decide (n ≤ 34)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this g hg)
  intro hdvd
  have hp_sq_le : p ^ 2 ≤ 34 := (Nat.le_of_dvd hg_pos hdvd).trans hg_le
  have hp_le5 : p ≤ 5 := by nlinarith
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hsmall_ok : smallSquarefreeGcds.all
      (fun n ↦ !(4 ∣ n) && !(9 ∣ n) && !(25 ∣ n)) = true := by decide
  have hnot := List.all_eq_true.mp hsmall_ok g hg
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hnot
  rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with rfl | rfl | rfl | rfl
  · exact hnot.1.1 (by simpa using hdvd)
  · exact hnot.1.2 (by simpa using hdvd)
  · exact absurd hp (by decide)
  · exact hnot.2 (by simpa using hdvd)

private lemma patchNonRFree_has_witness :
    ∀ v ∈ patchNonRFree, ∃ p ∈ witnessPrimes, p ^ 2 ∣ patchCoordGcd v := by
  have hcheck : xRange.all (fun x ↦ yRange.all (fun y ↦
      !inPatchNonRFree (x, y) ||
        witnessPrimes.any (fun p ↦
          ((patchA : ℤ) + x) % ((p : ℤ) ^ 2) == 0 &&
          ((patchB : ℤ) + y) % ((p : ℤ) ^ 2) == 0))) = true := by
    decide
  rintro ⟨x, y⟩ hv
  have hvD := patchNonRFree_subset_patchDomain hv
  have hall := forall_patchDomain_of_ranges hcheck (x, y) hvD
  have hvB : inPatchNonRFree (x, y) = true := mem_patchNonRFree_iff.mp hv
  simp only [hvB, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hall
  obtain ⟨p, hp_mem, ha, hb⟩ := hall
  refine ⟨p, hp_mem, ?_⟩
  rw [patchCoordGcd_def]
  have hd1 : ((p ^ 2 : ℕ) : ℤ) ∣ (patchA : ℤ) + x := by
    simpa using Int.dvd_of_emod_eq_zero ha
  have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (patchB : ℤ) + y := by
    simpa using Int.dvd_of_emod_eq_zero hb
  exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp hd1) (Int.ofNat_dvd_left.mp hd2)

private def gcdStep1 (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else (p.2 % p.1, p.1)

private lemma gcdStep1_gcd (p : ℕ × ℕ) :
    Nat.gcd (gcdStep1 p).1 (gcdStep1 p).2 = Nat.gcd p.1 p.2 := by
  unfold gcdStep1
  split_ifs with h
  · rfl
  · rw [← Nat.gcd_rec]

private def gcdStep4 (p : ℕ × ℕ) : ℕ × ℕ :=
  gcdStep1 (gcdStep1 (gcdStep1 (gcdStep1 p)))

private lemma gcdStep4_gcd (p : ℕ × ℕ) :
    Nat.gcd (gcdStep4 p).1 (gcdStep4 p).2 = Nat.gcd p.1 p.2 := by
  simp only [gcdStep4, gcdStep1_gcd]

private def gcdPow : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => gcdStep4 p
  | k + 1, p =>
    let q := gcdPow k p
    if q.1 = 0 then q else gcdPow k q

private lemma gcdPow_gcd (k : ℕ) (p : ℕ × ℕ) :
    Nat.gcd (gcdPow k p).1 (gcdPow k p).2 = Nat.gcd p.1 p.2 := by
  induction k generalizing p with
  | zero => exact gcdStep4_gcd p
  | succ k ih =>
    simp only [gcdPow]
    split_ifs with h
    · exact ih p
    · rw [ih, ih]

private lemma eq_gcd_of_gcdPow {a b g : ℕ} (h : gcdPow 7 (a, b) = (0, g)) :
    Nat.gcd a b = g := by
  have hg := gcdPow_gcd 7 (a, b)
  rw [h] at hg
  simpa using hg.symm

private def expectedRFreeGcdTable : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1],
   [1, 3, 1, 1, 21, 1, 1, 0, 1, 1, 3, 7, 1, 3, 1],
   [5, 2, 1, 0, 0, 0, 0, 0, 11, 2, 5, 0, 1, 2, 1],
   [1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1],
   [1, 6, 1, 0, 0, 0, 0, 0, 1, 2, 3, 2, 1, 6, 1],
   [1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 13, 1, 1, 1, 1],
   [1, 2, 1, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 2, 1],
   [5, 3, 1, 1, 3, 0, 1, 3, 1, 1, 15, 1, 1, 3, 1],
   [1, 2, 1, 2, 7, 0, 0, 0, 1, 2, 1, 14, 1, 2, 1],
   [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1],
   [1, 6, 1, 0, 3, 2, 1, 0, 1, 2, 3, 0, 1, 6, 1],
   [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
   [5, 34, 1, 2, 1, 10, 1, 0, 0, 0, 0, 0, 1, 2, 1],
   [1, 3, 1, 1, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1],
   [1, 2, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 1, 0, 1],
   [1, 1, 1, 1, 7, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1],
   [1, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 6, 1],
   [5, 1, 1, 1, 1, 5, 1, 1, 1, 1, 5, 1, 1, 1, 1],
   [1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 13, 0, 1, 2, 1]]

private def expectedRFreeGcd (v : ℤ × ℤ) : ℕ :=
  (expectedRFreeGcdTable.getD (v.1 + 3).toNat []).getD (v.2 + 3).toNat 0

private def checkGcdRow (x : ℤ) : Bool :=
  yRange.all (fun y ↦
    inPatchNonRFree (x, y) ||
      gcdPow 7 (((patchA : ℤ) + x).natAbs, ((patchB : ℤ) + y).natAbs) ==
        (0, expectedRFreeGcd (x, y)))

private lemma patchRFree_gcd_eq_expected :
    ∀ v ∈ patchDomain \ patchNonRFree, patchCoordGcd v = expectedRFreeGcd v := by
  have hb1 : ([-3, -2, -1, 0, 1] : List ℤ).all checkGcdRow = true := by decide
  have hb2 : ([2, 3, 4, 5, 6] : List ℤ).all checkGcdRow = true := by decide
  have hb3 : ([7, 8, 9, 10, 11] : List ℤ).all checkGcdRow = true := by decide
  have hb4 : ([12, 13, 14, 15, 16] : List ℤ).all checkGcdRow = true := by decide
  have hall : xRange.all checkGcdRow = true := by
    simp only [xRange, List.all_cons, List.all_nil, Bool.and_true] at hb1 hb2 hb3 hb4 ⊢
    simp [hb1, hb2, hb3, hb4]
  rintro ⟨x, y⟩ hv
  rw [Finset.mem_sdiff] at hv
  have hrow := List.all_eq_true.mp hall x ((mem_xRange_iff x).mpr (Finset.mem_product.mp hv.1).1)
  have hcell := List.all_eq_true.mp hrow y ((mem_yRange_iff y).mpr (Finset.mem_product.mp hv.1).2)
  have hnot : inPatchNonRFree (x, y) = false :=
    Bool.eq_false_iff.mpr fun h ↦ hv.2 (mem_patchNonRFree_iff.mpr h)
  simp only [hnot, Bool.false_or, beq_iff_eq] at hcell
  rw [patchCoordGcd_def]
  exact eq_gcd_of_gcdPow hcell

private lemma patchRFree_gcd_mem_small :
    ∀ v ∈ patchDomain \ patchNonRFree, patchCoordGcd v ∈ smallSquarefreeGcds := by
  have hcheck : xRange.all (fun x ↦ yRange.all (fun y ↦
      inPatchNonRFree (x, y) ||
        smallSquarefreeGcds.any (fun g ↦ g == expectedRFreeGcd (x, y)))) = true := by
    decide
  rintro ⟨x, y⟩ hv
  rw [patchRFree_gcd_eq_expected (x, y) hv]
  have hvD := (Finset.mem_sdiff.mp hv).1
  have hnot : inPatchNonRFree (x, y) = false :=
    Bool.eq_false_iff.mpr fun h ↦ (Finset.mem_sdiff.mp hv).2 (mem_patchNonRFree_iff.mpr h)
  have hcell := forall_patchDomain_of_ranges hcheck (x, y) hvD
  simp only [hnot, Bool.false_or, List.any_eq_true, beq_iff_eq] at hcell
  obtain ⟨g, hg, heq⟩ := hcell
  exact heq ▸ hg

/-- Exact membership certificate on the 300-point patch:
for every $v \in D$, $(A, B) + v \in \mathcal{W}_{2,2}$ iff $v \in \mathrm{patchNonRFree}$. -/
theorem mem_nonRFreeSet_iff_mem_patchNonRFree {v : ℤ × ℤ} (hv : v ∈ patchDomain) :
    patchTranslate v ∈ nonRFreeSet 2 2 ↔ v ∈ patchNonRFree := by
  rw [← notMem_rFreeSet_iff, mem_rFreeSet_iff_gcd, finset_univ_gcd_patchTranslate]
  push Not
  constructor
  · rintro ⟨p, hp, hdvd⟩
    by_contra hnot
    have hg := patchRFree_gcd_mem_small v (Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
    exact smallSquarefreeGcds_no_prime_sq_dvd hg hp hdvd
  · intro hv_bad
    obtain ⟨p, hp_mem, hdvd⟩ := patchNonRFree_has_witness v hv_bad
    exact ⟨p, witnessPrimes_prime p hp_mem, hdvd⟩

/-- Set-theoretic form of (`eq:figure-invisible-patch`):
$\{v \in D : (A, B) + v \in \mathcal{W}_{2,2}\} = T \cup (D \cap (4\mathbb{Z})^2) \cup \{(-1, 4)\}$.
-/
theorem patch_nonRFree_eq :
    {v : ℤ × ℤ | v ∈ patchDomain ∧ patchTranslate v ∈ nonRFreeSet 2 2} =
      (patchNonRFree : Set (ℤ × ℤ)) := by
  ext v
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  exact ⟨fun ⟨hvD, hvW⟩ ↦ (mem_nonRFreeSet_iff_mem_patchNonRFree hvD).mp hvW,
    fun hv ↦ ⟨patchNonRFree_subset_patchDomain hv,
      (mem_nonRFreeSet_iff_mem_patchNonRFree (patchNonRFree_subset_patchDomain hv)).mpr hv⟩⟩

/-- Exact coordinate-gcd frequency table for the 234 $2$-free points in $(A, B) + D$
(Appendix C table, L5228–5234). -/
theorem patch_rFree_gcd_counts :
    let counts : List (ℕ × ℕ) :=
      [(1, 162), (2, 33), (3, 14), (5, 7), (6, 7), (7, 3),
       (10, 1), (11, 1), (13, 2), (14, 1), (15, 1), (21, 1), (34, 1)]
    (∀ gc ∈ counts,
      ((patchDomain \ patchNonRFree).filter (fun v ↦ patchCoordGcd v = gc.1)).card = gc.2) ∧
    (counts.map Prod.snd).sum = 234 := by
  dsimp only
  refine ⟨?_, by decide⟩
  have hcheck : ([(1, 162), (2, 33), (3, 14), (5, 7), (6, 7), (7, 3),
      (10, 1), (11, 1), (13, 2), (14, 1), (15, 1), (21, 1), (34, 1)] : List (ℕ × ℕ)).all
      (fun gc ↦
        (xRange.map (fun x ↦ (yRange.map (fun y ↦
          if (!inPatchNonRFree (x, y) && (expectedRFreeGcd (x, y) == gc.1))
          then 1 else 0)).sum)).sum == gc.2) = true := by
    decide
  intro gc hgc
  have hfilt : (patchDomain \ patchNonRFree).filter (fun v ↦ patchCoordGcd v = gc.1) =
      patchDomain.filter (fun v ↦ (!inPatchNonRFree v && (expectedRFreeGcd v == gc.1)) = true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq]
    constructor
    · rintro ⟨⟨hvD, hvN⟩, hgcd⟩
      refine ⟨hvD, Bool.eq_false_iff.mpr fun h ↦ hvN (mem_patchNonRFree_iff.mpr h), ?_⟩
      rw [← patchRFree_gcd_eq_expected v (Finset.mem_sdiff.mpr ⟨hvD, hvN⟩), hgcd]
    · rintro ⟨hvD, hvN, hgcd⟩
      have hvN' : v ∉ patchNonRFree := fun h ↦ by simp [mem_patchNonRFree_iff.mp h] at hvN
      refine ⟨⟨hvD, hvN'⟩, ?_⟩
      rw [patchRFree_gcd_eq_expected v (Finset.mem_sdiff.mpr ⟨hvD, hvN'⟩), hgcd]
  rw [hfilt, card_filter_patchDomain]
  exact beq_iff_eq.mp (List.all_eq_true.mp hcheck gc hgc)

end PatchClassification

/-! ### The 58-point connected component $H$ of $\mathcal{W}_{2,2}$ -/

section ComponentH

/-- The 58-point offset set $H_0 = T \cup \{(-1, 4), (0, 4), (4, 4)\}$ (`eq:figure-component`). -/
def componentH0 : Finset (ℤ × ℤ) := targetT ∪ {(-1, 4), (0, 4), (4, 4)}

private def inComponentH0 (v : ℤ × ℤ) : Bool :=
  inTargetT v || v == (-1, 4) || v == (0, 4) || v == (4, 4)

private lemma mem_componentH0_iff {v : ℤ × ℤ} : v ∈ componentH0 ↔ inComponentH0 v = true := by
  simp [componentH0, inComponentH0, mem_targetT_iff, or_assoc]; tauto

theorem componentH0_subset_patchNonRFree : componentH0 ⊆ patchNonRFree := by
  intro v hv
  rw [mem_componentH0_iff] at hv
  rw [mem_patchNonRFree_iff]
  simp only [inComponentH0, Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with ((ht | rfl) | rfl) | rfl
  · simp [inPatchNonRFree, ht]
  · decide
  · decide
  · decide

private lemma componentH0_eq_filter :
    componentH0 = patchDomain.filter (fun v ↦ inComponentH0 v = true) := by
  ext v
  simp only [Finset.mem_filter, mem_componentH0_iff]
  exact ⟨fun h ↦ ⟨patchNonRFree_subset_patchDomain
    (componentH0_subset_patchNonRFree (mem_componentH0_iff.mpr h)), h⟩, fun h ↦ h.2⟩

theorem card_componentH0 : componentH0.card = 58 := by
  rw [componentH0_eq_filter, card_filter_patchDomain]; decide

private def unitSteps : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

private def unitStepsList : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1)]

private def gridAdj (u v : ℤ × ℤ) : Prop := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1

private instance : DecidableRel gridAdj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1))

private lemma latticeGraph_adj_patchTranslate_iff (u v : ℤ × ℤ) :
    (latticeGraph 2).Adj (patchTranslate u) (patchTranslate v) ↔ gridAdj u v := by
  rw [latticeGraph_adj_def, gridAdj, patchTranslate_eq_vec2, patchTranslate_eq_vec2]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp [add_sub_add_left_eq_sub]

private lemma latticeGraph_adj_patchTranslate_exists_step {u : ℤ × ℤ} {w : Fin 2 → ℤ}
    (hadj : (latticeGraph 2).Adj (patchTranslate u) w) :
    ∃ e ∈ unitSteps, w = patchTranslate (u.1 + e.1, u.2 + e.2) := by
  rw [latticeGraph_adj_def, patchTranslate_eq_vec2] at hadj
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at hadj
  simp only [vec2_zero, vec2_one] at hadj
  let dx : ℤ := w 0 - ((patchA : ℤ) + u.1)
  let dy : ℤ := w 1 - ((patchB : ℤ) + u.2)
  have hsum : dx.natAbs + dy.natAbs = 1 := by
    have h1 : dx.natAbs = ((patchA : ℤ) + u.1 - w 0).natAbs := by
      dsimp only [dx]; rw [← Int.natAbs_neg, neg_sub]
    have h2 : dy.natAbs = ((patchB : ℤ) + u.2 - w 1).natAbs := by
      dsimp only [dy]; rw [← Int.natAbs_neg, neg_sub]
    omega
  have hstep : (dx, dy) ∈ unitSteps := by
    simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  refine ⟨(dx, dy), hstep, ?_⟩
  rw [patchTranslate_eq_vec2, eq_vec2 w]
  congr 1 <;> dsimp only [dx, dy] <;> ring

private lemma componentH0_boundary_rFree :
    ∀ u ∈ componentH0, ∀ e ∈ unitSteps,
      (u.1 + e.1, u.2 + e.2) ∉ componentH0 →
        (u.1 + e.1, u.2 + e.2) ∈ patchDomain ∧ (u.1 + e.1, u.2 + e.2) ∉ patchNonRFree := by
  have hcheck : xRange.all (fun x ↦ yRange.all (fun y ↦
      !inComponentH0 (x, y) || unitStepsList.all (fun e ↦
        let w := (x + e.1, y + e.2)
        inComponentH0 w || (inPatchDomain w && !inPatchNonRFree w)))) = true := by
    decide
  rintro ⟨x, y⟩ hu e he hnot
  have huD := patchNonRFree_subset_patchDomain (componentH0_subset_patchNonRFree hu)
  have hcell := forall_patchDomain_of_ranges hcheck (x, y) huD
  have heL : e ∈ unitStepsList := by simpa [unitSteps, unitStepsList] using he
  have huB : inComponentH0 (x, y) = true := mem_componentH0_iff.mp hu
  simp only [huB, Bool.not_true, Bool.false_or, List.all_eq_true] at hcell
  have hstep := hcell e heL
  have hnotB : inComponentH0 (x + e.1, y + e.2) = false :=
    Bool.eq_false_iff.mpr fun h ↦ hnot (mem_componentH0_iff.mpr h)
  simp only [hnotB, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hstep
  exact ⟨mem_patchDomain_iff.mpr hstep.1, fun h ↦ by simp [mem_patchNonRFree_iff.mp h] at hstep⟩

/-- Explicit spanning-tree parent map on $H_0$ strictly reducing Manhattan distance to $(2, 2)$. -/
private def parentH0 (v : ℤ × ℤ) : ℤ × ℤ :=
  if v = (-1, 4) then (0, 4)
  else if v.1 ≤ 4 then
    if v.1 < 2 then (v.1 + 1, v.2)
    else if 2 < v.1 then (v.1 - 1, v.2)
    else if v.2 < 2 then (v.1, v.2 + 1)
    else (v.1, v.2 - 1)
  else if v = (5, 2) then (4, 2)
  else if v = (6, 2) then (5, 2)
  else if v = (6, 3) then (6, 2)
  else if v = (6, 4) then (6, 3)
  else if v = (7, 4) then (6, 4)
  else if v = (8, 4) then (7, 4)
  else if v.1 = 13 then (12, v.2)
  else if v = (12, 10) then (11, 10)
  else if 4 < v.2 then (v.1, v.2 - 1)
  else (v.1 - 1, v.2)

private def distToSeedH0 (v : ℤ × ℤ) : ℕ := (v.1 - 2).natAbs + (v.2 - 2).natAbs

private lemma parentH0_spec :
    ∀ v ∈ componentH0, v ≠ (2, 2) →
      parentH0 v ∈ componentH0 ∧ gridAdj v (parentH0 v) ∧
        distToSeedH0 (parentH0 v) < distToSeedH0 v := by
  have hcheck : xRange.all (fun x ↦ yRange.all (fun y ↦
      !inComponentH0 (x, y) || ((x, y) == (2, 2)) ||
        (inComponentH0 (parentH0 (x, y)) &&
          decide (gridAdj (x, y) (parentH0 (x, y))) &&
          decide (distToSeedH0 (parentH0 (x, y)) < distToSeedH0 (x, y))))) = true := by
    decide
  rintro ⟨x, y⟩ hv hne
  have hvD := patchNonRFree_subset_patchDomain (componentH0_subset_patchNonRFree hv)
  have hcell := forall_patchDomain_of_ranges hcheck (x, y) hvD
  have hneB : ((x, y) == (2, 2)) = false := beq_eq_false_iff_ne.mpr hne
  simp only [mem_componentH0_iff.mp hv, hneB, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hcell
  exact ⟨mem_componentH0_iff.mpr hcell.1.1, hcell.1.2, hcell.2⟩

private lemma seedH0_mem_nonRFree : patchTranslate (2, 2) ∈ nonRFreeSet 2 2 :=
  (mem_nonRFreeSet_iff_mem_patchNonRFree (mem_patchDomain_iff.mpr (by decide))).mpr
    (mem_patchNonRFree_iff.mpr (by decide))

private lemma mem_nonRFreeSet_of_mem_componentH0 {v : ℤ × ℤ} (hv : v ∈ componentH0) :
    patchTranslate v ∈ nonRFreeSet 2 2 :=
  (mem_nonRFreeSet_iff_mem_patchNonRFree
    (patchNonRFree_subset_patchDomain (componentH0_subset_patchNonRFree hv))).mpr
    (componentH0_subset_patchNonRFree hv)

/-- The connected component $H$ of $\mathcal{W}_{2,2}$ containing $(A + 2, B + 2)$. -/
def patchComponentH : (inducedLatticeGraph (nonRFreeSet 2 2)).ConnectedComponent :=
  (inducedLatticeGraph (nonRFreeSet 2 2)).connectedComponentMk
    ⟨patchTranslate (2, 2), seedH0_mem_nonRFree⟩

private lemma reachable_seedH0_of_mem_componentH0 :
    ∀ (d : ℕ) (v : ℤ × ℤ) (hv : v ∈ componentH0), distToSeedH0 v = d →
      (inducedLatticeGraph (nonRFreeSet 2 2)).Reachable
        ⟨patchTranslate v, mem_nonRFreeSet_of_mem_componentH0 hv⟩
        ⟨patchTranslate (2, 2), seedH0_mem_nonRFree⟩ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hv hd
    by_cases hv2 : v = (2, 2)
    · subst hv2; exact SimpleGraph.Reachable.rfl
    · obtain ⟨hp_mem, hp_adj, hp_lt⟩ := parentH0_spec v hv hv2
      have hadj : (inducedLatticeGraph (nonRFreeSet 2 2)).Adj
          ⟨patchTranslate v, mem_nonRFreeSet_of_mem_componentH0 hv⟩
          ⟨patchTranslate (parentH0 v), mem_nonRFreeSet_of_mem_componentH0 hp_mem⟩ :=
        (latticeGraph_adj_patchTranslate_iff v (parentH0 v)).mpr hp_adj
      exact hadj.reachable.trans (ih (distToSeedH0 (parentH0 v)) (hd ▸ hp_lt)
        (parentH0 v) hp_mem rfl)

private lemma walk_stays_in_componentH0 :
    ∀ {x y : nonRFreeSet 2 2},
      (inducedLatticeGraph (nonRFreeSet 2 2)).Walk x y →
      (∃ u ∈ componentH0, x.1 = patchTranslate u) →
      ∃ v ∈ componentH0, y.1 = patchTranslate v := by
  intro x y p
  induction p with
  | nil => exact id
  | @cons a b c hab _ ih =>
    rintro ⟨u, huH0, ha_eq⟩
    have hadj : (latticeGraph 2).Adj (patchTranslate u) b.1 := ha_eq ▸ hab
    obtain ⟨e, he, hb_eq⟩ := latticeGraph_adj_patchTranslate_exists_step hadj
    have hstep_mem : (u.1 + e.1, u.2 + e.2) ∈ componentH0 := by
      by_contra hnot
      obtain ⟨hD, hnotBad⟩ := componentH0_boundary_rFree u huH0 e he hnot
      exact hnotBad ((mem_nonRFreeSet_iff_mem_patchNonRFree hD).mp (hb_eq ▸ b.2))
    exact ih ⟨(u.1 + e.1, u.2 + e.2), hstep_mem, hb_eq⟩

/-- Exact vertex set of the finite connected component $H$ of $\mathcal{W}_{2,2}$
(`eq:figure-component`): $H = (A, B) + H_0$. -/
theorem patchComponentH_verts :
    Subtype.val '' patchComponentH.supp = patchTranslate '' (componentH0 : Set (ℤ × ℤ)) := by
  ext x
  simp only [Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨x, hxW⟩, hcomp, rfl⟩
    have hreach : (inducedLatticeGraph (nonRFreeSet 2 2)).Reachable
        ⟨patchTranslate (2, 2), seedH0_mem_nonRFree⟩ ⟨x, hxW⟩ :=
      (SimpleGraph.ConnectedComponent.exact hcomp).symm
    obtain ⟨p⟩ := hreach
    obtain ⟨v, hv, hv_eq⟩ :=
      walk_stays_in_componentH0 p ⟨(2, 2), mem_componentH0_iff.mpr (by decide), rfl⟩
    exact ⟨v, hv, hv_eq.symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨patchTranslate v, mem_nonRFreeSet_of_mem_componentH0 hv⟩, ?_, rfl⟩
    exact SimpleGraph.ConnectedComponent.sound (reachable_seedH0_of_mem_componentH0 _ v hv rfl)

theorem patchComponentH_finite : patchComponentH.supp.Finite := by
  have hfin : (Subtype.val '' patchComponentH.supp).Finite := by
    rw [patchComponentH_verts]; exact componentH0.finite_toSet.image _
  exact hfin.of_finite_image Subtype.coe_injective.injOn

theorem patchComponentH_ncard : (Subtype.val '' patchComponentH.supp).ncard = 58 := by
  rw [patchComponentH_verts, Set.ncard_image_of_injective _ patchTranslate_injective,
    Set.ncard_coe_finset, card_componentH0]

end ComponentH

/-! ### The $\sqrt{2}$-window, 16-point core, deep components, edges, and representatives -/

section CoreAndDeepComponents

/-- Exact characterization of the $\ell_2$-window $P_{2,2}(\sqrt{2}) = \{-1, 0, 1\}^2$. -/
theorem mem_windowFinset_two_two_sqrt_two (n : Fin 2 → ℤ) :
    n ∈ windowFinset 2 2 (Real.sqrt 2) ↔ (-1 ≤ n 0 ∧ n 0 ≤ 1) ∧ (-1 ≤ n 1 ∧ n 1 ≤ 1) := by
  rw [mem_windowFinset_iff (by norm_num : (1 : ENNReal) ≤ 2), lqNorm_two]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  rw [Real.sqrt_le_sqrt_iff (by positivity)]
  have hsq : ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 ≤ 2) ↔ (n 0 ^ 2 + n 1 ^ 2 ≤ 2) := by
    exact_mod_cast Iff.rfl
  rw [hsq]
  constructor
  · intro h
    have h0 : n 0 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (n 1)]
    have h1 : n 1 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (n 0)]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    have s0 : n 0 ^ 2 ≤ 1 := by nlinarith
    have s1 : n 1 ^ 2 ≤ 1 := by nlinarith
    linarith

private def windowOffsets : Finset (ℤ × ℤ) := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1

private def windowOffsetsList : List (ℤ × ℤ) :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]

/-- Left $3 \times 3$ core component $[1, 3]_{\mathbb{Z}}^2$ ($9$ points). -/
def coreLeft0 : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) 3 ×ˢ Finset.Icc (1 : ℤ) 3

/-- Right $7$-point core component. -/
def coreRight0 : Finset (ℤ × ℤ) :=
  {(10, 5), (10, 6), (11, 5), (11, 6), (11, 7), (12, 6), (12, 7)}

/-- The 16-point $\sqrt{2}$-core offsets of $H_0$. -/
def coreH0 : Finset (ℤ × ℤ) := coreLeft0 ∪ coreRight0

private def inCoreH0 (v : ℤ × ℤ) : Bool :=
  (decide (1 ≤ v.1) && decide (v.1 ≤ 3) && decide (1 ≤ v.2) && decide (v.2 ≤ 3)) ||
  (v == (10, 5) || v == (10, 6) || v == (11, 5) || v == (11, 6) ||
   v == (11, 7) || v == (12, 6) || v == (12, 7))

private lemma mem_coreH0_iff {v : ℤ × ℤ} : v ∈ coreH0 ↔ inCoreH0 v = true := by
  simp [coreH0, coreLeft0, coreRight0, inCoreH0, and_assoc, or_assoc]; tauto

theorem card_coreLeft0 : coreLeft0.card = 9 := by decide
theorem card_coreRight0 : coreRight0.card = 7 := by decide
theorem card_coreH0 : coreH0.card = 16 := by decide

private lemma coreH0_iff_window_subset_componentH0 :
    ∀ v ∈ componentH0,
      v ∈ coreH0 ↔ ∀ d ∈ windowOffsets, (v.1 + d.1, v.2 + d.2) ∈ componentH0 := by
  have hcheck : xRange.all (fun x ↦ yRange.all (fun y ↦
      !inComponentH0 (x, y) ||
        (inCoreH0 (x, y) == windowOffsetsList.all (fun d ↦
          inComponentH0 (x + d.1, y + d.2))))) = true := by
    decide
  rintro ⟨x, y⟩ hv
  have hvD := patchNonRFree_subset_patchDomain (componentH0_subset_patchNonRFree hv)
  have hcell := forall_patchDomain_of_ranges hcheck (x, y) hvD
  simp only [mem_componentH0_iff.mp hv, Bool.not_true, Bool.false_or, beq_iff_eq] at hcell
  rw [mem_coreH0_iff, hcell, List.all_eq_true]
  constructor
  · intro hall d hd
    have hdL : d ∈ windowOffsetsList := by
      rcases d with ⟨dx, dy⟩
      simp only [windowOffsets, Finset.mem_product, Finset.mem_Icc] at hd
      simp only [windowOffsetsList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      omega
    exact mem_componentH0_iff.mpr (hall d hdL)
  · intro hall d hdL
    have hd : d ∈ windowOffsets := by
      have : windowOffsetsList.all (fun w ↦ decide (w ∈ windowOffsets)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp this d hdL)
    exact mem_componentH0_iff.mp (hall d hd)

/-- Exact $\ell_2$-core of $H$ at $R = \sqrt{2}$ (`eq:figure-core`):
$\mathrm{Core}_{2,\sqrt{2}}(H) = (A, B) + \mathrm{coreH0}$. -/
theorem coreSet_patchComponentH :
    coreSet 2 2 2 (Real.sqrt 2) patchComponentH =
      patchTranslate '' (coreH0 : Set (ℤ × ℤ)) := by
  ext x
  rw [mem_coreSet_iff, patchComponentH_verts]
  constructor
  · rintro ⟨⟨v, hvH0, rfl⟩, hwin⟩
    refine ⟨v, (coreH0_iff_window_subset_componentH0 v hvH0).mpr fun d hd ↦ ?_, rfl⟩
    have hd_win : vec2 d.1 d.2 ∈ window 2 2 (Real.sqrt 2) := by
      rw [window_def, Finset.mem_coe, mem_windowFinset_two_two_sqrt_two]
      simp only [windowOffsets, Finset.mem_product, Finset.mem_Icc] at hd
      simpa using hd
    have hmem : patchTranslate v + vec2 d.1 d.2 ∈ patchTranslate '' (componentH0 : Set (ℤ × ℤ)) :=
      hwin ⟨vec2 d.1 d.2, hd_win, rfl⟩
    obtain ⟨w, hwH0, hw_eq⟩ := hmem
    have hsum : patchTranslate v + vec2 d.1 d.2 = patchTranslate (v.1 + d.1, v.2 + d.2) := by
      rw [patchTranslate_eq_vec2, patchTranslate_eq_vec2, vec2_add]
      congr 1 <;> ring
    rw [hsum] at hw_eq
    exact patchTranslate_injective hw_eq ▸ hwH0
  · rintro ⟨v, hvCore, rfl⟩
    have hvH0 : v ∈ componentH0 := by
      have hsub : ∀ w ∈ coreH0, inComponentH0 w = true := by
        have h : xRange.all (fun x ↦ yRange.all (fun y ↦
            !inCoreH0 (x, y) || inComponentH0 (x, y))) = true := by decide
        rintro ⟨wx, wy⟩ hw
        have hwD : (wx, wy) ∈ patchDomain := by
          have hw' := mem_coreH0_iff.mp hw
          rw [mem_patchDomain_iff]
          simp only [inCoreH0, inPatchDomain, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at hw' ⊢
          omega
        have hc := forall_patchDomain_of_ranges h (wx, wy) hwD
        simpa [mem_coreH0_iff.mp hw] using hc
      exact mem_componentH0_iff.mpr (hsub v hvCore)
    refine ⟨⟨v, hvH0, rfl⟩, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    rw [window_def, Finset.mem_coe, mem_windowFinset_two_two_sqrt_two] at hn
    have hd : (n 0, n 1) ∈ windowOffsets := by
      simp only [windowOffsets, Finset.mem_product, Finset.mem_Icc]; exact hn
    have hmem := (coreH0_iff_window_subset_componentH0 v hvH0).mp hvCore (n 0, n 1) hd
    refine ⟨(v.1 + n 0, v.2 + n 1), hmem, ?_⟩
    dsimp only
    rw [patchTranslate_eq_vec2, patchTranslate_eq_vec2]
    ext i; fin_cases i <;> simp [add_assoc]

theorem coreSet_patchComponentH_ncard :
    (coreSet 2 2 2 (Real.sqrt 2) patchComponentH).ncard = 16 := by
  rw [coreSet_patchComponentH, Set.ncard_image_of_injective _ patchTranslate_injective,
    Set.ncard_coe_finset, card_coreH0]

private lemma outside_componentH0_has_rFree_neighbor :
    ∀ v ∈ patchNonRFree \ componentH0,
      ∃ e ∈ unitSteps,
        (v.1 + e.1, v.2 + e.2) ∈ patchDomain ∧ (v.1 + e.1, v.2 + e.2) ∉ patchNonRFree := by
  have hcheck : xRange.all (fun x ↦ yRange.all (fun y ↦
      !inPatchNonRFree (x, y) || inComponentH0 (x, y) ||
        unitStepsList.any (fun e ↦
          inPatchDomain (x + e.1, y + e.2) && !inPatchNonRFree (x + e.1, y + e.2)))) = true := by
    decide
  rintro ⟨x, y⟩ hv
  rw [Finset.mem_sdiff] at hv
  have hvD := patchNonRFree_subset_patchDomain hv.1
  have hcell := forall_patchDomain_of_ranges hcheck (x, y) hvD
  have hvBad : inPatchNonRFree (x, y) = true := mem_patchNonRFree_iff.mp hv.1
  have hvNotH : inComponentH0 (x, y) = false :=
    Bool.eq_false_iff.mpr fun h ↦ hv.2 (mem_componentH0_iff.mpr h)
  simp only [hvBad, hvNotH, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at hcell
  obtain ⟨e, heL, heD, heNotBad⟩ := hcell
  refine ⟨e, by simpa [unitSteps, unitStepsList] using heL, mem_patchDomain_iff.mpr heD, ?_⟩
  intro h
  simp [mem_patchNonRFree_iff.mp h] at heNotBad

/-- Every $\sqrt{2}$-deep point in the 300-point patch belongs to $\mathrm{Core}_{2,\sqrt{2}}(H)$
(`eq:figure-deep-patch`):
$\mathcal{C}_{2,2,2}(\sqrt{2}) \cap ((A, B) + D) = \mathrm{Core}_{2,\sqrt{2}}(H)$. -/
theorem deepSet_inter_patch_eq_coreSet :
    deepSet 2 2 2 (Real.sqrt 2) ∩ (patchTranslate '' (patchDomain : Set (ℤ × ℤ))) =
      coreSet 2 2 2 (Real.sqrt 2) patchComponentH := by
  ext x
  rw [Set.mem_inter_iff, coreSet_eq_inter_deepSet (by norm_num) (Real.sqrt_nonneg 2),
    Set.mem_inter_iff, patchComponentH_verts]
  constructor
  · rintro ⟨hxDeep, ⟨v, hvD, rfl⟩⟩
    refine ⟨?_, hxDeep⟩
    by_cases hvH0 : v ∈ componentH0
    · exact ⟨v, hvH0, rfl⟩
    · have hvW : patchTranslate v ∈ nonRFreeSet 2 2 :=
        deepSet_subset_nonRFreeSet (Real.sqrt_nonneg 2) hxDeep
      have hvBad : v ∈ patchNonRFree := (mem_nonRFreeSet_iff_mem_patchNonRFree hvD).mp hvW
      obtain ⟨e, he, heD, heNotBad⟩ :=
        outside_componentH0_has_rFree_neighbor v (Finset.mem_sdiff.mpr ⟨hvBad, hvH0⟩)
      have he_win : vec2 e.1 e.2 ∈ window 2 2 (Real.sqrt 2) := by
        rw [window_def, Finset.mem_coe, mem_windowFinset_two_two_sqrt_two]
        simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp
      have hmemW := (mem_deepSet_iff_forall.mp hxDeep) (vec2 e.1 e.2) he_win
      have hsum : patchTranslate v + vec2 e.1 e.2 = patchTranslate (v.1 + e.1, v.2 + e.2) := by
        rw [patchTranslate_eq_vec2, patchTranslate_eq_vec2, vec2_add]
        congr 1 <;> ring
      rw [hsum] at hmemW
      exact absurd ((mem_nonRFreeSet_iff_mem_patchNonRFree heD).mp hmemW) heNotBad
  · rintro ⟨⟨v, hvH0, rfl⟩, hxDeep⟩
    exact ⟨hxDeep, ⟨v, patchNonRFree_subset_patchDomain (componentH0_subset_patchNonRFree hvH0),
      rfl⟩⟩

private lemma mem_deepSet_of_mem_coreH0 {v : ℤ × ℤ} (hv : v ∈ coreH0) :
    patchTranslate v ∈ deepSet 2 2 2 (Real.sqrt 2) := by
  have hmem : patchTranslate v ∈ coreSet 2 2 2 (Real.sqrt 2) patchComponentH := by
    rw [coreSet_patchComponentH]; exact ⟨v, hv, rfl⟩
  rw [coreSet_eq_inter_deepSet (by norm_num) (Real.sqrt_nonneg 2)] at hmem
  exact hmem.2

private def parentLeft (v : ℤ × ℤ) : ℤ × ℤ :=
  if 1 < v.1 then (v.1 - 1, v.2) else (v.1, v.2 - 1)

private def distLeft (v : ℤ × ℤ) : ℕ := (v.1 - 1).natAbs + (v.2 - 1).natAbs

private lemma parentLeft_spec :
    ∀ v ∈ coreLeft0, v ≠ (1, 1) →
      parentLeft v ∈ coreLeft0 ∧ gridAdj v (parentLeft v) ∧
        distLeft (parentLeft v) < distLeft v := by
  decide

private lemma coreLeft0_boundary_not_deep :
    ∀ u ∈ coreLeft0, ∀ e ∈ unitSteps,
      (u.1 + e.1, u.2 + e.2) ∉ coreLeft0 →
        (u.1 + e.1, u.2 + e.2) ∈ patchDomain ∧ (u.1 + e.1, u.2 + e.2) ∉ coreH0 := by
  decide

private def parentRight (v : ℤ × ℤ) : ℤ × ℤ :=
  if v = (10, 5) then (10, 6)
  else if v = (10, 6) then (11, 6)
  else if v = (11, 5) then (11, 6)
  else if v = (11, 7) then (11, 6)
  else if v = (12, 6) then (11, 6)
  else (12, 6)

private def distRight (v : ℤ × ℤ) : ℕ := (v.1 - 11).natAbs + (v.2 - 6).natAbs

private lemma parentRight_spec :
    ∀ v ∈ coreRight0, v ≠ (11, 6) →
      parentRight v ∈ coreRight0 ∧ gridAdj v (parentRight v) ∧
        distRight (parentRight v) < distRight v := by
  decide

private lemma coreRight0_boundary_not_deep :
    ∀ u ∈ coreRight0, ∀ e ∈ unitSteps,
      (u.1 + e.1, u.2 + e.2) ∉ coreRight0 →
        (u.1 + e.1, u.2 + e.2) ∈ patchDomain ∧ (u.1 + e.1, u.2 + e.2) ∉ coreH0 := by
  decide

private lemma notMem_deepSet_of_mem_patchDomain_not_coreH0 {v : ℤ × ℤ}
    (hvD : v ∈ patchDomain) (hvCore : v ∉ coreH0) :
    patchTranslate v ∉ deepSet 2 2 2 (Real.sqrt 2) := by
  intro hdeep
  have hmem : patchTranslate v ∈ coreSet 2 2 2 (Real.sqrt 2) patchComponentH := by
    rw [← deepSet_inter_patch_eq_coreSet]
    exact ⟨hdeep, ⟨v, hvD, rfl⟩⟩
  rw [coreSet_patchComponentH] at hmem
  obtain ⟨w, hw, hw_eq⟩ := hmem
  exact hvCore (patchTranslate_injective hw_eq ▸ hw)

/-- The left 9-point connected component of $\mathcal{C}_{2,2,2}(\sqrt{2})$ inside $H$. -/
noncomputable def patchDeepLeft :
    (inducedLatticeGraph (deepSet 2 2 2 (Real.sqrt 2))).ConnectedComponent :=
  (inducedLatticeGraph (deepSet 2 2 2 (Real.sqrt 2))).connectedComponentMk
    ⟨patchTranslate (1, 1), mem_deepSet_of_mem_coreH0 (by decide)⟩

/-- The right 7-point connected component of $\mathcal{C}_{2,2,2}(\sqrt{2})$ inside $H$. -/
noncomputable def patchDeepRight :
    (inducedLatticeGraph (deepSet 2 2 2 (Real.sqrt 2))).ConnectedComponent :=
  (inducedLatticeGraph (deepSet 2 2 2 (Real.sqrt 2))).connectedComponentMk
    ⟨patchTranslate (11, 6), mem_deepSet_of_mem_coreH0 (by decide)⟩

private lemma reachable_seed_of_parent {S : Finset (ℤ × ℤ)} {seed : ℤ × ℤ}
    {parent : ℤ × ℤ → ℤ × ℤ} {dist : ℤ × ℤ → ℕ}
    (hS : S ⊆ coreH0) (hseed : seed ∈ S)
    (hpar : ∀ v ∈ S, v ≠ seed → parent v ∈ S ∧ gridAdj v (parent v) ∧ dist (parent v) < dist v) :
    ∀ (d : ℕ) (v : ℤ × ℤ) (hv : v ∈ S), dist v = d →
      (inducedLatticeGraph (deepSet 2 2 2 (Real.sqrt 2))).Reachable
        ⟨patchTranslate v, mem_deepSet_of_mem_coreH0 (hS hv)⟩
        ⟨patchTranslate seed, mem_deepSet_of_mem_coreH0 (hS hseed)⟩ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hv hd
    by_cases hvs : v = seed
    · subst hvs; exact SimpleGraph.Reachable.rfl
    · obtain ⟨hp_mem, hp_adj, hp_lt⟩ := hpar v hv hvs
      have hadj : (inducedLatticeGraph (deepSet 2 2 2 (Real.sqrt 2))).Adj
          ⟨patchTranslate v, mem_deepSet_of_mem_coreH0 (hS hv)⟩
          ⟨patchTranslate (parent v), mem_deepSet_of_mem_coreH0 (hS hp_mem)⟩ :=
        (latticeGraph_adj_patchTranslate_iff v (parent v)).mpr hp_adj
      exact hadj.reachable.trans (ih (dist (parent v)) (hd ▸ hp_lt) (parent v) hp_mem rfl)

private lemma walk_stays_in_deep_subset {S : Finset (ℤ × ℤ)}
    (hbdy : ∀ u ∈ S, ∀ e ∈ unitSteps,
      (u.1 + e.1, u.2 + e.2) ∉ S →
        (u.1 + e.1, u.2 + e.2) ∈ patchDomain ∧ (u.1 + e.1, u.2 + e.2) ∉ coreH0) :
    ∀ {x y : deepSet 2 2 2 (Real.sqrt 2)},
      (inducedLatticeGraph (deepSet 2 2 2 (Real.sqrt 2))).Walk x y →
      (∃ u ∈ S, x.1 = patchTranslate u) →
      ∃ v ∈ S, y.1 = patchTranslate v := by
  intro x y p
  induction p with
  | nil => exact id
  | @cons a b c hab _ ih =>
    rintro ⟨u, huS, ha_eq⟩
    have hadj : (latticeGraph 2).Adj (patchTranslate u) b.1 := ha_eq ▸ hab
    obtain ⟨e, he, hb_eq⟩ := latticeGraph_adj_patchTranslate_exists_step hadj
    have hstep_mem : (u.1 + e.1, u.2 + e.2) ∈ S := by
      by_contra hnot
      obtain ⟨hD, hnotCore⟩ := hbdy u huS e he hnot
      exact notMem_deepSet_of_mem_patchDomain_not_coreH0 hD hnotCore (hb_eq ▸ b.2)
    exact ih ⟨(u.1 + e.1, u.2 + e.2), hstep_mem, hb_eq⟩

/-- Exact vertex set of the left deep component: $(A, B) + [1, 3]_{\mathbb{Z}}^2$ (9 vertices). -/
theorem patchDeepLeft_verts :
    Subtype.val '' patchDeepLeft.supp = patchTranslate '' (coreLeft0 : Set (ℤ × ℤ)) := by
  ext x
  simp only [Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨x, hxC⟩, hcomp, rfl⟩
    obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.exact hcomp).symm
    obtain ⟨v, hv, hv_eq⟩ := walk_stays_in_deep_subset coreLeft0_boundary_not_deep p
      ⟨(1, 1), by decide, rfl⟩
    exact ⟨v, hv, hv_eq.symm⟩
  · rintro ⟨v, hv, rfl⟩
    have hsub : coreLeft0 ⊆ coreH0 := by decide
    refine ⟨⟨patchTranslate v, mem_deepSet_of_mem_coreH0 (hsub hv)⟩, ?_, rfl⟩
    exact SimpleGraph.ConnectedComponent.sound
      (reachable_seed_of_parent hsub (by decide) parentLeft_spec _ v hv rfl)

/-- Exact vertex set of the right deep component (7 vertices). -/
theorem patchDeepRight_verts :
    Subtype.val '' patchDeepRight.supp = patchTranslate '' (coreRight0 : Set (ℤ × ℤ)) := by
  ext x
  simp only [Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨x, hxC⟩, hcomp, rfl⟩
    obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.exact hcomp).symm
    obtain ⟨v, hv, hv_eq⟩ := walk_stays_in_deep_subset coreRight0_boundary_not_deep p
      ⟨(11, 6), by decide, rfl⟩
    exact ⟨v, hv, hv_eq.symm⟩
  · rintro ⟨v, hv, rfl⟩
    have hsub : coreRight0 ⊆ coreH0 := by decide
    refine ⟨⟨patchTranslate v, mem_deepSet_of_mem_coreH0 (hsub hv)⟩, ?_, rfl⟩
    exact SimpleGraph.ConnectedComponent.sound
      (reachable_seed_of_mem_right v hv)
where
  reachable_seed_of_mem_right (v : ℤ × ℤ) (hv : v ∈ coreRight0) :=
    reachable_seed_of_parent (by decide : coreRight0 ⊆ coreH0) (by decide : (11, 6) ∈ coreRight0)
      parentRight_spec _ v hv rfl

theorem patchDeepLeft_finite : patchDeepLeft.supp.Finite :=
  (patchDeepLeft_verts ▸ coreLeft0.finite_toSet.image _).of_finite_image Subtype.coe_injective.injOn

theorem patchDeepRight_finite : patchDeepRight.supp.Finite :=
  (patchDeepRight_verts ▸ coreRight0.finite_toSet.image _).of_finite_image
    Subtype.coe_injective.injOn

theorem patchDeepLeft_ncard : (Subtype.val '' patchDeepLeft.supp).ncard = 9 := by
  rw [patchDeepLeft_verts, Set.ncard_image_of_injective _ patchTranslate_injective,
    Set.ncard_coe_finset, card_coreLeft0]

theorem patchDeepRight_ncard : (Subtype.val '' patchDeepRight.supp).ncard = 7 := by
  rw [patchDeepRight_verts, Set.ncard_image_of_injective _ patchTranslate_injective,
    Set.ncard_coe_finset, card_coreRight0]

theorem patchDeepLeft_ne_patchDeepRight : patchDeepLeft ≠ patchDeepRight := by
  intro heq
  have hmem : patchTranslate (1, 1) ∈ Subtype.val '' patchDeepRight.supp := by
    rw [← heq, patchDeepLeft_verts]; exact ⟨(1, 1), by decide, rfl⟩
  rw [patchDeepRight_verts] at hmem
  obtain ⟨v, hv, hv_eq⟩ := hmem
  have hv11 : v = (1, 1) := patchTranslate_injective hv_eq
  subst hv11
  exact absurd hv (by decide)

/-- Count of undirected nearest-neighbor edges inside a finite offset set $S \subseteq \mathbb{Z}^2$
(counted as ordered pairs $(u, v)$ with $u <_{\mathrm{lex}} v$ and $\|u - v\|_1 = 1$). -/
def gridEdgeCount (S : Finset (ℤ × ℤ)) : ℕ :=
  ((S ×ˢ S).filter (fun uv ↦
    (uv.1.1 < uv.2.1 ∨ (uv.1.1 = uv.2.1 ∧ uv.1.2 < uv.2.2)) ∧ gridAdj uv.1 uv.2)).card

/-- The left deep component has 12 nearest-neighbor edges, the right has 8, and the full 16-point
core has 20 nearest-neighbor edges (Figure 1(b), Appendix C L5250–5253). -/
theorem card_edges_coreLeft0 : gridEdgeCount coreLeft0 = 12 := by decide

theorem card_edges_coreRight0 : gridEdgeCount coreRight0 = 8 := by decide

theorem card_edges_coreH0 : gridEdgeCount coreH0 = 20 := by decide

private lemma lex_min_coreH0 :
    ∀ v ∈ coreH0, toLex (patchTranslate (1, 1)) ≤ toLex (patchTranslate v) := by
  intro v hv
  rw [patchTranslate_eq_vec2, patchTranslate_eq_vec2, toLex_vec2_le_iff]
  have h : ∀ w ∈ coreH0, (1 : ℤ) < w.1 ∨ ((1 : ℤ) = w.1 ∧ (1 : ℤ) ≤ w.2) := by decide
  rcases h v hv with hlt | ⟨heq, hle⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

private lemma lex_min_coreLeft0 :
    ∀ v ∈ coreLeft0, toLex (patchTranslate (1, 1)) ≤ toLex (patchTranslate v) := fun v hv ↦
  lex_min_coreH0 v (Finset.mem_union_left _ hv)

private lemma lex_min_coreRight0 :
    ∀ v ∈ coreRight0, toLex (patchTranslate (10, 5)) ≤ toLex (patchTranslate v) := by
  intro v hv
  rw [patchTranslate_eq_vec2, patchTranslate_eq_vec2, toLex_vec2_le_iff]
  have h : ∀ w ∈ coreRight0, (10 : ℤ) < w.1 ∨ ((10 : ℤ) = w.1 ∧ (5 : ℤ) ≤ w.2) := by decide
  rcases h v hv with hlt | ⟨heq, hle⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- Representative of $H$ (`eq:figure-representatives-step-1`):
$\mathcal{S}_{2,2,2}(\sqrt{2}) \cap H = \{(A + 1, B + 1)\}$. -/
theorem repSet_inter_patchComponentH :
    repSet 2 2 2 (Real.sqrt 2) ∩ (Subtype.val '' patchComponentH.supp) =
      {patchTranslate (1, 1)} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_repSet_iff]
  constructor
  · rintro ⟨⟨H', _, hxCore', hmin'⟩, hxH⟩
    have hH_eq : H' = patchComponentH := by
      obtain ⟨⟨x₁, hx₁W⟩, hx₁H', rfl⟩ := hxCore'.1
      obtain ⟨⟨x₂, hx₂W⟩, hx₂H, hx_eq⟩ := hxH
      have hsub_eq : (⟨x₁, hx₁W⟩ : nonRFreeSet 2 2) = ⟨x₂, hx₂W⟩ := Subtype.ext hx_eq.symm
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁H' hx₂H
      rw [← hx₁H', hsub_eq, hx₂H]
    subst hH_eq
    have h11_mem : patchTranslate (1, 1) ∈ coreSet 2 2 2 (Real.sqrt 2) patchComponentH := by
      rw [coreSet_patchComponentH]; exact ⟨(1, 1), by decide, rfl⟩
    have hle1 : toLex x ≤ toLex (patchTranslate (1, 1)) := hmin' _ h11_mem
    rw [coreSet_patchComponentH] at hxCore'
    obtain ⟨v, hv, rfl⟩ := hxCore'
    exact toLex.injective (le_antisymm hle1 (lex_min_coreH0 v hv))
  · rintro rfl
    have h11_core : patchTranslate (1, 1) ∈ coreSet 2 2 2 (Real.sqrt 2) patchComponentH := by
      rw [coreSet_patchComponentH]; exact ⟨(1, 1), by decide, rfl⟩
    refine ⟨⟨patchComponentH, patchComponentH_finite, h11_core, fun y hy ↦ ?_⟩, h11_core.1⟩
    rw [coreSet_patchComponentH] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact lex_min_coreH0 v hv

/-- Deep representatives inside $H$ (`eq:figure-representatives`):
$\mathcal{S}^{\mathrm{deep}}_{2,2,2}(\sqrt{2}) \cap H = \{(A + 1, B + 1), (A + 10, B + 5)\}$. -/
theorem deepRepSet_inter_patchComponentH :
    deepRepSet 2 2 2 (Real.sqrt 2) ∩ (Subtype.val '' patchComponentH.supp) =
      {patchTranslate (1, 1), patchTranslate (10, 5)} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, mem_deepRepSet_iff]
  constructor
  · rintro ⟨⟨K, _, hxK, hminK⟩, hxH⟩
    obtain ⟨⟨x₀, hx₀C⟩, hx₀K, rfl⟩ := hxK
    have hxCore : x₀ ∈ coreSet 2 2 2 (Real.sqrt 2) patchComponentH := by
      rw [coreSet_eq_inter_deepSet (by norm_num) (Real.sqrt_nonneg 2)]; exact ⟨hxH, hx₀C⟩
    rw [coreSet_patchComponentH] at hxCore
    obtain ⟨v, hvCore, rfl⟩ := hxCore
    rcases Finset.mem_union.mp hvCore with hvL | hvR
    · have hK_eq : K = patchDeepLeft := by
        have hv_in : patchTranslate v ∈ Subtype.val '' patchDeepLeft.supp := by
          rw [patchDeepLeft_verts]; exact ⟨v, hvL, rfl⟩
        obtain ⟨⟨y, hyC⟩, hyL, hy_eq⟩ := hv_in
        have hsub : (⟨patchTranslate v, hx₀C⟩ : deepSet 2 2 2 (Real.sqrt 2)) = ⟨y, hyC⟩ :=
          Subtype.ext hy_eq.symm
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀K hyL
        rw [← hx₀K, hsub, hyL]
      subst hK_eq
      have h11_in : patchTranslate (1, 1) ∈ Subtype.val '' patchDeepLeft.supp := by
        rw [patchDeepLeft_verts]; exact ⟨(1, 1), by decide, rfl⟩
      exact Or.inl (toLex.injective (le_antisymm (hminK _ h11_in) (lex_min_coreLeft0 v hvL)))
    · have hK_eq : K = patchDeepRight := by
        have hv_in : patchTranslate v ∈ Subtype.val '' patchDeepRight.supp := by
          rw [patchDeepRight_verts]; exact ⟨v, hvR, rfl⟩
        obtain ⟨⟨y, hyC⟩, hyR, hy_eq⟩ := hv_in
        have hsub : (⟨patchTranslate v, hx₀C⟩ : deepSet 2 2 2 (Real.sqrt 2)) = ⟨y, hyC⟩ :=
          Subtype.ext hy_eq.symm
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀K hyR
        rw [← hx₀K, hsub, hyR]
      subst hK_eq
      have h105_in : patchTranslate (10, 5) ∈ Subtype.val '' patchDeepRight.supp := by
        rw [patchDeepRight_verts]; exact ⟨(10, 5), by decide, rfl⟩
      exact Or.inr (toLex.injective (le_antisymm (hminK _ h105_in) (lex_min_coreRight0 v hvR)))
  · rintro (rfl | rfl)
    · refine ⟨⟨patchDeepLeft, patchDeepLeft_finite, ?_, fun y hy ↦ ?_⟩, ?_⟩
      · rw [patchDeepLeft_verts]; exact ⟨(1, 1), by decide, rfl⟩
      · rw [patchDeepLeft_verts] at hy; obtain ⟨v, hv, rfl⟩ := hy; exact lex_min_coreLeft0 v hv
      · rw [patchComponentH_verts]; exact ⟨(1, 1), mem_componentH0_iff.mpr (by decide), rfl⟩
    · refine ⟨⟨patchDeepRight, patchDeepRight_finite, ?_, fun y hy ↦ ?_⟩, ?_⟩
      · rw [patchDeepRight_verts]; exact ⟨(10, 5), by decide, rfl⟩
      · rw [patchDeepRight_verts] at hy; obtain ⟨v, hv, rfl⟩ := hy; exact lex_min_coreRight0 v hv
      · rw [patchComponentH_verts]; exact ⟨(10, 5), mem_componentH0_iff.mpr (by decide), rfl⟩

/-- Concrete realization of Remark `rem:three-statistics` on the component $H$:
$H$ has $1$ component representative, $2$ deep-component representatives, and $16$ deep points. -/
theorem patchComponentH_three_statistics :
    (repSet 2 2 2 (Real.sqrt 2) ∩ (Subtype.val '' patchComponentH.supp)).ncard = 1 ∧
      (deepRepSet 2 2 2 (Real.sqrt 2) ∩ (Subtype.val '' patchComponentH.supp)).ncard = 2 ∧
      (deepSet 2 2 2 (Real.sqrt 2) ∩ (Subtype.val '' patchComponentH.supp)).ncard = 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [repSet_inter_patchComponentH, Set.ncard_singleton]
  · rw [deepRepSet_inter_patchComponentH, Set.ncard_pair]
    intro h; exact absurd (patchTranslate_injective h) (by decide)
  · rw [Set.inter_comm, ← coreSet_eq_inter_deepSet (by norm_num) (Real.sqrt_nonneg 2),
      coreSet_patchComponentH_ncard]

/-- Strict inclusion $\mathcal{S}_{2,2,2}(\sqrt{2}) \subsetneq
\mathcal{S}^{\mathrm{deep}}_{2,2,2}(\sqrt{2})$, witnessed by $(A + 10, B + 5)$. -/
theorem repSet_ssubset_deepRepSet_sqrt_two :
    repSet 2 2 2 (Real.sqrt 2) ⊂ deepRepSet 2 2 2 (Real.sqrt 2) := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨repSet_subset_deepRepSet (by norm_num) (Real.sqrt_nonneg 2), fun heq ↦ ?_⟩
  have h105_deep : patchTranslate (10, 5) ∈
      deepRepSet 2 2 2 (Real.sqrt 2) ∩ (Subtype.val '' patchComponentH.supp) := by
    rw [deepRepSet_inter_patchComponentH]; exact Or.inr rfl
  rw [← heq, repSet_inter_patchComponentH, Set.mem_singleton_iff] at h105_deep
  exact absurd (patchTranslate_injective h105_deep) (by decide)

/-- Strict inclusion $\mathcal{S}^{\mathrm{deep}}_{2,2,2}(\sqrt{2}) \subsetneq
\mathcal{C}_{2,2,2}(\sqrt{2})$, witnessed by $(A + 2, B + 2)$. -/
theorem deepRepSet_ssubset_deepSet_sqrt_two :
    deepRepSet 2 2 2 (Real.sqrt 2) ⊂ deepSet 2 2 2 (Real.sqrt 2) := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨deepRepSet_subset_deepSet 2 2 2 (Real.sqrt 2), fun heq ↦ ?_⟩
  have h22_deep : patchTranslate (2, 2) ∈
      deepSet 2 2 2 (Real.sqrt 2) ∩ (Subtype.val '' patchComponentH.supp) :=
    ⟨mem_deepSet_of_mem_coreH0 (by decide), by
      rw [patchComponentH_verts]; exact ⟨(2, 2), mem_componentH0_iff.mpr (by decide), rfl⟩⟩
  rw [← heq, deepRepSet_inter_patchComponentH] at h22_deep
  rcases h22_deep with h | h <;> exact absurd (patchTranslate_injective h) (by decide)

end CoreAndDeepComponents

end Papers.arxiv_2609_25457
