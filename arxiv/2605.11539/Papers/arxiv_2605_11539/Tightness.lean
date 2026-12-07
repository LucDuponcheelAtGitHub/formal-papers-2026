module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2605_11539.CdfFixedPoints
public import Papers.arxiv_2605_11539.TreeGameValues
public import TauCeti.Probability.StochasticOrder

import Mathlib.Tactic

/-!
# Distributional Recursion, Double-Exponential Tails, and Tightness for $d = 2$

This module bridges the finite-horizon noisy min-max tree game values on `CookieSpace d` to the
integer cumulative distribution function operators `phiOp`, `phiPrimeOp`, and `psiOp`, establishes
the double-exponential tail bounds under tightness for $d \ge 2$, and proves unconditional
tightness (and hence double-exponential tail decay) of the game values for the binary tree $d = 2$,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.gameCdf`, `Papers.arxiv_2605_11539.oddChildGameCdf`,
  `Papers.arxiv_2605_11539.oddChildGameCdf_succ`,
  `Papers.arxiv_2605_11539.gameCdf_succ_eq_phiOp`, `Papers.arxiv_2605_11539.gameCdf_succ`,
  `Papers.arxiv_2605_11539.gameCdf_eq_iterate_psiOp`: integer cumulative distribution functions of
  the root and child game values, and their exact evolution under $\Phi'$, $\Phi$, and $\Psi$.
* `Papers.arxiv_2605_11539.prob_gameValue_le_succ`,
  `Papers.arxiv_2605_11539.prob_le_gameValue_succ`: one-round lower-tail and upper-tail
  probability recursions via `roundStepG` and `upperStepH`.
* `Papers.arxiv_2605_11539.upperTailSup`, `Papers.arxiv_2605_11539.lowerTailSup`,
  `Papers.arxiv_2605_11539.upperTailSup_add_le`, `Papers.arxiv_2605_11539.lowerTailSup_sub_le`,
  `Papers.arxiv_2605_11539.exists_double_exp_tail_of_isTightMeasureSet`: uniform tail suprema
  $p_k^+, p_k^-$, their $d^k$-power super-exponential decay inequalities, and double-exponential
  tail bounds from tightness for $d \ge 2$.
* `Papers.arxiv_2605_11539.exists_pm_one_symmetry_relation`,
  `Papers.arxiv_2605_11539.prob_two_le_gameValue_two_le_goldenRatio`,
  `Papers.arxiv_2605_11539.cdf_gameValue_le_cdf_neg_gameValue_sub_two`,
  `Papers.arxiv_2605_11539.prob_gameValue_le_neg_sub_two`: distributional $\pm 1$ child-root
  symmetry, golden-ratio upper bound $\mathbb{P}(V_n \ge 2) \le (\sqrt{5} - 1) / 2$ for $d = 2$,
  and first-order stochastic dominance $V_n \ge_{\mathrm{st}} -V_n - 2$.
* `Papers.arxiv_2605_11539.prob_two_mul_le_gameValue_two_le`,
  `Papers.arxiv_2605_11539.isTightMeasureSet_gameValue_two`,
  `Papers.arxiv_2605_11539.exists_double_exp_tail_gameValue_two`: geometric upper-tail bound,
  tightness of $\{V_n\}_{n \ge 0}$ (and $\{V_n\}_{n \ge 1}$), and unconditional double-exponential
  tail decay for $d = 2$.

## Source correspondence

* Section 1.2 (`minmax_tree.tex`, lines 250–273): `gameCdf`, `oddChildGameCdf`,
  `oddChildGameCdf_succ`, `gameCdf_succ_eq_phiOp`, `gameCdf_succ`, `gameCdf_eq_iterate_psiOp`.
* Section 3 (`minmax_tree.tex`, lines 376–394): `prob_gameValue_le_succ`,
  `prob_le_gameValue_succ`.
* Section 3.1, Proposition 3.1 (`minmax_tree.tex`, lines 399–430): `upperTailSup`, `lowerTailSup`,
  `upperTailSup_add_le`, `lowerTailSup_sub_le`, `exists_double_exp_tail_of_isTightMeasureSet`.
* Section 3.2, Lemma 3.2, Corollary 3.3, Lemma 3.4, Proposition 3.5 & Theorem 1.1 for $d = 2$
  (`minmax_tree.tex`, lines 66–69, 440–507): `exists_pm_one_symmetry_relation`,
  `prob_two_le_gameValue_two_le_goldenRatio`, `cdf_gameValue_le_cdf_neg_gameValue_sub_two`,
  `prob_gameValue_le_neg_sub_two`, `prob_two_mul_le_gameValue_two_le`,
  `isTightMeasureSet_gameValue_two`, `exists_double_exp_tail_gameValue_two`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11539

/-! ### 1. Distributional Recursion Bridge -/

/-- At round `0`, the root game value `gameValue 0` is identically `0`. -/
@[simp, grind =]
theorem gameValue_zero (d : ℕ) (ω : CookieSpace d) : gameValue (d := d) 0 ω = 0 := by
  rw [gameValue_def, gameValueAt_def, horizonGameValue_of_le]
  simp [treeRoot_def]

/-- At round `0`, the game value at any vertex `v` is `0`. -/
@[simp, grind =]
theorem gameValueAt_zero {d : ℕ} (ω : CookieSpace d) (v : TreeVertex d) :
    gameValueAt 0 ω v = 0 := by
  rw [gameValueAt_def, horizonGameValue_of_le]
  simp

/-- Integer cumulative distribution function $F_{2n}(k) = \mathbb{P}(V_n \le k)$ of the $n$-round
root game value $V_n$ on the $d$-ary tree. -/
noncomputable def gameCdf (d n : ℕ) : ℤ → ℝ :=
  intCdf (cookieMeasure d) (gameValue (d := d) n)

theorem gameCdf_def (d n : ℕ) :
    gameCdf d n = intCdf (cookieMeasure d) (gameValue (d := d) n) := by rfl

@[simp, grind =]
theorem gameCdf_apply (d n : ℕ) (k : ℤ) :
    gameCdf d n k = (cookieMeasure d).real {ω | gameValue n ω ≤ k} := by
  rw [gameCdf_def, intCdf_apply]

/-- Integer cumulative distribution function $F_{2n-1}(k) = \mathbb{P}(V_n(u) \le k)$ of the
$n$-round game value at the $i$-th child $u$ of the root $\rho$. -/
noncomputable def oddChildGameCdf (d n : ℕ) (i : Fin d) : ℤ → ℝ :=
  intCdf (cookieMeasure d) (fun ω ↦ gameValueAt n ω (treeChild (treeRoot d) i))

theorem oddChildGameCdf_def (d n : ℕ) (i : Fin d) :
    oddChildGameCdf d n i =
      intCdf (cookieMeasure d) (fun ω ↦ gameValueAt n ω (treeChild (treeRoot d) i)) := by rfl

@[simp, grind =]
theorem oddChildGameCdf_apply (d n : ℕ) (i : Fin d) (k : ℤ) :
    oddChildGameCdf d n i k =
      (cookieMeasure d).real {ω | gameValueAt n ω (treeChild (treeRoot d) i) ≤ k} := by
  rw [oddChildGameCdf_def, intCdf_apply]

/-- `gameCdf d n` is a valid integer cumulative distribution function. -/
theorem isIntCdf_gameCdf (d n : ℕ) : IsIntCdf (gameCdf d n) := by
  rw [gameCdf_def]
  exact isIntCdf_intCdf (cookieMeasure d) (measurable_gameValue n).aemeasurable

/-- For $d \ge 1$, `gameCdf d n` is an even integer cumulative distribution function (supported on
even integers). -/
theorem isEvenIntCdf_gameCdf {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : IsEvenIntCdf (gameCdf d n) := by
  rw [gameCdf_def]
  refine isEvenIntCdf_intCdf (cookieMeasure d) (measurable_gameValue n).aemeasurable ?_
  filter_upwards [ae_forall_isCookieVal_edgeCookie d] with ω hω
  rw [gameValue_def, even_gameValueAt_iff hd n hω (by simp [treeRoot_def])]
  simp [treeRoot_def]

/-- `oddChildGameCdf d n i` is a valid integer cumulative distribution function. -/
theorem isIntCdf_oddChildGameCdf (d n : ℕ) (i : Fin d) : IsIntCdf (oddChildGameCdf d n i) := by
  rw [oddChildGameCdf_def]
  exact isIntCdf_intCdf (cookieMeasure d)
    (measurable_gameValueAt n (treeChild (treeRoot d) i)).aemeasurable

/-- At round `0`, `gameCdf d 0` equals the step function `zeroIntCdf` at `0`. -/
@[simp, grind =]
theorem gameCdf_zero (d : ℕ) : gameCdf d 0 = zeroIntCdf := by
  ext k
  rw [gameCdf_apply, zeroIntCdf_apply]
  simp only [gameValue_zero]
  by_cases hk : 0 ≤ k
  · have huniv : {ω : CookieSpace d | (0 : ℤ) ≤ k} = univ := by ext ω; simp [hk]
    rw [huniv, probReal_univ, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
  · have hempty : {ω : CookieSpace d | (0 : ℤ) ≤ k} = ∅ := by ext ω; simp [hk]
    rw [hempty, measureReal_empty, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]

/-- At round `0`, `oddChildGameCdf d 0 i` equals `zeroIntCdf`. -/
@[simp, grind =]
theorem oddChildGameCdf_zero (d : ℕ) (i : Fin d) : oddChildGameCdf d 0 i = zeroIntCdf := by
  ext k
  rw [oddChildGameCdf_apply, zeroIntCdf_apply]
  simp only [gameValueAt_zero]
  by_cases hk : 0 ≤ k
  · have huniv : {ω : CookieSpace d | (0 : ℤ) ≤ k} = univ := by ext ω; simp [hk]
    rw [huniv, probReal_univ, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
  · have hempty : {ω : CookieSpace d | (0 : ℤ) ≤ k} = ∅ := by ext ω; simp [hk]
    rw [hempty, measureReal_empty, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]

private lemma identDistrib_intCdf_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → ℤ} {Y : Ω₂ → ℤ}
    (h : IdentDistrib X Y P₁ P₂) : intCdf P₁ X = intCdf P₂ Y := by
  rw [intCdf_eq_intCdfOfLaw_map P₁ h.aemeasurable_fst,
    intCdf_eq_intCdfOfLaw_map P₂ h.aemeasurable_snd, h.map_eq]

private lemma childCookie_prob_one_neg_one {d : ℕ} (v : TreeVertex d) (j : Fin d) :
    (cookieMeasure d).real {ω | childCookie ω v j = 1} = 1 / 2 ∧
      (cookieMeasure d).real {ω | childCookie ω v j = -1} = 1 / 2 := by
  let e : NonRootTreeVertex d := ⟨treeChild v j, treeChild_ne_treeRoot v j⟩
  have hlaw := (hasLaw_cookie d e).map_eq
  have h1 : (cookieMeasure d) ((fun ω : CookieSpace d ↦ ω e) ⁻¹' {1}) = 1 / 2 := by
    rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton 1), hlaw,
      cookieBaseMeasure_singleton_one]
  have hm1 : (cookieMeasure d) ((fun ω : CookieSpace d ↦ ω e) ⁻¹' {-1}) = 1 / 2 := by
    rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton (-1)), hlaw,
      cookieBaseMeasure_singleton_neg_one]
  have hset1 : {ω : CookieSpace d | childCookie ω v j = 1} = (fun ω ↦ ω e) ⁻¹' {1} := by
    ext ω; simp [childCookie_def, e]
  have hsetm1 : {ω : CookieSpace d | childCookie ω v j = -1} = (fun ω ↦ ω e) ⁻¹' {-1} := by
    ext ω; simp [childCookie_def, e]
  constructor
  · rw [hset1, measureReal_def, h1]
    norm_num
  · rw [hsetm1, measureReal_def, hm1]
    norm_num

private lemma iIndepFun_childCookie_gameValueAt {d : ℕ} (m : ℕ) (v : TreeVertex d) :
    iIndepFun (fun (j : Fin d) (ω : CookieSpace d) ↦
        (childCookie ω v j, gameValueAt m ω (treeChild v j))) (cookieMeasure d) := by
  let h : ℕ := v.length + 1
  have hh : 1 ≤ h := Nat.succ_pos _
  have hlevel := iIndepFun_horizonGameValue_level (d := d) (fun _ ↦ 0) (2 * m) h hh
  let emb : Fin d → {w : TreeVertex d // w.length = h} :=
    fun j ↦ ⟨treeChild v j, by simp [treeChild_def, h]⟩
  have hemb_inj : Injective emb := fun j₁ j₂ hj ↦
    treeChild_injective v (congrArg Subtype.val hj)
  have hpre := hlevel.precomp hemb_inj
  have heq : (fun (j : Fin d) (ω : CookieSpace d) ↦
      (edgeCookie ω (emb j).1, horizonGameValue (fun _ ↦ 0) (2 * m) ω (emb j).1)) =
      fun (j : Fin d) (ω : CookieSpace d) ↦
        (childCookie ω v j, gameValueAt m ω (treeChild v j)) := by
    ext j ω <;> simp [emb, gameValueAt_def, childCookie_def]
  rwa [heq] at hpre

private lemma indepFun_childCookie_gameValueAt {d : ℕ} (m : ℕ) (v : TreeVertex d) (j : Fin d) :
    IndepFun (fun ω : CookieSpace d ↦ childCookie ω v j)
      (fun ω : CookieSpace d ↦ gameValueAt m ω (treeChild v j)) (cookieMeasure d) := by
  have hind := indepFun_edgeCookie_horizonGameValue (d := d) (fun _ ↦ 0) (2 * m)
    (treeChild_ne_treeRoot v j)
  have h1 : (fun ω : CookieSpace d ↦ edgeCookie ω (treeChild v j)) =
      fun ω ↦ childCookie ω v j := funext fun ω ↦ edgeCookie_treeChild_eq_childCookie ω v j
  have h2 : (fun ω : CookieSpace d ↦ horizonGameValue (fun _ ↦ 0) (2 * m) ω (treeChild v j)) =
      fun ω ↦ gameValueAt m ω (treeChild v j) :=
    funext fun ω ↦ (gameValueAt_def m ω (treeChild v j)).symm
  rwa [h1, h2] at hind

/-- Minimization-step distributional recursion: at any child `u = treeChild (treeRoot d) i` of the
root, the $(n+1)$-round game value has integer CDF `phiPrimeOp d (gameCdf d n)`. -/
theorem oddChildGameCdf_succ {d : ℕ} (n : ℕ) (i : Fin d) :
    oddChildGameCdf d (n + 1) i = phiPrimeOp d (gameCdf d n) := by
  have hd : 1 ≤ d := Nat.one_le_of_lt i.pos
  let u : TreeVertex d := treeChild (treeRoot d) i
  have hu_odd : IsOddVertex u := isOddVertex_treeChild_iff.mpr (isEvenVertex_treeRoot d)
  have hu_lt : u.length < 2 * (n + 1) := by
    simp only [u, treeChild_def, treeRoot_def, List.nil_append, List.length_singleton]
    lia
  have hfun : (fun ω : CookieSpace d ↦ gameValueAt (n + 1) ω u) =
      fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun j : Fin d ↦ childCookie ω u j + gameValueAt (n + 1) ω (treeChild u j)) := by
    ext ω
    simp only [gameValueAt_def]
    exact horizonGameValue_odd_eq_inf hd (fun _ ↦ 0) ω hu_lt hu_odd
  rw [oddChildGameCdf_def, hfun]
  refine intCdf_inf_add_cookie_eq_phiPrimeOp hd (cookieMeasure d)
    (fun j ↦ measurable_childCookie u j)
    (fun j ↦ measurable_gameValueAt (n + 1) (treeChild u j))
    (iIndepFun_childCookie_gameValueAt (n + 1) u)
    (fun j ↦ indepFun_childCookie_gameValueAt (n + 1) u j)
    (fun j ↦ childCookie_prob_one_neg_one u j)
    (fun j ↦ ?_)
  have hlen : (treeChild u j).length = 2 * 1 := by
    simp [u, treeChild_def, treeRoot_def]
  have hid := identDistrib_gameValueAt_even (d := d) (n + 1) 1 (u := treeChild u j) hlen
  rw [Nat.add_sub_cancel] at hid
  rw [gameCdf_def]
  exact identDistrib_intCdf_eq hid

/-- Symmetry across children of the root: `oddChildGameCdf d n i` is independent of `i : Fin d`. -/
theorem oddChildGameCdf_eq (d n : ℕ) (i j : Fin d) :
    oddChildGameCdf d n i = oddChildGameCdf d n j := by
  cases n with
  | zero => rw [oddChildGameCdf_zero, oddChildGameCdf_zero]
  | succ m => rw [oddChildGameCdf_succ, oddChildGameCdf_succ]

/-- Maximization-step distributional recursion: the $(n+1)$-round root game CDF equals `phiOp d`
applied to `oddChildGameCdf d (n + 1) i`. -/
theorem gameCdf_succ_eq_phiOp {d : ℕ} (n : ℕ) (i : Fin d) :
    gameCdf d (n + 1) = phiOp d (oddChildGameCdf d (n + 1) i) := by
  have hd : 1 ≤ d := Nat.one_le_of_lt i.pos
  let ρ : TreeVertex d := treeRoot d
  have hρ_lt : ρ.length < 2 * (n + 1) := by
    simp only [ρ, treeRoot_def, List.length_nil]
    lia
  have hfun : (gameValue (d := d) (n + 1)) =
      fun ω ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun j : Fin d ↦ childCookie ω ρ j + gameValueAt (n + 1) ω (treeChild ρ j)) := by
    ext ω
    rw [gameValue_def, gameValueAt_def]
    simp only [gameValueAt_def]
    exact horizonGameValue_even_eq_sup hd (fun _ ↦ 0) ω hρ_lt (isEvenVertex_treeRoot d)
  rw [gameCdf_def, hfun]
  exact intCdf_sup_add_cookie_eq_phiOp hd (cookieMeasure d)
    (fun j ↦ measurable_childCookie ρ j)
    (fun j ↦ measurable_gameValueAt (n + 1) (treeChild ρ j))
    (iIndepFun_childCookie_gameValueAt (n + 1) ρ)
    (fun j ↦ indepFun_childCookie_gameValueAt (n + 1) ρ j)
    (fun j ↦ childCookie_prob_one_neg_one ρ j)
    (fun j ↦ oddChildGameCdf_eq d (n + 1) j i)

/-- Full-round distributional recursion: for $d \ge 1$, the CDF of $V_{n+1}$ is `psiOp d` applied
to the CDF of $V_n$. -/
theorem gameCdf_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    gameCdf d (n + 1) = psiOp d (gameCdf d n) := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [gameCdf_succ_eq_phiOp n i₀, oddChildGameCdf_succ n i₀, ← psiOp_def]

/-- Iterated distributional formula: for $d \ge 1$ and $n \ge 0$, `gameCdf d n` equals the $n$-th
iterate of `psiOp d` applied to `zeroIntCdf`. -/
theorem gameCdf_eq_iterate_psiOp {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    gameCdf d n = (psiOp d)^[n] zeroIntCdf := by
  induction n with
  | zero => exact gameCdf_zero d
  | succ m ih => rw [gameCdf_succ hd m, ih, Function.iterate_succ_apply']

private lemma prob_int_ge_eq_one_sub_le_sub_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℤ} (hZ : Measurable Z) (k : ℤ) :
    P.real {ω | k ≤ Z ω} = 1 - P.real {ω | Z ω ≤ k - 1} := by
  have hset : {ω | k ≤ Z ω} = {ω | Z ω ≤ k - 1}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff]
    lia
  have hm : MeasurableSet {ω | Z ω ≤ k - 1} := hZ (MeasurableSet.of_discrete (s := Iic (k - 1)))
  rw [hset, probReal_compl_eq_one_sub hm]

/-- One-round lower-tail recursion: for $d \ge 1$, $\mathbb{P}(V_{n+1} \le k)$ equals
`roundStepG d` applied to the lower-tail probabilities at $k - 2$, $k$, and $k + 2$. -/
theorem prob_gameValue_le_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : ℤ) :
    (cookieMeasure d).real {ω | gameValue (n + 1) ω ≤ k} =
      roundStepG d ((cookieMeasure d).real {ω | gameValue n ω ≤ k - 2})
        ((cookieMeasure d).real {ω | gameValue n ω ≤ k})
        ((cookieMeasure d).real {ω | gameValue n ω ≤ k + 2}) := by
  simpa only [gameCdf_apply] using
    (congrFun (gameCdf_succ hd n) k).trans (psiOp_apply_eq_roundStepG d (gameCdf d n) k)

/-- One-round upper-tail recursion: for $d \ge 1$, $\mathbb{P}(V_{n+1} \ge k)$ equals
`upperStepH d` applied to the upper-tail probabilities at $k - 2$, $k$, and $k + 2$. -/
theorem prob_le_gameValue_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : ℤ) :
    (cookieMeasure d).real {ω | k ≤ gameValue (n + 1) ω} =
      upperStepH d ((cookieMeasure d).real {ω | k - 2 ≤ gameValue n ω})
        ((cookieMeasure d).real {ω | k ≤ gameValue n ω})
        ((cookieMeasure d).real {ω | k + 2 ≤ gameValue n ω}) := by
  rw [prob_int_ge_eq_one_sub_le_sub_one (cookieMeasure d) (measurable_gameValue (n + 1)) k,
    prob_gameValue_le_succ hd n (k - 1), upperStepH_eq_one_sub_roundStepG]
  simp only [prob_int_ge_eq_one_sub_le_sub_one (cookieMeasure d) (measurable_gameValue n),
    sub_sub_cancel]
  rw [show k - 1 - 2 = k - 2 - 1 by ring, show k - 1 + 2 = k + 2 - 1 by ring]

/-! ### 2. Double-Exponential Tails from Tightness (Section 3.1) -/

private lemma probReal_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma probReal_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, probReal_le_one P s⟩

private lemma bddAbove_probReal_range {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : ι → Set Ω) :
    BddAbove (Set.range fun i ↦ P.real (f i)) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact probReal_le_one P (f i)⟩

/-- Uniform upper-tail supremum $p_k^+ := \sup_{n \ge 0} \mathbb{P}(V_n \ge 2k)$. -/
noncomputable def upperTailSup (d : ℕ) (k : ℤ) : ℝ :=
  ⨆ n : ℕ, (cookieMeasure d).real {ω | 2 * k ≤ gameValue n ω}

theorem upperTailSup_def (d : ℕ) (k : ℤ) :
    upperTailSup d k = ⨆ n : ℕ, (cookieMeasure d).real {ω | 2 * k ≤ gameValue n ω} := by rfl

/-- Uniform lower-tail supremum $p_k^- := \sup_{n \ge 0} \mathbb{P}(V_n \le 2k)$. -/
noncomputable def lowerTailSup (d : ℕ) (k : ℤ) : ℝ :=
  ⨆ n : ℕ, (cookieMeasure d).real {ω | gameValue n ω ≤ 2 * k}

theorem lowerTailSup_def (d : ℕ) (k : ℤ) :
    lowerTailSup d k = ⨆ n : ℕ, (cookieMeasure d).real {ω | gameValue n ω ≤ 2 * k} := by rfl

/-- Every individual upper-tail probability $\mathbb{P}(V_n \ge 2k)$ is bounded by
`upperTailSup d k`. -/
theorem prob_two_mul_le_gameValue_le_upperTailSup (d n : ℕ) (k : ℤ) :
    (cookieMeasure d).real {ω | 2 * k ≤ gameValue n ω} ≤ upperTailSup d k := by
  rw [upperTailSup_def]
  exact le_ciSup (f := fun m : ℕ ↦ (cookieMeasure d).real {ω | 2 * k ≤ gameValue m ω})
    (bddAbove_probReal_range (cookieMeasure d) _) n

/-- Every individual lower-tail probability $\mathbb{P}(V_n \le 2k)$ is bounded by
`lowerTailSup d k`. -/
theorem prob_gameValue_le_two_mul_le_lowerTailSup (d n : ℕ) (k : ℤ) :
    (cookieMeasure d).real {ω | gameValue n ω ≤ 2 * k} ≤ lowerTailSup d k := by
  rw [lowerTailSup_def]
  exact le_ciSup (f := fun m : ℕ ↦ (cookieMeasure d).real {ω | gameValue m ω ≤ 2 * k})
    (bddAbove_probReal_range (cookieMeasure d) _) n

/-- `upperTailSup d k` lies in `[0, 1]`. -/
theorem upperTailSup_mem_Icc (d : ℕ) (k : ℤ) : upperTailSup d k ∈ Icc (0 : ℝ) 1 := by
  exact ⟨le_trans measureReal_nonneg (prob_two_mul_le_gameValue_le_upperTailSup d 0 k),
    ciSup_le fun _ ↦ probReal_le_one (cookieMeasure d) _⟩

/-- `lowerTailSup d k` lies in `[0, 1]`. -/
theorem lowerTailSup_mem_Icc (d : ℕ) (k : ℤ) : lowerTailSup d k ∈ Icc (0 : ℝ) 1 := by
  exact ⟨le_trans measureReal_nonneg (prob_gameValue_le_two_mul_le_lowerTailSup d 0 k),
    ciSup_le fun _ ↦ probReal_le_one (cookieMeasure d) _⟩

/-- Antitonicity of `upperTailSup d` in the threshold `k`. -/
theorem upperTailSup_anti (d : ℕ) : Antitone (upperTailSup d) := by
  intro j k hjk
  refine ciSup_le fun n ↦ le_trans (measureReal_mono ?_)
    (prob_two_mul_le_gameValue_le_upperTailSup d n j)
  intro ω (hω : 2 * k ≤ gameValue n ω)
  change 2 * j ≤ gameValue n ω
  lia

/-- Monotonicity of `lowerTailSup d` in the threshold `k`. -/
theorem lowerTailSup_mono (d : ℕ) : Monotone (lowerTailSup d) := by
  intro j k hjk
  refine ciSup_le fun n ↦ le_trans (measureReal_mono ?_)
    (prob_gameValue_le_two_mul_le_lowerTailSup d n k)
  intro ω (hω : gameValue n ω ≤ 2 * j)
  change gameValue n ω ≤ 2 * k
  lia

private lemma two_mul_le_two_pow (d : ℕ) : 2 * (d : ℝ) ≤ (2 : ℝ) ^ d := by
  have hnat : 2 * d ≤ 2 ^ d := by
    induction d with
    | zero => simp
    | succ m ih =>
      rcases m with _ | m'
      · simp
      · have h2 : 2 ≤ 2 ^ (m' + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos m')
        calc 2 * (m' + 1 + 1) = 2 * (m' + 1) + 2 := by ring
          _ ≤ 2 ^ (m' + 1) + 2 ^ (m' + 1) := Nat.add_le_add ih h2
          _ = 2 ^ (m' + 1 + 1) := by rw [pow_succ]; ring
  exact_mod_cast hnat

private lemma upperTailSup_add_one_le {d : ℕ} (hd : 1 ≤ d) (j : ℤ) :
    upperTailSup d (j + 1) ≤ (d : ℝ) * (upperTailSup d j) ^ d := by
  by_cases hj : j ≤ 0
  · have h0 : (cookieMeasure d).real {ω | 2 * j ≤ gameValue 0 ω} = 1 := by
      have huniv : {ω : CookieSpace d | 2 * j ≤ gameValue 0 ω} = univ := by
        ext ω
        simp only [mem_ofPred_eq, gameValue_zero, mem_univ, iff_true]
        lia
      rw [huniv, probReal_univ]
    have hp1 : upperTailSup d j = 1 :=
      le_antisymm (upperTailSup_mem_Icc d j).2
        (h0 ▸ prob_two_mul_le_gameValue_le_upperTailSup d 0 j)
    rw [hp1, one_pow, mul_one]
    exact (upperTailSup_mem_Icc d (j + 1)).2.trans (by exact_mod_cast hd)
  · push Not at hj
    refine ciSup_le fun n ↦ ?_
    cases n with
    | zero =>
      have hempty : {ω : CookieSpace d | 2 * (j + 1) ≤ gameValue 0 ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, gameValue_zero, mem_empty_iff_false, iff_false]
        lia
      rw [hempty, measureReal_empty]
      exact mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (upperTailSup_mem_Icc d j).1 d)
    | succ n =>
      rw [prob_le_gameValue_succ hd n (2 * (j + 1)),
        show 2 * (j + 1) - 2 = 2 * j by ring,
        show 2 * (j + 1) + 2 = 2 * (j + 2) by ring]
      have h_le1 := prob_two_mul_le_gameValue_le_upperTailSup d n j
      have h_le2 := (prob_two_mul_le_gameValue_le_upperTailSup d n (j + 1)).trans
        (upperTailSup_anti d (show j ≤ j + 1 by lia))
      have h_le3 := (prob_two_mul_le_gameValue_le_upperTailSup d n (j + 2)).trans
        (upperTailSup_anti d (show j ≤ j + 2 by lia))
      exact (upperStepH_mono d
        (probReal_mem_Icc (cookieMeasure d) _) (probReal_mem_Icc (cookieMeasure d) _)
        (probReal_mem_Icc (cookieMeasure d) _)
        (upperTailSup_mem_Icc d j) (upperTailSup_mem_Icc d j) (upperTailSup_mem_Icc d j)
        h_le1 h_le2 h_le3).trans (upperStepH_diag_le d (upperTailSup_mem_Icc d j))

private lemma lowerTailSup_sub_one_le {d : ℕ} (hd : 1 ≤ d) (j : ℤ) :
    lowerTailSup d (j - 1) ≤ ((d : ℝ) * lowerTailSup d j) ^ d := by
  by_cases hj : 0 ≤ j
  · have h0 : (cookieMeasure d).real {ω | gameValue 0 ω ≤ 2 * j} = 1 := by
      have huniv : {ω : CookieSpace d | gameValue 0 ω ≤ 2 * j} = univ := by
        ext ω
        simp only [mem_ofPred_eq, gameValue_zero, mem_univ, iff_true]
        lia
      rw [huniv, probReal_univ]
    have hp1 : lowerTailSup d j = 1 :=
      le_antisymm (lowerTailSup_mem_Icc d j).2
        (h0 ▸ prob_gameValue_le_two_mul_le_lowerTailSup d 0 j)
    rw [hp1, mul_one]
    have hd_pow : (1 : ℝ) ≤ (d : ℝ) ^ d :=
      one_le_pow₀ (by exact_mod_cast hd)
    exact (lowerTailSup_mem_Icc d (j - 1)).2.trans hd_pow
  · push Not at hj
    refine ciSup_le fun n ↦ ?_
    cases n with
    | zero =>
      have hempty : {ω : CookieSpace d | gameValue 0 ω ≤ 2 * (j - 1)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, gameValue_zero, mem_empty_iff_false, iff_false]
        lia
      rw [hempty, measureReal_empty]
      exact pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (lowerTailSup_mem_Icc d j).1) d
    | succ n =>
      rw [prob_gameValue_le_succ hd n (2 * (j - 1)),
        show 2 * (j - 1) - 2 = 2 * (j - 2) by ring,
        show 2 * (j - 1) + 2 = 2 * j by ring]
      have h_le1 := (prob_gameValue_le_two_mul_le_lowerTailSup d n (j - 2)).trans
        (lowerTailSup_mono d (show j - 2 ≤ j by lia))
      have h_le2 := (prob_gameValue_le_two_mul_le_lowerTailSup d n (j - 1)).trans
        (lowerTailSup_mono d (show j - 1 ≤ j by lia))
      have h_le3 := prob_gameValue_le_two_mul_le_lowerTailSup d n j
      exact (roundStepG_mono d
        (probReal_mem_Icc (cookieMeasure d) _) (probReal_mem_Icc (cookieMeasure d) _)
        (probReal_mem_Icc (cookieMeasure d) _)
        (lowerTailSup_mem_Icc d j) (lowerTailSup_mem_Icc d j) (lowerTailSup_mem_Icc d j)
        h_le1 h_le2 h_le3).trans (roundStepG_diag_le d (lowerTailSup_mem_Icc d j))

/-- Super-exponential upper-tail decay: for $d \ge 2$, $m \in \mathbb{Z}$, and $k \ge 1$,
$p^+_{m+k} \le \frac{1}{2} (2 p^+_m)^{d^k}$. -/
theorem upperTailSup_add_le {d : ℕ} (hd : 2 ≤ d) (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    upperTailSup d (m + k) ≤ (1 / 2 : ℝ) * (2 * upperTailSup d m) ^ (d ^ k) := by
  have hd1 : 1 ≤ d := by lia
  have hstep_q : ∀ j : ℤ, 2 * upperTailSup d (j + 1) ≤ (2 * upperTailSup d j) ^ d := fun j ↦ by
    have h1 := upperTailSup_add_one_le hd1 j
    have h2 : (2 * (d : ℝ)) / (2 : ℝ) ^ d ≤ 1 :=
      (div_le_one (pow_pos (by norm_num) d)).mpr (two_mul_le_two_pow d)
    have hnn : 0 ≤ (2 * upperTailSup d j) ^ d :=
      pow_nonneg (mul_nonneg (by norm_num) (upperTailSup_mem_Icc d j).1) d
    calc 2 * upperTailSup d (j + 1)
      _ ≤ 2 * ((d : ℝ) * (upperTailSup d j) ^ d) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = ((2 * (d : ℝ)) / (2 : ℝ) ^ d) * (2 * upperTailSup d j) ^ d := by
          rw [mul_pow]; field_simp
      _ ≤ 1 * (2 * upperTailSup d j) ^ d := mul_le_mul_of_nonneg_right h2 hnn
      _ = (2 * upperTailSup d j) ^ d := one_mul _
  suffices hq : 2 * upperTailSup d (m + k) ≤ (2 * upperTailSup d m) ^ (d ^ k) by
    linarith
  refine Nat.le_induction ?_ ?_ k hk
  · simpa [pow_one] using hstep_q m
  · intro r _ ihr
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, pow_succ, pow_mul]
    exact (hstep_q (m + r)).trans
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) (upperTailSup_mem_Icc d (m + r)).1) ihr d)

/-- Super-exponential lower-tail decay: for $d \ge 2$, $m \in \mathbb{Z}$, and $k \ge 1$,
$p^-_{m-k} \le \frac{1}{2d} (2d p^-_m)^{d^k}$. -/
theorem lowerTailSup_sub_le {d : ℕ} (hd : 2 ≤ d) (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    lowerTailSup d (m - k) ≤
      (1 / (2 * (d : ℝ))) * (2 * (d : ℝ) * lowerTailSup d m) ^ (d ^ k) := by
  have hd1 : 1 ≤ d := by lia
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hstep_q : ∀ j : ℤ,
      2 * (d : ℝ) * lowerTailSup d (j - 1) ≤ (2 * (d : ℝ) * lowerTailSup d j) ^ d := fun j ↦ by
    have h1 := lowerTailSup_sub_one_le hd1 j
    have h2 : (2 * (d : ℝ)) / (2 : ℝ) ^ d ≤ 1 :=
      (div_le_one (pow_pos (by norm_num) d)).mpr (two_mul_le_two_pow d)
    have hnn : 0 ≤ (2 * (d : ℝ) * lowerTailSup d j) ^ d :=
      pow_nonneg (mul_nonneg h2d_pos.le (lowerTailSup_mem_Icc d j).1) d
    calc 2 * (d : ℝ) * lowerTailSup d (j - 1)
      _ ≤ 2 * (d : ℝ) * ((d : ℝ) * lowerTailSup d j) ^ d :=
          mul_le_mul_of_nonneg_left h1 h2d_pos.le
      _ = ((2 * (d : ℝ)) / (2 : ℝ) ^ d) * (2 * (d : ℝ) * lowerTailSup d j) ^ d := by
          rw [mul_pow, mul_pow, mul_pow]
          field_simp
      _ ≤ 1 * (2 * (d : ℝ) * lowerTailSup d j) ^ d := mul_le_mul_of_nonneg_right h2 hnn
      _ = (2 * (d : ℝ) * lowerTailSup d j) ^ d := one_mul _
  suffices hq : 2 * (d : ℝ) * lowerTailSup d (m - k) ≤
      (2 * (d : ℝ) * lowerTailSup d m) ^ (d ^ k) by
    have hdiv := (le_div_iff₀' h2d_pos).mpr hq
    rwa [div_eq_inv_mul, ← one_div] at hdiv
  refine Nat.le_induction ?_ ?_ k hk
  · simpa [pow_one] using hstep_q m
  · intro r _ ihr
    rw [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, pow_succ, pow_mul]
    exact (hstep_q (m - r)).trans
      (pow_le_pow_left₀ (mul_nonneg h2d_pos.le (lowerTailSup_mem_Icc d (m - r)).1) ihr d)

private lemma isProbMeasure_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → β} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Equivalence between tightness of the full sequence $\{V_n\}_{n \ge 0}$ and tightness of
$\{V_n\}_{n \ge 1}$ as real probability laws. -/
theorem isTightMeasureSet_gameValue_iff_one_le (d : ℕ) :
    IsTightMeasureSet
        (Set.range fun n : ℕ ↦ (cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ))) ↔
      IsTightMeasureSet
        (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
          (cookieMeasure d).map (fun ω ↦ (gameValue n.1 ω : ℝ))) := by
  let μ : ℕ → Measure ℝ := fun n ↦ (cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ))
  have hmeas0 : AEMeasurable (fun ω : CookieSpace d ↦ (gameValue 0 ω : ℝ)) (cookieMeasure d) :=
    (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp_aemeasurable
      (measurable_gameValue 0).aemeasurable
  let _ : IsProbabilityMeasure (μ 0) := isProbMeasure_map (cookieMeasure d) hmeas0
  constructor
  · intro h
    exact h.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n.1, rfl⟩)
  · intro h
    have hunion : Set.range μ = {μ 0} ∪ Set.range (fun n : {n : ℕ // 1 ≤ n} ↦ μ n.1) := by
      ext ν
      simp only [mem_range, mem_union, mem_singleton_iff, Subtype.exists]
      constructor
      · rintro ⟨n, rfl⟩
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact Or.inl rfl
        · exact Or.inr ⟨n, hn, rfl⟩
      · rintro (rfl | ⟨n, _, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨n, rfl⟩
    rw [hunion]
    exact (isTightMeasureSet_singleton (μ := μ 0)).union h

/-- If the laws of $\{V_n\}_{n \ge 0}$ are tight, then `upperTailSup d k → 0` as `k → +∞`. -/
theorem tendsto_upperTailSup_atTop_of_isTightMeasureSet {d : ℕ}
    (htight : IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ)))) :
    Tendsto (upperTailSup d) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨K, hK_comp, hK_le⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) (ENNReal.ofReal (ε / 2)) hε2
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  let M : ℤ := max 1 (⌈R⌉ + 1)
  refine eventually_atTop.mpr ⟨M, fun k hk ↦ ?_⟩
  have hle : upperTailSup d k ≤ ε / 2 := by
    refine ciSup_le fun n ↦ ?_
    let f : CookieSpace d → ℝ := fun ω ↦ (gameValue n ω : ℝ)
    have hf : Measurable f :=
      (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (measurable_gameValue n)
    have hsub : {ω : CookieSpace d | 2 * k ≤ gameValue n ω} ⊆ f ⁻¹' Kᶜ := by
      intro ω hω hkK
      have hnorm : |(gameValue n ω : ℝ)| ≤ R := by
        simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hR hkK)
      have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
      have hM1 : (1 : ℤ) ≤ M := le_max_left _ _
      have hM2 : ⌈R⌉ + 1 ≤ M := le_max_right _ _
      have h1 : (⌈R⌉ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM2
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have h3 : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h4 : 2 * (k : ℝ) ≤ (gameValue n ω : ℝ) := by exact_mod_cast hω
      linarith [(abs_le.mp hnorm).2]
    have hmeas_le : (cookieMeasure d) {ω | 2 * k ≤ gameValue n ω} ≤ ENNReal.ofReal (ε / 2) := by
      calc (cookieMeasure d) {ω | 2 * k ≤ gameValue n ω}
        _ ≤ (cookieMeasure d) (f ⁻¹' Kᶜ) := measure_mono hsub
        _ = ((cookieMeasure d).map f) Kᶜ :=
            (Measure.map_apply hf hK_comp.isClosed.measurableSet.compl).symm
        _ ≤ ENNReal.ofReal (ε / 2) := hK_le _ ⟨n, rfl⟩
    calc (cookieMeasure d).real {ω | 2 * k ≤ gameValue n ω}
      _ ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (upperTailSup_mem_Icc d k).1]
  linarith

/-- If the laws of $\{V_n\}_{n \ge 0}$ are tight, then `lowerTailSup d k → 0` as `k → -∞`. -/
theorem tendsto_lowerTailSup_atBot_of_isTightMeasureSet {d : ℕ}
    (htight : IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ)))) :
    Tendsto (lowerTailSup d) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨K, hK_comp, hK_le⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) (ENNReal.ofReal (ε / 2)) hε2
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  let M : ℤ := max 1 (⌈R⌉ + 1)
  refine eventually_atBot.mpr ⟨-M, fun k hk ↦ ?_⟩
  have hle : lowerTailSup d k ≤ ε / 2 := by
    refine ciSup_le fun n ↦ ?_
    let f : CookieSpace d → ℝ := fun ω ↦ (gameValue n ω : ℝ)
    have hf : Measurable f :=
      (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (measurable_gameValue n)
    have hsub : {ω : CookieSpace d | gameValue n ω ≤ 2 * k} ⊆ f ⁻¹' Kᶜ := by
      intro ω hω hkK
      have hnorm : |(gameValue n ω : ℝ)| ≤ R := by
        simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hR hkK)
      have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
      have hM1 : (1 : ℤ) ≤ M := le_max_left _ _
      have hM2 : ⌈R⌉ + 1 ≤ M := le_max_right _ _
      have h1 : (⌈R⌉ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM2
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have h3 : (k : ℝ) ≤ -(M : ℝ) := by exact_mod_cast hk
      have h4 : (gameValue n ω : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hω
      linarith [(abs_le.mp hnorm).1]
    have hmeas_le : (cookieMeasure d) {ω | gameValue n ω ≤ 2 * k} ≤ ENNReal.ofReal (ε / 2) := by
      calc (cookieMeasure d) {ω | gameValue n ω ≤ 2 * k}
        _ ≤ (cookieMeasure d) (f ⁻¹' Kᶜ) := measure_mono hsub
        _ = ((cookieMeasure d).map f) Kᶜ :=
            (Measure.map_apply hf hK_comp.isClosed.measurableSet.compl).symm
        _ ≤ ENNReal.ofReal (ε / 2) := hK_le _ ⟨n, rfl⟩
    calc (cookieMeasure d).real {ω | gameValue n ω ≤ 2 * k}
      _ ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lowerTailSup_mem_Icc d k).1]
  linarith

/-- **Double-exponential tails under tightness**: for $d \ge 2$, if the laws of $\{V_n\}_{n \ge 0}$
are tight, then there exists $c > 0$ such that
$\sup_n \mathbb{P}(|V_n| \ge 2k) \le e^{-c d^k}$ for all sufficiently large $k$. -/
theorem exists_double_exp_tail_of_isTightMeasureSet {d : ℕ} (hd : 2 ≤ d)
    (htight : IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      (⨆ n : ℕ, (cookieMeasure d).real {ω | (2 * k : ℤ) ≤ |gameValue n ω|}) ≤
        Real.exp (-c * (d : ℝ) ^ k) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hup := tendsto_upperTailSup_atTop_of_isTightMeasureSet htight
  have hlo := tendsto_lowerTailSup_atBot_of_isTightMeasureSet htight
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp <|
    hup.eventually (gt_mem_nhds (show 0 < Real.exp (-1) / 2 by positivity))
  obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp <|
    hlo.eventually (gt_mem_nhds (show 0 < Real.exp (-1) / (2 * (d : ℝ)) by positivity))
  let m : ℕ := max 1 (max (Int.toNat M₁) (Int.toNat (-M₂)))
  have hm_up : 2 * upperTailSup d (m : ℤ) ≤ Real.exp (-1) := by
    have hlt := hM₁ (m : ℤ) (by dsimp [m]; lia)
    linarith
  have hm_lo : 2 * (d : ℝ) * lowerTailSup d (-(m : ℤ)) ≤ Real.exp (-1) := by
    have hlt := hM₂ (-(m : ℤ)) (by dsimp [m]; lia)
    have hpos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    exact (lt_div_iff₀' hpos).mp hlt |>.le
  let c : ℝ := ((d : ℝ) ^ m)⁻¹
  refine ⟨c, by positivity, eventually_atTop.mpr ⟨m + 1, fun k hk ↦ ?_⟩⟩
  let r : ℕ := k - m
  have hr : 1 ≤ r := by dsimp [r]; lia
  have hkm : m + r = k := Nat.add_sub_of_le (by lia)
  have hexp_eq : (Real.exp (-1)) ^ (d ^ r) = Real.exp (-c * (d : ℝ) ^ k) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [c]
    rw [← hkm, pow_add, Nat.cast_pow]
    field_simp
  have hup_k : upperTailSup d (k : ℤ) ≤ (1 / 2 : ℝ) * Real.exp (-c * (d : ℝ) ^ k) := by
    have hk_eq : (k : ℤ) = (m : ℤ) + (r : ℤ) := by lia
    rw [hk_eq]
    calc upperTailSup d ((m : ℤ) + r)
      _ ≤ (1 / 2 : ℝ) * (2 * upperTailSup d m) ^ (d ^ r) := upperTailSup_add_le hd m hr
      _ ≤ (1 / 2 : ℝ) * (Real.exp (-1)) ^ (d ^ r) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (by norm_num) (upperTailSup_mem_Icc d m).1) hm_up _)
            (by norm_num)
      _ = (1 / 2 : ℝ) * Real.exp (-c * (d : ℝ) ^ k) := by rw [hexp_eq]
  have hlo_k : lowerTailSup d (-(k : ℤ)) ≤
      (1 / (2 * (d : ℝ))) * Real.exp (-c * (d : ℝ) ^ k) := by
    have hk_eq : -(k : ℤ) = -(m : ℤ) - (r : ℤ) := by lia
    rw [hk_eq]
    calc lowerTailSup d (-(m : ℤ) - r)
      _ ≤ (1 / (2 * (d : ℝ))) * (2 * (d : ℝ) * lowerTailSup d (-m)) ^ (d ^ r) :=
          lowerTailSup_sub_le hd (-m) hr
      _ ≤ (1 / (2 * (d : ℝ))) * (Real.exp (-1)) ^ (d ^ r) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀
              (mul_nonneg (by positivity) (lowerTailSup_mem_Icc d (-m)).1) hm_lo _)
            (by positivity)
      _ = (1 / (2 * (d : ℝ))) * Real.exp (-c * (d : ℝ) ^ k) := by rw [hexp_eq]
  have hcoeff : (1 / 2 : ℝ) + 1 / (2 * (d : ℝ)) ≤ 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hdiv : 1 / (2 * (d : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ciSup_le fun n ↦ ?_
  have hsub : {ω : CookieSpace d | (2 * k : ℤ) ≤ |gameValue n ω|} ⊆
      {ω | 2 * (k : ℤ) ≤ gameValue n ω} ∪ {ω | gameValue n ω ≤ 2 * (-(k : ℤ))} := by
    intro ω hω
    rcases le_abs.mp (mem_ofPred.mp hω) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by simp only [mem_ofPred_eq]; lia)
  calc (cookieMeasure d).real {ω | (2 * k : ℤ) ≤ |gameValue n ω|}
    _ ≤ (cookieMeasure d).real
          ({ω | 2 * (k : ℤ) ≤ gameValue n ω} ∪ {ω | gameValue n ω ≤ 2 * (-(k : ℤ))}) :=
        measureReal_mono hsub
    _ ≤ (cookieMeasure d).real {ω | 2 * (k : ℤ) ≤ gameValue n ω} +
          (cookieMeasure d).real {ω | gameValue n ω ≤ 2 * (-(k : ℤ))} :=
        measureReal_union_le _ _
    _ ≤ upperTailSup d (k : ℤ) + lowerTailSup d (-(k : ℤ)) :=
        add_le_add (prob_two_mul_le_gameValue_le_upperTailSup d n k)
          (prob_gameValue_le_two_mul_le_lowerTailSup d n (-k))
    _ ≤ ((1 / 2 : ℝ) + 1 / (2 * (d : ℝ))) * Real.exp (-c * (d : ℝ) ^ k) := by
        linarith
    _ ≤ 1 * Real.exp (-c * (d : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = Real.exp (-c * (d : ℝ) ^ k) := one_mul _

/-- Pointwise form of `exists_double_exp_tail_of_isTightMeasureSet`: under tightness for $d \ge 2$,
there exists $c > 0$ such that for all sufficiently large $k$ and every $n \ge 0$,
$\mathbb{P}(|V_n| \ge 2k) \le e^{-c d^k}$. -/
theorem exists_double_exp_tail_forall_of_isTightMeasureSet {d : ℕ} (hd : 2 ≤ d)
    (htight : IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      (cookieMeasure d).real {ω | (2 * k : ℤ) ≤ |gameValue n ω|} ≤
        Real.exp (-c * (d : ℝ) ^ k) := by
  obtain ⟨c, hc, hev⟩ := exists_double_exp_tail_of_isTightMeasureSet hd htight
  refine ⟨c, hc, hev.mono fun k hk n ↦ ?_⟩
  exact (le_ciSup (bddAbove_probReal_range (cookieMeasure d) _) n).trans hk

/-! ### 3. Skew-Symmetry and Tightness for $d = 2$ (Section 3.2) -/

/-- **Child-root $\pm 1$ symmetry relation**: for $n \ge 1$ and any child $u$ of the root $\rho$,
there exists a measurable random variable $\xi : \Omega \to \mathbb{Z}$ taking values in
$\{+1, -1\}$ everywhere such that $V_n \stackrel{d}{=} -V_n(u) + \xi$. -/
theorem exists_pm_one_symmetry_relation {d n : ℕ} (hn : 1 ≤ n) (i : Fin d) :
    ∃ ξ : CookieSpace d → ℤ, Measurable ξ ∧ (∀ ω, ξ ω = 1 ∨ ξ ω = -1) ∧
      IdentDistrib (gameValue (d := d) n)
        (fun ω ↦ -gameValueAt n ω (treeChild (treeRoot d) i) + ξ ω)
        (cookieMeasure d) (cookieMeasure d) := by
  have hd : 1 ≤ d := Nat.one_le_of_lt i.pos
  let u : TreeVertex d := treeChild (treeRoot d) i
  let δ : CookieSpace d → ℤ := fun ω ↦ gameValueAt n ω u - oddHorizonGameValueAt n ω u
  let clamp : ℤ → ℤ := fun z ↦ if z = 1 ∨ z = -1 then z else 1
  let ξ : CookieSpace d → ℤ := clamp ∘ δ
  have hδ_meas : Measurable δ :=
    (measurable_gameValueAt n u).sub (measurable_oddHorizonGameValueAt n u)
  have hξ_meas : Measurable ξ := (Measurable.of_discrete (f := clamp)).comp hδ_meas
  have hξ_pm : ∀ ω, ξ ω = 1 ∨ ξ ω = -1 := fun ω ↦ by
    dsimp [ξ, clamp]
    split_ifs with h
    · exact h
    · exact Or.inl rfl
  have hae_eq : (fun ω ↦ -oddHorizonGameValueAt n ω u) =ᵐ[cookieMeasure d]
      fun ω ↦ -gameValueAt n ω u + ξ ω := by
    filter_upwards [ae_forall_isCookieVal_edgeCookie d] with ω hω
    have hu_len : u.length = 1 := by simp [u, treeChild_def, treeRoot_def]
    have h1 : ¬ Even (gameValueAt n ω u) := by
      rw [even_gameValueAt_iff hd n hω (by lia), hu_len]
      decide
    have h2 : Even (oddHorizonGameValueAt n ω u) := by
      rw [even_oddHorizonGameValueAt_iff hd n hω (by lia), hu_len]
      decide
    have habs := abs_oddHorizonGameValueAt_sub_gameValueAt_le_one hd n hω u
    have hδ_not_zero : δ ω ≠ 0 := by
      intro h0
      have heq : gameValueAt n ω u = oddHorizonGameValueAt n ω u := sub_eq_zero.mp h0
      exact h1 (heq ▸ h2)
    have hδ_pm : δ ω = 1 ∨ δ ω = -1 := by
      have hb := abs_le.mp habs
      dsimp [δ] at hδ_not_zero ⊢
      lia
    have hξ_eq : ξ ω = δ ω := by
      dsimp [ξ, clamp]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hδ_pm).elim
    dsimp [δ] at hξ_eq
    lia
  have hid_neg := (identDistrib_oddHorizonGameValueAt_child_neg_gameValue n i).symm.comp
    (measurable_neg : Measurable (Neg.neg : ℤ → ℤ))
  have hid_root : IdentDistrib (gameValue (d := d) n)
      (fun ω ↦ -oddHorizonGameValueAt n ω u) (cookieMeasure d) (cookieMeasure d) := by
    simpa [Function.comp_def] using hid_neg
  refine ⟨ξ, hξ_meas, hξ_pm, hid_root.trans ?_⟩
  exact IdentDistrib.of_ae_eq (measurable_oddHorizonGameValueAt n u).neg.aemeasurable hae_eq

/-- The golden-ratio conjugate $\alpha = (\sqrt{5} - 1) / 2$. -/
noncomputable def goldenRatioConj : ℝ := (Real.sqrt 5 - 1) / 2

theorem goldenRatioConj_def : goldenRatioConj = (Real.sqrt 5 - 1) / 2 := by rfl

/-- **Golden-ratio upper bound for $d = 2$**: for every $n \ge 0$,
$\mathbb{P}(V_n \ge 2) \le (\sqrt{5} - 1) / 2$. -/
theorem prob_two_le_gameValue_two_le_goldenRatio (n : ℕ) :
    (cookieMeasure 2).real {ω | 2 ≤ gameValue n ω} ≤ (Real.sqrt 5 - 1) / 2 := by
  have hs5 : (Real.sqrt 5) ^ (2 : ℕ) = 5 := Real.sq_sqrt (by norm_num)
  have hs5_ge : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  cases n with
  | zero =>
    have hempty : {ω : CookieSpace 2 | 2 ≤ gameValue 0 ω} = ∅ := by
      ext ω
      simp
    rw [hempty, measureReal_empty]
    linarith
  | succ m =>
    let p : ℝ := (cookieMeasure 2).real {ω | 2 ≤ gameValue (m + 1) ω}
    have hp_nn : 0 ≤ p := measureReal_nonneg
    let i₀ : Fin 2 := 0
    let u : TreeVertex 2 := treeChild (treeRoot 2) i₀
    obtain ⟨ξ, _, hξ_pm, hident⟩ := exists_pm_one_symmetry_relation (d := 2) (Nat.succ_pos m) i₀
    have hp_eq : p = (cookieMeasure 2).real {ω | 2 ≤ -gameValueAt (m + 1) ω u + ξ ω} := by
      dsimp [p]
      rw [measureReal_def, measureReal_def]
      congr 1
      exact hident.measure_mem_eq (MeasurableSet.of_discrete (s := Ici (2 : ℤ)))
    have hp_le_cdf : p ≤ oddChildGameCdf 2 (m + 1) i₀ (-1) := by
      rw [hp_eq, oddChildGameCdf_apply]
      refine measureReal_mono fun ω hω ↦ ?_
      change gameValueAt (m + 1) ω u ≤ -1
      have h2 : 2 ≤ -gameValueAt (m + 1) ω u + ξ ω := hω
      rcases hξ_pm ω with h1 | hm1 <;> lia
    have hone_sub_p : 1 - p = gameCdf 2 (m + 1) 0 := by
      have hp1 := prob_int_ge_eq_one_sub_le_sub_one (cookieMeasure 2)
        (measurable_gameValue (m + 1)) 2
      have hev := (isEvenIntCdf_gameCdf (by decide : 1 ≤ 2) (m + 1)).apply_two_mul_add_one 0
      dsimp [p]
      rw [hp1, show (2 : ℤ) - 1 = 1 by ring, ← gameCdf_apply, show (1 : ℤ) = 2 * 0 + 1 by ring,
        hev, mul_zero]
      ring
    have hcdf_mono : oddChildGameCdf 2 (m + 1) i₀ (-1) ≤ oddChildGameCdf 2 (m + 1) i₀ 1 :=
      (isIntCdf_oddChildGameCdf 2 (m + 1) i₀).monotone (by decide)
    have hsq_le : p ^ (2 : ℕ) ≤ 1 - p := by
      rw [hone_sub_p, gameCdf_succ_eq_phiOp m i₀, phiOp_apply, zero_sub, zero_add]
      have havg : oddChildGameCdf 2 (m + 1) i₀ (-1) ≤
          (oddChildGameCdf 2 (m + 1) i₀ (-1) + oddChildGameCdf 2 (m + 1) i₀ 1) / 2 := by
        linarith
      exact (pow_le_pow_left₀ hp_nn hp_le_cdf 2).trans
        (pow_le_pow_left₀ ((isIntCdf_oddChildGameCdf 2 (m + 1) i₀).nonneg (-1)) havg 2)
    change p ≤ (Real.sqrt 5 - 1) / 2
    nlinarith

/-- **Skew-symmetry stochastic dominance** ($V_n \ge_{\mathrm{st}} -V_n - 2$): for $d \ge 1$ and
every $n \ge 0$, the real cumulative distribution function of $V_n$ lies pointwise at or below that
of $-V_n - 2$. -/
theorem cdf_gameValue_le_cdf_neg_gameValue_sub_two {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : ℝ) :
    cdf ((cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ))) x ≤
      cdf ((cookieMeasure d).map (fun ω ↦ ((-gameValue n ω - 2 : ℤ) : ℝ))) x := by
  let fY : CookieSpace d → ℝ := fun ω ↦ (gameValue n ω : ℝ)
  let fZ : CookieSpace d → ℝ := fun ω ↦ ((-gameValue n ω - 2 : ℤ) : ℝ)
  have hfY : Measurable fY :=
    (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (measurable_gameValue n)
  have hfZ : Measurable fZ :=
    (Measurable.of_discrete (f := fun z : ℤ ↦ ((z - 2 : ℤ) : ℝ))).comp
      (measurable_gameValue n).neg
  have hlawY : HasLaw fY ((cookieMeasure d).map fY) (cookieMeasure d) :=
    ⟨hfY.aemeasurable, rfl⟩
  cases n with
  | zero =>
    have hlawZ : HasLaw fZ ((cookieMeasure d).map fZ) (cookieMeasure d) :=
      ⟨hfZ.aemeasurable, rfl⟩
    refine hlawZ.cdf_le_of_ae_le hlawY (Filter.Eventually.of_forall fun ω ↦ ?_) x
    simp [fY, fZ]
  | succ m =>
    let i₀ : Fin d := ⟨0, hd⟩
    let u : TreeVertex d := treeChild (treeRoot d) i₀
    let fX : CookieSpace d → ℝ := fun ω ↦ ((oddHorizonGameValueAt (m + 1) ω u - 2 : ℤ) : ℝ)
    have hfX : Measurable fX :=
      (Measurable.of_discrete (f := fun z : ℤ ↦ ((z - 2 : ℤ) : ℝ))).comp
        (measurable_oddHorizonGameValueAt (m + 1) u)
    have hid := (identDistrib_oddHorizonGameValueAt_child_neg_gameValue (m + 1) i₀).comp
      (Measurable.of_discrete (f := fun z : ℤ ↦ ((z - 2 : ℤ) : ℝ)))
    have hlawX : HasLaw fX ((cookieMeasure d).map fZ) (cookieMeasure d) :=
      ⟨hfX.aemeasurable, hid.map_eq⟩
    refine hlawX.cdf_le_of_ae_le hlawY ?_ x
    filter_upwards [ae_forall_isCookieVal_edgeCookie d] with ω hω
    have hroot_lt : (treeRoot d).length < 2 * (m + 1) := by
      simp [treeRoot_def]
    have hroot_ge : childCookie ω (treeRoot d) i₀ + gameValueAt (m + 1) ω u ≤
        gameValue (m + 1) ω := by
      rw [gameValue_def, gameValueAt_def (n := m + 1) ω (treeRoot d),
        gameValueAt_def (n := m + 1) ω u,
        horizonGameValue_even_eq_sup hd (fun _ ↦ 0) ω hroot_lt (isEvenVertex_treeRoot d)]
      exact Finset.le_sup'
        (fun j : Fin d ↦ childCookie ω (treeRoot d) j +
          horizonGameValue (fun _ ↦ 0) (2 * (m + 1)) ω (treeChild (treeRoot d) j))
        (Finset.mem_univ i₀)
    have hcook : -1 ≤ childCookie ω (treeRoot d) i₀ := by
      rw [← edgeCookie_treeChild_eq_childCookie]
      rcases (isCookieVal_def _).mp (hω u) with h1 | hm1
      · rw [h1]; lia
      · rw [hm1]
    have habs := abs_oddHorizonGameValueAt_sub_gameValueAt_le_one hd (m + 1) hω u
    have h_int : oddHorizonGameValueAt (m + 1) ω u - 2 ≤ gameValue (m + 1) ω := by
      have hb := abs_le.mp habs
      lia
    exact Int.cast_le.mpr h_int

/-- Ordered coupling form of `cdf_gameValue_le_cdf_neg_gameValue_sub_two`: for $d \ge 1$ and
$n \ge 0$, there exists a coupling of the real laws of $-V_n - 2$ and $V_n$ supported almost surely
on ordered pairs $\{(x, y) \mid x \le y\}$. -/
theorem exists_isCoupling_neg_gameValue_sub_two_le_gameValue {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ π : Measure (ℝ × ℝ),
      TauCeti.IsCoupling π
        ((cookieMeasure d).map (fun ω ↦ ((-gameValue n ω - 2 : ℤ) : ℝ)))
        ((cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ))) ∧
      ∀ᵐ z ∂π, z.1 ≤ z.2 := by
  have hfY : AEMeasurable (fun ω : CookieSpace d ↦ (gameValue n ω : ℝ)) (cookieMeasure d) :=
    (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp_aemeasurable
      (measurable_gameValue n).aemeasurable
  have hfZ : AEMeasurable (fun ω : CookieSpace d ↦ ((-gameValue n ω - 2 : ℤ) : ℝ))
      (cookieMeasure d) :=
    (Measurable.of_discrete (f := fun z : ℤ ↦ ((z - 2 : ℤ) : ℝ))).comp_aemeasurable
      (measurable_gameValue n).neg.aemeasurable
  let _ : IsProbabilityMeasure ((cookieMeasure d).map (fun ω ↦ (gameValue n ω : ℝ))) :=
    isProbMeasure_map (cookieMeasure d) hfY
  let _ : IsProbabilityMeasure ((cookieMeasure d).map (fun ω ↦ ((-gameValue n ω - 2 : ℤ) : ℝ))) :=
    isProbMeasure_map (cookieMeasure d) hfZ
  exact (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le _ _).mpr
    (cdf_gameValue_le_cdf_neg_gameValue_sub_two hd n)

/-- Integer tail comparison from skew-symmetry: for $d \ge 1$, $n \ge 0$, and $k \in \mathbb{Z}$,
$\mathbb{P}(V_n \le -2k - 2) \le \mathbb{P}(V_n \ge 2k)$. -/
theorem prob_gameValue_le_neg_sub_two {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : ℤ) :
    (cookieMeasure d).real {ω | gameValue n ω ≤ -2 * k - 2} ≤
      (cookieMeasure d).real {ω | 2 * k ≤ gameValue n ω} := by
  have hcdf := cdf_gameValue_le_cdf_neg_gameValue_sub_two hd n ((-2 * k - 2 : ℤ) : ℝ)
  have hmZ : AEMeasurable (fun ω : CookieSpace d ↦ -gameValue n ω - 2) (cookieMeasure d) :=
    ((measurable_gameValue n).neg.sub_const 2).aemeasurable
  rw [cdf_map_intCast_comp_eq_intCdf (cookieMeasure d) (measurable_gameValue n).aemeasurable,
    cdf_map_intCast_comp_eq_intCdf (cookieMeasure d) hmZ,
    intCdf_apply, intCdf_apply] at hcdf
  have hset : {ω : CookieSpace d | -gameValue n ω - 2 ≤ -2 * k - 2} =
      {ω : CookieSpace d | 2 * k ≤ gameValue n ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    lia
  rwa [hset] at hcdf

private lemma upperStepH_two_geom_le {x : ℝ} (hx0 : 0 ≤ x)
    (hxα : x ≤ (Real.sqrt 5 - 1) / 2) :
    upperStepH 2 x ((Real.sqrt 5)⁻¹ * x) ((Real.sqrt 5)⁻¹ * x) ≤ (Real.sqrt 5)⁻¹ * x := by
  let s : ℝ := Real.sqrt 5
  let β : ℝ := s⁻¹
  let α : ℝ := (s - 1) / 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ (2 : ℕ) = 5 := Real.sq_sqrt (by norm_num)
  have hcoeff_id : ((1 / 4 : ℝ) * (1 + β) ^ (2 : ℕ) + β ^ (2 : ℕ)) * α = β := by
    dsimp [β, α]
    field_simp [hs_ne]
    nlinarith [hs_sq]
  have hcoeff_pos : 0 ≤ (1 / 4 : ℝ) * (1 + β) ^ (2 : ℕ) + β ^ (2 : ℕ) := by positivity
  have hcx_le : ((1 / 4 : ℝ) * (1 + β) ^ (2 : ℕ) + β ^ (2 : ℕ)) * x ≤ β :=
    (mul_le_mul_of_nonneg_left hxα hcoeff_pos).trans_eq hcoeff_id
  let A : ℝ := (1 / 2 : ℝ) * ((x + β * x) / 2) ^ (2 : ℕ) +
    (1 / 2 : ℝ) * ((β * x + β * x) / 2) ^ (2 : ℕ)
  have h2A : 2 * A = ((1 / 4 : ℝ) * (1 + β) ^ (2 : ℕ) + β ^ (2 : ℕ)) * x ^ (2 : ℕ) := by
    dsimp [A]
    ring
  calc upperStepH 2 x (β * x) (β * x)
    _ = 2 * A - A ^ (2 : ℕ) := by
        rw [upperStepH_def]
        dsimp [A]
        ring
    _ ≤ 2 * A := by nlinarith [sq_nonneg A]
    _ = (((1 / 4 : ℝ) * (1 + β) ^ (2 : ℕ) + β ^ (2 : ℕ)) * x) * x := by
        rw [h2A]
        ring
    _ ≤ β * x := mul_le_mul_of_nonneg_right hcx_le hx0

/-- **Geometric upper-tail bound for $d = 2$**: for every $n \ge 0$ and $k \ge 1$,
$\mathbb{P}(V_n \ge 2k) \le \frac{\sqrt{5} - 1}{2} \cdot (\sqrt{5})^{-(k - 1)}$. -/
theorem prob_two_mul_le_gameValue_two_le (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (cookieMeasure 2).real {ω | (2 * k : ℤ) ≤ gameValue n ω} ≤
      ((Real.sqrt 5 - 1) / 2) * ((Real.sqrt 5)⁻¹) ^ (k - 1) := by
  let α : ℝ := (Real.sqrt 5 - 1) / 2
  let β : ℝ := (Real.sqrt 5)⁻¹
  let p : ℕ → ℝ := fun j ↦ α * β ^ (j - 1)
  have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lt3 : Real.sqrt 5 < 3 := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by norm_num
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt1 : α < 1 := by dsimp [α]; linarith
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβ_le1 : β ≤ 1 := by
    dsimp [β]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hp_le_α : ∀ j : ℕ, p j ≤ α := fun j ↦ by
    dsimp [p]
    exact mul_le_of_le_one_right hα_pos.le (pow_le_one₀ hβ_pos.le hβ_le1)
  have hp_Icc : ∀ j : ℕ, p j ∈ Icc (0 : ℝ) 1 := fun j ↦
    ⟨mul_nonneg hα_pos.le (pow_nonneg hβ_pos.le _), (hp_le_α j).trans hα_lt1.le⟩
  change (cookieMeasure 2).real {ω | (2 * k : ℤ) ≤ gameValue n ω} ≤ p k
  induction n generalizing k with
  | zero =>
    have hempty : {ω : CookieSpace 2 | (2 * k : ℤ) ≤ gameValue 0 ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, gameValue_zero, mem_empty_iff_false, iff_false]
      lia
    rw [hempty, measureReal_empty]
    exact (hp_Icc k).1
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simpa [p] using prob_two_le_gameValue_two_le_goldenRatio (m + 1)
    · have hk1 : 1 ≤ k - 1 := by lia
      have hk_succ : 1 ≤ k + 1 := by lia
      have hrec := prob_le_gameValue_succ (by decide : 1 ≤ 2) m (2 * (k : ℤ))
      have hcast1 : (2 * (k : ℤ) - 2 : ℤ) = (2 * ((k - 1 : ℕ) : ℤ)) := by lia
      have hcast2 : (2 * (k : ℤ) + 2 : ℤ) = (2 * ((k + 1 : ℕ) : ℤ)) := by lia
      rw [hcast1, hcast2] at hrec
      have hp_k : p k = β * p (k - 1) := by
        dsimp [p]
        have hexp : k - 1 = (k - 1 - 1) + 1 := by lia
        conv_lhs => rw [hexp, pow_succ]
        ring
      have hp_k1_le : p (k + 1) ≤ p k := by
        dsimp [p]
        have hexp : k = (k - 1) + 1 := by lia
        conv_lhs => rw [hexp, pow_succ]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg hβ_pos.le _) hβ_le1) hα_pos.le
      calc (cookieMeasure 2).real {ω | (2 * k : ℤ) ≤ gameValue (m + 1) ω}
        _ = upperStepH 2
              ((cookieMeasure 2).real {ω | (2 * (k - 1 : ℕ) : ℤ) ≤ gameValue m ω})
              ((cookieMeasure 2).real {ω | (2 * k : ℤ) ≤ gameValue m ω})
              ((cookieMeasure 2).real {ω | (2 * (k + 1 : ℕ) : ℤ) ≤ gameValue m ω}) := hrec
        _ ≤ upperStepH 2 (p (k - 1)) (p k) (p k) :=
            upperStepH_mono 2
              (probReal_mem_Icc (cookieMeasure 2) _) (probReal_mem_Icc (cookieMeasure 2) _)
              (probReal_mem_Icc (cookieMeasure 2) _)
              (hp_Icc (k - 1)) (hp_Icc k) (hp_Icc k)
              (ih hk1) (ih hk) ((ih hk_succ).trans hp_k1_le)
        _ = upperStepH 2 (p (k - 1)) (β * p (k - 1)) (β * p (k - 1)) := by rw [hp_k]
        _ ≤ β * p (k - 1) := upperStepH_two_geom_le (hp_Icc (k - 1)).1 (hp_le_α (k - 1))
        _ = p k := hp_k.symm

/-- **Tightness of the noisy min-max game for $d = 2$**: the family of real probability laws of
$\{V_n\}_{n \ge 0}$ on the binary tree is tight. -/
theorem isTightMeasureSet_gameValue_two :
    IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (cookieMeasure 2).map (fun ω ↦ (gameValue n ω : ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    let α : ℝ := (Real.sqrt 5 - 1) / 2
    let β : ℝ := (Real.sqrt 5)⁻¹
    have hs5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hβ_lt1 : β < 1 := inv_lt_one_of_one_lt₀ hs5_gt1
    have hβ_nn : 0 ≤ β := by dsimp [β]; positivity
    have hlim : Tendsto (fun m : ℕ ↦ α * β ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := α)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ_nn hβ_lt1)
    obtain ⟨m, hm⟩ := eventually_atTop.mp <|
      hlim.eventually (gt_mem_nhds (half_pos hε_pos))
    let k : ℕ := m + 1
    have hk : 1 ≤ k := Nat.succ_pos m
    have hpk_le : α * β ^ (k - 1) ≤ ε.toReal / 2 := (hm m le_rfl).le
    let K : Set ℝ := Icc (-(2 * (k : ℝ) + 2)) (2 * (k : ℝ) + 2)
    refine ⟨K, isCompact_Icc, ?_⟩
    rintro ν ⟨n, rfl⟩
    let f : CookieSpace 2 → ℝ := fun ω ↦ (gameValue n ω : ℝ)
    have hf : Measurable f :=
      (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (measurable_gameValue n)
    rw [Measure.map_apply hf isClosed_Icc.measurableSet.compl]
    have hsub : f ⁻¹' Kᶜ ⊆
        {ω : CookieSpace 2 | (2 * k : ℤ) ≤ gameValue n ω} ∪
          {ω : CookieSpace 2 | gameValue n ω ≤ -2 * (k : ℤ) - 2} := by
      intro ω hω
      simp only [K, mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hω
      rcases hω with hlt | hgt
      · right
        change gameValue n ω ≤ -2 * (k : ℤ) - 2
        have hlt' : (gameValue n ω : ℝ) < -(2 * (k : ℝ) + 2) := hlt
        have hlt_int : gameValue n ω < -(2 * (k : ℤ) + 2) := by exact_mod_cast hlt'
        lia
      · left
        change (2 * k : ℤ) ≤ gameValue n ω
        have hgt' : 2 * (k : ℝ) < (gameValue n ω : ℝ) := by linarith
        have hgt_int : (2 * k : ℤ) < gameValue n ω := by exact_mod_cast hgt'
        lia
    have hreal_le : (cookieMeasure 2).real (f ⁻¹' Kᶜ) ≤ ε.toReal := by
      have h1 : (cookieMeasure 2).real {ω | (2 * k : ℤ) ≤ gameValue n ω} ≤ ε.toReal / 2 :=
        (prob_two_mul_le_gameValue_two_le n hk).trans hpk_le
      have h2 : (cookieMeasure 2).real {ω | gameValue n ω ≤ -2 * (k : ℤ) - 2} ≤ ε.toReal / 2 :=
        (prob_gameValue_le_neg_sub_two (by decide : 1 ≤ 2) n k).trans h1
      calc (cookieMeasure 2).real (f ⁻¹' Kᶜ)
        _ ≤ (cookieMeasure 2).real
              ({ω | (2 * k : ℤ) ≤ gameValue n ω} ∪
                {ω | gameValue n ω ≤ -2 * (k : ℤ) - 2}) := measureReal_mono hsub
        _ ≤ (cookieMeasure 2).real {ω | (2 * k : ℤ) ≤ gameValue n ω} +
              (cookieMeasure 2).real {ω | gameValue n ω ≤ -2 * (k : ℤ) - 2} :=
            measureReal_union_le _ _
        _ ≤ ε.toReal / 2 + ε.toReal / 2 := add_le_add h1 h2
        _ = ε.toReal := add_halves _
    calc (cookieMeasure 2) (f ⁻¹' Kᶜ)
      _ = ENNReal.ofReal ((cookieMeasure 2).real (f ⁻¹' Kᶜ)) := (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hreal_le
      _ = ε := ENNReal.ofReal_toReal hε_top

/-- Tightness of $\{V_n\}_{n \ge 1}$ for $d = 2$. -/
theorem isTightMeasureSet_gameValue_two_one_le :
    IsTightMeasureSet
      (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
        (cookieMeasure 2).map (fun ω ↦ (gameValue n.1 ω : ℝ))) :=
  (isTightMeasureSet_gameValue_iff_one_le 2).mp isTightMeasureSet_gameValue_two

/-- **Unconditional double-exponential tail decay for $d = 2$**: there exists $c > 0$ such that
$\sup_n \mathbb{P}(|V_n| \ge 2k) \le e^{-c \cdot 2^k}$ for all sufficiently large $k$. -/
theorem exists_double_exp_tail_gameValue_two :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      (⨆ n : ℕ, (cookieMeasure 2).real {ω | (2 * k : ℤ) ≤ |gameValue n ω|}) ≤
        Real.exp (-c * (2 : ℝ) ^ k) := by
  simpa using exists_double_exp_tail_of_isTightMeasureSet (by decide : 2 ≤ 2)
    isTightMeasureSet_gameValue_two

end Papers.arxiv_2605_11539
