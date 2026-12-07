module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15532.NewtonSliding

/-!
# Order of Distance and Distant Sliding Invariance (Subsection 2.1, Eq. (3) & Lemma 2.3)

Formalizes Equation (3) (`\label{order-distance}`) and Lemma 2.3 (`\label{distant-sliding}`)
of Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation Łojasiewicz exponents of real analytic
sets in the real plane* (`arXiv:2603.15532v2`, lines 179–196):

1. **Order of distance `orderDist` (`\label{order-distance}`, Eq. (3))**:
   $\mathrm{ord}\,d(\phi, V_f) = \max_j \mathrm{ord}(\phi - \beta_j)$ over real Newton–Puiseux roots
   $\beta_j$ of $f$ (returning `1` when there are no real roots).
2. **Lemma 2.3(i) (`lemma_distant_sliding_part1`)**:
   $\mathrm{ord}\,d(\phi, V_f) \le \tan \theta_{E_1}$ whenever $\phi$ is not a root of $f = 0$.
3. **Erratum counterexample (`errata_lemma_distant_sliding_counterexample`) & sharp Lemma 2.3(ii)
   (`lemma_distant_sliding_part2_sharp`)**:
   Demonstrates that the second disjunct ($\rho \ge \mathrm{ord}\,d(\psi, V_f)$ and generic $c$) in
   Lemma 2.3(ii) fails on $f(x, y) = x$, $\phi(y) = y^2$, $\rho = 1$, $\psi(y) = cy + y^2$, and
   proves the sharp repaired invariance $\mathrm{ord}\,d(\psi, V_f) = \mathrm{ord}\,d(\phi, V_f)$
   when $\rho > \mathrm{ord}\,d(\phi, V_f)$ or ($\rho = \mathrm{ord}\,d(\phi, V_f)$ with $c$
   avoiding all root $\rho$-coefficients).

## Main declarations

* `Papers.«arxiv-2603.15532».orderDist`
* `Papers.«arxiv-2603.15532».errata_lemma_distant_sliding_counterexample`
* `Papers.«arxiv-2603.15532».lemma_distant_sliding_part1`
* `Papers.«arxiv-2603.15532».lemma_distant_sliding_part2_sharp`

## Source correspondence

* `Separation_Loj_8.tex`, Subsection `\label{subsection-key-lemmas}`
  (lines 179–196):
  - Eq. `\label{order-distance}`: `orderDist`.
  - Lemma `\label{distant-sliding}`: `lemma_distant_sliding_part1`,
    `errata_lemma_distant_sliding_counterexample`, `lemma_distant_sliding_part2_sharp`.

## Formalization notes

See `README.md#formalization-notes` §1 for the Lemma 2.2(ii) hypothesis repair.
-/

@[expose] public section

open Filter HahnSeries Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-- **Equation (3) (`\label{order-distance}`)**: the order of distance $\mathrm{ord}\,d(\phi, V_f)$
from a Puiseux series $\phi$ to a finite set `realRoots` of real Newton–Puiseux roots of $f$
(returning `1` when `realRoots = ∅`). -/
noncomputable def orderDist (ϕ : PuiseuxSeries) (realRoots : Finset PuiseuxSeries) : WithTop ℚ := by
  classical
  exact if h : realRoots.Nonempty then
    realRoots.sup' h fun β ↦ puiseuxOrder (ϕ - β)
  else
    (1 : ℚ)

/-- Defining equation of `orderDist` when `realRoots` is nonempty. -/
theorem orderDist_of_nonempty {ϕ : PuiseuxSeries} {realRoots : Finset PuiseuxSeries}
    (h : realRoots.Nonempty) :
    orderDist ϕ realRoots = realRoots.sup' h fun β ↦ puiseuxOrder (ϕ - β) := by
  classical
  simp [orderDist, h]

/-- Defining equation of `orderDist` when `realRoots = ∅`. -/
theorem orderDist_empty (ϕ : PuiseuxSeries) :
    orderDist ϕ ∅ = (1 : ℚ) := by
  classical
  simp [orderDist]

/-- **Erratum Counterexample to Lemma 2.3(ii) (`\label{distant-sliding}`, lines 190–194)**:
For $f(x, y) = x$ (whose unique real Newton–Puiseux root is $\beta_1(y) = 0$), $\phi(y) = y^2$
(not a root of $f = 0$), $\rho = 1$, and $\psi(y) = \phi(y) + c y^1 = c y + y^2$ with arbitrary
nonzero $c \in \mathbb{R} \setminus \{0\}$, we have $\mathrm{ord}\,d(\psi, V_f) = 1 = \rho$ (so the
printed hypothesis $\rho \ge \mathrm{ord}\,d(\psi, V_f)$ with generic $c$ holds), whereas
$\mathrm{ord}\,d(\phi, V_f) = 2 \ne 1$. -/
theorem errata_lemma_distant_sliding_counterexample (c : ℝ) (hc : c ≠ 0) :
    let f : ℝ → ℝ → ℝ := fun x _ ↦ x
    let realRoots : Finset PuiseuxSeries := {0}
    let ϕ : PuiseuxSeries := TauCeti.puiseuxField.single ℂ 2 1
    let ρ : ℚ := 1
    let ψ : PuiseuxSeries := ϕ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)
    IsMiniRegularInX f 1 ∧
      IsRealRootPuiseux f 0 ∧
      ¬ IsRootPuiseux f ϕ ∧
      orderDist ψ realRoots = (ρ : WithTop ℚ) ∧
      orderDist ϕ realRoots = (2 : ℚ) ∧
      orderDist ψ realRoots ≠ orderDist ϕ realRoots := by
  intro f realRoots ϕ ρ ψ
  have hmini : IsMiniRegularInX f 1 := by
    refine ⟨analyticAt_fst, fun i j hij ↦ ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; simp [f]
    · simp [taylorCoeff2D_def, f]
  have hroot0 : IsRealRootPuiseux f 0 := by
    refine ⟨⟨by simp, ?_⟩, isRealPuiseux_zero⟩
    ext q
    rw [puiseuxCoeff_zero, substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    by_cases hi0 : i = 0
    · subst hi0
      have ht0 : taylorCoeff2D f 0 j = 0 := by simp [taylorCoeff2D_def, f]
      simp [ht0]
    · have hipos : 1 ≤ i := Nat.pos_of_ne_zero hi0
      rw [Nat.sub_zero, zero_pow (Nat.ne_of_gt hipos), zero_mul, puiseuxCoeff_zero, mul_zero]
  have hnotroot : ¬ IsRootPuiseux f ϕ := by
    rintro ⟨_, hsub0⟩
    have hcoeff2 := congrArg (fun s ↦ puiseuxCoeff s 2) hsub0
    rw [puiseuxCoeff_zero, substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def] at hcoeff2
    have hB2 : substTruncationBound ϕ 2 = 2 * (puiseuxCommonDen ϕ : ℕ) := by
      rw [substTruncationBound_def]
      have heq : (2 : ℚ) * ((puiseuxCommonDen ϕ : ℕ) : ℚ) =
          (((2 * (puiseuxCommonDen ϕ : ℕ) : ℕ) : ℤ) : ℚ) := by push_cast; ring
      rw [heq, Int.ceil_intCast]; exact Int.toNat_natCast _
    rw [hB2] at hcoeff2
    have h1mem : 1 ∈ Finset.Icc 0 (0 + 2 * (puiseuxCommonDen ϕ : ℕ)) := by
      simp only [Finset.mem_Icc, zero_add]
      exact ⟨Nat.zero_le 1, by have := (puiseuxCommonDen ϕ).pos; omega⟩
    have h0mem : 0 ∈ Finset.range (2 * (puiseuxCommonDen ϕ : ℕ) + 1) := by simp
    have hsum : (∑ i ∈ Finset.Icc 0 (0 + 2 * (puiseuxCommonDen ϕ : ℕ)),
        ∑ j ∈ Finset.range (2 * (puiseuxCommonDen ϕ : ℕ) + 1),
          ((Nat.choose i 0 : ℂ) * (taylorCoeff2D f i j : ℂ)) *
            puiseuxCoeff (ϕ ^ (i - 0) * puiseuxY ^ j) 2) = 1 := by
      rw [Finset.sum_eq_single 1]
      · rw [Finset.sum_eq_single 0]
        · have ht10 : taylorCoeff2D f 1 0 = 1 := by simp [taylorCoeff2D_def, f]
          simp [ht10, ϕ]
        · intro j _ hj0
          have ht1j : taylorCoeff2D f 1 j = 0 := by
            simp [taylorCoeff2D_def, f, iteratedDeriv_const, hj0]
          simp [ht1j]
        · intro h0not; exact absurd h0mem h0not
      · intro i _ hi1
        apply Finset.sum_eq_zero; intro j _
        cases i with
        | zero =>
          have ht0j : taylorCoeff2D f 0 j = 0 := by simp [taylorCoeff2D_def, f]
          simp [ht0j]
        | succ i' =>
          have htij : taylorCoeff2D f (i' + 1) j = 0 := by
            by_cases hj0 : j = 0
            · subst hj0
              have hne0 : i' ≠ 0 := by omega
              simp only [taylorCoeff2D_def, f, iteratedDeriv_zero]
              rw [iteratedDeriv_succ']
              simp [iteratedDeriv_const, hne0]
            · simp [taylorCoeff2D_def, f, iteratedDeriv_const, hj0]
          simp [htij]
      · intro h1not; exact absurd h1mem h1not
    rw [hsum] at hcoeff2; exact one_ne_zero hcoeff2
  have hord_ϕ : orderDist ϕ realRoots = (2 : ℚ) := by
    rw [orderDist_of_nonempty (Finset.singleton_nonempty 0), Finset.sup'_singleton, sub_zero]
    exact puiseuxOrder_single 2 one_ne_zero
  have hord_ψ : orderDist ψ realRoots = (ρ : WithTop ℚ) := by
    rw [orderDist_of_nonempty (Finset.singleton_nonempty 0), Finset.sup'_singleton, sub_zero]
    dsimp only [ψ, ϕ, ρ]
    rw [add_comm, puiseuxOrder_add_eq_left]
    · exact puiseuxOrder_single 1 (Complex.ofReal_ne_zero.mpr hc)
    · rw [puiseuxOrder_single 1 (Complex.ofReal_ne_zero.mpr hc),
        puiseuxOrder_single 2 one_ne_zero]
      exact WithTop.coe_lt_coe.mpr (by norm_num)
  refine ⟨hmini, hroot0, hnotroot, hord_ψ, hord_ϕ, ?_⟩
  rw [hord_ψ, hord_ϕ]; intro heq
  have h12 : (1 : ℚ) = 2 := WithTop.coe_inj.mp heq; norm_num at h12

/-- **Lemma 2.3(i) (`\label{distant-sliding}`, line 189)**: if $\phi$ is not a root of $f = 0$
and `realRoots` is a finite set of real Newton–Puiseux roots of $f$, then
$\mathrm{ord}\,d(\phi, V_f) \le \tan\theta_{E_1}$ (assuming `realRoots.Nonempty` or
$1 \le \tan\theta_{E_1}$). -/
theorem lemma_distant_sliding_part1 {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m)
    (hf0 : f 0 0 = 0) {ϕ : PuiseuxSeries} (hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ)
    (hϕ_not_root : substPuiseux f ϕ ≠ 0) {realRoots : Finset PuiseuxSeries}
    (hroots : ∀ β ∈ realRoots, IsRealRootPuiseux f β)
    (hne_or : realRoots.Nonempty ∨ 1 ≤ newtonEdgeSlope f ϕ m) :
    orderDist ϕ realRoots ≤ (newtonEdgeSlope f ϕ m : WithTop ℚ) := by
  by_cases hne : realRoots.Nonempty
  · rw [orderDist_of_nonempty hne, Finset.sup'_le_iff]
    intro β hβ
    have hβ_root : IsRootPuiseux f β := (hroots β hβ).1
    have hβ_ne : β ≠ ϕ := fun heq ↦ hϕ_not_root (heq ▸ hβ_root.2)
    have hdiff_ne : β - ϕ ≠ 0 := sub_ne_zero.mpr hβ_ne
    obtain ⟨ρ, hρ⟩ := exists_puiseuxOrder_eq_coe hdiff_ne
    have hord_symm : puiseuxOrder (ϕ - β) = (ρ : WithTop ℚ) := by
      rw [← neg_sub β ϕ, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def, hρ]
    rw [hord_symm, WithTop.coe_le_coe]
    by_contra hgt; push Not at hgt
    set c : ℂ := puiseuxCoeff (β - ϕ) ρ
    set o_ρ : PuiseuxSeries := (β - ϕ) - TauCeti.puiseuxField.single ℂ ρ c
    have ho_gt : (ρ : WithTop ℚ) < puiseuxOrder o_ρ := by
      rw [coe_lt_puiseuxOrder_iff]; intro r hr
      rcases lt_or_eq_of_le hr with hrlt | rfl
      · have h0 := (coe_le_puiseuxOrder_iff.mp hρ.ge) r hrlt; simp [o_ρ, h0, ne_of_gt hrlt]
      · simp [o_ρ, c]
    have hβ_eq : β = ϕ + TauCeti.puiseuxField.single ℂ ρ c + o_ρ := by dsimp only [o_ρ]; ring
    have heq_ord := (lemma_sliding_part1 (c := c) hf hf0 hϕ_pos hϕ_not_root ho_gt (Or.inl hgt)).1
    rw [← hβ_eq, hβ_root.2, puiseuxOrder_zero] at heq_ord
    exact WithTop.top_ne_coe (heq_ord.trans (exists_puiseuxOrder_eq_coe hϕ_not_root).choose_spec)
  · simp only [orderDist, hne, ↓reduceDIte, WithTop.coe_le_coe]; exact hne_or.resolve_left hne

/-- **Lemma 2.3(ii) (`\label{distant-sliding}`, sharp repaired version)**:
Let $\psi = \phi + c y^\rho + o(\rho)$ with $c \in \mathbb{R}$ and $\mathrm{ord}\,o(\rho) > \rho$.
If either $\rho > \mathrm{ord}\,d(\phi, V_f)$, or ($\rho = \mathrm{ord}\,d(\phi, V_f)$ and $c$ is
not equal to the $\rho$-coefficient of $\beta - \phi$ for any real Newton–Puiseux root $\beta$),
then $\mathrm{ord}\,d(\psi, V_f) = \mathrm{ord}\,d(\phi, V_f)$. -/
theorem lemma_distant_sliding_part2_sharp {ϕ o_ρ : PuiseuxSeries}
    {realRoots : Finset PuiseuxSeries} {c : ℝ} {ρ : ℚ}
    (ho_gt : (ρ : WithTop ℚ) < puiseuxOrder o_ρ)
    (hcond : orderDist ϕ realRoots < (ρ : WithTop ℚ) ∨
      (orderDist ϕ realRoots = (ρ : WithTop ℚ) ∧
        ∀ β ∈ realRoots, (c : ℂ) ≠ puiseuxCoeff (β - ϕ) ρ)) :
    let ψ := ϕ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) + o_ρ
    orderDist ψ realRoots = orderDist ϕ realRoots := by
  intro ψ
  by_cases hne : realRoots.Nonempty
  · rw [orderDist_of_nonempty hne, orderDist_of_nonempty hne]
    refine Finset.sup'_congr hne rfl fun β hβ ↦ ?_
    have hle_dist : puiseuxOrder (ϕ - β) ≤ orderDist ϕ realRoots := by
      rw [orderDist_of_nonempty hne]; exact Finset.le_sup' (fun γ ↦ puiseuxOrder (ϕ - γ)) hβ
    let Δ := TauCeti.puiseuxField.single ℂ ρ (c : ℂ) + o_ρ
    have hψ_sub : ψ - β = (ϕ - β) + Δ := by dsimp only [ψ, Δ]; ring
    have hΔ_ge : (ρ : WithTop ℚ) ≤ puiseuxOrder Δ := by
      refine le_trans ?_ (min_le_puiseuxOrder_add _ _)
      refine le_min ?_ ho_gt.le
      by_cases hc0 : (c : ℂ) = 0
      · rw [coe_le_puiseuxOrder_iff]; intro r _
        simp [hc0, puiseuxCoeff_def, TauCeti.puiseuxField.coe_single]
      · rw [puiseuxOrder_single ρ hc0]
    rcases lt_or_eq_of_le hle_dist with hlt_dist | heq_dist
    · have hlt_ρ : puiseuxOrder (ϕ - β) < (ρ : WithTop ℚ) := by
        rcases hcond with hlt | ⟨heq, _⟩
        · exact hlt_dist.trans hlt
        · rw [← heq]; exact hlt_dist
      rw [hψ_sub]; exact puiseuxOrder_add_eq_left (hlt_ρ.trans_le hΔ_ge)
    · rcases hcond with hlt | ⟨heq, hgen⟩
      · rw [hψ_sub]; exact puiseuxOrder_add_eq_left ((heq_dist.trans_lt hlt).trans_le hΔ_ge)
      · have hord_ρ : puiseuxOrder (ϕ - β) = (ρ : WithTop ℚ) := heq_dist.trans heq
        obtain ⟨hc_ϕβ, hlt_ϕβ⟩ := puiseuxOrder_eq_coe_iff.mp hord_ρ
        rw [hψ_sub, hord_ρ, puiseuxOrder_eq_coe_iff]
        refine ⟨?_, fun r hr ↦ ?_⟩
        · rw [puiseuxCoeff_add]
          have hΔ_ρ : puiseuxCoeff Δ ρ = (c : ℂ) := by
            simp [Δ, (coe_lt_puiseuxOrder_iff.mp ho_gt) ρ le_rfl]
          rw [hΔ_ρ]; intro hsum0; apply hgen β hβ
          have hneg : puiseuxCoeff (β - ϕ) ρ = -puiseuxCoeff (ϕ - β) ρ := by
            rw [← neg_sub ϕ β, puiseuxCoeff_neg]
          rw [hneg]; exact eq_neg_of_add_eq_zero_right hsum0
        · rw [puiseuxCoeff_add, hlt_ϕβ r hr, zero_add]
          exact (coe_le_puiseuxOrder_iff.mp hΔ_ge) r hr
  · simp [orderDist, hne]

end Papers.arxiv_2603_15532
