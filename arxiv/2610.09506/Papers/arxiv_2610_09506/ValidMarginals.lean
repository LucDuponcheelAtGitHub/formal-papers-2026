module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.ValidPairings

/-!
# Three-Pair Exchange Surgery and Single/Two-Pair Valid Marginal Bounds

This module formalizes the three-pair stub-exchange surgery `Pairing.threePairSwap` and the
single-pair and two-pair valid marginal bounds under $\pi_{\mathcal{Q}}$ from `v4.tex`
(`arXiv:2610.09506`):

1. **Three-pair exchange surgery**: `Pairing.threePairSwap` and `Pairing.threePairSwap_spec`.
2. **Closed-neighborhood stub counts and valid marginal bounds**:
   `card_stubs_closed_neighborhood_le`, `isValidPairing_transpose_of_avoid`,
   `card_validPairing_single_upper`, `two_pair_valid_marginal_le`, `card_projPairing_mem_le`,
   `goodSwapStubs`, `isValidPairing_threePairSwap`, `single_pair_marginals`, and
   `single_pair_marginals_simplified`.

## Main declarations

- `Papers.arxiv_2610_09506.Pairing.threePairSwap`,
  `Papers.arxiv_2610_09506.isValidPairing_threePairSwap`.
- `Papers.arxiv_2610_09506.single_pair_marginals`,
  `Papers.arxiv_2610_09506.single_pair_marginals_simplified`,
  `Papers.arxiv_2610_09506.two_pair_valid_marginal_le`,
  `Papers.arxiv_2610_09506.card_projPairing_mem_le`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{lem:single-pair-marginals}`,
    `\label{eq:mu-sigma-two-pairs}`:
    `single_pair_marginals`, `two_pair_valid_marginal_le`, `card_projPairing_mem_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 2. Three-Pair Surgery and Single/Two-Pair Valid Marginal Bounds -/

namespace Pairing

section ThreePairSwap
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Three-pair exchange surgery on `Pairing S` replacing $\{\vec{v}, \vec{z}\}, \{\vec{u},
\vec{w}\}, \{\vec{u'}, \vec{v'}\}$ with $\{\vec{v}, \vec{u}\}, \{\vec{z}, \vec{u'}\}, \{\vec{w},
\vec{v'}\}$ (where $\vec{z} = X.\mathrm{partner}(\vec{v})$, $\vec{w} = X.\mathrm{partner}(\vec{u})$,
$\vec{v'} = X.\mathrm{partner}(\vec{u'})$), expressed canonically as the composition of two stub
transpositions $\theta_{\vec{w}, \vec{u'}} \circ \theta_{\vec{z}, \vec{u}}$. -/
def threePairSwap (pv pu pu' : S) (X : Pairing S) : Pairing S :=
  transpose (X.partner pu) pu' (transpose (X.partner pv) pu X)

/-- Partner values, pair-set update, and explicit inverse recovery for `threePairSwap` when
$\vec{v} \ne \vec{u}$, $\{\vec{v}, \vec{u}\} \notin X$, and $\vec{u'} \notin \{\vec{v}, \vec{u},
X.\mathrm{partner}(\vec{v}), X.\mathrm{partner}(\vec{u})\}$. -/
theorem threePairSwap_spec {pv pu pu' : S} {X : Pairing S}
    (hpvu : pv ≠ pu) (hnot : s(pv, pu) ∉ X.pairs)
    (hpu' : pu' ∉ ({pv, pu, X.partner pv, X.partner pu} : Finset S)) :
    let pz := X.partner pv
    let pw := X.partner pu
    let pv' := X.partner pu'
    let Y := threePairSwap pv pu pu' X
    Y.partner pv = pu ∧
    Y.partner pu = pv ∧
    Y.partner pz = pu' ∧
    Y.partner pu' = pz ∧
    Y.partner pw = pv' ∧
    Y.partner pv' = pw ∧
    (∀ s : S, s ∉ ({pv, pu, pz, pw, pu', pv'} : Finset S) → Y.partner s = X.partner s) ∧
    Y.pairs = ((X.pairs \ {s(pv, pz), s(pu, pw), s(pu', pv')}) ∪
      {s(pv, pu), s(pz, pu'), s(pw, pv')}) ∧
    transpose pz pu (transpose pw (Y.partner pz) Y) = X := by
  set pz := X.partner pv
  set pw := X.partner pu
  set pv' := X.partner pu'
  simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hpu'
  obtain ⟨hu'v, hu'u, hu'z, hu'w⟩ := hpu'
  have hzv : pz ≠ pv := X.loopless pv
  have hwu : pw ≠ pu := X.loopless pu
  have hv'u' : pv' ≠ pu' := X.loopless pu'
  have hzu : pz ≠ pu := fun h ↦ hnot ((X.mem_pairs_iff pv pu).mpr h)
  have hwv : pw ≠ pv := fun h ↦ hnot ((X.mem_pairs_iff pv pu).mpr
    (by have hp := X.partner_partner pu; rw [show X.partner pu = pw from rfl, h] at hp; exact hp))
  have hzw : pz ≠ pw := fun h ↦ hpvu (X.partner_bijective.injective h)
  have hv'v : pv' ≠ pv := fun h ↦ hu'z (by
    have hp := X.partner_partner pu'
    rw [show X.partner pu' = pv' from rfl, h] at hp
    exact hp.symm)
  have hv'u : pv' ≠ pu := fun h ↦ hu'w (by
    have hp := X.partner_partner pu'
    rw [show X.partner pu' = pv' from rfl, h] at hp
    exact hp.symm)
  have hv'z : pv' ≠ pz := fun h ↦ hu'v (X.partner_bijective.injective h)
  have hv'w : pv' ≠ pw := fun h ↦ hu'u (X.partner_bijective.injective h)
  -- Step 1: Z := transpose pz pu X
  set Z := transpose pz pu X
  have hnot_zu : s(pz, pu) ∉ X.pairs := by
    rw [mem_pairs_iff]; intro h
    exact hpvu (by rw [← X.partner_partner pv, show X.partner pv = pz from rfl, h])
  obtain ⟨hZz, hZu, hZv, hZw, hZo⟩ := transpose_partner_of_notMem hnot_zu
  have hpz_part : X.partner pz = pv := X.partner_partner pv
  have hpw_part : X.partner pw = pu := X.partner_partner pu
  rw [hpz_part] at hZu hZv hZo
  change Z.partner pz = pw at hZz
  change Z.partner pw = pz at hZw
  have hZu' : Z.partner pu' = pv' :=
    hZo pu' hu'z hu'u hu'v hu'w
  have hZv' : Z.partner pv' = pu' := by
    rw [← hZu', Z.partner_partner]
  -- Step 2: Y := transpose pw pu' Z
  have hnot_wu' : s(pw, pu') ∉ Z.pairs := by
    rw [mem_pairs_iff, hZw]; exact hu'z.symm
  obtain ⟨hYw, hYu', hYz, hYv', hYo⟩ := transpose_partner_of_notMem hnot_wu'
  rw [hZu'] at hYw hYv' hYo
  rw [hZw] at hYu' hYz hYo
  have hYv : (threePairSwap pv pu pu' X).partner pv = pu := by
    change (transpose pw pu' Z).partner pv = pu
    rw [hYo pv hwv.symm hu'v.symm hzv.symm hv'v.symm, hZv]
  have hYu : (threePairSwap pv pu pu' X).partner pu = pv := by
    change (transpose pw pu' Z).partner pu = pv
    rw [hYo pu hwu.symm hu'u.symm hzu.symm hv'u.symm, hZu]
  have hY_other : ∀ s : S, s ∉ ({pv, pu, pz, pw, pu', pv'} : Finset S) →
      (threePairSwap pv pu pu' X).partner s = X.partner s := by
    intro s hs
    simp only [mem_insert, mem_singleton, not_or] at hs
    obtain ⟨hsv, hsu, hsz, hsw, hsu', hsv'⟩ := hs
    change (transpose pw pu' Z).partner s = X.partner s
    rw [hYo s hsw hsu' hsz hsv', hZo s hsz hsu hsv hsw]
  have hrec : transpose pz pu
      (transpose pw ((threePairSwap pv pu pu' X).partner pz) (threePairSwap pv pu pu' X)) = X := by
    have hYpz : (threePairSwap pv pu pu' X).partner pz = pu' := hYz
    rw [hYpz]
    change transpose pz pu (transpose pw pu' (transpose pw pu' Z)) = X
    rw [transpose_transpose, transpose_transpose]
  refine ⟨hYv, hYu, hYz, hYu', hYw, hYv', hY_other, ?_, hrec⟩
  -- Pair-set equality
  ext α
  induction α using Sym2.ind with
  | _ a b =>
    simp only [mem_pairs_iff, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or]
    by_cases hav : a = pv
    · subst hav; rw [hYv]
      refine ⟨fun hb ↦ by subst hb; exact Or.inr (Or.inl rfl), fun h ↦ ?_⟩
      rcases h with ⟨h1, h2, _, _⟩ | hvu | hzu' | hwv'
      · exact absurd (h1 ▸ rfl) h2
      · rcases Sym2.eq_iff.mp hvu with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · exact absurd h1 hpvu
      · rcases Sym2.eq_iff.mp hzu' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hzv.symm
        · exact absurd h1 hu'v.symm
      · rcases Sym2.eq_iff.mp hwv' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hwv.symm
        · exact absurd h1 hv'v.symm
    by_cases hau : a = pu
    · subst hau; rw [hYu]
      refine ⟨fun hb ↦ by subst hb; exact Or.inr (Or.inl Sym2.eq_swap), fun h ↦ ?_⟩
      rcases h with ⟨h1, _, h3, _⟩ | hvu | hzu' | hwv'
      · exact absurd (h1 ▸ rfl) h3
      · rcases Sym2.eq_iff.mp hvu with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact absurd h1 hpvu.symm
        · rfl
      · rcases Sym2.eq_iff.mp hzu' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hzu.symm
        · exact absurd h1 hu'u.symm
      · rcases Sym2.eq_iff.mp hwv' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hwu.symm
        · exact absurd h1 hv'u.symm
    by_cases haz : a = pz
    · subst haz
      have hYz' : (threePairSwap pv pu pu' X).partner pz = pu' := hYz
      rw [hYz']
      refine ⟨fun hb ↦ by subst hb; exact Or.inr (Or.inr (Or.inl rfl)), fun h ↦ ?_⟩
      rcases h with ⟨h1, h2, _, _⟩ | hvu | hzu' | hwv'
      · have hb : b = pv := by rw [← h1, hpz_part]
        exact absurd (hb ▸ Sym2.eq_swap) h2
      · rcases Sym2.eq_iff.mp hvu with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hzv
        · exact absurd h1 hzu
      · rcases Sym2.eq_iff.mp hzu' with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · exact absurd h1 hu'z.symm
      · rcases Sym2.eq_iff.mp hwv' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hzw
        · exact absurd h1 hv'z.symm
    by_cases hau' : a = pu'
    · rw [hau']
      have hYu'' : (threePairSwap pv pu pu' X).partner pu' = pz := hYu'
      rw [hYu'']
      refine ⟨fun hb ↦ by subst hb; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap)), fun h ↦ ?_⟩
      rcases h with ⟨h1, _, _, h4⟩ | hvu | hzu' | hwv'
      · exact absurd (h1 ▸ rfl) h4
      · rcases Sym2.eq_iff.mp hvu with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hu'v
        · exact absurd h1 hu'u
      · rcases Sym2.eq_iff.mp hzu' with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact absurd h1 hu'z
        · rfl
      · rcases Sym2.eq_iff.mp hwv' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hu'w
        · exact absurd h1 hv'u'.symm
    by_cases haw : a = pw
    · subst haw
      have hYw' : (threePairSwap pv pu pu' X).partner pw = pv' := hYw
      rw [hYw']
      refine ⟨fun hb ↦ by subst hb; exact Or.inr (Or.inr (Or.inr rfl)), fun h ↦ ?_⟩
      rcases h with ⟨h1, _, h3, _⟩ | hvu | hzu' | hwv'
      · have hb : b = pu := by rw [← h1, hpw_part]
        exact absurd (hb ▸ Sym2.eq_swap) h3
      · rcases Sym2.eq_iff.mp hvu with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hwv
        · exact absurd h1 hwu
      · rcases Sym2.eq_iff.mp hzu' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hzw.symm
        · exact absurd h1 hu'w.symm
      · rcases Sym2.eq_iff.mp hwv' with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · exact absurd h1 hv'w.symm
    by_cases hav' : a = pv'
    · subst hav'
      have hYv'' : (threePairSwap pv pu pu' X).partner pv' = pw := hYv'
      rw [hYv'']
      refine ⟨fun hb ↦ by subst hb; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap)), fun h ↦ ?_⟩
      rcases h with ⟨h1, _, _, h4⟩ | hvu | hzu' | hwv'
      · have hb : b = pu' := by rw [← h1, X.partner_partner pu']
        exact absurd (hb ▸ Sym2.eq_swap) h4
      · rcases Sym2.eq_iff.mp hvu with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hv'v
        · exact absurd h1 hv'u
      · rcases Sym2.eq_iff.mp hzu' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hv'z
        · exact absurd h1 hv'u'
      · rcases Sym2.eq_iff.mp hwv' with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact absurd h1 hv'w
        · rfl
    have ha_not : a ∉ ({pv, pu, pz, pw, pu', pv'} : Finset S) := by
      simp [hav, hau, haz, haw, hau', hav']
    rw [hY_other a ha_not]
    refine ⟨fun hab ↦ Or.inl ⟨hab, ?_, ?_, ?_⟩, fun h ↦ ?_⟩
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · rcases h with ⟨hab, _, _, _⟩ | hvu | hzu' | hwv'
      · exact hab
      · rcases Sym2.eq_iff.mp hvu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      · rcases Sym2.eq_iff.mp hzu' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      · rcases Sym2.eq_iff.mp hwv' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction

end ThreePairSwap

end Pairing

section ValidMarginalBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed-neighborhood stub count: for any realization $\tau$ of $\mathbf{d}$ and any vertex
$v \in V$, at most $\Delta(\Delta + 1)$ stubs in $\mathcal{S}$ sit at vertices in $\{v\} \cup
N_\tau(v)$. -/
theorem card_stubs_closed_neighborhood_le {d : V → ℕ} {σ τ : Finset (Sym2 V)}
    (hτ : IsRealizationEdgeSet d τ) (v : V) :
    (univ.filter (fun p : Stub d σ ↦ p.1 = v ∨ s(v, p.1) ∈ τ)).card ≤
      maxDegree d * (maxDegree d + 1) := by
  let Nv := univ.filter (fun w : V ↦ w = v ∨ s(v, w) ∈ τ)
  have hNv_card : Nv.card ≤ maxDegree d + 1 := by
    have herase : (Nv.erase v).card ≤ (τ.filter (fun e ↦ v ∈ e)).card := by
      refine card_le_card_of_injOn (fun w ↦ s(v, w)) ?_ ?_
      · intro w hw
        obtain ⟨hwv, hwN⟩ := mem_erase.mp hw
        rcases (mem_filter.mp hwN).2 with rfl | hin
        · exact absurd rfl hwv
        · exact mem_filter.mpr ⟨hin, Sym2.mem_mk_left v w⟩
      · intro w₁ _ w₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hdeg_v : (τ.filter (fun e ↦ v ∈ e)).card = d v :=
      edgeSetDeg_def τ v ▸ (isRealizationEdgeSet_def d τ ▸ hτ).2 v
    have hNv_mem : v ∈ Nv := mem_filter.mpr ⟨mem_univ v, Or.inl rfl⟩
    have h1 := card_erase_add_one hNv_mem
    have h2 := le_maxDegree d v
    omega
  have hfiber :
      (univ.filter (fun p : Stub d σ ↦ p.1 = v ∨ s(v, p.1) ∈ τ)).card =
        ∑ w ∈ Nv, resDeg d σ w := by
    rw [card_eq_sum_card_image Sigma.fst]
    have hsub_Nv :
        (univ.filter (fun p : Stub d σ ↦ p.1 = v ∨ s(v, p.1) ∈ τ)).image Sigma.fst ⊆ Nv :=
      image_subset_iff.mpr fun p hp ↦ mem_filter.mpr ⟨mem_univ p.1, (mem_filter.mp hp).2⟩
    refine (sum_subset hsub_Nv fun w _ hnot ↦ ?_).trans ?_
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp hpw; exact hnot (mem_image.mpr ⟨p, hp, hpw⟩)
    · refine sum_congr rfl fun w hw ↦ ?_
      have hw_cond := (mem_filter.mp hw).2
      refine (card_bij (fun (a : Fin (resDeg d σ w)) _ ↦ (⟨w, a⟩ : Stub d σ))
        ?_ ?_ ?_).symm.trans (card_fin _)
      · intro a _; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw_cond⟩, rfl⟩
      · intro a₁ _ a₂ _ h; exact (Sigma.mk.inj_iff.mp h).2.eq
      · intro p hp
        obtain ⟨_, hp_w⟩ := mem_filter.mp hp
        cases p with | mk wp ap =>
        dsimp at hp_w; subst hp_w
        exact ⟨ap, mem_univ _, rfl⟩
  rw [hfiber]
  calc ∑ w ∈ Nv, resDeg d σ w
      ≤ ∑ _ ∈ Nv, maxDegree d := sum_le_sum fun w _ ↦ resDeg_le_maxDegree d σ w
    _ = Nv.card * maxDegree d := by rw [sum_const, smul_eq_mul]
    _ ≤ (maxDegree d + 1) * maxDegree d := Nat.mul_le_mul_right _ hNv_card
    _ = maxDegree d * (maxDegree d + 1) := mul_comm _ _

/-- Realization property of $\sigma \cup \Phi(X)$ for every valid pairing $X \in \mathcal{Q}$. -/
theorem isRealizationEdgeSet_union_projPairing {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (X : ValidPairing d σ) :
    IsRealizationEdgeSet d (σ ∪ projPairing X.1) := by
  have hproj := projPairing_mem_link_level hd hk hσ X.2
  obtain ⟨hdisj, _⟩ := (mem_switchComplex_link_level_top_iff hd hk hσ _).mp hproj
  have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
  have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
  have htop : σ ∪ projPairing X.1 ∈ (switchComplex d).level (edgeCount d) := by
    obtain ⟨_, hunion, hcard⟩ := (SimplicialComplex.mem_link_level_iff hσX k _).mp hproj
    exact ((switchComplex d).mem_level_iff _ _).mpr
      ⟨hunion, by rw [card_union_of_disjoint hdisj, hσcard, hcard, Nat.sub_add_cancel hk]⟩
  exact (mem_switchComplex_level_top_iff hd _).mp htop

/-- Single-transposition validity criterion when $\{\vec{v}, \vec{u}\} \in X$ and $\vec{z} \notin
\{\vec{v}, \vec{u}\}$: if $z$ avoids $\{v\} \cup N_{\sigma \cup \Phi(X)}(v)$ and
$(X.\mathrm{partner}\ \vec{z}).1$ avoids $\{u\} \cup N_{\sigma \cup \Phi(X)}(u)$, then
$\theta_{\vec{u}, \vec{z}} X$ is valid. -/
theorem isValidPairing_transpose_of_avoid {d : V → ℕ} {σ : Finset (Sym2 V)}
    {X : Pairing (Stub d σ)} (hX : IsValidPairing d σ X)
    {pv pu pz : Stub d σ} (hpvu : X.partner pv = pu)
    (hzv : pz ≠ pv) (hzu : pz ≠ pu)
    (hav_v : pz.1 ≠ pv.1 ∧ s(pv.1, pz.1) ∉ σ ∪ projPairing X)
    (hav_u : (X.partner pz).1 ≠ pu.1 ∧ s(pu.1, (X.partner pz).1) ∉ σ ∪ projPairing X) :
    IsValidPairing d σ (X.transpose pu pz) := by
  have hX' := isValidPairing_def d σ X ▸ hX
  have hpuv : X.partner pu = pv := by rw [← hpvu, X.partner_partner]
  have hpuz_ne : pu ≠ pz := hzu.symm
  have hnot_uz : s(pu, pz) ∉ X.pairs := by
    rw [Pairing.mem_pairs_iff]; intro h; exact hzv (h ▸ hpuv)
  obtain ⟨_, _, hpairs_eq⟩ := Pairing.transpose_pairs_of_notMem hpuz_ne hnot_uz
  rw [hpuv] at hpairs_eq
  set pw := X.partner pz
  have he1_ne_e2 : s(pu.1, pw.1) ≠ s(pz.1, pv.1) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hav_v.2 (mem_union_right _ ((mem_projPairing_iff X _).mpr
        ⟨pv, by rw [hpvu, h1, Sym2.eq_swap]⟩))
    · exact hX'.1 pv (by rw [hpvu, h1])
  rw [isValidPairing_def]
  have hmem_tr : ∀ p : Stub d σ,
      s(p, (X.transpose pu pz).partner p) ∈ (X.transpose pu pz).pairs :=
    fun p ↦ ((X.transpose pu pz).mem_pairs_iff p _).mpr rfl
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p q heq ↦ ?_⟩
  · have hm := hpairs_eq ▸ hmem_tr p
    rcases mem_union.mp hm with h_old | h_new
    · have hpX := (mem_sdiff.mp h_old).1
      have hpart : X.partner p = (X.transpose pu pz).partner p :=
        (X.mem_pairs_iff _ _).mp hpX
      rw [← hpart]; exact hX'.1 p
    · rcases mem_insert.mp h_new with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
        · rw [hq]; exact hav_u.1.symm
        · rw [hq]; exact hav_u.1
      · rcases Sym2.eq_iff.mp (mem_singleton.mp h2) with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
        · rw [hq]; exact hav_v.1
        · rw [hq]; exact hav_v.1.symm
  · have hm := hpairs_eq ▸ hmem_tr p
    rcases mem_union.mp hm with h_old | h_new
    · have hpX := (mem_sdiff.mp h_old).1
      have hpart : X.partner p = (X.transpose pu pz).partner p :=
        (X.mem_pairs_iff _ _).mp hpX
      rw [← hpart]; exact hX'.2.1 p
    · rcases mem_insert.mp h_new with h1 | h2
      · have he : s(p.1, ((X.transpose pu pz).partner p).1) = s(pu.1, pw.1) := by
          simpa [Sym2.map_mk] using congrArg (Sym2.map Sigma.fst) h1
        rw [he]; exact fun hc ↦ hav_u.2 (mem_union_left _ hc)
      · have he : s(p.1, ((X.transpose pu pz).partner p).1) = s(pv.1, pz.1) := by
          have := congrArg (Sym2.map Sigma.fst) (mem_singleton.mp h2)
          simpa [Sym2.map_mk, Sym2.eq_swap] using this
        rw [he]; exact fun hc ↦ hav_v.2 (mem_union_left _ hc)
  · have hinj_pairs : ∀ α ∈ (X.transpose pu pz).pairs, ∀ β ∈ (X.transpose pu pz).pairs,
        Sym2.map Sigma.fst α = Sym2.map Sigma.fst β → α = β := by
      intro α hα β hβ hmap
      rw [hpairs_eq] at hα hβ
      have hmap_not_X : ∀ γ ∈ ({s(pu, pw), s(pz, pv)} : Finset (Sym2 (Stub d σ))),
          Sym2.map Sigma.fst γ ∉ projPairing X := by
        intro γ hγ
        rcases mem_insert.mp hγ with rfl | h2
        · simp only [Sym2.map_mk]
          exact fun hc ↦ hav_u.2 (mem_union_right _ hc)
        · rw [mem_singleton.mp h2]; simp only [Sym2.map_mk, Sym2.eq_swap (a := pz.1)]
          exact fun hc ↦ hav_v.2 (mem_union_right _ hc)
      rcases mem_union.mp hα with hα1 | hα2 <;> rcases mem_union.mp hβ with hβ1 | hβ2
      · exact injOn_projPairing hX (mem_sdiff.mp hα1).1 (mem_sdiff.mp hβ1).1 hmap
      · exfalso
        exact hmap_not_X β hβ2 (hmap ▸ mem_projPairing_of_mem_pairs (mem_sdiff.mp hα1).1)
      · exfalso
        exact hmap_not_X α hα2 (hmap.symm ▸ mem_projPairing_of_mem_pairs (mem_sdiff.mp hβ1).1)
      · rcases mem_insert.mp hα2 with rfl | hαs <;> rcases mem_insert.mp hβ2 with rfl | hβs
        · rfl
        · rw [mem_singleton.mp hβs] at hmap
          simp only [Sym2.map_mk] at hmap
          exact absurd hmap he1_ne_e2
        · rw [mem_singleton.mp hαs] at hmap
          simp only [Sym2.map_mk] at hmap
          exact absurd hmap.symm he1_ne_e2
        · rw [mem_singleton.mp hαs, mem_singleton.mp hβs]
    have hpair_eq := hinj_pairs _ (hmem_tr p) _ (hmem_tr q)
      (by simpa [Sym2.map_mk] using heq)
    rcases Sym2.eq_iff.mp hpair_eq with ⟨rfl, _⟩ | ⟨_, h2⟩
    · exact Or.inl rfl
    · exact Or.inr h2.symm

/-- Upper marginal count for a single non-diagonal stub pair:
$(2k - 2 - 4\Delta^2) |\{X \in \mathcal{Q} : \{\vec{v}, \vec{u}\} \in X\}| \le |\mathcal{Q}|$. -/
theorem card_validPairing_single_upper {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hΔ : 1 ≤ maxDegree d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {pv pu : Stub d σ} (hpvu : pv ≠ pu) :
    (2 * k - 2 - 4 * maxDegree d ^ 2) *
        (univ.filter (fun X : ValidPairing d σ ↦ s(pv, pu) ∈ X.1.pairs)).card ≤
      Fintype.card (ValidPairing d σ) := by
  let A := univ.filter (fun X : ValidPairing d σ ↦ s(pv, pu) ∈ X.1.pairs)
  let Good (X : ValidPairing d σ) : Finset (Stub d σ) :=
    (univ \ {pv, pu}).filter (fun pz ↦
      (pz.1 ≠ pv.1 ∧ s(pv.1, pz.1) ∉ σ ∪ projPairing X.1) ∧
      ((X.1.partner pz).1 ≠ pu.1 ∧ s(pu.1, (X.1.partner pz).1) ∉ σ ∪ projPairing X.1))
  have hGood_ge : ∀ X ∈ A, 2 * k - 2 - 4 * maxDegree d ^ 2 ≤ (Good X).card := by
    intro X _
    have hreal := isRealizationEdgeSet_union_projPairing hd hk hσ X
    let Bad₁ := univ.filter (fun pz : Stub d σ ↦ pz.1 = pv.1 ∨ s(pv.1, pz.1) ∈ σ ∪ projPairing X.1)
    let Bad₂ := univ.filter (fun pz : Stub d σ ↦
      (X.1.partner pz).1 = pu.1 ∨ s(pu.1, (X.1.partner pz).1) ∈ σ ∪ projPairing X.1)
    have hBad₁_le : Bad₁.card ≤ 2 * maxDegree d ^ 2 :=
      (card_stubs_closed_neighborhood_le hreal pv.1).trans (by nlinarith)
    have hBad₂_eq : Bad₂.card =
        (univ.filter (fun pw : Stub d σ ↦
          pw.1 = pu.1 ∨ s(pu.1, pw.1) ∈ σ ∪ projPairing X.1)).card := by
      refine card_bij (fun pz _ ↦ X.1.partner pz)
        (fun pz hpz ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpz).2⟩)
        (fun _ _ _ _ h ↦ X.1.partner_bijective.injective h)
        (fun pw hpw ↦ ⟨X.1.partner pw, mem_filter.mpr ⟨mem_univ _, by
          rw [X.1.partner_partner]; exact (mem_filter.mp hpw).2⟩, X.1.partner_partner pw⟩)
    have hBad₂_le : Bad₂.card ≤ 2 * maxDegree d ^ 2 :=
      hBad₂_eq ▸ (card_stubs_closed_neighborhood_le hreal pu.1).trans (by nlinarith)
    have hsub : (univ \ {pv, pu}) ⊆ Good X ∪ (Bad₁ ∪ Bad₂) := by
      intro pz hpz
      by_cases hg : pz ∈ Good X
      · exact mem_union_left _ hg
      · refine mem_union_right _ ?_
        simp only [Good, mem_filter, hpz, true_and, not_and_or, not_not] at hg
        rcases hg with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by tauto⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by tauto⟩)
    have hbase : (univ \ ({pv, pu} : Finset (Stub d σ))).card = 2 * k - 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_stub hd hk hσ, card_pair hpvu]
    have hcard_u := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  let Pairs := A.sigma Good
  have hPairs_ge : (2 * k - 2 - 4 * maxDegree d ^ 2) * A.card ≤ Pairs.card := by
    rw [card_sigma, mul_comm]
    exact card_nsmul_le_sum A _ _ hGood_ge
  let φ_up : (Σ _ : ValidPairing d σ, Stub d σ) → ValidPairing d σ := fun xp ↦
    if hxp : xp ∈ Pairs then
      ⟨xp.1.1.transpose pu xp.2, by
        obtain ⟨hXA, hpzG⟩ := mem_sigma.mp hxp
        have hpvu_X : xp.1.1.partner pv = pu :=
          (xp.1.1.mem_pairs_iff pv pu).mp (mem_filter.mp hXA).2
        obtain ⟨hpz_not, hav_v, hav_u⟩ := mem_filter.mp hpzG
        have hpz_ne := (mem_sdiff.mp hpz_not).2
        simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hpz_ne
        exact isValidPairing_transpose_of_avoid xp.1.2 hpvu_X hpz_ne.1 hpz_ne.2 hav_v hav_u⟩
    else xp.1
  have hPairs_le : Pairs.card ≤ Fintype.card (ValidPairing d σ) := by
    rw [← card_univ]
    refine card_le_card_of_injOn φ_up (fun _ _ ↦ mem_univ _) ?_
    intro xp₁ h₁ xp₂ h₂ heq
    have h₁' : xp₁ ∈ Pairs := h₁
    have h₂' : xp₂ ∈ Pairs := h₂
    have hval : xp₁.1.1.transpose pu xp₁.2 = xp₂.1.1.transpose pu xp₂.2 := by
      have hp1 : (φ_up xp₁).1 = xp₁.1.1.transpose pu xp₁.2 := by
        dsimp only [φ_up]; simp only [h₁', ↓reduceDIte]
      have hp2 : (φ_up xp₂).1 = xp₂.1.1.transpose pu xp₂.2 := by
        dsimp only [φ_up]; simp only [h₂', ↓reduceDIte]
      rw [← hp1, ← hp2, heq]
    have hpart_pv : ∀ xp ∈ Pairs, (xp.1.1.transpose pu xp.2).partner pv = xp.2 := by
      intro xp hxp
      obtain ⟨hXA, hpzG⟩ := mem_sigma.mp hxp
      have hpvu_X : xp.1.1.partner pv = pu :=
        (xp.1.1.mem_pairs_iff pv pu).mp (mem_filter.mp hXA).2
      have hpz_ne := (mem_sdiff.mp (mem_filter.mp hpzG).1).2
      simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hpz_ne
      rw [Pairing.transpose_partner, Equiv.swap_apply_of_ne_of_ne hpvu hpz_ne.1.symm,
        hpvu_X, Equiv.swap_apply_left]
    have hz_eq : xp₁.2 = xp₂.2 := by
      rw [← hpart_pv xp₁ h₁, hval, hpart_pv xp₂ h₂]
    have hX_eq : xp₁.1 = xp₂.1 := by
      apply Subtype.ext
      have := congrArg (Pairing.transpose pu xp₂.2) hval
      rw [hz_eq, Pairing.transpose_transpose, Pairing.transpose_transpose] at this
      exact this
    cases xp₁; cases xp₂
    dsimp at hX_eq hz_eq
    subst hX_eq hz_eq; rfl
  exact hPairs_ge.trans hPairs_le

/-- Conditional upper marginal count holding a first disjoint pair fixed:
for disjoint non-diagonal pairs $\{\vec{v}, \vec{u}\}$ and $\{\vec{z}, \vec{w}\}$,
$$(2k - 4 - 4\Delta^2) |\{X \in \mathcal{Q} : \{\vec{v}, \vec{u}\} \in X \wedge \{\vec{z},
\vec{w}\} \in X\}| \le |\{Y \in \mathcal{Q} : \{\vec{v}, \vec{u}\} \in Y\}|.$$ -/
theorem card_validPairing_two_upper {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hΔ : 1 ≤ maxDegree d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {pv pu pz pw : Stub d σ} (hpvu : pv ≠ pu) (hpzw : pz ≠ pw)
    (hdisj : Disjoint ({pv, pu} : Finset (Stub d σ)) {pz, pw}) :
    (2 * k - 4 - 4 * maxDegree d ^ 2) *
        (univ.filter (fun X : ValidPairing d σ ↦
          s(pv, pu) ∈ X.1.pairs ∧ s(pz, pw) ∈ X.1.pairs)).card ≤
      (univ.filter (fun Y : ValidPairing d σ ↦ s(pv, pu) ∈ Y.1.pairs)).card := by
  have hzv : pz ≠ pv := fun h ↦ disjoint_left.mp hdisj (mem_insert_self pv _)
    (h ▸ mem_insert_self pz _)
  have hzu : pz ≠ pu := fun h ↦ disjoint_left.mp hdisj
    (mem_insert_of_mem (mem_singleton_self pu)) (h ▸ mem_insert_self pz _)
  have hwv : pw ≠ pv := fun h ↦ disjoint_left.mp hdisj (mem_insert_self pv _)
    (h ▸ mem_insert_of_mem (mem_singleton_self pw))
  have hwu : pw ≠ pu := fun h ↦ disjoint_left.mp hdisj
    (mem_insert_of_mem (mem_singleton_self pu))
    (h ▸ mem_insert_of_mem (mem_singleton_self pw))
  let A₂ := univ.filter (fun X : ValidPairing d σ ↦
    s(pv, pu) ∈ X.1.pairs ∧ s(pz, pw) ∈ X.1.pairs)
  let B₁ := univ.filter (fun Y : ValidPairing d σ ↦ s(pv, pu) ∈ Y.1.pairs)
  let Good₂ (X : ValidPairing d σ) : Finset (Stub d σ) :=
    (univ \ {pv, pu, pz, pw}).filter (fun pt ↦
      (pt.1 ≠ pz.1 ∧ s(pz.1, pt.1) ∉ σ ∪ projPairing X.1) ∧
      ((X.1.partner pt).1 ≠ pw.1 ∧ s(pw.1, (X.1.partner pt).1) ∉ σ ∪ projPairing X.1))
  have hGood₂_ge : ∀ X ∈ A₂, 2 * k - 4 - 4 * maxDegree d ^ 2 ≤ (Good₂ X).card := by
    intro X _
    have hreal := isRealizationEdgeSet_union_projPairing hd hk hσ X
    let Bad₁ := univ.filter (fun pt : Stub d σ ↦ pt.1 = pz.1 ∨ s(pz.1, pt.1) ∈ σ ∪ projPairing X.1)
    let Bad₂ := univ.filter (fun pt : Stub d σ ↦
      (X.1.partner pt).1 = pw.1 ∨ s(pw.1, (X.1.partner pt).1) ∈ σ ∪ projPairing X.1)
    have hBad₁_le : Bad₁.card ≤ 2 * maxDegree d ^ 2 :=
      (card_stubs_closed_neighborhood_le hreal pz.1).trans (by nlinarith)
    have hBad₂_eq : Bad₂.card =
        (univ.filter (fun pq : Stub d σ ↦
          pq.1 = pw.1 ∨ s(pw.1, pq.1) ∈ σ ∪ projPairing X.1)).card := by
      refine card_bij (fun pt _ ↦ X.1.partner pt)
        (fun pt hpt ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpt).2⟩)
        (fun _ _ _ _ h ↦ X.1.partner_bijective.injective h)
        (fun pq hpq ↦ ⟨X.1.partner pq, mem_filter.mpr ⟨mem_univ _, by
          rw [X.1.partner_partner]; exact (mem_filter.mp hpq).2⟩, X.1.partner_partner pq⟩)
    have hBad₂_le : Bad₂.card ≤ 2 * maxDegree d ^ 2 :=
      hBad₂_eq ▸ (card_stubs_closed_neighborhood_le hreal pw.1).trans (by nlinarith)
    have hsub : (univ \ {pv, pu, pz, pw}) ⊆ Good₂ X ∪ (Bad₁ ∪ Bad₂) := by
      intro pt hpt
      by_cases hg : pt ∈ Good₂ X
      · exact mem_union_left _ hg
      · refine mem_union_right _ ?_
        simp only [Good₂, mem_filter, hpt, true_and, not_and_or, not_not] at hg
        rcases hg with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by tauto⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by tauto⟩)
    have hcard4 : ({pv, pu, pz, pw} : Finset (Stub d σ)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hpzw]
      · simp [hzu.symm, hwu.symm]
      · simp [hpvu, hzv.symm, hwv.symm]
    have hbase : (univ \ ({pv, pu, pz, pw} : Finset (Stub d σ))).card = 2 * k - 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_stub hd hk hσ, hcard4]
    have hcard_u := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  let Pairs₂ := A₂.sigma Good₂
  have hPairs₂_ge : (2 * k - 4 - 4 * maxDegree d ^ 2) * A₂.card ≤ Pairs₂.card := by
    rw [card_sigma, mul_comm]
    exact card_nsmul_le_sum A₂ _ _ hGood₂_ge
  let φ₂ : (Σ _ : ValidPairing d σ, Stub d σ) → ValidPairing d σ := fun xp ↦
    if hxp : xp ∈ Pairs₂ then
      ⟨xp.1.1.transpose pw xp.2, by
        obtain ⟨hXA, hptG⟩ := mem_sigma.mp hxp
        have hpzw_X : xp.1.1.partner pz = pw :=
          (xp.1.1.mem_pairs_iff pz pw).mp (mem_filter.mp hXA).2.2
        obtain ⟨hpt_not, hav_z, hav_w⟩ := mem_filter.mp hptG
        have hpt_ne := (mem_sdiff.mp hpt_not).2
        simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hpt_ne
        exact isValidPairing_transpose_of_avoid xp.1.2 hpzw_X
          hpt_ne.2.2.1 hpt_ne.2.2.2 hav_z hav_w⟩
    else xp.1
  have hPairs₂_le : Pairs₂.card ≤ B₁.card := by
    refine card_le_card_of_injOn φ₂ ?_ ?_
    · intro xp hxp
      have hxp' : xp ∈ Pairs₂ := hxp
      dsimp only [φ₂]
      simp only [hxp', ↓reduceDIte]
      refine mem_filter.mpr ⟨mem_univ _, (Pairing.mem_pairs_iff _ pv pu).mpr ?_⟩
      obtain ⟨hXA, hptG⟩ := mem_sigma.mp hxp'
      have hpvu_X : xp.1.1.partner pv = pu :=
        (xp.1.1.mem_pairs_iff pv pu).mp (mem_filter.mp hXA).2.1
      have hpt_ne := (mem_sdiff.mp (mem_filter.mp hptG).1).2
      simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hpt_ne
      rw [Pairing.transpose_partner, Equiv.swap_apply_of_ne_of_ne hwv.symm hpt_ne.1.symm, hpvu_X,
        Equiv.swap_apply_of_ne_of_ne hwu.symm hpt_ne.2.1.symm]
    · intro xp₁ h₁ xp₂ h₂ heq
      have h₁' : xp₁ ∈ Pairs₂ := h₁
      have h₂' : xp₂ ∈ Pairs₂ := h₂
      have hval : xp₁.1.1.transpose pw xp₁.2 = xp₂.1.1.transpose pw xp₂.2 := by
        have hp1 : (φ₂ xp₁).1 = xp₁.1.1.transpose pw xp₁.2 := by
          dsimp only [φ₂]; simp only [h₁', ↓reduceDIte]
        have hp2 : (φ₂ xp₂).1 = xp₂.1.1.transpose pw xp₂.2 := by
          dsimp only [φ₂]; simp only [h₂', ↓reduceDIte]
        rw [← hp1, ← hp2, heq]
      have hpart_pz : ∀ xp ∈ Pairs₂, (xp.1.1.transpose pw xp.2).partner pz = xp.2 := by
        intro xp hxp
        obtain ⟨hXA, hptG⟩ := mem_sigma.mp hxp
        have hpzw_X : xp.1.1.partner pz = pw :=
          (xp.1.1.mem_pairs_iff pz pw).mp (mem_filter.mp hXA).2.2
        have hpt_ne := (mem_sdiff.mp (mem_filter.mp hptG).1).2
        simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hpt_ne
        rw [Pairing.transpose_partner, Equiv.swap_apply_of_ne_of_ne hpzw hpt_ne.2.2.1.symm,
          hpzw_X, Equiv.swap_apply_left]
      have ht_eq : xp₁.2 = xp₂.2 := by
        rw [← hpart_pz xp₁ h₁, hval, hpart_pz xp₂ h₂]
      have hX_eq : xp₁.1 = xp₂.1 := by
        apply Subtype.ext
        have := congrArg (Pairing.transpose pw xp₂.2) hval
        rw [ht_eq, Pairing.transpose_transpose, Pairing.transpose_transpose] at this
        exact this
      cases xp₁; cases xp₂
      dsimp at hX_eq ht_eq
      subst hX_eq ht_eq; rfl
  exact hPairs₂_ge.trans hPairs₂_le

/-- Two-pair valid marginal upper bound:
for disjoint non-diagonal stub pairs $\{\vec{v}, \vec{u}\}$ and $\{\vec{z}, \vec{w}\}$ and
$k \ge 6 \Delta^2$ with $\Delta \ge 1$,
$$\mathbb{P}_{X \sim \pi_{\mathcal{Q}}}(\{\vec{v}, \vec{u}\} \in X \wedge \{\vec{z}, \vec{w}\} \in
X) \le \frac{1}{(2k - 2 - 4\Delta^2)(2k - 4 - 4\Delta^2)}.$$ -/
theorem two_pair_valid_marginal_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hΔ : 1 ≤ maxDegree d)
    (hkΔ : 6 * maxDegree d ^ 2 ≤ k)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {pv pu pz pw : Stub d σ} (hpvu : pv ≠ pu) (hpzw : pz ≠ pw)
    (hdisj : Disjoint ({pv, pu} : Finset (Stub d σ)) {pz, pw}) :
    probExpect (validPairingProb d σ)
      (fun X ↦ if s(pv, pu) ∈ X.1.pairs ∧ s(pz, pw) ∈ X.1.pairs then 1 else 0) ≤
      1 / ((2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) *
        (2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2)) := by
  have _ : Nonempty (ValidPairing d σ) := validPairing_nonempty hd hk hσ
  have h1 := card_validPairing_single_upper hd hk hΔ hσ hpvu
  have h2 := card_validPairing_two_upper hd hk hΔ hσ hpvu hpzw hdisj
  have hprod_nat :
      (2 * k - 2 - 4 * maxDegree d ^ 2) * (2 * k - 4 - 4 * maxDegree d ^ 2) *
        (univ.filter (fun X : ValidPairing d σ ↦
          s(pv, pu) ∈ X.1.pairs ∧ s(pz, pw) ∈ X.1.pairs)).card ≤
        Fintype.card (ValidPairing d σ) := by
    calc (2 * k - 2 - 4 * maxDegree d ^ 2) * (2 * k - 4 - 4 * maxDegree d ^ 2) * _
        = (2 * k - 2 - 4 * maxDegree d ^ 2) * ((2 * k - 4 - 4 * maxDegree d ^ 2) * _) :=
          mul_assoc _ _ _
      _ ≤ (2 * k - 2 - 4 * maxDegree d ^ 2) *
            (univ.filter (fun Y : ValidPairing d σ ↦ s(pv, pu) ∈ Y.1.pairs)).card :=
          Nat.mul_le_mul_left _ h2
      _ ≤ Fintype.card (ValidPairing d σ) := h1
  have hsum :
      probExpect (validPairingProb d σ)
        (fun X ↦ if s(pv, pu) ∈ X.1.pairs ∧ s(pz, pw) ∈ X.1.pairs then 1 else 0) =
        ((univ.filter (fun X : ValidPairing d σ ↦
          s(pv, pu) ∈ X.1.pairs ∧ s(pz, pw) ∈ X.1.pairs)).card : ℝ) /
          (Fintype.card (ValidPairing d σ) : ℝ) := by
    rw [probExpect_def]
    simp only [validPairingProb_apply, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const,
      nsmul_eq_mul]
    ring
  rw [hsum]
  have hc1 : ((2 * k - 2 - 4 * maxDegree d ^ 2 : ℕ) : ℝ) =
      2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2 := by
    have : 2 + 4 * maxDegree d ^ 2 ≤ 2 * k := by nlinarith
    rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
  have hc2 : ((2 * k - 4 - 4 * maxDegree d ^ 2 : ℕ) : ℝ) =
      2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2 := by
    have : 4 + 4 * maxDegree d ^ 2 ≤ 2 * k := by nlinarith
    rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
  have hprod_real :
      (2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) *
        (2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2) *
        ((univ.filter (fun X : ValidPairing d σ ↦
          s(pv, pu) ∈ X.1.pairs ∧ s(pz, pw) ∈ X.1.pairs)).card : ℝ) ≤
        (Fintype.card (ValidPairing d σ) : ℝ) := by
    rw [← hc1, ← hc2]; exact_mod_cast hprod_nat
  have hQ_pos : 0 < (Fintype.card (ValidPairing d σ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hd1_pos : 0 < 2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (maxDegree d : ℝ) := by exact_mod_cast hΔ
    have : 6 * (maxDegree d : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hkΔ
    nlinarith
  have hd2_pos : 0 < 2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (maxDegree d : ℝ) := by exact_mod_cast hΔ
    have : 6 * (maxDegree d : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hkΔ
    nlinarith
  rw [div_le_div_iff₀ hQ_pos (mul_pos hd1_pos hd2_pos)]
  linarith

/-- Union bound on the number of valid pairings whose projection contains a distinct vertex pair
$\{v, u\}$:
$$(2k - 2 - 4\Delta^2) |\{X \in \mathcal{Q} : \{v, u\} \in \Phi(X)\}| \le \Delta^2 |\mathcal{Q}|.$$
-/
theorem card_projPairing_mem_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hΔ : 1 ≤ maxDegree d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {v u : V} (hvu : v ≠ u) :
    (2 * k - 2 - 4 * maxDegree d ^ 2) *
        (univ.filter (fun X : ValidPairing d σ ↦ s(v, u) ∈ projPairing X.1)).card ≤
      maxDegree d ^ 2 * Fintype.card (ValidPairing d σ) := by
  let Buv : Finset (Sym2 (Stub d σ)) :=
    (univ : Finset (Fin (resDeg d σ v) × Fin (resDeg d σ u))).image
      (fun ab ↦ s((⟨v, ab.1⟩ : Stub d σ), (⟨u, ab.2⟩ : Stub d σ)))
  have hBuv_card : Buv.card ≤ maxDegree d ^ 2 := by
    calc Buv.card
        ≤ (univ : Finset (Fin (resDeg d σ v) × Fin (resDeg d σ u))).card := card_image_le
      _ = resDeg d σ v * resDeg d σ u := by simp
      _ ≤ maxDegree d * maxDegree d :=
          Nat.mul_le_mul (resDeg_le_maxDegree d σ v) (resDeg_le_maxDegree d σ u)
      _ = maxDegree d ^ 2 := (sq _).symm
  have hcov :
      univ.filter (fun X : ValidPairing d σ ↦ s(v, u) ∈ projPairing X.1) ⊆
        Buv.biUnion (fun β ↦ univ.filter (fun X : ValidPairing d σ ↦ β ∈ X.1.pairs)) := by
    intro X hX
    obtain ⟨p, hp⟩ := (mem_projPairing_iff X.1 s(v, u)).mp (mem_filter.mp hX).2
    rcases p with ⟨vp, ap⟩
    rcases hq : X.1.partner ⟨vp, ap⟩ with ⟨vq, aq⟩
    rw [hq] at hp
    change s(vp, vq) = s(v, u) at hp
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine mem_biUnion.mpr ⟨s(⟨vp, ap⟩, ⟨vq, aq⟩),
        mem_image.mpr ⟨(ap, aq), mem_univ _, rfl⟩,
        mem_filter.mpr ⟨mem_univ _, (X.1.mem_pairs_iff _ _).mpr hq⟩⟩
    · refine mem_biUnion.mpr ⟨s(⟨vq, aq⟩, ⟨vp, ap⟩),
        mem_image.mpr ⟨(aq, ap), mem_univ _, rfl⟩,
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [Sym2.eq_swap]; exact (X.1.mem_pairs_iff _ _).mpr hq
  have hterm : ∀ β ∈ Buv,
      (2 * k - 2 - 4 * maxDegree d ^ 2) *
        (univ.filter (fun X : ValidPairing d σ ↦ β ∈ X.1.pairs)).card ≤
        Fintype.card (ValidPairing d σ) := by
    intro β hβ
    obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp hβ
    have hne : (⟨v, a⟩ : Stub d σ) ≠ ⟨u, b⟩ := fun h ↦ hvu (congrArg Sigma.fst h)
    exact card_validPairing_single_upper hd hk hΔ hσ hne
  calc (2 * k - 2 - 4 * maxDegree d ^ 2) *
        (univ.filter (fun X : ValidPairing d σ ↦ s(v, u) ∈ projPairing X.1)).card
      ≤ (2 * k - 2 - 4 * maxDegree d ^ 2) *
          (Buv.biUnion (fun β ↦ univ.filter (fun X : ValidPairing d σ ↦ β ∈ X.1.pairs))).card :=
        Nat.mul_le_mul_left _ (card_le_card hcov)
    _ ≤ (2 * k - 2 - 4 * maxDegree d ^ 2) *
          ∑ β ∈ Buv, (univ.filter (fun X : ValidPairing d σ ↦ β ∈ X.1.pairs)).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ β ∈ Buv, (2 * k - 2 - 4 * maxDegree d ^ 2) *
          (univ.filter (fun X : ValidPairing d σ ↦ β ∈ X.1.pairs)).card := mul_sum _ _ _
    _ ≤ ∑ _ ∈ Buv, Fintype.card (ValidPairing d σ) := sum_le_sum hterm
    _ = Buv.card * Fintype.card (ValidPairing d σ) := by rw [sum_const, smul_eq_mul]
    _ ≤ maxDegree d ^ 2 * Fintype.card (ValidPairing d σ) :=
        Nat.mul_le_mul_right _ hBuv_card

/-- Set of oriented third-pair start stubs $\vec{u'}$ admitting a valid three-pair surgery
replacing $\{\vec{v}, \vec{z}\}, \{\vec{u}, \vec{w}\}, \{\vec{u'}, \vec{v'}\}$ with
$\{\vec{v}, \vec{u}\}, \{\vec{z}, \vec{u'}\}, \{\vec{w}, \vec{v'}\}$. -/
def goodSwapStubs (d : V → ℕ) (σ : Finset (Sym2 V))
    (pv pu : Stub d σ) (X : ValidPairing d σ) : Finset (Stub d σ) :=
  (univ \ {pv, pu, X.1.partner pv, X.1.partner pu}).filter (fun pu' ↦
    (pu'.1 ≠ (X.1.partner pv).1 ∧ s((X.1.partner pv).1, pu'.1) ∉ σ ∪ projPairing X.1) ∧
    ((X.1.partner pu').1 ≠ (X.1.partner pu).1 ∧
      s((X.1.partner pu).1, (X.1.partner pu').1) ∉ σ ∪ projPairing X.1))

lemma mem_goodSwapStubs_iff {d : V → ℕ} {σ : Finset (Sym2 V)}
    {pv pu : Stub d σ} {X : ValidPairing d σ} {pu' : Stub d σ} :
    pu' ∈ goodSwapStubs d σ pv pu X ↔
      pu' ∈ univ \ {pv, pu, X.1.partner pv, X.1.partner pu} ∧
      ((pu'.1 ≠ (X.1.partner pv).1 ∧ s((X.1.partner pv).1, pu'.1) ∉ σ ∪ projPairing X.1) ∧
       ((X.1.partner pu').1 ≠ (X.1.partner pu).1 ∧
        s((X.1.partner pu).1, (X.1.partner pu').1) ∉ σ ∪ projPairing X.1)) := by
  unfold goodSwapStubs
  exact mem_filter

theorem card_goodSwapStubs_ge {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hΔ : 1 ≤ maxDegree d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {pv pu : Stub d σ} (hpvu : pv ≠ pu) {X : ValidPairing d σ}
    (hnot : s(pv, pu) ∉ X.1.pairs) :
    2 * k - 4 - 4 * maxDegree d ^ 2 ≤ (goodSwapStubs d σ pv pu X).card := by
  set pz := X.1.partner pv
  set pw := X.1.partner pu
  have hzv : pz ≠ pv := X.1.loopless pv
  have hwu : pw ≠ pu := X.1.loopless pu
  have hzu : pz ≠ pu := fun h ↦ hnot ((X.1.mem_pairs_iff pv pu).mpr h)
  have hwv : pw ≠ pv := fun h ↦ hnot ((X.1.mem_pairs_iff pv pu).mpr
    (by
      have hp := X.1.partner_partner pu
      rw [show X.1.partner pu = pw from rfl, h] at hp
      exact hp))
  have hzw : pz ≠ pw := fun h ↦ hpvu (X.1.partner_bijective.injective h)
  have hreal := isRealizationEdgeSet_union_projPairing hd hk hσ X
  let Bad₁ := univ.filter (fun pu' : Stub d σ ↦
    pu'.1 = pz.1 ∨ s(pz.1, pu'.1) ∈ σ ∪ projPairing X.1)
  let Bad₂ := univ.filter (fun pu' : Stub d σ ↦
    (X.1.partner pu').1 = pw.1 ∨ s(pw.1, (X.1.partner pu').1) ∈ σ ∪ projPairing X.1)
  have hBad₁_le : Bad₁.card ≤ 2 * maxDegree d ^ 2 :=
    (card_stubs_closed_neighborhood_le hreal pz.1).trans (by nlinarith)
  have hBad₂_eq : Bad₂.card =
      (univ.filter (fun pv' : Stub d σ ↦
        pv'.1 = pw.1 ∨ s(pw.1, pv'.1) ∈ σ ∪ projPairing X.1)).card := by
    refine card_bij (fun pu' _ ↦ X.1.partner pu')
      (fun pu' hpu' ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpu').2⟩)
      (fun _ _ _ _ h ↦ X.1.partner_bijective.injective h)
      (fun pv' hpv' ↦ ⟨X.1.partner pv', mem_filter.mpr ⟨mem_univ _, by
        rw [X.1.partner_partner]; exact (mem_filter.mp hpv').2⟩, X.1.partner_partner pv'⟩)
  have hBad₂_le : Bad₂.card ≤ 2 * maxDegree d ^ 2 :=
    hBad₂_eq ▸ (card_stubs_closed_neighborhood_le hreal pw.1).trans (by nlinarith)
  have hsub : (univ \ {pv, pu, pz, pw}) ⊆ goodSwapStubs d σ pv pu X ∪ (Bad₁ ∪ Bad₂) := by
    intro pu' hpu'
    by_cases hg : pu' ∈ goodSwapStubs d σ pv pu X
    · exact mem_union_left _ hg
    · refine mem_union_right _ ?_
      rw [mem_goodSwapStubs_iff] at hg
      by_cases h1 : pu'.1 = pz.1 ∨ s(pz.1, pu'.1) ∈ σ ∪ projPairing X.1
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
      · by_cases h2 :
            (X.1.partner pu').1 = pw.1 ∨ s(pw.1, (X.1.partner pu').1) ∈ σ ∪ projPairing X.1
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
        · push Not at h1 h2
          exact absurd ⟨hpu', h1, h2⟩ hg
  have hcard4 : ({pv, pu, pz, pw} : Finset (Stub d σ)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hzw]
    · simp [hzu.symm, hwu.symm]
    · simp [hpvu, hzv.symm, hwv.symm]
  have hbase : (univ \ ({pv, pu, pz, pw} : Finset (Stub d σ))).card = 2 * k - 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_stub hd hk hσ, hcard4]
  have hcard_u := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  omega

/-- Validity of `Pairing.threePairSwap pv pu pu' X.1` when $\{v, u\} \in
\mathcal{R}_{\mathbf{d}}^{(\sigma)}(1)$, $\{v, u\} \notin \Phi(X)$, and $\vec{u'} \in
\mathrm{goodSwapStubs}$. -/
theorem isValidPairing_threePairSwap {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (_hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {pv pu : Stub d σ}
    (hlink1 : ({s(pv.1, pu.1)} : Finset (Sym2 V)) ∈ ((switchComplex d).link σ).level 1)
    {X : ValidPairing d σ} (hnot_proj : s(pv.1, pu.1) ∉ projPairing X.1)
    {pu' : Stub d σ} (hpu' : pu' ∈ goodSwapStubs d σ pv pu X) :
    IsValidPairing d σ (Pairing.threePairSwap pv pu pu' X.1) ∧
      s(pv, pu) ∈ (Pairing.threePairSwap pv pu pu' X.1).pairs := by
  have hX' := isValidPairing_def d σ X.1 ▸ X.2
  have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
  obtain ⟨hdisj_vu_σ, hunion_vu, _⟩ :=
    (SimplicialComplex.mem_link_level_iff hσX 1 {s(pv.1, pu.1)}).mp hlink1
  have hvu_not_σ : s(pv.1, pu.1) ∉ σ :=
    disjoint_right.mp hdisj_vu_σ (mem_singleton_self _)
  have hvu_ne : pv.1 ≠ pu.1 := by
    obtain ⟨τ, hτ, hsub⟩ := (mem_switchComplex_iff hd _).mp hunion_vu
    have hnd := (isLooplessEdgeSet_def τ ▸ (isRealizationEdgeSet_def d τ ▸ hτ).1)
      s(pv.1, pu.1) (hsub (mem_union_right _ (mem_singleton_self _)))
    rwa [Sym2.mk_isDiag_iff] at hnd
  have hpvu : pv ≠ pu := fun h ↦ hvu_ne (congrArg Sigma.fst h)
  have hnot_pair : s(pv, pu) ∉ X.1.pairs := fun hm ↦
    hnot_proj ((mem_projPairing_iff X.1 _).mpr ⟨pv, by rw [(X.1.mem_pairs_iff pv pu).mp hm]⟩)
  obtain ⟨hpu'_sdiff, hav_z, hav_w⟩ := mem_filter.mp hpu'
  have hpu'_not4 : pu' ∉ ({pv, pu, X.1.partner pv, X.1.partner pu} : Finset (Stub d σ)) :=
    (mem_sdiff.mp hpu'_sdiff).2
  obtain ⟨hYv, _, _, _, _, _, _, hpairs_Y, _⟩ :=
    Pairing.threePairSwap_spec hpvu hnot_pair hpu'_not4
  set Y := Pairing.threePairSwap pv pu pu' X.1
  set pz := X.1.partner pv
  set pw := X.1.partner pu
  set pv' := X.1.partner pu'
  refine ⟨?_, (Y.mem_pairs_iff pv pu).mpr hYv⟩
  -- Distinctness of the three new projected edges
  have he01 : s(pv.1, pu.1) ≠ s(pz.1, pu'.1) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hvz, _⟩ | ⟨_, huz⟩
    · exact hX'.1 pv hvz
    · exact hnot_proj ((mem_projPairing_iff X.1 _).mpr ⟨pv, by rw [← huz]⟩)
  have he02 : s(pv.1, pu.1) ≠ s(pw.1, pv'.1) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hvw, _⟩ | ⟨_, huw⟩
    · exact hnot_proj ((mem_projPairing_iff X.1 _).mpr
        ⟨pu, by rw [← hvw, Sym2.eq_swap]⟩)
    · exact hX'.1 pu huw
  have he12 : s(pz.1, pu'.1) ≠ s(pw.1, pv'.1) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hu'v'⟩ | ⟨hzv', _⟩
    · exact hX'.1 pu' hu'v'
    · exact hav_z.2 (mem_union_right _ ((mem_projPairing_iff X.1 _).mpr
        ⟨pu', by rw [hzv', Sym2.eq_swap]⟩))
  rw [isValidPairing_def]
  have hmem_Y : ∀ p : Stub d σ, s(p, Y.partner p) ∈ Y.pairs :=
    fun p ↦ (Y.mem_pairs_iff p _).mpr rfl
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p q heq ↦ ?_⟩
  · have hm := hpairs_Y ▸ hmem_Y p
    rcases mem_union.mp hm with hold | hnew
    · have hpX := (mem_sdiff.mp hold).1
      rw [← (X.1.mem_pairs_iff p (Y.partner p)).mp hpX]
      exact hX'.1 p
    · rcases mem_insert.mp hnew with h0 | h12
      · rcases Sym2.eq_iff.mp h0 with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> rw [hq]
        · exact hvu_ne
        · exact hvu_ne.symm
      · rcases mem_insert.mp h12 with h1 | h2
        · rcases Sym2.eq_iff.mp h1 with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> rw [hq]
          · exact hav_z.1.symm
          · exact hav_z.1
        · rcases Sym2.eq_iff.mp (mem_singleton.mp h2) with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> rw [hq]
          · exact hav_w.1.symm
          · exact hav_w.1
  · have hm := hpairs_Y ▸ hmem_Y p
    rcases mem_union.mp hm with hold | hnew
    · have hpX := (mem_sdiff.mp hold).1
      rw [← (X.1.mem_pairs_iff p (Y.partner p)).mp hpX]
      exact hX'.2.1 p
    · rcases mem_insert.mp hnew with h0 | h12
      · have he : s(p.1, (Y.partner p).1) = s(pv.1, pu.1) := by
          simpa [Sym2.map_mk] using congrArg (Sym2.map Sigma.fst) h0
        rw [he]; exact hvu_not_σ
      · rcases mem_insert.mp h12 with h1 | h2
        · have he : s(p.1, (Y.partner p).1) = s(pz.1, pu'.1) := by
            simpa [Sym2.map_mk] using congrArg (Sym2.map Sigma.fst) h1
          rw [he]; exact fun hc ↦ hav_z.2 (mem_union_left _ hc)
        · have he : s(p.1, (Y.partner p).1) = s(pw.1, pv'.1) := by
            simpa [Sym2.map_mk] using congrArg (Sym2.map Sigma.fst) (mem_singleton.mp h2)
          rw [he]; exact fun hc ↦ hav_w.2 (mem_union_left _ hc)
  · have hmap_not_X :
        ∀ γ ∈ ({s(pv, pu), s(pz, pu'), s(pw, pv')} : Finset (Sym2 (Stub d σ))),
          Sym2.map Sigma.fst γ ∉ projPairing X.1 := by
      intro γ hγ
      rcases mem_insert.mp hγ with rfl | h12
      · simp only [Sym2.map_mk]; exact hnot_proj
      · rcases mem_insert.mp h12 with rfl | h2
        · simp only [Sym2.map_mk]; exact fun hc ↦ hav_z.2 (mem_union_right _ hc)
        · rw [mem_singleton.mp h2]; simp only [Sym2.map_mk]
          exact fun hc ↦ hav_w.2 (mem_union_right _ hc)
    have hinj_Y : ∀ α ∈ Y.pairs, ∀ β ∈ Y.pairs,
        Sym2.map Sigma.fst α = Sym2.map Sigma.fst β → α = β := by
      intro α hα β hβ hmap
      rw [hpairs_Y] at hα hβ
      rcases mem_union.mp hα with hα1 | hα2 <;> rcases mem_union.mp hβ with hβ1 | hβ2
      · exact injOn_projPairing X.2 (mem_sdiff.mp hα1).1 (mem_sdiff.mp hβ1).1 hmap
      · exfalso
        exact hmap_not_X β hβ2 (hmap ▸ mem_projPairing_of_mem_pairs (mem_sdiff.mp hα1).1)
      · exfalso
        exact hmap_not_X α hα2 (hmap.symm ▸ mem_projPairing_of_mem_pairs (mem_sdiff.mp hβ1).1)
      · rcases mem_insert.mp hα2 with rfl | hα12 <;> rcases mem_insert.mp hβ2 with rfl | hβ12
        · rfl
        · rcases mem_insert.mp hβ12 with rfl | hβs
          · simp only [Sym2.map_mk] at hmap; exact absurd hmap he01
          · rw [mem_singleton.mp hβs] at hmap
            simp only [Sym2.map_mk] at hmap; exact absurd hmap he02
        · rcases mem_insert.mp hα12 with rfl | hαs
          · simp only [Sym2.map_mk] at hmap; exact absurd hmap.symm he01
          · rw [mem_singleton.mp hαs] at hmap
            simp only [Sym2.map_mk] at hmap; exact absurd hmap.symm he02
        · rcases mem_insert.mp hα12 with rfl | hαs <;> rcases mem_insert.mp hβ12 with rfl | hβs
          · rfl
          · rw [mem_singleton.mp hβs] at hmap
            simp only [Sym2.map_mk] at hmap; exact absurd hmap he12
          · rw [mem_singleton.mp hαs] at hmap
            simp only [Sym2.map_mk] at hmap; exact absurd hmap.symm he12
          · rw [mem_singleton.mp hαs, mem_singleton.mp hβs]
    have hpair_eq := hinj_Y _ (hmem_Y p) _ (hmem_Y q)
      (by simpa [Sym2.map_mk] using heq)
    rcases Sym2.eq_iff.mp hpair_eq with ⟨rfl, _⟩ | ⟨_, h2⟩
    · exact Or.inl rfl
    · exact Or.inr h2.symm

/-- Single-pair valid marginal bounds:
if $k \ge 6 \Delta^2$ and $\alpha = \{\vec{v}, \vec{u}\} \in \binom{\mathcal{S}}{2}$ satisfies
$\{\{v, u\}\} \in \mathcal{R}_{\mathbf{d}}^{(\sigma)}(1)$, then
$$\frac{1 - 5\Delta^2 / k}{2k} \le p_\alpha \le \frac{1}{2k - 2 - 4\Delta^2}.$$ -/
theorem single_pair_marginals {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hkΔ : 6 * maxDegree d ^ 2 ≤ k)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {pv pu : Stub d σ}
    (hlink1 : ({s(pv.1, pu.1)} : Finset (Sym2 V)) ∈ ((switchComplex d).link σ).level 1) :
    (1 - 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) / (2 * (k : ℝ)) ≤
      validMarginal d σ s(pv, pu) ∧
    validMarginal d σ s(pv, pu) ≤
      1 / (2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) := by
  have _ : Nonempty (ValidPairing d σ) := validPairing_nonempty hd hk hσ
  have hΔ : 1 ≤ maxDegree d :=
    Nat.succ_le_of_lt (lt_of_lt_of_le pv.2.pos (resDeg_le_maxDegree d σ pv.1))
  have hvu_ne : pv.1 ≠ pu.1 := by
    have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
    obtain ⟨_, hunion_vu, _⟩ :=
      (SimplicialComplex.mem_link_level_iff hσX 1 {s(pv.1, pu.1)}).mp hlink1
    obtain ⟨τ, hτ, hsub⟩ := (mem_switchComplex_iff hd _).mp hunion_vu
    have hnd := (isLooplessEdgeSet_def τ ▸ (isRealizationEdgeSet_def d τ ▸ hτ).1)
      s(pv.1, pu.1) (hsub (mem_union_right _ (mem_singleton_self _)))
    rwa [Sym2.mk_isDiag_iff] at hnd
  have hpvu : pv ≠ pu := fun h ↦ hvu_ne (congrArg Sigma.fst h)
  let B' := univ.filter (fun Y : ValidPairing d σ ↦ s(pv, pu) ∈ Y.1.pairs)
  let A' := univ.filter (fun X : ValidPairing d σ ↦ s(pv.1, pu.1) ∉ projPairing X.1)
  have hQ_pos : 0 < (Fintype.card (ValidPairing d σ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hk_ge6 : 6 ≤ k := by nlinarith
  have hk_pos : 0 < (k : ℝ) := by positivity
  rw [validMarginal_eq_card_div]
  refine ⟨?_, ?_⟩
  · -- Lower bound via threePairSwap injection from A'.sigma goodSwapStubs into B' × S × S
    let Pairs' := A'.sigma (goodSwapStubs d σ pv pu)
    have hPairs'_ge : (2 * k - 4 - 4 * maxDegree d ^ 2) * A'.card ≤ Pairs'.card := by
      rw [card_sigma, mul_comm]
      refine card_nsmul_le_sum A' _ _ fun X hX ↦ ?_
      have hnot_pair : s(pv, pu) ∉ X.1.pairs := fun hm ↦
        (mem_filter.mp hX).2
          ((mem_projPairing_iff X.1 _).mpr ⟨pv, by rw [(X.1.mem_pairs_iff pv pu).mp hm]⟩)
      exact card_goodSwapStubs_ge hd hk hΔ hσ hpvu hnot_pair
    let φ_low : (Σ _ : ValidPairing d σ, Stub d σ) →
        ValidPairing d σ × (Stub d σ × Stub d σ) := fun xp ↦
      if hxp : xp ∈ Pairs' then
        let hv := isValidPairing_threePairSwap hd hk hσ hlink1
          (mem_filter.mp (mem_sigma.mp hxp).1).2 (mem_sigma.mp hxp).2
        (⟨Pairing.threePairSwap pv pu xp.2 xp.1.1, hv.1⟩,
          (xp.1.1.partner pv, xp.1.1.partner pu))
      else (xp.1, (pv, pu))
    have hPairs'_le : Pairs'.card ≤ B'.card * (4 * k ^ 2) := by
      have hrhs : (B' ×ˢ ((univ : Finset (Stub d σ)) ×ˢ (univ : Finset (Stub d σ)))).card =
          B'.card * (4 * k ^ 2) := by
        rw [card_product, card_product, card_univ, card_stub hd hk hσ]
        ring
      rw [← hrhs]
      refine card_le_card_of_injOn φ_low ?_ ?_
      · intro xp hxp
        have hxp' : xp ∈ Pairs' := hxp
        dsimp only [φ_low]
        simp only [hxp', ↓reduceDIte]
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
          mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩
        exact (isValidPairing_threePairSwap hd hk hσ hlink1
          (mem_filter.mp (mem_sigma.mp hxp').1).2 (mem_sigma.mp hxp').2).2
      · intro xp₁ h₁ xp₂ h₂ heq
        have h₁' : xp₁ ∈ Pairs' := h₁
        have h₂' : xp₂ ∈ Pairs' := h₂
        dsimp only [φ_low] at heq
        simp only [h₁', h₂', ↓reduceDIte, Prod.mk.injEq] at heq
        obtain ⟨hY_sub, hpz_eq, hpw_eq⟩ := heq
        have hY_eq : Pairing.threePairSwap pv pu xp₁.2 xp₁.1.1 =
            Pairing.threePairSwap pv pu xp₂.2 xp₂.1.1 := congrArg Subtype.val hY_sub
        have hspec1 := Pairing.threePairSwap_spec hpvu
          (fun hm ↦ (mem_filter.mp (mem_sigma.mp h₁').1).2
            ((mem_projPairing_iff xp₁.1.1 _).mpr ⟨pv, by rw [(xp₁.1.1.mem_pairs_iff pv pu).mp hm]⟩))
          (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp h₁').2).1).2
        have hspec2 := Pairing.threePairSwap_spec hpvu
          (fun hm ↦ (mem_filter.mp (mem_sigma.mp h₂').1).2
            ((mem_projPairing_iff xp₂.1.1 _).mpr ⟨pv, by rw [(xp₂.1.1.mem_pairs_iff pv pu).mp hm]⟩))
          (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp h₂').2).1).2
        have hu'_eq : xp₁.2 = xp₂.2 := by
          rw [← hspec1.2.2.1, hY_eq, hpz_eq, hspec2.2.2.1]
        have hX_eq : xp₁.1 = xp₂.1 := by
          apply Subtype.ext
          rw [← hspec1.2.2.2.2.2.2.2.2, ← hspec2.2.2.2.2.2.2.2.2, hY_eq, hpz_eq, hpw_eq]
        cases xp₁; cases xp₂
        dsimp at hX_eq hu'_eq
        subst hX_eq hu'_eq; rfl
    have hedge_nat : (2 * k - 4 - 4 * maxDegree d ^ 2) * A'.card ≤ B'.card * (4 * k ^ 2) :=
      hPairs'_ge.trans hPairs'_le
    -- Complement bound on A' from card_projPairing_mem_le
    let C' := univ.filter (fun X : ValidPairing d σ ↦ s(pv.1, pu.1) ∈ projPairing X.1)
    have hcompl : A'.card + C'.card = Fintype.card (ValidPairing d σ) := by
      rw [← card_univ]
      have hdisj_AC : Disjoint A' C' := disjoint_left.mpr fun X hA hC ↦
        (mem_filter.mp hA).2 (mem_filter.mp hC).2
      have hunion_AC : A' ∪ C' = univ := by
        ext X; simp only [A', C', mem_union, mem_filter, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hdisj_AC, hunion_AC]
    have hΔ2_ge1 : 1 ≤ maxDegree d ^ 2 := one_le_pow₀ hΔ
    have hC'_le : k * C'.card ≤ maxDegree d ^ 2 * Fintype.card (ValidPairing d σ) := by
      have hk_le_2k : k ≤ 2 * k - 2 - 4 * maxDegree d ^ 2 := by omega
      exact (Nat.mul_le_mul_right _ hk_le_2k).trans
        (card_projPairing_mem_le hd hk hΔ hσ hvu_ne)
    have hA'_ge : (k - maxDegree d ^ 2) * Fintype.card (ValidPairing d σ) ≤ k * A'.card := by
      have hk_ge_Δ : maxDegree d ^ 2 ≤ k := by omega
      zify [hk_ge_Δ] at hcompl hC'_le ⊢
      nlinarith
    have h2k_ge : 2 * (k - 4 * maxDegree d ^ 2) ≤ 2 * k - 4 - 4 * maxDegree d ^ 2 := by omega
    have hcomb_nat :
        2 * (k - 4 * maxDegree d ^ 2) * (k - maxDegree d ^ 2) *
          Fintype.card (ValidPairing d σ) ≤
          4 * k ^ 3 * B'.card := by
      calc 2 * (k - 4 * maxDegree d ^ 2) * (k - maxDegree d ^ 2) *
            Fintype.card (ValidPairing d σ)
          = 2 * (k - 4 * maxDegree d ^ 2) *
              ((k - maxDegree d ^ 2) * Fintype.card (ValidPairing d σ)) := by ring
        _ ≤ 2 * (k - 4 * maxDegree d ^ 2) * (k * A'.card) :=
            Nat.mul_le_mul_left _ hA'_ge
        _ ≤ (2 * k - 4 - 4 * maxDegree d ^ 2) * (k * A'.card) :=
            Nat.mul_le_mul_right _ h2k_ge
        _ = k * ((2 * k - 4 - 4 * maxDegree d ^ 2) * A'.card) := by ring
        _ ≤ k * (B'.card * (4 * k ^ 2)) := Nat.mul_le_mul_left _ hedge_nat
        _ = 4 * k ^ 3 * B'.card := by ring
    have h4Δ : 4 * maxDegree d ^ 2 ≤ k := by omega
    have h1Δ : maxDegree d ^ 2 ≤ k := by omega
    have hcomb_real :
        2 * ((k : ℝ) - 4 * (maxDegree d : ℝ) ^ 2) * ((k : ℝ) - (maxDegree d : ℝ) ^ 2) *
          (Fintype.card (ValidPairing d σ) : ℝ) ≤
          4 * (k : ℝ) ^ 3 * (B'.card : ℝ) := by
      have hc4 : ((k - 4 * maxDegree d ^ 2 : ℕ) : ℝ) = (k : ℝ) - 4 * (maxDegree d : ℝ) ^ 2 := by
        rw [Nat.cast_sub h4Δ]; push_cast; rfl
      have hc1 : ((k - maxDegree d ^ 2 : ℕ) : ℝ) = (k : ℝ) - (maxDegree d : ℝ) ^ 2 := by
        rw [Nat.cast_sub h1Δ]; push_cast; rfl
      have hcast :
          ((2 * (k - 4 * maxDegree d ^ 2) * (k - maxDegree d ^ 2) *
            Fintype.card (ValidPairing d σ) : ℕ) : ℝ) ≤
          ((4 * k ^ 3 * B'.card : ℕ) : ℝ) := by exact_mod_cast hcomb_nat
      push_cast at hcast
      rwa [hc4, hc1] at hcast
    rw [div_le_div_iff₀ (by positivity) hQ_pos]
    have hsub_prod :
        (k : ℝ) * ((k : ℝ) - 5 * (maxDegree d : ℝ) ^ 2) ≤
          ((k : ℝ) - 4 * (maxDegree d : ℝ) ^ 2) * ((k : ℝ) - (maxDegree d : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((maxDegree d : ℝ) ^ 2)]
    have hstep1 :
        2 * (k : ℝ) * ((k : ℝ) - 5 * (maxDegree d : ℝ) ^ 2) *
          (Fintype.card (ValidPairing d σ) : ℝ) ≤
          4 * (k : ℝ) ^ 3 * (B'.card : ℝ) := by
      calc 2 * (k : ℝ) * ((k : ℝ) - 5 * (maxDegree d : ℝ) ^ 2) *
            (Fintype.card (ValidPairing d σ) : ℝ)
          = 2 * ((k : ℝ) * ((k : ℝ) - 5 * (maxDegree d : ℝ) ^ 2)) *
              (Fintype.card (ValidPairing d σ) : ℝ) := by ring
        _ ≤ 2 * (((k : ℝ) - 4 * (maxDegree d : ℝ) ^ 2) * ((k : ℝ) - (maxDegree d : ℝ) ^ 2)) *
              (Fintype.card (ValidPairing d σ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsub_prod (by norm_num)) hQ_pos.le
        _ = 2 * ((k : ℝ) - 4 * (maxDegree d : ℝ) ^ 2) * ((k : ℝ) - (maxDegree d : ℝ) ^ 2) *
              (Fintype.card (ValidPairing d σ) : ℝ) := by ring
        _ ≤ 4 * (k : ℝ) ^ 3 * (B'.card : ℝ) := hcomb_real
    have hlhs_eq :
        (1 - 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) * (Fintype.card (ValidPairing d σ) : ℝ) *
          (2 * (k : ℝ)) ^ 2 =
        2 * (k : ℝ) * ((k : ℝ) - 5 * (maxDegree d : ℝ) ^ 2) *
          (Fintype.card (ValidPairing d σ) : ℝ) * 2 := by
      field_simp [hk_pos.ne']
    have hrhs_eq :
        (B'.card : ℝ) * (2 * (k : ℝ)) * (2 * (k : ℝ)) ^ 2 =
          4 * (k : ℝ) ^ 3 * (B'.card : ℝ) * 2 := by ring
    have h2k_sq_pos : 0 < (2 * (k : ℝ)) ^ 2 := by positivity
    exact le_of_mul_le_mul_right (by linarith) h2k_sq_pos
  · -- Upper bound from card_validPairing_single_upper
    have hup := card_validPairing_single_upper hd hk hΔ hσ hpvu
    have hc : ((2 * k - 2 - 4 * maxDegree d ^ 2 : ℕ) : ℝ) =
        2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2 := by
      have : 2 + 4 * maxDegree d ^ 2 ≤ 2 * k := by nlinarith
      rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
    have hup_real :
        (2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) * (B'.card : ℝ) ≤
          (Fintype.card (ValidPairing d σ) : ℝ) := by
      rw [← hc]; exact_mod_cast hup
    have hden_pos : 0 < 2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (maxDegree d : ℝ) := by exact_mod_cast hΔ
      have : 6 * (maxDegree d : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hkΔ
      nlinarith
    rw [div_le_div_iff₀ hQ_pos hden_pos]
    linarith

/-- Simplified single-pair marginal bounds $1/(4k) \le p_\alpha \le 1/k$ when $k \ge 10\Delta^2$
(`v4.tex:899-901`). -/
theorem single_pair_marginals_simplified {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hkΔ : 10 * maxDegree d ^ 2 ≤ k)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {pv pu : Stub d σ}
    (hlink1 : ({s(pv.1, pu.1)} : Finset (Sym2 V)) ∈ ((switchComplex d).link σ).level 1) :
    1 / (4 * (k : ℝ)) ≤ validMarginal d σ s(pv, pu) ∧
    validMarginal d σ s(pv, pu) ≤ 1 / (k : ℝ) := by
  have hΔ : 1 ≤ maxDegree d :=
    Nat.succ_le_of_lt (lt_of_lt_of_le pv.2.pos (resDeg_le_maxDegree d σ pv.1))
  have hΔ_real : (1 : ℝ) ≤ (maxDegree d : ℝ) := by exact_mod_cast hΔ
  have hkΔ_real : 10 * (maxDegree d : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hkΔ
  have hk_pos : 0 < (k : ℝ) := by nlinarith
  obtain ⟨hlow, hhigh⟩ := single_pair_marginals hd hk (by omega) hσ hlink1
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hlow
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ) := by
      rw [le_sub_comm, div_le_iff₀ hk_pos]; nlinarith
    nlinarith
  · refine hhigh.trans ?_
    rw [one_div_le_one_div (by nlinarith) hk_pos]
    nlinarith

end ValidMarginalBounds

end Papers.arxiv_2610_09506
