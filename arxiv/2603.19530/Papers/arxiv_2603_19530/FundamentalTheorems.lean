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

public import Papers.arxiv_2603_19530.CombinedModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental Theorems of Two-Layered LME Mechanisms and Carbon Footprint Theorem

Formalization of Section 3 of `arXiv:2603.19530v1` (*On Locational Marginal Emissions in
Electricity Markets: A Two-Layered Dispatch Mechanism and Its Fundamental Theorems*), establishing
decentralized equilibrium support and total-emissions accounting for two-layered LMP/LME
electricity market mechanisms:

1. **Decentralized Carbon Profit Objective**:
   - `GenCarbonBestResp`: two-tiered generator best-response predicate requiring primary LMP profit
     maximization (`GenLMPBestResp`) and secondary minimization of the generator carbon account
     `(σ_g - LME_{bus(g)}) * P^G_g` over `GenLMPBestResp`.
   - Pointwise boundary and uniqueness characterizations of `GenLMPBestResp` and
     `GenCarbonBestResp`.
2. **First Fundamental Theorem of LME Mechanisms**:
   - `dcopfEmissions_sub_le_carbon_congestion_slack`: exact excess-emissions bound in terms of
     carbon line-congestion slacks.
   - `first_fundamental_theorem_lme` and `first_fundamental_theorem_lme_uncongested`: sufficiency
     of decentralized carbon best response together with primal feasibility and economic/carbon
     line-congestion complementary slackness for Combined-Model and lexicographic DC-OPF
     optimality.
3. **Second Fundamental Theorem of LME Mechanisms**:
   - `second_fundamental_theorem_lme`, `second_fundamental_theorem_lme_bounds`, and
     `exists_lme_supporting_dispatch`: unconditional necessity showing that any optimal primal–dual
     solution of the Combined Model (and any lexicographically optimal DC-OPF dispatch) is
     supported by its extended LME and LMP signals.
4. **The Carbon Footprint Theorem**:
   - `lmp_financial_balance`: LMP total-cost balance across loads, generators, and lines.
   - `carbon_footprint_theorem`, `carbon_footprint_theorem_of_lexOptimal`, and
     `carbon_footprint_theorem_uncongested`: unconditional additivity showing that load, generator,
     and transmission line carbon accounts sum identically to total system carbon emissions.

## Main declarations

- `Papers.arxiv_2603_19530.GenCarbonBestResp`,
  `Papers.arxiv_2603_19530.genCarbonBestResp_def`,
  `Papers.arxiv_2603_19530.genCarbonBestResp_iff`,
  `Papers.arxiv_2603_19530.GenCarbonBestResp.lmpBestResp`,
  `Papers.arxiv_2603_19530.GenCarbonBestResp.carbon_le`,
  `Papers.arxiv_2603_19530.GenLMPBestResp.eq_of_cost_ne_lmp`,
  `Papers.arxiv_2603_19530.GenLMPBestResp.eq_pMin_of_lmp_lt_cost`,
  `Papers.arxiv_2603_19530.GenLMPBestResp.eq_pMax_of_cost_lt_lmp`.
- `Papers.arxiv_2603_19530.CombinedOptimal.lexDCOPFOptimal`,
  `Papers.arxiv_2603_19530.dcopfEmissions_sub_le_carbon_congestion_slack`,
  `Papers.arxiv_2603_19530.first_fundamental_theorem_lme`,
  `Papers.arxiv_2603_19530.first_fundamental_theorem_lme_uncongested`.
- `Papers.arxiv_2603_19530.second_fundamental_theorem_lme`,
  `Papers.arxiv_2603_19530.second_fundamental_theorem_lme_bounds`,
  `Papers.arxiv_2603_19530.exists_lme_supporting_dispatch`.
- `Papers.arxiv_2603_19530.lmp_financial_balance`,
  `Papers.arxiv_2603_19530.carbon_footprint_theorem`,
  `Papers.arxiv_2603_19530.carbon_footprint_theorem_of_lexOptimal`,
  `Papers.arxiv_2603_19530.carbon_footprint_theorem_uncongested`.

## Source correspondence

- `managment_science_paper.tex` (`arXiv:2603.19530v1`):
  Section 3 (Eq. (36), Theorem 3, Theorem 4, Theorem 5 / Eq. (56)).

## Formalization Notes

- Theorem 3: in the proof of the First Fundamental Theorem of LME Mechanisms, the sign of
  the nodal incidence identity reverses the orientation of `Δf_l * (p_{π,i} - p_{π,j})`, so the
  excess emissions bound carries nonnegative carbon line-congestion slacks rather than nonpositive
  ones. Without economic and carbon line-congestion complementary slackness, a feasible dispatch
  satisfying `GenCarbonBestResp` for every generator can fail to minimize total emissions even when
  all generators have zero carbon-account slopes; `first_fundamental_theorem_lme` therefore includes
  economic and carbon line-congestion complementary slackness (matching
  `lmp_first_fundamental_theorem`), while `first_fundamental_theorem_lme_uncongested` recovers the
  unconstrained statement when congestion multipliers vanish.
-/

open scoped BigOperators

namespace Papers.arxiv_2603_19530

public section

/-! ### Decentralized Carbon Profit Objective (Eq. (36)) -/

section GenCarbonBestResp
variable {N G L : Type*}

/-- Decentralized two-tiered generator carbon best response (Eq. (36)): `pg` lies in the
cost-optimal LMP best-response set `GenLMPBestResp net lmp g` and minimizes the generator's
carbon account `(σ_g - LME_{bus(g)}) * P^G_g` over that set. -/
def GenCarbonBestResp (net : GridNetwork N G L) (lmp lme : N → ℝ) (g : G) (pg : ℝ) : Prop :=
  GenLMPBestResp net lmp g pg ∧
    ∀ pg', GenLMPBestResp net lmp g pg' →
      (net.sigma g - lme (net.genBus g)) * pg ≤ (net.sigma g - lme (net.genBus g)) * pg'

lemma genCarbonBestResp_def (net : GridNetwork N G L) (lmp lme : N → ℝ) (g : G) (pg : ℝ) :
    GenCarbonBestResp net lmp lme g pg =
      (GenLMPBestResp net lmp g pg ∧
        ∀ pg', GenLMPBestResp net lmp g pg' →
          (net.sigma g - lme (net.genBus g)) * pg ≤
            (net.sigma g - lme (net.genBus g)) * pg') := by rfl

@[grind =]
lemma genCarbonBestResp_iff (net : GridNetwork N G L) (lmp lme : N → ℝ) (g : G) (pg : ℝ) :
    GenCarbonBestResp net lmp lme g pg ↔
      (GenLMPBestResp net lmp g pg ∧
        ∀ pg', GenLMPBestResp net lmp g pg' →
          (net.sigma g - lme (net.genBus g)) * pg ≤
            (net.sigma g - lme (net.genBus g)) * pg') := by rfl

/-- Every decentralized carbon best response is a primary LMP best response. -/
lemma GenCarbonBestResp.lmpBestResp {net : GridNetwork N G L} {lmp lme : N → ℝ} {g : G} {pg : ℝ}
    (h : GenCarbonBestResp net lmp lme g pg) : GenLMPBestResp net lmp g pg :=
  ((genCarbonBestResp_iff net lmp lme g pg).mp h).1

/-- A decentralized carbon best response minimizes `(σ_g - LME_{bus(g)}) * P^G_g` over all LMP best
responses. -/
lemma GenCarbonBestResp.carbon_le {net : GridNetwork N G L} {lmp lme : N → ℝ} {g : G} {pg pg' : ℝ}
    (h : GenCarbonBestResp net lmp lme g pg) (h' : GenLMPBestResp net lmp g pg') :
    (net.sigma g - lme (net.genBus g)) * pg ≤ (net.sigma g - lme (net.genBus g)) * pg' :=
  ((genCarbonBestResp_iff net lmp lme g pg).mp h).2 pg' h'

/-- Any two LMP best responses of generator `g` yield the same economic margin
`(c_g - LMP_{bus(g)}) * P^G_g`. -/
lemma GenLMPBestResp.cost_sub_lmp_mul_sub_eq_zero {net : GridNetwork N G L} {lmp : N → ℝ}
    {g : G} {pg pg' : ℝ}
    (h1 : GenLMPBestResp net lmp g pg) (h2 : GenLMPBestResp net lmp g pg') :
    (net.cost g - lmp (net.genBus g)) * (pg - pg') = 0 := by
  rw [genLMPBestResp_iff] at h1 h2
  have hle1 := h1.2.2 pg' h2.1 h2.2.1
  have hle2 := h2.2.2 pg h1.1 h1.2.1
  linarith

/-- Whenever `c_g ≠ LMP_{bus(g)}`, the primary LMP best-response set `GenLMPBestResp net lmp g`
is at most a singleton. -/
lemma GenLMPBestResp.eq_of_cost_ne_lmp {net : GridNetwork N G L} {lmp : N → ℝ} {g : G}
    {pg pg' : ℝ} (h1 : GenLMPBestResp net lmp g pg) (h2 : GenLMPBestResp net lmp g pg')
    (hne : net.cost g ≠ lmp (net.genBus g)) : pg = pg' := by
  rcases mul_eq_zero.mp (h1.cost_sub_lmp_mul_sub_eq_zero h2) with hc | hp
  · exact absurd (sub_eq_zero.mp hc) hne
  · exact sub_eq_zero.mp hp

/-- When `LMP_{bus(g)} < c_g`, any LMP best response is pinned at the lower bound `P^{min}_g`. -/
lemma GenLMPBestResp.eq_pMin_of_lmp_lt_cost {net : GridNetwork N G L} {lmp : N → ℝ} {g : G}
    {pg : ℝ} (h : GenLMPBestResp net lmp g pg) (hlt : lmp (net.genBus g) < net.cost g) :
    pg = net.pMin g := by
  rw [genLMPBestResp_iff] at h
  have hle := h.2.2 (net.pMin g) le_rfl (h.1.trans h.2.1)
  nlinarith [h.1]

/-- When `c_g < LMP_{bus(g)}`, any LMP best response is pinned at the upper bound `P^{max}_g`. -/
lemma GenLMPBestResp.eq_pMax_of_cost_lt_lmp {net : GridNetwork N G L} {lmp : N → ℝ} {g : G}
    {pg : ℝ} (h : GenLMPBestResp net lmp g pg) (hlt : net.cost g < lmp (net.genBus g)) :
    pg = net.pMax g := by
  rw [genLMPBestResp_iff] at h
  have hle := h.2.2 (net.pMax g) (h.1.trans h.2.1) le_rfl
  nlinarith [h.2.1]

/-- When `c_g ≠ LMP_{bus(g)}`, any LMP best response is automatically a carbon best response for
every LME signal, because the primary best-response set is a singleton. -/
lemma genCarbonBestResp_of_cost_ne_lmp {net : GridNetwork N G L} {lmp lme : N → ℝ} {g : G}
    {pg : ℝ} (h : GenLMPBestResp net lmp g pg) (hne : net.cost g ≠ lmp (net.genBus g)) :
    GenCarbonBestResp net lmp lme g pg :=
  (genCarbonBestResp_iff net lmp lme g pg).mpr
    ⟨h, fun _ h' ↦ by rw [h.eq_of_cost_ne_lmp h' hne]⟩

/-- At a marginal economic generator (`c_g = LMP_{bus(g)}`), a strictly negative carbon-account
slope `σ_g < LME_{bus(g)}` forces any carbon best response to its upper limit `P^{max}_g`. -/
lemma GenCarbonBestResp.eq_pMax_of_cost_eq_lmp_of_sigma_lt_lme {net : GridNetwork N G L}
    {lmp lme : N → ℝ} {g : G} {pg : ℝ}
    (h : GenCarbonBestResp net lmp lme g pg) (hc : net.cost g = lmp (net.genBus g))
    (hσ : net.sigma g < lme (net.genBus g)) : pg = net.pMax g := by
  have hlmp := (genLMPBestResp_iff net lmp g pg).mp h.lmpBestResp
  have hmax : GenLMPBestResp net lmp g (net.pMax g) :=
    (genLMPBestResp_iff net lmp g (net.pMax g)).mpr
      ⟨hlmp.1.trans hlmp.2.1, le_rfl, fun _ _ _ ↦ by simp [hc]⟩
  have hle := h.carbon_le hmax
  nlinarith [hlmp.2.1]

/-- At a marginal economic generator (`c_g = LMP_{bus(g)}`), a strictly positive carbon-account
slope `LME_{bus(g)} < σ_g` forces any carbon best response to its lower limit `P^{min}_g`. -/
lemma GenCarbonBestResp.eq_pMin_of_cost_eq_lmp_of_lme_lt_sigma {net : GridNetwork N G L}
    {lmp lme : N → ℝ} {g : G} {pg : ℝ}
    (h : GenCarbonBestResp net lmp lme g pg) (hc : net.cost g = lmp (net.genBus g))
    (hσ : lme (net.genBus g) < net.sigma g) : pg = net.pMin g := by
  have hlmp := (genLMPBestResp_iff net lmp g pg).mp h.lmpBestResp
  have hmin : GenLMPBestResp net lmp g (net.pMin g) :=
    (genLMPBestResp_iff net lmp g (net.pMin g)).mpr
      ⟨le_rfl, hlmp.1.trans hlmp.2.1, fun _ _ _ ↦ by simp [hc]⟩
  have hle := h.carbon_le hmin
  nlinarith [hlmp.1]

end GenCarbonBestResp

/-! ### Network Dual Balance and LMP Financial Balance -/

section NetworkBalance
variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

private lemma abs_mul_compl_slack {rPos rNeg f fMax : ℝ}
    (hfMax : f ≤ fMax) (hfMin : -fMax ≤ f)
    (hPos : rPos * (fMax - f) = 0) (hNeg : rNeg * (f + fMax) = 0) :
    (rPos - rNeg) * |f| = (rPos + rNeg) * f := by
  have hfMax_nn : 0 ≤ fMax := by linarith
  have h1 : rPos * |f| = rPos * f := by
    rcases mul_eq_zero.mp hPos with hr | hf
    · simp [hr]
    · have hfeq : f = fMax := by linarith
      rw [hfeq, abs_of_nonneg hfMax_nn]
  have h2 : rNeg * |f| = -(rNeg * f) := by
    rcases mul_eq_zero.mp hNeg with hr | hf
    · simp [hr]
    · have hfeq : f = -fMax := by linarith
      rw [hfeq, abs_neg, abs_of_nonneg hfMax_nn]; ring
  linear_combination h1 - h2

private lemma dual_balance_identity {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} (hx : DCOPFFeasible net load x)
    {pi : N → ℝ} {z rhoPos rhoNeg : L → ℝ}
    (hline : ∀ l : L, pi (net.lineFrom l) - pi (net.lineTo l) = z l + rhoPos l + rhoNeg l)
    (hang : ∀ i : N, (∑ l : L with net.lineFrom l = i, net.admittance l * z l) -
      (∑ l : L with net.lineTo l = i, net.admittance l * z l) = 0) :
    (∑ i : N, pi i * load i) - (∑ g : G, pi (net.genBus g) * x.gen g) +
      ∑ l : L, (rhoPos l + rhoNeg l) * x.flow l = 0 := by
  rw [dcopfFeasible_iff] at hx
  rcases hx with ⟨hkvl, hfb, _, _, _, _⟩
  have hpi_gen : ∑ g : G, pi (net.genBus g) * x.gen g =
      (∑ i : N, pi i * load i) +
        ∑ l : L, (pi (net.lineFrom l) - pi (net.lineTo l)) * x.flow l := by
    rw [← sum_bus_gen_eq net.genBus pi x.gen, ← sum_bus_line_diff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linear_combination pi i * hfb i
  have hz : ∑ l : L, z l * x.flow l = 0 := by
    have hk : ∑ l : L, z l * x.flow l =
        ∑ l : L, z l * (net.admittance l * (x.angle (net.lineFrom l) -
          x.angle (net.lineTo l))) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [sub_eq_zero.mp (hkvl l)]
    rw [hk, sum_bus_line_kvl]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hang i, mul_zero]
  have hline_sum : ∑ l : L, (pi (net.lineFrom l) - pi (net.lineTo l)) * x.flow l =
      (∑ l : L, z l * x.flow l) + ∑ l : L, (rhoPos l + rhoNeg l) * x.flow l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hline l]; ring
  linarith

/-- **LMP financial balance**: at any optimal DC-OPF primal–dual pair `(x, d)`, total generation
cost equals the sum of nodal load payments, generator economic cost accounts, and transmission
line congestion accounts. -/
theorem lmp_financial_balance {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L}
    (hx : DCOPFOptimal net load x) (hd : DCOPFDualOptimal net load d) :
    dcopfCost net x =
      (∑ i : N, d.pi i * load i) +
        (∑ g : G, (net.cost g - d.pi (net.genBus g)) * x.gen g) +
        ∑ l : L, (d.rhoPos l - d.rhoNeg l) * |x.flow l| := by
  have heq : dcopfCost net x = dcopfDualObj net load d := dcopf_cost_eq_dualObj_of_optimal hx hd
  have hcs := (dcopf_complementary_slackness_iff hx.1 hd.1).mp heq
  have hx' := (dcopfFeasible_iff net load x).mp hx.1
  have hd' := (dcopfDualFeasible_iff net d).mp hd.1
  have hbal : (∑ i : N, d.pi i * load i) - (∑ g : G, d.pi (net.genBus g) * x.gen g) +
      ∑ l : L, (d.rhoPos l + d.rhoNeg l) * x.flow l = 0 := by
    refine dual_balance_identity hx.1 (z := fun l ↦ -d.z l)
      (fun l ↦ by linarith [hd'.2.1 l]) (fun i ↦ ?_)
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith [hd'.2.2.1 i]
  have habs : ∑ l : L, (d.rhoPos l - d.rhoNeg l) * |x.flow l| =
      ∑ l : L, (d.rhoPos l + d.rhoNeg l) * x.flow l :=
    Finset.sum_congr rfl fun l _ ↦
      abs_mul_compl_slack (hx'.2.2.1 l) (hx'.2.2.2.1 l) (hcs.1 l) (hcs.2.1 l)
  have hgen : ∑ g : G, (net.cost g - d.pi (net.genBus g)) * x.gen g =
      dcopfCost net x - ∑ g : G, d.pi (net.genBus g) * x.gen g := by
    simp only [dcopfCost_def, sub_mul, Finset.sum_sub_distrib]
  linarith

end NetworkBalance

/-! ### First Fundamental Theorem of LME Mechanisms (`Theorem 3`) -/

section FirstFundamentalTheorem
variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

/-- Every Combined-Model optimal pair `(x, d)` induces a lexicographically optimal DC-OPF
dispatch `x`. -/
theorem CombinedOptimal.lexDCOPFOptimal {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} (h : CombinedOptimal net load x d) :
    LexDCOPFOptimal net load x :=
  exists_combinedOptimal_iff_lexDCOPFOptimal.mp ⟨d, h⟩

/-- **Excess-emissions bound via carbon congestion slacks**: given a primal–dual optimal triple
`(x̂, d̂, p̂)` of the Combined Model and any feasible dispatch `x` that satisfies decentralized
carbon best response for every generator together with economic line-congestion complementarity,
the excess emissions `dcopfEmissions net x - dcopfEmissions net x̂` are bounded above by the sum of
nonnegative carbon line-congestion slacks of `x` against `(p̂.pRhoPos, p̂.pRhoNeg)`. -/
theorem dcopfEmissions_sub_le_carbon_congestion_slack {net : GridNetwork N G L} {load : N → ℝ}
    {xHat x : DCOPFPrimal N G L} {dHat : DCOPFDual N G L} {pHat : CombinedDual N G L}
    (hxHat : CombinedOptimal net load xHat dHat) (hpHat : CombinedDualOptimal net load pHat)
    (hx : DCOPFFeasible net load x)
    (hgen : ∀ g : G, GenCarbonBestResp net dHat.pi (extendedLME dHat pHat) g (x.gen g))
    (hrhoPos : ∀ l : L, dHat.rhoPos l * (net.fMax l - x.flow l) = 0)
    (hrhoNeg : ∀ l : L, dHat.rhoNeg l * (x.flow l + net.fMax l) = 0) :
    dcopfEmissions net x - dcopfEmissions net xHat ≤
      (∑ l : L, (-pHat.pRhoPos l) * (net.fMax l - x.flow l)) +
        ∑ l : L, pHat.pRhoNeg l * (x.flow l + net.fMax l) := by
  have hxdHat : CombinedFeasible net load xHat dHat :=
    ((combinedOptimal_iff net load xHat dHat).mp hxHat).1
  have hpHatF : CombinedDualFeasible net load pHat :=
    ((combinedDualOptimal_iff net load pHat).mp hpHat).1
  have heq : dcopfEmissions net xHat = combinedDualObj net load pHat :=
    combined_emissions_eq_dualObj_of_optimal hxHat hpHat
  have hxdHat' := (combinedFeasible_iff net load xHat dHat).mp hxdHat
  have hgen_lmp : ∀ g : G, GenLMPBestResp net dHat.pi g (x.gen g) := fun g ↦ (hgen g).lmpBestResp
  have hx_dcopfOpt : DCOPFOptimal net load x :=
    lmp_first_fundamental_theorem hxdHat.dcopfOptimal hxdHat.dcopfDualOptimal
      hx hgen_lmp hrhoPos hrhoNeg
  have hcost_eq : dcopfCost net x = dcopfCost net xHat :=
    le_antisymm (((dcopfOptimal_iff net load x).mp hx_dcopfOpt).2 xHat hxdHat'.1)
      (((dcopfOptimal_iff net load xHat).mp hxdHat.dcopfOptimal).2 x hx)
  have hHat_lmp := lmp_compSlack_of_dcopfOptimal hxdHat.dcopfOptimal hxdHat.dcopfDualOptimal
  have hpi_cost : ∑ g : G, dHat.pi (net.genBus g) * (x.gen g - xHat.gen g) = 0 := by
    have hdiff : ∑ g : G, (net.cost g - dHat.pi (net.genBus g)) * (x.gen g - xHat.gen g) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ (hgen_lmp g).cost_sub_lmp_mul_sub_eq_zero (hHat_lmp g)
    have hcd : ∑ g : G, net.cost g * (x.gen g - xHat.gen g) =
        dcopfCost net x - dcopfCost net xHat := by
      simp only [dcopfCost_def, mul_sub, Finset.sum_sub_distrib]
    simp only [sub_mul, Finset.sum_sub_distrib] at hdiff
    linarith
  have hem_le_pPi : dcopfEmissions net x - dcopfEmissions net xHat ≤
      ∑ g : G, pHat.pPi (net.genBus g) * (x.gen g - xHat.gen g) := by
    have hsum : ∑ g : G, net.sigma g * (x.gen g - xHat.gen g) ≤
        ∑ g : G, (pHat.pPi (net.genBus g) * (x.gen g - xHat.gen g) +
          pHat.pO * (dHat.pi (net.genBus g) * (x.gen g - xHat.gen g))) :=
      Finset.sum_le_sum fun g _ ↦ by
        have hc := (hgen g).carbon_le (hHat_lmp g)
        rw [extendedLME_apply] at hc; linarith
    have hlhs : ∑ g : G, net.sigma g * (x.gen g - xHat.gen g) =
        dcopfEmissions net x - dcopfEmissions net xHat := by
      simp only [dcopfEmissions_def, mul_sub, Finset.sum_sub_distrib]
    rw [hlhs, Finset.sum_add_distrib, ← Finset.mul_sum, hpi_cost, mul_zero, add_zero] at hsum
    exact hsum
  have hpHat' := (combinedDualFeasible_iff net load pHat).mp hpHatF
  have hbal_x := dual_balance_identity hx (pi := pHat.pPi) (z := pHat.pZ)
    (rhoPos := pHat.pRhoPos) (rhoNeg := pHat.pRhoNeg) (fun l ↦ by linarith [hpHat'.2.1 l])
    hpHat'.2.2.1
  have hbal_xHat := dual_balance_identity hxdHat'.1 (pi := pHat.pPi) (z := pHat.pZ)
    (rhoPos := pHat.pRhoPos) (rhoNeg := pHat.pRhoNeg) (fun l ↦ by linarith [hpHat'.2.1 l])
    hpHat'.2.2.1
  have hcsHat := (combined_complementary_slackness_iff hxdHat hpHatF).mp heq
  have hdiff_gen : ∑ g : G, pHat.pPi (net.genBus g) * (x.gen g - xHat.gen g) =
      (∑ g : G, pHat.pPi (net.genBus g) * x.gen g) -
        ∑ g : G, pHat.pPi (net.genBus g) * xHat.gen g := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hdiff_flow : (∑ l : L, (pHat.pRhoPos l + pHat.pRhoNeg l) * x.flow l) -
      (∑ l : L, (pHat.pRhoPos l + pHat.pRhoNeg l) * xHat.flow l) =
      (∑ l : L, (-pHat.pRhoPos l) * (net.fMax l - x.flow l)) +
        ∑ l : L, pHat.pRhoNeg l * (x.flow l + net.fMax l) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by linear_combination hcsHat.1 l - hcsHat.2.1 l
  linarith

/-- **First Fundamental Theorem of LME Mechanisms (`Theorem 3`)**: given an optimal primal–dual
solution `(x̂, d̂, p̂)` of the Combined Model with `LMP = d̂.pi` and `LME = extendedLME d̂ p̂`, any
feasible dispatch `x` where every generator solves its decentralized carbon profit problem
`GenCarbonBestResp` and line flows satisfy economic and carbon congestion complementary slackness
with `(d̂.rhoPos, d̂.rhoNeg)` and `(p̂.pRhoPos, p̂.pRhoNeg)` is optimal for the Combined Model
(`CombinedOptimal net load x d̂`). -/
theorem first_fundamental_theorem_lme {net : GridNetwork N G L} {load : N → ℝ}
    {xHat x : DCOPFPrimal N G L} {dHat : DCOPFDual N G L} {pHat : CombinedDual N G L}
    (hxHat : CombinedOptimal net load xHat dHat) (hpHat : CombinedDualOptimal net load pHat)
    (hx : DCOPFFeasible net load x)
    (hgen : ∀ g : G, GenCarbonBestResp net dHat.pi (extendedLME dHat pHat) g (x.gen g))
    (hrhoPos : ∀ l : L, dHat.rhoPos l * (net.fMax l - x.flow l) = 0)
    (hrhoNeg : ∀ l : L, dHat.rhoNeg l * (x.flow l + net.fMax l) = 0)
    (hpRhoPos : ∀ l : L, pHat.pRhoPos l * (net.fMax l - x.flow l) = 0)
    (hpRhoNeg : ∀ l : L, pHat.pRhoNeg l * (x.flow l + net.fMax l) = 0) :
    CombinedOptimal net load x dHat := by
  have hxHat' := (combinedOptimal_iff net load xHat dHat).mp hxHat
  have hxdHat' := (combinedFeasible_iff net load xHat dHat).mp hxHat'.1
  have hx_dcopfOpt : DCOPFOptimal net load x :=
    lmp_first_fundamental_theorem hxHat'.1.dcopfOptimal hxHat'.1.dcopfDualOptimal
      hx (fun g ↦ (hgen g).lmpBestResp) hrhoPos hrhoNeg
  have hcost_eq : dcopfCost net x = dcopfCost net xHat :=
    le_antisymm (((dcopfOptimal_iff net load x).mp hx_dcopfOpt).2 xHat hxdHat'.1)
      (((dcopfOptimal_iff net load xHat).mp hxHat'.1.dcopfOptimal).2 x hx)
  have hxd_feas : CombinedFeasible net load x dHat :=
    (combinedFeasible_iff net load x dHat).mpr
      ⟨hx, hxdHat'.2.1, by linarith [hcost_eq, hxHat'.1.dcopfCost_eq_dualObj]⟩
  have hgap := dcopfEmissions_sub_le_carbon_congestion_slack
    hxHat hpHat hx hgen hrhoPos hrhoNeg
  have hslackPos : ∑ l : L, (-pHat.pRhoPos l) * (net.fMax l - x.flow l) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rw [neg_mul, hpRhoPos l, neg_zero]
  have hslackNeg : ∑ l : L, pHat.pRhoNeg l * (x.flow l + net.fMax l) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ hpRhoNeg l
  have hem_le : dcopfEmissions net x ≤ dcopfEmissions net xHat := by linarith
  exact (combinedOptimal_iff net load x dHat).mpr
    ⟨hxd_feas, fun x' d' h' ↦ hem_le.trans (hxHat'.2 x' d' h')⟩

/-- Uncongested special case of the First Fundamental Theorem of LME Mechanisms (`Theorem 3`):
when all economic and carbon transmission congestion multipliers vanish, primal feasibility and
decentralized generator carbon best response alone imply Combined-Model optimality. -/
theorem first_fundamental_theorem_lme_uncongested {net : GridNetwork N G L} {load : N → ℝ}
    {xHat x : DCOPFPrimal N G L} {dHat : DCOPFDual N G L} {pHat : CombinedDual N G L}
    (hxHat : CombinedOptimal net load xHat dHat) (hpHat : CombinedDualOptimal net load pHat)
    (hx : DCOPFFeasible net load x)
    (hgen : ∀ g : G, GenCarbonBestResp net dHat.pi (extendedLME dHat pHat) g (x.gen g))
    (huncong : ∀ l : L, dHat.rhoPos l = 0 ∧ dHat.rhoNeg l = 0 ∧
      pHat.pRhoPos l = 0 ∧ pHat.pRhoNeg l = 0) :
    CombinedOptimal net load x dHat :=
  first_fundamental_theorem_lme hxHat hpHat hx hgen
    (fun l ↦ by rw [(huncong l).1, zero_mul]) (fun l ↦ by rw [(huncong l).2.1, zero_mul])
    (fun l ↦ by rw [(huncong l).2.2.1, zero_mul]) (fun l ↦ by rw [(huncong l).2.2.2, zero_mul])

end FirstFundamentalTheorem

/-! ### Second Fundamental Theorem of LME Mechanisms (`Theorem 4`) -/

section SecondFundamentalTheorem
variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

/-- **Second Fundamental Theorem of LME Mechanisms (`Theorem 4`)** (unconditional): for any
primal–dual optimal triple `(x̂, d̂, p̂)` of the Combined Model, every generator's central dispatch
`x̂.gen g` solves its decentralized two-tiered carbon profit problem `GenCarbonBestResp` under
`LMP = d̂.pi` and `LME = extendedLME d̂ p̂`. -/
theorem second_fundamental_theorem_lme {net : GridNetwork N G L} {load : N → ℝ}
    {xHat : DCOPFPrimal N G L} {dHat : DCOPFDual N G L} {pHat : CombinedDual N G L}
    (hxHat : CombinedOptimal net load xHat dHat) (hpHat : CombinedDualOptimal net load pHat) :
    ∀ g : G, GenCarbonBestResp net dHat.pi (extendedLME dHat pHat) g (xHat.gen g) := by
  have hxd : CombinedFeasible net load xHat dHat :=
    ((combinedOptimal_iff net load xHat dHat).mp hxHat).1
  have hp : CombinedDualFeasible net load pHat :=
    ((combinedDualOptimal_iff net load pHat).mp hpHat).1
  have heq : dcopfEmissions net xHat = combinedDualObj net load pHat :=
    combined_emissions_eq_dualObj_of_optimal hxHat hpHat
  have hHat_lmp : ∀ g : G, GenLMPBestResp net dHat.pi g (xHat.gen g) :=
    lmp_compSlack_of_dcopfOptimal hxd.dcopfOptimal hxd.dcopfDualOptimal
  have hcs := (combined_complementary_slackness_iff hxd hp).mp heq
  have hp' := (combinedDualFeasible_iff net load pHat).mp hp
  intro g
  by_cases hc : net.cost g = dHat.pi (net.genBus g)
  · refine (genCarbonBestResp_iff net dHat.pi (extendedLME dHat pHat) g (xHat.gen g)).mpr
      ⟨hHat_lmp g, fun pg' hpg' ↦ ?_⟩
    have hpg'_u := (genLMPBestResp_iff net dHat.pi g pg').mp hpg'
    have hslope : net.sigma g - extendedLME dHat pHat (net.genBus g) =
        pHat.pGammaPos g + pHat.pGammaNeg g := by
      rw [extendedLME_apply, ← hc]; linarith [hp'.1 g]
    have hpPos : pHat.pGammaPos g * (net.pMax g - xHat.gen g) ≤
        pHat.pGammaPos g * (pg' - xHat.gen g) :=
      mul_le_mul_of_nonpos_left (by linarith [hpg'_u.2.1]) (hp'.2.2.2.2.2.2.2.1 g)
    have hpNeg : pHat.pGammaNeg g * (net.pMin g - xHat.gen g) ≤
        pHat.pGammaNeg g * (pg' - xHat.gen g) :=
      mul_le_mul_of_nonneg_left (by linarith [hpg'_u.1]) (hp'.2.2.2.2.2.2.2.2.1 g)
    have hcsPos : pHat.pGammaPos g * (net.pMax g - xHat.gen g) = 0 := hcs.2.2.1 g
    have hcsNeg : pHat.pGammaNeg g * (xHat.gen g - net.pMin g) = 0 := hcs.2.2.2.1 g
    rw [hslope]; nlinarith
  · exact genCarbonBestResp_of_cost_ne_lmp (hHat_lmp g) hc

/-- Boundary-dispatch characterization from the Second Fundamental Theorem (`Theorem 4`): for any
economically marginal generator (`c_g = d̂.pi (bus g)`) at a Combined-Model optimal triple,
`σ_g < LME_{bus(g)}` forces `x̂.gen g = P^{max}_g` and `LME_{bus(g)} < σ_g` forces
`x̂.gen g = P^{min}_g`. -/
theorem second_fundamental_theorem_lme_bounds {net : GridNetwork N G L} {load : N → ℝ}
    {xHat : DCOPFPrimal N G L} {dHat : DCOPFDual N G L} {pHat : CombinedDual N G L}
    (hxHat : CombinedOptimal net load xHat dHat) (hpHat : CombinedDualOptimal net load pHat)
    {g : G} (hc : net.cost g = dHat.pi (net.genBus g)) :
    (net.sigma g < extendedLME dHat pHat (net.genBus g) → xHat.gen g = net.pMax g) ∧
      (extendedLME dHat pHat (net.genBus g) < net.sigma g → xHat.gen g = net.pMin g) := by
  have hbr := second_fundamental_theorem_lme hxHat hpHat g
  exact ⟨hbr.eq_pMax_of_cost_eq_lmp_of_sigma_lt_lme hc,
    hbr.eq_pMin_of_cost_eq_lmp_of_lme_lt_sigma hc⟩

/-- **Existence of supporting LMP/LME signals (`Theorem 4`)**: every lexicographically optimal
DC-OPF dispatch `x̂` admits optimal DC-OPF and Combined-Model dual solutions `(d̂, p̂)` with zero
duality gap such that `(d̂.pi, extendedLME d̂ p̂)` supports `x̂` in decentralized carbon profit
maximization for every generator. -/
theorem exists_lme_supporting_dispatch {net : GridNetwork N G L} {load : N → ℝ}
    {xHat : DCOPFPrimal N G L} (hxHat : LexDCOPFOptimal net load xHat) :
    ∃ (dHat : DCOPFDual N G L) (pHat : CombinedDual N G L),
      CombinedOptimal net load xHat dHat ∧ CombinedDualOptimal net load pHat ∧
        dcopfEmissions net xHat = combinedDualObj net load pHat ∧
        ∀ g : G, GenCarbonBestResp net dHat.pi (extendedLME dHat pHat) g (xHat.gen g) := by
  obtain ⟨dHat, hdHat⟩ := exists_combinedOptimal_iff_lexDCOPFOptimal.mpr hxHat
  obtain ⟨pHat, hpHat, heq⟩ := combined_strong_duality_of_primalOptimal hdHat
  exact ⟨dHat, pHat, hdHat, hpHat, heq, second_fundamental_theorem_lme hdHat hpHat⟩

end SecondFundamentalTheorem

/-! ### The Carbon Footprint Theorem (`Theorem 5`, `Eq. (56)`) -/

section CarbonFootprintTheorem
variable {N G L : Type*} [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]

/-- **The Carbon Footprint Theorem (`Theorem 5`, `Eq. (56)`)** (unconditional): at any
Combined-Model primal–dual optimal triple `(x, d, p)`, the sum of nodal load carbon accounts,
generator carbon accounts, and transmission line carbon accounts equals total system carbon
emissions `dcopfEmissions net x`. -/
theorem carbon_footprint_theorem {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hx : CombinedOptimal net load x d) (hp : CombinedDualOptimal net load p) :
    dcopfEmissions net x =
      (∑ i : N, loadCarbonAccount (extendedLME d p) load i) +
        (∑ g : G, genCarbonAccount net (extendedLME d p) x.gen g) +
        (∑ l : L, lineCarbonAccount (shadowCarbonIntensity d p) x.flow l) := by
  have hxd : CombinedFeasible net load x d := ((combinedOptimal_iff net load x d).mp hx).1
  have hpF : CombinedDualFeasible net load p := ((combinedDualOptimal_iff net load p).mp hp).1
  have heq : dcopfEmissions net x = combinedDualObj net load p :=
    combined_emissions_eq_dualObj_of_optimal hx hp
  have hxd' := (combinedFeasible_iff net load x d).mp hxd
  have hxF : DCOPFFeasible net load x := hxd'.1
  have hfin := lmp_financial_balance hxd.dcopfOptimal hxd.dcopfDualOptimal
  have hfin_zero : (∑ i : N, d.pi i * load i) - (∑ g : G, d.pi (net.genBus g) * x.gen g) +
      ∑ l : L, (d.rhoPos l - d.rhoNeg l) * |x.flow l| = 0 := by
    have hgen_d : ∑ g : G, (net.cost g - d.pi (net.genBus g)) * x.gen g =
        dcopfCost net x - ∑ g : G, d.pi (net.genBus g) * x.gen g := by
      simp only [dcopfCost_def, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hcs := (combined_complementary_slackness_iff hxd hpF).mp heq
  have hx' := (dcopfFeasible_iff net load x).mp hxF
  have hp' := (combinedDualFeasible_iff net load p).mp hpF
  have hp_bal : (∑ i : N, p.pPi i * load i) - (∑ g : G, p.pPi (net.genBus g) * x.gen g) +
      ∑ l : L, (p.pRhoPos l + p.pRhoNeg l) * x.flow l = 0 :=
    dual_balance_identity hxF (pi := p.pPi) (z := p.pZ) (rhoPos := p.pRhoPos)
      (rhoNeg := p.pRhoNeg) (fun l ↦ by linarith [hp'.2.1 l]) hp'.2.2.1
  have hp_abs : ∑ l : L, (p.pRhoPos l - p.pRhoNeg l) * |x.flow l| =
      ∑ l : L, (p.pRhoPos l + p.pRhoNeg l) * x.flow l :=
    Finset.sum_congr rfl fun l _ ↦
      abs_mul_compl_slack (hx'.2.2.1 l) (hx'.2.2.2.1 l) (hcs.1 l) (hcs.2.1 l)
  have hload : ∑ i : N, loadCarbonAccount (extendedLME d p) load i =
      (∑ i : N, p.pPi i * load i) + p.pO * ∑ i : N, d.pi i * load i := by
    simp only [loadCarbonAccount_def, extendedLME_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgen : ∑ g : G, genCarbonAccount net (extendedLME d p) x.gen g =
      dcopfEmissions net x - (∑ g : G, p.pPi (net.genBus g) * x.gen g) -
        p.pO * ∑ g : G, d.pi (net.genBus g) * x.gen g := by
    simp only [genCarbonAccount_def, extendedLME_apply, dcopfEmissions_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hline : ∑ l : L, lineCarbonAccount (shadowCarbonIntensity d p) x.flow l =
      (∑ l : L, (p.pRhoPos l - p.pRhoNeg l) * |x.flow l|) +
        p.pO * ∑ l : L, (d.rhoPos l - d.rhoNeg l) * |x.flow l| := by
    simp only [lineCarbonAccount_def, shadowCarbonIntensity_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hload, hgen, hline, hp_abs]
  linear_combination -hp_bal - p.pO * hfin_zero

/-- Existence form of the Carbon Footprint Theorem (`Theorem 5`): every lexicographically optimal
DC-OPF dispatch `x` admits supporting duals `(d, p)` such that `(x, d)` is Combined-Model optimal,
`p` is Combined-Model dual optimal, and the carbon accounts sum to total system carbon emissions. -/
theorem carbon_footprint_theorem_of_lexOptimal {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} (hx : LexDCOPFOptimal net load x) :
    ∃ (d : DCOPFDual N G L) (p : CombinedDual N G L),
      CombinedOptimal net load x d ∧ CombinedDualOptimal net load p ∧
        dcopfEmissions net x =
          (∑ i : N, loadCarbonAccount (extendedLME d p) load i) +
            (∑ g : G, genCarbonAccount net (extendedLME d p) x.gen g) +
            (∑ l : L, lineCarbonAccount (shadowCarbonIntensity d p) x.flow l) := by
  obtain ⟨d, hd⟩ := exists_combinedOptimal_iff_lexDCOPFOptimal.mpr hx
  obtain ⟨p, hp, _⟩ := combined_strong_duality_of_primalOptimal hd
  exact ⟨d, p, hd, hp, carbon_footprint_theorem hd hp⟩

/-- Uncongested-SCI corollary of the Carbon Footprint Theorem (`Theorem 5`): when every
transmission line has zero shadow carbon intensity, total system carbon emissions equal the sum of
nodal load and generator carbon accounts alone. -/
theorem carbon_footprint_theorem_uncongested {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hx : CombinedOptimal net load x d) (hp : CombinedDualOptimal net load p)
    (hsci : ∀ l : L, shadowCarbonIntensity d p l = 0) :
    dcopfEmissions net x =
      (∑ i : N, loadCarbonAccount (extendedLME d p) load i) +
        (∑ g : G, genCarbonAccount net (extendedLME d p) x.gen g) := by
  have hcf := carbon_footprint_theorem hx hp
  have hline0 : ∑ l : L, lineCarbonAccount (shadowCarbonIntensity d p) x.flow l = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rw [lineCarbonAccount_def, hsci l, zero_mul]
  linarith

end CarbonFootprintTheorem

end

end Papers.arxiv_2603_19530
