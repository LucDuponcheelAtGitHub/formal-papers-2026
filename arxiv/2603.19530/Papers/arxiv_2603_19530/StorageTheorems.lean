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

public import Papers.arxiv_2603_19530.StorageDuality

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_19530.DCOPF

/-!
# Carbon Footprint and Fundamental LME Equilibrium Theorems for Energy Storage

Formalization of the Carbon Footprint Theorem, its
single-period corollary (Appendix B), the decentralized multi-period storage and generator
optimization problems, and the First and
Second Fundamental Theorems of LME Equilibrium for energy storage from `arXiv:2603.19530v1` (*On
Locational Marginal Emissions in
Electricity Markets: A Two-Layered Dispatch Mechanism and Its Fundamental Theorems*):

1. **Storage Carbon Accounts & Carbon Footprint**:
   - Multi-period storage arbitrage and emission-shadow identities via Abel summation:
     `storage_lmp_arbitrage_eq_betaPos`, `storage_pPi_net_eq_pBetaPos`, and
     `storage_unitAccount_sum_eq_betaPos`.
   - Per-period carbon balance (`storage_carbon_footprint_single_period`), horizon-total Carbon
     Footprint Theorem (`storage_carbon_footprint_theorem`), and lexicographic existence form
     (`storage_carbon_footprint_theorem_of_lexOptimal`).
2. **Decentralized Storage & Generator Problems**:
   - `StorageFeasibleTraj`, `StorageLMPBestResp`, `StorageCarbonBestResp`,
     `StorageGenLMPBestResp`, and `StorageGenCarbonBestResp`.
3. **Second Fundamental Theorem for Storage**:
   - `storage_lmp_bestResp_of_dcopfOptimal`, `storage_second_fundamental_theorem_lme`, and
     `exists_storage_lme_supporting_dispatch` (unconditional decentralized LMP and LME optimality
     and existence of supporting LMP/LME signals for every lexicographically optimal storage
     dispatch).
4. **First Fundamental Theorem for Storage**:
   - `storage_lmp_first_fundamental_theorem` and `storage_first_fundamental_theorem_lme`
     (repaired with economic and carbon line-congestion complementarity).

## Main declarations

- `Papers.arxiv_2603_19530.storage_lmp_arbitrage_eq_betaPos`,
  `Papers.arxiv_2603_19530.storage_pPi_net_eq_pBetaPos`,
  `Papers.arxiv_2603_19530.storage_unitAccount_sum_eq_betaPos`,
  `Papers.arxiv_2603_19530.storage_carbon_footprint_single_period`,
  `Papers.arxiv_2603_19530.storage_carbon_footprint_theorem`,
  `Papers.arxiv_2603_19530.storage_carbon_footprint_theorem_of_lexOptimal`.
- `Papers.arxiv_2603_19530.StorageFeasibleTraj`,
  `Papers.arxiv_2603_19530.StorageLMPBestResp`,
  `Papers.arxiv_2603_19530.StorageCarbonBestResp`,
  `Papers.arxiv_2603_19530.StorageGenLMPBestResp`,
  `Papers.arxiv_2603_19530.StorageGenCarbonBestResp`.
- `Papers.arxiv_2603_19530.storage_lmp_bestResp_of_dcopfOptimal`,
  `Papers.arxiv_2603_19530.storage_second_fundamental_theorem_lme`,
  `Papers.arxiv_2603_19530.exists_storage_lme_supporting_dispatch`.
- `Papers.arxiv_2603_19530.storage_lmp_first_fundamental_theorem`,
  `Papers.arxiv_2603_19530.storage_first_fundamental_theorem_lme`.

## Source correspondence

- `managment_science_paper.tex` (`arXiv:2603.19530v1`):
  Section 4 (Theorem 6, Eqs. (76), (79), Theorem 7, Theorem 8) and Appendix B (Corollary 3).

## Formalization Notes

- Theorem 7: pure decentralized generator and storage LME/LMP optimality together
  with primal feasibility does not prevent suboptimal congestion rents when multiple feasible
  line-flow patterns share the same LMPs and LMEs; `storage_first_fundamental_theorem_lme` (and
  `storage_lmp_first_fundamental_theorem`) therefore include line-congestion complementarity with
  respect to the supporting dual multipliers `(dHat.rhoPos, dHat.rhoNeg)` and
  `(pHat.pRhoPos, pHat.pRhoNeg)`.
- In the Appendix B derivation of Theorem 8, multiplying the primary LMP inequality
  directly by `p_o ≤ 0` reverses the inequality; `storage_second_fundamental_theorem_lme` proves
  the exact unconditional result by obtaining equality on the `p_o · π` term from primary
  optimality (`StorageLMPBestResp`) and bounding the `p_π` term via Abel summation
  (`sum_storage_pi_net_eq`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_19530

/-! ### Storage Arbitrage Identities and Carbon Footprint (Theorem 6) -/

section StorageCarbonHelpers

private lemma sum_affine_split {α : Type*} [Fintype α] (c : ℝ) (u v f : α → ℝ) :
    ∑ a : α, (u a + c * v a) * f a = (∑ a : α, u a * f a) + c * ∑ a : α, v a * f a := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma line_compl_abs_eq {fMax f rPos rNeg : ℝ}
    (hfmax : f ≤ fMax) (hfmin : -fMax ≤ f)
    (hcp : rPos * (fMax - f) = 0) (hcn : rNeg * (f + fMax) = 0) :
    (rPos - rNeg) * |f| = (rPos + rNeg) * f := by
  have hp : rPos * |f| = rPos * f := by
    rcases mul_eq_zero.mp hcp with rfl | h
    · simp
    · rw [abs_of_nonneg (by linarith)]
  have hn : rNeg * |f| = -(rNeg * f) := by
    rcases mul_eq_zero.mp hcn with rfl | h
    · simp
    · rw [abs_of_nonpos (by linarith), mul_neg]
  linear_combination hp - hn

private lemma storage_pi_net_eq_betaPos_of_cs {N G L S : Type*} {H : ℕ}
    {net : StorageGridNetwork N G L S H}
    (pi : N → Fin H → ℝ) (alpha betaPos betaNeg tauPos tauNeg : S → Fin H → ℝ)
    (s : S) (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) (he0 : e 0 = 0)
    (helink : ∀ t : Fin H, e t.castSucc + net.eta * ch t - net.eta⁻¹ * dis t - e t.succ = 0)
    (hchd : ∀ t : Fin H, -pi (net.storBus s) t + net.eta * alpha s t + tauPos s t = 0)
    (hdisd : ∀ t : Fin H, pi (net.storBus s) t - net.eta⁻¹ * alpha s t + tauNeg s t = 0)
    (hsocd : ∀ t : Fin H, betaPos s t + betaNeg s t + nextAlpha alpha s t - alpha s t = 0)
    (hbp : ∀ t : Fin H, betaPos s t * (net.eMax s - e t.succ) = 0)
    (hbn : ∀ t : Fin H, betaNeg s t * e t.succ = 0)
    (htp : ∀ t : Fin H, tauPos s t * ch t = 0)
    (htn : ∀ t : Fin H, tauNeg s t * dis t = 0) :
    ∑ t : Fin H, pi (net.storBus s) t * (ch t - dis t) =
      ∑ t : Fin H, betaPos s t * net.eMax s := by
  rw [sum_storage_pi_net_eq net.storBus net.eta pi alpha betaPos betaNeg tauPos tauNeg s
    ch dis e he0 helink hchd hdisd hsocd]
  have s1 : ∑ t : Fin H, betaPos s t * e t.succ = ∑ t : Fin H, betaPos s t * net.eMax s :=
    Finset.sum_congr rfl fun t _ ↦ by linear_combination -hbp t
  have s2 : ∑ t : Fin H, betaNeg s t * e t.succ = 0 := Finset.sum_eq_zero fun t _ ↦ hbn t
  have s3 : ∑ t : Fin H, tauPos s t * ch t = 0 := Finset.sum_eq_zero fun t _ ↦ htp t
  have s4 : ∑ t : Fin H, tauNeg s t * dis t = 0 := Finset.sum_eq_zero fun t _ ↦ htn t
  rw [s1, s2, s3, s4]
  ring

private lemma gen_compl_nonneg {pMin pMax pg pg' gp gn : ℝ}
    (hgp : gp ≤ 0) (hgn : 0 ≤ gn) (hlo : pMin ≤ pg') (hhi : pg' ≤ pMax)
    (hcgp : gp * (pMax - pg) = 0) (hcgn : gn * (pg - pMin) = 0) :
    0 ≤ (gp + gn) * (pg' - pg) := by
  have hp1 : 0 ≤ gp * (pg' - pg) := by
    calc 0 = gp * (pMax - pg) := hcgp.symm
      _ ≤ gp * (pg' - pg) := mul_le_mul_of_nonpos_left (by linarith) hgp
  have hp2 : 0 ≤ gn * (pg' - pg) := by
    calc 0 = gn * (pMin - pg) := by linear_combination hcgn
      _ ≤ gn * (pg' - pg) := mul_le_mul_of_nonneg_left (by linarith) hgn
  linarith [add_mul gp gn (pg' - pg)]

private lemma sum_gen_diff_split {G : Type*} {H : ℕ} [Fintype G]
    (c : G → ℝ) (w : G → Fin H → ℝ) (pg pgHat : G → Fin H → ℝ) :
    (∑ t : Fin H, ∑ g : G, c g * pg g t) - (∑ t : Fin H, ∑ g : G, c g * pgHat g t) =
      (∑ t : Fin H, ∑ g : G, (c g - w g t) * (pg g t - pgHat g t)) +
        ∑ t : Fin H, ∑ g : G, w g t * (pg g t - pgHat g t) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by ring

private lemma sum_stor_diff_eq_zero {S : Type*} {H : ℕ} [Fintype S]
    (w : S → Fin H → ℝ) (ch dis chHat disHat : S → Fin H → ℝ)
    (heq : ∀ s : S, ∑ t : Fin H, w s t * (ch s t - dis s t) =
      ∑ t : Fin H, w s t * (chHat s t - disHat s t)) :
    ∑ t : Fin H, ∑ s : S, w s t * ((ch s t - dis s t) - (chHat s t - disHat s t)) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  calc ∑ t : Fin H, w s t * ((ch s t - dis s t) - (chHat s t - disHat s t))
      = (∑ t : Fin H, w s t * (ch s t - dis s t)) -
          ∑ t : Fin H, w s t * (chHat s t - disHat s t) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := sub_eq_zero.mpr (heq s)

end StorageCarbonHelpers

section StorageCarbonFootprint

variable {N G L S : Type*} {H : ℕ}
variable [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]

private lemma period_dual_balance_eq_zero
    {net : StorageGridNetwork N G L S H}
    (load_t : N → ℝ) (gen_t : G → ℝ) (flow_t : L → ℝ) (angle_t : N → ℝ)
    (ch_t dis_t : S → ℝ) (w : N → ℝ) (rPos rNeg z : L → ℝ)
    (hkvl : ∀ l : L,
      net.admittance l * (angle_t (net.lineFrom l) - angle_t (net.lineTo l)) - flow_t l = 0)
    (hfb : ∀ i : N, (∑ g : G with net.genBus g = i, gen_t g) -
      (∑ l : L with net.lineFrom l = i, flow_t l) +
      (∑ l : L with net.lineTo l = i, flow_t l) -
      (∑ s : S with net.storBus s = i, (ch_t s - dis_t s)) - load_t i = 0)
    (hld : ∀ l : L, w (net.lineFrom l) - w (net.lineTo l) = rPos l + rNeg l - z l)
    (htd : ∀ i : N, (∑ l : L with net.lineFrom l = i, net.admittance l * z l) -
      (∑ l : L with net.lineTo l = i, net.admittance l * z l) = 0) :
    (∑ i : N, w i * load_t i) - (∑ g : G, w (net.genBus g) * gen_t g) +
      (∑ l : L, (rPos l + rNeg l) * flow_t l) +
      (∑ s : S, w (net.storBus s) * (ch_t s - dis_t s)) = 0 := by
  have hload : ∑ i : N, w i * load_t i =
      (∑ g : G, w (net.genBus g) * gen_t g) -
        (∑ l : L, (w (net.lineFrom l) - w (net.lineTo l)) * flow_t l) -
        ∑ s : S, w (net.storBus s) * (ch_t s - dis_t s) := by
    have hbus : ∀ i : N, load_t i = (∑ g : G with net.genBus g = i, gen_t g) -
        ((∑ l : L with net.lineFrom l = i, flow_t l) -
          (∑ l : L with net.lineTo l = i, flow_t l)) -
        ∑ s : S with net.storBus s = i, (ch_t s - dis_t s) := fun i ↦ by linarith [hfb i]
    calc ∑ i : N, w i * load_t i
        = ∑ i : N, (w i * (∑ g : G with net.genBus g = i, gen_t g) -
            w i * ((∑ l : L with net.lineFrom l = i, flow_t l) -
              (∑ l : L with net.lineTo l = i, flow_t l)) -
            w i * (∑ s : S with net.storBus s = i, (ch_t s - dis_t s))) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hbus i, mul_sub, mul_sub]
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            sum_bus_gen_eq net.genBus w gen_t,
            sum_bus_line_diff net.lineFrom net.lineTo w flow_t,
            sum_bus_gen_eq net.storBus w (fun s ↦ ch_t s - dis_t s)]
  have hz : ∑ l : L, z l * flow_t l = 0 := by
    calc ∑ l : L, z l * flow_t l
        = ∑ l : L, z l * (net.admittance l *
            (angle_t (net.lineFrom l) - angle_t (net.lineTo l))) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [sub_eq_zero.mp (hkvl l)]
      _ = ∑ i : N, angle_t i *
            ((∑ l : L with net.lineFrom l = i, net.admittance l * z l) -
              (∑ l : L with net.lineTo l = i, net.admittance l * z l)) :=
          sum_bus_line_kvl net.lineFrom net.lineTo net.admittance angle_t z
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [htd i, mul_zero]
  have hline : ∑ l : L, (rPos l + rNeg l) * flow_t l =
      (∑ l : L, (w (net.lineFrom l) - w (net.lineTo l)) * flow_t l) +
        ∑ l : L, z l * flow_t l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by linear_combination -flow_t l * hld l
  linarith

end StorageCarbonFootprint

private lemma storage_net_injection_diff_eq_zero {N G L S : Type*} {H : ℕ}
    [Finite N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x xHat : StorageDCOPFPrimal N G L S H} (t : Fin H)
    (w : N → ℝ) (rPos rNeg z : L → ℝ)
    (hx : StorageDCOPFFeasible net load x) (hxHat : StorageDCOPFFeasible net load xHat)
    (hld : ∀ l : L, w (net.lineFrom l) - w (net.lineTo l) = rPos l + rNeg l - z l)
    (htd : ∀ i : N, (∑ l : L with net.lineFrom l = i, net.admittance l * z l) -
      (∑ l : L with net.lineTo l = i, net.admittance l * z l) = 0)
    (hrp : ∀ l : L, rPos l * (net.fMax l - x.flow l t) = 0)
    (hrpH : ∀ l : L, rPos l * (net.fMax l - xHat.flow l t) = 0)
    (hrn : ∀ l : L, rNeg l * (x.flow l t + net.fMax l) = 0)
    (hrnH : ∀ l : L, rNeg l * (xHat.flow l t + net.fMax l) = 0) :
    (∑ g : G, w (net.genBus g) * (x.gen g t - xHat.gen g t)) -
      (∑ s : S, w (net.storBus s) *
        ((x.charge s t - x.discharge s t) - (xHat.charge s t - xHat.discharge s t))) = 0 := by
  have := Fintype.ofFinite N
  rcases (storageDCOPFFeasible_iff net load x).mp hx with ⟨hkvl, hfb, _, _, _, _, _, _, _, _, _, _⟩
  rcases (storageDCOPFFeasible_iff net load xHat).mp hxHat with
    ⟨hkvlH, hfbH, _, _, _, _, _, _, _, _, _, _⟩
  have hbal := period_dual_balance_eq_zero (net := net)
    (fun _ ↦ 0) (fun g ↦ x.gen g t - xHat.gen g t) (fun l ↦ x.flow l t - xHat.flow l t)
    (fun i ↦ x.angle i t - xHat.angle i t) (fun s ↦ x.charge s t - xHat.charge s t)
    (fun s ↦ x.discharge s t - xHat.discharge s t) w rPos rNeg z
    (fun l ↦ by linear_combination hkvl l t - hkvlH l t)
    (fun i ↦ by
      have hs : (∑ s : S with net.storBus s = i,
          ((x.charge s t - xHat.charge s t) - (x.discharge s t - xHat.discharge s t))) =
          (∑ s : S with net.storBus s = i, (x.charge s t - x.discharge s t)) -
            ∑ s : S with net.storBus s = i, (xHat.charge s t - xHat.discharge s t) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs]
      linarith [hfb i t, hfbH i t])
    hld htd
  have hline0 : ∑ l : L, (rPos l + rNeg l) * (x.flow l t - xHat.flow l t) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by linear_combination -(hrp l - hrpH l) + (hrn l - hrnH l)
  have hstor_eq : (∑ s : S, w (net.storBus s) *
      ((x.charge s t - xHat.charge s t) - (x.discharge s t - xHat.discharge s t))) =
      ∑ s : S, w (net.storBus s) *
        ((x.charge s t - x.discharge s t) - (xHat.charge s t - xHat.discharge s t)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_zero, Finset.sum_const_zero, hline0, hstor_eq] at hbal
  linarith

section StorageCarbonFootprint

variable {N G L S : Type*} {H : ℕ}
variable [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]

/-- At any optimal multi-period storage DC-OPF primal–dual pair `(x, d)`, the total LMP arbitrage
cost `∑ t, d.pi (storBus s) t * (charge - discharge)` of storage unit `s` equals its total
upper-capacity shadow value `∑ t, d.betaPos s t * eMax s`. -/
theorem storage_lmp_arbitrage_eq_betaPos
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hx : StorageDCOPFOptimal net load x) (hd : StorageDCOPFDualOptimal net load d) (s : S) :
    ∑ t : Fin H, d.pi (net.storBus s) t * (x.charge s t - x.discharge s t) =
      ∑ t : Fin H, d.betaPos s t * net.eMax s := by
  have heq := storageDCOPF_cost_eq_dualObj_of_optimal hx hd
  have hxF := ((storageDCOPFOptimal_iff net load x).mp hx).1
  have hdF := ((storageDCOPFDualOptimal_iff net load d).mp hd).1
  rcases (storageDCOPFFeasible_iff net load x).mp hxF with
    ⟨_, _, _, _, _, _, hsoc0, _, _, hsoclink, _, _⟩
  rcases (storageDCOPFDualFeasible_iff net d).mp hdF with
    ⟨_, _, _, hchd, hdisd, hsocd, _, _, _, _, _, _, _, _⟩
  rcases (storageDCOPF_complementary_slackness_iff hxF hdF).mp heq with
    ⟨_, _, _, _, hbp, hbn, htp, htn⟩
  exact storage_pi_net_eq_betaPos_of_cs d.pi d.alpha d.betaPos d.betaNeg d.tauPos d.tauNeg s
    (x.charge s) (x.discharge s) (x.soc s) (hsoc0 s) (hsoclink s) (hchd s) (hdisd s) (hsocd s)
    (hbp s) (hbn s) (htp s) (htn s)

/-- At any optimal Combined Storage Model primal–dual triple `(x, d, p)`, the total emission-shadow
net-injection value `∑ t, p.pPi (storBus s) t * (charge - discharge)` of storage unit `s` equals
`∑ t, p.pBetaPos s t * eMax s`. -/
theorem storage_pPi_net_eq_pBetaPos
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hopt : StorageCombinedOptimal net load x d)
    (hp : StorageCombinedDualOptimal net load p) (s : S) :
    ∑ t : Fin H, p.pPi (net.storBus s) t * (x.charge s t - x.discharge s t) =
      ∑ t : Fin H, p.pBetaPos s t * net.eMax s := by
  have heq := storageCombined_emissions_eq_dualObj_of_optimal hopt hp
  have hfeas := ((storageCombinedOptimal_iff net load x d).mp hopt).1
  have hpF := ((storageCombinedDualOptimal_iff net load p).mp hp).1
  rcases (storageCombinedFeasible_iff net load x d).mp hfeas with ⟨hx, _, _⟩
  rcases (storageDCOPFFeasible_iff net load x).mp hx with
    ⟨_, _, _, _, _, _, hsoc0, _, _, hsoclink, _, _⟩
  rcases (storageCombinedDualFeasible_iff net load p).mp hpF with
    ⟨_, _, _, hpchd, hpdisd, hpsocd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases (storageCombined_complementary_slackness_iff hfeas hpF).mp heq with
    ⟨_, _, _, _, hpbp, hpbn, hptp, hptn, _, _, _, _, _, _, _, _⟩
  exact storage_pi_net_eq_betaPos_of_cs p.pPi p.pAlpha p.pBetaPos p.pBetaNeg p.pTauPos p.pTauNeg s
    (x.charge s) (x.discharge s) (x.soc s) (hsoc0 s) (hsoclink s) (hpchd s) (hpdisd s) (hpsocd s)
    (hpbp s) (hpbn s) (hptp s) (hptn s)

/-- At any optimal Combined Storage Model primal–dual triple `(x, d, p)`, the horizon-total carbon
account of storage unit `s` equals its combined upper-capacity shadow value
`∑ t, (p.pBetaPos s t + p.pO * d.betaPos s t) * eMax s`. -/
theorem storage_unitAccount_sum_eq_betaPos
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hopt : StorageCombinedOptimal net load x d)
    (hp : StorageCombinedDualOptimal net load p) (s : S) :
    ∑ t : Fin H, storageUnitAccount net (storageExtendedLME d p) x.charge x.discharge s t =
      ∑ t : Fin H, (p.pBetaPos s t + p.pO * d.betaPos s t) * net.eMax s := by
  have hfeas := ((storageCombinedOptimal_iff net load x d).mp hopt).1
  simp_rw [storageUnitAccount_def, storageExtendedLME_def]
  rw [sum_affine_split, storage_pPi_net_eq_pBetaPos hopt hp s,
    storage_lmp_arbitrage_eq_betaPos hfeas.storageDCOPFOptimal hfeas.storageDCOPFDualOptimal s,
    ← sum_affine_split p.pO (p.pBetaPos s) (d.betaPos s) (fun _ ↦ net.eMax s)]

/-- **Single-Period Carbon Footprint Corollary** (Appendix B of `arXiv:2603.19530v1`): at any
optimal Combined Storage Model primal–dual triple `(x, d, p)` and any individual dispatch period
`t : Fin H`, the load, generator, transmission line, and storage carbon accounts at period `t`
sum exactly to the total generation carbon emissions at period `t`. -/
theorem storage_carbon_footprint_single_period
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hopt : StorageCombinedOptimal net load x d)
    (hp : StorageCombinedDualOptimal net load p) (t : Fin H) :
    ∑ g : G, net.sigma g * x.gen g t =
      (∑ i : N, storageLoadAccount (storageExtendedLME d p) load i t) +
        (∑ g : G, storageGenAccount net (storageExtendedLME d p) x.gen g t) +
        (∑ l : L, storageLineAccount (storageSCI d p) x.flow l t) +
        (∑ s : S, storageUnitAccount net (storageExtendedLME d p) x.charge x.discharge s t) := by
  have heq := storageCombined_emissions_eq_dualObj_of_optimal hopt hp
  have hfeas := ((storageCombinedOptimal_iff net load x d).mp hopt).1
  have hpF := ((storageCombinedDualOptimal_iff net load p).mp hp).1
  have hcost := hfeas.storageCost_eq_dualObj
  rcases (storageCombinedFeasible_iff net load x d).mp hfeas with ⟨hx, hd, _⟩
  rcases (storageDCOPFFeasible_iff net load x).mp hx with
    ⟨hkvl, hfb, hfmax, hfmin, _, _, _, _, _, _, _, _⟩
  rcases (storageDCOPFDualFeasible_iff net d).mp hd with
    ⟨_, hld, htd, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases (storageCombinedDualFeasible_iff net load p).mp hpF with
    ⟨_, hpld, hptd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases (storageDCOPF_complementary_slackness_iff hx hd).mp hcost with
    ⟨hdrp, hdrn, _, _, _, _, _, _⟩
  rcases (storageCombined_complementary_slackness_iff hfeas hpF).mp heq with
    ⟨hprp, hprn, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hd_bal := period_dual_balance_eq_zero (net := net)
    (fun i ↦ load i t) (fun g ↦ x.gen g t) (fun l ↦ x.flow l t) (fun i ↦ x.angle i t)
    (fun s ↦ x.charge s t) (fun s ↦ x.discharge s t)
    (fun i ↦ d.pi i t) (fun l ↦ d.rhoPos l t) (fun l ↦ d.rhoNeg l t) (fun l ↦ d.z l t)
    (fun l ↦ hkvl l t) (fun i ↦ hfb i t) (fun l ↦ by linarith [hld l t]) (fun i ↦ htd i t)
  have hp_bal := period_dual_balance_eq_zero (net := net)
    (fun i ↦ load i t) (fun g ↦ x.gen g t) (fun l ↦ x.flow l t) (fun i ↦ x.angle i t)
    (fun s ↦ x.charge s t) (fun s ↦ x.discharge s t)
    (fun i ↦ p.pPi i t) (fun l ↦ p.pRhoPos l t) (fun l ↦ p.pRhoNeg l t) (fun l ↦ -p.pZ l t)
    (fun l ↦ hkvl l t) (fun i ↦ hfb i t) (fun l ↦ by linarith [hpld l t])
    (fun i ↦ by have h := hptd i t; simp only [mul_neg, Finset.sum_neg_distrib]; linarith)
  have hload : ∑ i : N, storageLoadAccount (storageExtendedLME d p) load i t =
      (∑ i : N, p.pPi i t * load i t) + p.pO * ∑ i : N, d.pi i t * load i t := by
    simp_rw [storageLoadAccount_def, storageExtendedLME_def]
    exact sum_affine_split p.pO (fun i ↦ p.pPi i t) (fun i ↦ d.pi i t) (fun i ↦ load i t)
  have hgen : ∑ g : G, storageGenAccount net (storageExtendedLME d p) x.gen g t =
      (∑ g : G, net.sigma g * x.gen g t) -
        (∑ g : G, p.pPi (net.genBus g) t * x.gen g t) -
        p.pO * ∑ g : G, d.pi (net.genBus g) t * x.gen g t := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [storageGenAccount_def, storageExtendedLME_def]; ring
  have hline : ∑ l : L, storageLineAccount (storageSCI d p) x.flow l t =
      (∑ l : L, (p.pRhoPos l t + p.pRhoNeg l t) * x.flow l t) +
        p.pO * ∑ l : L, (d.rhoPos l t + d.rhoNeg l t) * x.flow l t := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 := line_compl_abs_eq (hfmax l t) (hfmin l t) (hprp l t) (hprn l t)
    have h2 := line_compl_abs_eq (hfmax l t) (hfmin l t) (hdrp l t) (hdrn l t)
    rw [storageLineAccount_def, storageSCI_def]
    linear_combination h1 + p.pO * h2
  have hstor : ∑ s : S,
      storageUnitAccount net (storageExtendedLME d p) x.charge x.discharge s t =
      (∑ s : S, p.pPi (net.storBus s) t * (x.charge s t - x.discharge s t)) +
        p.pO * ∑ s : S, d.pi (net.storBus s) t * (x.charge s t - x.discharge s t) := by
    simp_rw [storageUnitAccount_def, storageExtendedLME_def]
    exact sum_affine_split p.pO (fun s ↦ p.pPi (net.storBus s) t)
      (fun s ↦ d.pi (net.storBus s) t) (fun s ↦ x.charge s t - x.discharge s t)
  rw [hload, hgen, hline, hstor]
  linear_combination -(hp_bal + p.pO * hd_bal)

/-- **Carbon Footprint Theorem for Storage Variant (`Theorem 6`)**: at any
optimal Combined Storage Model primal–dual triple `(x, d, p)`, the horizon-total carbon accounts
of all loads, generators, transmission lines, and storage resources sum exactly to the total
multi-period system carbon emissions `storageEmissions net x`. -/
theorem storage_carbon_footprint_theorem
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    {p : StorageCombinedDual N G L S H}
    (hopt : StorageCombinedOptimal net load x d)
    (hp : StorageCombinedDualOptimal net load p) :
    storageEmissions net x =
      ∑ t : Fin H,
        ((∑ i : N, storageLoadAccount (storageExtendedLME d p) load i t) +
          (∑ g : G, storageGenAccount net (storageExtendedLME d p) x.gen g t) +
          (∑ l : L, storageLineAccount (storageSCI d p) x.flow l t) +
          (∑ s : S,
            storageUnitAccount net (storageExtendedLME d p) x.charge x.discharge s t)) := by
  rw [storageEmissions_def]
  exact Finset.sum_congr rfl fun t _ ↦ storage_carbon_footprint_single_period hopt hp t

/-- Existence form of the Carbon Footprint Theorem for energy storage (`Theorem 6`): every
lexicographically optimal multi-period storage dispatch `x` admits supporting duals `(d, p)` such
that `(x, d)` is Combined Storage Model optimal, `p` is Combined Storage Model dual optimal, and
the horizon-total load, generator, transmission line, and storage carbon accounts sum to
`storageEmissions net x`. -/
theorem storage_carbon_footprint_theorem_of_lexOptimal
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} (hx : StorageLexDCOPFOptimal net load x) :
    ∃ (d : StorageDCOPFDual N G L S H) (p : StorageCombinedDual N G L S H),
      StorageCombinedOptimal net load x d ∧ StorageCombinedDualOptimal net load p ∧
        storageEmissions net x =
          ∑ t : Fin H,
            ((∑ i : N, storageLoadAccount (storageExtendedLME d p) load i t) +
              (∑ g : G, storageGenAccount net (storageExtendedLME d p) x.gen g t) +
              (∑ l : L, storageLineAccount (storageSCI d p) x.flow l t) +
              (∑ s : S, storageUnitAccount net (storageExtendedLME d p)
                x.charge x.discharge s t)) := by
  obtain ⟨d, hd⟩ := exists_storageCombinedOptimal_iff_storageLexDCOPFOptimal.mpr hx
  obtain ⟨p, hp, _⟩ := storageCombined_strong_duality_of_primalOptimal hd
  exact ⟨d, p, hd, hp, storage_carbon_footprint_theorem hd hp⟩

end StorageCarbonFootprint

/-! ### Decentralized Storage and Generator Problems (`Eq. (76)`, `Eq. (79)`) -/

section DecentralizedProblems

variable {N G L S : Type*} {H : ℕ}

/-- Feasible multi-period operating trajectory `(ch, dis, e)` for storage unit `s`: zero initial
state-of-charge `e 0 = 0`, state-of-charge bounds `0 ≤ e_{t+1} ≤ E^{max}_s`, inter-temporal
state-of-charge balance, and nonnegative charging/discharging rates. -/
def StorageFeasibleTraj (net : StorageGridNetwork N G L S H) (s : S)
    (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) : Prop :=
  e 0 = 0 ∧
    (∀ t : Fin H, 0 ≤ e t.succ) ∧
    (∀ t : Fin H, e t.succ ≤ net.eMax s) ∧
    (∀ t : Fin H, e t.castSucc + net.eta * ch t - net.eta⁻¹ * dis t - e t.succ = 0) ∧
    (∀ t : Fin H, 0 ≤ ch t) ∧
    (∀ t : Fin H, 0 ≤ dis t)

lemma storageFeasibleTraj_def (net : StorageGridNetwork N G L S H) (s : S)
    (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) :
    StorageFeasibleTraj net s ch dis e =
      (e 0 = 0 ∧
        (∀ t : Fin H, 0 ≤ e t.succ) ∧
        (∀ t : Fin H, e t.succ ≤ net.eMax s) ∧
        (∀ t : Fin H, e t.castSucc + net.eta * ch t - net.eta⁻¹ * dis t - e t.succ = 0) ∧
        (∀ t : Fin H, 0 ≤ ch t) ∧
        (∀ t : Fin H, 0 ≤ dis t)) := by rfl

@[grind =]
lemma storageFeasibleTraj_iff (net : StorageGridNetwork N G L S H) (s : S)
    (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) :
    StorageFeasibleTraj net s ch dis e ↔
      (e 0 = 0 ∧
        (∀ t : Fin H, 0 ≤ e t.succ) ∧
        (∀ t : Fin H, e t.succ ≤ net.eMax s) ∧
        (∀ t : Fin H, e t.castSucc + net.eta * ch t - net.eta⁻¹ * dis t - e t.succ = 0) ∧
        (∀ t : Fin H, 0 ≤ ch t) ∧
        (∀ t : Fin H, 0 ≤ dis t)) := by rfl

/-- Decentralized primary (economic arbitrage) storage best-response set `P^{S*}_s(LMP)`
(`Eq. (76)`): feasible trajectories minimizing net LMP charging cost
`∑ t, LMP_{bus(s),t} * (P^{S+}_t - P^{S-}_t)`. -/
def StorageLMPBestResp (net : StorageGridNetwork N G L S H) (lmp : N → Fin H → ℝ) (s : S)
    (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) : Prop :=
  StorageFeasibleTraj net s ch dis e ∧
    ∀ ch' dis' : Fin H → ℝ, ∀ e' : Fin (H + 1) → ℝ,
      StorageFeasibleTraj net s ch' dis' e' →
        (∑ t : Fin H, lmp (net.storBus s) t * (ch t - dis t)) ≤
          ∑ t : Fin H, lmp (net.storBus s) t * (ch' t - dis' t)

lemma storageLMPBestResp_def (net : StorageGridNetwork N G L S H) (lmp : N → Fin H → ℝ) (s : S)
    (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) :
    StorageLMPBestResp net lmp s ch dis e =
      (StorageFeasibleTraj net s ch dis e ∧
        ∀ ch' dis' : Fin H → ℝ, ∀ e' : Fin (H + 1) → ℝ,
          StorageFeasibleTraj net s ch' dis' e' →
            (∑ t : Fin H, lmp (net.storBus s) t * (ch t - dis t)) ≤
              ∑ t : Fin H, lmp (net.storBus s) t * (ch' t - dis' t)) := by rfl

@[grind =]
lemma storageLMPBestResp_iff (net : StorageGridNetwork N G L S H) (lmp : N → Fin H → ℝ) (s : S)
    (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) :
    StorageLMPBestResp net lmp s ch dis e ↔
      (StorageFeasibleTraj net s ch dis e ∧
        ∀ ch' dis' : Fin H → ℝ, ∀ e' : Fin (H + 1) → ℝ,
          StorageFeasibleTraj net s ch' dis' e' →
            (∑ t : Fin H, lmp (net.storBus s) t * (ch t - dis t)) ≤
              ∑ t : Fin H, lmp (net.storBus s) t * (ch' t - dis' t)) := by rfl

/-- Decentralized secondary (carbon-account) storage best-response predicate (`Eq. (79)`):
economically optimal storage trajectories minimizing the LME storage carbon account
`∑ t, LME_{bus(s),t} * (P^{S+}_t - P^{S-}_t)` over `StorageLMPBestResp net lmp s`. -/
def StorageCarbonBestResp (net : StorageGridNetwork N G L S H) (lmp lme : N → Fin H → ℝ) (s : S)
    (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) : Prop :=
  StorageLMPBestResp net lmp s ch dis e ∧
    ∀ ch' dis' : Fin H → ℝ, ∀ e' : Fin (H + 1) → ℝ,
      StorageLMPBestResp net lmp s ch' dis' e' →
        (∑ t : Fin H, lme (net.storBus s) t * (ch t - dis t)) ≤
          ∑ t : Fin H, lme (net.storBus s) t * (ch' t - dis' t)

lemma storageCarbonBestResp_def (net : StorageGridNetwork N G L S H) (lmp lme : N → Fin H → ℝ)
    (s : S) (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) :
    StorageCarbonBestResp net lmp lme s ch dis e =
      (StorageLMPBestResp net lmp s ch dis e ∧
        ∀ ch' dis' : Fin H → ℝ, ∀ e' : Fin (H + 1) → ℝ,
          StorageLMPBestResp net lmp s ch' dis' e' →
            (∑ t : Fin H, lme (net.storBus s) t * (ch t - dis t)) ≤
              ∑ t : Fin H, lme (net.storBus s) t * (ch' t - dis' t)) := by rfl

@[grind =]
lemma storageCarbonBestResp_iff (net : StorageGridNetwork N G L S H) (lmp lme : N → Fin H → ℝ)
    (s : S) (ch dis : Fin H → ℝ) (e : Fin (H + 1) → ℝ) :
    StorageCarbonBestResp net lmp lme s ch dis e ↔
      (StorageLMPBestResp net lmp s ch dis e ∧
        ∀ ch' dis' : Fin H → ℝ, ∀ e' : Fin (H + 1) → ℝ,
          StorageLMPBestResp net lmp s ch' dis' e' →
            (∑ t : Fin H, lme (net.storBus s) t * (ch t - dis t)) ≤
              ∑ t : Fin H, lme (net.storBus s) t * (ch' t - dis' t)) := by rfl

/-- Decentralized primary (LMP profit-maximizing) generator best-response predicate for generator
`g` at period `t`: `pg ∈ [P^{min}_{g,t}, P^{max}_{g,t}]` minimizes
`(c_g - LMP_{bus(g),t}) * pg`. -/
def StorageGenLMPBestResp (net : StorageGridNetwork N G L S H) (lmp : N → Fin H → ℝ) (g : G)
    (t : Fin H) (pg : ℝ) : Prop :=
  net.pMin g t ≤ pg ∧ pg ≤ net.pMax g t ∧
    ∀ pg' : ℝ, net.pMin g t ≤ pg' → pg' ≤ net.pMax g t →
      (net.cost g - lmp (net.genBus g) t) * pg ≤ (net.cost g - lmp (net.genBus g) t) * pg'

lemma storageGenLMPBestResp_def (net : StorageGridNetwork N G L S H) (lmp : N → Fin H → ℝ)
    (g : G) (t : Fin H) (pg : ℝ) :
    StorageGenLMPBestResp net lmp g t pg =
      (net.pMin g t ≤ pg ∧ pg ≤ net.pMax g t ∧
        ∀ pg' : ℝ, net.pMin g t ≤ pg' → pg' ≤ net.pMax g t →
          (net.cost g - lmp (net.genBus g) t) * pg ≤
            (net.cost g - lmp (net.genBus g) t) * pg') := by rfl

@[grind =]
lemma storageGenLMPBestResp_iff (net : StorageGridNetwork N G L S H) (lmp : N → Fin H → ℝ)
    (g : G) (t : Fin H) (pg : ℝ) :
    StorageGenLMPBestResp net lmp g t pg ↔
      (net.pMin g t ≤ pg ∧ pg ≤ net.pMax g t ∧
        ∀ pg' : ℝ, net.pMin g t ≤ pg' → pg' ≤ net.pMax g t →
          (net.cost g - lmp (net.genBus g) t) * pg ≤
            (net.cost g - lmp (net.genBus g) t) * pg') := by rfl

/-- Decentralized secondary (LME carbon-account minimizing) generator best-response predicate
for generator `g` at period `t`: economically optimal dispatches minimizing
`(σ_g - LME_{bus(g),t}) * pg` over `StorageGenLMPBestResp net lmp g t`. -/
def StorageGenCarbonBestResp (net : StorageGridNetwork N G L S H) (lmp lme : N → Fin H → ℝ)
    (g : G) (t : Fin H) (pg : ℝ) : Prop :=
  StorageGenLMPBestResp net lmp g t pg ∧
    ∀ pg' : ℝ, StorageGenLMPBestResp net lmp g t pg' →
      (net.sigma g - lme (net.genBus g) t) * pg ≤ (net.sigma g - lme (net.genBus g) t) * pg'

lemma storageGenCarbonBestResp_def (net : StorageGridNetwork N G L S H) (lmp lme : N → Fin H → ℝ)
    (g : G) (t : Fin H) (pg : ℝ) :
    StorageGenCarbonBestResp net lmp lme g t pg =
      (StorageGenLMPBestResp net lmp g t pg ∧
        ∀ pg' : ℝ, StorageGenLMPBestResp net lmp g t pg' →
          (net.sigma g - lme (net.genBus g) t) * pg ≤
            (net.sigma g - lme (net.genBus g) t) * pg') := by rfl

@[grind =]
lemma storageGenCarbonBestResp_iff (net : StorageGridNetwork N G L S H) (lmp lme : N → Fin H → ℝ)
    (g : G) (t : Fin H) (pg : ℝ) :
    StorageGenCarbonBestResp net lmp lme g t pg ↔
      (StorageGenLMPBestResp net lmp g t pg ∧
        ∀ pg' : ℝ, StorageGenLMPBestResp net lmp g t pg' →
          (net.sigma g - lme (net.genBus g) t) * pg ≤
            (net.sigma g - lme (net.genBus g) t) * pg') := by rfl

private lemma storage_pi_net_lower_bound
    {net : StorageGridNetwork N G L S H}
    (pi : N → Fin H → ℝ) (alpha betaPos betaNeg tauPos tauNeg : S → Fin H → ℝ)
    (s : S) (ch' dis' : Fin H → ℝ) (e' : Fin (H + 1) → ℝ)
    (htraj : StorageFeasibleTraj net s ch' dis' e')
    (hchd : ∀ t : Fin H, -pi (net.storBus s) t + net.eta * alpha s t + tauPos s t = 0)
    (hdisd : ∀ t : Fin H, pi (net.storBus s) t - net.eta⁻¹ * alpha s t + tauNeg s t = 0)
    (hsocd : ∀ t : Fin H, betaPos s t + betaNeg s t + nextAlpha alpha s t - alpha s t = 0)
    (hbp : ∀ t : Fin H, betaPos s t ≤ 0) (hbn : ∀ t : Fin H, 0 ≤ betaNeg s t)
    (htp : ∀ t : Fin H, 0 ≤ tauPos s t) (htn : ∀ t : Fin H, 0 ≤ tauNeg s t) :
    ∑ t : Fin H, betaPos s t * net.eMax s ≤
      ∑ t : Fin H, pi (net.storBus s) t * (ch' t - dis' t) := by
  rcases (storageFeasibleTraj_iff net s ch' dis' e').mp htraj with
    ⟨he0, hemin, hemax, helink, hch, hdis⟩
  rw [sum_storage_pi_net_eq net.storBus net.eta pi alpha betaPos betaNeg tauPos tauNeg s
    ch' dis' e' he0 helink hchd hdisd hsocd]
  have s1 : ∑ t : Fin H, betaPos s t * net.eMax s ≤ ∑ t : Fin H, betaPos s t * e' t.succ :=
    Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonpos_left (hemax t) (hbp t)
  have s2 : 0 ≤ ∑ t : Fin H, betaNeg s t * e' t.succ :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hbn t) (hemin t)
  have s3 : 0 ≤ ∑ t : Fin H, tauPos s t * ch' t :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (htp t) (hch t)
  have s4 : 0 ≤ ∑ t : Fin H, tauNeg s t * dis' t :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (htn t) (hdis t)
  linarith

end DecentralizedProblems

/-! ### Second and First Fundamental Theorems for Storage (`Theorem 8`, `Theorem 7`) -/

section StorageFundamentalTheorems

variable {N G L S : Type*} {H : ℕ}
variable [Fintype N] [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]

/-- At any optimal multi-period storage DC-OPF primal–dual pair `(x, d)`, every storage resource
`s` achieves its decentralized LMP arbitrage best response `StorageLMPBestResp net d.pi s`, and
every generator `g` at every period `t` achieves its decentralized LMP profit-maximizing best
response `StorageGenLMPBestResp net d.pi g t`. -/
theorem storage_lmp_bestResp_of_dcopfOptimal
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {x : StorageDCOPFPrimal N G L S H} {d : StorageDCOPFDual N G L S H}
    (hx : StorageDCOPFOptimal net load x) (hd : StorageDCOPFDualOptimal net load d) :
    (∀ s : S, StorageLMPBestResp net d.pi s (x.charge s) (x.discharge s) (x.soc s)) ∧
      (∀ g : G, ∀ t : Fin H, StorageGenLMPBestResp net d.pi g t (x.gen g t)) := by
  have heq := storageDCOPF_cost_eq_dualObj_of_optimal hx hd
  have hxF := ((storageDCOPFOptimal_iff net load x).mp hx).1
  have hdF := ((storageDCOPFDualOptimal_iff net load d).mp hd).1
  rcases (storageDCOPFFeasible_iff net load x).mp hxF with
    ⟨_, _, _, _, hpmax, hpmin, hsoc0, hsocmin, hsocmax, hsoclink, hch, hdis⟩
  rcases (storageDCOPFDualFeasible_iff net d).mp hdF with
    ⟨hgd, _, _, hchd, hdisd, hsocd, _, _, hgp, hgn, hbp, hbn, htp, htn⟩
  rcases (storageDCOPF_complementary_slackness_iff hxF hdF).mp heq with
    ⟨_, _, hcgp, hcgn, _, _, _, _⟩
  refine ⟨fun s ↦ (storageLMPBestResp_iff net d.pi s (x.charge s) (x.discharge s) (x.soc s)).mpr
      ⟨(storageFeasibleTraj_iff net s (x.charge s) (x.discharge s) (x.soc s)).mpr
          ⟨hsoc0 s, hsocmin s, hsocmax s, hsoclink s, hch s, hdis s⟩,
        fun ch' dis' e' htraj' ↦ ?_⟩,
    fun g t ↦ (storageGenLMPBestResp_iff net d.pi g t (x.gen g t)).mpr
      ⟨hpmin g t, hpmax g t, fun pg' hlo hhi ↦ ?_⟩⟩
  · rw [storage_lmp_arbitrage_eq_betaPos hx hd s]
    exact storage_pi_net_lower_bound d.pi d.alpha d.betaPos d.betaNeg d.tauPos d.tauNeg s
      ch' dis' e' htraj' (hchd s) (hdisd s) (hsocd s) (hbp s) (hbn s) (htp s) (htn s)
  · have hnn := gen_compl_nonneg (hgp g t) (hgn g t) hlo hhi (hcgp g t) (hcgn g t)
    have hmul : (net.cost g - d.pi (net.genBus g) t) * (pg' - x.gen g t) =
        (d.gammaPos g t + d.gammaNeg g t) * (pg' - x.gen g t) := by
      linear_combination -(pg' - x.gen g t) * hgd g t
    linarith [mul_sub (net.cost g - d.pi (net.genBus g) t) pg' (x.gen g t)]

/-- **Second Fundamental Theorem of LME Equilibrium for Storage (`Theorem 8`)**: for any
optimal Combined Storage Model primal–dual triple `(xHat, dHat, pHat)` with `LMP = dHat.pi` and
`LME = storageExtendedLME dHat pHat`, every storage resource's optimal trajectory solves the
decentralized storage carbon problem (`Eq. (79)`), and every generator's dispatch at every
period solves the decentralized generator carbon problem (`Eq. (36)`). -/
theorem storage_second_fundamental_theorem_lme
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {xHat : StorageDCOPFPrimal N G L S H} {dHat : StorageDCOPFDual N G L S H}
    {pHat : StorageCombinedDual N G L S H}
    (hopt : StorageCombinedOptimal net load xHat dHat)
    (hp : StorageCombinedDualOptimal net load pHat) :
    (∀ s : S, StorageCarbonBestResp net dHat.pi (storageExtendedLME dHat pHat) s
        (xHat.charge s) (xHat.discharge s) (xHat.soc s)) ∧
      (∀ g : G, ∀ t : Fin H, StorageGenCarbonBestResp net dHat.pi
        (storageExtendedLME dHat pHat) g t (xHat.gen g t)) := by
  have heq := storageCombined_emissions_eq_dualObj_of_optimal hopt hp
  have hfeas := ((storageCombinedOptimal_iff net load xHat dHat).mp hopt).1
  have hpF := ((storageCombinedDualOptimal_iff net load pHat).mp hp).1
  rcases storage_lmp_bestResp_of_dcopfOptimal hfeas.storageDCOPFOptimal
      hfeas.storageDCOPFDualOptimal with ⟨hLMP_stor, hLMP_gen⟩
  rcases (storageCombinedDualFeasible_iff net load pHat).mp hpF with
    ⟨hpgd, _, _, hpchd, hpdisd, hpsocd, _, _, _, _, _, _, hpgp, hpgn, hpbp, hpbn, hptp, hptn,
      _, _, _, _, _, _, _, _, _⟩
  rcases (storageCombined_complementary_slackness_iff hfeas hpF).mp heq with
    ⟨_, _, hcpgp, hcpgn, _, _, _, _, _, _, _, _, _, _, _, _⟩
  refine ⟨fun s ↦ (storageCarbonBestResp_iff net dHat.pi (storageExtendedLME dHat pHat) s
      (xHat.charge s) (xHat.discharge s) (xHat.soc s)).mpr ⟨hLMP_stor s, fun ch' dis' e' h' ↦ ?_⟩,
    fun g t ↦ (storageGenCarbonBestResp_iff net dHat.pi (storageExtendedLME dHat pHat) g t
      (xHat.gen g t)).mpr ⟨hLMP_gen g t, fun pg' h' ↦ ?_⟩⟩
  · have hHat_lmp := (storageLMPBestResp_iff net dHat.pi s
      (xHat.charge s) (xHat.discharge s) (xHat.soc s)).mp (hLMP_stor s)
    have h'_lmp := (storageLMPBestResp_iff net dHat.pi s ch' dis' e').mp h'
    have hpi_eq : ∑ t : Fin H, dHat.pi (net.storBus s) t * (xHat.charge s t - xHat.discharge s t) =
        ∑ t : Fin H, dHat.pi (net.storBus s) t * (ch' t - dis' t) :=
      le_antisymm (hHat_lmp.2 ch' dis' e' h'_lmp.1)
        (h'_lmp.2 (xHat.charge s) (xHat.discharge s) (xHat.soc s) hHat_lmp.1)
    have hpPi_le : ∑ t : Fin H,
          pHat.pPi (net.storBus s) t * (xHat.charge s t - xHat.discharge s t) ≤
        ∑ t : Fin H, pHat.pPi (net.storBus s) t * (ch' t - dis' t) := by
      rw [storage_pPi_net_eq_pBetaPos hopt hp s]
      exact storage_pi_net_lower_bound pHat.pPi pHat.pAlpha pHat.pBetaPos pHat.pBetaNeg
        pHat.pTauPos pHat.pTauNeg s ch' dis' e' h'_lmp.1 (hpchd s) (hpdisd s) (hpsocd s)
        (hpbp s) (hpbn s) (hptp s) (hptn s)
    simp_rw [storageExtendedLME_def]
    rw [sum_affine_split, sum_affine_split, hpi_eq]
    linarith
  · have hHat_g := (storageGenLMPBestResp_iff net dHat.pi g t (xHat.gen g t)).mp (hLMP_gen g t)
    have h'_g := (storageGenLMPBestResp_iff net dHat.pi g t pg').mp h'
    have hlmp_eq : (net.cost g - dHat.pi (net.genBus g) t) * (pg' - xHat.gen g t) = 0 := by
      have h1 := hHat_g.2.2 pg' h'_g.1 h'_g.2.1
      have h2 := h'_g.2.2 (xHat.gen g t) hHat_g.1 hHat_g.2.1
      linarith
    have hnn := gen_compl_nonneg (hpgp g t) (hpgn g t) h'_g.1 h'_g.2.1 (hcpgp g t) (hcpgn g t)
    have hmul : (net.sigma g - storageExtendedLME dHat pHat (net.genBus g) t) *
        (pg' - xHat.gen g t) =
        (pHat.pGammaPos g t + pHat.pGammaNeg g t) * (pg' - xHat.gen g t) +
          pHat.pO * ((net.cost g - dHat.pi (net.genBus g) t) * (pg' - xHat.gen g t)) := by
      rw [storageExtendedLME_def]
      linear_combination (pg' - xHat.gen g t) * hpgd g t
    rw [hlmp_eq, mul_zero, add_zero] at hmul
    linarith [mul_sub (net.sigma g - storageExtendedLME dHat pHat (net.genBus g) t)
      pg' (xHat.gen g t)]

/-- **Existence of supporting LMP/LME signals for storage (`Theorem 8`)**: every
lexicographically optimal multi-period storage dispatch `xHat` admits optimal storage DC-OPF and
Combined Storage Model dual solutions `(dHat, pHat)` such that `(dHat.pi, storageExtendedLME
dHat pHat)` supports `xHat` in decentralized carbon optimization for every storage resource and
every generator–period pair. -/
theorem exists_storage_lme_supporting_dispatch
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {xHat : StorageDCOPFPrimal N G L S H} (hxHat : StorageLexDCOPFOptimal net load xHat) :
    ∃ (dHat : StorageDCOPFDual N G L S H) (pHat : StorageCombinedDual N G L S H),
      StorageCombinedOptimal net load xHat dHat ∧
        StorageCombinedDualOptimal net load pHat ∧
        (∀ s : S, StorageCarbonBestResp net dHat.pi (storageExtendedLME dHat pHat) s
          (xHat.charge s) (xHat.discharge s) (xHat.soc s)) ∧
        (∀ g : G, ∀ t : Fin H, StorageGenCarbonBestResp net dHat.pi
          (storageExtendedLME dHat pHat) g t (xHat.gen g t)) := by
  obtain ⟨dHat, hdHat⟩ := exists_storageCombinedOptimal_iff_storageLexDCOPFOptimal.mpr hxHat
  obtain ⟨pHat, hpHat, _⟩ := storageCombined_strong_duality_of_primalOptimal hdHat
  rcases storage_second_fundamental_theorem_lme hdHat hpHat with ⟨hstor, hgen⟩
  exact ⟨dHat, pHat, hdHat, hpHat, hstor, hgen⟩

/-- **First Fundamental Theorem of LMP Equilibrium for Storage**: given an optimal multi-period
storage DC-OPF primal–dual pair `(xHat, dHat)`, any feasible multi-period dispatch `x` where every
generator maximizes LMP profit, every storage resource solves its decentralized LMP arbitrage
problem (`Eq. (76)`), and line flows satisfy complementary slackness with
`(dHat.rhoPos, dHat.rhoNeg)` achieves the same minimum cost and is globally optimal for the
multi-period storage DC-OPF. -/
theorem storage_lmp_first_fundamental_theorem
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {xHat x : StorageDCOPFPrimal N G L S H} {dHat : StorageDCOPFDual N G L S H}
    (hxHat : StorageDCOPFOptimal net load xHat) (hdHat : StorageDCOPFDualOptimal net load dHat)
    (hx : StorageDCOPFFeasible net load x)
    (hgen : ∀ g : G, ∀ t : Fin H, StorageGenLMPBestResp net dHat.pi g t (x.gen g t))
    (hstor : ∀ s : S, StorageLMPBestResp net dHat.pi s (x.charge s) (x.discharge s) (x.soc s))
    (hrhoPos : ∀ l : L, ∀ t : Fin H, dHat.rhoPos l t * (net.fMax l - x.flow l t) = 0)
    (hrhoNeg : ∀ l : L, ∀ t : Fin H, dHat.rhoNeg l t * (x.flow l t + net.fMax l) = 0) :
    StorageDCOPFOptimal net load x ∧ storageCost net x = storageCost net xHat := by
  have heq := storageDCOPF_cost_eq_dualObj_of_optimal hxHat hdHat
  rcases (storageDCOPFOptimal_iff net load xHat).mp hxHat with ⟨hxHat_feas, hxHat_opt⟩
  have hdHat_feas := ((storageDCOPFDualOptimal_iff net load dHat).mp hdHat).1
  rcases storage_lmp_bestResp_of_dcopfOptimal hxHat hdHat with ⟨hHat_stor, hHat_gen⟩
  rcases (storageDCOPFDualFeasible_iff net dHat).mp hdHat_feas with
    ⟨_, hld, htd, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases (storageDCOPF_complementary_slackness_iff hxHat_feas hdHat_feas).mp heq with
    ⟨hdrpH, hdrnH, _, _, _, _, _, _⟩
  have hgen_diff : ∑ t : Fin H, ∑ g : G,
      (net.cost g - dHat.pi (net.genBus g) t) * (x.gen g t - xHat.gen g t) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun g _ ↦ ?_
    have hg := (storageGenLMPBestResp_iff net dHat.pi g t (x.gen g t)).mp (hgen g t)
    have hgH := (storageGenLMPBestResp_iff net dHat.pi g t (xHat.gen g t)).mp (hHat_gen g t)
    have h1 := hg.2.2 (xHat.gen g t) hgH.1 hgH.2.1
    have h2 := hgH.2.2 (x.gen g t) hg.1 hg.2.1
    linarith
  have hstor_diff : ∑ t : Fin H, ∑ s : S, dHat.pi (net.storBus s) t *
      ((x.charge s t - x.discharge s t) - (xHat.charge s t - xHat.discharge s t)) = 0 :=
    sum_stor_diff_eq_zero (fun s t ↦ dHat.pi (net.storBus s) t)
      x.charge x.discharge xHat.charge xHat.discharge fun s ↦ by
        have hs := (storageLMPBestResp_iff net dHat.pi s (x.charge s) (x.discharge s) (x.soc s)).mp
          (hstor s)
        have hsH := (storageLMPBestResp_iff net dHat.pi s
          (xHat.charge s) (xHat.discharge s) (xHat.soc s)).mp (hHat_stor s)
        exact le_antisymm (hs.2 (xHat.charge s) (xHat.discharge s) (xHat.soc s) hsH.1)
          (hsH.2 (x.charge s) (x.discharge s) (x.soc s) hs.1)
  have hnet_diff : (∑ t : Fin H, ∑ g : G, dHat.pi (net.genBus g) t * (x.gen g t - xHat.gen g t)) -
      (∑ t : Fin H, ∑ s : S, dHat.pi (net.storBus s) t *
        ((x.charge s t - x.discharge s t) - (xHat.charge s t - xHat.discharge s t))) = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun t _ ↦ storage_net_injection_diff_eq_zero t
      (fun i ↦ dHat.pi i t) (fun l ↦ dHat.rhoPos l t) (fun l ↦ dHat.rhoNeg l t)
      (fun l ↦ dHat.z l t) hx hxHat_feas (fun l ↦ by linarith [hld l t]) (fun i ↦ htd i t)
      (fun l ↦ hrhoPos l t) (fun l ↦ hdrpH l t) (fun l ↦ hrhoNeg l t) (fun l ↦ hdrnH l t)
  have hcost : storageCost net x = storageCost net xHat := by
    have hsub := sum_gen_diff_split net.cost (fun g t ↦ dHat.pi (net.genBus g) t) x.gen xHat.gen
    rw [← storageCost_def, ← storageCost_def] at hsub
    linarith
  exact ⟨(storageDCOPFOptimal_iff net load x).mpr
    ⟨hx, fun x' hx' ↦ hcost.le.trans (hxHat_opt x' hx')⟩, hcost⟩

/-- **First Fundamental Theorem of LME Equilibrium for Storage (`Theorem 7`)** (repaired with
economic and carbon line-congestion complementarity): given an optimal Combined Storage Model
primal–dual triple `(xHat, dHat, pHat)` with `LMP = dHat.pi` and
`LME = storageExtendedLME dHat pHat`, any feasible multi-period dispatch `x` where every
generator solves its decentralized carbon problem, every storage resource solves its
decentralized carbon problem (`Eq. (79)`), and line flows satisfy complementary slackness with
both `(dHat.rhoPos, dHat.rhoNeg)` and `(pHat.pRhoPos, pHat.pRhoNeg)` yields a globally optimal
Combined Storage Model solution `(x, dHat)`. -/
theorem storage_first_fundamental_theorem_lme
    {net : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {xHat x : StorageDCOPFPrimal N G L S H} {dHat : StorageDCOPFDual N G L S H}
    {pHat : StorageCombinedDual N G L S H}
    (hxHat : StorageCombinedOptimal net load xHat dHat)
    (hpHat : StorageCombinedDualOptimal net load pHat)
    (hx : StorageDCOPFFeasible net load x)
    (hgen : ∀ g : G, ∀ t : Fin H,
      StorageGenCarbonBestResp net dHat.pi (storageExtendedLME dHat pHat) g t (x.gen g t))
    (hstor : ∀ s : S, StorageCarbonBestResp net dHat.pi (storageExtendedLME dHat pHat) s
      (x.charge s) (x.discharge s) (x.soc s))
    (hrhoPos : ∀ l : L, ∀ t : Fin H, dHat.rhoPos l t * (net.fMax l - x.flow l t) = 0)
    (hrhoNeg : ∀ l : L, ∀ t : Fin H, dHat.rhoNeg l t * (x.flow l t + net.fMax l) = 0)
    (hpRhoPos : ∀ l : L, ∀ t : Fin H, pHat.pRhoPos l t * (net.fMax l - x.flow l t) = 0)
    (hpRhoNeg : ∀ l : L, ∀ t : Fin H, pHat.pRhoNeg l t * (x.flow l t + net.fMax l) = 0) :
    StorageCombinedOptimal net load x dHat := by
  have heq := storageCombined_emissions_eq_dualObj_of_optimal hxHat hpHat
  rcases (storageCombinedOptimal_iff net load xHat dHat).mp hxHat with ⟨hfeasHat, hoptHat⟩
  have hpHat_feas := ((storageCombinedDualOptimal_iff net load pHat).mp hpHat).1
  have hcostHat := hfeasHat.storageCost_eq_dualObj
  rcases (storageCombinedFeasible_iff net load xHat dHat).mp hfeasHat with
    ⟨hxHat_feas, hdHat, _⟩
  have hcost_eq : storageCost net x = storageCost net xHat :=
    (storage_lmp_first_fundamental_theorem hfeasHat.storageDCOPFOptimal
      hfeasHat.storageDCOPFDualOptimal hx
      (fun g t ↦ ((storageGenCarbonBestResp_iff _ _ _ _ _ _).mp (hgen g t)).1)
      (fun s ↦ ((storageCarbonBestResp_iff _ _ _ _ _ _ _).mp (hstor s)).1)
      hrhoPos hrhoNeg).2
  have hfeas_x : StorageCombinedFeasible net load x dHat :=
    (storageCombinedFeasible_iff net load x dHat).mpr ⟨hx, hdHat, by linarith⟩
  rcases storage_second_fundamental_theorem_lme hxHat hpHat with ⟨hHat_stor_c, hHat_gen_c⟩
  rcases (storageDCOPFDualFeasible_iff net dHat).mp hdHat with
    ⟨_, hld, htd, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases (storageCombinedDualFeasible_iff net load pHat).mp hpHat_feas with
    ⟨_, hpld, hptd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases (storageDCOPF_complementary_slackness_iff hxHat_feas hdHat).mp hcostHat with
    ⟨hdrpH, hdrnH, _, _, _, _, _, _⟩
  rcases (storageCombined_complementary_slackness_iff hfeasHat hpHat_feas).mp heq with
    ⟨hprpH, hprnH, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  let lme := storageExtendedLME dHat pHat
  have hgen_le : ∑ t : Fin H, ∑ g : G,
      (net.sigma g - lme (net.genBus g) t) * (x.gen g t - xHat.gen g t) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ ↦ Finset.sum_nonpos fun g _ ↦ ?_
    have hg := (storageGenCarbonBestResp_iff net dHat.pi lme g t (x.gen g t)).mp (hgen g t)
    have hgH := (storageGenCarbonBestResp_iff net dHat.pi lme g t (xHat.gen g t)).mp
      (hHat_gen_c g t)
    linarith [hg.2 (xHat.gen g t) hgH.1]
  have hstor_eq : ∑ t : Fin H, ∑ s : S, lme (net.storBus s) t *
      ((x.charge s t - x.discharge s t) - (xHat.charge s t - xHat.discharge s t)) = 0 :=
    sum_stor_diff_eq_zero (fun s t ↦ lme (net.storBus s) t)
      x.charge x.discharge xHat.charge xHat.discharge fun s ↦ by
        have hs := (storageCarbonBestResp_iff net dHat.pi lme s
          (x.charge s) (x.discharge s) (x.soc s)).mp (hstor s)
        have hsH := (storageCarbonBestResp_iff net dHat.pi lme s
          (xHat.charge s) (xHat.discharge s) (xHat.soc s)).mp (hHat_stor_c s)
        exact le_antisymm (hs.2 (xHat.charge s) (xHat.discharge s) (xHat.soc s) hsH.1)
          (hsH.2 (x.charge s) (x.discharge s) (x.soc s) hs.1)
  have hlme_net : (∑ t : Fin H, ∑ g : G, lme (net.genBus g) t * (x.gen g t - xHat.gen g t)) -
      (∑ t : Fin H, ∑ s : S, lme (net.storBus s) t *
        ((x.charge s t - x.discharge s t) - (xHat.charge s t - xHat.discharge s t))) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hd_t := storage_net_injection_diff_eq_zero t
      (fun i ↦ dHat.pi i t) (fun l ↦ dHat.rhoPos l t) (fun l ↦ dHat.rhoNeg l t)
      (fun l ↦ dHat.z l t) hx hxHat_feas (fun l ↦ by linarith [hld l t]) (fun i ↦ htd i t)
      (fun l ↦ hrhoPos l t) (fun l ↦ hdrpH l t) (fun l ↦ hrhoNeg l t) (fun l ↦ hdrnH l t)
    have hp_t := storage_net_injection_diff_eq_zero t
      (fun i ↦ pHat.pPi i t) (fun l ↦ pHat.pRhoPos l t) (fun l ↦ pHat.pRhoNeg l t)
      (fun l ↦ -pHat.pZ l t) hx hxHat_feas (fun l ↦ by linarith [hpld l t])
      (fun i ↦ by have h := hptd i t; simp only [mul_neg, Finset.sum_neg_distrib]; linarith)
      (fun l ↦ hpRhoPos l t) (fun l ↦ hprpH l t) (fun l ↦ hpRhoNeg l t) (fun l ↦ hprnH l t)
    simp_rw [lme, storageExtendedLME_def]
    rw [sum_affine_split pHat.pO (fun g ↦ pHat.pPi (net.genBus g) t)
        (fun g ↦ dHat.pi (net.genBus g) t) (fun g ↦ x.gen g t - xHat.gen g t),
      sum_affine_split pHat.pO (fun s ↦ pHat.pPi (net.storBus s) t)
        (fun s ↦ dHat.pi (net.storBus s) t)
        (fun s ↦ (x.charge s t - x.discharge s t) - (xHat.charge s t - xHat.discharge s t))]
    linear_combination hp_t + pHat.pO * hd_t
  have hem_le : storageEmissions net x ≤ storageEmissions net xHat := by
    have hsub := sum_gen_diff_split net.sigma (fun g t ↦ lme (net.genBus g) t) x.gen xHat.gen
    rw [← storageEmissions_def, ← storageEmissions_def] at hsub
    linarith
  exact (storageCombinedOptimal_iff net load x dHat).mpr
    ⟨hfeas_x, fun x' d' hfeas' ↦ hem_le.trans (hoptHat x' d' hfeas')⟩

end StorageFundamentalTheorems

end Papers.arxiv_2603_19530
