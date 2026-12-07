module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.MildSolutions
public import Papers.arxiv_2609_29891.TruncatedODE
public import Papers.arxiv_2609_29891.SteadyState
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Component Becker--Döring Theory, Binomial Reduction, and Assumption Comparison

Formalizes the one-component Becker--Döring system (`Introduction.tex` lines 5–37), the binomial
coloring reduction (`Introduction.tex` lines 164–170, `MainTheorem.tex` lines 81–82), and the
comparison with Slemrod's monotonicity bound (`MainTheorem.tex` lines 71–83) in
`arXiv:2609.29891v2`, under standard Lean axioms. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2609_29891
open scoped ENNReal Interval
open Filter Topology Set MeasureTheory Real

/-! ### One-Component Phase Space, Fluxes, Detailed Balance, and Mild Solutions -/
/-- One-component cluster index space $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
@[expose]
def OcOmega : Set ℕ := {n | 1 ≤ n}
lemma OcOmega_def : OcOmega = {n : ℕ | 1 ≤ n} := rfl
@[simp, grind =] lemma mem_OcOmega_iff {n : ℕ} : n ∈ OcOmega ↔ 1 ≤ n := Iff.rfl
/-- One-component positive finite-mass cone $X^+$; `c 0` is unconstrained. -/
@[expose]
def OcInXPlus (c : ℕ → ℝ) : Prop := (∀ n ≥ 1, 0 ≤ c n) ∧ Summable fun n : OcOmega ↦ n.1 * c n.1
lemma ocInXPlus_def {c} : OcInXPlus c ↔ (∀ n ≥ 1, 0 ≤ c n) ∧ Summable fun n : OcOmega ↦ n.1 * c n.1
  := Iff.rfl
lemma OcInXPlus.nonneg {c : ℕ → ℝ} (hc : OcInXPlus c) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ c n := hc.1 n hn
lemma OcInXPlus.summable {c} (hc : OcInXPlus c) : Summable fun n : OcOmega ↦ n.1 * c n.1 := hc.2
/-- Total monomer mass $\sum_{n=1}^\infty n c_n$. -/
@[expose]
noncomputable def ocMass (c : ℕ → ℝ) : ℝ := ∑' n : OcOmega, (n.1 : ℝ) * c n.1
lemma ocMass_def (c : ℕ → ℝ) : ocMass c = ∑' n : OcOmega, (n.1 : ℝ) * c n.1 := rfl
lemma ocMass_nonneg {c} (hc : OcInXPlus c) : 0 ≤ ocMass c := tsum_nonneg fun n ↦ mul_nonneg
  (Nat.cast_nonneg _) (hc.nonneg n.2)
lemma monomer_le_ocMass {c : ℕ → ℝ} (hc : OcInXPlus c) : c 1 ≤ ocMass c := by
  have h := hc.summable.le_tsum (⟨1, mem_OcOmega_iff.mpr le_rfl⟩ : OcOmega) fun m _ ↦ mul_nonneg
    (Nat.cast_nonneg _) (hc.nonneg m.2); change ((1 : ℕ) : ℝ) * c 1 ≤ ocMass c at h; simpa using h
/-- Prescribed-mass fiber $X^+_\rho$. -/
@[expose]
def OcInXPlusMass (ρ : ℝ) (c : ℕ → ℝ) : Prop := OcInXPlus c ∧ ocMass c = ρ
lemma ocInXPlusMass_def {ρ c} : OcInXPlusMass ρ c ↔ OcInXPlus c ∧ ocMass c = ρ := Iff.rfl
/-- One-component reaction flux $J_n(c) = a_n c_1 c_n - b_{n+1} c_{n+1}$. -/
@[expose]
def ocFlux (a b c : ℕ → ℝ) (n : ℕ) : ℝ := a n * c 1 * c n - b (n + 1) * c (n + 1)
lemma ocFlux_def (a b c) (n) : ocFlux a b c n = a n * c 1 * c n - b (n + 1) * c (n + 1) := rfl
@[simp, grind =] lemma ocFlux_apply (a b c n) : ocFlux a b c n = a n * c 1 * c n - b (n + 1) * c (n
  + 1) := rfl
/-- One-component detailed balance with $Q_1 = 1$ and $Q_n > 0$ for $n \ge 1$. -/
@[expose]
def OcSatisfiesDetailedBalance (a b Q : ℕ → ℝ) : Prop := (∀ n ≥ 1, 0 < Q n) ∧ Q 1 = 1 ∧ ∀ n ≥ 1, b
  (n + 1) = a n * Q n / Q (n + 1)
lemma ocSatisfiesDetailedBalance_def {a b Q} : OcSatisfiesDetailedBalance a b Q ↔ (∀ n ≥ 1, 0 < Q n)
  ∧ Q 1 = 1 ∧ ∀ n ≥ 1, b (n + 1) = a n * Q n / Q (n + 1) := Iff.rfl
/-- Equivalence between detailed balance and $Q_n = \prod_{k=1}^{n-1} (a_k / b_{k+1})$. -/
theorem ocSatisfiesDetailedBalance_iff_prod {a b Q : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 < a n) (hb : ∀ n ≥ 1, 0
  < b (n + 1)) : OcSatisfiesDetailedBalance a b Q ↔ ∀ n ≥ 1, Q n = ∏ k ∈ Finset.Ico 1 n, (a k / b (k
  + 1)) := by
  refine ⟨fun ⟨hQp, hQ1, hdb⟩ n hn ↦ ?_, fun hprod ↦ ?_⟩
  · induction n, hn using Nat.le_induction with
    | base => simp [hQ1]
    | succ m hm ih =>
      have hrel := hdb m hm; rw [Finset.prod_Ico_succ_top hm, ← ih]; field_simp [(hb m hm).ne', (hQp
        (m + 1) (by omega)).ne'] at hrel ⊢; linarith
  · have hQp (n : ℕ) (hn : 1 ≤ n) : 0 < Q n := hprod n hn ▸ Finset.prod_pos fun k hk ↦ div_pos (ha k
      (Finset.mem_Ico.mp hk).1) (hb k (Finset.mem_Ico.mp hk).1); refine ⟨hQp,
      (by simpa using hprod 1 le_rfl), fun n hn ↦ ?_⟩; rw [eq_div_iff (hQp (n + 1) (by omega)).ne',
      hprod (n + 1) (by omega), Finset.prod_Ico_succ_top hn, ← hprod n hn]; field_simp [(hb n
      hn).ne', (ha n hn).ne', (hQp n hn).ne']
/-- Mild solution on $[0, T)$ to the one-component Becker--Döring equations. -/
@[expose]
def OcIsMildSolution (a b : ℕ → ℝ) (T : ℝ≥0∞) (c0 : ℕ → ℝ) (c : ℝ → ℕ → ℝ) : Prop := 0 < T ∧ (∀ t ∈
  timeDom T, OcInXPlus (c t)) ∧ BddAbove (ocMass '' (c '' timeDom T)) ∧ (∀ n ≥ 1, c 0 n = c0 n) ∧ (∀
  n ≥ 1, ContinuousOn (fun t ↦ c t n) (timeDom T)) ∧ (∀ t ∈ timeDom T, (∀ᵐ τ ∂(volume.restrict (Icc
  0 t)), Summable (fun n : OcOmega ↦ a n.1 * c τ n.1 + b (n.1 + 1) * c τ (n.1 + 1))) ∧ IntegrableOn
  (fun τ ↦ ∑' n : OcOmega, (a n.1 * c τ n.1 + b (n.1 + 1) * c τ (n.1 + 1))) (Icc 0 t) volume) ∧ (∀ t
  ∈ timeDom T, c t 1 = c0 1 - ∫ τ in (0 : ℝ)..t, (ocFlux a b (c τ) 1 + ∑' n : OcOmega, ocFlux a b (c
  τ) n.1) ∧ ∀ n ≥ 2, c t n = c0 n - ∫ τ in (0 : ℝ)..t, (ocFlux a b (c τ) n - ocFlux a b (c τ) (n -
  1)))
lemma ocIsMildSolution_def {a b T c0 c} : OcIsMildSolution a b T c0 c ↔ 0 < T ∧ (∀ t ∈ timeDom T,
  OcInXPlus (c t)) ∧ BddAbove (ocMass '' (c '' timeDom T)) ∧ (∀ n ≥ 1, c 0 n = c0 n) ∧ (∀ n ≥ 1,
  ContinuousOn (fun t ↦ c t n) (timeDom T)) ∧ (∀ t ∈ timeDom T, (∀ᵐ τ ∂(volume.restrict (Icc 0 t)),
  Summable (fun n : OcOmega ↦ a n.1 * c τ n.1 + b (n.1 + 1) * c τ (n.1 + 1))) ∧ IntegrableOn (fun τ
  ↦ ∑' n : OcOmega, (a n.1 * c τ n.1 + b (n.1 + 1) * c τ (n.1 + 1))) (Icc 0 t) volume) ∧ (∀ t ∈
  timeDom T, c t 1 = c0 1 - ∫ τ in (0 : ℝ)..t, (ocFlux a b (c τ) 1 + ∑' n : OcOmega, ocFlux a b (c
  τ) n.1) ∧ ∀ n ≥ 2, c t n = c0 n - ∫ τ in (0 : ℝ)..t, (ocFlux a b (c τ) n - ocFlux a b (c τ) (n -
  1))) := Iff.rfl
/-- Global mild solution on $[0, \infty)$ to the one-component Becker--Döring equations. -/
@[expose]
def OcIsGlobalMildSolution (a b c0 : ℕ → ℝ) (c : ℝ → ℕ → ℝ) : Prop := OcIsMildSolution a b ⊤ c0 c
lemma ocIsGlobalMildSolution_def {a b c0 c} : OcIsGlobalMildSolution a b c0 c ↔ OcIsMildSolution a b
  ⊤ c0 c := Iff.rfl
lemma OcIsMildSolution.ocInXPlus_init {a b T c0 c} (hSol : OcIsMildSolution a b T c0 c) : OcInXPlus
  c0 := ⟨fun n hn ↦ hSol.2.2.2.1 n hn ▸ (hSol.2.1 0 (zero_mem_timeDom hSol.1)).nonneg hn, (hSol.2.1
  0 (zero_mem_timeDom hSol.1)).summable.congr fun n ↦ (by rw [hSol.2.2.2.1 n.1 n.2])⟩

/-! ### One-Component Equilibria, Entropy Functionals, and Fugacity Bijection -/
/-- One-component equilibrium $\bar{c}^z_n = z^n Q_n$. -/
@[expose]
def ocEquil (Q : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ := z ^ n * Q n
lemma ocEquil_def (Q : ℕ → ℝ) (z : ℝ) (n : ℕ) : ocEquil Q z n = z ^ n * Q n := rfl
@[simp, grind =] lemma ocEquil_apply (Q) (z) (n) : ocEquil Q z n = z ^ n * Q n := rfl
/-- One-component free energy $V(c)$. -/
@[expose]
noncomputable def ocFreeEnergy (Q c : ℕ → ℝ) := ∑' n : OcOmega, c n.1 * (log (c n.1 / Q n.1) - 1)
lemma ocFreeEnergy_def (Q c) : ocFreeEnergy Q c = ∑' n : OcOmega, c n.1 * (log (c n.1 / Q n.1) - 1)
  := rfl
/-- One-component extended-real entropy dissipation $D(c) \in [0, \infty]$. -/
@[expose]
noncomputable def ocDissipation (a b c : ℕ → ℝ) : ℝ≥0∞ := ∑' n : OcOmega, logDissKernel (a n.1 * c 1
  * c n.1) (b (n.1 + 1) * c (n.1 + 1))
lemma ocDissipation_def (a b c) : ocDissipation a b c = ∑' n : OcOmega, logDissKernel (a n.1 * c 1 *
  c n.1) (b (n.1 + 1) * c (n.1 + 1)) := rfl
/-- One-component relative entropy $H[c \mid d]$. -/
@[expose]
noncomputable def ocRelEntropy (c d : ℕ → ℝ) : ℝ := ∑' n : OcOmega, d n.1 * psi (c n.1 / d n.1)
lemma ocRelEntropy_def (c d) : ocRelEntropy c d = ∑' n : OcOmega, d n.1 * psi (c n.1 / d n.1) := rfl
/-- Critical equilibrium mass $\rho_s = \sum_{n=1}^\infty n z_s^n Q_n \in [0, \infty]$. -/
@[expose]
noncomputable def ocRhoS (Q : ℕ → ℝ) (zs : ℝ) : ℝ≥0∞ := ∑' n : OcOmega, .ofReal (n.1 * (zs ^ n.1 * Q
  n.1))
lemma ocRhoS_def (Q zs) : ocRhoS Q zs = ∑' n : OcOmega, .ofReal (n.1 * (zs ^ n.1 * Q n.1)) := rfl
/-- Subcritical fugacity $z_\rho \in [0, z_s]$ inverting $z \mapsto \sum_{n=1}^\infty n z^n Q_n$. -/
@[expose]
noncomputable def ocFugacityOfMass (Q : ℕ → ℝ) (zs ρ : ℝ) : ℝ := sSup {z : ℝ | z ∈ Icc 0 zs ∧
  OcInXPlus (ocEquil Q z) ∧ ocMass (ocEquil Q z) ≤ ρ}
lemma ocFugacityOfMass_def (Q zs ρ) : ocFugacityOfMass Q zs ρ = sSup {z : ℝ | z ∈ Icc 0 zs ∧
  OcInXPlus (ocEquil Q z) ∧ ocMass (ocEquil Q z) ≤ ρ} := rfl
/-- Asymptotic fugacity equal to $z_\rho$ for $\rho \le \rho_s$ and $z_s$ for $\rho > \rho_s$. -/
@[expose]
noncomputable def ocLimitFugacity (Q : ℕ → ℝ) (zs ρ : ℝ) : ℝ := if ENNReal.ofReal ρ ≤ ocRhoS Q zs
  then ocFugacityOfMass Q zs ρ else zs
lemma ocLimitFugacity_def (Q zs ρ) : ocLimitFugacity Q zs ρ = if ENNReal.ofReal ρ ≤ ocRhoS Q zs then
  ocFugacityOfMass Q zs ρ else zs := rfl
@[simp] lemma ocEquil_zero_mass (Q : ℕ → ℝ) : ocMass (ocEquil Q 0) = 0 := by
  rw [ocMass_def]; exact (tsum_congr fun n ↦
    (by have : 1 ≤ n.1 := n.2; simp [ocEquil_apply, zero_pow (by omega : n.1 ≠ 0)])).trans tsum_zero
lemma ocInXPlus_ocEquil_mono {Q : ℕ → ℝ} (hQp : ∀ n ≥ 1, 0 < Q n) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hle :
  z₁ ≤ z₂) (hX₂ : OcInXPlus (ocEquil Q z₂)) : OcInXPlus (ocEquil Q z₁) := ⟨fun n hn ↦ mul_nonneg
  (pow_nonneg hz₁ n) (hQp n hn).le, Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
  (mul_nonneg (pow_nonneg hz₁ _) (hQp n.1 n.2).le)) (fun n ↦ mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₁ hle _) (hQp n.1 n.2).le) (Nat.cast_nonneg _))
  hX₂.summable⟩
/-- For $0 \le z < z_s$, $\bar{c}^z \in X^+$ under $\lim_{n \to \infty} Q_n^{1/n} = 1 / z_s$. -/
theorem ocInXPlus_ocEquil_of_lt {Q : ℕ → ℝ} {zs z : ℝ} (hQp : ∀ n ≥ 1, 0 < Q n) (hzs : 0 < zs)
  (hroot : Tendsto (fun n : ℕ ↦ (Q n) ^ (1 / (n : ℝ))) atTop (nhds (1 / zs))) (hz0 : 0 ≤ z) (hzzs :
  z < zs) : OcInXPlus (ocEquil Q z) := by
  set r := (z + zs) / 2 with hr_def; have hr : 0 < r := (by linarith); have hnn n (hn : 1 ≤ n) : 0 ≤
    ocEquil Q z n := mul_nonneg (pow_nonneg hz0 n) (hQp n hn).le; have hg : Summable fun n : ℕ ↦ (n
    : ℝ) ^ 1 * (z / r) ^ n := summable_pow_mul_geometric_of_norm_lt_one 1
    (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hr]; linarith); refine ⟨hnn,
    (hg.of_norm_bounded_eventually_nat (f := fun n : ℕ ↦ (n : ℝ) * ocEquil Q z n) ?_).comp_injective
    Subtype.val_injective⟩; filter_upwards [(tendsto_order.mp hroot).2 (1 / r)
    (one_div_lt_one_div_of_lt hr (by linarith)), eventually_ge_atTop 1] with n hN hn; have hq := hQp
    n hn; have hnp : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn); have hid : ((Q n) ^ (1 / (n : ℝ)))
    ^ n = Q n := (by rw [← rpow_natCast, ← rpow_mul hq.le, one_div_mul_cancel hnp.ne', rpow_one]);
    have hQ : Q n ≤ (1 / r) ^ n := hid ▸ pow_le_pow_left₀ (rpow_nonneg hq.le _) hN.le n;
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnp.le (hnn n hn)), pow_one, ocEquil_apply];
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ (pow_nonneg hz0 n))
    hnp.le).trans_eq (by rw [← mul_pow, ← div_eq_mul_one_div])
/-- Equivalence between `ocRhoS Q zs ≠ ⊤` and `OcInXPlus (ocEquil Q zs)`. -/
theorem ocInXPlus_ocEquil_zs_iff {Q : ℕ → ℝ} {zs : ℝ} (hQp : ∀ n ≥ 1, 0 < Q n) (hzs : 0 ≤ zs) :
  OcInXPlus (ocEquil Q zs) ↔ ocRhoS Q zs ≠ ⊤ := by
  have hnn (n : OcOmega) : 0 ≤ (n.1 : ℝ) * (zs ^ n.1 * Q n.1) := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg hzs _) (hQp n.1 n.2).le); refine ⟨fun hX ↦
    (by rw [ocRhoS_def, ← ENNReal.ofReal_tsum_of_nonneg hnn hX.summable]; simp),
    fun hf ↦ ⟨fun n hn ↦ mul_nonneg (pow_nonneg hzs _) (hQp n hn).le, summable_of_sum_le hnn
      (c := (ocRhoS Q zs).toReal) fun S ↦ (ENNReal.ofReal_le_iff_le_toReal hf).mp (by
        change ENNReal.ofReal (∑ n ∈ S, (n.1 : ℝ) * (zs ^ n.1 * Q n.1)) ≤ _;
          rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n, ocRhoS_def]; exact sum_le_tsum S)⟩⟩
lemma ofReal_ocMass_ocEquil_zs {Q : ℕ → ℝ} {zs : ℝ} (hQp : ∀ n ≥ 1, 0 < Q n) (hzs : 0 ≤ zs) (hf :
  ocRhoS Q zs ≠ ⊤) : ENNReal.ofReal (ocMass (ocEquil Q zs)) = ocRhoS Q zs := by
  have hX := (ocInXPlus_ocEquil_zs_iff hQp hzs).mpr hf; exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦
    mul_nonneg (Nat.cast_nonneg _) (hX.nonneg n.2)) hX.summable
/-- Strict monotonicity of $z \mapsto \mathrm{ocMass}(\bar{c}^z)$ on finite-mass fugacities. -/
theorem strictMonoOn_ocMass_ocEquil {Q : ℕ → ℝ} (hQp : ∀ n ≥ 1, 0 < Q n) : StrictMonoOn (fun z ↦
  ocMass (ocEquil Q z)) {z : ℝ | 0 ≤ z ∧ OcInXPlus (ocEquil Q z)} := by
  rintro z₁ ⟨hz₁, hX₁⟩ z₂ ⟨_, hX₂⟩ hlt; have h1 : ((1 : ℕ) : ℝ) * ocEquil Q z₁ 1 < ((1 : ℕ) : ℝ) *
    ocEquil Q z₂ 1 := (by simpa [ocEquil_apply] using mul_lt_mul_of_pos_right hlt (hQp 1 le_rfl));
    have hp := (sub_pos.mpr h1).trans_le <| (hX₂.summable.sub hX₁.summable).le_tsum (⟨1,
    mem_OcOmega_iff.mpr le_rfl⟩ : OcOmega) fun m _ ↦ sub_nonneg.mpr <| mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₁ hlt.le m.1) (hQp m.1 m.2).le) (Nat.cast_nonneg
    _); rw [hX₂.summable.tsum_sub hX₁.summable] at hp; change ocMass (ocEquil Q z₁) < ocMass
    (ocEquil Q z₂); rw [ocMass_def, ocMass_def]; linarith
/-- Continuity of $z \mapsto \mathrm{ocMass}(\bar{c}^z)$ on $[0, R]$ when $\bar{c}^R \in X^+$. -/
theorem continuousOn_ocMass_ocEquil_Icc {Q : ℕ → ℝ} (hQp : ∀ n ≥ 1, 0 < Q n) {R : ℝ} (hXR :
  OcInXPlus (ocEquil Q R)) : ContinuousOn (fun z ↦ ocMass (ocEquil Q z)) (Icc 0 R) := by
  refine (tendstoUniformlyOn_tsum hXR.summable fun n z hz ↦ ?_).continuousOn <| Frequently.of_forall
    fun S ↦ continuousOn_finsetSum S fun (n : OcOmega) _ ↦ continuousOn_const.mul ((continuousOn_pow
    n.1).mul continuousOn_const); rw [Real.norm_eq_abs, ocEquil_apply, abs_of_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hz.1 _) (hQp n.1 n.2).le)), ocEquil_apply]; exact
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.1 hz.2 _) (hQp n.1
    n.2).le) (Nat.cast_nonneg _)
/-- Continuity of $z \mapsto \mathrm{ocMass}(\bar{c}^z)$ on $[0, z_s)$. -/
theorem continuousOn_ocMass_ocEquil_Ico {Q : ℕ → ℝ} {zs : ℝ} (hQp : ∀ n ≥ 1, 0 < Q n) (hzs : 0 < zs)
  (hroot : Tendsto (fun n : ℕ ↦ (Q n) ^ (1 / (n : ℝ))) atTop (nhds (1 / zs))) : ContinuousOn (fun z
  ↦ ocMass (ocEquil Q z)) (Ico 0 zs) := fun z hz ↦ (continuousOn_ocMass_ocEquil_Icc hQp
  (ocInXPlus_ocEquil_of_lt (z := (z + zs) / 2) hQp hzs hroot (by linarith [hz.1, hz.2])
  (by linarith [hz.2])) z ⟨hz.1, (by linarith [hz.2])⟩ ).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
  ⟨Iio ((z + zs) / 2), isOpen_Iio, (by change z < (z + zs) / 2; linarith [hz.2]), fun _ hx ↦
  ⟨hx.2.1, hx.1.le⟩⟩)
/-- Existence, uniqueness, and bijection specification of `ocFugacityOfMass Q zs ρ`. -/
theorem ocFugacityOfMass_spec {Q : ℕ → ℝ} {zs ρ : ℝ} (hQp : ∀ n ≥ 1, 0 < Q n) (hzs : 0 < zs) (hroot
  : Tendsto (fun n : ℕ ↦ (Q n) ^ (1 / (n : ℝ))) atTop (nhds (1 / zs))) (hρ0 : 0 ≤ ρ) (hρs :
  ENNReal.ofReal ρ ≤ ocRhoS Q zs) : ocFugacityOfMass Q zs ρ ∈ Icc 0 zs ∧ OcInXPlus (ocEquil Q
  (ocFugacityOfMass Q zs ρ)) ∧ ocMass (ocEquil Q (ocFugacityOfMass Q zs ρ)) = ρ ∧ (∀ z ∈ Icc 0 zs,
  OcInXPlus (ocEquil Q z) → ocMass (ocEquil Q z) = ρ → z = ocFugacityOfMass Q zs ρ) := by
  have hexR : ∃ R ≤ zs, 0 ≤ R ∧ OcInXPlus (ocEquil Q R) ∧ ρ ≤ ocMass (ocEquil Q R) := by
    by_cases hfin : ocRhoS Q zs = ⊤
    · by_contra! hall; have : (nhdsWithin zs (Ioo 0 zs)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hzs.ne]; exact ⟨hzs.le, le_rfl⟩)
      have hSle (S : Finset OcOmega) :
          ∑ n ∈ S, ENNReal.ofReal ((n.1 : ℝ) * (zs ^ n.1 * Q n.1)) ≤ ENNReal.ofReal ρ :=
        (ENNReal.ofReal_sum_of_nonneg (s := S) fun n _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (pow_nonneg hzs.le _) (hQp n.1 n.2).le)) ▸ ENNReal.ofReal_le_ofReal
          (le_of_tendsto ((continuous_finsetSum S fun (n : OcOmega) _ ↦ continuous_const.mul
            ((continuous_pow n.1).mul continuous_const)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds) (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall
              fun r (hr : r ∈ Ioo 0 zs) ↦ (by
                have hXr := ocInXPlus_ocEquil_of_lt hQp hzs hroot hr.1.le hr.2; exact
                  (hXr.summable.sum_le_tsum S fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (hXr.nonneg
                  n.2)).trans (hall r hr.2.le hr.1.le hXr).le)))
      rw [ocRhoS_def, tsum_eq_iSup_sum] at hfin; exact ENNReal.ofReal_ne_top (top_unique (hfin ▸
        iSup_le hSle))
    · have hXzs := (ocInXPlus_ocEquil_zs_iff hQp hzs.le).mpr hfin; exact ⟨zs, le_rfl, hzs.le, hXzs,
        (ENNReal.ofReal_le_ofReal_iff (ocMass_nonneg hXzs)).mp
        (by rwa [ofReal_ocMass_ocEquil_zs hQp hzs.le hfin])⟩
  obtain ⟨R, hRzs, hR0, hXR, hρle⟩ := hexR; obtain ⟨z₀, hz₀R, hmz₀⟩ := intermediate_value_Icc hR0
    (continuousOn_ocMass_ocEquil_Icc hQp hXR) ⟨(by simpa using hρ0), hρle⟩; have hz₀ : z₀ ∈ Icc 0 zs
    := ⟨hz₀R.1, hz₀R.2.trans hRzs⟩; have hXz₀ := ocInXPlus_ocEquil_mono hQp hz₀R.1 hz₀R.2 hXR; have
    hgr : IsGreatest {z : ℝ | z ∈ Icc 0 zs ∧ OcInXPlus (ocEquil Q z) ∧ ocMass (ocEquil Q z) ≤ ρ} z₀
    := ⟨⟨hz₀, hXz₀, hmz₀.le⟩, fun z ⟨⟨h0, _⟩, hX, hle⟩ ↦ by_contra fun hg ↦
    (by linarith [strictMonoOn_ocMass_ocEquil hQp ⟨hz₀.1, hXz₀⟩ ⟨h0, hX⟩ (not_le.mp hg)])⟩;
    rw [ocFugacityOfMass_def, hgr.csSup_eq]; exact ⟨hz₀, hXz₀, hmz₀, fun z' hz' hX' hm' ↦
    (strictMonoOn_ocMass_ocEquil hQp).injOn ⟨hz'.1, hX'⟩ ⟨hz₀.1, hXz₀⟩ (hm'.trans hmz₀.symm)⟩

/-! ### Binomial Coloring Reduction Between One- and Two-Component Models -/
/-- Two-component coagulation kernel $a_{r,s} = A_{r+s}$. -/
@[expose]
def twoCompA (A : ℕ → ℝ) (p : ℕ × ℕ) : ℝ := A (p.1 + p.2)
lemma twoCompA_def (A : ℕ → ℝ) (p : ℕ × ℕ) : twoCompA A p = A (p.1 + p.2) := rfl
@[simp, grind =] lemma twoCompA_apply (A : ℕ → ℝ) (p : ℕ × ℕ) : twoCompA A p = A (p.1 + p.2) := rfl
/-- Two-component Type I fragmentation kernel $b_{r,s} = \frac{r}{r+s} B_{r+s}$. -/
@[expose]
noncomputable def twoCompB (B : ℕ → ℝ) (p : ℕ × ℕ) : ℝ := if p.1 + p.2 = 0 then 0 else (p.1 : ℝ) /
  ((p.1 + p.2 : ℕ) : ℝ) * B (p.1 + p.2)
lemma twoCompB_def (B p) : twoCompB B p = if p.1 + p.2 = 0 then 0 else (p.1 : ℝ) / ((p.1 + p.2 : ℕ)
  : ℝ) * B (p.1 + p.2) := rfl
/-- Two-component Type II fragmentation kernel $\dot{b}_{r,s} = \frac{s}{r+s} B_{r+s}$. -/
@[expose]
noncomputable def twoCompBDot (B : ℕ → ℝ) (p : ℕ × ℕ) : ℝ := if p.1 + p.2 = 0 then 0 else (p.2 : ℝ)
  / ((p.1 + p.2 : ℕ) : ℝ) * B (p.1 + p.2)
lemma twoCompBDot_def (B p) : twoCompBDot B p = if p.1 + p.2 = 0 then 0 else (p.2 : ℝ) / ((p.1 + p.2
  : ℕ) : ℝ) * B (p.1 + p.2) := rfl
/-- Binomial two-component partition function $Q_{r,s} = \binom{r+s}{r} Q_{r+s}$. -/
@[expose]
def twoCompQ (Q1 : ℕ → ℝ) (p : ℕ × ℕ) : ℝ := (Nat.choose (p.1 + p.2) p.1 : ℝ) * Q1 (p.1 + p.2)
lemma twoCompQ_def (Q1 p) : twoCompQ Q1 p = (Nat.choose (p.1 + p.2) p.1 : ℝ) * Q1 (p.1 + p.2) := rfl
@[simp, grind =] lemma twoCompQ_apply (Q1 p) : twoCompQ Q1 p = (Nat.choose (p.1 + p.2) p.1 : ℝ) * Q1
  (p.1 + p.2) := rfl
/-- Total-size projection $x_m = \sum_{r+s=m} c_{r,s}$. -/
@[expose]
def binomialProj (c : ℕ × ℕ → ℝ) (m : ℕ) : ℝ := ∑ p ∈ omegaEq m, c p
lemma binomialProj_def (c : ℕ × ℕ → ℝ) (m : ℕ) : binomialProj c m = ∑ p ∈ omegaEq m, c p := rfl
@[simp, grind =] lemma binomialProj_apply (c m) : binomialProj c m = ∑ p ∈ omegaEq m, c p := rfl
/-- Binomial coloring lift $c_{r,s} = q^r (1 - q)^s \binom{r+s}{r} x_{r+s}$. -/
@[expose]
def binomialLift (q : ℝ) (x : ℕ → ℝ) (p : ℕ × ℕ) : ℝ := q ^ p.1 * (1 - q) ^ p.2 * (Nat.choose (p.1 +
  p.2) p.1 : ℝ) * x (p.1 + p.2)
lemma binomialLift_def (q x p) : binomialLift q x p = q ^ p.1 * (1 - q) ^ p.2 * (Nat.choose (p.1 +
  p.2) p.1 : ℝ) * x (p.1 + p.2) := rfl
@[simp, grind =] lemma binomialLift_apply (q x p) : binomialLift q x p = q ^ p.1 * (1 - q) ^ p.2 *
  (Nat.choose (p.1 + p.2) p.1 : ℝ) * x (p.1 + p.2) := rfl
private lemma omega_of_slice {n : ℕ} (hn : 1 ≤ n) {p : ℕ × ℕ} (hp : p ∈ omegaEq n) : p ∈ Omega :=
  mem_Omega_iff.mpr (mem_omegaEq_iff.mp hp ▸ hn)
private lemma bDot_swap (B p) : twoCompBDot B p = twoCompB B p.swap :=
  (by simp [twoCompBDot_def, twoCompB_def, Nat.add_comm])
private lemma lift_swap (q : ℝ) (x : ℕ → ℝ) (p : ℕ × ℕ) :
    binomialLift (1 - q) x p.swap = binomialLift q x p := (by
  simp only [binomialLift_apply, Prod.fst_swap, Prod.snd_swap, sub_sub_cancel, Nat.add_comm,
    Nat.choose_symm_add.symm]; ring)
private lemma choose_succ_cast (r s : ℕ) :
    ((r + 1 : ℕ) : ℝ) * (Nat.choose (r + 1 + s) (r + 1) : ℝ) =
      ((r + s + 1 : ℕ) : ℝ) * (Nat.choose (r + s) r : ℝ) := (by
  rw [show r + 1 + s = r + s + 1 by omega]; exact_mod_cast
    (by rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq (r + s) r]))
private lemma twoCompQ_swap (Q1 p) : twoCompQ Q1 p.swap = twoCompQ Q1 p :=
  (by simp [twoCompQ_apply, Nat.add_comm, Nat.choose_symm_add.symm])
/-- One-component detailed balance lifts to two-component detailed balance. -/
theorem satisfiesDetailedBalance_twoComp {A B Q1 : ℕ → ℝ} (hDB : OcSatisfiesDetailedBalance A B Q1)
  : SatisfiesDetailedBalance (twoCompA A) (twoCompA A) (twoCompB B) (twoCompBDot B) (twoCompQ Q1)
  := by
  obtain ⟨hQp, hQ1, hB⟩ := hDB; have h1 (p : ℕ × ℕ) (hp : 1 ≤ p.1 + p.2) :
      twoCompB B (p.1 + 1, p.2) = twoCompA A p * twoCompQ Q1 p / twoCompQ Q1 (p.1 + 1, p.2) := by
    have hch := choose_succ_cast p.1 p.2; rw [twoCompB_def, ite_eq_right_iff.mpr (by dsimp; omega)];
      dsimp only; rw [show p.1 + 1 + p.2 = p.1 + p.2 + 1 by omega] at hch ⊢; rw [hB _ hp,
      twoCompA_apply, twoCompQ_apply, twoCompQ_apply, show p.1 + 1 + p.2 = p.1 + p.2 + 1 by omega];
      field_simp [(hQp (p.1 + p.2 + 1) (by omega)).ne', Nat.cast_ne_zero.mpr (Nat.choose_pos
      (by omega : p.1 + 1 ≤ p.1 + p.2 + 1)).ne']; linear_combination A (p.1 + p.2) * Q1 (p.1 + p.2)
      * hch
  refine ⟨fun p hp ↦ mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))) (hQp _ hp),
    (by simp [hQ1]), (by simp [hQ1]), fun p hp ↦ ⟨h1 p hp, ?_⟩⟩; have hp1 := h1 p.swap
    (by dsimp; linarith [mem_Omega_iff.mp hp]); dsimp only [Prod.fst_swap, Prod.snd_swap] at hp1;
    rw [bDot_swap, Prod.swap_prod_mk, hp1, twoCompQ_swap, show (p.2 + 1, p.1) = (p.1, p.2 + 1).swap
    from rfl, twoCompQ_swap]; simp [twoCompA_apply, Nat.add_comm]
/-- Two-component detailed balance for the binomial reduction is equivalent to one-component
detailed balance. -/
theorem satisfiesDetailedBalance_twoComp_iff {A B Q1 : ℕ → ℝ} :
    SatisfiesDetailedBalance (twoCompA A) (twoCompA A) (twoCompB B) (twoCompBDot B) (twoCompQ Q1) ↔
      OcSatisfiesDetailedBalance A B Q1 := by
  refine ⟨fun ⟨hQp, hQ10, _, hrel⟩ ↦ ⟨?_, ?_, ?_⟩, satisfiesDetailedBalance_twoComp⟩
  · intro n hn
    have h := hQp (n, 0) (mem_Omega_iff.mpr (by dsimp; omega))
    rw [twoCompQ_apply] at h
    dsimp only at h
    rw [Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul] at h
    exact h
  · rw [twoCompQ_apply] at hQ10
    dsimp only at hQ10
    rw [Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul] at hQ10
    exact hQ10
  · intro n hn
    have h := (hrel (n, 0) (mem_Omega_iff.mpr (by dsimp; omega))).1
    dsimp only at h
    rw [twoCompB_def, ite_eq_right_iff.mpr (by dsimp; omega), twoCompA_apply, twoCompQ_apply,
      twoCompQ_apply] at h
    dsimp only at h
    simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul] at h
    rw [div_self (by positivity), one_mul] at h
    exact h
private lemma sum_slice_binom (q : ℝ) {F : ℕ × ℕ → ℝ} (m : ℕ) (V : ℝ) (h : ∀ p ∈ omegaEq m, F p = (q
  ^ p.1 * (1 - q) ^ p.2 * (Nat.choose m p.1 : ℝ)) * V) : ∑ p ∈ omegaEq m, F p = V := by
  have hw := add_pow q (1 - q) m; rw [add_sub_cancel, one_pow] at hw; rw [sum_omegaEq,
    Finset.sum_congr rfl fun r hr ↦ h (r, m - r) (mem_omegaEq_iff.mpr
    (by have := Finset.mem_range.mp hr; dsimp; omega)), ← Finset.sum_mul, ← hw, one_mul]
/-- Projecting `binomialLift q x` along homogeneous slices recovers $x$ for all $q$. -/
theorem binomialProj_binomialLift (q : ℝ) (x : ℕ → ℝ) (m : ℕ) : binomialProj (binomialLift q
  x) m = x m := sum_slice_binom q m (x m) fun _ hp ↦
  (by simp [binomialLift_apply, mem_omegaEq_iff.mp hp])
private lemma proj_lift (q : ℝ) (x : ℕ → ℝ) : binomialProj (binomialLift q x) = x := funext
  (binomialProj_binomialLift q x)
private def sliceEquiv : (Σ n : OcOmega, {p : ℕ × ℕ // p ∈ omegaEq n.1}) ≃ Omega where
  toFun s := ⟨s.2.1, omega_of_slice s.1.2 s.2.2⟩
  invFun p := ⟨⟨p.1.1 + p.1.2, p.2⟩, ⟨p.1, mem_omegaEq_iff.mpr rfl⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, hp⟩⟩ ↦ (by have h := mem_omegaEq_iff.mp hp; subst h; rfl)
  right_inv _ := Subtype.ext rfl
private lemma summable_slice_iff (F : ℕ × ℕ → ℝ) (hF : ∀ p ∈ Omega, 0 ≤ F p) : Summable (fun p :
  Omega ↦ F p.1) ↔ Summable (fun n : OcOmega ↦ ∑ p ∈ omegaEq n.1, F p) := by
  rw [← sliceEquiv.summable_iff]; refine ⟨fun h ↦ h.sigma.congr fun n ↦ (tsum_fintype _).trans
    (Finset.sum_coe_sort (omegaEq n.1) F), fun hsl ↦ summable_of_sum_le (fun s ↦ hF s.2.1
    (sliceEquiv s).2) (c := ∑' n : OcOmega, ∑ p ∈ omegaEq n.1, F p) fun S ↦ ?_⟩; refine
    ((Finset.sum_le_sum_of_subset_of_nonneg (t := (S.image Sigma.fst).sigma fun n ↦ (omegaEq
    n.1).attach) (fun s hs ↦ Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hs, Finset.mem_attach _
    _⟩) fun s _ _ ↦ hF s.2.1 (sliceEquiv s).2).trans_eq ?_).trans (hsl.sum_le_tsum (S.image
    Sigma.fst) fun n _ ↦ Finset.sum_nonneg fun p hp ↦ hF p (omega_of_slice n.2 hp));
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_attach (omegaEq n.1) F
private lemma tsum_slice_eq (F : ℕ × ℕ → ℝ) (hsum : Summable (fun p : Omega ↦ F p.1)) : (∑' p :
  Omega, F p.1) = ∑' n : OcOmega, ∑ p ∈ omegaEq n.1, F p := (sliceEquiv.tsum_eq (fun p : Omega ↦ F
  p.1)).symm.trans <| (sliceEquiv.summable_iff.mpr hsum).tsum_sigma.trans <| tsum_congr fun n ↦
  (tsum_fintype _).trans (Finset.sum_coe_sort (omegaEq n.1) F)
/-- Projecting $c \in X^+$ yields `OcInXPlus (binomialProj c)` and preserves total mass. -/
theorem ocInXPlus_binomialProj {c : ℕ × ℕ → ℝ} (hc : InXPlus c) : OcInXPlus (binomialProj c) ∧
  ocMass (binomialProj c) = typeIMass c + typeIIMass c := by
  have hsl (n : OcOmega) : (∑ p ∈ omegaEq n.1, ((p.1 + p.2 : ℕ) : ℝ) * c p) =
      (n.1 : ℝ) * binomialProj c n.1 := (by
    rw [binomialProj_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp ↦
      (by rw [mem_omegaEq_iff.mp hp]))
  refine ⟨⟨fun m hm ↦ Finset.sum_nonneg fun p hp ↦ hc.nonneg (omega_of_slice hm hp),
    ((summable_slice_iff (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * c p) fun p hp ↦ mul_nonneg
    (Nat.cast_nonneg _) (hc.nonneg hp)).mp hc.summable_weighted).congr hsl⟩, ?_⟩; rw [ocMass_def, ←
    tsum_congr hsl, ← tsum_slice_eq _ hc.summable_weighted, ← bdNorm_eq_add_masses hc, bdNorm_def];
    exact tsum_congr fun p ↦ (by rw [abs_of_nonneg (hc.nonneg p.2)])
/-- For $q \in [0, 1]$, `binomialLift q x` lies in $X^+$ iff $x \in \mathrm{OcInXPlus}$. -/
theorem inXPlus_binomialLift_iff {q : ℝ} (hq : q ∈ Icc 0 1) {x : ℕ → ℝ} : InXPlus (binomialLift q x)
  ↔ OcInXPlus x := by
  refine ⟨fun hX ↦ ⟨fun m hm ↦ binomialProj_binomialLift q x m ▸ (ocInXPlus_binomialProj
    hX).1.nonneg hm, (ocInXPlus_binomialProj hX).1.summable.congr fun n ↦
    (by rw [binomialProj_binomialLift])⟩, fun hx ↦ ?_⟩; have hnn : ∀ p ∈ Omega, 0 ≤ binomialLift q x
    p := fun p hp ↦ mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg
    (sub_nonneg.mpr hq.2) _)) (Nat.cast_nonneg _)) (hx.nonneg hp)
  have htot : Summable (fun p : Omega ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) * binomialLift q x p.1) :=
    (summable_slice_iff (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * binomialLift q x p) fun p hp ↦
      mul_nonneg (Nat.cast_nonneg _) (hnn p hp)).mpr (hx.summable.congr fun n ↦ (by
        rw [← binomialProj_binomialLift q x n.1, binomialProj_apply, Finset.mul_sum]; exact
          Finset.sum_congr rfl fun p hp ↦ (by rw [mem_omegaEq_iff.mp hp])))
  have hle (f : ℕ × ℕ → ℕ) (hf : ∀ p, f p ≤ p.1 + p.2) : Summable (fun p : Omega ↦ (f p.1 : ℝ) *
    binomialLift q x p.1) := Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (Nat.cast_nonneg _) (hnn
    p.1 p.2)) (fun p ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hf p.1) (hnn p.1 p.2)) htot;
    exact ⟨hnn, hle Prod.fst fun _ ↦ Nat.le_add_right _ _, hle Prod.snd fun _ ↦ Nat.le_add_left _ _⟩
/-- Component masses of `binomialLift q x` for $q \in [0, 1]$ and $x \in \mathrm{OcInXPlus}$. -/
theorem masses_binomialLift {q : ℝ} (hq : q ∈ Icc 0 1) {x : ℕ → ℝ} (hx : OcInXPlus x) : typeIMass
  (binomialLift q x) = q * ocMass x ∧ typeIIMass (binomialLift q x) = (1 - q) * ocMass x := by
  have hX := (inXPlus_binomialLift_iff hq).mpr hx
  have hI : typeIMass (binomialLift q x) = q * ocMass x := by
    rw [typeIMass_def, tsum_slice_eq (fun p ↦ (p.1 : ℝ) * binomialLift q x p) hX.summable_fst,
      ocMass_def, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_; obtain ⟨k, hk⟩ : ∃ k, n.1 = k + 1
      := ⟨n.1 - 1, (by have : 1 ≤ n.1 := n.2; omega)⟩; rw [sum_omegaEq, hk, Finset.sum_range_succ',
      Nat.cast_zero, zero_mul, add_zero]; simp only [Nat.succ_sub_succ_eq_sub]; rw [← sum_omegaEq k
      (fun p : ℕ × ℕ ↦ ((p.1 + 1 : ℕ) : ℝ) * binomialLift q x (p.1 + 1, p.2))]; refine
      sum_slice_binom q k (q * (((k + 1 : ℕ) : ℝ) * x (k + 1))) fun p hp ↦ ?_; have hpk :=
      mem_omegaEq_iff.mp hp; have hid := choose_succ_cast p.1 p.2; rw [show p.1 + 1 + p.2 = k + 1
      by omega, hpk] at hid; simp only [binomialLift_apply, show p.1 + 1 + p.2 = k + 1 by omega,
      pow_succ]; linear_combination q * q ^ p.1 * (1 - q) ^ p.2 * x (k + 1) * hid
  have hp := (ocInXPlus_binomialProj hX).2; rw [proj_lift] at hp; exact ⟨hI, (by linarith)⟩
private lemma rates2_nn {A B : ℕ → ℝ} (hRates : ∀ n ≥ 1, 0 ≤ A n ∧ 0 ≤ B (n + 1)) : ∀ p ∈ Omega, 0 ≤
  twoCompA A p ∧ 0 ≤ twoCompA A p ∧ 0 ≤ twoCompB B (p.1 + 1, p.2) ∧ 0 ≤ twoCompBDot B (p.1, p.2 + 1)
  := fun p hp ↦ by
  have hp1 := mem_Omega_iff.mp hp
  have h1 (q : ℕ × ℕ) (hq : 1 ≤ q.1 + q.2) : 0 ≤ twoCompB B (q.1 + 1, q.2) := by
    rw [twoCompB_def, ite_eq_right_iff.mpr (by dsimp; omega)]; dsimp only; rw [show q.1 + 1 + q.2 =
      q.1 + q.2 + 1 by omega]; exact mul_nonneg (by positivity) (hRates _ hq).2
  exact ⟨(hRates _ hp1).1, (hRates _ hp1).1, h1 p hp1, bDot_swap B (p.1, p.2 + 1) ▸ h1 p.swap
    (by dsimp; omega)⟩
private noncomputable def w2 (A B : ℕ → ℝ) (c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ := (twoCompA A p +
  twoCompA A p) * c p + twoCompB B (p.1 + 1, p.2) * c (p.1 + 1, p.2) + twoCompBDot B (p.1, p.2 + 1)
  * c (p.1, p.2 + 1)
private lemma w2_nn {A B : ℕ → ℝ} (hR : ∀ n ≥ 1, 0 ≤ A n ∧ 0 ≤ B (n + 1)) {c : ℕ × ℕ → ℝ} (hc :
  InXPlus c) {p : ℕ × ℕ} (hp : p ∈ Omega) : 0 ≤ w2 A B c p := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := rates2_nn hR p hp; exact add_nonneg (add_nonneg (mul_nonneg
    (add_nonneg ha1 ha2) (hc.nonneg hp)) (mul_nonneg hb1 (hc.nonneg (succ_fst_mem_Omega p))))
    (mul_nonneg hb2 (hc.nonneg (succ_snd_mem_Omega p)))
private lemma sum_slice_swap (f : ℕ × ℕ → ℝ) (n : ℕ) : ∑ p ∈ omegaEq n, f p.swap = ∑ p ∈ omegaEq n,
  f p := Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ mem_omegaEq_iff.mpr
  (by dsimp; linarith [mem_omegaEq_iff.mp hp])) (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦
  ⟨p.swap, mem_omegaEq_iff.mpr (by dsimp; linarith [mem_omegaEq_iff.mp hp]), Prod.swap_swap p⟩) fun
  _ _ ↦ rfl
private lemma proj_one (c : ℕ × ℕ → ℝ) : binomialProj c 1 = c (0, 1) + c (1, 0) :=
  (by rw [binomialProj_apply, sum_omegaEq 1, Finset.sum_range_succ, Finset.sum_range_one])
private lemma sum_slice_frag (B : ℕ → ℝ) (c : ℕ × ℕ → ℝ) (n : ℕ) : ∑ p ∈ omegaEq n, (twoCompB B (p.1
  + 1, p.2) * c (p.1 + 1, p.2) + twoCompBDot B (p.1, p.2 + 1) * c (p.1, p.2 + 1)) = B (n + 1) *
  binomialProj c (n + 1) := by
  have hb (d : ℕ × ℕ → ℝ) : ∑ p ∈ omegaEq n, twoCompB B (p.1 + 1, p.2) * d (p.1 + 1, p.2) = ∑ p ∈
    omegaEq (n + 1), ((p.1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * B (n + 1) * d p := by
    rw [sum_omegaEq, sum_omegaEq]; symm; rw [show n + 1 + 1 = (n + 1) + 1 from rfl,
      Finset.sum_range_succ', Nat.cast_zero, zero_div, zero_mul, zero_mul, add_zero]; refine
      Finset.sum_congr rfl fun r hr ↦ ?_; have := Finset.mem_range.mp hr; rw [twoCompB_def,
      ite_eq_right_iff.mpr (by dsimp; omega), show n + 1 - (r + 1) = n - r by omega]; dsimp only;
      rw [show r + 1 + (n - r) = n + 1 by omega]
  have h2 : ∑ p ∈ omegaEq n, twoCompBDot B (p.1, p.2 + 1) * c (p.1, p.2 + 1) = ∑ p ∈ omegaEq (n +
    1), ((p.2 : ℝ) / ((n + 1 : ℕ) : ℝ)) * B (n + 1) * c p := by
    rw [← sum_slice_swap (fun p ↦ twoCompBDot B (p.1, p.2 + 1) * c (p.1, p.2 + 1)) n];
      simp only [Prod.fst_swap, Prod.snd_swap, bDot_swap, Prod.swap_prod_mk]; exact (hb (c ∘
      Prod.swap)).trans (sum_slice_swap _ (n + 1)).symm
  rw [Finset.sum_add_distrib, hb c, h2, ← Finset.sum_add_distrib, binomialProj_apply,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [← add_mul, ← add_mul, ← add_div,
    show (p.1 : ℝ) + p.2 = ((n + 1 : ℕ) : ℝ) by exact_mod_cast mem_omegaEq_iff.mp hp, div_self
    (by positivity), one_mul]
private lemma sum_slice_flux (A B : ℕ → ℝ) (c : ℕ × ℕ → ℝ) (n : ℕ) : ∑ p ∈ omegaEq n, (fluxR
  (twoCompA A) (twoCompB B) c p + fluxS (twoCompA A) (twoCompBDot B) c p) = ocFlux A B (binomialProj
  c) n := by
  rw [Finset.sum_congr rfl fun p hp ↦ (show fluxR (twoCompA A) (twoCompB B) c p + fluxS (twoCompA A)
    (twoCompBDot B) c p = A n * (c (0, 1) + c (1, 0)) * c p - (twoCompB B (p.1 + 1, p.2) * c (p.1 +
    1, p.2) + twoCompBDot B (p.1, p.2 + 1) * c (p.1, p.2 + 1))
    by rw [fluxR_apply, fluxS_apply, twoCompA_apply, mem_omegaEq_iff.mp hp]; ring),
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_slice_frag B c n, ← proj_one c, ←
    binomialProj_apply, ocFlux_apply]
private abbrev aeSumInt {α : Type*} (s : Set ℝ) (u : ℝ → α → ℝ) : Prop := (∀ᵐ τ ∂(volume.restrict
  s), Summable (u τ)) ∧ IntegrableOn (fun τ ↦ ∑' i, u τ i) s volume
private lemma int_tsum_of_le {α β : Type*} [Countable α] {s : Set ℝ} (hsm :
  MeasurableSet s) {u : ℝ → α → ℝ} {v : ℝ → β → ℝ} (hu0 : ∀ τ ∈ s, ∀ i, 0 ≤ u τ i) (huC : ∀ i,
  ContinuousOn (fun τ ↦ u τ i) s) {K : ℝ} (hsum : ∀ τ ∈ s, Summable (v τ) → Summable (u τ) ∧ (∑' i,
  u τ i) ≤ K * ∑' j, v τ j) (hv : aeSumInt s v) : aeSumInt s u := by
  have hm := ae_restrict_mem (μ := volume) hsm; refine
    ⟨(by filter_upwards [hv.1, hm] with τ hs hτ; exact (hsum τ hτ hs).1), (hv.2.const_mul K).mono'
    (AEStronglyMeasurable.tsum fun i ↦ (huC i).aestronglyMeasurable hsm) ?_⟩; filter_upwards [hv.1,
    hm] with τ hs hτ; rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (hu0 τ hτ))]; exact (hsum τ
    hτ hs).2
private lemma integrable_w2_iff {A B : ℕ → ℝ} (hR : ∀ n ≥ 1, 0 ≤ A n ∧ 0 ≤ B (n + 1)) {s : Set ℝ}
  (hsm : MeasurableSet s) {c : ℝ → ℕ × ℕ → ℝ} (hX : ∀ τ ∈ s, InXPlus (c τ)) (hC : ∀ p ∈ Omega,
  ContinuousOn (fun τ ↦ c τ p) s) : aeSumInt s (fun τ (p : Omega) ↦ w2 A B (c τ) p.1) ↔ aeSumInt s
  (fun τ (n : OcOmega) ↦ A n.1 * binomialProj (c τ) n.1 + B (n.1 + 1) * binomialProj (c τ) (n.1 +
  1)) := by
  let y τ := binomialProj (c τ); let g τ (n : OcOmega) := A n.1 * y τ n.1 + B (n.1 + 1) * y τ (n.1 +
    1)
  have hw2s (d : ℕ × ℕ → ℝ) (n : ℕ) : ∑ p ∈ omegaEq n, w2 A B d p = 2 * A n * binomialProj d n + B
    (n + 1) * binomialProj d (n + 1) := by
    simp only [w2, add_assoc, Finset.sum_add_distrib, twoCompA_apply]
    rw [Finset.sum_congr rfl fun p hp ↦ (by rw [mem_omegaEq_iff.mp hp]; ring :
      (A (p.1 + p.2) + A (p.1 + p.2)) * d p = 2 * A n * d p), ← Finset.mul_sum,
      ← binomialProj_apply, ← Finset.sum_add_distrib, sum_slice_frag B d n]
  have hX1 τ (hτ : τ ∈ s) : OcInXPlus (y τ) := (ocInXPlus_binomialProj (hX τ hτ)).1; have hC1 (n :
    ℕ) (hn : 1 ≤ n) : ContinuousOn (fun τ ↦ y τ n) s := continuousOn_finsetSum (omegaEq n) fun p hp
    ↦ hC p (omega_of_slice hn hp); have hsw τ (hτ : τ ∈ s) := summable_slice_iff (w2 A B (c τ)) fun
    _ hp ↦ w2_nn hR (hX τ hτ) hp; have hnn τ (hτ : τ ∈ s) (n : OcOmega) : 0 ≤ g τ n := add_nonneg
    (mul_nonneg (hR n.1 n.2).1 ((hX1 τ hτ).nonneg n.2)) (mul_nonneg (hR n.1 n.2).2 ((hX1 τ
    hτ).nonneg (Nat.le_succ_of_le n.2)))
  refine ⟨int_tsum_of_le hsm hnn (fun n ↦ (continuousOn_const.mul (hC1 n.1 n.2)).add
    (continuousOn_const.mul (hC1 _ (Nat.le_succ_of_le n.2)))) (K := 1) (fun τ hτ hs2 ↦ ?_),
    int_tsum_of_le hsm (fun τ hτ p ↦ w2_nn hR (hX τ hτ) p.2) (fun p ↦ ((continuousOn_const.mul (hC
    p.1 p.2)).add (continuousOn_const.mul (hC _ (succ_fst_mem_Omega p.1)))).add
    (continuousOn_const.mul (hC _ (succ_snd_mem_Omega p.1)))) (K := 2) (fun τ hτ hs1 ↦ ?_)⟩
  · have hle (n : OcOmega) : g τ n ≤ ∑ p ∈ omegaEq n.1, w2 A B (c τ) p :=
      (by rw [hw2s]; linarith [mul_nonneg (hR n.1 n.2).1 ((hX1 τ hτ).nonneg n.2)]); have hs1 :=
      Summable.of_nonneg_of_le (hnn τ hτ) hle ((hsw τ hτ).mp hs2); exact ⟨hs1, (hs1.tsum_le_tsum hle
      ((hsw τ hτ).mp hs2)).trans_eq (by rw [one_mul, tsum_slice_eq (w2 A B (c τ)) hs2])⟩
  · have hle (n : OcOmega) : ∑ p ∈ omegaEq n.1, w2 A B (c τ) p ≤ 2 * g τ n := (by
      rw [hw2s]; linarith [mul_nonneg (hR n.1 n.2).2 ((hX1 τ hτ).nonneg (Nat.le_succ_of_le n.2))])
    have hs2 := (hsw τ hτ).mpr <| Summable.of_nonneg_of_le (fun n ↦ Finset.sum_nonneg fun p hp ↦
      w2_nn hR (hX τ hτ) (omega_of_slice n.2 hp)) hle (hs1.mul_left 2); exact ⟨hs2, (tsum_slice_eq
      (w2 A B (c τ)) hs2).trans_le ((((hsw τ hτ).mp hs2).tsum_le_tsum hle (hs1.mul_left 2)).trans_eq
      tsum_mul_left)⟩
private lemma dels_swap (JS p) : dels JS p = delr (JS ∘ Prod.swap) p.swap :=
  (by simp [dels_def, delr_def, extOmega_def, Nat.add_comm])
private lemma sum_slice_delr (JR : ℕ × ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) : ∑ p ∈ omegaEq n, delr JR p = (∑
  p ∈ omegaEq n, JR p) - ∑ q ∈ omegaEq (n - 1), JR q := by
  rw [sum_omegaEq n, sum_omegaEq n, sum_omegaEq (n - 1), Finset.sum_congr rfl fun r hr ↦
    (show delr JR (r, n - r) = JR (r, n - r) - if r = 0 then 0 else JR (r - 1, n - r) by
      have := Finset.mem_range.mp hr; rw [delr_def, extOmega_of_mem (by omega)]; split_ifs; · rfl
      · exact congrArg (JR (r, n - r) - ·) (extOmega_of_mem (p := (r - 1, n - r)) (by omega))),
    Finset.sum_sub_distrib]; congr 1
  rw [Finset.sum_range_succ']; simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]; rw [show n = n -
    1 + 1 by omega]; exact Finset.sum_congr rfl fun _ _ ↦ congrArg JR (Prod.ext (by omega)
    (by omega))
private lemma cont_delr {F : ℝ → ℕ × ℕ → ℝ} {s : Set ℝ} (hC : ∀ q ∈ Omega, ContinuousOn (fun τ ↦ F τ
  q) s) (p : ℕ × ℕ) : ContinuousOn (fun τ ↦ delr (F τ) p) s := by
  have hE (q : ℕ × ℕ) : ContinuousOn (fun τ ↦ extOmega (F τ) q) s := if hq : 1 ≤ q.1 + q.2 then (hC
    q hq).congr fun _ _ ↦ extOmega_of_mem hq else continuousOn_const.congr fun _ _ ↦
    (by rw [extOmega_def, ite_eq_right_iff.mpr (by omega)]); exact if h : p.1 = 0 then (hE p).congr
    fun _ _ ↦ (by simp [delr_def, h]) else ((hE p).sub (hE (p.1 - 1, p.2))).congr fun _ _ ↦
    (by simp [delr_def, h])
/-- Projecting a mild solution of the binomial two-component model gives a 1-component solution. -/
theorem ocIsMildSolution_binomialProj {A B : ℕ → ℝ} {T : ℝ≥0∞} {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
  (hR : ∀ n ≥ 1, 0 ≤ A n ∧ 0 ≤ B (n + 1)) (hSol : IsMildSolution (twoCompA A) (twoCompA A) (twoCompB
  B) (twoCompBDot B) T c0 c) : OcIsMildSolution A B T (binomialProj c0) (fun t ↦ binomialProj (c t))
  := by
  have hR2 := rates2_nn hR; have ⟨hT, hX, hInit, hCont, ⟨M, hBdd⟩, hInt2, hMild2⟩ := hSol
  refine ⟨hT, fun t ht ↦ (ocInXPlus_binomialProj (hX t ht)).1, ⟨M, (by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [(ocInXPlus_binomialProj (hX t ht)).2, ←
        bdNorm_eq_add_masses (hX t ht)]; exact hBdd t ht)⟩,
    fun n hn ↦ Finset.sum_congr rfl fun p hp ↦ hInit p (omega_of_slice hn hp),
    fun n hn ↦ continuousOn_finsetSum (omegaEq n) fun p hp ↦ hCont p (omega_of_slice hn hp),
    fun t ht ↦ (integrable_w2_iff hR measurableSet_Icc (fun τ hτ ↦ hX τ (Icc_subset_timeDom ht hτ))
      fun p hp ↦ (hCont p hp).mono (Icc_subset_timeDom ht)).mp (hInt2 t ht), fun t ht ↦ ?_⟩
  have hsub := Icc_subset_timeDom ht; obtain ⟨hm10, hm01, hmge2⟩ := hMild2 t ht; let hc p hp :=
    (hCont p hp).mono hsub; let JR τ := fluxR (twoCompA A) (twoCompB B) (c τ); let JS τ := fluxS
    (twoCompA A) (twoCompBDot B) (c τ); have hcR p (hp : p ∈ Omega) : ContinuousOn (fun τ ↦ JR τ p)
    (Icc 0 t) := ((continuousOn_const.mul (hc _ one_zero_mem_Omega)).mul (hc p hp)).sub
    (continuousOn_const.mul (hc _ (succ_fst_mem_Omega p))); have hcS p (hp : p ∈ Omega) :
    ContinuousOn (fun τ ↦ JS τ p) (Icc 0 t) := ((continuousOn_const.mul (hc _
    zero_one_mem_Omega)).mul (hc p hp)).sub (continuousOn_const.mul (hc _ (succ_snd_mem_Omega p)))
  refine ⟨?_, fun n hn ↦ ?_⟩
  · have hw (wR wS : ℝ) (hw1 : |wR| ≤ 1 ∧ |wS| ≤ 1) := hSol.integrableOn_weighted_flux_tsum hR2
      zero_le_one (wR := fun _ ↦ wR) (wS := fun _ ↦ wS) (fun _ _ ↦ hw1) ht; have hwR := hw 1 0
      (by norm_num); have hwS := hw 0 1 (by norm_num); have hIm p₀ (hp₀ : p₀ ∈ Omega) {G : ℝ → ℕ × ℕ
      → ℝ} (hIG : IntegrableOn (fun τ ↦ ∑' p : Omega, G τ p.1) (Icc 0 t) volume) :
      IntervalIntegrable (fun τ ↦ JR τ p₀ + JS τ p₀ + ∑' p : Omega, G τ p.1) volume 0 t := (((hcR p₀
      hp₀).add (hcS p₀ hp₀)).intervalIntegrable_of_Icc ht.1).add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hIG); dsimp only; rw [proj_one (c
      t), proj_one c0, hm01, hm10, sub_add_sub_comm, ← intervalIntegral.integral_add (hIm (0, 1)
      zero_one_mem_Omega (by simpa using hwS.2)) (hIm (1, 0) one_zero_mem_Omega
      (by simpa using hwR.2))]; congr 1; refine intervalIntegral.integral_congr_ae ?_;
      rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]; filter_upwards [ae_mono
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hwR.1, ae_mono (Measure.restrict_mono
      Ioc_subset_Icc_self le_rfl) hwS.1] with τ hsR hsS; have hsR' : Summable fun p : Omega ↦ JR τ
      p.1 := (by simpa [JR] using hsR); have hsS' : Summable fun p : Omega ↦ JS τ p.1 :=
      (by simpa [JS] using hsS); have hts : (∑' p : Omega, JS τ p.1) + ∑' p : Omega, JR τ p.1 = ∑' n
      : OcOmega, ocFlux A B (binomialProj (c τ)) n.1 := (add_comm _ _).trans (((hsR'.tsum_add
      hsS').symm.trans (tsum_slice_eq (fun p ↦ JR τ p + JS τ p) (hsR'.add hsS'))).trans (tsum_congr
      fun n ↦ sum_slice_flux A B (c τ) n.1)); have h1f := sum_slice_flux A B (c τ) 1;
      rw [sum_omegaEq 1, Finset.sum_range_succ, Finset.sum_range_one] at h1f; linarith
  · have hInt_p : ∀ p ∈ omegaEq n, IntervalIntegrable (fun τ ↦ delr (JR τ) p + dels (JS τ) p) volume
      0 t := fun p _ ↦ ((cont_delr hcR p).add ((cont_delr (F := fun τ ↦ JS τ ∘ Prod.swap) (fun q hq
      ↦ hcS q.swap (by rw [mem_Omega_iff]; dsimp; linarith [mem_Omega_iff.mp hq])) p.swap).congr fun
      _ _ ↦ dels_swap _ p)).intervalIntegrable_of_Icc ht.1; dsimp only; rw [binomialProj_apply,
      binomialProj_apply, Finset.sum_congr rfl fun p hp ↦ hmge2 p
      (by rw [mem_omegaEq_iff.mp hp]; exact hn), Finset.sum_sub_distrib, ←
      intervalIntegral.integral_finsetSum hInt_p]; congr 1; refine intervalIntegral.integral_congr
      fun τ _ ↦ ?_
    have hS : ∑ p ∈ omegaEq n, dels (JS τ) p =
        (∑ p ∈ omegaEq n, JS τ p) - ∑ q ∈ omegaEq (n - 1), JS τ q := (by
      simp only [dels_swap]; rw [sum_slice_swap (delr (JS τ ∘ Prod.swap)) n, sum_slice_delr _ hn,
        Function.comp_def, sum_slice_swap (JS τ) n, sum_slice_swap (JS τ) (n - 1)])
    rw [Finset.sum_add_distrib, hS, sum_slice_delr (JR τ) hn, ← sum_slice_flux, ← sum_slice_flux,
      Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
/-- Global mild solutions project under `binomialProj` to 1-component global mild solutions. -/
theorem ocIsGlobalMildSolution_binomialProj {A B : ℕ → ℝ} {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
  (hRates : ∀ n ≥ 1, 0 ≤ A n ∧ 0 ≤ B (n + 1)) (hSol : IsGlobalMildSolution (twoCompA A) (twoCompA A)
  (twoCompB B) (twoCompBDot B) c0 c) : OcIsGlobalMildSolution A B (binomialProj c0) (fun t ↦
  binomialProj (c t)) := ocIsMildSolution_binomialProj hRates hSol
private lemma fluxR_lift (A B : ℕ → ℝ) (q : ℝ) (x : ℕ → ℝ) (p : ℕ × ℕ) : fluxR (twoCompA A)
  (twoCompB B) (binomialLift q x) p = q * binomialLift q (ocFlux A B x) p := by
  have hch := choose_succ_cast p.1 p.2; rw [fluxR_apply, twoCompA_apply, twoCompB_def,
    ite_eq_right_iff.mpr (by dsimp; omega)]; dsimp only; simp only [binomialLift_apply,
    Nat.add_zero, pow_one, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, ocFlux_apply]; rw [show
    p.1 + 1 + p.2 = p.1 + p.2 + 1 by omega] at hch ⊢;
    field_simp [(by positivity : ((p.1 + p.2 + 1 : ℕ) : ℝ) ≠ 0)]; linear_combination q ^ p.1 * q *
    (1 - q) ^ p.2 * B (p.1 + p.2 + 1) * x (p.1 + p.2 + 1) * (-hch)
private lemma fluxS_lift (A B : ℕ → ℝ) (q : ℝ) (x : ℕ → ℝ) (p : ℕ × ℕ) : fluxS (twoCompA A)
  (twoCompBDot B) (binomialLift q x) p = (1 - q) * binomialLift q (ocFlux A B x) p := by
  have h := fluxR_lift A B (1 - q) x p.swap; rw [fluxR_apply, show (1, 0) = (0, 1).swap from rfl,
    show (p.swap.1 + 1, p.swap.2) = (p.1, p.2 + 1).swap from rfl, lift_swap, lift_swap, lift_swap,
    lift_swap] at h; simp only [twoCompA_apply, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap,
    Nat.add_comm] at h; rw [fluxS_apply, twoCompA_apply, bDot_swap, Prod.swap_prod_mk]; exact h
private lemma del_flux_lift (A B : ℕ → ℝ) (q : ℝ) (x : ℕ → ℝ) {p : ℕ × ℕ} (hp2 : 2 ≤ p.1 + p.2) :
  delr (fluxR (twoCompA A) (twoCompB B) (binomialLift q x)) p + dels (fluxS (twoCompA A)
  (twoCompBDot B) (binomialLift q x)) p = (q ^ p.1 * (1 - q) ^ p.2 * (Nat.choose (p.1 + p.2) p.1 :
  ℝ)) * (ocFlux A B x (p.1 + p.2) - ocFlux A B x (p.1 + p.2 - 1)) := by
  let JR := fluxR (twoCompA A) (twoCompB B) (binomialLift q x); let JS := fluxS (twoCompA A)
    (twoCompBDot B) (binomialLift q x); have hR u (hu : 1 ≤ u.1 + u.2) : extOmega JR u = q *
    binomialLift q (ocFlux A B x) u := (extOmega_of_mem hu).trans (fluxR_lift A B q x u); have hS u
    (hu : 1 ≤ u.1 + u.2) : extOmega JS u = (1 - q) * binomialLift q (ocFlux A B x) u :=
    (extOmega_of_mem hu).trans (fluxS_lift A B q x u); change delr JR p + dels JS p = _
  rcases p with ⟨_ | r, _ | s⟩ <;> simp only [delr_def, dels_def, ↓reduceIte, Nat.succ_ne_zero,
    Nat.add_sub_cancel] at hp2 ⊢
  · omega
  · rw [hR _ (by dsimp; omega), hS _ (by dsimp; omega), hS _ (by dsimp; omega)];
      simp [binomialLift_apply]; ring
  · rw [hR _ (by dsimp; omega), hR _ (by dsimp; omega), hS _ (by dsimp; omega)];
      simp [binomialLift_apply]; ring
  · rw [hR _ (by dsimp; omega), hR _ (by dsimp; omega), hS _ (by dsimp; omega), hS _
      (by dsimp; omega)]; simp only [binomialLift_apply]; rw [show r + 1 + (s + 1) - 1 = r + s + 1
      by omega, show r + (s + 1) = r + s + 1 by omega, show r + 1 + s = r + s + 1 by omega, show r +
      1 + (s + 1) = (r + s + 1) + 1 by omega, Nat.choose_succ_succ (r + s + 1) r, Nat.cast_add];
      ring
private lemma tsum_lift {q : ℝ} (hq : q ∈ Icc 0 1) {G : ℕ → ℝ} (hG : Summable fun n : OcOmega ↦ |G
  n.1|) : (∑' p : Omega, binomialLift q G p.1) = ∑' n : OcOmega, G n.1 := by
  have hsum : Summable fun p : Omega ↦ binomialLift q G p.1 := Summable.of_norm <|
    (summable_slice_iff (fun p ↦ ‖binomialLift q G p‖) fun _ _ ↦ norm_nonneg _).mpr <|
      hG.congr fun n ↦ (binomialProj_binomialLift q (fun m ↦ |G m|) n.1).symm.trans <|
        Finset.sum_congr rfl fun p _ ↦ (by
          simp only [Real.norm_eq_abs, binomialLift_apply, abs_mul, abs_of_nonneg (pow_nonneg hq.1
            _), abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hq.2) _), abs_of_nonneg (Nat.cast_nonneg
            (α := ℝ) _)])
  exact (tsum_slice_eq (binomialLift q G) hsum).trans (tsum_congr fun n ↦ binomialProj_binomialLift
    q G n.1)
/-- Lifting a 1-component mild solution by `binomialLift q` ($q \in [0, 1]$) gives a solution. -/
theorem isMildSolution_binomialLift {A B : ℕ → ℝ} {T : ℝ≥0∞} {q : ℝ} (hq : q ∈ Icc 0 1) (hR : ∀ n ≥
  1, 0 ≤ A n ∧ 0 ≤ B (n + 1)) {x0 : ℕ → ℝ} {x : ℝ → ℕ → ℝ} (hOc : OcIsMildSolution A B T x0 x) :
  IsMildSolution (twoCompA A) (twoCompA A) (twoCompB B) (twoCompBDot B) T (binomialLift q x0) (fun t
  ↦ binomialLift q (x t)) := by
  obtain ⟨hT, hX1, ⟨M, hBdd1⟩, hI0, hC1, hInt1, hM1⟩ := hOc; let c t := binomialLift q (x t); have
    hX2 t (ht : t ∈ timeDom T) : InXPlus (c t) := (inXPlus_binomialLift_iff hq).mpr (hX1 t ht); have
    hC2 p (hp : p ∈ Omega) : ContinuousOn (fun t ↦ c t p) (timeDom T) := continuousOn_const.mul (hC1
    (p.1 + p.2) hp); refine ⟨hT, hX2, fun p hp ↦ (by simp [binomialLift_apply, hI0 (p.1 + p.2) hp]),
    hC2,
    ⟨max M 0, fun t ht ↦ (by
      rw [bdNorm_eq_add_masses (hX2 t ht), ← (ocInXPlus_binomialProj (hX2 t ht)).2, proj_lift];
        exact (hBdd1 ⟨x t, ⟨t, ht, rfl⟩, rfl⟩).trans (le_max_left _ _))⟩,
    fun t ht ↦ (integrable_w2_iff hR measurableSet_Icc (fun τ hτ ↦ hX2 τ (Icc_subset_timeDom ht hτ))
      fun p hp ↦ (hC2 p hp).mono (Icc_subset_timeDom ht)).mpr
      (by simpa only [c, proj_lift] using hInt1 t ht), fun t ht ↦ ?_⟩
  obtain ⟨hm1, hmge2⟩ := hM1 t ht; obtain ⟨hae1, _⟩ := hInt1 t ht; have hsub := Icc_subset_timeDom
    ht
  have habs : ∀ᵐ τ ∂(volume.restrict (Ioc 0 t)), Summable fun n : OcOmega ↦ |ocFlux A B (x τ) n.1|
    := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae1, ae_restrict_mem
      (μ := volume) measurableSet_Ioc] with τ hs1 hτ; have hτd := hsub (Ioc_subset_Icc_self hτ);
      have hXτ := hX1 τ hτd; have hx1 : x τ 1 ≤ max M 1 := ((monomer_le_ocMass hXτ).trans (hBdd1 ⟨x
      τ, ⟨τ, hτd, rfl⟩, rfl⟩)).trans (le_max_left _ _); refine Summable.of_nonneg_of_le (fun _ ↦
      abs_nonneg _) (fun n ↦ ?_) (hs1.mul_left (max M 1)); have h1 := mul_nonneg (mul_nonneg (hR n.1
      n.2).1 (hXτ.nonneg le_rfl)) (hXτ.nonneg n.2); have h2 := mul_nonneg (hR n.1 n.2).2 (hXτ.nonneg
      (Nat.le_succ_of_le n.2)); have hab := abs_sub (A n.1 * x τ 1 * x τ n.1) (B (n.1 + 1) * x τ
      (n.1 + 1)); rw [abs_of_nonneg h1, abs_of_nonneg h2] at hab; rw [ocFlux_apply];
      linarith [mul_le_mul_of_nonneg_right hx1 (mul_nonneg (hR n.1 n.2).1 (hXτ.nonneg n.2)),
      le_mul_of_one_le_left h2 (le_max_right M 1)]
  let JR τ := fluxR (twoCompA A) (twoCompB B) (c τ); let JS τ := fluxS (twoCompA A) (twoCompBDot B)
    (c τ)
  have hmon (p₀ : ℕ × ℕ) (hp₀ : p₀.1 + p₀.2 = 1) (J : ℝ → ℕ × ℕ → ℝ) (w : ℝ) (h1p : Nat.choose 1
    p₀.1 = 1) (hw : q ^ p₀.1 * (1 - q) ^ p₀.2 = w) (hJ : ∀ τ p, J τ p = w * binomialLift q (ocFlux A
    B (x τ)) p) : c t p₀ = binomialLift q x0 p₀ - ∫ τ in (0 : ℝ)..t, (JR τ p₀ + JS τ p₀ + ∑' p :
    Omega, J τ p.1) := by
    have hy (y : ℕ → ℝ) : binomialLift q y p₀ = w * y 1 :=
      (by simp [binomialLift_apply, hp₀, h1p, hw]); change binomialLift q (x t) p₀ = _; rw [hy (x
      t), hy x0, hm1, mul_sub, ← intervalIntegral.integral_const_mul]; congr 1; refine
      intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.1, ← ae_restrict_iff'
      measurableSet_Ioc]; filter_upwards [habs] with τ hs; simp only [JR, JS, c, hJ τ, fluxR_lift,
      fluxS_lift, tsum_mul_left, tsum_lift hq hs, hy]; ring
  refine ⟨hmon (1, 0) rfl JR q rfl (by simp) (fun _ _ ↦ fluxR_lift _ _ _ _ _), hmon (0, 1) rfl JS (1
    - q) rfl (by simp) (fun _ _ ↦ fluxS_lift _ _ _ _ _), fun p hp2 ↦ ?_⟩; change binomialLift q (x
    t) p = _; rw [binomialLift_apply, binomialLift_apply, hmge2 (p.1 + p.2) hp2, mul_sub, ←
    intervalIntegral.integral_const_mul]; congr 1; exact intervalIntegral.integral_congr fun τ _ ↦
    (del_flux_lift A B q (x τ) hp2).symm
/-- Global mild equivalence under `binomialLift q` for $q \in (0, 1)$. -/
theorem isGlobalMildSolution_binomialLift_iff {A B : ℕ → ℝ} {q : ℝ} (hq : q ∈ Ioo 0 1) (hRates : ∀ n
  ≥ 1, 0 ≤ A n ∧ 0 ≤ B (n + 1)) {x0 : ℕ → ℝ} {x : ℝ → ℕ → ℝ} : IsGlobalMildSolution (twoCompA A)
  (twoCompA A) (twoCompB B) (twoCompBDot B) (binomialLift q x0) (fun t ↦ binomialLift q (x t)) ↔
  OcIsGlobalMildSolution A B x0 x := ⟨fun hSol ↦
  (by simpa [proj_lift] using ocIsGlobalMildSolution_binomialProj hRates hSol),
  isMildSolution_binomialLift ⟨hq.1.le, hq.2.le⟩ hRates⟩
/-- **One-component mass conservation** on $[0, T)$ under non-negative rates. -/
theorem ocMass_eq_of_ocIsMildSolution {a b : ℕ → ℝ} {T : ℝ≥0∞} {c0 : ℕ → ℝ} {c : ℝ → ℕ → ℝ} (hSol :
  OcIsMildSolution a b T c0 c) (hRates : ∀ n ≥ 1, 0 ≤ a n ∧ 0 ≤ b (n + 1)) {t : ℝ} (ht : t ∈ timeDom
  T) : ocMass (c t) = ocMass c0 := by
  have hq : (1 / 2 : ℝ) ∈ Icc 0 1 := (by constructor <;> norm_num); have hm :=
    typeIMass_eq_of_isMildSolution (isMildSolution_binomialLift hq hRates hSol) (rates2_nn hRates)
    ht; linarith [(masses_binomialLift hq (hSol.2.1 t ht)).1, (masses_binomialLift hq
    hSol.ocInXPlus_init).1]
private lemma equil_twoCompQ_eq (Q1 : ℕ → ℝ) (q z : ℝ) :
    equil (twoCompQ Q1) (q * z) ((1 - q) * z) = binomialLift q (ocEquil Q1 z) := funext fun p ↦ (by
  simp only [equil_apply, twoCompQ_apply, binomialLift_apply, ocEquil_apply, mul_pow, pow_add];
    ring)
/-- Relative entropy contraction under `binomialProj`. -/
theorem ocRelEntropy_binomialProj_le_symm {c : ℕ × ℕ → ℝ} {Q1 : ℕ → ℝ} {q z : ℝ} (hc : InXPlus c)
  (hq : q ∈ Ioo 0 1) (hz : 0 < z) (hQ1 : ∀ n ≥ 1, 0 < Q1 n) : ocRelEntropy (binomialProj c) (ocEquil
  Q1 z) ≤ relEntropy c (equil (twoCompQ Q1) (q * z) ((1 - q) * z)) := by
  rw [equil_twoCompQ_eq]; let E := ocEquil Q1 z; let P := binomialProj c; set d := binomialLift q E;
    set m := min q (1 - q); let F p := d p * psi (c p / d p); have hm0 : 0 < m := lt_min hq.1
    (sub_pos.mpr hq.2); have hq0 := hq.1; have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  have hdp : ∀ p ∈ Omega, 0 < d p := fun p hp ↦ (by
    have := hQ1 _ hp; have := Nat.choose_pos (Nat.le_add_right p.1 p.2); dsimp [d, E,
      binomialLift_apply, ocEquil_apply]; positivity)
  let G (n : OcOmega) := E n.1 * psi (P n.1 / E n.1)
  have hslice (n : OcOmega) : (G n ≤ ∑ p ∈ omegaEq n.1, F p) ∧ (∑ p ∈ omegaEq n.1, F p ≤ G n + (-log
    m) * ((n.1 : ℝ) * P n.1)) := by
    set C := P n.1; set D := E n.1; set U := C / D; have hDe : ∑ p ∈ omegaEq n.1, d p = D :=
      binomialProj_binomialLift q E n.1; have hcn : ∀ p ∈ omegaEq n.1, 0 ≤ c p := fun p hp ↦
      hc.nonneg (omega_of_slice n.2 hp); have hCn : 0 ≤ C := Finset.sum_nonneg hcn; have hDp : 0 < D
      := mul_pos (pow_pos hz _) (hQ1 n.1 n.2)
    have hpt p (hp : p ∈ omegaEq n.1) : (c p * log U - d p * U + d p ≤ F p) ∧ (F p ≤ c p * (log U -
      1) + d p + (-log m * (n.1 : ℝ)) * c p) := by
      have hpeq := mem_omegaEq_iff.mp hp; have hdp' := hdp p (omega_of_slice n.2 hp);
        dsimp only [F]; rw [mul_psi_div_eq (hcn p hp) hdp']
      rcases (hcn p hp).eq_or_lt with hc0 | hcp
      · rw [← hc0]; exact ⟨(by linarith [mul_nonneg hdp'.le (div_nonneg hCn hDp.le)]), (by simp)⟩
      · have hUp : 0 < U := div_pos (hcp.trans_le (Finset.single_le_sum hcn hp)) hDp
        have hdg : m ^ n.1 * D ≤ d p := by
          simp only [d, D, binomialLift_apply, hpeq]; refine mul_le_mul_of_nonneg_right ?_ hDp.le;
            rw [← hpeq, pow_add]; exact (mul_le_mul (pow_le_pow_left₀ hm0.le (min_le_left _ _) _)
            (pow_le_pow_left₀ hm0.le (min_le_right _ _) _) (by positivity) (by positivity)).trans
            (le_mul_of_one_le_right (by positivity)
            (by exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1 p.2)))
        have h2 := mul_psi_div_eq hcp.le (mul_pos hdp' hUp); rw [div_mul_eq_div_div, log_div
          (div_pos hcp hdp').ne' hUp.ne'] at h2; have hl := log_le_log (div_pos hcp hdp')
          (((div_le_div_of_nonneg_left hcp.le (mul_pos (pow_pos hm0 _) hDp) hdg).trans
          (div_le_div_of_nonneg_right (Finset.single_le_sum hcn hp) (by positivity))).trans_eq (show
          (∑ x ∈ omegaEq n.1, c x) / (m ^ n.1 * D) = U / m ^ n.1
          by dsimp [U, C, P, binomialProj]; rw [mul_comm, ← div_div])); rw [log_div hUp.ne' (pow_pos
          hm0 _).ne', log_pow] at hl; exact
          ⟨(by linarith [mul_nonneg (mul_pos hdp' hUp).le (psi_nonneg ((c p / d p) / U))]),
          (by linarith [mul_le_mul_of_nonneg_left hl hcp.le])⟩
    have hs1 := Finset.sum_le_sum fun p hp ↦ (hpt p hp).1; have hs2 := Finset.sum_le_sum fun p hp ↦
      (hpt p hp).2; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ←
      Finset.sum_mul, hDe, show ∑ p ∈ omegaEq n.1, c p = C from rfl, show D * U = C from
      mul_div_cancel₀ C hDp.ne'] at hs1; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ←
      Finset.sum_mul, hDe, ← Finset.mul_sum, show ∑ p ∈ omegaEq n.1, c p = C from rfl, mul_assoc]
      at hs2; have hpsiC := mul_psi_div_eq hCn hDp; dsimp only [G]; exact ⟨(by linarith),
      (by linarith)⟩
  have hFnn : ∀ p ∈ Omega, 0 ≤ F p := fun p hp ↦ mul_nonneg (hdp p hp).le (psi_nonneg _); have hsw
    := summable_slice_iff F hFnn; rw [ocRelEntropy_def, relEntropy_def]
  by_cases hs2 : Summable fun p : Omega ↦ F p.1
  · exact ((Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg (pow_nonneg hz.le _) (hQ1 n.1
      n.2).le) (psi_nonneg _)) (fun n ↦ (hslice n).1) (hsw.mp hs2)).tsum_le_tsum (fun n ↦ (hslice
      n).1) (hsw.mp hs2)).trans_eq (tsum_slice_eq F hs2).symm
  · have hns1 : ¬ Summable G := fun hs1 ↦ (mt hsw.mpr hs2) <| Summable.of_nonneg_of_le (fun n ↦
      Finset.sum_nonneg fun p hp ↦ hFnn p (omega_of_slice n.2 hp)) (fun n ↦ (hslice n).2) (hs1.add
      (((ocInXPlus_binomialProj hc).1.summable).mul_left _)); rw [show (∑' n : OcOmega, E n.1 * psi
      (P n.1 / E n.1)) = ∑' n, G n from rfl, tsum_eq_zero_of_not_summable hns1,
      tsum_eq_zero_of_not_summable hs2]
/-- Exact isometric preservation of relative entropy under `binomialLift q` for $q \in (0, 1)$. -/
theorem relEntropy_binomialLift_eq (x Q1 : ℕ → ℝ) {q z : ℝ} (hq : q ∈ Ioo 0 1) (hz : 0 < z) (hQ1 : ∀
  n ≥ 1, 0 < Q1 n) : relEntropy (binomialLift q x) (equil (twoCompQ Q1) (q * z) ((1 - q) * z)) =
  ocRelEntropy x (ocEquil Q1 z) := by
  rw [equil_twoCompQ_eq]; let L := binomialLift q x; set d := binomialLift q (ocEquil Q1 z); let F p
    := d p * psi (L p / d p); have hq0 := hq.1; have hq1 : 0 < 1 - q := sub_pos.mpr hq.2; have hnn :
    ∀ p ∈ Omega, 0 ≤ F p := fun p hp ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg
    hq0.le _) (pow_nonneg hq1.le _)) (Nat.cast_nonneg _)) (mul_nonneg (pow_nonneg hz.le _) (hQ1 _
    hp).le)) (psi_nonneg _)
  have hts : (∑' p : Omega, F p.1) = ∑' n : OcOmega, ∑ p ∈ omegaEq n.1, F p := by
    by_cases hs : Summable fun p : Omega ↦ F p.1; · exact tsum_slice_eq F hs
    · rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable (mt (summable_slice_iff F
        hnn).mpr hs)]
  rw [relEntropy_def, show (∑' p : Omega, d p.1 * psi (L p.1 / d p.1)) = ∑' p : Omega, F p.1 from
    rfl, hts, ocRelEntropy_def]; refine tsum_congr fun n ↦ ?_
  rw [Finset.sum_congr (g := fun p ↦ d p * psi (x n.1 / ocEquil Q1 z n.1)) rfl fun p hp ↦ (by
    have hpeq := mem_omegaEq_iff.mp hp; have hne := mul_ne_zero (mul_ne_zero (pow_ne_zero p.1
      hq0.ne') (pow_ne_zero p.2 hq1.ne')) (Nat.cast_ne_zero.mpr (Nat.choose_pos
      (by omega : p.1 ≤ n.1)).ne'); dsimp only [F, L, d]; simp only [binomialLift_apply, hpeq,
      mul_div_mul_left _ _ hne]),
    ← Finset.sum_mul, ← binomialProj_apply, binomialProj_binomialLift]

/-! ### Comparison of the Decoupled One-Component Condition vs. Slemrod's Condition -/
/-- Slemrod's monotonicity condition: for every $0 \le z < z_s$, $a_r z \le b_r$ eventually. -/
@[expose]
def HasSlemrodMonoBound (a b : ℕ → ℝ) (zs : ℝ) : Prop := ∀ z : ℝ, 0 ≤ z → z < zs → ∃ R : ℕ, ∀ r ≥ R,
  a r * z ≤ b r
lemma hasSlemrodMonoBound_def {a b zs} : HasSlemrodMonoBound a b zs ↔ ∀ z : ℝ, 0 ≤ z → z < zs → ∃ R
  : ℕ, ∀ r ≥ R, a r * z ≤ b r := Iff.rfl
/-- Decoupled one-component ratio and dyadic-block condition on $(a, Q)$. -/
@[expose]
def HasImprovedOcCond (a Q : ℕ → ℝ) (zs : ℝ) : Prop := Tendsto (fun r : ℕ ↦ Q r / Q (r + 1)) atTop
  (nhds zs) ∧ ∃ c > 0, ∀ k : ℕ, 1 ≤ k → ∀ r r' : ℕ, 1 ≤ r → r < 3 * k → 1 ≤ r' → k ≤ r' + 1 → c * (a
  r' / (r' : ℝ)) ≤ a r / ((r + 1 : ℕ) : ℝ)
lemma hasImprovedOcCond_def {a Q zs} : HasImprovedOcCond a Q zs ↔ Tendsto (fun r : ℕ ↦ Q r / Q (r +
  1)) atTop (nhds zs) ∧ ∃ c > 0, ∀ k : ℕ, 1 ≤ k → ∀ r r' : ℕ, 1 ≤ r → r < 3 * k → 1 ≤ r' → k ≤ r' +
  1 → c * (a r' / (r' : ℝ)) ≤ a r / ((r + 1 : ℕ) : ℝ) := Iff.rfl
/-- Parity-oscillating coagulation rate $a_r = (1 + \mathbf{1}_{r \in 2\mathbb{N}}) r^\alpha$. -/
@[expose]
noncomputable def oscA (α : ℝ) (r : ℕ) : ℝ := (1 + if Even r then (1 : ℝ) else 0) * (r : ℝ) ^ α
lemma oscA_def (α : ℝ) (r : ℕ) : oscA α r = (1 + if Even r then (1 : ℝ) else 0) * (r : ℝ) ^ α := rfl
/-- Normalized Kelvin-type partition function $Q_r = z_s^{1-r} \exp(1 - r^{2/3})$. -/
@[expose]
noncomputable def normKelvinQ (zs : ℝ) (r : ℕ) : ℝ := zs ^ (1 - (r : ℤ)) * exp (1 - (r : ℝ) ^ ((2 :
  ℝ) / 3))
lemma normKelvinQ_def (zs r) : normKelvinQ zs r = zs ^ (1 - (r : ℤ)) * exp (1 - (r : ℝ) ^ ((2 : ℝ) /
  3)) := rfl
/-- Fragmentation rate $b_r$ paired with `oscA α` and `normKelvinQ zs` via detailed balance. -/
@[expose]
noncomputable def oscB (α zs : ℝ) (r : ℕ) : ℝ := if r ≤ 1 then oscA α 1 else oscA α (r - 1) *
  normKelvinQ zs (r - 1) / normKelvinQ zs r
lemma oscB_def (α zs r) : oscB α zs r = if r ≤ 1 then oscA α 1 else oscA α (r - 1) * normKelvinQ zs
  (r - 1) / normKelvinQ zs r := rfl
private lemma oscA_bounds {α : ℝ} {r : ℕ} (hr : 1 ≤ r) : 0 < oscA α r ∧ (r : ℝ) ^ α ≤ oscA α r ∧
  oscA α r ≤ 2 * (r : ℝ) ^ α := by
  have hrp : (0 : ℝ) < (r : ℝ) := (by exact_mod_cast hr); rw [oscA_def]; exact ⟨mul_pos
    (by split_ifs <;> norm_num) (rpow_pos_of_pos hrp _), le_mul_of_one_le_left (rpow_nonneg hrp.le
    _) (by split_ifs <;> norm_num), mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num)
    (rpow_nonneg hrp.le _)⟩
private lemma tendsto_neg_third : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ (-(1 : ℝ) / 3)) atTop (nhds 0) :=
  ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop).congr
  fun _ ↦ (by dsimp; rw [neg_div])
private lemma kelvin_diff {r : ℕ} (hr : 1 ≤ r) : 0 ≤ ((r + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (r : ℝ) ^
  ((2 : ℝ) / 3) ∧ ((r + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (r : ℝ) ^ ((2 : ℝ) / 3) ≤ (r : ℝ) ^ (-(1 : ℝ)
  / 3) := by
  have hrp : (0 : ℝ) < (r : ℝ) := (by exact_mod_cast hr); have hpow (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    (u ^ ((1 : ℝ) / 3)) ^ k = u ^ ((k : ℝ) / 3) :=
    (by rw [← rpow_natCast, ← rpow_mul hu, one_div_mul_eq_div]); set x := ((r + 1 : ℕ) : ℝ) ^ ((1 :
    ℝ) / 3); set y := (r : ℝ) ^ ((1 : ℝ) / 3); have hy0 : 0 < y := rpow_pos_of_pos hrp _; have hyx :
    y ≤ x := rpow_le_rpow hrp.le (by exact_mod_cast Nat.le_succ r) (by norm_num); have hd3 : x ^ 3 -
    y ^ 3 = 1 := (by rw [hpow _ (by positivity) 3, hpow _ hrp.le 3]; norm_num [rpow_one]); rw [show
    ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) / 3 by norm_num, ← hpow _ (by positivity) 2, ← hpow _ hrp.le 2,
    neg_div, rpow_neg hrp.le, inv_eq_one_div]
  exact ⟨sub_nonneg.mpr (sq_le_sq' (by linarith) hyx), (le_div_iff₀ hy0).mpr
    (by nlinarith [sq_nonneg x, show (x ^ 2 - y ^ 2) * y = (x ^ 3 - y ^ 3) - x ^ 2 * (x - y)
      by ring])⟩
private lemma kelvin_ratio {zs : ℝ} (hzs : 0 < zs) (r : ℕ) : normKelvinQ zs r / normKelvinQ zs (r +
  1) = zs * exp (((r + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (r : ℝ) ^ ((2 : ℝ) / 3)) := by
  rw [normKelvinQ_def, normKelvinQ_def, mul_div_mul_comm, ← zpow_sub₀ hzs.ne', ← exp_sub, show (1 -
    (r : ℤ)) - (1 - ((r + 1 : ℕ) : ℤ)) = 1 by push_cast; ring, zpow_one]; congr 2; ring
private lemma tendsto_kelvin_ratio {zs : ℝ} (hzs : 0 < zs) : Tendsto (fun r : ℕ ↦ normKelvinQ zs r /
  normKelvinQ zs (r + 1)) atTop (nhds zs) := by
  have hd := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_neg_third
    (eventually_atTop.mpr ⟨1, fun _ hr ↦ (kelvin_diff hr).1⟩) (eventually_atTop.mpr ⟨1, fun _ hr ↦
    (kelvin_diff hr).2⟩); simpa only [exp_zero, mul_one] using (((continuous_exp.tendsto 0).comp
    hd).const_mul zs).congr fun r ↦ (kelvin_ratio hzs r).symm
/-- Detailed balance holds for `(oscA α, oscB α zs, normKelvinQ zs)`. -/
theorem ocSatisfiesDetailedBalance_osc (α : ℝ) {zs : ℝ} (hzs : 0 < zs) : OcSatisfiesDetailedBalance
  (oscA α) (oscB α zs) (normKelvinQ zs) := ⟨fun _ _ ↦ mul_pos (zpow_pos hzs _) (exp_pos _),
  (by simp [normKelvinQ_def]), fun _ hn ↦
  (by rw [oscB_def, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel])⟩
/-- For $\alpha \in [0, 1]$ and $z_s > 0$, `oscA α` and `oscB α zs` are positive and $O(r)$. -/
theorem osc_rates_pos_and_sublinear {α zs : ℝ} (hα : α ∈ Icc 0 1) (hzs : 0 < zs) : (∀ r ≥ 1, 0 <
  oscA α r ∧ 0 < oscB α zs r) ∧ ∃ C > 0, ∀ r ≥ 1, oscA α r ≤ C * (r : ℝ) ∧ oscB α zs r ≤ C * (r : ℝ)
  := by
  have hQp r : 0 < normKelvinQ zs r := mul_pos (zpow_pos hzs _) (exp_pos _); have hAl r (hr : 1 ≤ r)
    : oscA α r ≤ 2 * (r : ℝ) := ((oscA_bounds hr).2.2).trans (mul_le_mul_of_nonneg_left
    ((rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hα.2).trans_eq (rpow_one _)) zero_le_two);
    let C := max 2 (2 * zs * exp 1)
  have hB r (hr : 1 ≤ r) : 0 < oscB α zs r ∧ oscB α zs r ≤ C * (r : ℝ) := by
    rw [oscB_def]; split_ifs with h1
    · obtain rfl : r = 1 := (by omega); exact ⟨(oscA_bounds le_rfl).1, (hAl 1 le_rfl).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))⟩
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (by omega)⟩; have hm : 1 ≤ m := (by omega); have
        hrat : normKelvinQ zs m / normKelvinQ zs (m + 1) ≤ zs * exp 1 := kelvin_ratio hzs m ▸
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr <| (kelvin_diff hm).2.trans
        ((rpow_le_rpow_of_exponent_le (by exact_mod_cast hm)
        (by norm_num : -(1 : ℝ) / 3 ≤ 0)).trans_eq (rpow_zero _))) hzs.le; rw [Nat.add_sub_cancel];
        refine ⟨div_pos (mul_pos (oscA_bounds hm).1 (hQp _)) (hQp _), ?_⟩; rw [mul_div_assoc]; exact
        ((mul_le_mul (hAl m hm) hrat (div_nonneg (hQp _).le (hQp _).le) (by positivity)).trans_eq
        (by ring : (2 * (m : ℝ)) * (zs * exp 1) = (2 * zs * exp 1) * (m : ℝ))).trans (mul_le_mul
        (le_max_right _ _) (by exact_mod_cast Nat.le_succ m) (Nat.cast_nonneg _) (by positivity))
  exact ⟨fun r hr ↦ ⟨(oscA_bounds hr).1, (hB r hr).1⟩, C, (by positivity), fun r hr ↦ ⟨(hAl r
    hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)), (hB r hr).2⟩⟩
/-- Root asymptotic $\lim_{r \to \infty} Q_r^{1/r} = 1 / z_s$ for `normKelvinQ zs`. -/
theorem tendsto_normKelvinQ_root {zs : ℝ} (hzs : 0 < zs) : Tendsto (fun r : ℕ ↦ (normKelvinQ zs r) ^
  (1 / (r : ℝ))) atTop (nhds (1 / zs)) := by
  have hinv : Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 : Tendsto (fun r : ℕ ↦ zs ^ ((r : ℝ)⁻¹ - 1)) atTop (nhds (1 / zs)) := (by
    simpa [Function.comp_def, rpow_neg_one, one_div] using (continuousAt_const_rpow (b := (-1 : ℝ))
      hzs.ne').tendsto.comp (by simpa using hinv.sub_const (1 : ℝ)))
  have h2 : Tendsto (fun r : ℕ ↦ exp ((r : ℝ)⁻¹ - (r : ℝ) ^ (-(1 : ℝ) / 3))) atTop (nhds 1) := by
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp
      (by simpa using hinv.sub tendsto_neg_third)
  refine (by simpa using h1.mul h2 : Tendsto _ atTop _).congr' (eventually_atTop.mpr ⟨1, fun r hr ↦
    ?_⟩); have hrp : (0 : ℝ) < (r : ℝ) := (by exact_mod_cast hr); dsimp only; rw [normKelvinQ_def,
    mul_rpow (zpow_pos hzs _).le (exp_pos _).le, ← rpow_intCast zs, ← rpow_mul hzs.le,
    rpow_def_of_pos (exp_pos _), log_exp]; symm; congr 1
  · congr 1; push_cast; field_simp [hrp.ne']
  · congr 1; rw [sub_mul, one_mul, one_div, ← rpow_neg_one (r : ℝ), ← rpow_add hrp]; norm_num
/-- For any $Q$ with $Q_r / Q_{r+1} \to z_s$ and $\alpha \in [0, 1]$, `(oscA α, Q)` satisfies
`HasImprovedOcCond`. -/
theorem osc_hasImprovedOcCond_of_tendsto {α zs : ℝ} {Q1 : ℕ → ℝ} (hα : α ∈ Icc 0 1)
    (hQ : Tendsto (fun r : ℕ ↦ Q1 r / Q1 (r + 1)) atTop (nhds zs)) :
    HasImprovedOcCond (oscA α) Q1 zs := by
  refine ⟨hQ, 1 / 24, (by norm_num), fun k hk r r' hr1 hr3k hr'1 hkr' ↦ ?_⟩
  let K := ((3 * k : ℕ) : ℝ) ^ (α - 1)
  have hα1 : α - 1 ≤ 0 := by linarith [hα.2]
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr'p : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'1
  have hp (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) ^ α / (m : ℝ) = (m : ℝ) ^ (α - 1) := by
    rw [rpow_sub (by exact_mod_cast hm), rpow_one]
  have h1 : K ≤ (r : ℝ) ^ (α - 1) := rpow_le_rpow_of_nonpos hrp (by exact_mod_cast hr3k.le) hα1
  have h2 : (r : ℝ) ^ α / (2 * (r : ℝ)) ≤ oscA α r / ((r + 1 : ℕ) : ℝ) :=
    (div_le_div_of_nonneg_left (rpow_nonneg hrp.le _) (by positivity)
      (by exact_mod_cast (by omega : r + 1 ≤ 2 * r))).trans
      (div_le_div_of_nonneg_right (oscA_bounds hr1).2.1 (by positivity))
  rw [show (r : ℝ) ^ α / (2 * (r : ℝ)) = (1 / 2) * ((r : ℝ) ^ α / (r : ℝ)) by ring, hp r hr1] at h2
  have h6p : (1 / 6 : ℝ) ≤ (6 : ℝ) ^ (α - 1) :=
    (by norm_num : (1 / 6 : ℝ) = (6 : ℝ) ^ (-1 : ℝ)) ▸
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.1])
  have hc : (6 * (r' : ℝ)) ^ (α - 1) ≤ K :=
    rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < 3 * k))
      (by exact_mod_cast (by omega : 3 * k ≤ 6 * r')) hα1
  rw [mul_rpow (by norm_num) hr'p.le] at hc
  have hh : oscA α r' / (r' : ℝ) ≤ 2 * (r' : ℝ) ^ (α - 1) :=
    (div_le_div_of_nonneg_right (oscA_bounds hr'1).2.2 hr'p.le).trans_eq
      (by rw [mul_div_assoc, hp r' hr'1])
  linarith [(mul_le_mul_of_nonneg_right h6p (rpow_nonneg hr'p.le _)).trans hc]
/-- `(oscA α, normKelvinQ zs)` satisfies `HasImprovedOcCond` for $\alpha \in [0, 1]$, $z_s > 0$. -/
theorem osc_hasImprovedOcCond {α zs : ℝ} (hα : α ∈ Icc 0 1) (hzs : 0 < zs) :
    HasImprovedOcCond (oscA α) (normKelvinQ zs) zs :=
  osc_hasImprovedOcCond_of_tendsto hα (tendsto_kelvin_ratio hzs)
/-- For any detailed-balance pair `(oscA α, B, Q)` with $Q_r / Q_{r+1} \to z_s > 0$ and
$\alpha \ge 0$, `(oscA α, B)` violates `HasSlemrodMonoBound`. -/
theorem osc_not_hasSlemrodMonoBound_of_tendsto {α zs : ℝ} {B Q1 : ℕ → ℝ} (hα : 0 ≤ α)
    (hzs : 0 < zs) (hDB : OcSatisfiesDetailedBalance (oscA α) B Q1)
    (hQ : Tendsto (fun r : ℕ ↦ Q1 r / Q1 (r + 1)) atTop (nhds zs)) :
    ¬ HasSlemrodMonoBound (oscA α) B zs := by
  intro hS
  obtain ⟨R, hR⟩ := hS ((3 / 4) * zs) (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hQ).2 ((5 / 4) * zs) (by linarith))
  set m := max R N + 1
  let e := 2 * m
  let o := 2 * m - 1
  have hAe : oscA α e = 2 * (e : ℝ) ^ α := by
    rw [oscA_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, (by omega)⟩ h]; ring
  have hAo : oscA α o = (o : ℝ) ^ α := by
    rw [oscA_def, ite_eq_right_iff.mpr fun h ↦ (by dsimp [o] at h; rw [Nat.even_iff] at h; omega)]
    ring
  have hAge : 2 * oscA α o ≤ oscA α e := hAe ▸ hAo ▸ mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le e 1) hα) zero_le_two
  have hBlt : B e < oscA α o * ((5 / 4) * zs) := by
    have hBe : B (o + 1) = oscA α o * Q1 o / Q1 (o + 1) := hDB.2.2 o (by omega)
    rw [show e = o + 1 by omega, hBe, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (hN o (by omega)) (oscA_bounds (by omega)).1
  nlinarith [hR e (by omega), (oscA_bounds (α := α) (r := o) (by omega)).1,
    mul_le_mul_of_nonneg_right hAge (by positivity : 0 ≤ (3 / 4) * zs)]
/-- For $\alpha \ge 0$ and $z_s > 0$, `(oscA α, oscB α zs)` violates `HasSlemrodMonoBound`. -/
theorem osc_not_hasSlemrodMonoBound {α zs : ℝ} (hα : 0 ≤ α) (hzs : 0 < zs) :
    ¬ HasSlemrodMonoBound (oscA α) (oscB α zs) zs :=
  osc_not_hasSlemrodMonoBound_of_tendsto hα hzs (ocSatisfiesDetailedBalance_osc α hzs)
    (tendsto_kelvin_ratio hzs)

end Papers.arxiv_2609_29891
