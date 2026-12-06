module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilya Gorshkov, "On the order of a finite group with trivial centre and bounded conjugacy classes",
arXiv:2609.31387 (arXiv:2609.31387v1), https://arxiv.org/abs/2609.31387. Original paper copyright
(c) 2026 Ilya Gorshkov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Nilpotent.Hypercenter
public import PaperLib.GroupTheory.PGroup.ExtraspecialPlusMinus
public import Papers.arxiv_2609_31387.Preliminaries

/-!
# Order Bounds for Centerless BFC Groups, Hypercentral Quotients, and Extraspecial Witnesses

This module formalizes the main order bound, finiteness corollary, extraspecial $p$-group
sharpness family, hypercentral-quotient bound, and the four-step subgroup-chain proof of
Ilya Gorshkov's preprint *"On the order of a finite group with trivial centre and bounded
conjugacy classes"* (`arXiv:2609.31387v1`, `centerless-bfc-en_1.tex`), strictly inside
`namespace Papers.arxiv_2609_31387`.

For an $n$-BFC group $G$ with trivial center $Z(G) = \bot$ (with no prior finiteness assumption on
$G$), the proof bounds $|[G, G]| \le n^a$ ($a = (3 + 5 \log_2 n) / 2$) via the Neumann–Vaughan-Lee
bound (`neumann_vaughanLee_commutator_bound`), embeds $G / C$ ($C := C_G([G, G])$) into
$\mathrm{Aut}([G, G])$ to show $C$ is nilpotent of class at most $2$ and
$|G : C| < n^{a^2 \log_2 n}$ when $G$ is nontrivial, intersects centralizers of $r$ coset
generators to obtain an abelian subgroup $K \le C$ with $|C : K| \le n^r$, bounds
$|Z(C)| \le n^r$, and intersects centralizers of $s$ generators of $C$ over $K$ to produce
$D \le Z(C)$ with $|K : D| \le n^s$. Multiplying along the subgroup chain
$G \ge C \ge K \ge D \ge \bot$ simultaneously establishes finiteness of $G$ and the upper bound
$|G| \le n^{64 (\log_2 n)^5}$ (strictly $<$ when $G$ is nontrivial).

Note on axiom dependencies: the explicit numerical bounds
`finite_and_natCard_lt_of_center_eq_bot`, `finite_and_natCard_le_of_center_eq_bot`,
`exists_natCard_le_of_center_eq_bot`, `index_hypercenter_lt`,
`index_centralizer_commutator_lt`, and `index_centralizer_commutator_le` inherit
`Group.guralnick_maroti_commutator_bound` via `neumann_vaughanLee_commutator_bound`; every
other declaration in this module (including `finite_of_center_eq_bot`,
`finiteIndex_centralizer_commutator`, nilpotency of $C$, relative steps on $K$, $Z(C)$, and $D$,
extraspecial $p$-group unboundedness, and triviality of $Z(G / Z_\infty(G))$) is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Main proof steps (`sec:main`, Steps 1–4)**:
  - Step 1:
    `Papers.arxiv_2609_31387.isNilpotent_centralizer_commutator`,
    `Papers.arxiv_2609_31387.nilpotencyClass_centralizer_commutator_le_two`,
    `Papers.arxiv_2609_31387.finiteIndex_centralizer_commutator`,
    `Papers.arxiv_2609_31387.index_centralizer_commutator_lt`,
    `Papers.arxiv_2609_31387.index_centralizer_commutator_le`.
  - Step 2:
    `Papers.arxiv_2609_31387.step2_relIndex_and_isMulCommutative`,
    `Papers.arxiv_2609_31387.step2_relIndex_le_rpow`.
  - Step 3:
    `Papers.arxiv_2609_31387.step3_finite_and_natCard_center_centralizer_le`.
  - Step 4:
    `Papers.arxiv_2609_31387.step4_exists_sub_center_and_relIndex`.
- **Main theorem and finiteness corollary (`thm:main`, `cor:finite`)**:
  `Papers.arxiv_2609_31387.finite_and_natCard_lt_of_center_eq_bot`,
  `Papers.arxiv_2609_31387.finite_and_natCard_le_of_center_eq_bot`,
  `Papers.arxiv_2609_31387.finite_of_center_eq_bot`,
  `Papers.arxiv_2609_31387.exists_natCard_le_of_center_eq_bot`.
- **Extraspecial $p$-group sharpness family (`ex:extraspecial-intro`)**:
  `Papers.arxiv_2609_31387.isNBFC_prime_of_isExtraspecialPGroup`,
  `Papers.arxiv_2609_31387.ncard_conjClass_le_prime_of_isExtraspecialPGroup`,
  `Papers.arxiv_2609_31387.index_center_eq_pow_of_isExtraspecialPGroup`,
  `Papers.arxiv_2609_31387.exists_extraspecial_isNBFC_of_prime`,
  `Papers.arxiv_2609_31387.unbounded_natCard_and_index_center_of_isNBFC`,
  `Papers.arxiv_2609_31387.hypercenter_eq_top_of_isExtraspecialPGroup`.
- **Hypercentral quotient corollary (`cor:hyper`)**:
  `Papers.arxiv_2609_31387.center_quotient_hypercenter_eq_bot`,
  `Papers.arxiv_2609_31387.index_hypercenter_lt`.

## Source correspondence

- `centerless-bfc-en_1.tex` (`arXiv:2609.31387v1`):
  - `\label{sec:main}` (Steps 1–4):
    `Papers.arxiv_2609_31387.isNilpotent_centralizer_commutator`,
    `Papers.arxiv_2609_31387.nilpotencyClass_centralizer_commutator_le_two`,
    `Papers.arxiv_2609_31387.finiteIndex_centralizer_commutator`,
    `Papers.arxiv_2609_31387.index_centralizer_commutator_lt`,
    `Papers.arxiv_2609_31387.index_centralizer_commutator_le`,
    `Papers.arxiv_2609_31387.step2_relIndex_and_isMulCommutative`,
    `Papers.arxiv_2609_31387.step2_relIndex_le_rpow`,
    `Papers.arxiv_2609_31387.step3_finite_and_natCard_center_centralizer_le`,
    `Papers.arxiv_2609_31387.step4_exists_sub_center_and_relIndex`.
  - `\label{thm:main}`:
    `Papers.arxiv_2609_31387.finite_and_natCard_lt_of_center_eq_bot`,
    `Papers.arxiv_2609_31387.finite_and_natCard_le_of_center_eq_bot`.
  - `\label{cor:finite}`:
    `Papers.arxiv_2609_31387.finite_of_center_eq_bot`,
    `Papers.arxiv_2609_31387.exists_natCard_le_of_center_eq_bot`.
  - `\label{ex:extraspecial-intro}`:
    `Papers.arxiv_2609_31387.isNBFC_prime_of_isExtraspecialPGroup`,
    `Papers.arxiv_2609_31387.ncard_conjClass_le_prime_of_isExtraspecialPGroup`,
    `Papers.arxiv_2609_31387.index_center_eq_pow_of_isExtraspecialPGroup`,
    `Papers.arxiv_2609_31387.exists_extraspecial_isNBFC_of_prime`,
    `Papers.arxiv_2609_31387.unbounded_natCard_and_index_center_of_isNBFC`,
    `Papers.arxiv_2609_31387.hypercenter_eq_top_of_isExtraspecialPGroup`.
  - `\label{cor:hyper}`:
    `Papers.arxiv_2609_31387.center_quotient_hypercenter_eq_bot`,
    `Papers.arxiv_2609_31387.index_hypercenter_lt`.

## Formalization notes

- Theorem 1 (`finite_and_natCard_le_of_center_eq_bot`) and Step 1
  (`index_centralizer_commutator_le`) are proved unconditionally without assuming `Nontrivial G` or
  prior finiteness of `G`, while the strict-inequality sharpenings
  (`finite_and_natCard_lt_of_center_eq_bot`, `index_centralizer_commutator_lt`) include
  `[Nontrivial G]` and feed into Corollary 4 (`index_hypercenter_lt`).
-/

public section

namespace Papers.arxiv_2609_31387

open scoped commutatorElement

/-! ### 1. Subgroup-Chain Proof Steps -/

section MainProofSteps

private lemma nontrivial_commutator_of_center_eq_bot {G : Type*} [Group G] [Nontrivial G]
    (hz : Subgroup.center G = ⊥) : Nontrivial ↥(_root_.commutator G) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hbot : _root_.commutator G = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : _root_.commutator G) 1)
  have hcomm : IsMulCommutative G := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    rw [← commutatorElement_eq_one_iff_mul_comm, ← Subgroup.mem_bot, ← hbot, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  exact bot_ne_top (hz.symm.trans (Subgroup.center_eq_top_iff.mpr hcomm))

private lemma ker_conjNormal_commutator (G : Type*) [Group G] :
    (MulAut.conjNormal (H := _root_.commutator G)).ker =
      Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G) := by
  ext x
  simp only [MonoidHom.mem_ker, DFunLike.ext_iff, MulAut.conjNormal_apply,
    MulAut.one_apply, Subtype.ext_iff, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  constructor
  · intro h m hm
    have hx := h ⟨m, hm⟩
    calc
      m * x = (x * m * x⁻¹) * x := by rw [hx]
      _ = x * m := by group
  · intro h ⟨m, hm⟩
    have hx := h m hm
    calc
      x * m * x⁻¹ = (m * x) * x⁻¹ := by rw [hx]
      _ = m := by group

private lemma normal_centralizer_commutator (G : Type*) [Group G] :
    (Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)).Normal := by
  rw [← ker_conjNormal_commutator G]
  exact MonoidHom.normal_ker _

private lemma logb_rpow_mul_le_exponent {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx_nonneg : 0 ≤ x) (hm_le : (m : ℝ) ≤ (n : ℝ) ^ x) :
    (m : ℝ) ^ Real.logb 2 (m : ℝ) ≤ (n : ℝ) ^ (x ^ 2 * Real.logb 2 (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm1
  have hlogm_nonneg : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg one_lt_two hm1
  have hlogm_le : Real.logb 2 (m : ℝ) ≤ x * Real.logb 2 (n : ℝ) := by
    calc
      Real.logb 2 (m : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ x) :=
          Real.logb_le_logb_of_le one_lt_two hm_pos hm_le
      _ = x * Real.logb 2 (n : ℝ) := Real.logb_rpow_eq_mul_logb_of_pos hn_pos
  have hnx1 : (1 : ℝ) ≤ (n : ℝ) ^ x := Real.one_le_rpow hn1 hx_nonneg
  calc
    (m : ℝ) ^ Real.logb 2 (m : ℝ)
        ≤ ((n : ℝ) ^ x) ^ Real.logb 2 (m : ℝ) :=
          Real.rpow_le_rpow hm_pos.le hm_le hlogm_nonneg
    _ ≤ ((n : ℝ) ^ x) ^ (x * Real.logb 2 (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hnx1 hlogm_le
    _ = (n : ℝ) ^ (x * (x * Real.logb 2 (n : ℝ))) :=
          (Real.rpow_mul hn_pos.le x (x * Real.logb 2 (n : ℝ))).symm
    _ = (n : ℝ) ^ (x ^ 2 * Real.logb 2 (n : ℝ)) := by ring_nf

/-- For any group $G$, the centralizer $C = C_G([G, G])$ of the derived subgroup has
$[C, C] \le Z(C)$ and is therefore nilpotent. -/
theorem isNilpotent_centralizer_commutator (G : Type*) [Group G] :
    Group.IsNilpotent ↥(Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)) := by
  refine Group.isNilpotent_of_commutator_le_center ?_
  let C : Subgroup G := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
  rw [_root_.commutator_def ↥C, Subgroup.commutator_le]
  intro x _ y _
  rw [Subgroup.mem_center_iff]
  intro z
  apply Subtype.ext
  have hcomm : ⁅(x : G), (y : G)⁆ ∈ _root_.commutator G := by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (x : G)) (Subgroup.mem_top (y : G))
  change (z : G) * ⁅(x : G), (y : G)⁆ = ⁅(x : G), (y : G)⁆ * (z : G)
  exact (Subgroup.mem_centralizer_iff.mp z.2 ⁅(x : G), (y : G)⁆ hcomm).symm

/-- For any group $G$, the centralizer $C = C_G([G, G])$ of the derived subgroup has nilpotency
class at most $2$. -/
theorem nilpotencyClass_centralizer_commutator_le_two (G : Type*) [Group G] :
    Group.nilpotencyClass ↥(Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)) ≤
      2 := by
  refine Group.nilpotencyClass_le_two_of_commutator_le_center ?_
  let C : Subgroup G := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
  rw [_root_.commutator_def ↥C, Subgroup.commutator_le]
  intro x _ y _
  rw [Subgroup.mem_center_iff]
  intro z
  apply Subtype.ext
  have hcomm : ⁅(x : G), (y : G)⁆ ∈ _root_.commutator G := by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (x : G)) (Subgroup.mem_top (y : G))
  change (z : G) * ⁅(x : G), (y : G)⁆ = ⁅(x : G), (y : G)⁆ * (z : G)
  exact (Subgroup.mem_centralizer_iff.mp z.2 ⁅(x : G), (y : G)⁆ hcomm).symm

/-- In an $n$-BFC group $G$, the centralizer $C = C_G([G, G])$ of the derived subgroup has finite
index in $G$. -/
theorem finiteIndex_centralizer_commutator {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n] :
    (Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)).FiniteIndex := by
  have hfin_comm : Finite ↥(_root_.commutator G) := Group.IsNBFC.finite_commutator (n := n)
  let φ : G →* MulAut ↥(_root_.commutator G) := MulAut.conjNormal
  have hfin_aut : Finite (MulAut ↥(_root_.commutator G)) :=
    finite_mulAut ↥(_root_.commutator G)
  have _ : φ.ker.Normal := MonoidHom.normal_ker φ
  have hfin_qker : Finite (G ⧸ φ.ker) :=
    Finite.of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
  have _ : (Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)).Normal :=
    normal_centralizer_commutator G
  let e : G ⧸ Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G) ≃* G ⧸ φ.ker :=
    QuotientGroup.quotientMulEquivOfEq (ker_conjNormal_commutator G).symm
  have _ : Finite (G ⧸ Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)) :=
    Finite.of_equiv (G ⧸ φ.ker) e.symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

/-- In a nontrivial centerless $n$-BFC group $G$, the centralizer $C = C_G([G, G])$ satisfies the
strict index bound $|G : C| < n^{a^2 \log_2 n}$, where $a = (3 + 5 \log_2 n) / 2$. -/
theorem index_centralizer_commutator_lt {G : Type*} [Group G] [Nontrivial G] {n : ℕ}
    [Group.IsNBFC G n] (hz : Subgroup.center G = ⊥) :
    ((Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)).index : ℝ) <
      (n : ℝ) ^ (((3 + 5 * Real.logb 2 (n : ℝ)) / 2) ^ 2 * Real.logb 2 (n : ℝ)) := by
  have hn2 : 2 ≤ n := Group.IsNBFC.two_le_of_center_eq_bot hz
  have hn1 : 1 ≤ n := by omega
  have hnt_comm : Nontrivial ↥(_root_.commutator G) :=
    nontrivial_commutator_of_center_eq_bot hz
  obtain ⟨hfin_comm, hcard_comm⟩ := neumann_vaughanLee_commutator_bound G (n := n)
  let φ : G →* MulAut ↥(_root_.commutator G) := MulAut.conjNormal
  have hfin_aut : Finite (MulAut ↥(_root_.commutator G)) :=
    finite_mulAut ↥(_root_.commutator G)
  have _ : (Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)).Normal :=
    normal_centralizer_commutator G
  let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
  let e : G ⧸ C ≃* G ⧸ φ.ker :=
    QuotientGroup.quotientMulEquivOfEq (ker_conjNormal_commutator G).symm
  have hinj : Function.Injective (fun q : G ⧸ C ↦ QuotientGroup.kerLift φ (e q)) :=
    (QuotientGroup.kerLift_injective φ).comp e.injective
  have hle_aut : C.index ≤ Nat.card (MulAut ↥(_root_.commutator G)) := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_le_card_of_injective _ hinj
  have hlt_aut : (Nat.card (MulAut ↥(_root_.commutator G)) : ℝ) <
      (Nat.card ↥(_root_.commutator G) : ℝ) ^ Real.logb 2 (Nat.card ↥(_root_.commutator G) : ℝ) :=
    natCard_mulAut_lt_rpow_logb ↥(_root_.commutator G)
  have hm1 : 1 ≤ Nat.card ↥(_root_.commutator G) := Nat.succ_le_of_lt Nat.card_pos
  have ha_nonneg : 0 ≤ (3 + 5 * Real.logb 2 (n : ℝ)) / 2 := by
    have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hn1)
    linarith
  calc
    (C.index : ℝ) ≤ (Nat.card (MulAut ↥(_root_.commutator G)) : ℝ) := by exact_mod_cast hle_aut
    _ < (Nat.card ↥(_root_.commutator G) : ℝ) ^
          Real.logb 2 (Nat.card ↥(_root_.commutator G) : ℝ) := hlt_aut
    _ ≤ (n : ℝ) ^ (((3 + 5 * Real.logb 2 (n : ℝ)) / 2) ^ 2 * Real.logb 2 (n : ℝ)) :=
          logb_rpow_mul_le_exponent hn1 hm1 ha_nonneg hcard_comm

/-- In any centerless $n$-BFC group $G$, the centralizer $C = C_G([G, G])$ satisfies
$|G : C| \le n^{a^2 \log_2 n}$, where $a = (3 + 5 \log_2 n) / 2$. -/
theorem index_centralizer_commutator_le {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n]
    (hz : Subgroup.center G = ⊥) :
    ((Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)).index : ℝ) ≤
      (n : ℝ) ^ (((3 + 5 * Real.logb 2 (n : ℝ)) / 2) ^ 2 * Real.logb 2 (n : ℝ)) := by
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · have htop : Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G) = ⊤ :=
      (Subgroup.eq_top_iff' _).mpr fun x ↦ by
        rw [Subsingleton.elim x 1]
        exact Subgroup.one_mem _
    rw [htop, Subgroup.index_top, Nat.cast_one]
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Group.IsNBFC.one_le (G := G)
    have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two hn1_real
    exact Real.one_le_rpow hn1_real (by positivity)
  · exact le_of_lt (index_centralizer_commutator_lt (n := n) hz)

/-- For a centerless $n$-BFC group $G$, if $C = C_G([G, G])$ and $g : \mathrm{Fin}\, r \to G$
satisfies $\langle C, g_1, \dots, g_r \rangle = G$, then $K = \bigcap_{i < r} C_C(g_i)$ has finite
index at most $n^r$ in $C$ and is abelian. -/
theorem step2_relIndex_and_isMulCommutative {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n]
    (hz : Subgroup.center G = ⊥) {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G) ⊔
      Subgroup.closure (Set.range g) = ⊤) :
    let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
    let K := C ⊓ ⨅ i : Fin r, Subgroup.centralizer ({g i} : Set G)
    (K.subgroupOf C).FiniteIndex ∧ K.relIndex C ≤ n ^ r ∧ IsMulCommutative ↥K := by
  let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
  let I := ⨅ i : Fin r, Subgroup.centralizer ({g i} : Set G)
  let K := C ⊓ I
  have hKC_fi : (K.subgroupOf C).FiniteIndex := by
    have hsub : K.subgroupOf C = I.subgroupOf C := by
      dsimp only [K]
      rw [inf_comm, Subgroup.inf_subgroupOf_right]
    rw [hsub]
    exact Subgroup.finiteIndex_iInf_centralizer_range (n := n) C g
  have hKC_le : K.relIndex C ≤ n ^ r := by
    rw [Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_iInf_centralizer_range_le (n := n) C g
  have hK_comm : IsMulCommutative ↥K := by
    refine ⟨⟨fun c d ↦ ?_⟩⟩
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← commutatorElement_eq_one_iff_mul_comm]
    have hcd_comm : ⁅(c : G), (d : G)⁆ ∈ _root_.commutator G := by
      rw [_root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hC_le : C ≤ Subgroup.centralizer ({⁅(c : G), (d : G)⁆} : Set G) := by
      intro x hx
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      exact Subgroup.mem_centralizer_iff.mp hx _ hcd_comm
    have hG_le : Subgroup.closure (Set.range g) ≤
        Subgroup.centralizer ({⁅(c : G), (d : G)⁆} : Set G) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      have hci : Commute (g i) (c : G) :=
        Subgroup.mem_centralizer_iff.mp ((Subgroup.mem_iInf.mp c.2.2) i) (g i) rfl
      have hdi : Commute (g i) (d : G) :=
        Subgroup.mem_centralizer_iff.mp ((Subgroup.mem_iInf.mp d.2.2) i) (g i) rfl
      have hcomm : Commute (g i) ⁅(c : G), (d : G)⁆ := by
        rw [commutatorElement_def]
        exact ((hci.mul_right hdi).mul_right hci.inv_right).mul_right hdi.inv_right
      exact hcomm.eq.symm
    have htop : (⊤ : Subgroup G) ≤ Subgroup.centralizer ({⁅(c : G), (d : G)⁆} : Set G) := by
      rw [← hgen]
      exact sup_le hC_le hG_le
    rw [← Subgroup.mem_bot, ← hz, Subgroup.mem_center_iff]
    intro x
    exact (Subgroup.mem_centralizer_iff.mp (htop (Subgroup.mem_top x)) _ rfl).symm
  exact ⟨hKC_fi, hKC_le, hK_comm⟩

/-- In a centerless $n$-BFC group $G$ with $\langle C, g_1, \dots, g_r \rangle = G$ for
$C = C_G([G, G])$ and $r \le a^2 (\log_2 n)^2$ ($a = (3 + 5 \log_2 n) / 2$), the intersection
$K = \bigcap_{i < r} C_C(g_i)$ satisfies $|C : K| \le n^{a^2 (\log_2 n)^2}$. -/
theorem step2_relIndex_le_rpow {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n]
    (hz : Subgroup.center G = ⊥) {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G) ⊔
      Subgroup.closure (Set.range g) = ⊤)
    (hr : (r : ℝ) ≤ ((3 + 5 * Real.logb 2 (n : ℝ)) / 2) ^ 2 * Real.logb 2 (n : ℝ) ^ 2) :
    let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
    let K := C ⊓ ⨅ i : Fin r, Subgroup.centralizer ({g i} : Set G)
    (K.relIndex C : ℝ) ≤
      (n : ℝ) ^ (((3 + 5 * Real.logb 2 (n : ℝ)) / 2) ^ 2 * Real.logb 2 (n : ℝ) ^ 2) := by
  have hle := (step2_relIndex_and_isMulCommutative (n := n) hz hgen).2.1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Group.IsNBFC.one_le (G := G)
  calc
    ((_ : ℕ) : ℝ) ≤ ((n ^ r : ℕ) : ℝ) := by exact_mod_cast hle
    _ = (n : ℝ) ^ (r : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ (((3 + 5 * Real.logb 2 (n : ℝ)) / 2) ^ 2 * Real.logb 2 (n : ℝ) ^ 2) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hr

/-- In a centerless $n$-BFC group $G$, if $\langle C, g_1, \dots, g_r \rangle = G$ for
$C = C_G([G, G])$, then $Z(C)$ is finite and satisfies $|Z(C)| \le n^r$. -/
theorem step3_finite_and_natCard_center_centralizer_le {G : Type*} [Group G] {n : ℕ}
    [Group.IsNBFC G n] (hz : Subgroup.center G = ⊥) {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G) ⊔
      Subgroup.closure (Set.range g) = ⊤) :
    let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
    Finite ↥(Subgroup.center ↥C) ∧ Nat.card ↥(Subgroup.center ↥C) ≤ n ^ r := by
  let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
  let Z_C : Subgroup G := (Subgroup.center ↥C).map C.subtype
  let I : Subgroup G := ⨅ i : Fin r, Subgroup.centralizer ({g i} : Set G)
  have hbot : I.subgroupOf Z_C = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro ⟨b, ⟨z, hz_cent, rfl⟩⟩ hbI
    rw [Subgroup.mem_subgroupOf] at hbI
    have hC_le : C ≤ Subgroup.centralizer ({(z : G)} : Set G) := by
      intro x hx
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz_cent ⟨x, hx⟩)).symm
    have hG_le : Subgroup.closure (Set.range g) ≤
        Subgroup.centralizer ({(z : G)} : Set G) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      exact (Subgroup.mem_centralizer_iff.mp ((Subgroup.mem_iInf.mp hbI) i) (g i) rfl).symm
    have htop : (⊤ : Subgroup G) ≤ Subgroup.centralizer ({(z : G)} : Set G) := by
      rw [← hgen]
      exact sup_le hC_le hG_le
    have hz1 : (z : G) = 1 := by
      rw [← Subgroup.mem_bot, ← hz, Subgroup.mem_center_iff]
      intro x
      exact (Subgroup.mem_centralizer_iff.mp (htop (Subgroup.mem_top x)) _ rfl).symm
    exact Subtype.ext (show C.subtype z = 1 from hz1)
  have hfi : (I.subgroupOf Z_C).FiniteIndex :=
    Subgroup.finiteIndex_iInf_centralizer_range (n := n) Z_C g
  rw [hbot, Subgroup.finiteIndex_bot_iff] at hfi
  have hcard_le : Nat.card ↥Z_C ≤ n ^ r := by
    rw [← Subgroup.index_bot, ← hbot]
    exact Subgroup.relIndex_iInf_centralizer_range_le (n := n) Z_C g
  have heq_card : Nat.card ↥Z_C = Nat.card ↥(Subgroup.center ↥C) :=
    Nat.card_congr (Subgroup.equivMapOfInjective (Subgroup.center ↥C) C.subtype
      C.subtype_injective).symm.toEquiv
  have hfin_center : Finite ↥(Subgroup.center ↥C) :=
    Finite.of_equiv ↥Z_C (Subgroup.equivMapOfInjective (Subgroup.center ↥C) C.subtype
      C.subtype_injective).symm.toEquiv
  exact ⟨hfin_center, heq_card ▸ hcard_le⟩

/-- In a centerless $n$-BFC group $G$, given $C = C_G([G, G])$, $g : \mathrm{Fin}\, r \to G$ with
$\langle C, g_1, \dots, g_r \rangle = G$, and $K = \bigcap_{i < r} C_C(g_i)$, there exist
$s \in \mathbb{N}$ with $s \le \log_2 |C : K|$ and $c : \mathrm{Fin}\, s \to C$ such that
$D = \bigcap_{j < s} C_K(c_j)$ satisfies $D \le Z(C)$ and $|K : D| \le n^s$. -/
theorem step4_exists_sub_center_and_relIndex {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n]
    (hz : Subgroup.center G = ⊥) {r : ℕ} {g : Fin r → G}
    (hgen : Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G) ⊔
      Subgroup.closure (Set.range g) = ⊤) :
    let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
    let K := C ⊓ ⨅ i : Fin r, Subgroup.centralizer ({g i} : Set G)
    ∃ (s : ℕ) (c : Fin s → ↥C),
      (s : ℝ) ≤ Real.logb 2 (K.relIndex C : ℝ) ∧
      let D := K ⊓ ⨅ j : Fin s, Subgroup.centralizer ({(c j : G)} : Set G)
      D ≤ (Subgroup.center ↥C).map C.subtype ∧
        (D.subgroupOf K).FiniteIndex ∧ D.relIndex K ≤ n ^ s := by
  let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
  let K := C ⊓ ⨅ i : Fin r, Subgroup.centralizer ({g i} : Set G)
  obtain ⟨hKC_fi, -, hK_comm⟩ := step2_relIndex_and_isMulCommutative (n := n) hz hgen
  obtain ⟨s, c, hs_le, hc_sup⟩ :=
    exists_fin_sup_closure_eq_top_and_le_logb_index (K.subgroupOf C)
  refine ⟨s, c, hs_le, ?_, ?_, ?_⟩
  · intro d hd
    have hdK : d ∈ K := hd.1
    have hdC : d ∈ C := hdK.1
    refine ⟨⟨d, hdC⟩, ?_, rfl⟩
    change ⟨d, hdC⟩ ∈ Subgroup.center ↥C
    rw [Subgroup.mem_center_iff]
    intro x
    have hx_sup : x ∈ K.subgroupOf C ⊔ Subgroup.closure (Set.range c) := by
      rw [hc_sup]
      exact Subgroup.mem_top x
    have hle_cent : K.subgroupOf C ⊔ Subgroup.closure (Set.range c) ≤
        Subgroup.centralizer ({⟨d, hdC⟩} : Set ↥C) := by
      refine sup_le ?_ ?_
      · intro y hy
        simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
        rw [Subgroup.mem_subgroupOf] at hy
        apply Subtype.ext
        change d * y.1 = y.1 * d
        exact congrArg Subtype.val (mul_comm' (⟨d, hdK⟩ : ↥K) (⟨y.1, hy⟩ : ↥K))
      · rw [Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
        apply Subtype.ext
        exact (Subgroup.mem_centralizer_iff.mp ((Subgroup.mem_iInf.mp hd.2) j) (c j : G) rfl).symm
    exact Subtype.ext (congrArg Subtype.val
      (Subgroup.mem_centralizer_iff.mp (hle_cent hx_sup) ⟨d, hdC⟩ rfl)).symm
  · rw [inf_comm K _, Subgroup.inf_subgroupOf_right]
    exact Subgroup.finiteIndex_iInf_centralizer_range (n := n) K (fun j ↦ (c j : G))
  · rw [Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_iInf_centralizer_range_le (n := n) K (fun j ↦ (c j : G))

end MainProofSteps

/-! ### 2. Main Order Bound and Finiteness Corollary -/

section MainTheorem

private lemma exponent_poly_le_64_logb_pow_five {lam r s : ℝ} (hlam : 1 ≤ lam)
    (hr : r ≤ ((3 + 5 * lam) / 2) ^ 2 * lam ^ 2)
    (hs : s ≤ ((3 + 5 * lam) / 2) ^ 2 * lam ^ 3) :
    ((3 + 5 * lam) / 2) ^ 2 * lam + 2 * r + s ≤ 64 * lam ^ 5 := by
  set a := (3 + 5 * lam) / 2
  have ha_le : a ≤ 4 * lam := by dsimp [a]; linarith
  have ha_nonneg : 0 ≤ a := by dsimp [a]; linarith
  have h1lam_sq : (1 + lam) ^ 2 ≤ 4 * lam ^ 2 := by nlinarith
  have ha_sq : a ^ 2 ≤ 16 * lam ^ 2 := by nlinarith
  calc
    a ^ 2 * lam + 2 * r + s
        ≤ a ^ 2 * lam + 2 * (a ^ 2 * lam ^ 2) + a ^ 2 * lam ^ 3 := by linarith
    _ = a ^ 2 * lam * (1 + lam) ^ 2 := by ring
    _ ≤ (16 * lam ^ 2) * lam * (4 * lam ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ha_sq (by linarith)) h1lam_sq
            (sq_nonneg _) (by positivity)
    _ = 64 * lam ^ 5 := by ring

/-- Strict order bound for nontrivial centerless $n$-BFC groups: if $G$ is a nontrivial $n$-BFC
group with trivial center $Z(G) = \bot$ (not assumed finite a priori), then $G$ is finite and
$|G| < n^{64 (\log_2 n)^5}$. -/
theorem finite_and_natCard_lt_of_center_eq_bot {G : Type*} [Group G] [Nontrivial G] {n : ℕ}
    [Group.IsNBFC G n] (hz : Subgroup.center G = ⊥) :
    Finite G ∧ (Nat.card G : ℝ) < (n : ℝ) ^ (64 * Real.logb 2 (n : ℝ) ^ 5) := by
  have hn2 : 2 ≤ n := Group.IsNBFC.two_le_of_center_eq_bot hz
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1_real
  have hlam : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_one]
    exact_mod_cast hn2
  let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
  have hC_fi : C.FiniteIndex := finiteIndex_centralizer_commutator (n := n)
  have hC_lt := index_centralizer_commutator_lt (G := G) (n := n) hz
  obtain ⟨r, g, hr_le, hgen⟩ := exists_fin_sup_closure_eq_top_and_le_logb_index C
  let K := C ⊓ ⨅ i : Fin r, Subgroup.centralizer ({g i} : Set G)
  obtain ⟨hKC_fi, hKC_le, -⟩ := step2_relIndex_and_isMulCommutative (n := n) hz hgen
  obtain ⟨hfin_ZC, hZC_le⟩ := step3_finite_and_natCard_center_centralizer_le (n := n) hz hgen
  obtain ⟨s, c, hs_le, hD_le_ZC, hDK_fi, hDK_le⟩ :=
    step4_exists_sub_center_and_relIndex (n := n) hz hgen
  let D := K ⊓ ⨅ j : Fin s, Subgroup.centralizer ({(c j : G)} : Set G)
  have hDK_sub : D ≤ K := inf_le_left
  have hKC_sub : K ≤ C := inf_le_left
  have hK_fi : K.FiniteIndex :=
    ⟨by
      rw [← Subgroup.relIndex_mul_index hKC_sub]
      exact mul_ne_zero hKC_fi.index_ne_zero hC_fi.index_ne_zero⟩
  have hD_fi : D.FiniteIndex :=
    ⟨by
      rw [← Subgroup.relIndex_mul_index hDK_sub]
      exact mul_ne_zero hDK_fi.index_ne_zero hK_fi.index_ne_zero⟩
  have hfin_ZC_map : Finite ↥((Subgroup.center ↥C).map C.subtype) :=
    Finite.of_equiv ↥(Subgroup.center ↥C) (Subgroup.equivMapOfInjective (Subgroup.center ↥C)
      C.subtype C.subtype_injective).toEquiv
  have hfin_D : Finite ↥D :=
    Finite.of_injective (Subgroup.inclusion hD_le_ZC) (Subgroup.inclusion_injective hD_le_ZC)
  have hfin_G : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex D).mpr ⟨hfin_D, hD_fi⟩
  refine ⟨hfin_G, ?_⟩
  have hcard_D_le : Nat.card ↥D ≤ n ^ r := by
    have hle1 : Nat.card ↥D ≤ Nat.card ↥((Subgroup.center ↥C).map C.subtype) :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hD_le_ZC)
        (Subgroup.inclusion_injective hD_le_ZC)
    have heq2 : Nat.card ↥((Subgroup.center ↥C).map C.subtype) = Nat.card ↥(Subgroup.center ↥C) :=
      Nat.card_congr (Subgroup.equivMapOfInjective (Subgroup.center ↥C) C.subtype
        C.subtype_injective).symm.toEquiv
    exact hle1.trans (heq2 ▸ hZC_le)
  have hcard_G_eq : Nat.card G = Nat.card ↥D * D.relIndex K * K.relIndex C * C.index := by
    rw [← Subgroup.card_mul_index D, ← Subgroup.relIndex_mul_index hDK_sub,
      ← Subgroup.relIndex_mul_index hKC_sub]
    ring
  set a := (3 + 5 * Real.logb 2 (n : ℝ)) / 2
  have hr_bound : (r : ℝ) ≤ a ^ 2 * Real.logb 2 (n : ℝ) ^ 2 := by
    calc
      (r : ℝ) ≤ Real.logb 2 (C.index : ℝ) := hr_le
      _ ≤ Real.logb 2 ((n : ℝ) ^ (a ^ 2 * Real.logb 2 (n : ℝ))) :=
            Real.logb_le_logb_of_le one_lt_two
              (by exact_mod_cast Nat.pos_of_ne_zero hC_fi.index_ne_zero) hC_lt.le
      _ = (a ^ 2 * Real.logb 2 (n : ℝ)) * Real.logb 2 (n : ℝ) :=
            Real.logb_rpow_eq_mul_logb_of_pos hn_pos
      _ = a ^ 2 * Real.logb 2 (n : ℝ) ^ 2 := by ring
  have hKC_rpow : (K.relIndex C : ℝ) ≤ (n : ℝ) ^ (a ^ 2 * Real.logb 2 (n : ℝ) ^ 2) :=
    step2_relIndex_le_rpow hz hgen hr_bound
  have hs_bound : (s : ℝ) ≤ a ^ 2 * Real.logb 2 (n : ℝ) ^ 3 := by
    calc
      (s : ℝ) ≤ Real.logb 2 (K.relIndex C : ℝ) := hs_le
      _ ≤ Real.logb 2 ((n : ℝ) ^ (a ^ 2 * Real.logb 2 (n : ℝ) ^ 2)) :=
            Real.logb_le_logb_of_le one_lt_two
              (by exact_mod_cast Nat.pos_of_ne_zero hKC_fi.index_ne_zero) hKC_rpow
      _ = (a ^ 2 * Real.logb 2 (n : ℝ) ^ 2) * Real.logb 2 (n : ℝ) :=
            Real.logb_rpow_eq_mul_logb_of_pos hn_pos
      _ = a ^ 2 * Real.logb 2 (n : ℝ) ^ 3 := by ring
  have hD_pos : (0 : ℝ) < (Nat.card ↥D : ℝ) := by exact_mod_cast (Nat.card_pos (α := ↥D))
  have hDK_pos : (0 : ℝ) < (D.relIndex K : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hDK_fi.index_ne_zero
  have hKC_pos : (0 : ℝ) < (K.relIndex C : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hKC_fi.index_ne_zero
  have hprod_pos : (0 : ℝ) < (Nat.card ↥D : ℝ) * (D.relIndex K : ℝ) * (K.relIndex C : ℝ) :=
    mul_pos (mul_pos hD_pos hDK_pos) hKC_pos
  have hD_rpow : (Nat.card ↥D : ℝ) ≤ (n : ℝ) ^ (r : ℝ) := by
    calc
      (Nat.card ↥D : ℝ) ≤ ((n ^ r : ℕ) : ℝ) := by exact_mod_cast hcard_D_le
      _ = (n : ℝ) ^ (r : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
  have hDK_rpow : (D.relIndex K : ℝ) ≤ (n : ℝ) ^ (s : ℝ) := by
    calc
      (D.relIndex K : ℝ) ≤ ((n ^ s : ℕ) : ℝ) := by exact_mod_cast hDK_le
      _ = (n : ℝ) ^ (s : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
  have hKC_rpow_r : (K.relIndex C : ℝ) ≤ (n : ℝ) ^ (r : ℝ) := by
    calc
      (K.relIndex C : ℝ) ≤ ((n ^ r : ℕ) : ℝ) := by exact_mod_cast hKC_le
      _ = (n : ℝ) ^ (r : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
  have hprod_rpow :
      (Nat.card ↥D : ℝ) * (D.relIndex K : ℝ) * (K.relIndex C : ℝ) ≤
        (n : ℝ) ^ (r : ℝ) * (n : ℝ) ^ (s : ℝ) * (n : ℝ) ^ (r : ℝ) :=
    mul_le_mul (mul_le_mul hD_rpow hDK_rpow hDK_pos.le (Real.rpow_nonneg hn_pos.le _))
      hKC_rpow_r hKC_pos.le
      (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _))
  calc
    (Nat.card G : ℝ)
        = (Nat.card ↥D : ℝ) * (D.relIndex K : ℝ) * (K.relIndex C : ℝ) * (C.index : ℝ) := by
          exact_mod_cast hcard_G_eq
    _ < (Nat.card ↥D : ℝ) * (D.relIndex K : ℝ) * (K.relIndex C : ℝ) *
          (n : ℝ) ^ (a ^ 2 * Real.logb 2 (n : ℝ)) :=
          mul_lt_mul_of_pos_left hC_lt hprod_pos
    _ ≤ (n : ℝ) ^ (r : ℝ) * (n : ℝ) ^ (s : ℝ) * (n : ℝ) ^ (r : ℝ) *
          (n : ℝ) ^ (a ^ 2 * Real.logb 2 (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod_rpow (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (a ^ 2 * Real.logb 2 (n : ℝ) + 2 * (r : ℝ) + (s : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1
          ring
    _ ≤ (n : ℝ) ^ (64 * Real.logb 2 (n : ℝ) ^ 5) :=
          Real.rpow_le_rpow_of_exponent_le hn1_real
            (exponent_poly_le_64_logb_pow_five hlam hr_bound hs_bound)

/-- Main order bound: every $n$-BFC group $G$ with trivial center $Z(G) = \bot$ (with no prior
finiteness assumption) is finite and satisfies $|G| \le n^{64 (\log_2 n)^5}$. -/
theorem finite_and_natCard_le_of_center_eq_bot {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n]
    (hz : Subgroup.center G = ⊥) :
    Finite G ∧ (Nat.card G : ℝ) ≤ (n : ℝ) ^ (64 * Real.logb 2 (n : ℝ) ^ 5) := by
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · refine ⟨Finite.of_subsingleton, ?_⟩
    rw [Nat.card_unique, Nat.cast_one]
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Group.IsNBFC.one_le (G := G)
    have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two hn1_real
    exact Real.one_le_rpow hn1_real (by positivity)
  · obtain ⟨hfin, hlt⟩ := finite_and_natCard_lt_of_center_eq_bot (G := G) (n := n) hz
    exact ⟨hfin, le_of_lt hlt⟩

/-- Finiteness of centerless $n$-BFC groups: every $n$-BFC group with trivial center is finite
(proved under standard Lean axioms via B. H. Neumann's finiteness of $[G, G]$ and Steps 1–4). -/
theorem finite_of_center_eq_bot {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n]
    (hz : Subgroup.center G = ⊥) : Finite G := by
  let C := Subgroup.centralizer ((_root_.commutator G : Subgroup G) : Set G)
  have hC_fi : C.FiniteIndex := finiteIndex_centralizer_commutator (n := n)
  obtain ⟨r, g, -, hgen⟩ := exists_fin_sup_closure_eq_top_and_le_logb_index C
  let K := C ⊓ ⨅ i : Fin r, Subgroup.centralizer ({g i} : Set G)
  obtain ⟨hKC_fi, -, -⟩ := step2_relIndex_and_isMulCommutative (n := n) hz hgen
  obtain ⟨hfin_ZC, -⟩ := step3_finite_and_natCard_center_centralizer_le (n := n) hz hgen
  obtain ⟨s, c, -, hD_le_ZC, hDK_fi, -⟩ :=
    step4_exists_sub_center_and_relIndex (n := n) hz hgen
  let D := K ⊓ ⨅ j : Fin s, Subgroup.centralizer ({(c j : G)} : Set G)
  have hDK_sub : D ≤ K := inf_le_left
  have hKC_sub : K ≤ C := inf_le_left
  have hK_fi : K.FiniteIndex :=
    ⟨by
      rw [← Subgroup.relIndex_mul_index hKC_sub]
      exact mul_ne_zero hKC_fi.index_ne_zero hC_fi.index_ne_zero⟩
  have hD_fi : D.FiniteIndex :=
    ⟨by
      rw [← Subgroup.relIndex_mul_index hDK_sub]
      exact mul_ne_zero hDK_fi.index_ne_zero hK_fi.index_ne_zero⟩
  have hfin_ZC_map : Finite ↥((Subgroup.center ↥C).map C.subtype) :=
    Finite.of_equiv ↥(Subgroup.center ↥C) (Subgroup.equivMapOfInjective (Subgroup.center ↥C)
      C.subtype C.subtype_injective).toEquiv
  have hfin_D : Finite ↥D :=
    Finite.of_injective (Subgroup.inclusion hD_le_ZC) (Subgroup.inclusion_injective hD_le_ZC)
  exact (Subgroup.finite_iff_finite_and_finiteIndex D).mpr ⟨hfin_D, hD_fi⟩

/-- Uniform order bound in terms of $n$: for each $n \in \mathbb{N}$, there exists a natural number
$B$ such that every centerless $n$-BFC group $G$ is finite of order at most $B$. -/
theorem exists_natCard_le_of_center_eq_bot.{u} (n : ℕ) :
    ∃ B : ℕ, ∀ (G : Type u) [Group G] [Group.IsNBFC G n],
      Subgroup.center G = ⊥ → Finite G ∧ Nat.card G ≤ B := by
  refine ⟨Nat.floor ((n : ℝ) ^ (64 * Real.logb 2 (n : ℝ) ^ 5)), fun G _ _ hz ↦ ?_⟩
  obtain ⟨hfin, hle⟩ := finite_and_natCard_le_of_center_eq_bot (G := G) (n := n) hz
  exact ⟨hfin, Nat.le_floor hle⟩

end MainTheorem

/-! ### 3. Extraspecial $p$-Group Sharpness Family -/

section ExtraspecialExample

/-- Every extraspecial $p$-group ($p$ prime, not assumed finite) is a $p$-BFC group. -/
theorem isNBFC_prime_of_isExtraspecialPGroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) : Group.IsNBFC G p := by
  have hfin_center : Finite ↥(Subgroup.center G) := hG.finite_center
  have hcomm_eq : _root_.commutator G = Subgroup.center G := (isExtraspecialPGroup_iff.mp hG).2.2.1
  have hcard_center : Nat.card ↥(Subgroup.center G) = p := (isExtraspecialPGroup_iff.mp hG).2.2.2
  have _ : Finite ↥(_root_.commutator G) := hcomm_eq ▸ hfin_center
  have hcard_comm : Nat.card ↥(_root_.commutator G) = p := hcomm_eq ▸ hcard_center
  rw [← hcard_comm]
  exact Group.isNBFC_card_commutator G

/-- Every conjugacy class in an extraspecial $p$-group ($p$ prime) has cardinality at most $p$. -/
theorem ncard_conjClass_le_prime_of_isExtraspecialPGroup {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hG : IsExtraspecialPGroup p G) (x : G) :
    (ConjClasses.mk x).carrier.ncard ≤ p :=
  @Group.IsNBFC.ncard_conjClass_le G _ p (isNBFC_prime_of_isExtraspecialPGroup hG) x

/-- In an extraspecial $p$-group ($p$ prime) of order $p^{1 + 2k}$, the center has index
$|G : Z(G)| = p^{2k}$. -/
theorem index_center_eq_pow_of_isExtraspecialPGroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {k : ℕ} (hcard : Nat.card G = p ^ (1 + 2 * k)) :
    (Subgroup.center G).index = p ^ (2 * k) := by
  have hp : p.Prime := Fact.out
  have hcard_center : Nat.card ↥(Subgroup.center G) = p := (isExtraspecialPGroup_iff.mp hG).2.2.2
  have hmul : p * (Subgroup.center G).index = p * p ^ (2 * k) := by
    calc
      p * (Subgroup.center G).index
          = Nat.card ↥(Subgroup.center G) * (Subgroup.center G).index := by rw [hcard_center]
      _ = Nat.card G := Subgroup.card_mul_index (Subgroup.center G)
      _ = p ^ (1 + 2 * k) := hcard
      _ = p * p ^ (2 * k) := by rw [pow_add, pow_one]
  exact Nat.mul_left_cancel hp.pos hmul

/-- Realization of extraspecial $p$-BFC groups at every order $p^{1 + 2k}$ ($k \ge 1$): the
canonical extraspecial group `Group.ExtraspecialPlus p (k - 1)` is a finite extraspecial $p$-BFC
group of order $p^{1 + 2k}$ with $|G : Z(G)| = p^{2k}$. -/
theorem exists_extraspecial_isNBFC_of_prime (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    ∃ (G : Type) (instG : Group G),
      Finite G ∧ @IsExtraspecialPGroup p G instG ∧ @Group.IsNBFC G instG p ∧
        Nat.card G = p ^ (1 + 2 * k) ∧ (@Subgroup.center G instG).index = p ^ (2 * k) := by
  refine ⟨Group.ExtraspecialPlus p (k - 1), inferInstance, inferInstance, ?_⟩
  have hesp : IsExtraspecialPGroup p (Group.ExtraspecialPlus p (k - 1)) :=
    Group.ExtraspecialPlus.isExtraspecialPGroup (k - 1)
  have hcard : Nat.card (Group.ExtraspecialPlus p (k - 1)) = p ^ (1 + 2 * k) := by
    rw [Group.ExtraspecialPlus.natCard (k - 1)]
    congr 1
    omega
  exact ⟨hesp, isNBFC_prime_of_isExtraspecialPGroup hesp, hcard,
    index_center_eq_pow_of_isExtraspecialPGroup hesp hcard⟩

/-- Unboundedness of $|G|$ and $|G : Z(G)|$ among finite $p$-BFC groups with nontrivial center:
for any prime $p$ and any $N \in \mathbb{N}$, there exists a finite $p$-BFC group $G$ satisfying
$N < |G|$ and $N < |G : Z(G)|$. -/
theorem unbounded_natCard_and_index_center_of_isNBFC (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ∃ (G : Type) (instG : Group G),
      Finite G ∧ @Group.IsNBFC G instG p ∧
        N < Nat.card G ∧ N < (@Subgroup.center G instG).index := by
  have hp : p.Prime := Fact.out
  obtain ⟨G, instG, hFin, _, hb, hcard, hidx⟩ :=
    exists_extraspecial_isNBFC_of_prime p (k := N + 1) (by omega)
  have hlt_idx : N < (@Subgroup.center G instG).index := by
    rw [hidx]
    calc
      N < 2 * (N + 1) := by omega
      _ < 2 ^ (2 * (N + 1)) := Nat.lt_pow_self one_lt_two
      _ ≤ p ^ (2 * (N + 1)) := Nat.pow_le_pow_left hp.two_le _
  have hlt_card : N < Nat.card G := by
    rw [hcard]
    calc
      N < p ^ (2 * (N + 1)) := hidx ▸ hlt_idx
      _ ≤ p ^ (1 + 2 * (N + 1)) := Nat.pow_le_pow_right hp.pos (by omega)
  exact ⟨G, instG, hFin, hb, hlt_card, hlt_idx⟩

/-- Every extraspecial $p$-group is nilpotent, so its hypercenter equals the whole group and has
index $1$. -/
theorem hypercenter_eq_top_of_isExtraspecialPGroup {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) :
    Subgroup.hypercenter G = ⊤ ∧ (Subgroup.hypercenter G).index = 1 := by
  have hcomm_le : _root_.commutator G ≤ Subgroup.center G :=
    (isExtraspecialPGroup_iff.mp hG).2.2.1.le
  have _ : Group.IsNilpotent G := Group.isNilpotent_of_commutator_le_center hcomm_le
  have htop : Subgroup.hypercenter G = ⊤ := Subgroup.isHypercentral_eq_top_of_isNilpotent
  exact ⟨htop, by rw [htop, Subgroup.index_top]⟩

end ExtraspecialExample

/-! ### 4. Hypercentral Quotient Bound -/

section HypercentralQuotient

private lemma gorshkov_rpow_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a ^ (64 * Real.logb 2 a ^ 5) ≤ b ^ (64 * Real.logb 2 b ^ 5) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hloga : 0 ≤ Real.logb 2 a := Real.logb_nonneg one_lt_two ha
  have hlog_le : Real.logb 2 a ≤ Real.logb 2 b := Real.logb_le_logb_of_le one_lt_two ha0 hab
  have hlogb : 0 ≤ Real.logb 2 b := hloga.trans hlog_le
  have hexp_le : 64 * Real.logb 2 a ^ 5 ≤ 64 * Real.logb 2 b ^ 5 := by gcongr
  exact (Real.rpow_le_rpow_of_exponent_le ha hexp_le).trans
    (Real.rpow_le_rpow ha0.le hab (by positivity))

/-- In any finite group $G$, the quotient $G / Z_\infty(G)$ by the hypercenter has trivial
center. -/
theorem center_quotient_hypercenter_eq_bot (G : Type*) [Group G] [Finite G] :
    Subgroup.center (G ⧸ Subgroup.hypercenter G) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [QuotientGroup.eq_one_iff]
  have hx_succ : x ∈ Subgroup.upperCentralSeries G (Nat.card G + 1) := by
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    rw [← Subgroup.hypercenter_eq_upperCentralSeries_card, ← QuotientGroup.eq_one_iff,
      ← QuotientGroup.mk'_apply (Subgroup.hypercenter G), map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hq (QuotientGroup.mk y)).symm
  exact Subgroup.upperCentralSeries_le_hypercenter (Nat.card G + 1) hx_succ

/-- For any finite $n$-BFC group $G$ with $n \ge 2$, the index of the hypercenter satisfies
$|G : Z_\infty(G)| < n^{64 (\log_2 n)^5}$. -/
theorem index_hypercenter_lt {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : 2 ≤ n) [Group.IsNBFC G n] :
    ((Subgroup.hypercenter G).index : ℝ) < (n : ℝ) ^ (64 * Real.logb 2 (n : ℝ) ^ 5) := by
  rw [Subgroup.index_eq_card]
  let Q := G ⧸ Subgroup.hypercenter G
  have hz : Subgroup.center Q = ⊥ := center_quotient_hypercenter_eq_bot G
  rcases subsingleton_or_nontrivial Q with hsub | hnt
  · rw [Nat.card_unique, Nat.cast_one]
    have hn1_real : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1_real
    have hlam : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_one]
      exact_mod_cast hn
    exact Real.one_lt_rpow hn1_real (by positivity)
  · let nbar : ℕ := Group.bfcNumber Q
    have hnbar_le : nbar ≤ n := Group.bfcNumber_le_iff.mpr inferInstance
    have hnbar_ge2 : 2 ≤ nbar := Group.IsNBFC.two_le_of_center_eq_bot (G := Q) hz
    have hlt_nbar : (Nat.card Q : ℝ) < (nbar : ℝ) ^ (64 * Real.logb 2 (nbar : ℝ) ^ 5) :=
      (finite_and_natCard_lt_of_center_eq_bot (G := Q) (n := nbar) hz).2
    have hnbar1 : (1 : ℝ) ≤ (nbar : ℝ) := by exact_mod_cast (by omega : 1 ≤ nbar)
    exact hlt_nbar.trans_le (gorshkov_rpow_mono hnbar1 (by exact_mod_cast hnbar_le))

end HypercentralQuotient

end Papers.arxiv_2609_31387

end
