module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bootstrapping Mutual
   Attestation with Kleene's Second Recursion Theorem", arXiv:2608.20671 (v3),
   https://arxiv.org/abs/2608.20671v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.TuringDegree.Enumeration.AcceptableNumbering
public import Papers.arxiv_2608_20671.Transpiler

/-!
# Reference-Value Bootstrapping, Intrinsic Verifiability, and Deployment Variants

This module formalizes Section 3, Section 5.1, and Section 6 of Takuma Imamura,
*Bootstrapping Mutual Attestation with Kleene's Second Recursion Theorem* (`arXiv:2608.20671v3`):

1. **Source-to-measurement correspondence**: `sourceToMeasurement`,
   `sourceToMeasurement_id`, and `sourceToMeasurement_reproducible` capture $\mu \circ \beta$
   and its specializations to source-code deployments ($\beta = \mathrm{id}$, Section 3.3) and
   reproducible build-artifact deployments (Section 3.4).
2. **Mutual attestation reference-value bootstrapping**:
   `exists_mutual_attestation_fixed_point`, `effective_mutual_attestation_fixed_point`, and
   `two_node_mutual_attestation_sound` solve the simultaneous fixed-point equation
   $\varphi^{(n)}_{e_i} = g_i((\mu_0(\beta_0(e_0)), \dots, \mu_{k-1}(\beta_{k-1}(e_{k-1}))), -)$
   via Smullyan's simultaneous recursion theorem and prove bidirectional appraisal soundness.
3. **Intrinsic verifiability and single-node auditability**:
   `intrinsic_self_deployment_verification` and `intrinsic_single_node_auditability` show that
   every emitted node reconstructs both itself (enabling self-deployment checks against its own
   attestation evidence) and the entire family of peers (enabling internal and external auditing
   from a single node's source).
4. **Offloaded attestable builds and common-image unary reduction**:
`offloaded_ccp_appraisal_sound` proves soundness when peer
   measurements are accompanied by a Confidential Computing Proof (CCP) bound to the reconstructed
   source, and `common_image_unary_fixed_point` reduces shared-image multi-role deployments to
   Kleene's single-node fixed-point equation $\varphi_e = f(\mu(\beta(e)), -)$.

## Main declarations

- `Papers.arxiv_2608_20671.sourceToMeasurement`,
  `Papers.arxiv_2608_20671.sourceToMeasurement_id`,
  `Papers.arxiv_2608_20671.sourceToMeasurement_reproducible`
- `Papers.arxiv_2608_20671.exists_mutual_attestation_fixed_point`,
  `Papers.arxiv_2608_20671.effective_mutual_attestation_fixed_point`,
  `Papers.arxiv_2608_20671.two_node_mutual_attestation_sound`,
  `Papers.arxiv_2608_20671.emitted_two_node_mutual_attestation_sound`
- `Papers.arxiv_2608_20671.intrinsic_self_deployment_verification`,
  `Papers.arxiv_2608_20671.intrinsic_single_node_auditability`
- `Papers.arxiv_2608_20671.offloaded_ccp_appraisal_sound`,
  `Papers.arxiv_2608_20671.offloaded_ccp_rejects_mismatch`
- `Papers.arxiv_2608_20671.common_image_unary_fixed_point`,
  `Papers.arxiv_2608_20671.common_image_role_fixed_point`

## Source correspondence

- `main.tex` (`arXiv:2608.20671v3`):
  - Section 3.2 (lines 341–385), Section 3.3 (lines 458–508), and
    Section 3.4 (lines 509–562): `sourceToMeasurement`, `sourceToMeasurement_id`,
    `sourceToMeasurement_reproducible`.
  - Section 3 (lines 308–325) and Section 3.1 (lines 326–340):
    `exists_mutual_attestation_fixed_point`, `effective_mutual_attestation_fixed_point`,
    `two_node_mutual_attestation_sound`, `emitted_two_node_mutual_attestation_sound`.
  - Section 3.5 (lines 563–582): `intrinsic_self_deployment_verification`,
    `intrinsic_single_node_auditability`.
  - Section 5.1 (lines 690–711): `offloaded_ccp_appraisal_sound`,
    `offloaded_ccp_rejects_mismatch`.
  - Section 6 (`Common-image deployments`, lines 988–1027): `common_image_unary_fixed_point`,
    `common_image_role_fixed_point`.

## Formalization Notes

None.
-/

public section

open PaperLib.Computability

namespace Papers.arxiv_2608_20671

/-! ### Source-to-Measurement Correspondence -/

/-- The source-to-measurement correspondence $\mu \circ \beta : \mathrm{Source} \to
\mathrm{Measurement}$ mapping source code $e$ to the measurement $\mu(\beta(e))$ of its built
artifact $\beta(e)$ (Section 3.2, line 347). -/
def sourceToMeasurement {Source Artifact Measurement : Type*}
    (μ : Artifact → Measurement) (β : Source → Artifact) : Source → Measurement :=
  μ ∘ β

/-- Definitional unfolding of `sourceToMeasurement`. -/
lemma sourceToMeasurement_def {Source Artifact Measurement : Type*}
    (μ : Artifact → Measurement) (β : Source → Artifact) :
    sourceToMeasurement μ β = μ ∘ β := by
  rfl

/-- Evaluation of `sourceToMeasurement`. -/
@[simp, grind =]
theorem sourceToMeasurement_apply {Source Artifact Measurement : Type*}
    (μ : Artifact → Measurement) (β : Source → Artifact) (e : Source) :
    sourceToMeasurement μ β e = μ (β e) := by
  rfl

/-- In a source-code deployment ($\beta = \mathrm{id}$, Section 3.3), the
source-to-reference map reduces directly to the source measurement procedure $\mu$. -/
@[simp]
theorem sourceToMeasurement_id {Source Measurement : Type*} (μ : Source → Measurement) :
    sourceToMeasurement μ id = μ := by
  rfl

/-- In a build-artifact deployment with a reproducible build $\beta$, any
build execution producing $\beta(e)$ yields the deterministic reference value
`sourceToMeasurement μ β e`. -/
theorem sourceToMeasurement_reproducible {Source Artifact Measurement : Type*}
    (μ : Artifact → Measurement) (β : Source → Artifact) {e : Source} {art : Artifact}
    (hrepro : art = β e) :
    μ art = sourceToMeasurement μ β e :=
  congrArg μ hrepro

/-! ### Mutual Attestation Bootstrapping -/

private lemma computable_vector_ofFn_nat {α : Type*} [Primcodable α] :
    ∀ {m : ℕ} {f : Fin m → α → ℕ}, (∀ i, Computable (f i)) →
      Computable fun a ↦ List.Vector.ofFn fun i ↦ f i a
  | 0, _, _ => Computable.const List.Vector.nil
  | _ + 1, _, hf =>
    (Computable.vector_cons.comp (hf 0)
      (computable_vector_ofFn_nat fun i ↦ hf i.succ)).of_eq fun _ ↦ rfl

private lemma computable_pi_fin_nat {α : Type*} [Primcodable α] {m : ℕ} {f : α → Fin m → ℕ}
    (hf : ∀ i : Fin m, Computable fun a ↦ f a i) : Computable f :=
  (Primrec.vector_get'.to_comp.comp (computable_vector_ofFn_nat hf)).of_eq fun a ↦ by
    ext i; simp

private lemma computable_refTuple {k : ℕ} {refVal : Fin k → ℕ → ℕ}
    (href : ∀ j : Fin k, Computable (refVal j)) :
    Computable fun e : Fin k → ℕ ↦ fun j : Fin k ↦ refVal j (e j) :=
  computable_pi_fin_nat fun j ↦
    (href j).comp ((Primrec.fin_app.comp Primrec.id (Primrec.const j)).to_comp)

private lemma computable_fin_append_nat {a b : ℕ} :
    Computable₂ fun (x : Fin a → ℕ) (y : Fin b → ℕ) ↦ Fin.append x y := by
  refine computable_pi_fin_nat fun i ↦ ?_
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · exact ((Primrec.fin_app.comp Primrec.fst (Primrec.const i₁)).of_eq fun p ↦ by
      simp [Fin.append_left]).to_comp
  · exact ((Primrec.fin_app.comp Primrec.snd (Primrec.const i₂)).of_eq fun p ↦ by
      simp [Fin.append_right]).to_comp

/-- **Mutual Attestation Reference-Value Bootstrapping (Existence Form)**
(Section 3, lines 311–322):
under Assumptions (i)–(iii), for any acceptable numbering `φn` of $\mathcal{P}^{(n)}$, any
computable source-to-measurement functions `refVal j = μ_j ∘ β_j : ℕ → ℕ` (`j < k`), and any
computable node attestation behaviors `behavior i : (Fin k → ℕ) → (Fin n → ℕ) →. ℕ`, there exists
a $k$-tuple of programs `e : Fin k → ℕ` such that each node $e_i$ executes `behavior i` with the
exact peer reference values `(refVal 0 (e 0), ..., refVal (k - 1) (e (k - 1)))`. -/
theorem exists_mutual_attestation_fixed_point {n k : ℕ}
    {φn : ℕ → (Fin n → ℕ) →. ℕ} (hφn : IsAcceptableNumbering n φn)
    {refVal : Fin k → ℕ → ℕ} (href : ∀ j : Fin k, Computable (refVal j))
    {behavior : Fin k → (Fin k → ℕ) → (Fin n → ℕ) →. ℕ}
    (hbeh : ∀ i : Fin k, Partrec₂ (behavior i)) :
    ∃ e : Fin k → ℕ, ∀ i : Fin k,
      φn (e i) = behavior i (fun j : Fin k ↦ refVal j (e j)) := by
  let f : Fin k → (Fin k → ℕ) → (Fin n → ℕ) →. ℕ :=
    fun i e x ↦ behavior i (fun j : Fin k ↦ refVal j (e j)) x
  have hf : ∀ i : Fin k, Partrec₂ (f i) := fun i ↦
    (hbeh i).comp ((computable_refTuple href).comp Computable.fst) Computable.snd
  exact hφn.exists_simultaneous_fixed_point hf

/-- **Mutual Attestation Reference-Value Bootstrapping (Effective Construction)**
(Section 3, line 319):
given acceptable numberings `φn` of $\mathcal{P}^{(n)}$ and `φkn` of $\mathcal{P}^{(k+n)}$ and
computable source-to-measurement functions `refVal j : ℕ → ℕ` (`j < k`), there exists a total
computable compiler `compile : (Fin k → ℕ) → (Fin k → ℕ)` turning any tuple of behavior indices
`b : Fin k → ℕ` into a mutually attesting family `e := compile b` solving
`φn (compile b i) x = φkn (b i) (Fin.append (fun j ↦ refVal j (compile b j)) x)`. -/
theorem effective_mutual_attestation_fixed_point {n k : ℕ}
    {φn : ℕ → (Fin n → ℕ) →. ℕ} (hφn : IsAcceptableNumbering n φn)
    {φkn : ℕ → (Fin (k + n) → ℕ) →. ℕ} (hφkn : IsAcceptableNumbering (k + n) φkn)
    {refVal : Fin k → ℕ → ℕ} (href : ∀ j : Fin k, Computable (refVal j)) :
    ∃ compile : (Fin k → ℕ) → (Fin k → ℕ), Computable compile ∧
      ∀ (b : Fin k → ℕ) (i : Fin k) (x : Fin n → ℕ),
        φn (compile b i) x =
          φkn (b i) (Fin.append (fun j : Fin k ↦ refVal j (compile b j)) x) := by
  let ψ : ℕ → (Fin (k + n) → ℕ) →. ℕ := fun code z ↦
    φkn code (Fin.append
      (fun j : Fin k ↦ refVal j (z (Fin.castAdd n j)))
      (fun r : Fin n ↦ z (Fin.natAdd k r)))
  have hmapZ : Computable fun z : Fin (k + n) → ℕ ↦
      Fin.append
        (fun j : Fin k ↦ refVal j (z (Fin.castAdd n j)))
        (fun r : Fin n ↦ z (Fin.natAdd k r)) := by
    have hhead : Computable fun z : Fin (k + n) → ℕ ↦
        fun j : Fin k ↦ refVal j (z (Fin.castAdd n j)) :=
      computable_pi_fin_nat fun j ↦
        (href j).comp ((Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.castAdd n j))).to_comp)
    have htail : Computable fun z : Fin (k + n) → ℕ ↦ fun r : Fin n ↦ z (Fin.natAdd k r) :=
      computable_pi_fin_nat fun r ↦
        (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.natAdd k r))).to_comp
    exact computable_fin_append_nat.comp hhead htail
  have hψ_eval : Partrec₂ ψ :=
    hφkn.isComputableNumbering.partrec₂.comp Computable.fst (hmapZ.comp Computable.snd)
  have hstd := isAcceptableNumbering_stdNumbering ((k + n) + 1)
  obtain ⟨s1, hs1_comp, hs1_eq⟩ := hφkn.exists_smn hstd
  have hg : Partrec fun w : Fin ((k + n) + 1) → ℕ ↦
      ψ (w (Fin.last (k + n))) (fun m : Fin (k + n) ↦ w (Fin.castAdd 1 m)) := by
    have hc : Computable fun w : Fin ((k + n) + 1) → ℕ ↦ w (Fin.last (k + n)) :=
      (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.last (k + n)))).to_comp
    have hz : Computable fun w : Fin ((k + n) + 1) → ℕ ↦
        fun m : Fin (k + n) ↦ w (Fin.castAdd 1 m) :=
      computable_pi_fin_nat fun m ↦
        (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.castAdd 1 m))).to_comp
    exact hψ_eval.comp hc hz
  obtain ⟨jG, hjG⟩ := hstd.isComputableNumbering.exists_index hg
  let wrapOne (code : ℕ) : ℕ := s1 jG fun _ : Fin 1 ↦ code
  have hwrapOne_comp : Computable wrapOne :=
    hs1_comp.comp (Computable.const jG)
      (computable_pi_fin_nat fun _ ↦ Primrec.id.to_comp)
  have hwrapOne_eq : ∀ (code : ℕ) (z : Fin (k + n) → ℕ),
      φkn (wrapOne code) z = ψ code z := by
    intro code z
    have h1 := hs1_eq jG (fun _ : Fin 1 ↦ code) z
    have h2 := congrFun hjG (Fin.append z fun _ : Fin 1 ↦ code)
    have hlast : (Fin.append z fun _ : Fin 1 ↦ code) (Fin.last (k + n)) = code := by
      have hl : Fin.last (k + n) = Fin.natAdd (k + n) (0 : Fin 1) := by ext; simp
      rw [hl, Fin.append_right]
    have hinit : (fun m : Fin (k + n) ↦
        (Fin.append z fun _ : Fin 1 ↦ code) (Fin.castAdd 1 m)) = z := by
      ext m; simp [Fin.append_left]
    rw [h1, h2]
    change ψ ((Fin.append z fun _ : Fin 1 ↦ code) (Fin.last (k + n)))
      (fun m : Fin (k + n) ↦ (Fin.append z fun _ : Fin 1 ↦ code) (Fin.castAdd 1 m)) = ψ code z
    rw [hlast, hinit]
  let wrapTuple (b : Fin k → ℕ) : Fin k → ℕ := fun i ↦ wrapOne (b i)
  have hwrapTuple_comp : Computable wrapTuple :=
    computable_pi_fin_nat fun i ↦
      hwrapOne_comp.comp ((Primrec.fin_app.comp Primrec.id (Primrec.const i)).to_comp)
  obtain ⟨E, hE_comp, hE_eq⟩ := hφn.smullyan_simultaneous_recursion hφkn
  refine ⟨fun b ↦ E (wrapTuple b), hE_comp.comp hwrapTuple_comp, fun b i x ↦ ?_⟩
  rw [hE_eq (wrapTuple b) i x, hwrapOne_eq (b i) (Fin.append (E (wrapTuple b)) x)]
  dsimp only [ψ]
  congr 1
  have h1 : (fun j : Fin k ↦
      refVal j ((Fin.append (E (wrapTuple b)) x) (Fin.castAdd n j))) =
      fun j : Fin k ↦ refVal j (E (wrapTuple b) j) := by
    ext j; simp [Fin.append_left]
  have h2 : (fun r : Fin n ↦ (Fin.append (E (wrapTuple b)) x) (Fin.natAdd k r)) = x := by
    ext r; simp [Fin.append_right]
  rw [h1, h2]

/-- **Two-Node Mutual Appraisal Soundness** (Section 3.1, lines 333–337):
when two nodes $A$ (`0 : Fin 2`) and $B$ (`1 : Fin 2`) derive each other's reference values
$r_B = \mu_B(\beta_B(e_B))$ and $r_A = \mu_A(\beta_A(e_A))$ from their fixed-point solution
`e : Fin 2 → Source` and appraise reported measurements $(m_A, m_B)$ against $(r_A, r_B)$,
mutual acceptance holds if and only if both reported measurements match the true measurements of
the deployed nodes. -/
theorem two_node_mutual_attestation_sound {Source Artifact Measurement : Type*}
    [DecidableEq Measurement]
    (μA μB : Artifact → Measurement) (βA βB : Source → Artifact)
    (e : Fin 2 → Source) (mA mB : Measurement) :
    let rA := sourceToMeasurement μA βA (e 0)
    let rB := sourceToMeasurement μB βB (e 1)
    (decide (mB = rB) && decide (mA = rA)) = true ↔
      mA = μA (βA (e 0)) ∧ mB = μB (βB (e 1)) := by
  simp only [sourceToMeasurement_apply, Bool.and_eq_true, decide_eq_true_eq, and_comm]

/-- **Concrete Transpiled Two-Node Mutual Attestation Soundness**: when two transpiled nodes
`emittedNode τ 0` and `emittedNode τ 1` reconstruct
each other's source via `renderSource`, derive peer reference values via `sourceToMeasurement`, and
appraise reported measurements `(mA, mB)`, mutual acceptance holds if and only if both reported
measurements match the true measurements of `emittedNode τ 0` and `emittedNode τ 1`. -/
theorem emitted_two_node_mutual_attestation_sound {Artifact Measurement : Type*}
    (τ : NodeTemplate (Fin 2))
    (μA μB : Artifact → Measurement) (βA βB : Bytes → Artifact)
    (mA mB : Measurement) :
    ((renderSource (emittedNode τ 0) (τ.nodeId 1)).map (sourceToMeasurement μB βB) = some mB ∧
      (renderSource (emittedNode τ 1) (τ.nodeId 0)).map (sourceToMeasurement μA βA) = some mA) ↔
      mA = μA (βA (emittedNode τ 0)) ∧ mB = μB (βB (emittedNode τ 1)) := by
  simp [sourceToMeasurement_apply, eq_comm, and_comm]

/-! ### Intrinsic Verifiability and Single-Node Auditability -/

/-- **Intrinsic Self-Deployment Check** (Section 3.5, lines 571–574):
given a transpiled node `src_i = emittedNode τ i`, node `i` reconstructs its own source via
`renderSource src_i (τ.nodeId i) = some src_i`, computes `(μ ∘ β)(src_i)`, and verifies that
its own attestation evidence `ev_i` matches `(μ ∘ β)(emittedNode τ i)`. -/
theorem intrinsic_self_deployment_verification {k : ℕ} {Artifact Measurement : Type*}
    (τ : NodeTemplate (Fin k))
    (μ : Artifact → Measurement) (β : Bytes → Artifact)
    (i : Fin k) (ev : Measurement) :
    ((renderSource (emittedNode τ i) (τ.nodeId i)).map (sourceToMeasurement μ β) = some ev) ↔
      ev = μ (β (emittedNode τ i)) := by
  simp [sourceToMeasurement_apply, eq_comm]

/-- **Intrinsic Single-Node Family Reconstruction & Auditability** (Section 3.5,
lines 575–578): any node `i` or external auditor holding a single emitted node
`emittedNode τ i` reconstructs the exact source `emittedNode τ j` and derives the exact reference
measurement `(μ_j ∘ β_j)(emittedNode τ j)` for every node `j : Fin k` in the family without
external input. -/
theorem intrinsic_single_node_auditability {k : ℕ} {Artifact Measurement : Type*}
    (τ : NodeTemplate (Fin k))
    (μ : Fin k → Artifact → Measurement) (β : Fin k → Bytes → Artifact)
    (i j : Fin k) :
    (renderSource (emittedNode τ i) (τ.nodeId j)).map (sourceToMeasurement (μ j) (β j)) =
      some (μ j (β j (emittedNode τ j))) := by
  simp [sourceToMeasurement_apply]

/-! ### Offloaded Builds & Common Image -/

/-- **Offloaded Attestable-Build Appraisal Soundness** (Section 5.1, lines 696–705):
when a node reconstructs peer `j`'s source `emittedNode τ j` from `emittedNode τ i`, verifies a
Confidential Computing Proof `verifyCCP s claimedRef proof` under a sound CCP verifier
(`∀ s r π, verifyCCP s r π → r = sourceToMeasurement μ β s`), and accepts the peer's reported
measurement `reportedMeas` only when `reportedMeas = claimedRef`, acceptance guarantees
`reportedMeas = μ (β (emittedNode τ j))` even when `(claimedRef, proof)` is supplied by an
untrusted registry or deployer. -/
theorem offloaded_ccp_appraisal_sound {k : ℕ} {Artifact Measurement Proof : Type*}
    (τ : NodeTemplate (Fin k)) (i j : Fin k)
    (μ : Artifact → Measurement) (β : Bytes → Artifact)
    (verifyCCP : Bytes → Measurement → Proof → Prop)
    (hsound : ∀ (s : Bytes) (r : Measurement) (π : Proof),
      verifyCCP s r π → r = sourceToMeasurement μ β s)
    {claimedRef reportedMeas : Measurement} {proof : Proof}
    (happraise : ∃ s : Bytes,
      renderSource (emittedNode τ i) (τ.nodeId j) = some s ∧
        verifyCCP s claimedRef proof ∧ reportedMeas = claimedRef) :
    reportedMeas = μ (β (emittedNode τ j)) := by
  rcases happraise with ⟨s, hs, hccp, hmatch⟩
  rw [renderSource_emittedNode] at hs
  injection hs with hs_eq
  subst hs_eq
  rw [hmatch, hsound _ claimedRef proof hccp, sourceToMeasurement_apply]

/-- **Offloaded Attestable-Build Forged/Mismatched Pair Rejection** (Section 5.1,
line 703): under a sound CCP verifier, any `(claimedRef, proof)` pair supplied by an untrusted
third party with `claimedRef ≠ μ (β (emittedNode τ j))` is rejected by node `i`. -/
theorem offloaded_ccp_rejects_mismatch {k : ℕ} {Artifact Measurement Proof : Type*}
    (τ : NodeTemplate (Fin k)) (i j : Fin k)
    (μ : Artifact → Measurement) (β : Bytes → Artifact)
    (verifyCCP : Bytes → Measurement → Proof → Prop)
    (hsound : ∀ (s : Bytes) (r : Measurement) (π : Proof),
      verifyCCP s r π → r = sourceToMeasurement μ β s)
    {claimedRef : Measurement} (hmismatch : claimedRef ≠ μ (β (emittedNode τ j)))
    (proof : Proof) :
    ¬ ∃ s : Bytes,
      renderSource (emittedNode τ i) (τ.nodeId j) = some s ∧ verifyCCP s claimedRef proof := by
  rintro ⟨s, hs, hccp⟩
  rw [renderSource_emittedNode] at hs
  injection hs with hs_eq
  subst hs_eq
  exact hmismatch ((hsound _ claimedRef proof hccp).trans (sourceToMeasurement_apply μ β _))

/-- **Common-Image Unary Fixed-Point Reduction** (Section 6, lines 993–996):
when all nodes execute a single common program $e$ whose behavior depends on the common
measurement `meas e = (μ ∘ β)(e)`, the bootstrapping requirement reduces to the unary equation
$\varphi^{(n)}_e = f(\mu(\beta(e)), -)$, which admits a solution $e \in \mathbb{N}$ by Kleene's
second recursion theorem. -/
theorem common_image_unary_fixed_point {n : ℕ}
    {φn : ℕ → (Fin n → ℕ) →. ℕ} (hφn : IsAcceptableNumbering n φn)
    {meas : ℕ → ℕ} (hmeas : Computable meas)
    {f : ℕ → (Fin n → ℕ) →. ℕ} (hf : Partrec₂ f) :
    ∃ e : ℕ, φn e = f (meas e) :=
  hφn.exists_fixed_point (hf.comp (hmeas.comp Computable.fst) Computable.snd)

/-- **Common-Image Multi-Role Fixed-Point Reduction** (Section 6,
lines 1003–1012): when a single common program $e$ combines all node roles via a role selector
$\rho \in \mathbb{N}$, the equation $\varphi^{(1+n)}_e(\rho, \vec{x}) = f(m(e), \rho, \vec{x})$
with common reference measurement $m(e) = (\mu \circ \beta)(e)$ admits a solution $e \in \mathbb{N}$
by Kleene's second recursion theorem. -/
theorem common_image_role_fixed_point {n : ℕ}
    {φ1n : ℕ → (Fin (1 + n) → ℕ) →. ℕ} (hφ1n : IsAcceptableNumbering (1 + n) φ1n)
    {meas : ℕ → ℕ} (hmeas : Computable meas)
    {f : ℕ → ℕ → (Fin n → ℕ) →. ℕ}
    (hf : Partrec fun q : (ℕ × ℕ) × (Fin n → ℕ) ↦ f q.1.1 q.1.2 q.2) :
    ∃ e : ℕ, ∀ (role : ℕ) (x : Fin n → ℕ),
      φ1n e (Fin.append (fun _ : Fin 1 ↦ role) x) = f (meas e) role x := by
  let g : ℕ → (Fin (1 + n) → ℕ) →. ℕ := fun e z ↦
    f (meas e) (z 0) (fun j : Fin n ↦ z (Fin.natAdd 1 j))
  have hg : Partrec₂ g := by
    have hm : Computable fun p : ℕ × (Fin (1 + n) → ℕ) ↦ meas p.1 :=
      hmeas.comp Computable.fst
    have hrole : Computable fun p : ℕ × (Fin (1 + n) → ℕ) ↦ p.2 0 :=
      (Primrec.fin_app.comp Primrec.snd (Primrec.const 0)).to_comp
    have hx : Computable fun p : ℕ × (Fin (1 + n) → ℕ) ↦
        fun j : Fin n ↦ p.2 (Fin.natAdd 1 j) :=
      computable_pi_fin_nat fun j ↦
        (Primrec.fin_app.comp Primrec.snd (Primrec.const (Fin.natAdd 1 j))).to_comp
    exact hf.comp ((hm.pair hrole).pair hx)
  obtain ⟨e, he⟩ := hφ1n.exists_fixed_point hg
  refine ⟨e, fun role x ↦ ?_⟩
  have h1 := congrFun he (Fin.append (fun _ : Fin 1 ↦ role) x)
  have h0 : (Fin.append (fun _ : Fin 1 ↦ role) x) 0 = role := by
    have hz : (0 : Fin (1 + n)) = Fin.castAdd n (0 : Fin 1) := by ext; simp
    rw [hz, Fin.append_left]
  have htail : (fun j : Fin n ↦ (Fin.append (fun _ : Fin 1 ↦ role) x) (Fin.natAdd 1 j)) = x := by
    ext j; simp [Fin.append_right]
  rw [h1]
  dsimp only [g]
  rw [h0, htail]

end Papers.arxiv_2608_20671
