module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adarsh Ganeshram, Valentin Duruisseaux, and
Anima Anandkumar, "Self-Similar Singularity of the Euler Equations on R^3",
arXiv:2609.10867 (v2), https://arxiv.org/abs/2609.10867v2. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_10867.LowOrderDamping

/-!
# High-Order Bivariate Leibniz Calculus, Transport Commutators, and Top-Order Linear Split

Iterated bivariate Leibniz differentiation on $\mathbb{R}^2$, the top-order transport and
first-commutator decomposition, meridional fixed-point diagonal retention, and the exact top-order
linearized operator split into transport, retained local couplings, and explicit lower-order or
non-matrix remainders for `arXiv:2609.10867v2`.

## Main declarations

* `topOrderDerivVec`, `bivDeriv_pred_succ_eq_topOrderDerivVec`,
  `bivDeriv_succ_pred_eq_topOrderDerivVec`
* `contDiffAt_bivDeriv`, `bivDeriv_add`, `bivDeriv_sub`, `partialZ_bivDeriv`,
  `bivDeriv_partialRho`, `bivDeriv_partialZ`
* `partialRho_iterate_mul`, `partialZ_iterate_mul`, `bivDeriv_mul`
* `highOrderTransportOp`, `highOrderTransportCommRem`, `highOrderTransportCommRem_deriv_order_le`,
  `highOrderTransportCommRem_eq_zero_of_lt_two`,
  `bivDeriv_transport_eq_highOrderTransportOp_add_rem`
* `highOrderTransportDiag`, `highOrderTransportDiag_eq_of_isMeridionalFixedPoint`
* `highOrderLocalRetained`, `highOrderCoeffCommRem`, `highOrderNonMatrixLinearVec`,
  `highOrderLinearRemainder`, `bivDeriv_linearizedVec_eq_transport_add_local_add_rem`

## Source correspondence

* Source preprint: `arXiv:2609.10867v2` (`main_short_version.tex` Section 3.8;
  `main_supplemental.tex` Sections 4.5–4.7 and Section 12.2).
* `\label{eq:high-linear-top-derivative-array-add}`,
  `\label{eq:numerical-high-order-fixed-point-diagonal}` — `topOrderDerivVec`, `bivDeriv_mul`,
  `highOrderTransportOp`, `highOrderTransportCommRem`, `highOrderTransportCommRem_deriv_order_le`,
  `bivDeriv_transport_eq_highOrderTransportOp_add_rem`, `highOrderTransportDiag`,
  `highOrderTransportDiag_eq_of_isMeridionalFixedPoint`.
* `\label{sssec:complete-high-order-signed-matrix}`, `\label{app:high-order-linear}` —
  `highOrderLocalRetained`, `highOrderCoeffCommRem`, `highOrderNonMatrixLinearVec`,
  `highOrderLinearRemainder`, `bivDeriv_linearizedVec_eq_transport_add_local_add_rem`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_10867

open Filter Matrix MeasureTheory Set TauCeti.PDE
open scoped ContDiff ENNReal Real Topology

/-! ### 1. Iterated bivariate Leibniz calculus and first transport commutators -/

/-- Top-order derivative array $V_{i, q} = \partial_r^q \partial_z^{k - q} v_i$. -/
def topOrderDerivVec (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) (i : Fin 3) (q : Fin (k + 1)) :
    ℝ × ℝ → ℝ :=
  bivDeriv q.val (k - q.val) (v i)
theorem topOrderDerivVec_def (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) (i : Fin 3) (q : Fin (k + 1)) :
    topOrderDerivVec k v i q = bivDeriv q.val (k - q.val) (v i) := by rfl
@[simp, grind =] theorem topOrderDerivVec_apply (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) (i : Fin 3)
    (q : Fin (k + 1)) (p : ℝ × ℝ) :
    topOrderDerivVec k v i q p = bivDeriv q.val (k - q.val) (v i) p := by rfl

/-- Neighboring index shift $V_{i, q - 1} = \partial_r^{q - 1}\partial_z^{k - q + 1} v_i$
for $0 < q$. -/
theorem bivDeriv_pred_succ_eq_topOrderDerivVec (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) (i : Fin 3)
    (q : Fin (k + 1)) (hq : 0 < q.val) :
    bivDeriv (q.val - 1) (k - q.val + 1) (v i) =
      topOrderDerivVec k v i ⟨q.val - 1, by omega⟩ := by
  have := q.isLt; rw [topOrderDerivVec_def]; dsimp only
  rw [show k - q.val + 1 = k - (q.val - 1) by omega]

/-- Neighboring index shift $V_{i, q + 1} = \partial_r^{q + 1}\partial_z^{k - q - 1} v_i$
for $q < k$. -/
theorem bivDeriv_succ_pred_eq_topOrderDerivVec (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) (i : Fin 3)
    (q : Fin (k + 1)) (hq : q.val < k) :
    bivDeriv (q.val + 1) (k - q.val - 1) (v i) =
      topOrderDerivVec k v i ⟨q.val + 1, by omega⟩ := by
  rw [topOrderDerivVec_def]; dsimp only; rw [show k - q.val - 1 = k - (q.val + 1) by omega]

private lemma cd_le {a b : ℕ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ (a : ℕ) f p) (h : b ≤ a) : ContDiffAt ℝ (b : ℕ) f p :=
  hf.of_le (Nat.cast_le.mpr h)
private lemma cd_ev {n : ℕ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ (n : ℕ) f p) : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ (n : ℕ) f x :=
  hf.eventually fun h ↦ ENat.natCast_ne_top n (WithTop.coe_inj.mp h)
private lemma cdR {m : ℕ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f p) : ContDiffAt ℝ (m : ℕ) (partialRho f) p :=
  contDiffAt_partialRho hf (by norm_cast)
private lemma cdZ {m : ℕ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f p) : ContDiffAt ℝ (m : ℕ) (partialZ f) p :=
  contDiffAt_partialZ hf (by norm_cast)

private lemma partialRho_congr_ev {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : f₁ =ᶠ[𝓝 p] f₂) : partialRho f₁ p = partialRho f₂ p :=
  (h.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto).deriv_eq

private lemma partialZ_congr_ev {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : f₁ =ᶠ[𝓝 p] f₂) : partialZ f₁ p = partialZ f₂ p :=
  (h.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto).deriv_eq

private lemma bivDeriv_congr_ev (qr qz : ℕ) :
    ∀ {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}, f₁ =ᶠ[𝓝 p] f₂ →
      bivDeriv qr qz f₁ p = bivDeriv qr qz f₂ p := by
  induction qr with
  | zero => induction qz with
    | zero => exact fun h ↦ h.eq_of_nhds
    | succ _ ih =>
      intro _ _ _ h; rw [bivDeriv_zero_succ, bivDeriv_zero_succ]
      exact partialZ_congr_ev (h.eventually_nhds.mono fun _ hx ↦ ih hx)
  | succ _ ih =>
    intro _ _ _ h; rw [bivDeriv_succ_left, bivDeriv_succ_left]
    exact partialRho_congr_ev (h.eventually_nhds.mono fun _ hx ↦ ih hx)

/-- Pointwise $C^m$ regularity of `bivDeriv qr qz f` from $C^{m + q_r + q_z}$ regularity. -/
theorem contDiffAt_bivDeriv (qr qz : ℕ) :
    ∀ {m : ℕ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ},
      ContDiffAt ℝ (m + qr + qz : ℕ) f p → ContDiffAt ℝ (m : ℕ) (bivDeriv qr qz f) p := by
  induction qr with
  | zero => induction qz with
    | zero => intro _ _ _ hf; simpa [bivDeriv_zero_zero] using hf
    | succ _ ih => intro m _ _ hf; rw [bivDeriv_zero_succ]; exact cdZ (ih (cd_le hf (by omega)))
  | succ _ ih => intro m _ _ hf; rw [bivDeriv_succ_left]; exact cdR (ih (cd_le hf (by omega)))

private lemma partialRho_mul {g h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    partialRho (fun x ↦ g x * h x) p = partialRho g p * h p + g p * partialRho h p := by
  simpa only [partialRho_def, Prod.mk.eta] using
    ((hasDerivAt_partialRho_slice hg).fun_mul (hasDerivAt_partialRho_slice hh)).deriv

private lemma partialZ_mul {g h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    partialZ (fun x ↦ g x * h x) p = partialZ g p * h p + g p * partialZ h p := by
  simpa only [partialZ_def, Prod.mk.eta] using
    ((hasDerivAt_partialZ_slice hg).fun_mul (hasDerivAt_partialZ_slice hh)).deriv

private lemma iter_cmul (D : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (hc : ∀ c f, D (fun x ↦ c * f x) = fun x ↦ c * D f x) (c : ℝ) :
    ∀ n f, D^[n] (fun x ↦ c * f x) = fun x ↦ c * D^[n] f x
  | 0, _ => rfl
  | n + 1, f => by
    rw [Function.iterate_succ_apply', iter_cmul D hc c n f, hc, ← Function.iterate_succ_apply' D]

private lemma bivDeriv_const_mul (qr qz : ℕ) (c : ℝ) (f : ℝ × ℝ → ℝ) :
    bivDeriv qr qz (fun x ↦ c * f x) = fun x ↦ c * bivDeriv qr qz f x := by
  simp only [bivDeriv_def]
  rw [iter_cmul partialZ (fun c _ ↦ funext fun _ ↦ deriv_const_mul_field c) c qz f,
    iter_cmul partialRho (fun c _ ↦ funext fun _ ↦ deriv_const_mul_field c) c qr]

private lemma bivDeriv_neg (qr qz : ℕ) (f : ℝ × ℝ → ℝ) :
    bivDeriv qr qz (fun x ↦ -f x) = fun x ↦ -bivDeriv qr qz f x := by
  simpa [neg_one_mul] using bivDeriv_const_mul qr qz (-1) f

private lemma iter_cd (D : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (hstep : ∀ {m : ℕ} {f p}, ContDiffAt ℝ (m + 1 : ℕ) f p → ContDiffAt ℝ (m : ℕ) (D f) p) :
    ∀ (k : ℕ) {m : ℕ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ},
      ContDiffAt ℝ (m + k : ℕ) f p → ContDiffAt ℝ (m : ℕ) (D^[k] f) p
  | 0, _, _, _, hf => by simpa using hf
  | k + 1, m, f, p, hf => by
    rw [Function.iterate_succ_apply']
    exact hstep (iter_cd D hstep k (m := m + 1) (cd_le hf (by omega)))

private lemma iter_add_general (D : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (hcongr : ∀ {f₁ f₂ p}, f₁ =ᶠ[𝓝 p] f₂ → D f₁ p = D f₂ p)
    (hstep : ∀ {m : ℕ} {f p}, ContDiffAt ℝ (m + 1 : ℕ) f p → ContDiffAt ℝ (m : ℕ) (D f) p)
    (hadd : ∀ {f g p}, ContDiffAt ℝ (1 : ℕ) f p → ContDiffAt ℝ (1 : ℕ) g p →
      D (fun x ↦ f x + g x) p = D f p + D g p) :
    ∀ (q : ℕ) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}, ContDiffAt ℝ (q : ℕ) f p → ContDiffAt ℝ (q : ℕ) g p →
      D^[q] (fun x ↦ f x + g x) p = D^[q] f p + D^[q] g p
  | 0, _, _, _, _, _ => rfl
  | q + 1, f, g, p, hf, hg => by
    have hev : D^[q] (fun x ↦ f x + g x) =ᶠ[𝓝 p] fun x ↦ D^[q] f x + D^[q] g x :=
      ((cd_ev (cd_le hf (by omega))).and (cd_ev (cd_le hg (by omega)))).mono
        fun _ ⟨hx, hy⟩ ↦ iter_add_general D hcongr hstep hadd q hx hy
    rw [Function.iterate_succ_apply', hcongr hev,
      hadd (iter_cd D hstep q (cd_le hf (by omega))) (iter_cd D hstep q (cd_le hg (by omega))),
      ← Function.iterate_succ_apply' D q f, ← Function.iterate_succ_apply' D q g]

private lemma finset_sum_op {ι : Type*} (op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (n : ℕ)
    (h0 : ∀ p, op 0 p = 0)
    (hadd : ∀ {f g p}, ContDiffAt ℝ (n : ℕ) f p → ContDiffAt ℝ (n : ℕ) g p →
      op (fun x ↦ f x + g x) p = op f p + op g p) (s : Finset ι) :
    ∀ {f : ι → ℝ × ℝ → ℝ} {p : ℝ × ℝ}, (∀ a ∈ s, ContDiffAt ℝ (n : ℕ) (f a) p) →
      op (fun x ↦ ∑ a ∈ s, f a x) p = ∑ a ∈ s, op (f a) p := by
  classical induction s using Finset.induction_on with
  | empty => intro _ p _; exact h0 p
  | @insert a s ha ih =>
    intro f p hf
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun _ ↦ Finset.sum_insert ha,
      hadd (hf a (Finset.mem_insert_self a s))
        (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Additivity of `bivDeriv qr qz` on functions that are $C^{q_r + q_z}$ at $p$. -/
theorem bivDeriv_add (qr qz : ℕ) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ (qr + qz : ℕ) f p) (hg : ContDiffAt ℝ (qr + qz : ℕ) g p) :
    bivDeriv qr qz (fun x ↦ f x + g x) p = bivDeriv qr qz f p + bivDeriv qr qz g p := by
  have hev : partialZ^[qz] (fun x ↦ f x + g x) =ᶠ[𝓝 p]
      fun x ↦ partialZ^[qz] f x + partialZ^[qz] g x :=
    ((cd_ev (cd_le hf (by omega : qz ≤ qr + qz))).and
      (cd_ev (cd_le hg (by omega : qz ≤ qr + qz)))).mono fun _ ⟨hx, hy⟩ ↦
      iter_add_general partialZ partialZ_congr_ev cdZ
        (fun h1 h2 ↦ partialZ_add (h1.differentiableAt one_ne_zero)
          (h2.differentiableAt one_ne_zero)) qz hx hy
  change bivDeriv qr 0 (partialZ^[qz] (fun x ↦ f x + g x)) p =
    partialRho^[qr] (partialZ^[qz] f) p + partialRho^[qr] (partialZ^[qz] g) p
  rw [bivDeriv_congr_ev qr 0 hev]
  exact iter_add_general partialRho partialRho_congr_ev cdR
    (fun h1 h2 ↦ partialRho_add (h1.differentiableAt one_ne_zero)
      (h2.differentiableAt one_ne_zero))
    qr (contDiffAt_bivDeriv 0 qz (m := qr) (cd_le hf (by omega)))
    (contDiffAt_bivDeriv 0 qz (m := qr) (cd_le hg (by omega)))

/-- Subtraction linearity of `bivDeriv qr qz` on $C^{q_r + q_z}$ functions at $p$. -/
theorem bivDeriv_sub (qr qz : ℕ) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ (qr + qz : ℕ) f p) (hg : ContDiffAt ℝ (qr + qz : ℕ) g p) :
    bivDeriv qr qz (fun x ↦ f x - g x) p = bivDeriv qr qz f p - bivDeriv qr qz g p := by
  rw [show (fun x ↦ f x - g x) = fun x ↦ f x + -g x from funext fun _ ↦ sub_eq_add_neg _ _,
    bivDeriv_add qr qz hf hg.neg, bivDeriv_neg, sub_eq_add_neg]

/-- Mixed-partial commutation $\partial_z (\partial_r^{q_r} \partial_z^{q_z} f)(p) =
\partial_r^{q_r} \partial_z^{q_z + 1} f(p)$ for $C^{q_r + q_z + 1}$ $f$ at $p$. -/
theorem partialZ_bivDeriv (qr qz : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}, ContDiffAt ℝ (qr + qz + 1 : ℕ) f p →
      partialZ (bivDeriv qr qz f) p = bivDeriv qr (qz + 1) f p := by
  induction qr with
  | zero => intro _ _ _; rw [bivDeriv_zero_succ]
  | succ qr ih =>
    intro f p hf
    have hev : partialZ (bivDeriv qr qz f) =ᶠ[𝓝 p] bivDeriv qr (qz + 1) f :=
      (cd_ev (cd_le hf (by omega : qr + qz + 1 ≤ qr + 1 + qz + 1))).mono fun _ hx ↦ ih hx
    rw [bivDeriv_succ_left,
      ← partialRho_partialZ_comm (contDiffAt_bivDeriv qr qz (m := 2) (cd_le hf (by omega))),
      partialRho_congr_ev hev, ← bivDeriv_succ_left]

private lemma bivDeriv_zero_partialRho :
    ∀ (n : ℕ) {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}, ContDiffAt ℝ (n + 1 : ℕ) f p →
      bivDeriv 0 n (partialRho f) p = bivDeriv 1 n f p
  | 0, _, _, _ => rfl
  | n + 1, f, p, hf => by
    have hev : bivDeriv 0 n (partialRho f) =ᶠ[𝓝 p] bivDeriv 1 n f :=
      (cd_ev (cd_le hf (by omega : n + 1 ≤ n + 1 + 1))).mono
        fun _ hx ↦ bivDeriv_zero_partialRho n hx
    rw [bivDeriv_zero_succ, partialZ_congr_ev hev, partialZ_bivDeriv 1 n (cd_le hf (by omega))]

/-- Commutation $\partial_r^{q_r} \partial_z^{q_z} (\partial_r f)(p) =
\partial_r^{q_r + 1} \partial_z^{q_z} f(p)$ for $C^{q_r + q_z + 1}$ $f$ at $p$. -/
theorem bivDeriv_partialRho (qr qz : ℕ) {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ (qr + qz + 1 : ℕ) f p) :
    bivDeriv qr qz (partialRho f) p = bivDeriv (qr + 1) qz f p := by
  have hev : bivDeriv 0 qz (partialRho f) =ᶠ[𝓝 p] bivDeriv 1 qz f :=
    (cd_ev (cd_le hf (by omega : qz + 1 ≤ qr + qz + 1))).mono
      fun _ hx ↦ bivDeriv_zero_partialRho qz hx
  exact (bivDeriv_congr_ev qr 0 hev).trans (congrFun (by
    simp only [bivDeriv_def, Function.iterate_zero, id_eq, ← Function.iterate_add_apply]) p)

/-- Exact identity $\partial_r^{q_r} \partial_z^{q_z} (\partial_z f) =
\partial_r^{q_r} \partial_z^{q_z + 1} f$. -/
theorem bivDeriv_partialZ (qr qz : ℕ) (f : ℝ × ℝ → ℝ) :
    bivDeriv qr qz (partialZ f) = bivDeriv qr (qz + 1) f := by
  rw [bivDeriv_def, bivDeriv_def, Function.iterate_succ_apply]

private lemma sum_choose_pascal (n : ℕ) (A B : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (A (j + 1) * B (n - j) + A j * B (n + 1 - j))) =
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * (A k * B (n + 1 - k)) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ, Finset.sum_range_succ' _ n,
    Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n,
    add_add_add_comm, ← Finset.sum_add_distrib]
  simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_zero_right,
    Nat.sub_zero]
  have hmid : (∑ x ∈ Finset.range n, ((n.choose x : ℝ) * (A (x + 1) * B (n - x)) +
      (n.choose (x + 1) : ℝ) * (A (x + 1) * B (n + 1 - (x + 1))))) =
      ∑ k ∈ Finset.range n,
        ((n + 1).choose (k + 1) : ℝ) * (A (k + 1) * B (n + 1 - (k + 1))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ' n k, Nat.cast_add]; ring
  linarith

private lemma iterate_mul_general (D : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (hcongr : ∀ {f₁ f₂ p}, f₁ =ᶠ[𝓝 p] f₂ → D f₁ p = D f₂ p)
    (hstep : ∀ {m : ℕ} {f p}, ContDiffAt ℝ (m + 1 : ℕ) f p → ContDiffAt ℝ (m : ℕ) (D f) p)
    (hadd : ∀ {f g p}, ContDiffAt ℝ (1 : ℕ) f p → ContDiffAt ℝ (1 : ℕ) g p →
      D (fun x ↦ f x + g x) p = D f p + D g p)
    (hcmul : ∀ c f, D (fun x ↦ c * f x) = fun x ↦ c * D f x) (hzero : D 0 = 0)
    (hmul : ∀ {g h p}, DifferentiableAt ℝ g p → DifferentiableAt ℝ h p →
      D (fun x ↦ g x * h x) p = D g p * h p + g p * D h p) :
    ∀ (q : ℕ) {g h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}, ContDiffAt ℝ (q : ℕ) g p → ContDiffAt ℝ (q : ℕ) h p →
      D^[q] (fun x ↦ g x * h x) p =
        ∑ a ∈ Finset.range (q + 1), (q.choose a : ℝ) * (D^[a] g p * D^[q - a] h p)
  | 0, _, _, _, _, _ => by simp
  | n + 1, g, h, p, hg, hh => by
    have hev : D^[n] (fun x ↦ g x * h x) =ᶠ[𝓝 p] fun x ↦
        ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (D^[a] g x * D^[n - a] h x) :=
      ((cd_ev (cd_le hg (Nat.le_succ n))).and (cd_ev (cd_le hh (Nat.le_succ n)))).mono
        fun _ ⟨hxg, hxh⟩ ↦ iterate_mul_general D hcongr hstep hadd hcmul hzero hmul n hxg hxh
    have hcd : ∀ a ∈ Finset.range (n + 1), ContDiffAt ℝ (1 : ℕ)
        (fun x ↦ (n.choose a : ℝ) * (D^[a] g x * D^[n - a] h x)) p := fun a ha ↦ by
      rw [Finset.mem_range] at ha
      exact contDiffAt_const.mul ((iter_cd D hstep a (cd_le hg (by omega))).mul
        (iter_cd D hstep (n - a) (cd_le hh (by omega))))
    rw [Function.iterate_succ_apply', hcongr hev,
      finset_sum_op D 1 (fun p ↦ congrFun hzero p) hadd (Finset.range (n + 1)) hcd,
      ← sum_choose_pascal n (fun a ↦ D^[a] g p) (fun b ↦ D^[b] h p)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha; rw [congrFun (hcmul _ _) p,
      hmul ((iter_cd D hstep a (cd_le hg (by omega))).differentiableAt one_ne_zero)
        ((iter_cd D hstep (n - a) (cd_le hh (by omega))).differentiableAt one_ne_zero),
      ← Function.iterate_succ_apply' D a g, ← Function.iterate_succ_apply' D (n - a) h]
    simp only [Nat.succ_eq_add_one, show n - a + 1 = n + 1 - a by omega]

/-- **Iterated 1D radial Leibniz rule**: $\partial_r^{q_r}(g h)(p) =
\sum_{a=0}^{q_r} \binom{q_r}{a} (\partial_r^a g)(p)(\partial_r^{q_r - a} h)(p)$. -/
theorem partialRho_iterate_mul (qr : ℕ) {g h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ (qr : ℕ) g p) (hh : ContDiffAt ℝ (qr : ℕ) h p) :
    partialRho^[qr] (fun x ↦ g x * h x) p =
      ∑ a ∈ Finset.range (qr + 1),
        (qr.choose a : ℝ) * (partialRho^[a] g p * partialRho^[qr - a] h p) :=
  iterate_mul_general partialRho partialRho_congr_ev cdR
    (fun hf hg ↦ partialRho_add (hf.differentiableAt one_ne_zero)
      (hg.differentiableAt one_ne_zero))
    (bivDeriv_const_mul 1 0) (funext fun _ ↦ by simp [partialRho_def]) partialRho_mul qr hg hh

/-- **Iterated 1D axial Leibniz rule**: $\partial_z^{q_z}(g h)(p) =
\sum_{b=0}^{q_z} \binom{q_z}{b} (\partial_z^b g)(p)(\partial_z^{q_z - b} h)(p)$. -/
theorem partialZ_iterate_mul (qz : ℕ) {g h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ (qz : ℕ) g p) (hh : ContDiffAt ℝ (qz : ℕ) h p) :
    partialZ^[qz] (fun x ↦ g x * h x) p =
      ∑ b ∈ Finset.range (qz + 1),
        (qz.choose b : ℝ) * (partialZ^[b] g p * partialZ^[qz - b] h p) :=
  iterate_mul_general partialZ partialZ_congr_ev cdZ
    (fun hf hg ↦ partialZ_add (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero))
    (bivDeriv_const_mul 0 1) (funext fun _ ↦ by simp [partialZ_def]) partialZ_mul qz hg hh

/-- **Iterated 2D bivariate Leibniz rule**: $\partial_r^{q_r}\partial_z^{q_z}(g h)(p) =
\sum_{a=0}^{q_r} \sum_{b=0}^{q_z} \binom{q_r}{a} \binom{q_z}{b}
(\partial_r^a \partial_z^b g)(p)(\partial_r^{q_r - a} \partial_z^{q_z - b} h)(p)$. -/
theorem bivDeriv_mul (qr qz : ℕ) {g h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ (qr + qz : ℕ) g p) (hh : ContDiffAt ℝ (qr + qz : ℕ) h p) :
    bivDeriv qr qz (fun x ↦ g x * h x) p =
      ∑ a ∈ Finset.range (qr + 1), ∑ b ∈ Finset.range (qz + 1),
        (qr.choose a : ℝ) * (qz.choose b : ℝ) *
          (bivDeriv a b g p * bivDeriv (qr - a) (qz - b) h p) := by
  have hev : partialZ^[qz] (fun x ↦ g x * h x) =ᶠ[𝓝 p]
      fun x ↦ ∑ b ∈ Finset.range (qz + 1),
        (qz.choose b : ℝ) * (partialZ^[b] g x * partialZ^[qz - b] h x) :=
    ((cd_ev (cd_le hg (by omega))).and (cd_ev (cd_le hh (by omega)))).mono
      fun _ ⟨hxg, hxh⟩ ↦ partialZ_iterate_mul qz hxg hxh
  have hcd_b {b : ℕ} (hb : b ≤ qz) := contDiffAt_bivDeriv 0 b (m := qr) (cd_le hg (by omega))
  have hcd_qb {b : ℕ} (hb : b ≤ qz) :=
    contDiffAt_bivDeriv 0 (qz - b) (m := qr) (cd_le hh (by omega))
  change bivDeriv qr 0 (partialZ^[qz] (fun x ↦ g x * h x)) p = _
  rw [bivDeriv_congr_ev qr 0 hev,
    finset_sum_op (bivDeriv qr 0) qr
      (fun p ↦ by
        rw [show (0 : ℝ × ℝ → ℝ) = fun _ ↦ (0 : ℝ) * 0 from funext fun _ ↦ (zero_mul 0).symm,
          bivDeriv_const_mul]; simp)
      (bivDeriv_add qr 0) (Finset.range (qz + 1)) fun b hb ↦ by
        rw [Finset.mem_range] at hb
        exact contDiffAt_const.mul ((hcd_b (by omega)).mul (hcd_qb (by omega))),
    ← Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.mem_range] at hb; rw [bivDeriv_const_mul]
  change (qz.choose b : ℝ) *
    partialRho^[qr] (fun x ↦ bivDeriv 0 b g x * bivDeriv 0 (qz - b) h x) p = _
  rw [partialRho_iterate_mul qr (hcd_b (by omega)) (hcd_qb (by omega)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (qz.choose b : ℝ) *
    ((qr.choose a : ℝ) * (bivDeriv a b g p * bivDeriv (qr - a) (qz - b) h p)) = _; ring

/-- Complete top-order transport and first-commutator operator acting on scalar $f$ at index
$q \in \{0, \ldots, k\}$. -/
def highOrderTransportOp (G_r G_z : ℝ × ℝ → ℝ) (k : ℕ) (q : Fin (k + 1))
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -G_r p * partialRho (bivDeriv q.val (k - q.val) f) p -
    G_z p * partialZ (bivDeriv q.val (k - q.val) f) p -
    ((q.val : ℝ) * partialRho G_r p + ((k - q.val : ℕ) : ℝ) * partialZ G_z p) *
      bivDeriv q.val (k - q.val) f p -
    (q.val : ℝ) * partialRho G_z p * bivDeriv (q.val - 1) (k - q.val + 1) f p -
    ((k - q.val : ℕ) : ℝ) * partialZ G_r p * bivDeriv (q.val + 1) (k - q.val - 1) f p

theorem highOrderTransportOp_def (G_r G_z : ℝ × ℝ → ℝ) (k : ℕ) (q : Fin (k + 1))
    (f : ℝ × ℝ → ℝ) :
    highOrderTransportOp G_r G_z k q f = fun p ↦
      -G_r p * partialRho (bivDeriv q.val (k - q.val) f) p -
        G_z p * partialZ (bivDeriv q.val (k - q.val) f) p -
        ((q.val : ℝ) * partialRho G_r p + ((k - q.val : ℕ) : ℝ) * partialZ G_z p) *
          bivDeriv q.val (k - q.val) f p -
        (q.val : ℝ) * partialRho G_z p * bivDeriv (q.val - 1) (k - q.val + 1) f p -
        ((k - q.val : ℕ) : ℝ) * partialZ G_r p *
          bivDeriv (q.val + 1) (k - q.val - 1) f p := by rfl
@[simp, grind =] theorem highOrderTransportOp_apply (G_r G_z : ℝ × ℝ → ℝ) (k : ℕ)
    (q : Fin (k + 1)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    highOrderTransportOp G_r G_z k q f p =
      -G_r p * partialRho (bivDeriv q.val (k - q.val) f) p -
        G_z p * partialZ (bivDeriv q.val (k - q.val) f) p -
        ((q.val : ℝ) * partialRho G_r p + ((k - q.val : ℕ) : ℝ) * partialZ G_z p) *
          bivDeriv q.val (k - q.val) f p -
        (q.val : ℝ) * partialRho G_z p * bivDeriv (q.val - 1) (k - q.val + 1) f p -
        ((k - q.val : ℕ) : ℝ) * partialZ G_r p *
          bivDeriv (q.val + 1) (k - q.val - 1) f p := by rfl

/-- Higher-commutator transport remainder ($a + b \ge 2$). -/
def highOrderTransportCommRem (G_r G_z : ℝ × ℝ → ℝ) (k : ℕ) (q : Fin (k + 1))
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ ab ∈ (Finset.range (q.val + 1) ×ˢ Finset.range (k - q.val + 1)).filter
      (fun ab ↦ 2 ≤ ab.1 + ab.2),
    -(q.val.choose ab.1 : ℝ) * ((k - q.val).choose ab.2 : ℝ) *
      (bivDeriv ab.1 ab.2 G_r p * bivDeriv (q.val - ab.1 + 1) (k - q.val - ab.2) f p +
        bivDeriv ab.1 ab.2 G_z p * bivDeriv (q.val - ab.1) (k - q.val - ab.2 + 1) f p)

theorem highOrderTransportCommRem_def (G_r G_z : ℝ × ℝ → ℝ) (k : ℕ) (q : Fin (k + 1))
    (f : ℝ × ℝ → ℝ) :
    highOrderTransportCommRem G_r G_z k q f = fun p ↦
      ∑ ab ∈ (Finset.range (q.val + 1) ×ˢ Finset.range (k - q.val + 1)).filter
          (fun ab ↦ 2 ≤ ab.1 + ab.2),
        -(q.val.choose ab.1 : ℝ) * ((k - q.val).choose ab.2 : ℝ) *
          (bivDeriv ab.1 ab.2 G_r p * bivDeriv (q.val - ab.1 + 1) (k - q.val - ab.2) f p +
            bivDeriv ab.1 ab.2 G_z p *
              bivDeriv (q.val - ab.1) (k - q.val - ab.2 + 1) f p) := by rfl
@[simp, grind =] theorem highOrderTransportCommRem_apply (G_r G_z : ℝ × ℝ → ℝ) (k : ℕ)
    (q : Fin (k + 1)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    highOrderTransportCommRem G_r G_z k q f p =
      ∑ ab ∈ (Finset.range (q.val + 1) ×ˢ Finset.range (k - q.val + 1)).filter
          (fun ab ↦ 2 ≤ ab.1 + ab.2),
        -(q.val.choose ab.1 : ℝ) * ((k - q.val).choose ab.2 : ℝ) *
          (bivDeriv ab.1 ab.2 G_r p * bivDeriv (q.val - ab.1 + 1) (k - q.val - ab.2) f p +
            bivDeriv ab.1 ab.2 G_z p *
              bivDeriv (q.val - ab.1) (k - q.val - ab.2 + 1) f p) := by rfl

/-- Derivative-order bound for `highOrderTransportCommRem`: each $f$-factor has order
$k + 1 - (a + b) \le k - 1$. -/
theorem highOrderTransportCommRem_deriv_order_le {k : ℕ} {q : Fin (k + 1)} {ab : ℕ × ℕ}
    (hab : ab ∈ (Finset.range (q.val + 1) ×ˢ Finset.range (k - q.val + 1)).filter
      (fun ab ↦ 2 ≤ ab.1 + ab.2)) :
    (q.val - ab.1 + 1) + (k - q.val - ab.2) = k + 1 - (ab.1 + ab.2) ∧
      (q.val - ab.1) + (k - q.val - ab.2 + 1) = k + 1 - (ab.1 + ab.2) ∧
      k + 1 - (ab.1 + ab.2) ≤ k - 1 := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
  have := q.isLt; omega

/-- For $k < 2$, `highOrderTransportCommRem` vanishes identically. -/
theorem highOrderTransportCommRem_eq_zero_of_lt_two (G_r G_z : ℝ × ℝ → ℝ) {k : ℕ}
    (hk : k < 2) (q : Fin (k + 1)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    highOrderTransportCommRem G_r G_z k q f p = 0 := by
  rw [highOrderTransportCommRem_apply]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
  have := q.isLt; omega

/-- **Exact top-order transport commutator decomposition** into `highOrderTransportOp` plus
`highOrderTransportCommRem`. -/
theorem bivDeriv_transport_eq_highOrderTransportOp_add_rem {G_r G_z f : ℝ × ℝ → ℝ}
    {k : ℕ} (q : Fin (k + 1)) {p : ℝ × ℝ}
    (hGr : ContDiffAt ℝ (k : ℕ) G_r p) (hGz : ContDiffAt ℝ (k : ℕ) G_z p)
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f p) :
    bivDeriv q.val (k - q.val) (fun x ↦ -G_r x * partialRho f x - G_z x * partialZ f x) p =
      highOrderTransportOp G_r G_z k q f p + highOrderTransportCommRem G_r G_z k q f p := by
  let qr := q.val; let qz := k - q.val
  have htot : qr + qz = k := by have := q.isLt; omega
  have hGr' : ContDiffAt ℝ (qr + qz : ℕ) G_r p := htot.symm ▸ hGr
  have hGz' : ContDiffAt ℝ (qr + qz : ℕ) G_z p := htot.symm ▸ hGz
  have hpr_f := cdR (htot ▸ hf); have hpz_f := cdZ (htot ▸ hf)
  let S : Finset (ℕ × ℕ) := Finset.range (qr + 1) ×ˢ Finset.range (qz + 1)
  let T : ℕ × ℕ → ℝ := fun ab ↦
    -(qr.choose ab.1 : ℝ) * (qz.choose ab.2 : ℝ) *
      (bivDeriv ab.1 ab.2 G_r p * bivDeriv (qr - ab.1 + 1) (qz - ab.2) f p +
        bivDeriv ab.1 ab.2 G_z p * bivDeriv (qr - ab.1) (qz - ab.2 + 1) f p)
  have hsum : bivDeriv qr qz (fun x ↦ -G_r x * partialRho f x - G_z x * partialZ f x) p =
      ∑ ab ∈ S, T ab := by
    rw [show (fun x ↦ -G_r x * partialRho f x - G_z x * partialZ f x) =
        fun x ↦ -((G_r x * partialRho f x) + (G_z x * partialZ f x)) from funext fun _ ↦ by ring,
      congrFun (bivDeriv_neg qr qz _) p, bivDeriv_add qr qz (hGr'.mul hpr_f) (hGz'.mul hpz_f),
      bivDeriv_mul qr qz hGr' hpr_f, bivDeriv_mul qr qz hGz' hpz_f]
    simp only [S, T, Finset.sum_product, neg_add_rev, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_range] at ha hb
    rw [bivDeriv_partialRho (qr - a) (qz - b) (cd_le hf (by omega)), bivDeriv_partialZ]; ring
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not S (fun ab ↦ 2 ≤ ab.1 + ab.2), add_comm]
  congr 1
  have hfilt : S.filter (fun ab ↦ ¬ 2 ≤ ab.1 + ab.2) =
      insert (0, 0) ((if 1 ≤ qr then {(1, 0)} else ∅) ∪ (if 1 ≤ qz then {(0, 1)} else ∅)) := by
    ext ⟨a, b⟩; by_cases hqr1 : 1 ≤ qr <;> by_cases hqz1 : 1 ≤ qz <;>
      simp only [S, hqr1, hqz1, ↓reduceIte, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
        Finset.notMem_empty, Prod.mk.injEq, or_false, false_or] <;> omega
  have hT00 : T (0, 0) =
      -G_r p * partialRho (bivDeriv qr qz f) p - G_z p * partialZ (bivDeriv qr qz f) p := by
    simp [T, bivDeriv_zero_zero, bivDeriv_succ_left,
      ← partialZ_bivDeriv qr qz (cd_le hf (by omega))]; ring
  have hT10 : (if 1 ≤ qr then T (1, 0) else 0) =
      -(qr : ℝ) * partialRho G_r p * bivDeriv qr qz f p -
        (qr : ℝ) * partialRho G_z p * bivDeriv (qr - 1) (qz + 1) f p := by
    by_cases hqr1 : 1 ≤ qr
    · simp only [hqr1, ↓reduceIte, T]; rw [Nat.sub_add_cancel hqr1, Nat.sub_zero,
        Nat.choose_one_right, Nat.choose_zero_right, bivDeriv_succ_left, bivDeriv_succ_left,
        bivDeriv_zero_zero, bivDeriv_zero_zero]; push_cast; ring
    · have hqr0 : qr = 0 := by omega
      simp [hqr0]
  have hT01 : (if 1 ≤ qz then T (0, 1) else 0) =
      -(qz : ℝ) * partialZ G_z p * bivDeriv qr qz f p -
        (qz : ℝ) * partialZ G_r p * bivDeriv (qr + 1) (qz - 1) f p := by
    by_cases hqz1 : 1 ≤ qz
    · simp only [hqz1, ↓reduceIte, T]; rw [Nat.sub_zero, Nat.sub_add_cancel hqz1,
        Nat.choose_zero_right, Nat.choose_one_right, bivDeriv_zero_succ, bivDeriv_zero_succ,
        bivDeriv_zero_zero, bivDeriv_zero_zero]; push_cast; ring
    · have hqz0 : qz = 0 := by omega
      simp [hqz0]
  rw [hfilt,
    show ∑ x ∈ insert (0, 0) ((if 1 ≤ qr then {(1, 0)} else ∅) ∪
        (if 1 ≤ qz then {(0, 1)} else ∅)), T x =
      T (0, 0) + (if 1 ≤ qr then T (1, 0) else 0) + (if 1 ≤ qz then T (0, 1) else 0) by
      by_cases hqr1 : 1 ≤ qr <;> by_cases hqz1 : 1 ≤ qz <;> simp [hqr1, hqz1, add_assoc],
    hT00, hT10, hT01, highOrderTransportOp_apply]; dsimp only [qr, qz]; ring

/-- High-order diagonal transport damping entry $D_{i, q}^{(k),\mathrm{tr}}$. -/
def highOrderTransportDiag (G_r G_z : ℝ × ℝ → ℝ) (Φ : Fin 3 → (ℝ × ℝ → ℝ))
    (k : ℕ) (i : Fin 3) (q : Fin (k + 1)) (p : ℝ × ℝ) : ℝ :=
  transportDampingCoeff G_r G_z (compensatedWeight Φ k i) p -
    (q.val : ℝ) * partialRho G_r p - ((k - q.val : ℕ) : ℝ) * partialZ G_z p

@[simp, grind =] theorem highOrderTransportDiag_apply (G_r G_z : ℝ × ℝ → ℝ)
    (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (i : Fin 3) (q : Fin (k + 1)) (p : ℝ × ℝ) :
    highOrderTransportDiag G_r G_z Φ k i q p =
      transportDampingCoeff G_r G_z (compensatedWeight Φ k i) p -
        (q.val : ℝ) * partialRho G_r p - ((k - q.val : ℕ) : ℝ) * partialZ G_z p := by rfl

/-- **Meridional fixed-point high-order diagonal formula**: at a meridional fixed point $p$,
$D_{i,q}^{(k),\mathrm{tr}}(p) = (\frac{1}{2}-q)\partial_r G_r +
(\frac{1}{2}-(k-q))\partial_z G_z$. -/
theorem highOrderTransportDiag_eq_of_isMeridionalFixedPoint {lam CBar : ℝ}
    {ψBar : ℝ × ℝ → ℝ} (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (i : Fin 3) (q : Fin (k + 1))
    {p : ℝ × ℝ} (hfp : IsMeridionalFixedPoint lam CBar ψBar p) :
    highOrderTransportDiag (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) Φ k i q p =
      (1 / 2 - (q.val : ℝ)) * partialRho (refTransportR lam ψBar) p +
        (1 / 2 - ((k - q.val : ℕ) : ℝ)) * partialZ (refTransportZ lam CBar ψBar) p := by
  rw [highOrderTransportDiag_apply, transportDampingCoeff_eq_of_isMeridionalFixedPoint hfp]; ring

/-! ### 2. Top-order retained couplings, remainders, and linearized operator split -/

/-- Top-order local retained linear couplings (including $2\bar u\,V_{z,q}$ in component $0$). -/
def highOrderLocalRetained (lam cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ) (k : ℕ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) (i : Fin 3) (q : Fin (k + 1)) (p : ℝ × ℝ) : ℝ :=
  match i with
  | 0 => (cuBar - lam + cuRes) * topOrderDerivVec k v 0 q p +
      2 * uBar p * topOrderDerivVec k v 2 q p
  | 1 => (2 * partialZ ψBar p + cuBar - lam - partialRho (meridianVelR ψBar) p + cuRes) *
      topOrderDerivVec k v 1 q p - partialRho (meridianVelZ ψBar) p * topOrderDerivVec k v 2 q p
  | 2 => -partialZ (meridianVelR ψBar) p * topOrderDerivVec k v 1 q p +
      (2 * partialZ ψBar p + cuBar - lam - partialZ (meridianVelZ ψBar) p + cuRes) *
        topOrderDerivVec k v 2 q p

@[simp, grind =] theorem highOrderLocalRetained_zero (lam cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ)
    (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) (q : Fin (k + 1)) (p : ℝ × ℝ) :
    highOrderLocalRetained lam cuBar cuRes uBar ψBar k v 0 q p =
      (cuBar - lam + cuRes) * topOrderDerivVec k v 0 q p +
        2 * uBar p * topOrderDerivVec k v 2 q p := by rfl
@[simp, grind =] theorem highOrderLocalRetained_one (lam cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ)
    (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) (q : Fin (k + 1)) (p : ℝ × ℝ) :
    highOrderLocalRetained lam cuBar cuRes uBar ψBar k v 1 q p =
      (2 * partialZ ψBar p + cuBar - lam - partialRho (meridianVelR ψBar) p + cuRes) *
        topOrderDerivVec k v 1 q p -
          partialRho (meridianVelZ ψBar) p * topOrderDerivVec k v 2 q p := by rfl
@[simp, grind =] theorem highOrderLocalRetained_two (lam cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ)
    (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) (q : Fin (k + 1)) (p : ℝ × ℝ) :
    highOrderLocalRetained lam cuBar cuRes uBar ψBar k v 2 q p =
      -partialZ (meridianVelR ψBar) p * topOrderDerivVec k v 1 q p +
        (2 * partialZ ψBar p + cuBar - lam - partialZ (meridianVelZ ψBar) p + cuRes) *
          topOrderDerivVec k v 2 q p := by rfl

/-- Positive-order Leibniz commutator remainder ($a + b \ge 1$) for $c(x)\,f(x)$. -/
def highOrderCoeffCommRem (k : ℕ) (q : Fin (k + 1)) (c f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ ab ∈ (Finset.range (q.val + 1) ×ˢ Finset.range (k - q.val + 1)).filter
      (fun ab ↦ 1 ≤ ab.1 + ab.2),
    (q.val.choose ab.1 : ℝ) * ((k - q.val).choose ab.2 : ℝ) *
      (bivDeriv ab.1 ab.2 c p * bivDeriv (q.val - ab.1) (k - q.val - ab.2) f p)

@[simp, grind =] theorem highOrderCoeffCommRem_apply (k : ℕ) (q : Fin (k + 1))
    (c f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    highOrderCoeffCommRem k q c f p =
      ∑ ab ∈ (Finset.range (q.val + 1) ×ˢ Finset.range (k - q.val + 1)).filter
          (fun ab ↦ 1 ≤ ab.1 + ab.2),
        (q.val.choose ab.1 : ℝ) * ((k - q.val).choose ab.2 : ℝ) *
          (bivDeriv ab.1 ab.2 c p * bivDeriv (q.val - ab.1) (k - q.val - ab.2) f p) := by rfl

private lemma bivDeriv_mul_eq_lead_add_coeffCommRem {k : ℕ} (q : Fin (k + 1))
    {c f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hc : ContDiffAt ℝ (k : ℕ) c p) (hf : ContDiffAt ℝ (k : ℕ) f p) :
    bivDeriv q.val (k - q.val) (fun x ↦ c x * f x) p =
      c p * bivDeriv q.val (k - q.val) f p + highOrderCoeffCommRem k q c f p := by
  have htot : q.val + (k - q.val) = k := by have := q.isLt; omega
  let S : Finset (ℕ × ℕ) := Finset.range (q.val + 1) ×ˢ Finset.range (k - q.val + 1)
  rw [bivDeriv_mul q.val (k - q.val) (htot.symm ▸ hc) (htot.symm ▸ hf), ← Finset.sum_product',
    ← Finset.sum_filter_add_sum_filter_not S (fun ab ↦ 1 ≤ ab.1 + ab.2), add_comm]
  congr 1
  have h0 : S.filter (fun ab ↦ ¬ 1 ≤ ab.1 + ab.2) = {(0, 0)} := by
    ext ⟨a, b⟩; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [h0, Finset.sum_singleton]; simp [bivDeriv_zero_zero]

/-- Explicit 22-term non-matrix linear vector kept outside the high-order signed matrix. -/
def highOrderNonMatrixLinearVec (uBar ωBar ψBar δu δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ) :
    Fin 3 → (ℝ × ℝ → ℝ) :=
  ![fun x ↦ 2 * partialZ uBar x * δu x - 2 * partialZ ωBar x * δψ x +
      x.1 * partialRho ωBar x * partialZ δψ x - x.1 * partialZ ωBar x * partialRho δψ x -
      partialZ ωBar x * δC + ωBar x * δcu,
    lowOrderRemainderVec uBar ωBar ψBar δu δψ δC δcu 1,
    lowOrderRemainderVec uBar ωBar ψBar δu δψ δC δcu 2]

@[simp, grind =] theorem highOrderNonMatrixLinearVec_zero (uBar ωBar ψBar δu δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (p : ℝ × ℝ) :
    highOrderNonMatrixLinearVec uBar ωBar ψBar δu δψ δC δcu 0 p =
      2 * partialZ uBar p * δu p - 2 * partialZ ωBar p * δψ p +
        p.1 * partialRho ωBar p * partialZ δψ p - p.1 * partialZ ωBar p * partialRho δψ p -
        partialZ ωBar p * δC + ωBar p * δcu := by rfl
@[simp, grind =] theorem highOrderNonMatrixLinearVec_one (uBar ωBar ψBar δu δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (p : ℝ × ℝ) :
    highOrderNonMatrixLinearVec uBar ωBar ψBar δu δψ δC δcu 1 p =
      lowOrderRemainderVec uBar ωBar ψBar δu δψ δC δcu 1 p := by rfl
@[simp, grind =] theorem highOrderNonMatrixLinearVec_two (uBar ωBar ψBar δu δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (p : ℝ × ℝ) :
    highOrderNonMatrixLinearVec uBar ωBar ψBar δu δψ δC δcu 2 p =
      lowOrderRemainderVec uBar ωBar ψBar δu δψ δC δcu 2 p := by rfl

/-- Top-order linear remainder summing higher transport commutators, positive-order coefficient
commutators, and $D^\alpha$ of the 22 non-matrix linear terms. -/
def highOrderLinearRemainder (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (k : ℕ) (i : Fin 3) (q : Fin (k + 1)) (p : ℝ × ℝ) : ℝ :=
  let v := scaleConsistentVec δω δu
  let coeffRem : ℝ := match i with
    | 0 => highOrderCoeffCommRem k q (fun x ↦ 2 * uBar x) (v 2) p
    | 1 => highOrderCoeffCommRem k q
          (fun x ↦ 2 * partialZ ψBar x + cuBar - lam -
            partialRho (meridianVelR ψBar) x + cuRes) (v 1) p -
        highOrderCoeffCommRem k q (partialRho (meridianVelZ ψBar)) (v 2) p
    | 2 => -highOrderCoeffCommRem k q (partialZ (meridianVelR ψBar)) (v 1) p +
        highOrderCoeffCommRem k q
          (fun x ↦ 2 * partialZ ψBar x + cuBar - lam -
            partialZ (meridianVelZ ψBar) x + cuRes) (v 2) p
  highOrderTransportCommRem (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
      k q (v i) p +
    coeffRem +
    bivDeriv q.val (k - q.val)
      (highOrderNonMatrixLinearVec uBar ωBar ψBar δu δψ δC δcu i) p

theorem highOrderLinearRemainder_def (lam CBar cuBar cuRes : ℝ)
    (uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ) (k : ℕ) (i : Fin 3) (q : Fin (k + 1))
    (p : ℝ × ℝ) :
    highOrderLinearRemainder lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu k i q p =
      let v := scaleConsistentVec δω δu
      let coeffRem : ℝ := match i with
        | 0 => highOrderCoeffCommRem k q (fun x ↦ 2 * uBar x) (v 2) p
        | 1 => highOrderCoeffCommRem k q
              (fun x ↦ 2 * partialZ ψBar x + cuBar - lam -
                partialRho (meridianVelR ψBar) x + cuRes) (v 1) p -
            highOrderCoeffCommRem k q (partialRho (meridianVelZ ψBar)) (v 2) p
        | 2 => -highOrderCoeffCommRem k q (partialZ (meridianVelR ψBar)) (v 1) p +
            highOrderCoeffCommRem k q
              (fun x ↦ 2 * partialZ ψBar x + cuBar - lam -
                partialZ (meridianVelZ ψBar) x + cuRes) (v 2) p
      highOrderTransportCommRem (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
          k q (v i) p +
        coeffRem +
        bivDeriv q.val (k - q.val)
          (highOrderNonMatrixLinearVec uBar ωBar ψBar δu δψ δC δcu i) p := by rfl

private lemma contDiffAt_highOrderNonMatrixLinearVec {uBar ωBar ψBar δu δψ : ℝ × ℝ → ℝ}
    {δC δcu : ℝ} {k : ℕ} {p : ℝ × ℝ} (huBar : ContDiffAt ℝ (k + 2 : ℕ) uBar p)
    (hωBar : ContDiffAt ℝ (k + 1 : ℕ) ωBar p) (hψBar : ContDiffAt ℝ (k + 2 : ℕ) ψBar p)
    (hδu : ContDiffAt ℝ (k + 2 : ℕ) δu p) (hδψ : ContDiffAt ℝ (k + 2 : ℕ) δψ p)
    (i : Fin 3) :
    ContDiffAt ℝ (k : ℕ) (highOrderNonMatrixLinearVec uBar ωBar ψBar δu δψ δC δcu i) p := by
  have hu1 := cd_le huBar (by omega : k + 1 ≤ k + 2)
  have hu0 := cd_le huBar (by omega : k ≤ k + 2)
  have hδψ1 := cd_le hδψ (by omega : k + 1 ≤ k + 2)
  have hδu0 := cd_le hδu (by omega : k ≤ k + 2); have hδψ0 := cd_le hδψ (by omega : k ≤ k + 2)
  have hω0 := cd_le hωBar (by omega : k ≤ k + 1)
  have hc (c : ℝ) : ContDiffAt ℝ (k : ℕ) (fun _ : ℝ × ℝ ↦ c) p := contDiffAt_const
  have hr : ContDiffAt ℝ (k : ℕ) (fun x : ℝ × ℝ ↦ x.1) p := contDiffAt_fst
  have hurz := cdR (cdZ huBar); have huzz := cdZ (cdZ huBar)
  fin_cases i
  · dsimp only; simp only [Fin.zero_eta]
    rw [funext (highOrderNonMatrixLinearVec_zero uBar ωBar ψBar δu δψ δC δcu)]
    exact (((((((hc 2).mul (cdZ hu1)).mul hδu0).sub (((hc 2).mul (cdZ hωBar)).mul hδψ0)).add
      ((hr.mul (cdR hωBar)).mul (cdZ hδψ1))).sub ((hr.mul (cdZ hωBar)).mul (cdR hδψ1))).sub
      ((cdZ hωBar).mul (hc δC))).add (hω0.mul (hc δcu))
  · dsimp only; simp only [Fin.mk_one]
    rw [funext (highOrderNonMatrixLinearVec_one uBar ωBar ψBar δu δψ δC δcu),
      funext (lowOrderRemainderVec_one uBar ωBar ψBar δu δψ δC δcu)]
    exact (((((((((hc 2).mul (cdR (cdZ hψBar))).mul hδu0).add
      ((((hc 2).mul hu0).add (hr.mul (cdR hu1))).mul (cdR (cdZ hδψ)))).add
      ((((hc 3).mul (cdR hu1)).add (hr.mul (cdR (cdR huBar)))).mul (cdZ hδψ1))).sub
      ((hr.mul (cdZ hu1)).mul (cdR (cdR hδψ)))).sub
      ((((hc 3).mul (cdZ hu1)).add (hr.mul hurz)).mul (cdR hδψ1))).sub
      (((hc 2).mul hurz).mul hδψ0)).sub (hurz.mul (hc δC))).add ((cdR hu1).mul (hc δcu))
  · dsimp only; simp only [Fin.reduceFinMk]
    rw [funext (highOrderNonMatrixLinearVec_two uBar ωBar ψBar δu δψ δC δcu),
      funext (lowOrderRemainderVec_two uBar ωBar ψBar δu δψ δC δcu)]
    exact (((((((((hc 2).mul (cdZ (cdZ hψBar))).mul hδu0).add
      ((((hc 2).mul hu0).add (hr.mul (cdR hu1))).mul (cdZ (cdZ hδψ)))).add
      ((hr.mul hurz).mul (cdZ hδψ1))).sub ((hr.mul (cdZ hu1)).mul (cdR (cdZ hδψ)))).sub
      ((hr.mul huzz).mul (cdR hδψ1))).sub (((hc 2).mul huzz).mul hδψ0)).sub
      (huzz.mul (hc δC))).add ((cdZ hu1).mul (hc δcu))

/-- **Exact top-order linearized operator decomposition** into `highOrderTransportOp`,
`highOrderLocalRetained`, and `highOrderLinearRemainder`. -/
theorem bivDeriv_linearizedVec_eq_transport_add_local_add_rem
    {lam CBar cuBar cuRes : ℝ} {uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ} {δC δcu : ℝ}
    {k : ℕ} (i : Fin 3) (q : Fin (k + 1)) {p : ℝ × ℝ}
    (huBar : ContDiffAt ℝ (k + 2 : ℕ) uBar p) (hωBar : ContDiffAt ℝ (k + 1 : ℕ) ωBar p)
    (hψBar : ContDiffAt ℝ (k + 2 : ℕ) ψBar p) (hδu : ContDiffAt ℝ (k + 2 : ℕ) δu p)
    (hδω : ContDiffAt ℝ (k + 1 : ℕ) δω p) (hδψ : ContDiffAt ℝ (k + 2 : ℕ) δψ p) :
    bivDeriv q.val (k - q.val)
        (linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu i) p =
      highOrderTransportOp (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) k q
          (scaleConsistentVec δω δu i) p +
        highOrderLocalRetained lam cuBar cuRes uBar ψBar k (scaleConsistentVec δω δu) i q p +
        highOrderLinearRemainder lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu k i q p := by
  have htot : q.val + (k - q.val) = k := by have := q.isLt; omega
  have hur : ContDiffAt ℝ (k + 1 : ℕ) (meridianVelR ψBar) p :=
    (funext (meridianVelR_apply ψBar)) ▸ contDiffAt_fst.neg.mul (cdZ hψBar)
  have huz : ContDiffAt ℝ (k + 1 : ℕ) (meridianVelZ ψBar) p :=
    (funext (meridianVelZ_apply ψBar)) ▸
      (contDiffAt_const.mul (cd_le hψBar (by omega))).add (contDiffAt_fst.mul (cdR hψBar))
  have hGr : ContDiffAt ℝ (k : ℕ) (refTransportR lam ψBar) p :=
    (funext (refTransportR_apply lam ψBar)) ▸
      (contDiffAt_const.mul contDiffAt_fst).add (cd_le hur (by omega))
  have hGz : ContDiffAt ℝ (k : ℕ) (refTransportZ lam CBar ψBar) p :=
    (funext (refTransportZ_apply lam CBar ψBar)) ▸
      ((contDiffAt_const.mul contDiffAt_snd).add contDiffAt_const).add (cd_le huz (by omega))
  have hv1 := cdR hδu; have hv2 := cdZ hδu
  have hv1_0 := cd_le hv1 (by omega : k ≤ k + 1); have hv2_0 := cd_le hv2 (by omega : k ≤ k + 1)
  have hcoeff {g : ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ (k : ℕ) g p) :
      ContDiffAt ℝ (k : ℕ) (fun x ↦ 2 * partialZ ψBar x + cuBar - lam - g x + cuRes) p :=
    ((((contDiffAt_const.mul (cdZ (cd_le hψBar (by omega)))).add contDiffAt_const).sub
      contDiffAt_const).sub hg).add contDiffAt_const
  let locFun (j : Fin 3) : ℝ × ℝ → ℝ := match j with
    | 0 => fun x ↦ (cuBar - lam + cuRes) * δω x + 2 * uBar x * partialZ δu x
    | 1 => fun x ↦ (2 * partialZ ψBar x + cuBar - lam - partialRho (meridianVelR ψBar) x +
          cuRes) * partialRho δu x - partialRho (meridianVelZ ψBar) x * partialZ δu x
    | 2 => fun x ↦ -(partialZ (meridianVelR ψBar) x * partialRho δu x) +
        (2 * partialZ ψBar x + cuBar - lam - partialZ (meridianVelZ ψBar) x + cuRes) *
          partialZ δu x
  have hsplit_ev : linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu i =ᶠ[𝓝 p]
      fun x ↦ (-refTransportR lam ψBar x * partialRho (scaleConsistentVec δω δu i) x -
          refTransportZ lam CBar ψBar x * partialZ (scaleConsistentVec δω δu i) x) +
        locFun i x +
        highOrderNonMatrixLinearVec uBar ωBar ψBar δu δψ δC δcu i x := by
    refine (cd_ev (cd_le hδu (by omega : 2 ≤ k + 2))).mono fun x hx ↦ ?_
    rw [linearizedVec_eq_transport_add_retained_add_remainder hx i]; fin_cases i
    · simp only [Fin.zero_eta, locFun, lowOrderRetainedVec_zero, scaleConsistentVec_zero,
        lowOrderRemainderVec_zero, highOrderNonMatrixLinearVec_zero]; ring
    · simp only [Fin.mk_one, locFun, lowOrderRetainedVec_one, scaleConsistentVec_one,
        scaleConsistentVec_two, lowOrderRemainderVec_one, highOrderNonMatrixLinearVec_one]
    · simp only [Fin.reduceFinMk, locFun, lowOrderRetainedVec_two, scaleConsistentVec_one,
        scaleConsistentVec_two, lowOrderRemainderVec_two, highOrderNonMatrixLinearVec_two]; ring
  have hvi_cd : ContDiffAt ℝ (k + 1 : ℕ) (scaleConsistentVec δω δu i) p := by
    fin_cases i
    · dsimp only; simp only [Fin.zero_eta, scaleConsistentVec_zero]; exact hδω
    · dsimp only; simp only [Fin.mk_one, scaleConsistentVec_one]; exact hv1
    · dsimp only; simp only [Fin.reduceFinMk, scaleConsistentVec_two]; exact hv2
  have htr_cd : ContDiffAt ℝ (q.val + (k - q.val) : ℕ)
      (fun x ↦ -refTransportR lam ψBar x * partialRho (scaleConsistentVec δω δu i) x -
        refTransportZ lam CBar ψBar x * partialZ (scaleConsistentVec δω δu i) x) p :=
    htot.symm ▸ ((hGr.neg.mul (cdR hvi_cd)).sub (hGz.mul (cdZ hvi_cd)))
  have hloc_cd : ContDiffAt ℝ (q.val + (k - q.val) : ℕ) (locFun i) p := by
    refine htot.symm ▸ ?_; fin_cases i
    · exact (contDiffAt_const.mul (cd_le hδω (by omega))).add
        ((contDiffAt_const.mul (cd_le huBar (by omega))).mul hv2_0)
    · exact ((hcoeff (cdR hur)).mul hv1_0).sub ((cdR huz).mul hv2_0)
    · exact ((cdZ hur).mul hv1_0).neg.add ((hcoeff (cdZ huz)).mul hv2_0)
  rw [bivDeriv_congr_ev q.val (k - q.val) hsplit_ev,
    bivDeriv_add q.val (k - q.val) (htr_cd.add hloc_cd)
      (htot.symm ▸ contDiffAt_highOrderNonMatrixLinearVec huBar hωBar hψBar hδu hδψ i),
    bivDeriv_add q.val (k - q.val) htr_cd hloc_cd,
    bivDeriv_transport_eq_highOrderTransportOp_add_rem q hGr hGz hvi_cd]
  have hleib {c g : ℝ × ℝ → ℝ} (hc : ContDiffAt ℝ (k : ℕ) c p) (hg : ContDiffAt ℝ (k : ℕ) g p) :=
    bivDeriv_mul_eq_lead_add_coeffCommRem q hc hg
  fin_cases i <;>
    simp only [locFun, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, highOrderLocalRetained_zero,
      highOrderLocalRetained_one, highOrderLocalRetained_two, highOrderLinearRemainder_def]
  · rw [bivDeriv_add q.val (k - q.val) (htot.symm ▸ contDiffAt_const.mul (cd_le hδω (by omega)))
        (htot.symm ▸ (contDiffAt_const.mul (cd_le huBar (by omega))).mul hv2_0),
      congrFun (bivDeriv_const_mul q.val (k - q.val) (cuBar - lam + cuRes) δω) p,
      hleib (contDiffAt_const.mul (cd_le huBar (by omega))) hv2_0]
    simp only [scaleConsistentVec_zero, scaleConsistentVec_two, topOrderDerivVec_apply]; ring
  · rw [bivDeriv_sub q.val (k - q.val) (htot.symm ▸ (hcoeff (cdR hur)).mul hv1_0)
        (htot.symm ▸ (cdR huz).mul hv2_0), hleib (hcoeff (cdR hur)) hv1_0, hleib (cdR huz) hv2_0]
    simp only [scaleConsistentVec_one, scaleConsistentVec_two, topOrderDerivVec_apply]; ring
  · rw [bivDeriv_add q.val (k - q.val) (htot.symm ▸ ((cdZ hur).mul hv1_0).neg)
        (htot.symm ▸ (hcoeff (cdZ huz)).mul hv2_0), congrFun (bivDeriv_neg q.val (k - q.val) _) p,
      hleib (cdZ hur) hv1_0, hleib (hcoeff (cdZ huz)) hv2_0]
    simp only [scaleConsistentVec_one, scaleConsistentVec_two, topOrderDerivVec_apply]; ring

end Papers.arxiv_2609_10867
end
