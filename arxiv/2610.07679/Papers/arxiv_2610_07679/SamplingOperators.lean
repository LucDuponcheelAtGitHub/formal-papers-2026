module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Jackson.Basic
public import PaperLib.Analysis.Fourier.ValleePoussin
public import Papers.arxiv_2610_07679.Defs

/-!
# Uniformly Stable Sampling Operators and Coordinatewise Tensor Products

One-dimensional de la Vallée Poussin sampling operators $V_n : C(\mathbb{T}, \mathbb{C}) \to
C(\mathbb{T}, \mathbb{C})$ on the $4n$-point equispaced grid $G_n = \{j \pi / (2n) :
0 \le j < 4n\}$ and their coordinatewise tensor extensions $U^{(j)}$ on $C(\mathbb{T}^d,
\mathbb{C})$:

1. **One-dimensional kernels and sampling grid $G_n$**: the de la Vallée Poussin kernel
   `dlvpKernel` ($K_0 = 1$, $K_n = 2 F_{2n - 1} - F_{n - 1}$ for $n \ge 1$), its Fourier
   expansion `dlvpKernel_eq_sum_fourier`, equispaced grid nodes `samplingGridNode` and grid
   `samplingGrid` with cardinality $4n$, and discrete Fourier orthogonality
   `sum_fourier_samplingGridNode`.
2. **One-dimensional sampling operator $V_n$**: bounded linear operators `samplingOp n` satisfying
   (i) exact reproduction on $\mathcal{T}([-n, n])$ (`samplingOp_fourier`,
   `samplingOp_reproduce`), (ii) spectral support in $\mathcal{T}([-2n + 1, 2n - 1])$
   (`samplingOp_mem_trigPolySubspace`), (iii) uniform stability with explicit constant $A = 3$
   (`sum_circleFejerKernel_samplingGridNode`, `norm_samplingOp_le_three_mul_grid`,
   `norm_samplingOp_le_three`), and (iv) uniform convergence and telescoping series expansion
   (`tendsto_samplingOp`, `tendsto_norm_samplingOp_sub`, `tendsto_sum_samplingOp_diff`).
3. **Coordinatewise tensor operators $U^{(j)}$ and multivariate products**: coordinate slices
   `sliceFun`, pure tensors `pureTensor`, coordinatewise operators `tensorOp`, commutativity in
   distinct coordinates `tensorOp_comm` via multivariate Fourier density
   `span_trigMonomial_closure_eq_top`, product operators `tensorProdOp`, multivariate reproduction
   `tensorProdOp_samplingOp_reproduce`, and product-grid stability with constant $3^d$
   `norm_tensorProdOp_samplingOp_le`.

## Main declarations

- `dlvpKernel`, `dlvpKernel_eq_sum_fourier`, `samplingGridNode`, `samplingGrid`,
  `card_samplingGrid`, `samplingGrid_nonempty`, `sum_fourier_samplingGridNode`.
- `samplingOp`, `samplingOp_fourier`, `samplingOp_reproduce`, `samplingOp_mem_trigPolySubspace`,
  `sum_circleFejerKernel_samplingGridNode`, `sum_norm_dlvpKernel_samplingGridNode_le`,
  `norm_samplingOp_le_three_mul_grid`, `norm_samplingOp_le_three`, `opNorm_samplingOp_le_three`,
  `tendsto_samplingOp`, `tendsto_norm_samplingOp_sub`, `tendsto_sum_samplingOp_diff`.
- `sliceFun`, `continuous_sliceFun`, `pureTensor`, `tensorOp`, `tensorOp_comp_same`,
  `tensorOp_pureTensor`, `tensorOp_trigMonomial`, `span_trigMonomial_closure_eq_top`,
  `tensorOp_comm`, `tensorProdOp`, `tensorProdOp_pureTensor`, `tensorProdOp_trigMonomial`,
  `tensorProdOp_comp`, `tensorProdOp_samplingOp_reproduce`, `norm_tensorProdOp_samplingOp_le`.

## Source correspondence

Corresponds to Section 2 (lines 752–809) and Eq. `\label{3-13}` of Section 3 in
`Uniform_discretization_version2.tex` (`arXiv:2610.07679`):
- Lines 762–781 (`\label{eq:SM}`, `\label{eq:grid-Gn}`): `dlvpKernel`, `samplingGridNode`,
  `samplingGrid`, `samplingOp`.
- Properties (i)–(iv) (lines 783–796, `\label{eq:Vn-stability}`): `samplingOp_reproduce`,
  `samplingOp_mem_trigPolySubspace`, `norm_samplingOp_le_three_mul_grid`, `tendsto_samplingOp`,
  `tendsto_norm_samplingOp_sub`, `tendsto_sum_samplingOp_diff`.
- Lines 798–808 (`\label{eq:tensor-reproduction}`) and `\label{3-13}`: `sliceFun`, `tensorOp`,
  `tensorOp_comm`, `tensorProdOp`, `tensorProdOp_samplingOp_reproduce`,
  `norm_tensorProdOp_samplingOp_le`.
-/

namespace Papers.arxiv_2610_07679

public section

noncomputable section

open scoped NNReal Topology Papers.arxiv_2610_07679

/-! ### 1. One-Dimensional Kernels and Sampling Grid $G_n$ -/

section KernelAndGrid

/-- The one-dimensional de la Vallée Poussin kernel $K_n$ on $\mathbb{T}$, with $K_0 = 1$
and $K_n = 2 F_{2n - 1} - F_{n - 1}$ for $n \ge 1$. -/
def dlvpKernel (n : ℕ) (x : Torus1) : ℂ :=
  if n = 0 then 1 else AddCircle.valleePoussinKernel (T := 2 * Real.pi) n x

theorem dlvpKernel_def (n : ℕ) (x : Torus1) :
    dlvpKernel n x = if n = 0 then 1 else AddCircle.valleePoussinKernel (T := 2 * Real.pi) n x :=
  by rfl

@[simp, grind =]
theorem dlvpKernel_zero (x : Torus1) : dlvpKernel 0 x = 1 := by simp [dlvpKernel]

theorem dlvpKernel_of_pos {n : ℕ} (hn : 1 ≤ n) (x : Torus1) :
    dlvpKernel n x = AddCircle.valleePoussinKernel (T := 2 * Real.pi) n x := by
  have hne : n ≠ 0 := by omega
  simp [dlvpKernel, hne]

/-- Continuity of the de la Vallée Poussin kernel $K_n$ on $\mathbb{T}$. -/
@[fun_prop]
theorem continuous_dlvpKernel (n : ℕ) : Continuous (dlvpKernel n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : dlvpKernel 0 = fun _ ↦ (1 : ℂ) := funext dlvpKernel_zero
    rw [heq]; exact continuous_const
  · have heq : dlvpKernel n = AddCircle.valleePoussinKernel (T := 2 * Real.pi) n :=
      funext (dlvpKernel_of_pos hn)
    rw [heq]; exact AddCircle.continuous_valleePoussinKernel n

/-- Fourier expansion of the de la Vallée Poussin kernel $K_n$ for $n \ge 1$. -/
theorem dlvpKernel_eq_sum_fourier {n : ℕ} (hn : 1 ≤ n) (x : Torus1) :
    dlvpKernel n x =
      ∑ k ∈ Finset.Ioo (-(2 * n : ℤ)) (2 * n),
        (AddCircle.valleePoussinWeight n k : ℂ) * _root_.fourier (T := 2 * Real.pi) k x := by
  have hne : n ≠ 0 := by omega
  have hNp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [dlvpKernel_of_pos hn, AddCircle.valleePoussinKernel_apply]
  have h2n : AddCircle.circleFejerKernel (T := 2 * Real.pi) (2 * n) x =
      ∑ k ∈ Finset.Ioo (-(2 * n : ℤ)) (2 * n),
        ((max 0 (1 - |(k : ℝ)| / (2 * (n : ℝ))) : ℝ) : ℂ) *
          _root_.fourier (T := 2 * Real.pi) k x := by
    rw [AddCircle.circleFejerKernel_def]
    refine Finset.sum_congr (by push_cast; rfl) fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hlt : |(k : ℝ)| ≤ 2 * (n : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hlt))]; push_cast; rfl
  have hn_eq : AddCircle.circleFejerKernel (T := 2 * Real.pi) n x =
      ∑ k ∈ Finset.Ioo (-(2 * n : ℤ)) (2 * n),
        ((max 0 (1 - |(k : ℝ)| / (n : ℝ)) : ℝ) : ℂ) *
          _root_.fourier (T := 2 * Real.pi) k x := by
    rw [AddCircle.circleFejerKernel_def]
    have hsub : Finset.Ioo (-(n : ℤ)) n ⊆ Finset.Ioo (-(2 * n : ℤ)) (2 * n) := fun k hk ↦ by
      rw [Finset.mem_Ioo] at hk ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ioo] at hk
      have hlt : |(k : ℝ)| ≤ (n : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
      rw [max_eq_right (sub_nonneg.mpr ((div_le_one hNp).mpr hlt))]
    · intro k _ hk
      rw [Finset.mem_Ioo] at hk
      have hge : (n : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr (by omega)
      rw [max_eq_left (sub_nonpos.mpr ((one_le_div hNp).mpr hge)), Complex.ofReal_zero, zero_mul]
  rw [h2n, hn_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddCircle.valleePoussinWeight_def, ite_eq_right hne, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

/-- The $j$-th equispaced sampling grid node $j \pi / (2n) \in \mathbb{T}$ of $G_n$. -/
def samplingGridNode (n j : ℕ) : Torus1 :=
  (((j : ℝ) * Real.pi / (2 * (n : ℝ)) : ℝ) : Torus1)

theorem samplingGridNode_def (n j : ℕ) :
    samplingGridNode n j = (((j : ℝ) * Real.pi / (2 * (n : ℝ)) : ℝ) : Torus1) := by rfl

/-- The $4n$-point equispaced sampling grid $G_n = \{j \pi / (2n) : 0 \le j < 4n\} \subset
\mathbb{T}$. -/
def samplingGrid (n : ℕ) : Finset Torus1 :=
  let := Classical.decEq Torus1
  (Finset.range (4 * n)).image (samplingGridNode n)

theorem samplingGrid_def [DecidableEq Torus1] (n : ℕ) :
    samplingGrid n = (Finset.range (4 * n)).image (samplingGridNode n) := by
  ext x; simp [samplingGrid]

@[simp, grind =]
theorem mem_samplingGrid {n : ℕ} {x : Torus1} :
    x ∈ samplingGrid n ↔ ∃ j < 4 * n, samplingGridNode n j = x := by
  simp [samplingGrid]

/-- For $n \ge 1$, the sampling grid $G_n$ has exact cardinality $4n$. -/
theorem card_samplingGrid {n : ℕ} (hn : 1 ≤ n) : (samplingGrid n).card = 4 * n := by
  classical
  rw [samplingGrid_def, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hNp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmem : ∀ j < 4 * n,
      (j : ℝ) * Real.pi / (2 * (n : ℝ)) ∈ Set.Ico 0 (0 + 2 * Real.pi) := fun j hj ↦ by
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have hjR : (j : ℝ) < 4 * (n : ℝ) := by exact_mod_cast hj
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hval := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem j₁ hj₁) (hmem j₂ hj₂)).mp heq
  have hmul : (j₁ : ℝ) * Real.pi = (j₂ : ℝ) * Real.pi :=
    (div_left_inj₀ (by positivity : (2 * (n : ℝ)) ≠ 0)).mp hval
  exact Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hmul)

/-- For $n \ge 1$, the sampling grid $G_n$ is nonempty. -/
theorem samplingGrid_nonempty {n : ℕ} (hn : 1 ≤ n) : (samplingGrid n).Nonempty :=
  Finset.card_pos.mp (by rw [card_samplingGrid hn]; omega)

private lemma fourier_samplingGridNode {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (j : ℕ) :
    _root_.fourier (T := 2 * Real.pi) k (samplingGridNode n j) =
      (Complex.exp (Complex.I * (k : ℂ) * Real.pi / (2 * (n : ℂ)))) ^ j := by
  rw [samplingGridNode_def, _root_.fourier_coe_apply, ← Complex.exp_nat_mul]
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have h2n : (2 * (n : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * (n : ℝ)).ne'
  push_cast; field_simp [hpi, h2n]

/-- Discrete orthogonality of Fourier characters on the $4n$-point grid $G_n$ for $|k| < 4n$. -/
theorem sum_fourier_samplingGridNode {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : |k| < 4 * (n : ℤ)) :
    ((4 * (n : ℝ))⁻¹ : ℂ) *
        ∑ j ∈ Finset.range (4 * n), _root_.fourier (T := 2 * Real.pi) k (samplingGridNode n j) =
      if k = 0 then 1 else 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4n_ne : (4 * (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hn_ne
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, _root_.fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Nat.cast_mul, Nat.cast_ofNat]
    push_cast; exact inv_mul_cancel₀ h4n_ne
  · simp only [hk0, ↓reduceIte]
    set ζ : ℂ := Complex.exp (Complex.I * (k : ℂ) * Real.pi / (2 * (n : ℂ)))
    simp_rw [fourier_samplingGridNode hn k]
    have hζ_pow : ζ ^ (4 * n) = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : ((4 * n : ℕ) : ℂ) * (Complex.I * (k : ℂ) * Real.pi / (2 * (n : ℂ))) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hn_ne]; ring
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I k
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2n : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hn_ne
      have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
      have hmul : (k : ℂ) * ((Real.pi : ℂ) * Complex.I) =
          ((m * (4 * (n : ℤ)) : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        have h' := (div_eq_iff h2n).mp hm
        push_cast at h' ⊢; linear_combination h'
      have hk_eq : k = m * (4 * (n : ℤ)) := Int.cast_injective (mul_right_cancel₀ hpiI hmul)
      have hm0 : m ≠ 0 := by intro hm0; rw [hm0, zero_mul] at hk_eq; exact hk0 hk_eq
      have habs : 4 * (n : ℤ) ≤ |k| := by
        rw [hk_eq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ 4 * (n : ℤ))]
        exact le_mul_of_one_le_left (by omega) (Int.one_le_abs hm0)
      omega
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]

end KernelAndGrid

/-! ### 2. One-Dimensional Sampling Operator $V_n$ -/

section SamplingOperator

private lemma fourier_sub_apply (k : ℤ) (x y : Torus1) :
    _root_.fourier (T := 2 * Real.pi) k (x - y) =
      _root_.fourier (T := 2 * Real.pi) k x * _root_.fourier (T := 2 * Real.pi) (-k) y := by
  rw [sub_eq_add_neg, _root_.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
    smul_neg, ← neg_smul, ← _root_.fourier_apply, ← _root_.fourier_apply]

/-- Exact discrete quadrature identity for the Fejér kernel of order $m - 1$ on $G_n$
($1 \le m \le 4n$). -/
theorem sum_circleFejerKernel_samplingGridNode {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (hm2 : m ≤ 4 * n) (x : Torus1) :
    ((4 * (n : ℝ))⁻¹ : ℂ) *
        ∑ j ∈ Finset.range (4 * n),
          AddCircle.circleFejerKernel (T := 2 * Real.pi) m (x - samplingGridNode n j) = 1 := by
  simp_rw [AddCircle.circleFejerKernel_def, fourier_sub_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.Ioo (-(m : ℤ)) m,
      ((4 * (n : ℝ))⁻¹ : ℂ) *
          ∑ j ∈ Finset.range (4 * n),
            ((1 - |(k : ℝ)| / (m : ℝ) : ℝ) : ℂ) *
              (_root_.fourier (T := 2 * Real.pi) k x *
                _root_.fourier (T := 2 * Real.pi) (-k) (samplingGridNode n j)) =
        if k = 0 then 1 else 0 := fun k hk ↦ by
    rw [Finset.mem_Ioo] at hk
    have hfactor :
        ((4 * (n : ℝ))⁻¹ : ℂ) *
            ∑ j ∈ Finset.range (4 * n),
              ((1 - |(k : ℝ)| / (m : ℝ) : ℝ) : ℂ) *
                (_root_.fourier (T := 2 * Real.pi) k x *
                  _root_.fourier (T := 2 * Real.pi) (-k) (samplingGridNode n j)) =
          ((1 - |(k : ℝ)| / (m : ℝ) : ℝ) : ℂ) * _root_.fourier (T := 2 * Real.pi) k x *
            (((4 * (n : ℝ))⁻¹ : ℂ) *
              ∑ j ∈ Finset.range (4 * n),
                _root_.fourier (T := 2 * Real.pi) (-k) (samplingGridNode n j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hk_lt : |-k| < 4 * (n : ℤ) := by
      rw [abs_neg]; exact abs_lt.mpr ⟨by omega, by omega⟩
    rw [hfactor, sum_fourier_samplingGridNode hn hk_lt]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hnk : -k ≠ 0 := by omega
      simp [hk0, hnk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h0 : (0 : ℤ) ∈ Finset.Ioo (-(m : ℤ)) m := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  simp [h0]

/-- Uniform discrete $L^1$ bound $\frac{1}{4n} \sum_{j=0}^{4n-1} |K_n(x - \omega_j)| \le 3$. -/
theorem sum_norm_dlvpKernel_samplingGridNode_le {n : ℕ} (hn : 1 ≤ n) (x : Torus1) :
    (4 * (n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (4 * n), ‖dlvpKernel n (x - samplingGridNode n j)‖ ≤ 3 := by
  have hfejer_norm : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * n →
      (4 * (n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (4 * n),
          ‖AddCircle.circleFejerKernel (T := 2 * Real.pi) m (x - samplingGridNode n j)‖ = 1 := by
    intro m hm1 hm2
    have hnorm (j : ℕ) :
        ‖AddCircle.circleFejerKernel (T := 2 * Real.pi) m (x - samplingGridNode n j)‖ =
          (AddCircle.circleFejerKernel (T := 2 * Real.pi) m (x - samplingGridNode n j)).re := by
      conv_lhs => rw [← AddCircle.ofReal_re_circleFejerKernel (T := 2 * Real.pi) m _]
      rw [Complex.norm_real, Real.norm_of_nonneg (AddCircle.circleFejerKernel_re_nonneg m _)]
    simp_rw [hnorm]
    have hre := congrArg Complex.re (sum_circleFejerKernel_samplingGridNode hn hm1 hm2 x)
    simpa [Complex.re_sum] using hre
  have hpt : ∀ j ∈ Finset.range (4 * n),
      ‖dlvpKernel n (x - samplingGridNode n j)‖ ≤
        2 * ‖AddCircle.circleFejerKernel (T := 2 * Real.pi) (2 * n) (x - samplingGridNode n j)‖ +
          ‖AddCircle.circleFejerKernel (T := 2 * Real.pi) n (x - samplingGridNode n j)‖ := by
    intro j _
    rw [dlvpKernel_of_pos hn, AddCircle.valleePoussinKernel_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (4 * (n : ℝ))⁻¹)
  rw [mul_add, ← mul_assoc, mul_comm ((4 * (n : ℝ))⁻¹) 2, mul_assoc,
    hfejer_norm (2 * n) (by omega) (by omega), hfejer_norm n hn (by omega)] at hmul
  linarith

private def samplingOpFun (n : ℕ) (f : C(Torus1, ℂ)) : C(Torus1, ℂ) where
  toFun x :=
    if n = 0 then f 0
    else ((4 * (n : ℝ))⁻¹ : ℂ) *
      ∑ j ∈ Finset.range (4 * n),
        f (samplingGridNode n j) * dlvpKernel n (x - samplingGridNode n j)
  continuous_toFun := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact continuous_const
    · simp only [hn, ↓reduceIte]; fun_prop

private lemma norm_samplingOpFun_le_three_mul_grid {n : ℕ} (hn : 1 ≤ n) (f : C(Torus1, ℂ)) :
    ‖samplingOpFun n f‖ ≤ 3 * (((samplingGrid n).sup fun ω ↦ ‖f ω‖₊ : ℝ≥0) : ℝ) := by
  set M : ℝ := (((samplingGrid n).sup fun ω ↦ ‖f ω‖₊ : ℝ≥0) : ℝ)
  have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
  have hne : n ≠ 0 := by omega
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  change ‖if n = 0 then f 0 else _‖ ≤ 3 * M
  rw [ite_eq_right hne, norm_mul, norm_inv, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num,
    Complex.norm_real, Real.norm_natCast]
  have hsum :
      ‖∑ j ∈ Finset.range (4 * n),
          f (samplingGridNode n j) * dlvpKernel n (x - samplingGridNode n j)‖ ≤
        ∑ j ∈ Finset.range (4 * n), M * ‖dlvpKernel n (x - samplingGridNode n j)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hmem : samplingGridNode n j ∈ samplingGrid n :=
      mem_samplingGrid.mpr ⟨j, Finset.mem_range.mp hj, rfl⟩
    exact_mod_cast Finset.le_sup (f := fun ω ↦ ‖f ω‖₊) hmem
  calc
    (4 * (n : ℝ))⁻¹ *
        ‖∑ j ∈ Finset.range (4 * n),
          f (samplingGridNode n j) * dlvpKernel n (x - samplingGridNode n j)‖
        ≤ (4 * (n : ℝ))⁻¹ * ∑ j ∈ Finset.range (4 * n),
            M * ‖dlvpKernel n (x - samplingGridNode n j)‖ :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M * ((4 * (n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (4 * n), ‖dlvpKernel n (x - samplingGridNode n j)‖) := by
      rw [← Finset.mul_sum]; ring
    _ ≤ M * 3 := mul_le_mul_of_nonneg_left (sum_norm_dlvpKernel_samplingGridNode_le hn x) hM_nn
    _ = 3 * M := mul_comm M 3

private lemma norm_samplingOpFun_le_three (n : ℕ) (f : C(Torus1, ℂ)) :
    ‖samplingOpFun n f‖ ≤ 3 * ‖f‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    change ‖f 0‖ ≤ 3 * ‖f‖
    linarith [f.norm_coe_le_norm 0, norm_nonneg f]
  · refine (norm_samplingOpFun_le_three_mul_grid hn f).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hle : (samplingGrid n).sup (fun ω ↦ ‖f ω‖₊) ≤ ‖f‖₊ :=
      Finset.sup_le fun ω _ ↦ by exact_mod_cast f.norm_coe_le_norm ω
    exact_mod_cast hle

/-- The one-dimensional de la Vallée Poussin sampling operator
$V_n : C(\mathbb{T}, \mathbb{C}) \toL[\mathbb{C}] C(\mathbb{T}, \mathbb{C})$, with
$V_0 f(x) = f(0)$ and $V_n f(x) = \frac{1}{4n} \sum_{j=0}^{4n-1} f(\omega_j) K_n(x - \omega_j)$
for $n \ge 1$. -/
def samplingOp (n : ℕ) : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ) :=
  LinearMap.mkContinuous
    { toFun := samplingOpFun n
      map_add' := fun f g ↦ by
        ext x; simp only [samplingOpFun, ContinuousMap.coe_mk, ContinuousMap.add_apply]
        split_ifs
        · rfl
        · simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        ext x
        simp only [samplingOpFun, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs
        · rfl
        · simp_rw [mul_assoc, ← Finset.mul_sum]; ring }
    3 (norm_samplingOpFun_le_three n)

theorem samplingOp_def (n : ℕ) (f : C(Torus1, ℂ)) (x : Torus1) :
    samplingOp n f x =
      if n = 0 then f 0
      else ((4 * (n : ℝ))⁻¹ : ℂ) *
        ∑ j ∈ Finset.range (4 * n),
          f (samplingGridNode n j) * dlvpKernel n (x - samplingGridNode n j) := by rfl

@[simp, grind =]
theorem samplingOp_zero_apply (f : C(Torus1, ℂ)) (x : Torus1) : samplingOp 0 f x = f 0 := by
  simp [samplingOp_def]

theorem samplingOp_apply {n : ℕ} (hn : 1 ≤ n) (f : C(Torus1, ℂ)) (x : Torus1) :
    samplingOp n f x =
      ((4 * (n : ℝ))⁻¹ : ℂ) *
        ∑ j ∈ Finset.range (4 * n),
          f (samplingGridNode n j) * dlvpKernel n (x - samplingGridNode n j) := by
  have hne : n ≠ 0 := by omega
  rw [samplingOp_def, ite_eq_right hne]

/-- Property (i) on characters: $V_n e_k = e_k$ whenever $n \ge 1$ and $|k| \le n$. -/
theorem samplingOp_fourier {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : |k| ≤ (n : ℤ)) :
    samplingOp n (_root_.fourier (T := 2 * Real.pi) k) =
      _root_.fourier (T := 2 * Real.pi) k := by
  ext x
  rw [samplingOp_apply hn]
  simp_rw [dlvpKernel_eq_sum_fourier hn, fourier_sub_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ Finset.Ioo (-(2 * n : ℤ)) (2 * n),
      ∑ j ∈ Finset.range (4 * n),
          ((4 * (n : ℝ))⁻¹ : ℂ) *
            (_root_.fourier (T := 2 * Real.pi) k (samplingGridNode n j) *
              ((AddCircle.valleePoussinWeight n m : ℂ) *
                (_root_.fourier (T := 2 * Real.pi) m x *
                  _root_.fourier (T := 2 * Real.pi) (-m) (samplingGridNode n j)))) =
        if m = k then _root_.fourier (T := 2 * Real.pi) k x else 0 := fun m hm ↦ by
    rw [Finset.mem_Ioo] at hm
    have hfactor :
        ∑ j ∈ Finset.range (4 * n),
            ((4 * (n : ℝ))⁻¹ : ℂ) *
              (_root_.fourier (T := 2 * Real.pi) k (samplingGridNode n j) *
                ((AddCircle.valleePoussinWeight n m : ℂ) *
                  (_root_.fourier (T := 2 * Real.pi) m x *
                    _root_.fourier (T := 2 * Real.pi) (-m) (samplingGridNode n j)))) =
          (AddCircle.valleePoussinWeight n m : ℂ) * _root_.fourier (T := 2 * Real.pi) m x *
            (((4 * (n : ℝ))⁻¹ : ℂ) *
              ∑ j ∈ Finset.range (4 * n),
                _root_.fourier (T := 2 * Real.pi) (k + -m) (samplingGridNode n j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [_root_.fourier_add]; ring
    have hkm_lt : |k + -m| < 4 * (n : ℤ) := by
      have hk' := abs_le.mp hk
      exact abs_lt.mpr ⟨by omega, by omega⟩
    rw [hfactor, sum_fourier_samplingGridNode hn hkm_lt]
    by_cases hmk : m = k
    · subst hmk
      have hkm : m + -m = 0 := by omega
      have hwt : AddCircle.valleePoussinWeight n m = 1 :=
        AddCircle.valleePoussinWeight_of_abs_le (by omega) (by exact_mod_cast hk)
      simp [hkm, hwt]
    · have hkm : k + -m ≠ 0 := by omega
      simp [hmk, hkm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hk_mem : k ∈ Finset.Ioo (-(2 * n : ℤ)) (2 * n) :=
    Finset.mem_Ioo.mpr (by have := abs_le.mp hk; omega)
  simp [hk_mem]

/-- Property (i): $V_n f = f$ for every trigonometric polynomial $f \in \mathcal{T}([-n, n])$
($n \ge 1$). -/
theorem samplingOp_reproduce {n : ℕ} (hn : 1 ≤ n) {f : C(Torus1, ℂ)}
    (hf : f ∈ AddCircle.trigPolySubspace (2 * Real.pi) n) :
    samplingOp n f = f := by
  rw [AddCircle.trigPolySubspace_def] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact samplingOp_fourier hn (abs_le.mpr hk)
  · simp
  · intro x y _ _ hx hy; rw [map_add, hx, hy]
  · intro c x _ hx; rw [map_smul, hx]

/-- Property (ii): for $n \ge 1$, the image $V_n f$ lies in $\mathcal{T}([-2n + 1, 2n - 1])$. -/
theorem samplingOp_mem_trigPolySubspace {n : ℕ} (hn : 1 ≤ n) (f : C(Torus1, ℂ)) :
    samplingOp n f ∈ AddCircle.trigPolySubspace (2 * Real.pi) (2 * n - 1) := by
  have heq :
      samplingOp n f =
        ∑ k ∈ Finset.Ioo (-(2 * n : ℤ)) (2 * n),
          (((4 * (n : ℝ))⁻¹ : ℂ) * (AddCircle.valleePoussinWeight n k : ℂ) *
            ∑ j ∈ Finset.range (4 * n),
              f (samplingGridNode n j) *
                _root_.fourier (T := 2 * Real.pi) (-k) (samplingGridNode n j)) •
            _root_.fourier (T := 2 * Real.pi) k := by
    ext x
    rw [samplingOp_apply hn, ContinuousMap.coe_sum, Finset.sum_apply]
    simp_rw [dlvpKernel_eq_sum_fourier hn, fourier_sub_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  rw [Finset.mem_Ioo] at hk
  exact AddCircle.fourier_mem_trigPolySubspace (abs_le.mpr ⟨by omega, by omega⟩)

/-- Property (iii) on the grid: $\|V_n f\|_\infty \le 3 \max_{\omega \in G_n} |f(\omega)|$ for
all $n \ge 1$ and $f \in C(\mathbb{T}, \mathbb{C})$. -/
theorem norm_samplingOp_le_three_mul_grid {n : ℕ} (hn : 1 ≤ n) (f : C(Torus1, ℂ)) :
    ‖samplingOp n f‖ ≤ 3 * (((samplingGrid n).sup fun ω ↦ ‖f ω‖₊ : ℝ≥0) : ℝ) :=
  norm_samplingOpFun_le_three_mul_grid hn f

/-- Uniform stability $\|V_n f\|_\infty \le 3 \|f\|_\infty$ for all $n \in \mathbb{N}$ and
$f \in C(\mathbb{T}, \mathbb{C})$. -/
theorem norm_samplingOp_le_three (n : ℕ) (f : C(Torus1, ℂ)) : ‖samplingOp n f‖ ≤ 3 * ‖f‖ :=
  norm_samplingOpFun_le_three n f

/-- Operator norm bound $\|V_n\| \le 3$ for all $n \in \mathbb{N}$. -/
theorem opNorm_samplingOp_le_three (n : ℕ) : ‖samplingOp n‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_samplingOp_le_three n)

/-- Property (iv): uniform convergence $V_n f \to f$ in $C(\mathbb{T}, \mathbb{C})$ as
$n \to \infty$. -/
theorem tendsto_samplingOp (f : C(Torus1, ℂ)) :
    Filter.Tendsto (fun n ↦ samplingOp n f) Filter.atTop (nhds f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf_mem : f ∈ closure (Submodule.span ℂ (Set.range (_root_.fourier (T := 2 * Real.pi))) :
      Set C(Torus1, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, _root_.span_fourier_closure_eq_top]; trivial
  obtain ⟨p, hp_span, hfp⟩ := Metric.mem_closure_iff.mp hf_mem (ε / 4) (by positivity)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp_span
  set N : ℕ := max 1 (c.support.sup Int.natAbs)
  have hp_mem :
      (c.sum fun k a ↦ a • _root_.fourier (T := 2 * Real.pi) k) ∈
        AddCircle.trigPolySubspace (2 * Real.pi) N := by
    rw [Finsupp.sum]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans (le_max_right _ _)
    exact AddCircle.fourier_mem_trigPolySubspace
      (by rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr hle)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  set p : C(Torus1, ℂ) := c.sum fun k a ↦ a • _root_.fourier (T := 2 * Real.pi) k
  have hrep : samplingOp n p = p :=
    samplingOp_reproduce hn1 (AddCircle.trigPolySubspace_mono hn hp_mem)
  rw [dist_eq_norm] at hfp ⊢
  have hdiff : samplingOp n f - f = samplingOp n (f - p) - (f - p) := by
    rw [map_sub, hrep]; abel
  calc
    ‖samplingOp n f - f‖ = ‖samplingOp n (f - p) - (f - p)‖ := by rw [hdiff]
    _ ≤ ‖samplingOp n (f - p)‖ + ‖f - p‖ := norm_sub_le _ _
    _ ≤ 3 * ‖f - p‖ + ‖f - p‖ := add_le_add (norm_samplingOp_le_three n (f - p)) le_rfl
    _ = 4 * ‖f - p‖ := by ring
    _ < 4 * (ε / 4) := by linarith
    _ = ε := by ring

/-- Property (iv) in norm form: $\lim_{n \to \infty} \|V_n f - f\|_\infty = 0$ for every
$f \in C(\mathbb{T}, \mathbb{C})$. -/
theorem tendsto_norm_samplingOp_sub (f : C(Torus1, ℂ)) :
    Filter.Tendsto (fun n ↦ ‖samplingOp n f - f‖) Filter.atTop (nhds 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_samplingOp f)

/-- Equivalent telescoping series form of Property (iv):
$V_0 f + \sum_{n=1}^N (V_n f - V_{n - 1} f) \to f$ uniformly as $N \to \infty$. -/
theorem tendsto_sum_samplingOp_diff (f : C(Torus1, ℂ)) :
    Filter.Tendsto
      (fun N ↦ samplingOp 0 f + ∑ n ∈ Finset.Icc 1 N, (samplingOp n f - samplingOp (n - 1) f))
      Filter.atTop (nhds f) := by
  have htele : ∀ N : ℕ,
      samplingOp 0 f + ∑ n ∈ Finset.Icc 1 N, (samplingOp n f - samplingOp (n - 1) f) =
        samplingOp N f := fun N ↦ by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← add_assoc, ih, Nat.add_sub_cancel,
        add_sub_cancel]
  simp_rw [htele]
  exact tendsto_samplingOp f

end SamplingOperator

/-! ### 3. Coordinatewise Tensor Operators $U^{(j)}$ and Product Operators -/

section TensorOperators

/-- Coordinate slice $t \mapsto f(x_1, \dots, x_{j-1}, t, x_{j+1}, \dots, x_d)$ of
$f \in C(\mathbb{T}^d, \mathbb{C})$. -/
def sliceFun {d : ℕ} (j : Fin d) (f : C(Torus d, ℂ)) (x : Torus d) : C(Torus1, ℂ) where
  toFun t := f (Function.update x j t)
  continuous_toFun := by
    refine f.continuous.comp (continuous_pi fun i ↦ ?_)
    by_cases h : i = j
    · subst h; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne h]; exact continuous_const

theorem sliceFun_def {d : ℕ} (j : Fin d) (f : C(Torus d, ℂ)) (x : Torus d) :
    (sliceFun j f x : Torus1 → ℂ) = fun t ↦ f (Function.update x j t) := by rfl

@[simp, grind =]
theorem sliceFun_apply {d : ℕ} (j : Fin d) (f : C(Torus d, ℂ)) (x : Torus d) (t : Torus1) :
    sliceFun j f x t = f (Function.update x j t) := by rfl

theorem norm_sliceFun_le {d : ℕ} (j : Fin d) (f : C(Torus d, ℂ)) (x : Torus d) :
    ‖sliceFun j f x‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t ↦ f.norm_coe_le_norm (Function.update x j t)

/-- Continuity of the coordinate slice map $x \mapsto \mathrm{sliceFun}_j f(x)$ from
$\mathbb{T}^d$ to $C(\mathbb{T}, \mathbb{C})$. -/
@[fun_prop]
theorem continuous_sliceFun {d : ℕ} (j : Fin d) (f : C(Torus d, ℂ)) :
    Continuous (sliceFun j f) := by
  refine UniformContinuous.continuous ?_
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have hle : dist (sliceFun j f x) (sliceFun j f y) ≤ ε / 2 := by
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have hupd : dist (Function.update x j t) (Function.update y j t) < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      by_cases hi : i = j
      · subst hi; simp [hδ]
      · simp only [Function.update_of_ne hi]
        exact (dist_le_pi_dist x y i).trans_lt hxy
    exact (huc hupd).le
  linarith

private def tensorOpFun {d : ℕ} (j : Fin d) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))
    (f : C(Torus d, ℂ)) : C(Torus d, ℂ) where
  toFun x := U (sliceFun j f x) (x j)
  continuous_toFun :=
    continuous_eval.comp ((U.continuous.comp (continuous_sliceFun j f)).prodMk (continuous_apply j))

private lemma norm_tensorOpFun_le {d : ℕ} (j : Fin d) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))
    (f : C(Torus d, ℂ)) : ‖tensorOpFun j U f‖ ≤ ‖U‖ * ‖f‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg U) (norm_nonneg f))).mpr fun x ↦
    ((U (sliceFun j f x)).norm_coe_le_norm (x j)).trans
      ((U.le_opNorm (sliceFun j f x)).trans
        (mul_le_mul_of_nonneg_left (norm_sliceFun_le j f x) (norm_nonneg U)))

/-- Coordinatewise tensor operator $U^{(j)} : C(\mathbb{T}^d, \mathbb{C}) \toL[\mathbb{C}]
C(\mathbb{T}^d, \mathbb{C})$ applying $U$ in the $j$-th variable. -/
def tensorOp {d : ℕ} (j : Fin d) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    C(Torus d, ℂ) →L[ℂ] C(Torus d, ℂ) :=
  LinearMap.mkContinuous
    { toFun := tensorOpFun j U
      map_add' := fun f g ↦ by
        ext x
        have hadd : sliceFun j (f + g) x = sliceFun j f x + sliceFun j g x := by ext t; rfl
        change U (sliceFun j (f + g) x) (x j) =
          U (sliceFun j f x) (x j) + U (sliceFun j g x) (x j)
        rw [hadd, map_add, ContinuousMap.add_apply]
      map_smul' := fun c f ↦ by
        ext x
        have hsmul : sliceFun j (c • f) x = c • sliceFun j f x := by ext t; rfl
        change U (sliceFun j (c • f) x) (x j) = c * U (sliceFun j f x) (x j)
        rw [hsmul, map_smul, ContinuousMap.smul_apply, smul_eq_mul] }
    ‖U‖ (norm_tensorOpFun_le j U)

theorem tensorOp_def {d : ℕ} (j : Fin d) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))
    (f : C(Torus d, ℂ)) :
    (tensorOp j U f : Torus d → ℂ) = fun x ↦ U (sliceFun j f x) (x j) := by rfl

@[simp, grind =]
theorem tensorOp_apply {d : ℕ} (j : Fin d) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))
    (f : C(Torus d, ℂ)) (x : Torus d) :
    tensorOp j U f x = U (sliceFun j f x) (x j) := by rfl

theorem norm_tensorOp_apply_le {d : ℕ} (j : Fin d) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))
    (f : C(Torus d, ℂ)) : ‖tensorOp j U f‖ ≤ ‖U‖ * ‖f‖ :=
  norm_tensorOpFun_le j U f

theorem opNorm_tensorOp_le {d : ℕ} (j : Fin d) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    ‖tensorOp j U‖ ≤ ‖U‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) (norm_tensorOp_apply_le j U)

theorem tensorOp_add {d : ℕ} (j : Fin d) (U V : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    tensorOp j (U + V) = tensorOp j U + tensorOp j V := by ext f x; simp

theorem tensorOp_sub {d : ℕ} (j : Fin d) (U V : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    tensorOp j (U - V) = tensorOp j U - tensorOp j V := by ext f x; simp

theorem tensorOp_smul {d : ℕ} (j : Fin d) (c : ℂ) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    tensorOp j (c • U) = c • tensorOp j U := by ext f x; simp

@[simp]
theorem tensorOp_zero {d : ℕ} (j : Fin d) :
    tensorOp j (0 : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) = 0 := by ext f x; simp

@[simp]
theorem tensorOp_id {d : ℕ} (j : Fin d) :
    tensorOp j (ContinuousLinearMap.id ℂ C(Torus1, ℂ)) =
      ContinuousLinearMap.id ℂ C(Torus d, ℂ) := by ext f x; simp

/-- Composition of coordinatewise tensor operators acting in the same coordinate. -/
theorem tensorOp_comp_same {d : ℕ} (j : Fin d) (U V : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    tensorOp j U ∘L tensorOp j V = tensorOp j (U ∘L V) := by
  ext f x
  have hslice : sliceFun j (tensorOp j V f) x = V (sliceFun j f x) := by
    ext t
    have hupd : sliceFun j f (Function.update x j t) = sliceFun j f x := by
      ext s; simp [Function.update_idem]
    simp [hupd]
  simp [hslice]

/-- Pure tensor product $(\bigotimes_{i=1}^d g_i)(x) = \prod_{i=1}^d g_i(x_i)$ in
$C(\mathbb{T}^d, \mathbb{C})$. -/
def pureTensor {d : ℕ} (g : Fin d → C(Torus1, ℂ)) : C(Torus d, ℂ) where
  toFun x := ∏ i : Fin d, g i (x i)
  continuous_toFun := by fun_prop

theorem pureTensor_def {d : ℕ} (g : Fin d → C(Torus1, ℂ)) :
    (pureTensor g : Torus d → ℂ) = fun x ↦ ∏ i : Fin d, g i (x i) := by rfl

@[simp, grind =]
theorem pureTensor_apply {d : ℕ} (g : Fin d → C(Torus1, ℂ)) (x : Torus d) :
    pureTensor g x = ∏ i : Fin d, g i (x i) := by rfl

/-- Action of a coordinatewise tensor operator $U^{(j)}$ on a pure tensor. -/
theorem tensorOp_pureTensor {d : ℕ} (j : Fin d) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))
    (g : Fin d → C(Torus1, ℂ)) :
    tensorOp j U (pureTensor g) = pureTensor (Function.update g j (U (g j))) := by
  ext x
  have hslice : sliceFun j (pureTensor g) x = (∏ i ∈ Finset.univ.erase j, g i (x i)) • g j := by
    ext t
    rw [sliceFun_apply, pureTensor_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [tensorOp_apply, hslice, map_smul, ContinuousMap.smul_apply, smul_eq_mul, pureTensor_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Action of a coordinatewise tensor operator $U^{(j)}$ on a trigonometric monomial $e_k$. -/
theorem tensorOp_trigMonomial {d : ℕ} (j : Fin d) (U : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))
    (k : Fin d → ℤ) (x : Torus d) :
    tensorOp j U (trigMonomial k) x =
      U (_root_.fourier (T := 2 * Real.pi) (k j)) (x j) *
        ∏ i ∈ Finset.univ.erase j, _root_.fourier (T := 2 * Real.pi) (k i) (x i) := by
  have hm : trigMonomial k = pureTensor (fun i ↦ _root_.fourier (T := 2 * Real.pi) (k i)) := by
    ext y; rfl
  rw [hm, tensorOp_pureTensor, pureTensor_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private def trigMonomialStarSubalgebra (d : ℕ) : StarSubalgebra ℂ C(Torus d, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (trigMonomial (d := d)))
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range (trigMonomial (d := d))) ≤
      star (Algebra.adjoin ℂ (Set.range (trigMonomial (d := d))))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    exact Algebra.subset_adjoin ⟨-k, trigMonomial_neg k⟩

private lemma trigMonomialStarSubalgebra_toSubmodule (d : ℕ) :
    (trigMonomialStarSubalgebra d).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (trigMonomial (d := d))) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, trigMonomial_zero⟩ ?_ hx
  rintro _ _ _ _ ⟨k, rfl⟩ ⟨m, rfl⟩
  exact ⟨k + m, trigMonomial_add k m⟩

private lemma trigMonomialStarSubalgebra_separatesPoints (d : ℕ) :
    (trigMonomialStarSubalgebra d).SeparatesPoints := by
  intro x y hxy
  rw [Ne, funext_iff, not_forall] at hxy
  obtain ⟨i, hi⟩ := hxy
  refine ⟨_, ⟨trigMonomial (Pi.single i 1), Algebra.subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  have heval : ∀ z : Torus d, trigMonomial (Pi.single i (1 : ℤ)) z =
      _root_.fourier (T := 2 * Real.pi) 1 (z i) := fun z ↦ by
    rw [trigMonomial_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Pi.single_eq_same]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        _root_.fourier (T := 2 * Real.pi) ((Pi.single i (1 : ℤ) : Fin d → ℤ) j) (z j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), _root_.fourier_zero]
    rw [hrest, mul_one]
  dsimp only
  rw [heval x, heval y, _root_.fourier_one, _root_.fourier_one, Ne, Circle.coe_inj]
  contrapose hi
  exact AddCircle.injective_toCircle (mul_pos two_pos Real.pi_pos).ne' hi

/-- The complex linear span of multivariate trigonometric monomials `trigMonomial` is dense in
$C(\mathbb{T}^d, \mathbb{C})$. -/
theorem span_trigMonomial_closure_eq_top (d : ℕ) :
    (Submodule.span ℂ (Set.range (trigMonomial (d := d)))).topologicalClosure = ⊤ := by
  rw [← trigMonomialStarSubalgebra_toSubmodule d]
  exact congr_arg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (trigMonomialStarSubalgebra d) (trigMonomialStarSubalgebra_separatesPoints d))

/-- Two continuous linear operators on $C(\mathbb{T}^d, \mathbb{C})$ that agree on all
trigonometric monomials are equal. -/
theorem continuousLinearMap_eq_of_eq_on_trigMonomial {d : ℕ}
    {L₁ L₂ : C(Torus d, ℂ) →L[ℂ] C(Torus d, ℂ)}
    (h : ∀ k : Fin d → ℤ, L₁ (trigMonomial k) = L₂ (trigMonomial k)) : L₁ = L₂ :=
  ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (span_trigMonomial_closure_eq_top d))
    (by rintro _ ⟨k, rfl⟩; exact h k)

/-- Coordinatewise tensor operators acting in distinct variables commute. -/
theorem tensorOp_comm {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (U V : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    tensorOp i U ∘L tensorOp j V = tensorOp j V ∘L tensorOp i U := by
  refine continuousLinearMap_eq_of_eq_on_trigMonomial fun k ↦ ?_
  have hm : trigMonomial k = pureTensor (fun r ↦ _root_.fourier (T := 2 * Real.pi) (k r)) := by
    ext x; rfl
  simp only [ContinuousLinearMap.comp_apply, hm, tensorOp_pureTensor,
    Function.update_of_ne hij, Function.update_of_ne hij.symm]
  rw [Function.update_comm hij]

private def listTensorProdOp {d : ℕ} (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))) :
    List (Fin d) → (C(Torus d, ℂ) →L[ℂ] C(Torus d, ℂ))
  | [] => ContinuousLinearMap.id ℂ C(Torus d, ℂ)
  | j :: l => tensorOp j (U j) ∘L listTensorProdOp U l

private lemma listTensorProdOp_pureTensor {d : ℕ}
    (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))) {l : List (Fin d)} (hl : l.Nodup)
    (g : Fin d → C(Torus1, ℂ)) :
    listTensorProdOp U l (pureTensor g) =
      pureTensor (fun i ↦ if i ∈ l then U i (g i) else g i) := by
  induction l with
  | nil => simp [listTensorProdOp]
  | cons j tl ih =>
    rw [List.nodup_cons] at hl
    rw [listTensorProdOp, ContinuousLinearMap.comp_apply, ih hl.2, tensorOp_pureTensor]
    congr 1; ext i t
    by_cases hij : i = j
    · subst hij; simp [hl.1]
    · simp [hij]

/-- The tensor-product operator $U_1^{(1)} \cdots U_d^{(d)}$ on $C(\mathbb{T}^d, \mathbb{C})$
associated to a family of one-dimensional operators $U_j$. -/
def tensorProdOp {d : ℕ} (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))) :
    C(Torus d, ℂ) →L[ℂ] C(Torus d, ℂ) :=
  (List.finRange d).foldr (fun j acc ↦ tensorOp j (U j) ∘L acc)
    (ContinuousLinearMap.id ℂ C(Torus d, ℂ))

theorem tensorProdOp_def {d : ℕ} (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))) :
    tensorProdOp U =
      (List.finRange d).foldr (fun j acc ↦ tensorOp j (U j) ∘L acc)
        (ContinuousLinearMap.id ℂ C(Torus d, ℂ)) := by rfl

private lemma tensorProdOp_eq_listTensorProdOp {d : ℕ}
    (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))) :
    tensorProdOp U = listTensorProdOp U (List.finRange d) := by
  have h : ∀ l : List (Fin d),
      l.foldr (fun j acc ↦ tensorOp j (U j) ∘L acc) (ContinuousLinearMap.id ℂ C(Torus d, ℂ)) =
        listTensorProdOp U l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons j tl ih => simp [listTensorProdOp, ih]
  exact h (List.finRange d)

/-- Action of a tensor-product operator on a pure tensor. -/
theorem tensorProdOp_pureTensor {d : ℕ} (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)))
    (g : Fin d → C(Torus1, ℂ)) :
    tensorProdOp U (pureTensor g) = pureTensor (fun i ↦ U i (g i)) := by
  rw [tensorProdOp_eq_listTensorProdOp, listTensorProdOp_pureTensor U (List.nodup_finRange d)]
  congr 1; ext i t; simp [List.mem_finRange]

/-- Action of a tensor-product operator on a trigonometric monomial $e_k$. -/
theorem tensorProdOp_trigMonomial {d : ℕ} (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)))
    (k : Fin d → ℤ) (x : Torus d) :
    tensorProdOp U (trigMonomial k) x =
      ∏ j : Fin d, U j (_root_.fourier (T := 2 * Real.pi) (k j)) (x j) := by
  have hm : trigMonomial k = pureTensor (fun i ↦ _root_.fourier (T := 2 * Real.pi) (k i)) := by
    ext y; rfl
  rw [hm, tensorProdOp_pureTensor, pureTensor_apply]

theorem tensorProdOp_id {d : ℕ} :
    tensorProdOp (fun _ : Fin d ↦ ContinuousLinearMap.id ℂ C(Torus1, ℂ)) =
      ContinuousLinearMap.id ℂ C(Torus d, ℂ) := by
  refine continuousLinearMap_eq_of_eq_on_trigMonomial fun k ↦ ?_
  ext x; simp [tensorProdOp_trigMonomial]

theorem tensorProdOp_comp {d : ℕ} (U V : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))) :
    tensorProdOp U ∘L tensorProdOp V = tensorProdOp (fun j ↦ U j ∘L V j) := by
  refine continuousLinearMap_eq_of_eq_on_trigMonomial fun k ↦ ?_
  have hm : trigMonomial k = pureTensor (fun i ↦ _root_.fourier (T := 2 * Real.pi) (k i)) := by
    ext y; rfl
  simp only [ContinuousLinearMap.comp_apply, hm, tensorProdOp_pureTensor]

private lemma prod_erase_update_trigMonomial {d : ℕ}
    (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ))) (j : Fin d)
    (A : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) (k : Fin d → ℤ) (x : Torus d) :
    ∏ i ∈ Finset.univ.erase j,
        Function.update U j A i (_root_.fourier (T := 2 * Real.pi) (k i)) (x i) =
      ∏ i ∈ Finset.univ.erase j, U i (_root_.fourier (T := 2 * Real.pi) (k i)) (x i) :=
  Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem tensorProdOp_update_add {d : ℕ} (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)))
    (j : Fin d) (V W : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    tensorProdOp (Function.update U j (V + W)) =
      tensorProdOp (Function.update U j V) + tensorProdOp (Function.update U j W) := by
  refine continuousLinearMap_eq_of_eq_on_trigMonomial fun k ↦ ?_
  ext x
  simp only [add_apply, ContinuousMap.add_apply, tensorProdOp_trigMonomial]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, add_apply, ContinuousMap.add_apply,
    prod_erase_update_trigMonomial, add_mul]

theorem tensorProdOp_update_sub {d : ℕ} (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)))
    (j : Fin d) (V W : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    tensorProdOp (Function.update U j (V - W)) =
      tensorProdOp (Function.update U j V) - tensorProdOp (Function.update U j W) := by
  refine continuousLinearMap_eq_of_eq_on_trigMonomial fun k ↦ ?_
  ext x
  simp only [sub_apply, ContinuousMap.sub_apply, tensorProdOp_trigMonomial]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, sub_apply, ContinuousMap.sub_apply,
    prod_erase_update_trigMonomial, sub_mul]

theorem tensorProdOp_update_smul {d : ℕ} (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)))
    (j : Fin d) (c : ℂ) (V : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    tensorProdOp (Function.update U j (c • V)) = c • tensorProdOp (Function.update U j V) := by
  refine continuousLinearMap_eq_of_eq_on_trigMonomial fun k ↦ ?_
  ext x
  simp only [smul_apply, ContinuousMap.smul_apply, smul_eq_mul, tensorProdOp_trigMonomial]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    prod_erase_update_trigMonomial, mul_assoc]

theorem tensorProdOp_update_zero {d : ℕ} (U : Fin d → (C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)))
    (j : Fin d) : tensorProdOp (Function.update U j 0) = 0 := by
  refine continuousLinearMap_eq_of_eq_on_trigMonomial fun k ↦ ?_
  ext x
  simp only [zero_apply, ContinuousMap.zero_apply, tensorProdOp_trigMonomial]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- Multivariate reproduction: $V_{n_1}^{(1)} \cdots V_{n_d}^{(d)} f = f$ for every
$f \in \mathcal{T}(\prod_{j=1}^d [-n_j, n_j])$ when $n_j \ge 1$ for all $j$. -/
theorem tensorProdOp_samplingOp_reproduce {d : ℕ} {n : Fin d → ℕ} (hn : ∀ j, 1 ≤ n j)
    {f : C(Torus d, ℂ)} (hf : f ∈ trigPolySpace (boxSpectrum n)) :
    tensorProdOp (fun j ↦ samplingOp (n j)) f = f := by
  rw [trigPolySpace_def] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, mem_boxSpectrum] at hk
    ext x
    rw [tensorProdOp_trigMonomial, trigMonomial_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [samplingOp_fourier (hn j) (by rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr (hk j))]
  · simp
  · intro x y _ _ hx hy; rw [map_add, hx, hy]
  · intro c x _ hx; rw [map_smul, hx]

private def partialGrid {d : ℕ} (n : Fin d → ℕ) (l : List (Fin d)) (x : Torus d) :
    Finset (Torus d) :=
  Fintype.piFinset fun j : Fin d ↦ if j ∈ l then samplingGrid (n j) else {x j}

private lemma norm_listTensorProdOp_samplingOp_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ j, 1 ≤ n j)
    {l : List (Fin d)} (hl : l.Nodup) (φ : C(Torus d, ℂ)) (x : Torus d) :
    ‖listTensorProdOp (fun j ↦ samplingOp (n j)) l φ x‖ ≤
      (3 : ℝ) ^ l.length * supNormOn (partialGrid n l x) φ := by
  induction l generalizing x with
  | nil =>
    simp only [listTensorProdOp, ContinuousLinearMap.id_apply, List.length_nil, pow_zero, one_mul]
    exact norm_apply_le_supNormOn (by simp [partialGrid])
  | cons j tl ih =>
    rw [List.nodup_cons] at hl
    set ψ : C(Torus d, ℂ) := listTensorProdOp (fun i ↦ samplingOp (n i)) tl φ
    have hstep :
        ‖listTensorProdOp (fun i ↦ samplingOp (n i)) (j :: tl) φ x‖ ≤
          3 * (((samplingGrid (n j)).sup fun ω ↦ ‖sliceFun j ψ x ω‖₊ : ℝ≥0) : ℝ) := by
      rw [listTensorProdOp, ContinuousLinearMap.comp_apply, tensorOp_apply]
      exact ((samplingOp (n j) (sliceFun j ψ x)).norm_coe_le_norm (x j)).trans
        (norm_samplingOp_le_three_mul_grid (hn j) (sliceFun j ψ x))
    have hsup :
        (((samplingGrid (n j)).sup fun ω ↦ ‖sliceFun j ψ x ω‖₊ : ℝ≥0) : ℝ) ≤
          (3 : ℝ) ^ tl.length * supNormOn (partialGrid n (j :: tl) x) φ := by
      have hnonneg : 0 ≤ (3 : ℝ) ^ tl.length * supNormOn (partialGrid n (j :: tl) x) φ :=
        mul_nonneg (by positivity) (supNormOn_nonneg _ _)
      let B : ℝ≥0 := ⟨(3 : ℝ) ^ tl.length * supNormOn (partialGrid n (j :: tl) x) φ, hnonneg⟩
      change (((samplingGrid (n j)).sup fun ω ↦ ‖sliceFun j ψ x ω‖₊ : ℝ≥0) : ℝ) ≤ (B : ℝ)
      rw [NNReal.coe_le_coe, Finset.sup_le_iff]
      intro ω hω
      rw [← NNReal.coe_le_coe]
      change ‖ψ (Function.update x j ω)‖ ≤
        (3 : ℝ) ^ tl.length * supNormOn (partialGrid n (j :: tl) x) φ
      have hsub : partialGrid n tl (Function.update x j ω) ⊆ partialGrid n (j :: tl) x := by
        intro y hy
        simp only [partialGrid, Fintype.mem_piFinset] at hy ⊢
        intro i
        have hyi := hy i
        by_cases hij : i = j
        · subst hij
          simp only [hl.1, ↓reduceIte, Function.update_self, Finset.mem_singleton] at hyi
          simp [hyi, hω]
        · simp only [Function.update_of_ne hij] at hyi
          by_cases hitl : i ∈ tl
          · simp only [hitl, ↓reduceIte] at hyi
            simp [List.mem_cons_of_mem j hitl, hyi]
          · simp only [hitl, ↓reduceIte] at hyi
            have hnot : i ∉ j :: tl := by simp [hij, hitl]
            simp [hnot, hyi]
      exact (ih hl.2 (Function.update x j ω)).trans
        (mul_le_mul_of_nonneg_left (supNormOn_mono hsub φ) (by positivity))
    calc
      ‖listTensorProdOp (fun i ↦ samplingOp (n i)) (j :: tl) φ x‖
          ≤ 3 * (((samplingGrid (n j)).sup fun ω ↦ ‖sliceFun j ψ x ω‖₊ : ℝ≥0) : ℝ) := hstep
      _ ≤ 3 * ((3 : ℝ) ^ tl.length * supNormOn (partialGrid n (j :: tl) x) φ) :=
        mul_le_mul_of_nonneg_left hsup (by norm_num)
      _ = (3 : ℝ) ^ (j :: tl).length * supNormOn (partialGrid n (j :: tl) x) φ := by
        simp [pow_succ, mul_assoc, mul_comm]

/-- Multivariate stability on product grids:
$\|V_{n_1}^{(1)} \cdots V_{n_d}^{(d)} \varphi\|_\infty \le 3^d \|\varphi\|_{G_{n_1} \times \cdots
\times G_{n_d}}$ whenever $n_j \ge 1$ for all $j$. -/
theorem norm_tensorProdOp_samplingOp_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ j, 1 ≤ n j)
    (φ : C(Torus d, ℂ)) :
    ‖tensorProdOp (fun j ↦ samplingOp (n j)) φ‖ ≤
      (3 : ℝ) ^ d * supNormOn (Fintype.piFinset fun j ↦ samplingGrid (n j)) φ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (supNormOn_nonneg _ _))).mpr
    fun x ↦ ?_
  rw [tensorProdOp_eq_listTensorProdOp]
  have hgrid : partialGrid n (List.finRange d) x = Fintype.piFinset fun j ↦ samplingGrid (n j) := by
    ext y; simp [partialGrid, List.mem_finRange]
  simpa [List.length_finRange, hgrid] using
    norm_listTensorProdOp_samplingOp_le hn (List.nodup_finRange d) φ x

end TensorOperators

end

end

end Papers.arxiv_2610_07679
