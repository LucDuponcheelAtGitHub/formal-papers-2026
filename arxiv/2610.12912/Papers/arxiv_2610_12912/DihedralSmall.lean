module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12912.AsymptoticCriteria

/-!
# Product Dominance of Small Dihedral Groups (`3 ≤ k ≤ 60`)

Unconditional verification under standard Lean axioms that every dihedral group `DihedralGroup k`
for `3 ≤ k ≤ 60` is product-dominant (`IsProductDominant (DihedralGroup k)`), discharging the
finite-range regime of Theorem 6.2 and the Miller–Vissuet
conjecture of Amit et al., *Product and Quotient Set Dominance in
Finite Groups* (`arXiv:2610.12912v1`).

The proof establishes a general reflection-inclusion property (`sr z ∈ quotSet A →
sr z ∈ prodSet A`) and a sharp pointwise set-difference accounting identity on `DihedralGroup k`,
reducing product dominance for every `k ≥ 3` to a Chung–Erdős union lower bound over reflection
forbiddance differences paired with closed-form cycle counts and verified bitmask lower bounds on
mixed forbiddance graphs of small order (`≤ 24`).

## Main declarations

- `sr_mem_prodSet_of_mem_quotSet`: every reflection in `quotSet A` also lies in `prodSet A`.
- `isProductDominant_dihedralGroup_of_Icc`: for all `3 ≤ k ≤ 60`,
  `IsProductDominant (DihedralGroup k)`.

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`), Section 1.1, Section 6, and Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12912

open scoped Finset

/-! ### 1. Pure `ℕ` kernel-evaluated forbiddance bounds across `3 ≤ k ≤ 60` -/

private def lbIndepList : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (vb, row) :: rest, mask =>
      if mask &&& vb == 0 then
        lbIndepList rest mask
      else if mask &&& row == 0 then
        2 * lbIndepList rest mask
      else
        lbIndepList rest mask + lbIndepList rest (mask ^^^ (mask &&& row))

private def sumRange : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | _, _, 0, _ => 0
  | _, lo, 1, f => f lo
  | 0, _, _, _ => 0
  | fuel + 1, lo, len, f =>
      let h := len / 2
      sumRange fuel lo h f + sumRange fuel (lo + h) (len - h) f

private def allRange : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | _, _, 0, _ => true
  | _, lo, 1, p => p lo
  | 0, _, _, _ => false
  | fuel + 1, lo, len, p =>
      let h := len / 2
      allRange fuel lo h p && allRange fuel (lo + h) (len - h) p

private def mkRowsAux (adj : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | v + 1 => (1 <<< v, adj v &&& ((1 <<< v) - 1)) :: mkRowsAux adj v

private def rotPQAdj (k a x : ℕ) : ℕ :=
  let y1 := (k + a - x % k) % k
  let y2 := (x + k - a) % k
  let y3 := (x + a) % k
  (1 <<< y1) ||| (1 <<< y2) ||| (1 <<< y3)

private def rotPQInitMaskAux (k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 =>
      let rest := rotPQInitMaskAux k a x
      if (x + x) % k == a then rest else rest ||| (1 <<< x)

private def srPQAdj (k d u : ℕ) : ℕ :=
  if u < k then
    let y1 := k + u
    let y2 := k + (k - u) % k
    let y3 := k + (u + d) % k
    (1 <<< y1) ||| (1 <<< y2) ||| (1 <<< y3)
  else
    let y := u - k
    let x1 := y
    let x2 := (k - y) % k
    let x3 := (y + k - d) % k
    (1 <<< x1) ||| (1 <<< x2) ||| (1 <<< x3)

private def srProdUb (k : ℕ) : ℕ :=
  if k % 2 == 1 then 3 * 7 ^ ((k - 1) / 2) else 9 * 7 ^ ((k - 2) / 2)

private def rotProdUb (k a : ℕ) : ℕ :=
  let fp := if k % 2 == 1 then 1 else if a % 2 == 0 then 2 else 0
  3 ^ ((k - fp) / 2)

private def lucasFast : ℕ → ℕ
  | 0 => 2
  | n + 1 => Nat.fib n + Nat.fib (n + 2)

private def rotDiffUb (k : ℕ) : ℕ :=
  sumRange 8 0 k (fun a =>
    let g := Nat.gcd k a
    let iQ := lucasFast (k / g) ^ g
    let lbPQ :=
      if a == 0 then 1
      else if k ≤ 14 then lbIndepList (mkRowsAux (rotPQAdj k a) k) (rotPQInitMaskAux k a k)
      else 0
    (rotProdUb k a - lbPQ) * iQ)

private def reflOffUb (k : ℕ) : ℕ :=
  k * sumRange 8 1 (k - 1) (fun d =>
    let g := Nat.gcd k d
    let ord := k / g
    let ee := lucasFast (2 * ord) ^ g
    let lbPE :=
      if k ≤ 8 || (k == 10 && ord ≤ 5) || (k == 12 && ord ≤ 3) then
        lbIndepList (mkRowsAux (srPQAdj k d) (2 * k)) ((1 <<< (2 * k)) - 1)
      else 1
    ee - lbPE)

private def checkDihedralNat (k : ℕ) : Bool :=
  let c0 := 3 ^ k - srProdUb k
  let s := k * c0
  let rUb := rotDiffUb k
  let offUb := reflOffUb k
  Nat.ble (rUb * (s + offUb) + 1) (s * s)

private theorem checkDihedralNat_3_to_9 : allRange 6 3 7 checkDihedralNat = true := rfl
private theorem checkDihedralNat_10 : checkDihedralNat 10 = true := rfl
private theorem checkDihedralNat_11 : checkDihedralNat 11 = true := rfl
private theorem checkDihedralNat_12 : checkDihedralNat 12 = true := rfl
private theorem checkDihedralNat_13_to_60 : allRange 8 13 48 checkDihedralNat = true := rfl

/-! ### 2. Soundness of the `ℕ` range combinators, bitmask lower bound, and Chung–Erdős -/

private lemma lucasFast_eq (n : ℕ) : lucasFast n = Nat.lucas n := by
  cases n with
  | zero => exact Nat.lucas_zero.symm
  | succ m => exact (Nat.lucas_succ_eq_fib_add_fib_add_two m).symm

private lemma sumRange_eq_sum_Ico (fuel lo len : ℕ) (f : ℕ → ℕ) (hlen : len ≤ 2 ^ fuel) :
    sumRange fuel lo len f = ∑ i ∈ Finset.Ico lo (lo + len), f i := by
  induction fuel generalizing lo len with
  | zero =>
    rcases len with _ | _ | len
    · simp [sumRange]
    · simp [sumRange]
    · simp at hlen
  | succ fuel ih =>
    rcases len with _ | _ | len
    · simp [sumRange]
    · simp [sumRange]
    · simp only [sumRange]
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by ring
      have hh1 : (len + 2) / 2 ≤ 2 ^ fuel := by omega
      have hh2 : len + 2 - (len + 2) / 2 ≤ 2 ^ fuel := by omega
      rw [ih lo ((len + 2) / 2) hh1, ih (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2) hh2]
      have hmid : lo + (len + 2) / 2 + (len + 2 - (len + 2) / 2) = lo + (len + 2) := by omega
      rw [hmid, Finset.sum_Ico_consecutive f (by omega) (by omega)]

private lemma allRange_true_imp (fuel lo len : ℕ) (p : ℕ → Bool)
    (h : allRange fuel lo len p = true) {k : ℕ} (hlo : lo ≤ k) (hhi : k < lo + len) :
    p k = true := by
  induction fuel generalizing lo len with
  | zero =>
    rcases len with _ | _ | len
    · omega
    · obtain rfl : k = lo := by omega
      simpa [allRange] using h
    · simp [allRange] at h
  | succ fuel ih =>
    rcases len with _ | _ | len
    · omega
    · obtain rfl : k = lo := by omega
      simpa [allRange] using h
    · simp only [allRange, Bool.and_eq_true] at h
      rcases lt_or_ge k (lo + (len + 2) / 2) with hlt | hge
      · exact ih lo ((len + 2) / 2) h.1 hlo hlt
      · exact ih (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2) h.2 hge (by omega)

private lemma checkDihedralNat_of_Icc {k : ℕ} (hk3 : 3 ≤ k) (hk60 : k ≤ 60) :
    checkDihedralNat k = true := by
  rcases lt_or_ge k 10 with hlt10 | hge10
  · exact allRange_true_imp 6 3 7 checkDihedralNat checkDihedralNat_3_to_9 hk3 (by omega)
  · rcases eq_or_lt_of_le hge10 with rfl | hgt10
    · exact checkDihedralNat_10
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt10) with rfl | hgt11
      · exact checkDihedralNat_11
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt11) with rfl | hgt12
        · exact checkDihedralNat_12
        · exact allRange_true_imp 8 13 48 checkDihedralNat checkDihedralNat_13_to_60
            (Nat.succ_le_of_lt hgt12) (by omega)

private lemma lbIndepList_cons (vb row : ℕ) (rest : List (ℕ × ℕ)) (mask : ℕ) :
    lbIndepList ((vb, row) :: rest) mask =
      if (mask &&& vb == 0) = true then
        lbIndepList rest mask
      else
        lbIndepList rest mask + lbIndepList rest (mask ^^^ (mask &&& row)) := by
  simp only [lbIndepList]
  by_cases hvb : (mask &&& vb == 0) = true
  · simp [hvb]
  · simp only [hvb]
    by_cases hrow : (mask &&& row == 0) = true
    · have hzero : mask &&& row = 0 := beq_iff_eq.mp hrow
      simp [hzero, two_mul]
    · simp [hrow]

private lemma and_one_shiftLeft_eq_zero_iff (mask m : ℕ) :
    (mask &&& (1 <<< m) == 0) = true ↔ mask.testBit m = false := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have htb := congrArg (fun x : ℕ ↦ x.testBit m) h
    simpa [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self] using htb
  · intro hfalse
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit, Nat.shiftLeft_eq, one_mul]
    by_cases him : m = i
    · subst him; simp [hfalse]
    · simp [him]

private lemma testBit_clear_row (mask adj_m m i : ℕ) (hi : i < m) :
    (mask ^^^ (mask &&& (adj_m &&& ((1 <<< m) - 1)))).testBit i =
      (mask.testBit i && !(adj_m.testBit i)) := by
  have hpow : 1 <<< m = 2 ^ m := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hpow, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
  cases mask.testBit i <;> cases adj_m.testBit i <;> rfl

private lemma lbIndepList_mkRowsAux_le_merrifieldSimmonsIndex {V : Type*} [Fintype V]
    (D : Digraph V) (n : ℕ) (e : Fin n → V) (he : Function.Injective e)
    (adj : ℕ → ℕ) (initMask : ℕ)
    (hloop : ∀ u : Fin n, initMask.testBit u.1 = true → ¬ D.Adj (e u) (e u))
    (hadj : ∀ u w : Fin n, initMask.testBit u.1 = true → initMask.testBit w.1 = true →
      w.1 < u.1 → (D.Adj (e u) (e w) ∨ D.Adj (e w) (e u)) →
      (adj u.1).testBit w.1 = true) :
    lbIndepList (mkRowsAux adj n) initMask ≤ D.merrifieldSimmonsIndex := by
  classical
  let maskSet (m : ℕ) (hm : m ≤ n) (mask : ℕ) : Finset V :=
    (Finset.univ.filter fun i : Fin m ↦ mask.testBit i.1 = true).image
      (fun i ↦ e ⟨i.1, i.2.trans_le hm⟩)
  let indepOn (S : Finset V) : Finset (Finset V) :=
    D.indepFinsets.filter (fun I ↦ I ⊆ S)
  have hstep : ∀ (m : ℕ) (hm : m ≤ n) (mask : ℕ),
      (∀ i < m, mask.testBit i = true → initMask.testBit i = true) →
      lbIndepList (mkRowsAux adj m) mask ≤ (indepOn (maskSet m hm mask)).card := by
    intro m
    induction m with
    | zero =>
      intro hm mask _
      simp only [mkRowsAux, lbIndepList]
      exact Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr
        ⟨Digraph.empty_mem_indepFinsets D, Finset.empty_subset _⟩⟩
    | succ m ih =>
      intro hm1 mask hsub
      have hm : m ≤ n := Nat.le_of_succ_le hm1
      rw [mkRowsAux, lbIndepList_cons]
      have hsub_m : ∀ i < m, mask.testBit i = true → initMask.testBit i = true :=
        fun i hi htb ↦ hsub i (Nat.lt_succ_of_lt hi) htb
      have hSm_sub : maskSet m hm mask ⊆ maskSet (m + 1) hm1 mask := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
      by_cases hvb : (mask &&& (1 <<< m) == 0) = true
      · simp only [hvb, ↓reduceIte]
        exact (ih hm mask hsub_m).trans (Finset.card_le_card fun I hI ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI).1,
            (Finset.mem_filter.mp hI).2.trans hSm_sub⟩)
      · simp only [hvb]
        have htm : mask.testBit m = true := by
          rcases Bool.eq_false_or_eq_true (mask.testBit m) with h | h
          · exact h
          · exact False.elim (hvb ((and_one_shiftLeft_eq_zero_iff mask m).mpr h))
        have hinit_m : initMask.testBit m = true := hsub m (Nat.lt_succ_self m) htm
        let row := adj m &&& ((1 <<< m) - 1)
        let mask' := mask ^^^ (mask &&& row)
        have hsub_m' : ∀ i < m, mask'.testBit i = true → initMask.testBit i = true := by
          intro i hi htb
          rw [testBit_clear_row mask (adj m) m i hi, Bool.and_eq_true] at htb
          exact hsub_m i hi htb.1
        let v : Fin n := ⟨m, hm1⟩
        have hev_notMem : ∀ mask₀ : ℕ, e v ∉ maskSet m hm mask₀ := by
          intro mask₀ hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, heq⟩
          have hidx : i.1 = m := congrArg Fin.val (he heq)
          exact i.2.ne hidx
        have hev_mem : e v ∈ maskSet (m + 1) hm1 mask :=
          Finset.mem_image.mpr ⟨⟨m, Nat.lt_succ_self m⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htm⟩, rfl⟩
        let leftSet := indepOn (maskSet m hm mask)
        let rightSet := (indepOn (maskSet m hm mask')).image (insert (e v))
        have hleft_sub : leftSet ⊆ indepOn (maskSet (m + 1) hm1 mask) := fun I hI ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI).1,
            (Finset.mem_filter.mp hI).2.trans hSm_sub⟩
        have hright_sub : rightSet ⊆ indepOn (maskSet (m + 1) hm1 mask) := by
          intro J hJ
          rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
          rcases Finset.mem_filter.mp hI with ⟨hI_ind, hI_sub⟩
          rw [Digraph.mem_indepFinsets] at hI_ind
          have hSm'_sub : maskSet m hm mask' ⊆ maskSet (m + 1) hm1 mask := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
            have htb' : mask'.testBit i.1 = true := (Finset.mem_filter.mp hi).2
            rw [testBit_clear_row mask (adj m) m i.1 i.2, Bool.and_eq_true] at htb'
            exact Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb'.1⟩, rfl⟩
          refine Finset.mem_filter.mpr ⟨?_, Finset.insert_subset hev_mem (hI_sub.trans hSm'_sub)⟩
          rw [Digraph.mem_indepFinsets]
          intro x y hx hy hadj_xy
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
          · exact hloop v hinit_m hadj_xy
          · rcases Finset.mem_image.mp (hI_sub hyI) with ⟨i, hi, rfl⟩
            have htb' : mask'.testBit i.1 = true := (Finset.mem_filter.mp hi).2
            rw [testBit_clear_row mask (adj m) m i.1 i.2, Bool.and_eq_true,
              Bool.not_eq_true'] at htb'
            have hbit := hadj v ⟨i.1, i.2.trans_le hm⟩ hinit_m
              (hsub_m i.1 i.2 htb'.1) i.2 (.inl hadj_xy)
            rw [hbit] at htb'
            exact Bool.noConfusion htb'.2
          · rcases Finset.mem_image.mp (hI_sub hxI) with ⟨i, hi, rfl⟩
            have htb' : mask'.testBit i.1 = true := (Finset.mem_filter.mp hi).2
            rw [testBit_clear_row mask (adj m) m i.1 i.2, Bool.and_eq_true,
              Bool.not_eq_true'] at htb'
            have hbit := hadj v ⟨i.1, i.2.trans_le hm⟩ hinit_m
              (hsub_m i.1 i.2 htb'.1) i.2 (.inr hadj_xy)
            rw [hbit] at htb'
            exact Bool.noConfusion htb'.2
          · exact hI_ind hxI hyI hadj_xy
        have hdisj : Disjoint leftSet rightSet := by
          refine Finset.disjoint_left.mpr fun I hI1 hI2 ↦ ?_
          rcases Finset.mem_image.mp hI2 with ⟨I', _, heq⟩
          have hmem_v : e v ∈ I := heq ▸ Finset.mem_insert_self (e v) I'
          exact hev_notMem mask ((Finset.mem_filter.mp hI1).2 hmem_v)
        have hright_card : rightSet.card = (indepOn (maskSet m hm mask')).card := by
          refine Finset.card_image_of_injOn fun I₁ hI₁ I₂ hI₂ heq ↦ ?_
          have hv1 : e v ∉ I₁ := fun hv ↦ hev_notMem mask' ((Finset.mem_filter.mp hI₁).2 hv)
          have hv2 : e v ∉ I₂ := fun hv ↦ hev_notMem mask' ((Finset.mem_filter.mp hI₂).2 hv)
          have her := congrArg (fun S : Finset V ↦ S.erase (e v)) heq
          simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using her
        calc
          lbIndepList (mkRowsAux adj m) mask + lbIndepList (mkRowsAux adj m) mask'
            ≤ leftSet.card + (indepOn (maskSet m hm mask')).card :=
              Nat.add_le_add (ih hm mask hsub_m) (ih hm mask' hsub_m')
          _ = (leftSet ∪ rightSet).card := by
              rw [← hright_card, Finset.card_union_of_disjoint hdisj]
          _ ≤ (indepOn (maskSet (m + 1) hm1 mask)).card :=
              Finset.card_le_card (Finset.union_subset hleft_sub hright_sub)
  calc
    lbIndepList (mkRowsAux adj n) initMask
      ≤ (indepOn (maskSet n le_rfl initMask)).card := hstep n le_rfl initMask fun _ _ h ↦ h
    _ ≤ D.indepFinsets.card := Finset.card_filter_le _ _
    _ = D.merrifieldSimmonsIndex := Digraph.merrifieldSimmonsIndex_def D |>.symm

private lemma chung_erdos_biUnion {ι α : Type*} [Fintype ι] [DecidableEq α] (E : ι → Finset α) :
    (∑ b : ι, (E b).card) ^ 2 ≤
      (Finset.univ.biUnion E).card * ∑ b₁ : ι, ∑ b₂ : ι, (E b₁ ∩ E b₂).card := by
  classical
  let U : Finset α := Finset.univ.biUnion E
  let m : α → ℝ := fun x ↦ ∑ b : ι, if x ∈ E b then (1 : ℝ) else 0
  have hsum1 : ∑ x ∈ U, (1 : ℝ) * m x = ∑ b : ι, ((E b).card : ℝ) := by
    simp only [one_mul, m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsub : E b ⊆ U := Finset.subset_biUnion_of_mem E (Finset.mem_univ b)
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have hsum2 : ∑ x ∈ U, m x ^ 2 = ∑ b₁ : ι, ∑ b₂ : ι, ((E b₁ ∩ E b₂).card : ℝ) := by
    have hsq : ∀ x : α, m x ^ 2 =
        ∑ b₁ : ι, ∑ b₂ : ι, if x ∈ E b₁ ∩ E b₂ then (1 : ℝ) else 0 := fun x ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      by_cases h1 : x ∈ E b₁ <;> by_cases h2 : x ∈ E b₂ <;> simp [h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    have hsub : E b₁ ∩ E b₂ ⊆ U :=
      Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem E (Finset.mem_univ b₁))
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ ↦ (1 : ℝ)) m
  rw [hsum1, hsum2] at hcs
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact_mod_cast hcs

private lemma lt_card_biUnion_of_chung_erdos {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (E : ι → Finset α) {s rUb offUb : ℕ}
    (hs : s ≤ ∑ b : ι, (E b).card)
    (hoff : ∑ b₁ : ι, ∑ b₂ ∈ Finset.univ.erase b₁, (E b₁ ∩ E b₂).card ≤ offUb)
    (hineq : rUb * (s + offUb) < s * s) :
    rUb < (Finset.univ.biUnion E).card := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hs
  let Off := ∑ b₁ : ι, ∑ b₂ ∈ Finset.univ.erase b₁, (E b₁ ∩ E b₂).card
  have hpair : ∑ b₁ : ι, ∑ b₂ : ι, (E b₁ ∩ E b₂).card = (∑ b : ι, (E b).card) + Off := by
    have hrow : ∀ b₁ : ι, ∑ b₂ : ι, (E b₁ ∩ E b₂).card =
        (E b₁).card + ∑ b₂ ∈ Finset.univ.erase b₁, (E b₁ ∩ E b₂).card := fun b₁ ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₁), Finset.inter_self]
    simp_rw [hrow, Finset.sum_add_distrib]
    rfl
  have hce := chung_erdos_biUnion E
  rw [hpair, sq, hd] at hce
  have hrs : rUb ≤ s := by nlinarith
  have hmul_d : rUb * d ≤ s * d := Nat.mul_le_mul_right d hrs
  have hmul_off : rUb * Off ≤ rUb * offUb := Nat.mul_le_mul_left rUb hoff
  have hlt1 : rUb * (s + d + Off) < (s + d) * (s + d) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right (hlt1.trans_le hce)

/-! ### 3. Reflection inclusion and pointwise difference accounting on `DihedralGroup k` -/

/-- Every reflection lying in the quotient set `quotSet A` of a subset `A ⊆ DihedralGroup k` also
lies in the product set `prodSet A`. -/
theorem sr_mem_prodSet_of_mem_quotSet {k : ℕ} {A : Finset (DihedralGroup k)} {z : ZMod k}
    (hz : DihedralGroup.sr z ∈ quotSet A) :
    DihedralGroup.sr z ∈ prodSet A := by
  rw [mem_quotSet_iff] at hz
  rcases hz with ⟨u, hu, v, hv, huv⟩
  rcases u with x | x <;> rcases v with y | y
  · simp at huv
  · rw [DihedralGroup.inv_sr] at huv
    exact huv ▸ mul_mem_prodSet hu hv
  · rw [DihedralGroup.inv_r, DihedralGroup.sr_mul_r, ← sub_eq_add_neg] at huv
    rw [← huv, ← DihedralGroup.r_mul_sr]
    exact mul_mem_prodSet hv hu
  · simp at huv

private noncomputable def reflDiffFinset (k : ℕ) [NeZero k] (b : ZMod k) :
    Finset (Finset (DihedralGroup k)) := by
  classical
  exact Finset.univ.filter fun A : Finset (DihedralGroup k) ↦
    DihedralGroup.sr b ∈ prodSet A ∧ DihedralGroup.sr b ∉ quotSet A

private lemma card_sdiff_quotSet_prodSet {k : ℕ} [NeZero k] (A : Finset (DihedralGroup k))
    [DecidablePred fun a : ZMod k ↦
      DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A] :
    (quotSet A \ prodSet A).card =
      #{a : ZMod k | DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A} := by
  symm
  refine Finset.card_bij (fun a _ ↦ DihedralGroup.r a) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ DihedralGroup.r.inj h) (fun g hg ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_sdiff.mpr ha
  · obtain ⟨hgq, hgp⟩ := Finset.mem_sdiff.mp hg
    rcases g with a | z
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgq, hgp⟩, rfl⟩
    · exact False.elim (hgp (sr_mem_prodSet_of_mem_quotSet hgq))

private lemma mqtpCount_add_biUnion_le_mptqCount_add_rotDiff (k : ℕ) [NeZero k]
    [∀ a : ZMod k, DecidablePred fun A : Finset (DihedralGroup k) ↦
      DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A] :
    mqtpCount (DihedralGroup k) +
        (Finset.univ.biUnion (reflDiffFinset k)).card ≤
      mptqCount (DihedralGroup k) +
        ∑ a : ZMod k, #{A : Finset (DihedralGroup k) |
          DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A} := by
  classical
  let U := Finset.univ.biUnion (reflDiffFinset k)
  have hpt : ∀ A : Finset (DihedralGroup k),
      (if IsMQTP A then 1 else 0) + (if A ∈ U then 1 else 0) ≤
        (if IsMPTQ A then 1 else 0) + (quotSet A \ prodSet A).card := by
    intro A
    have h1 : (prodSet A).card + (quotSet A \ prodSet A).card =
        (prodSet A ∪ quotSet A).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_self_eq_union]
    have h2 : (quotSet A).card + (prodSet A \ quotSet A).card =
        (prodSet A ∪ quotSet A).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_self_eq_union, Finset.union_comm]
    have hmemU : A ∈ U → 1 ≤ (prodSet A \ quotSet A).card := by
      intro hA
      rcases Finset.mem_biUnion.mp hA with ⟨b, _, hb⟩
      simp only [reflDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.card_pos.mpr ⟨DihedralGroup.sr b, Finset.mem_sdiff.mpr hb⟩
    rw [isMQTP_iff, isMPTQ_iff]
    by_cases hU : A ∈ U
    · have hpos := hmemU hU
      by_cases hmq : (prodSet A).card < (quotSet A).card <;>
        by_cases hmp : (quotSet A).card < (prodSet A).card <;>
        simp only [hU, hmq, hmp, ↓reduceIte] <;> omega
    · by_cases hmq : (prodSet A).card < (quotSet A).card <;>
        by_cases hmp : (quotSet A).card < (prodSet A).card <;>
        simp only [hU, hmq, hmp, ↓reduceIte] <;> omega
  have hsum := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) ↦ hpt A
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hmq_eq : (∑ A : Finset (DihedralGroup k), if IsMQTP A then 1 else 0) =
      mqtpCount (DihedralGroup k) := by
    rw [mqtpCount_def, ← Finset.card_filter]
  have hmp_eq : (∑ A : Finset (DihedralGroup k), if IsMPTQ A then 1 else 0) =
      mptqCount (DihedralGroup k) := by
    rw [mptqCount_def, ← Finset.card_filter]
  have hU_eq : (∑ A : Finset (DihedralGroup k), if A ∈ U then 1 else 0) = U.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have hrot_eq : (∑ A : Finset (DihedralGroup k), (quotSet A \ prodSet A).card) =
      ∑ a : ZMod k, #{A : Finset (DihedralGroup k) |
        DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A} := by
    have hterm : ∀ A : Finset (DihedralGroup k), (quotSet A \ prodSet A).card =
        ∑ a : ZMod k,
          if DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A then 1 else 0 :=
      fun A ↦ by rw [card_sdiff_quotSet_prodSet, Finset.card_filter]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.card_filter]
  rwa [hmq_eq, hU_eq, hmp_eq, hrot_eq] at hsum

/-! ### 4. Reflection single- and double-forbiddance bounds -/

private lemma eq_zero_or_one_of_lt_two {q : ℕ} (hq : q < 2) : q = 0 ∨ q = 1 := by omega

private lemma zmod_add_self_eq_zero {k : ℕ} [NeZero k] {z : ZMod k} (hz : z + z = 0) :
    (k % 2 = 1 → z = 0) ∧ (k % 2 = 0 → z = 0 ∨ z = ((k / 2 : ℕ) : ZMod k)) := by
  have hmod : (z.val + z.val) % k = 0 := by
    rw [← ZMod.val_add, hz, ZMod.val_zero]
  have hlt : z.val < k := ZMod.val_lt z
  have hdiv_lt : (z.val + z.val) / k < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hdm : k * ((z.val + z.val) / k) = z.val + z.val := by
    have h := Nat.div_add_mod (z.val + z.val) k
    rwa [hmod, add_zero] at h
  rcases eq_zero_or_one_of_lt_two hdiv_lt with hq0 | hq1
  · rw [hq0, mul_zero] at hdm
    have hz0 : z = 0 := (ZMod.val_eq_zero z).mp (by omega)
    exact ⟨fun _ ↦ hz0, fun _ ↦ .inl hz0⟩
  · rw [hq1, mul_one] at hdm
    refine ⟨fun hodd ↦ by omega, fun heven ↦ .inr ?_⟩
    have hvhalf : z.val = k / 2 := by omega
    rw [← ZMod.natCast_zmod_val z, hvhalf]

private lemma card_centralizer_sr_le {k : ℕ} [NeZero k] (b : ZMod k) :
    (k % 2 = 1 →
      Nat.card (Subgroup.centralizer ({DihedralGroup.sr b} : Set (DihedralGroup k))) ≤ 2) ∧
    (k % 2 = 0 →
      Nat.card (Subgroup.centralizer ({DihedralGroup.sr b} : Set (DihedralGroup k))) ≤ 4) := by
  classical
  let H := Subgroup.centralizer ({DihedralGroup.sr b} : Set (DihedralGroup k))
  have hcard : Nat.card H = (Finset.univ.filter (· ∈ H)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmem : ∀ x : DihedralGroup k, x ∈ H ↔ DihedralGroup.sr b * x = x * DihedralGroup.sr b := by
    intro x
    rw [Subgroup.mem_centralizer_iff]
    exact ⟨fun hx ↦ hx _ (Set.mem_singleton _), fun hx y hy ↦ by rcases hy with rfl; exact hx⟩
  rw [hcard]
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · have hsub : Finset.univ.filter (· ∈ H) ⊆ {DihedralGroup.r 0, DihedralGroup.sr b} := by
      intro x hx
      have hcomm := (hmem x).mp (Finset.mem_filter.mp hx).2
      rcases x with u | u
      · simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hcomm
        have hu2 : u + u = 0 := by linear_combination hcomm
        have hu0 := (zmod_add_self_eq_zero hu2).1 hodd
        simp [hu0]
      · simp only [DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq] at hcomm
        have hu2 : (u - b) + (u - b) = 0 := by linear_combination hcomm
        have hub := sub_eq_zero.mp ((zmod_add_self_eq_zero hu2).1 hodd)
        simp [hub]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · have hsub : Finset.univ.filter (· ∈ H) ⊆
        {DihedralGroup.r 0, DihedralGroup.r ((k / 2 : ℕ) : ZMod k),
          DihedralGroup.sr b, DihedralGroup.sr (b + ((k / 2 : ℕ) : ZMod k))} := by
      intro x hx
      have hcomm := (hmem x).mp (Finset.mem_filter.mp hx).2
      rcases x with u | u
      · simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hcomm
        have hu2 : u + u = 0 := by linear_combination hcomm
        rcases (zmod_add_self_eq_zero hu2).2 heven with rfl | rfl <;> simp
      · simp only [DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq] at hcomm
        have hu2 : (u - b) + (u - b) = 0 := by linear_combination hcomm
        rcases (zmod_add_self_eq_zero hu2).2 heven with h0 | hhalf
        · simp [sub_eq_zero.mp h0]
        · have hu_eq : u = b + ((k / 2 : ℕ) : ZMod k) := by linear_combination hhalf
          simp [hu_eq]
    calc
      (Finset.univ.filter (· ∈ H)).card
        ≤ ({DihedralGroup.r 0, DihedralGroup.r ((k / 2 : ℕ) : ZMod k),
            DihedralGroup.sr b, DihedralGroup.sr (b + ((k / 2 : ℕ) : ZMod k))} :
              Finset (DihedralGroup k)).card := Finset.card_le_card hsub
      _ ≤ ({DihedralGroup.r ((k / 2 : ℕ) : ZMod k), DihedralGroup.sr b,
            DihedralGroup.sr (b + ((k / 2 : ℕ) : ZMod k))} :
              Finset (DihedralGroup k)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({DihedralGroup.sr b,
            DihedralGroup.sr (b + ((k / 2 : ℕ) : ZMod k))} :
              Finset (DihedralGroup k)).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
      _ ≤ 2 + 1 + 1 := by gcongr; exact Finset.card_le_two
      _ = 4 := rfl

private lemma forbProdDigraph_sr_le_srProdUb {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (b : ZMod k) :
    (forbProdDigraph (DihedralGroup k) (DihedralGroup.sr b)).merrifieldSimmonsIndex ≤
      srProdUb k := by
  rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
  · have hcent := (card_centralizer_sr_le b).2 heven
    have h4le : 4 ≤ Fintype.card (DihedralGroup k) := by rw [DihedralGroup.card]; omega
    have hle := forbProdDigraph_merrifieldSimmonsIndex_le_of_card_centralizer_le hcent h4le
    rw [DihedralGroup.card] at hle
    have hexp : ((2 * k - 4 : ℕ) : ℝ) / 4 = (((k - 2) / 2 : ℕ) : ℝ) := by
      have h4 : 2 * k - 4 = 4 * ((k - 2) / 2) := by omega
      rw [h4]; push_cast; ring
    have hs4 : (Real.sqrt 3) ^ 4 = (9 : ℝ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hs4, hexp, Real.rpow_natCast] at hle
    have hnat : (forbProdDigraph (DihedralGroup k) (DihedralGroup.sr b)).merrifieldSimmonsIndex ≤
        9 * 7 ^ ((k - 2) / 2) := by exact_mod_cast hle
    simpa [srProdUb, heven] using hnat
  · have hcent := (card_centralizer_sr_le b).1 hodd
    have h2le : 2 ≤ Fintype.card (DihedralGroup k) := by rw [DihedralGroup.card]; omega
    have hle := forbProdDigraph_merrifieldSimmonsIndex_le_of_card_centralizer_le hcent h2le
    rw [DihedralGroup.card] at hle
    have hexp : ((2 * k - 2 : ℕ) : ℝ) / 4 = (((k - 1) / 2 : ℕ) : ℝ) := by
      have h2 : 2 * k - 2 = 4 * ((k - 1) / 2) := by omega
      rw [h2]; push_cast; ring
    rw [Real.sq_sqrt (by norm_num), hexp, Real.rpow_natCast] at hle
    have hnat : (forbProdDigraph (DihedralGroup k) (DihedralGroup.sr b)).merrifieldSimmonsIndex ≤
        3 * 7 ^ ((k - 1) / 2) := by exact_mod_cast hle
    simpa [srProdUb, hodd] using hnat

private lemma card_reflDiffFinset_ge {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (b : ZMod k) :
    3 ^ k - srProdUb k ≤ (reflDiffFinset k b).card := by
  classical
  let E := Finset.univ.filter fun A : Finset (DihedralGroup k) ↦
    DihedralGroup.sr b ∉ quotSet A
  let P := Finset.univ.filter fun A : Finset (DihedralGroup k) ↦
    DihedralGroup.sr b ∉ prodSet A
  have hPE : P ⊆ E := fun A hA ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ A, fun hq ↦
      (Finset.mem_filter.mp hA).2 (sr_mem_prodSet_of_mem_quotSet hq)⟩
  have hdiff : reflDiffFinset k b = E \ P := by
    ext A
    simp only [reflDiffFinset, E, P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Decidable.not_not]
    exact and_comm
  have hcard_add : (reflDiffFinset k b).card + P.card = E.card := by
    rw [hdiff, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hPE]
  have hE : E.card = 3 ^ k := by
    rw [← forbQuotDigraph_merrifieldSimmonsIndex_eq,
      forbQuotDigraph_merrifieldSimmonsIndex_eq_lucas, DihedralGroup.orderOf_sr, Nat.lucas_two,
      DihedralGroup.card, Nat.mul_div_right k (by decide : 0 < 2)]
  have hP : P.card ≤ srProdUb k := by
    rw [← forbProdDigraph_merrifieldSimmonsIndex_eq]
    exact forbProdDigraph_sr_le_srProdUb hk3 b
  omega

private def srQQPerm {k : ℕ} (b₁ b₂ : ZMod k) : Equiv.Perm (DihedralGroup k) where
  toFun
    | .r x => .sr (x + b₂)
    | .sr y => .r (y - b₁)
  invFun
    | .r x => .sr (x + b₁)
    | .sr y => .r (y - b₂)
  left_inv := by rintro (x | y) <;> simp
  right_inv := by rintro (x | y) <;> simp

private lemma srQQPerm_iterate {k : ℕ} (b₁ b₂ : ZMod k) (n : ℕ) :
    (∀ x : ZMod k,
      (srQQPerm b₁ b₂)^[2 * n] (.r x) = .r (x + n • (b₂ - b₁)) ∧
        (srQQPerm b₁ b₂)^[2 * n + 1] (.r x) = .sr (x + n • (b₂ - b₁) + b₂)) ∧
    (∀ y : ZMod k,
      (srQQPerm b₁ b₂)^[2 * n] (.sr y) = .sr (y + n • (b₂ - b₁)) ∧
        (srQQPerm b₁ b₂)^[2 * n + 1] (.sr y) = .r (y + n • (b₂ - b₁) - b₁)) := by
  induction n with
  | zero => simp [srQQPerm]
  | succ n ih =>
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hev : (srQQPerm b₁ b₂)^[2 * (n + 1)] (.r x) = .r (x + (n + 1) • (b₂ - b₁)) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Function.iterate_succ_apply',
          (ih.1 x).2]
        simp only [srQQPerm, Equiv.coe_fn_mk, DihedralGroup.r.injEq]
        rw [add_nsmul, one_nsmul]
        abel
      have hod : (srQQPerm b₁ b₂)^[2 * (n + 1) + 1] (.r x) =
          .sr (x + (n + 1) • (b₂ - b₁) + b₂) := by
        rw [Function.iterate_succ_apply', hev]
        rfl
      exact ⟨hev, hod⟩
    · have hev : (srQQPerm b₁ b₂)^[2 * (n + 1)] (.sr y) = .sr (y + (n + 1) • (b₂ - b₁)) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Function.iterate_succ_apply',
          (ih.2 y).2]
        simp only [srQQPerm, Equiv.coe_fn_mk, DihedralGroup.sr.injEq]
        rw [add_nsmul, one_nsmul]
        abel
      have hod : (srQQPerm b₁ b₂)^[2 * (n + 1) + 1] (.sr y) =
          .r (y + (n + 1) • (b₂ - b₁) - b₁) := by
        rw [Function.iterate_succ_apply', hev]
        rfl
      exact ⟨hev, hod⟩

private lemma addOrderOf_zmod_eq {k : ℕ} [NeZero k] (z : ZMod k) :
    addOrderOf z = k / Nat.gcd k z.val := by
  have heq : addOrderOf z = orderOf (DihedralGroup.r z) := by
    have hdvd : ∀ n : ℕ, n • z = 0 ↔ (DihedralGroup.r z) ^ n = 1 := fun n ↦ by
      rw [DihedralGroup.r_pow, ← DihedralGroup.r_zero, DihedralGroup.r.injEq, nsmul_eq_mul,
        mul_comm]
    refine Nat.dvd_antisymm ?_ ?_
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        ((hdvd _).mpr (pow_orderOf_eq_one (DihedralGroup.r z)))
    · exact orderOf_dvd_iff_pow_eq_one.mpr ((hdvd _).mp (addOrderOf_nsmul_eq_zero z))
  rw [heq, DihedralGroup.orderOf_r]

private lemma forbQQDigraph_sr_merrifieldSimmonsIndex {k : ℕ} [NeZero k] {b₁ b₂ : ZMod k}
    (_hb : b₁ ≠ b₂) :
    (forbQQDigraph (DihedralGroup k)
        (DihedralGroup.sr b₁) (DihedralGroup.sr b₂)).merrifieldSimmonsIndex
      = Nat.lucas (2 * (k / Nat.gcd k (b₂ - b₁).val)) ^ Nat.gcd k (b₂ - b₁).val := by
  let D := forbQQDigraph (DihedralGroup k) (DihedralGroup.sr b₁) (DihedralGroup.sr b₂)
  let τ := srQQPerm b₁ b₂
  have hD_loop : D.IsLoopless := by
    rw [Digraph.isLoopless_iff]
    intro u hadj
    rw [forbQQDigraph_adj, mul_inv_cancel] at hadj
    rcases hadj with h | h <;> simp [← DihedralGroup.r_zero] at h
  have hτ_loop : (Digraph.ofFun τ).IsLoopless := by
    rw [Digraph.isLoopless_iff]
    rintro (x | y) hadj <;> simp [Digraph.ofFun_adj, τ, srQQPerm] at hadj
  have hsg : D.toSimpleGraphInclusive = (Digraph.ofFun τ).toSimpleGraphInclusive := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D, forbQQDigraph_adj,
      Digraph.ofFun_adj, τ, srQQPerm, Equiv.coe_fn_mk]
    rcases u with x | x <;> rcases v with y | y
    · simp
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, DihedralGroup.inv_sr,
        DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq, DihedralGroup.inv_r,
        DihedralGroup.sr_mul_r, true_and, DihedralGroup.r.injEq]
      constructor
      · rintro ((h | h) | (h | h))
        · exact .inr (by linear_combination -h)
        · exact .inl (by linear_combination h)
        · exact .inr (by linear_combination -h)
        · exact .inl (by linear_combination h)
      · rintro (h | h)
        · exact .inl (.inr (by linear_combination h))
        · exact .inl (.inl (by linear_combination -h))
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, DihedralGroup.inv_r,
        DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq, DihedralGroup.inv_sr,
        DihedralGroup.r_mul_sr, true_and, DihedralGroup.r.injEq]
      constructor
      · rintro ((h | h) | (h | h))
        · exact .inl (by linear_combination -h)
        · exact .inr (by linear_combination h)
        · exact .inl (by linear_combination -h)
        · exact .inr (by linear_combination h)
      · rintro (h | h)
        · exact .inl (.inl (by linear_combination -h))
        · exact .inl (.inr (by linear_combination h))
    · simp
  let ord := addOrderOf (b₂ - b₁)
  have hord_eq : ord = k / Nat.gcd k (b₂ - b₁).val := addOrderOf_zmod_eq (b₂ - b₁)
  have hg_dvd : Nat.gcd k (b₂ - b₁).val ∣ k := Nat.gcd_dvd_left _ _
  have hk_pos : 0 < k := NeZero.pos k
  have hord_pos : 1 ≤ ord := by
    rw [hord_eq]
    exact Nat.div_pos (Nat.le_of_dvd hk_pos hg_dvd) (Nat.gcd_pos_of_pos_left _ hk_pos)
  have hper : ∀ u : DihedralGroup k, Function.minimalPeriod τ u = 2 * ord := by
    intro u
    have hiff : ∀ m : ℕ, Function.IsPeriodicPt τ m u ↔ 2 * ord ∣ m := by
      intro m
      rw [Function.IsPeriodicPt, Function.IsFixedPt]
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · constructor
        · intro hfix
          have hn0 : n • (b₂ - b₁) = 0 := by
            rcases u with x | y
            · have h := (srQQPerm_iterate b₁ b₂ n).1 x |>.1.symm.trans hfix
              exact add_eq_left.mp (DihedralGroup.r.inj h)
            · have h := (srQQPerm_iterate b₁ b₂ n).2 y |>.1.symm.trans hfix
              exact add_eq_left.mp (DihedralGroup.sr.inj h)
          exact mul_dvd_mul_left 2 (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn0)
        · rintro ⟨c, hc⟩
          have hn : n = ord * c :=
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hc, mul_assoc])
          have hn0 : n • (b₂ - b₁) = 0 :=
            addOrderOf_dvd_iff_nsmul_eq_zero.mp ⟨c, hn⟩
          rcases u with x | y
          · rw [(srQQPerm_iterate b₁ b₂ n).1 x |>.1, hn0, add_zero]
          · rw [(srQQPerm_iterate b₁ b₂ n).2 y |>.1, hn0, add_zero]
      · constructor
        · intro hfix
          rcases u with x | y
          · have h := (srQQPerm_iterate b₁ b₂ n).1 x |>.2.symm.trans hfix
            simp at h
          · have h := (srQQPerm_iterate b₁ b₂ n).2 y |>.2.symm.trans hfix
            simp at h
        · rintro ⟨c, hc⟩
          have hmod : (2 * n + 1) % 2 = (2 * (ord * c)) % 2 := by rw [← mul_assoc, ← hc]
          omega
    refine Nat.dvd_antisymm ?_ ?_
    · exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ((hiff (2 * ord)).mpr dvd_rfl)
    · exact (hiff _).mp (Function.isPeriodicPt_minimalPeriod τ u)
  rw [show D.merrifieldSimmonsIndex = _ by
    rw [hD_loop.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive, hsg,
      ← hτ_loop.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive,
      Digraph.ofFun_merrifieldSimmonsIndex_of_forall_minimalPeriod_eq τ (by omega) hper]]
  have hdiv_eq : Fintype.card (DihedralGroup k) / (2 * ord) = Nat.gcd k (b₂ - b₁).val := by
    rw [DihedralGroup.card, Nat.mul_div_mul_left _ _ (by decide : 0 < 2), hord_eq]
    have hmul := Nat.div_mul_cancel hg_dvd
    have hq_pos : 0 < k / Nat.gcd k (b₂ - b₁).val := by
      rw [← hord_eq]; omega
    exact Nat.eq_of_mul_eq_mul_left hq_pos (by
      rw [mul_comm, Nat.div_mul_cancel ⟨Nat.gcd k (b₂ - b₁).val, hmul.symm⟩, hmul])
  rw [hdiv_eq, hord_eq]

private def shiftMulEquiv {k : ℕ} (c : ZMod k) : DihedralGroup k ≃* DihedralGroup k where
  toFun
    | .r x => .r x
    | .sr y => .sr (y + c)
  invFun
    | .r x => .r x
    | .sr y => .sr (y - c)
  left_inv := by rintro (x | y) <;> simp
  right_inv := by rintro (x | y) <;> simp
  map_mul' := by rintro (x₁ | x₁) (x₂ | x₂) <;> simp <;> abel

private lemma forbPQDigraph_mulEquiv_eq {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) (g h : G) :
    (forbPQDigraph G g h).merrifieldSimmonsIndex =
      (forbPQDigraph H (e g) (e h)).merrifieldSimmonsIndex := by
  refine Digraph.Iso.merrifieldSimmonsIndex_eq
    { toEquiv := e.toEquiv
      map_rel_iff' := ?_ }
  intro x y
  change (forbPQDigraph H (e g) (e h)).Adj (e x) (e y) ↔ (forbPQDigraph G g h).Adj x y
  simp only [forbPQDigraph_adj, ← map_inv, ← map_mul, e.injective.eq_iff]

private lemma lbIndep_le_forbPQDigraph_sr {k d : ℕ} [NeZero k] (hdk : d < k) :
    lbIndepList (mkRowsAux (srPQAdj k d) (2 * k)) ((1 <<< (2 * k)) - 1) ≤
      (forbPQDigraph (DihedralGroup k) (DihedralGroup.sr 0)
        (DihedralGroup.sr (d : ZMod k))).merrifieldSimmonsIndex := by
  let D := forbPQDigraph (DihedralGroup k) (DihedralGroup.sr 0) (DihedralGroup.sr (d : ZMod k))
  let emb : Fin (2 * k) → DihedralGroup k := fun u ↦
    if u.1 < k then .r (u.1 : ZMod k) else .sr ((u.1 - k : ℕ) : ZMod k)
  have hemb_inj : Function.Injective emb := by
    intro u₁ u₂ heq
    ext
    by_cases h1 : u₁.1 < k <;> by_cases h2 : u₂.1 < k <;>
      simp only [emb, h1, h2, ↓reduceIte] at heq
    · have hv := congrArg ZMod.val (DihedralGroup.r.inj heq)
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    · simp at heq
    · simp at heq
    · have hv := congrArg ZMod.val (DihedralGroup.sr.inj heq)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
  refine lbIndepList_mkRowsAux_le_merrifieldSimmonsIndex D (2 * k) emb hemb_inj (srPQAdj k d)
    ((1 <<< (2 * k)) - 1) ?_ ?_
  · intro u _ hadj
    dsimp only [D] at hadj
    rw [forbPQDigraph_adj, mul_inv_cancel] at hadj
    by_cases hu : u.1 < k <;> simp [emb, hu, ← DihedralGroup.r_zero] at hadj
  · intro u w _ _ hwu hadj
    dsimp only [D] at hadj
    have hor_bit : ∀ a b c i : ℕ, (i = a ∨ i = b ∨ i = c) →
        (((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)).testBit i) = true := by
      rintro a b c i (rfl | rfl | rfl) <;>
        simp [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
    by_cases hu : u.1 < k <;> by_cases hw : w.1 < k
    · simp [emb, hu, hw] at hadj
    · omega
    · have hy_lt : u.1 - k < k := by omega
      simp only [srPQAdj, show ¬ u.1 < k by omega, ↓reduceIte]
      apply hor_bit
      simp only [emb, hu, hw, ↓reduceIte, forbPQDigraph_adj, DihedralGroup.sr_mul_r,
        DihedralGroup.inv_r, ← sub_eq_add_neg, DihedralGroup.sr.injEq, DihedralGroup.r_mul_sr,
        DihedralGroup.inv_sr] at hadj
      set y := u.1 - k
      rcases hadj with (h0 | hd_eq) | (h0 | hd_eq)
      · right; left
        have hv : ((y + w.1 : ℕ) : ZMod k) = 0 := by push_cast; exact h0
        have hmod : (y + w.1) % k = 0 := by
          rw [← ZMod.val_natCast, hv, ZMod.val_zero]
        have hq : (y + w.1) / k < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hdm : k * ((y + w.1) / k) = y + w.1 := by
          have h := Nat.div_add_mod (y + w.1) k
          rwa [hmod, add_zero] at h
        rcases eq_zero_or_one_of_lt_two hq with hq0 | hq1
        · rw [hq0, mul_zero] at hdm
          have hy0 : y = 0 := by omega
          have hw0 : w.1 = 0 := by omega
          rw [hy0, hw0, Nat.sub_zero, Nat.mod_self]
        · rw [hq1, mul_one] at hdm
          have hwy : w.1 = k - y := by omega
          rw [hwy, Nat.mod_eq_of_lt (by omega)]
      · right; right
        have hv : ((y + k - d : ℕ) : ZMod k) = (w.1 : ZMod k) := by
          have hk0 : (k : ZMod k) = 0 := ZMod.natCast_self k
          rw [Nat.cast_sub (by omega : d ≤ y + k), Nat.cast_add, hk0, add_zero]
          linear_combination hd_eq
        rw [← ZMod.val_natCast k (y + k - d), hv, ZMod.val_natCast_of_lt hw]
      · left
        have hyw : (y : ZMod k) = (w.1 : ZMod k) := sub_eq_zero.mp h0
        have hv := congrArg ZMod.val hyw
        rwa [ZMod.val_natCast_of_lt hy_lt, ZMod.val_natCast_of_lt hw, eq_comm] at hv
      · right; right
        have hv : ((y + k - d : ℕ) : ZMod k) = (w.1 : ZMod k) := by
          have hk0 : (k : ZMod k) = 0 := ZMod.natCast_self k
          rw [Nat.cast_sub (by omega : d ≤ y + k), Nat.cast_add, hk0, add_zero]
          linear_combination hd_eq
        rw [← ZMod.val_natCast k (y + k - d), hv, ZMod.val_natCast_of_lt hw]
    · simp [emb, hu, hw] at hadj

private lemma sum_offDiag_reflDiffFinset_le {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (hk60 : k ≤ 60) :
    ∑ b₁ : ZMod k, ∑ b₂ ∈ Finset.univ.erase b₁,
        (reflDiffFinset k b₁ ∩ reflDiffFinset k b₂).card ≤ reflOffUb k := by
  classical
  let termNat (d : ℕ) : ℕ :=
    let g := Nat.gcd k d
    let ord := k / g
    let ee := lucasFast (2 * ord) ^ g
    let lbPE :=
      if k ≤ 8 || (k == 10 && ord ≤ 5) || (k == 12 && ord ≤ 3) then
        lbIndepList (mkRowsAux (srPQAdj k d) (2 * k)) ((1 <<< (2 * k)) - 1)
      else 1
    ee - lbPE
  have hterm_le : ∀ (b₁ b₂ : ZMod k), b₁ ≠ b₂ →
      (reflDiffFinset k b₁ ∩ reflDiffFinset k b₂).card ≤ termNat (b₂ - b₁).val := by
    intro b₁ b₂ hne
    set d := (b₂ - b₁).val
    have hd_lt : d < k := ZMod.val_lt _
    let EE := Finset.univ.filter fun A : Finset (DihedralGroup k) ↦
      DihedralGroup.sr b₁ ∉ quotSet A ∧ DihedralGroup.sr b₂ ∉ quotSet A
    let PE := Finset.univ.filter fun A : Finset (DihedralGroup k) ↦
      DihedralGroup.sr b₁ ∉ prodSet A ∧ DihedralGroup.sr b₂ ∉ quotSet A
    have hPE_sub : PE ⊆ EE := fun A hA ↦ by
      rcases (Finset.mem_filter.mp hA).2 with ⟨hp1, hq2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ A,
        fun hq1 ↦ hp1 (sr_mem_prodSet_of_mem_quotSet hq1), hq2⟩
    have hinter_sub : reflDiffFinset k b₁ ∩ reflDiffFinset k b₂ ⊆ EE \ PE := by
      intro A hA
      simp only [reflDiffFinset, EE, PE, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and] at hA ⊢
      tauto
    have hcard_sdiff : (EE \ PE).card + PE.card = EE.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hPE_sub]
    have hEE_eq : EE.card = lucasFast (2 * (k / Nat.gcd k d)) ^ Nat.gcd k d := by
      rw [← forbQQDigraph_merrifieldSimmonsIndex_eq, forbQQDigraph_sr_merrifieldSimmonsIndex hne,
        lucasFast_eq]
    have hPE_eq : PE.card =
        (forbPQDigraph (DihedralGroup k) (DihedralGroup.sr 0)
          (DihedralGroup.sr (d : ZMod k))).merrifieldSimmonsIndex := by
      have h1 : shiftMulEquiv b₁ (DihedralGroup.sr 0) = DihedralGroup.sr b₁ := by
        simp [shiftMulEquiv]
      have h2 : shiftMulEquiv b₁ (DihedralGroup.sr (d : ZMod k)) = DihedralGroup.sr b₂ := by
        simp only [shiftMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, DihedralGroup.sr.injEq]
        rw [ZMod.natCast_zmod_val (b₂ - b₁), sub_add_cancel]
      rw [← forbPQDigraph_merrifieldSimmonsIndex_eq, ← h1, ← h2,
        ← forbPQDigraph_mulEquiv_eq (shiftMulEquiv b₁)]
    have hPE_lb : (if k ≤ 8 || (k == 10 && k / Nat.gcd k d ≤ 5) ||
          (k == 12 && k / Nat.gcd k d ≤ 3) then
          lbIndepList (mkRowsAux (srPQAdj k d) (2 * k)) ((1 <<< (2 * k)) - 1)
        else 1) ≤ PE.card := by
      rw [hPE_eq]
      split_ifs
      · exact lbIndep_le_forbPQDigraph_sr hd_lt
      · exact Digraph.one_le_merrifieldSimmonsIndex _
    have hle1 : (reflDiffFinset k b₁ ∩ reflDiffFinset k b₂).card ≤ (EE \ PE).card :=
      Finset.card_le_card hinter_sub
    dsimp only [termNat]
    omega
  have hrow_le : ∀ b₁ : ZMod k,
      ∑ b₂ ∈ Finset.univ.erase b₁, (reflDiffFinset k b₁ ∩ reflDiffFinset k b₂).card ≤
        ∑ d ∈ Finset.Ico 1 k, termNat d := by
    intro b₁
    calc
      ∑ b₂ ∈ Finset.univ.erase b₁, (reflDiffFinset k b₁ ∩ reflDiffFinset k b₂).card
        ≤ ∑ b₂ ∈ Finset.univ.erase b₁, termNat (b₂ - b₁).val :=
          Finset.sum_le_sum fun b₂ hb₂ ↦ hterm_le b₁ b₂ (Finset.ne_of_mem_erase hb₂).symm
      _ = ∑ d ∈ Finset.Ico 1 k, termNat d := by
          refine Finset.sum_bij (fun b₂ _ ↦ (b₂ - b₁).val) (fun b₂ hb₂ ↦ ?_)
            (fun x₁ _ x₂ _ heq ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
          · have hne0 : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb₂)
            exact Finset.mem_Ico.mpr
              ⟨Nat.pos_of_ne_zero fun h0 ↦ hne0 ((ZMod.val_eq_zero (b₂ - b₁)).mp h0),
                ZMod.val_lt _⟩
          · exact sub_left_injective (ZMod.val_injective k heq)
          · obtain ⟨hd1, hdk⟩ := Finset.mem_Ico.mp hd
            refine ⟨b₁ + (d : ZMod k), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · intro heq
              have hd0 : (d : ZMod k) = 0 := add_eq_left.mp heq
              have hv := congrArg ZMod.val hd0
              rw [ZMod.val_natCast_of_lt hdk, ZMod.val_zero] at hv
              omega
            · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hdk]
  have hrefl_eq : reflOffUb k = k * ∑ d ∈ Finset.Ico 1 k, termNat d := by
    unfold reflOffUb
    rw [sumRange_eq_sum_Ico 8 1 (k - 1) termNat (by omega),
      show 1 + (k - 1) = k by omega]
  rw [hrefl_eq]
  calc
    ∑ b₁ : ZMod k, ∑ b₂ ∈ Finset.univ.erase b₁,
        (reflDiffFinset k b₁ ∩ reflDiffFinset k b₂).card
      ≤ ∑ _b₁ : ZMod k, ∑ d ∈ Finset.Ico 1 k, termNat d :=
        Finset.sum_le_sum fun b₁ _ ↦ hrow_le b₁
    _ = k * ∑ d ∈ Finset.Ico 1 k, termNat d := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-! ### 5. Rotation decomposition, upper bound `rotDiffUb`, and main theorem -/

private def mkDihedralSet {k : ℕ} (S₀ S₁ : Finset (ZMod k)) : Finset (DihedralGroup k) :=
  S₀.map ⟨DihedralGroup.r, fun _ _ h ↦ DihedralGroup.r.inj h⟩ ∪
    S₁.map ⟨DihedralGroup.sr, fun _ _ h ↦ DihedralGroup.sr.inj h⟩

private lemma r_mem_mkDihedralSet {k : ℕ} {S₀ S₁ : Finset (ZMod k)} {x : ZMod k} :
    DihedralGroup.r x ∈ mkDihedralSet S₀ S₁ ↔ x ∈ S₀ := by
  simp only [mkDihedralSet, Finset.mem_union, Finset.mem_map]
  exact ⟨fun h ↦ h.elim (fun ⟨a, ha, he⟩ ↦ DihedralGroup.r.inj he ▸ ha)
    (fun ⟨a, _, he⟩ ↦ absurd (he : DihedralGroup.sr a = DihedralGroup.r x) (by simp)),
    fun hx ↦ .inl ⟨x, hx, rfl⟩⟩

private lemma sr_mem_mkDihedralSet {k : ℕ} {S₀ S₁ : Finset (ZMod k)} {y : ZMod k} :
    DihedralGroup.sr y ∈ mkDihedralSet S₀ S₁ ↔ y ∈ S₁ := by
  simp only [mkDihedralSet, Finset.mem_union, Finset.mem_map]
  exact ⟨fun h ↦ h.elim
    (fun ⟨a, _, he⟩ ↦ absurd (he : DihedralGroup.r a = DihedralGroup.sr y) (by simp))
    (fun ⟨a, ha, he⟩ ↦ DihedralGroup.sr.inj he ▸ ha),
    fun hy ↦ .inr ⟨y, hy, rfl⟩⟩

private lemma r_mem_prodSet_mkDihedralSet {k : ℕ} (S₀ S₁ : Finset (ZMod k)) (a : ZMod k) :
    DihedralGroup.r a ∈ prodSet (mkDihedralSet S₀ S₁) ↔
      a ∈ sumSet S₀ ∨ a ∈ diffSet S₁ := by
  rw [mem_prodSet_iff, mem_sumSet_iff, mem_diffSet_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rcases u with x | x <;> rcases v with y | y
    · exact .inl ⟨x, r_mem_mkDihedralSet.mp hu, y, r_mem_mkDihedralSet.mp hv,
        DihedralGroup.r.inj huv⟩
    · simp at huv
    · simp at huv
    · exact .inr ⟨y, sr_mem_mkDihedralSet.mp hv, x, sr_mem_mkDihedralSet.mp hu,
        DihedralGroup.r.inj huv⟩
  · rintro (⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩)
    · exact ⟨.r x, r_mem_mkDihedralSet.mpr hx, .r y, r_mem_mkDihedralSet.mpr hy,
        congrArg DihedralGroup.r hxy⟩
    · exact ⟨.sr y, sr_mem_mkDihedralSet.mpr hy, .sr x, sr_mem_mkDihedralSet.mpr hx,
        congrArg DihedralGroup.r hxy⟩

private lemma r_mem_quotSet_mkDihedralSet {k : ℕ} (S₀ S₁ : Finset (ZMod k)) (a : ZMod k) :
    DihedralGroup.r a ∈ quotSet (mkDihedralSet S₀ S₁) ↔
      a ∈ diffSet S₀ ∨ a ∈ diffSet S₁ := by
  rw [mem_quotSet_iff, mem_diffSet_iff, mem_diffSet_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rcases u with x | x <;> rcases v with y | y
    · rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, ← sub_eq_add_neg] at huv
      exact .inl ⟨x, r_mem_mkDihedralSet.mp hu, y, r_mem_mkDihedralSet.mp hv,
        DihedralGroup.r.inj huv⟩
    · simp at huv
    · simp at huv
    · rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr] at huv
      exact .inr ⟨y, sr_mem_mkDihedralSet.mp hv, x, sr_mem_mkDihedralSet.mp hu,
        DihedralGroup.r.inj huv⟩
  · rintro (⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩)
    · refine ⟨.r x, r_mem_mkDihedralSet.mpr hx, .r y, r_mem_mkDihedralSet.mpr hy, ?_⟩
      rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, ← sub_eq_add_neg, hxy]
    · refine ⟨.sr y, sr_mem_mkDihedralSet.mpr hy, .sr x, sr_mem_mkDihedralSet.mpr hx, ?_⟩
      rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, hxy]

private lemma card_rot_quot_not_prod_eq_mul {k : ℕ} [NeZero k] (a : ZMod k)
    [DecidablePred fun A : Finset (DihedralGroup k) ↦
      DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A]
    [DecidablePred fun S₀ : Finset (ZMod k) ↦ a ∈ diffSet S₀ ∧ a ∉ sumSet S₀]
    [DecidablePred fun S₁ : Finset (ZMod k) ↦ a ∉ diffSet S₁] :
    #{A : Finset (DihedralGroup k) |
        DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A} =
      #{S₀ : Finset (ZMod k) | a ∈ diffSet S₀ ∧ a ∉ sumSet S₀} *
        #{S₁ : Finset (ZMod k) | a ∉ diffSet S₁} := by
  let L := Finset.univ.filter fun S₀ : Finset (ZMod k) ↦ a ∈ diffSet S₀ ∧ a ∉ sumSet S₀
  let R := Finset.univ.filter fun S₁ : Finset (ZMod k) ↦ a ∉ diffSet S₁
  rw [← Finset.card_product L R]
  symm
  refine Finset.card_bij (fun p _ ↦ mkDihedralSet p.1 p.2) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ heq ↦ ?_) (fun A hA ↦ ?_)
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [r_mem_quotSet_mkDihedralSet]; exact .inl h1.1
    · rw [r_mem_prodSet_mkDihedralSet]; tauto
  · refine Prod.ext (Finset.ext fun x ↦ ?_) (Finset.ext fun y ↦ ?_)
    · rw [← r_mem_mkDihedralSet (S₁ := p₁.2), heq, r_mem_mkDihedralSet]
    · rw [← sr_mem_mkDihedralSet (S₀ := p₁.1), heq, sr_mem_mkDihedralSet]
  · let S₀ := Finset.univ.filter fun x : ZMod k ↦ DihedralGroup.r x ∈ A
    let S₁ := Finset.univ.filter fun y : ZMod k ↦ DihedralGroup.sr y ∈ A
    have hmk : mkDihedralSet S₀ S₁ = A := by
      ext g; rcases g with x | y <;> simp [r_mem_mkDihedralSet, sr_mem_mkDihedralSet, S₀, S₁]
    have hA' := (Finset.mem_filter.mp hA).2
    rw [← hmk, r_mem_quotSet_mkDihedralSet, r_mem_prodSet_mkDihedralSet] at hA'
    refine ⟨(S₀, S₁), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩⟩, hmk⟩

private lemma ofAdd_mem_prodSet_map {k : ℕ} (S : Finset (ZMod k)) (a : ZMod k) :
    Multiplicative.ofAdd a ∈ prodSet (S.map Multiplicative.ofAdd.toEmbedding) ↔ a ∈ sumSet S := by
  simp only [mem_prodSet_iff, Finset.mem_map, Equiv.coe_toEmbedding, mem_sumSet_iff]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
      ⟨x, hx, y, hy, Multiplicative.ofAdd.injective h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by rw [← ofAdd_add, h]⟩⟩

private lemma ofAdd_mem_quotSet_map {k : ℕ} (S : Finset (ZMod k)) (a : ZMod k) :
    Multiplicative.ofAdd a ∈ quotSet (S.map Multiplicative.ofAdd.toEmbedding) ↔ a ∈ diffSet S := by
  simp only [mem_quotSet_iff, Finset.mem_map, Equiv.coe_toEmbedding, mem_diffSet_iff]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
      ⟨x, hx, y, hy, by simpa [sub_eq_add_neg] using Multiplicative.ofAdd.injective h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦
      ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, h]⟩⟩

private lemma card_notMem_diffSet_eq {k : ℕ} [NeZero k] (a : ZMod k)
    [DecidablePred fun S : Finset (ZMod k) ↦ a ∉ diffSet S] :
    #{S : Finset (ZMod k) | a ∉ diffSet S} =
      lucasFast (k / Nat.gcd k a.val) ^ Nat.gcd k a.val := by
  classical
  have hbij : #{S : Finset (ZMod k) | a ∉ diffSet S} =
      #{B : Finset (Multiplicative (ZMod k)) | Multiplicative.ofAdd a ∉ quotSet B} := by
    refine Finset.card_bij (fun S _ ↦ S.map Multiplicative.ofAdd.toEmbedding)
      (fun S hS ↦ ?_) (fun S₁ _ S₂ _ heq ↦ ?_) (fun B hB ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rwa [ofAdd_mem_quotSet_map]
    · ext x
      have hm := congrArg (fun T ↦ Multiplicative.ofAdd x ∈ T) heq
      simpa using hm
    · let S := B.map Multiplicative.toAdd.toEmbedding
      have hmap : S.map Multiplicative.ofAdd.toEmbedding = B := by ext g; simp [S]
      refine ⟨S, ?_, hmap⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      rwa [← ofAdd_mem_quotSet_map, hmap]
  have hord : orderOf (Multiplicative.ofAdd a) = k / Nat.gcd k a.val := by
    rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_zmod_eq]
  have hg_dvd : Nat.gcd k a.val ∣ k := Nat.gcd_dvd_left _ _
  have hk_pos : 0 < k := NeZero.pos k
  have hdiv : Fintype.card (Multiplicative (ZMod k)) / orderOf (Multiplicative.ofAdd a) =
      Nat.gcd k a.val := by
    rw [Fintype.card_multiplicative, ZMod.card, hord]
    have hmul := Nat.div_mul_cancel hg_dvd
    have hq_pos : 0 < k / Nat.gcd k a.val :=
      Nat.div_pos (Nat.le_of_dvd hk_pos hg_dvd) (Nat.gcd_pos_of_pos_left _ hk_pos)
    exact Nat.eq_of_mul_eq_mul_left hq_pos (by
      rw [mul_comm, Nat.div_mul_cancel ⟨Nat.gcd k a.val, hmul.symm⟩, hmul])
  rw [hbij, ← forbQuotDigraph_merrifieldSimmonsIndex_eq,
    forbQuotDigraph_merrifieldSimmonsIndex_eq_lucas, hdiv, hord, lucasFast_eq]

private lemma forbProdDigraph_zmod_le_rotProdUb {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (a : ZMod k) :
    (forbProdDigraph (Multiplicative (ZMod k)) (Multiplicative.ofAdd a)).merrifieldSimmonsIndex ≤
      rotProdUb k a.val := by
  classical
  have hmem_c : Multiplicative.ofAdd a ∈ Subgroup.center (Multiplicative (ZMod k)) :=
    Subgroup.mem_center_iff.mpr fun x ↦ mul_comm x _
  rw [forbProdDigraph_merrifieldSimmonsIndex_of_mem_center hmem_c,
    Fintype.card_multiplicative, ZMod.card]
  let fp := if k % 2 == 1 then 1 else if a.val % 2 == 0 then 2 else 0
  suffices hfp : fp ≤ squareRootCount (Multiplicative (ZMod k)) (Multiplicative.ofAdd a) by
    dsimp only [rotProdUb]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.sub_le_sub_left hfp k))
  rw [squareRootCount_def, Finset.filter_congr_decidable]
  have hsq_iff : ∀ z : ZMod k, (Multiplicative.ofAdd z) ^ 2 = Multiplicative.ofAdd a ↔
      z + z = a := fun z ↦ by
    rw [sq, ← ofAdd_add, EmbeddingLike.apply_eq_iff_eq]
  rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
  · by_cases ha_ev : a.val % 2 = 0
    · have hfp_eq : fp = 2 := by simp [fp, heven, ha_ev]
      rw [hfp_eq]
      let x₁ : ZMod k := ((a.val / 2 : ℕ) : ZMod k)
      let x₂ : ZMod k := ((a.val / 2 + k / 2 : ℕ) : ZMod k)
      have hal : a.val < k := ZMod.val_lt a
      have hx_ne : Multiplicative.ofAdd x₁ ≠ Multiplicative.ofAdd x₂ := by
        intro heq
        have hv := congrArg ZMod.val (Multiplicative.ofAdd.injective heq)
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      have hx₁_sq : x₁ + x₁ = a := by
        have h2 : a.val / 2 + a.val / 2 = a.val := by omega
        dsimp only [x₁]
        rw [← Nat.cast_add, h2, ZMod.natCast_zmod_val]
      have hx₂_sq : x₂ + x₂ = a := by
        have h2 : (a.val / 2 + k / 2) + (a.val / 2 + k / 2) = a.val + k := by omega
        dsimp only [x₂]
        rw [← Nat.cast_add, h2, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      have hsub : ({Multiplicative.ofAdd x₁, Multiplicative.ofAdd x₂} :
          Finset (Multiplicative (ZMod k))) ⊆
          Finset.univ.filter (fun x ↦ x ^ 2 = Multiplicative.ofAdd a) := by
        intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hg with rfl | rfl
        · exact (hsq_iff x₁).mpr hx₁_sq
        · exact (hsq_iff x₂).mpr hx₂_sq
      simpa [Finset.card_pair hx_ne] using Finset.card_le_card hsub
    · have hfp_eq : fp = 0 := by simp [fp, heven, ha_ev]
      rw [hfp_eq]
      exact Nat.zero_le _
  · have hfp_eq : fp = 1 := by simp [fp, hodd]
    rw [hfp_eq]
    let m : ℕ := (a.val + if a.val % 2 = 0 then 0 else k) / 2
    let x₀ : ZMod k := (m : ZMod k)
    have hx₀_sq : x₀ + x₀ = a := by
      by_cases ha_ev : a.val % 2 = 0
      · have hm2 : m + m = a.val := by dsimp only [m]; simp only [ha_ev, ↓reduceIte]; omega
        dsimp only [x₀]
        rw [← Nat.cast_add, hm2, ZMod.natCast_zmod_val]
      · have hm2 : m + m = a.val + k := by dsimp only [m]; simp only [ha_ev, ↓reduceIte]; omega
        dsimp only [x₀]
        rw [← Nat.cast_add, hm2, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
    exact Finset.card_pos.mpr ⟨Multiplicative.ofAdd x₀,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsq_iff x₀).mpr hx₀_sq⟩⟩

private lemma rotPQInitMaskAux_testBit (k a m : ℕ) :
    (∀ j, m ≤ j → (rotPQInitMaskAux k a m).testBit j = false) ∧
      (∀ i < m, (rotPQInitMaskAux k a m).testBit i = !((i + i) % k == a)) := by
  induction m with
  | zero => simp [rotPQInitMaskAux]
  | succ m ih =>
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [rotPQInitMaskAux]
      have hrest : (rotPQInitMaskAux k a m).testBit j = false := ih.1 j (by omega)
      have hsh : ((1 <<< m).testBit j) = false := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        simp [show m ≠ j by omega]
      split_ifs
      · exact hrest
      · simp [Nat.testBit_or, hrest, hsh]
    · simp only [rotPQInitMaskAux]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · have hrest : (rotPQInitMaskAux k a i).testBit i = false := ih.1 i le_rfl
        have hsh : ((1 <<< i).testBit i) = true := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
        by_cases heq : ((i + i) % k == a) = true
        · simp [heq, hrest]
        · simp [heq, Nat.testBit_or, hrest, hsh]
      · have hne : m ≠ i := by omega
        have hsh : ((1 <<< m).testBit i) = false := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [hne]
        split_ifs
        · exact ih.2 i hlt
        · simp [Nat.testBit_or, ih.2 i hlt, hsh]

private lemma lbIndep_le_forbPQDigraph_zmod {k : ℕ} [NeZero k] {a : ZMod k} (ha0 : a.val ≠ 0) :
    lbIndepList (mkRowsAux (rotPQAdj k a.val) k) (rotPQInitMaskAux k a.val k) ≤
      (forbPQDigraph (Multiplicative (ZMod k))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd a)).merrifieldSimmonsIndex := by
  let D := forbPQDigraph (Multiplicative (ZMod k))
    (Multiplicative.ofAdd a) (Multiplicative.ofAdd a)
  let emb : Fin k → Multiplicative (ZMod k) := fun u ↦ Multiplicative.ofAdd (u.1 : ZMod k)
  have hemb_inj : Function.Injective emb := by
    intro u₁ u₂ heq
    ext
    have hv := congrArg ZMod.val (Multiplicative.ofAdd.injective heq)
    rwa [ZMod.val_natCast_of_lt u₁.2, ZMod.val_natCast_of_lt u₂.2] at hv
  refine lbIndepList_mkRowsAux_le_merrifieldSimmonsIndex D k emb hemb_inj (rotPQAdj k a.val)
    (rotPQInitMaskAux k a.val k) ?_ ?_
  · intro u htb hadj
    rw [(rotPQInitMaskAux_testBit k a.val k).2 u.1 u.2, Bool.not_eq_true', beq_eq_false_iff_ne]
      at htb
    dsimp only [D, emb] at hadj
    rw [forbPQDigraph_adj, mul_inv_cancel, ← ofAdd_add, ← ofAdd_zero,
      EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq] at hadj
    rcases hadj with hsum | hzero
    · apply htb
      have hv := congrArg ZMod.val hsum
      rwa [← Nat.cast_add, ZMod.val_natCast] at hv
    · exact ha0 (hzero ▸ ZMod.val_zero)
  · intro u w _ _ hwu hadj
    dsimp only [D, emb] at hadj
    have hor_bit : ∀ b₁ b₂ b₃ i : ℕ, (i = b₁ ∨ i = b₂ ∨ i = b₃) →
        (((1 <<< b₁) ||| (1 <<< b₂) ||| (1 <<< b₃)).testBit i) = true := by
      rintro b₁ b₂ b₃ i (rfl | rfl | rfl) <;>
        simp [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
    apply hor_bit
    have hu_mod : u.1 % k = u.1 := Nat.mod_eq_of_lt u.2
    have hal : a.val < k := ZMod.val_lt a
    have hk0 : (k : ZMod k) = 0 := ZMod.natCast_self k
    have ha_cast : ((a.val : ℕ) : ZMod k) = a := ZMod.natCast_zmod_val a
    simp only [forbPQDigraph_adj, ← ofAdd_add, ← ofAdd_neg, ← sub_eq_add_neg,
      EmbeddingLike.apply_eq_iff_eq] at hadj
    rcases hadj with (hsum | hdiff1) | (hsum | hdiff2)
    · left
      rw [hu_mod]
      have hv : ((k + a.val - u.1 : ℕ) : ZMod k) = (w.1 : ZMod k) := by
        rw [Nat.cast_sub (by omega : u.1 ≤ k + a.val), Nat.cast_add, hk0, zero_add, ha_cast]
        linear_combination -hsum
      rw [← ZMod.val_natCast k (k + a.val - u.1), hv, ZMod.val_natCast_of_lt w.2]
    · right; left
      have hv : ((u.1 + k - a.val : ℕ) : ZMod k) = (w.1 : ZMod k) := by
        rw [Nat.cast_sub (by omega : a.val ≤ u.1 + k), Nat.cast_add, hk0, add_zero, ha_cast]
        linear_combination hdiff1
      rw [← ZMod.val_natCast k (u.1 + k - a.val), hv, ZMod.val_natCast_of_lt w.2]
    · left
      rw [hu_mod]
      have hv : ((k + a.val - u.1 : ℕ) : ZMod k) = (w.1 : ZMod k) := by
        rw [Nat.cast_sub (by omega : u.1 ≤ k + a.val), Nat.cast_add, hk0, zero_add, ha_cast]
        linear_combination -hsum
      rw [← ZMod.val_natCast k (k + a.val - u.1), hv, ZMod.val_natCast_of_lt w.2]
    · right; right
      have hv : ((u.1 + a.val : ℕ) : ZMod k) = (w.1 : ZMod k) := by
        rw [Nat.cast_add, ha_cast]
        linear_combination -hdiff2
      rw [← ZMod.val_natCast k (u.1 + a.val), hv, ZMod.val_natCast_of_lt w.2]

private lemma sum_rot_quot_not_prod_le {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (hk60 : k ≤ 60)
    [∀ a : ZMod k, DecidablePred fun A : Finset (DihedralGroup k) ↦
      DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A] :
    ∑ a : ZMod k, #{A : Finset (DihedralGroup k) |
        DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A} ≤
      rotDiffUb k := by
  classical
  let termRot (n : ℕ) : ℕ :=
    let g := Nat.gcd k n
    let iQ := lucasFast (k / g) ^ g
    let lbPQ :=
      if n == 0 then 1
      else if k ≤ 14 then lbIndepList (mkRowsAux (rotPQAdj k n) k) (rotPQInitMaskAux k n k)
      else 0
    (rotProdUb k n - lbPQ) * iQ
  have hterm : ∀ a : ZMod k,
      #{A : Finset (DihedralGroup k) |
          DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A} ≤
        termRot a.val := by
    intro a
    have hsplit : #{A : Finset (DihedralGroup k) |
          DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A} =
        #{S₀ : Finset (ZMod k) | a ∈ diffSet S₀ ∧ a ∉ sumSet S₀} *
          #{S₁ : Finset (ZMod k) | a ∉ diffSet S₁} := by
      have hcongr : #{A : Finset (DihedralGroup k) |
            DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A} =
          (Finset.univ.filter fun A : Finset (DihedralGroup k) ↦
            DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A).card :=
        Finset.card_bij (fun A _ ↦ A) (fun A hA ↦ by simpa using hA)
          (fun _ _ _ _ h ↦ h) (fun A hA ↦ ⟨A, by simpa using hA, rfl⟩)
      rw [hcongr]
      exact card_rot_quot_not_prod_eq_mul a
    rw [hsplit, card_notMem_diffSet_eq a]
    refine Nat.mul_le_mul_right _ ?_
    let SP := Finset.univ.filter fun B : Finset (Multiplicative (ZMod k)) ↦
      Multiplicative.ofAdd a ∉ prodSet B
    let SPQ := Finset.univ.filter fun B : Finset (Multiplicative (ZMod k)) ↦
      Multiplicative.ofAdd a ∉ prodSet B ∧ Multiplicative.ofAdd a ∉ quotSet B
    have hSPQ_sub : SPQ ⊆ SP := fun B hB ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2.1⟩
    have hbij0 : #{S₀ : Finset (ZMod k) | a ∈ diffSet S₀ ∧ a ∉ sumSet S₀} = (SP \ SPQ).card := by
      refine Finset.card_bij (fun S _ ↦ S.map Multiplicative.ofAdd.toEmbedding)
        (fun S hS ↦ ?_) (fun S₁ _ S₂ _ heq ↦ ?_) (fun B hB ↦ ?_)
      · rcases (Finset.mem_filter.mp hS).2 with ⟨hd, hs⟩
        rw [← ofAdd_mem_quotSet_map] at hd
        rw [← ofAdd_mem_prodSet_map] at hs
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
          fun hboth ↦ (Finset.mem_filter.mp hboth).2.2 hd⟩
      · ext x
        have hm := congrArg (fun T ↦ Multiplicative.ofAdd x ∈ T) heq
        simpa using hm
      · let S := B.map Multiplicative.toAdd.toEmbedding
        have hmap : S.map Multiplicative.ofAdd.toEmbedding = B := by ext g; simp [S]
        rcases Finset.mem_sdiff.mp hB with ⟨h1, h2⟩
        have hs : Multiplicative.ofAdd a ∉ prodSet B := (Finset.mem_filter.mp h1).2
        have hd : Multiplicative.ofAdd a ∈ quotSet B := by
          by_contra hnq
          exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hnq⟩)
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hmap⟩
        · rwa [← ofAdd_mem_quotSet_map, hmap]
        · rwa [← ofAdd_mem_prodSet_map, hmap]
    have hsdiff_card : (SP \ SPQ).card + SPQ.card = SP.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hSPQ_sub]
    have hSP_ub : SP.card ≤ rotProdUb k a.val := by
      rw [← forbProdDigraph_merrifieldSimmonsIndex_eq]
      exact forbProdDigraph_zmod_le_rotProdUb hk3 a
    have hSPQ_lb : (if a.val == 0 then 1
        else if k ≤ 14 then
          lbIndepList (mkRowsAux (rotPQAdj k a.val) k) (rotPQInitMaskAux k a.val k)
        else 0) ≤ SPQ.card := by
      rw [← forbPQDigraph_merrifieldSimmonsIndex_eq]
      by_cases ha0 : a.val = 0
      · simp only [ha0, beq_self_eq_true, ↓reduceIte]
        exact Digraph.one_le_merrifieldSimmonsIndex _
      · have hbf : (a.val == 0) = false := beq_false_of_ne ha0
        rw [hbf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact lbIndep_le_forbPQDigraph_zmod ha0
        · exact Nat.zero_le _
    rw [hbij0]
    omega
  have hrot_eq : rotDiffUb k = ∑ n ∈ Finset.Ico 0 k, termRot n := by
    unfold rotDiffUb
    rw [sumRange_eq_sum_Ico 8 0 k termRot (by omega), zero_add]
  rw [hrot_eq]
  calc
    ∑ a : ZMod k, #{A : Finset (DihedralGroup k) |
        DihedralGroup.r a ∈ quotSet A ∧ DihedralGroup.r a ∉ prodSet A}
      ≤ ∑ a : ZMod k, termRot a.val := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = ∑ n ∈ Finset.Ico 0 k, termRot n := by
        refine Finset.sum_bij (fun a _ ↦ a.val)
          (fun a _ ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, ZMod.val_lt a⟩)
          (fun _ _ _ _ h ↦ ZMod.val_injective k h)
          (fun n hn ↦ ⟨(n : ZMod k), Finset.mem_univ _,
            ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hn).2⟩)
          (fun _ _ ↦ rfl)

/-- Every dihedral group `DihedralGroup k` with `3 ≤ k ≤ 60` is product-dominant, having strictly
more subsets `A ⊆ DihedralGroup k` with `(quotSet A).card < (prodSet A).card` than subsets with
`(prodSet A).card < (quotSet A).card`. -/
theorem isProductDominant_dihedralGroup_of_Icc {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (hk60 : k ≤ 60) :
    IsProductDominant (DihedralGroup k) := by
  classical
  have hcheck := checkDihedralNat_of_Icc hk3 hk60
  unfold checkDihedralNat at hcheck
  have hineq : rotDiffUb k * (k * (3 ^ k - srProdUb k) + reflOffUb k) <
      (k * (3 ^ k - srProdUb k)) * (k * (3 ^ k - srProdUb k)) :=
    Nat.ble_eq.mp hcheck
  have hs_le : k * (3 ^ k - srProdUb k) ≤ ∑ b : ZMod k, (reflDiffFinset k b).card := by
    calc
      k * (3 ^ k - srProdUb k)
        = ∑ _b : ZMod k, (3 ^ k - srProdUb k) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      _ ≤ ∑ b : ZMod k, (reflDiffFinset k b).card :=
            Finset.sum_le_sum fun b _ ↦ card_reflDiffFinset_ge hk3 b
  have hoff_le := sum_offDiag_reflDiffFinset_le hk3 hk60
  have hlt_biUnion : rotDiffUb k < (Finset.univ.biUnion (reflDiffFinset k)).card :=
    lt_card_biUnion_of_chung_erdos (reflDiffFinset k) hs_le hoff_le hineq
  have hrot_le := sum_rot_quot_not_prod_le hk3 hk60
  have hmaster := mqtpCount_add_biUnion_le_mptqCount_add_rotDiff k
  rw [isProductDominant_iff]
  omega

/-- Concrete boundary and intermediate witnesses instantiating
`isProductDominant_dihedralGroup_of_Icc` at `k = 3`, `k = 4`, `k = 12`, and `k = 60`. -/
theorem dihedral_small_productDominant_witness :
    IsProductDominant (DihedralGroup 3) ∧
      IsProductDominant (DihedralGroup 4) ∧
      IsProductDominant (DihedralGroup 12) ∧
      IsProductDominant (DihedralGroup 60) :=
  ⟨isProductDominant_dihedralGroup_of_Icc (by decide) (by decide),
    isProductDominant_dihedralGroup_of_Icc (by decide) (by decide),
    isProductDominant_dihedralGroup_of_Icc (by decide) (by decide),
    isProductDominant_dihedralGroup_of_Icc (by decide) (by decide)⟩

end Papers.arxiv_2610_12912
