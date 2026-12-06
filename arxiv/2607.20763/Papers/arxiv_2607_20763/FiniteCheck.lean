module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daeyeoul Kim, Zekiye Pinar Cihan, Zeynep
   Demirkol Ozkaya, Ilker Inam, "On a Diophantine Equation with Jacobsthal and Fibonacci
   Numbers", arXiv:2607.20763, https://arxiv.org/abs/2607.20763, DOI:
   https://doi.org/10.15672/hujms.1823402. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20763.Preliminaries

/-!
# Bounded Verification for $F_k F_l F_m = J_n$ ($m \le 236$) and Erratum

Exhaustive kernel verification (`decide`) for $1 \le k \le l \le m \le 236$ in Section 4 of
`arXiv:2607.20763`, plus a witness refuting the Fibonacci characteristic polynomial typo.

## Main declarations

- `isFibProdJacobsthal_iff_of_ordered_le_236`: classification for $1 \le k \le l \le m \le 236$.
- `unique_strict_of_le_236`: uniqueness of $(5, 7, 8, 12)$ for $2 < k < l < m \le 236$.
- `goldenRatio_not_root_charPoly_typo`: witness $\varphi^2 - \varphi + 1 \ne 0$.

## Source correspondence

- `Hjms-arxiv.tex` (`\label{t:main}`, Section 4 end):
  `isFibProdJacobsthal_iff_of_ordered_le_236`, `unique_strict_of_le_236`.
- `Hjms-arxiv.tex` (Section 4, line 105):
  `goldenRatio_not_root_charPoly_typo` (misprint $\Psi(X) = X^2 - X + 1$ for $X^2 - X - 1$).
-/

public section

namespace Papers.arxiv_2607_20763

/-! ### Parity, closed-form power-of-two reduction, and fuel-bounded power-of-two test -/

private lemma jacobsthal_mod_two {n : ℕ} (hn : 1 ≤ n) : Nat.jacobsthal n % 2 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => rfl
  | more k _ ih1 =>
    cases k with
    | zero => decide
    | succ j => rw [Nat.jacobsthal_add_two, Nat.add_mul_mod_self_left]; exact ih1 (by omega)

private lemma fib_mod_two_of_isFibProdJacobsthal {k l m n : ℕ}
    (h : IsFibProdJacobsthal k l m n) :
    Nat.fib k % 2 = 1 ∧ Nat.fib l % 2 = 1 ∧ Nat.fib m % 2 = 1 := by
  obtain ⟨_, _, _, hn, heq⟩ := h
  have hp : (Nat.fib k * Nat.fib l * Nat.fib m) % 2 = 1 := heq ▸ jacobsthal_mod_two hn
  rw [Nat.mul_mod, Nat.mul_mod (Nat.fib k)] at hp
  rcases Nat.mod_two_eq_zero_or_one (Nat.fib k) with hk0 | hk1 <;>
    rcases Nat.mod_two_eq_zero_or_one (Nat.fib l) with hl0 | hl1 <;>
    rcases Nat.mod_two_eq_zero_or_one (Nat.fib m) with hm0 | hm1
  all_goals simp_all

private lemma three_mul_prod_eq_pow_two_pm {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n) :
    3 * (Nat.fib k * Nat.fib l * Nat.fib m) + 1 = 2 ^ n ∨
      3 * (Nat.fib k * Nat.fib l * Nat.fib m) - 1 = 2 ^ n := by
  obtain ⟨_, _, _, _, heq⟩ := h
  have h3 := Nat.three_mul_cast_jacobsthal_eq ℤ n
  rw [← heq] at h3
  rcases n.even_or_odd with he | ho
  · left; rw [he.neg_one_pow] at h3
    exact_mod_cast (by linarith :
      (3 * ((Nat.fib k * Nat.fib l * Nat.fib m : ℕ) : ℤ) + 1) = (2 : ℤ) ^ n)
  · right; rw [ho.neg_one_pow] at h3
    have hnat : 3 * (Nat.fib k * Nat.fib l * Nat.fib m) = 2 ^ n + 1 := by
      exact_mod_cast (by linarith :
        (3 * ((Nat.fib k * Nat.fib l * Nat.fib m : ℕ) : ℤ)) = (2 : ℤ) ^ n + 1)
    rw [hnat, Nat.add_sub_cancel]

private def isPow2Fuel : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n =>
    if n == 0 then false else if n == 1 then true else n % 2 == 0 && isPow2Fuel f (n / 2)

private lemma isPow2Fuel_two_pow {f n : ℕ} (hn : n < f) : isPow2Fuel f (2 ^ n) = true := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => simp [isPow2Fuel]
    | succ m =>
      rw [isPow2Fuel]
      simp [Nat.pow_succ, ih (n := m) (by omega)]

/-! ### Balanced pair-reduction, modulo-$2^{20}$ bit-trie, and fast Fibonacci table -/

private def mergePairs {α : Type} (op : α → α → α) : List α → List α
  | [] => []
  | [x] => [x]
  | x₁ :: x₂ :: xs => op x₁ x₂ :: mergePairs op xs

private def reduceList {α : Type} (op : α → α → α) (z : α) : ℕ → List α → α
  | _, [] => z
  | _, [x] => x
  | 0, x :: _ => x
  | f + 1, xs => reduceList op z f (mergePairs op xs)

private lemma length_mergePairs_le {α : Type} (op : α → α → α) (xs : List α) :
    2 * (mergePairs op xs).length ≤ xs.length + 1 := by
  fun_induction mergePairs op xs with
  | case1 | case2 => simp
  | case3 x₁ x₂ xs ih => simp only [List.length_cons] at ih ⊢; omega

private lemma mem_mergePairs {α : Type} (op : α → α → α) (P : α → Prop)
    (hop₁ : ∀ x y, P x → P (op x y)) (hop₂ : ∀ x y, P y → P (op x y))
    (xs : List α) (h : ∃ x ∈ xs, P x) : ∃ x ∈ mergePairs op xs, P x := by
  fun_induction mergePairs op xs with
  | case1 => rcases h with ⟨_, ht, _⟩; cases ht
  | case2 => exact h
  | case3 x₁ x₂ xs ih =>
    rcases h with ⟨x, hx, hpx⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hxs
    · exact ⟨op x x₂, List.mem_cons_self, hop₁ x x₂ hpx⟩
    · exact ⟨op x₁ x, List.mem_cons_self, hop₂ x₁ x hpx⟩
    · obtain ⟨x', hx', hpx'⟩ := ih ⟨x, hxs, hpx⟩
      exact ⟨x', List.mem_cons_of_mem _ hx', hpx'⟩

private lemma reduceList_prop {α : Type} (op : α → α → α) (z : α) (P : α → Prop)
    (hop₁ : ∀ x y, P x → P (op x y)) (hop₂ : ∀ x y, P y → P (op x y)) :
    ∀ (f : ℕ) (xs : List α), xs.length ≤ 2 ^ f → (∃ x ∈ xs, P x) →
      P (reduceList op z f xs)
  | _, [], _, h => by rcases h with ⟨_, hx, _⟩; cases hx
  | f, [x], _, h => by
    rcases h with ⟨_, hx, hp⟩; simp only [List.mem_singleton] at hx; subst hx
    cases f <;> exact hp
  | 0, _ :: _ :: _, hlen, _ => by simp only [List.length_cons, Nat.pow_zero] at hlen; omega
  | f + 1, x₁ :: x₂ :: xs, hlen, h => by
    have hlen' : (mergePairs op (x₁ :: x₂ :: xs)).length ≤ 2 ^ f := by
      have h2 := length_mergePairs_le op (x₁ :: x₂ :: xs); rw [Nat.pow_succ] at hlen; omega
    exact reduceList_prop op z P hop₁ hop₂ f _ hlen' (mem_mergePairs op P hop₁ hop₂ _ h)

private inductive BitTrie : Type
  | empty | leaf | node : BitTrie → BitTrie → BitTrie

private def BitTrie.singleton : ℕ → ℕ → BitTrie
  | 0, _ => .leaf
  | d + 1, x =>
    if x % 2 == 0 then .node (BitTrie.singleton d (x / 2)) .empty
    else .node .empty (BitTrie.singleton d (x / 2))

private def BitTrie.merge : ℕ → BitTrie → BitTrie → BitTrie
  | 0, .leaf, _ => .leaf
  | 0, _, .leaf => .leaf
  | 0, _, _ => .empty
  | _ + 1, .empty, t => t
  | _ + 1, t, .empty => t
  | d + 1, .node l₁ r₁, .node l₂ r₂ => .node (BitTrie.merge d l₁ l₂) (BitTrie.merge d r₁ r₂)
  | _ + 1, .node l r, .leaf => .node l r
  | _ + 1, .leaf, .node l r => .node l r
  | _ + 1, .leaf, .leaf => .leaf

private def BitTrie.mem : ℕ → ℕ → BitTrie → Bool
  | 0, _, .leaf => true
  | 0, _, _ => false
  | d + 1, x, .node l r =>
    if x % 2 == 0 then BitTrie.mem d (x / 2) l else BitTrie.mem d (x / 2) r
  | _ + 1, _, _ => false

private lemma BitTrie.mem_singleton (d x : ℕ) :
    BitTrie.mem d x (BitTrie.singleton d x) = true := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [BitTrie.singleton]; split_ifs <;> simp [BitTrie.mem, *]

private lemma BitTrie.mem_merge_left (d x : ℕ) (t₁ t₂ : BitTrie)
    (h : BitTrie.mem d x t₁ = true) : BitTrie.mem d x (BitTrie.merge d t₁ t₂) = true := by
  induction d generalizing x t₁ t₂ with
  | zero => cases t₁ <;> simp_all [BitTrie.mem, BitTrie.merge]
  | succ d ih =>
    cases t₁ <;> cases t₂ <;> first | cases h | exact h |
      (rw [BitTrie.merge, BitTrie.mem]; rw [BitTrie.mem] at h
       split_ifs at h ⊢ <;> exact ih _ _ _ h)

private lemma BitTrie.mem_merge_right (d x : ℕ) (t₁ t₂ : BitTrie)
    (h : BitTrie.mem d x t₂ = true) : BitTrie.mem d x (BitTrie.merge d t₁ t₂) = true := by
  induction d generalizing x t₁ t₂ with
  | zero => cases t₂ <;> cases t₁ <;> simp_all [BitTrie.mem, BitTrie.merge]
  | succ d ih =>
    cases t₂ <;> cases t₁ <;> first | cases h | exact h |
      (rw [BitTrie.merge, BitTrie.mem]; rw [BitTrie.mem] at h
       split_ifs at h ⊢ <;> exact ih _ _ _ h)

private inductive BalTree (α : Type) : Type
  | empty | leaf : α → BalTree α | node : BalTree α → BalTree α → BalTree α

private def BalTree.Mem {α : Type} (a : α) : BalTree α → Prop
  | .empty => False | .leaf b => a = b | .node l r => BalTree.Mem a l ∨ BalTree.Mem a r

private def BalTree.all {α : Type} (p : α → Bool) : BalTree α → Bool
  | .empty => true | .leaf a => p a
  | .node l r => if BalTree.all p l then BalTree.all p r else false

private lemma BalTree.all_eq_true {α : Type} {p : α → Bool} {t : BalTree α}
    (h : BalTree.all p t = true) {a : α} (ha : BalTree.Mem a t) : p a = true := by
  induction t with
  | empty => cases ha
  | leaf b => rw [BalTree.Mem] at ha; subst ha; exact h
  | node l r ihl ihr =>
    rw [BalTree.all] at h; split_ifs at h with hl
    rcases ha with hal | har <;> [exact ihl hl hal; exact ihr h har]

private def mod20 : ℕ := 1048576
private def invStep20 (c x : ℕ) : ℕ := (x * (2 + mod20 - c * x % mod20)) % mod20
private def invMod20 (c : ℕ) : ℕ :=
  invStep20 c (invStep20 c (invStep20 c (invStep20 c (invStep20 c 1))))

private def oddFibsAux : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, _ => []
  | n + 1, i, a, b =>
    if a % 2 == 1 then
      (i, a, a % mod20, invMod20 (a % mod20)) :: oddFibsAux n (i + 1) b (a + b)
    else oddFibsAux n (i + 1) b (a + b)

private lemma mem_oddFibsAux {n i k : ℕ} (hi : i ≤ k) (hk : k < i + n)
    (hodd : Nat.fib k % 2 = 1) :
    (k, Nat.fib k, Nat.fib k % mod20, invMod20 (Nat.fib k % mod20)) ∈
      oddFibsAux n i (Nat.fib i) (Nat.fib (i + 1)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [oddFibsAux]
    rcases eq_or_lt_of_le hi with rfl | hik
    · split_ifs with hcond <;> [exact List.mem_cons_self; simp [hodd] at hcond]
    · have ht := ih (i := i + 1) (by omega) (by omega)
      rw [Nat.fib_add_two] at ht
      split_ifs <;> [exact List.mem_cons_of_mem _ ht; exact ht]

private lemma length_oddFibsAux_le (n i a b : ℕ) : (oddFibsAux n i a b).length ≤ n := by
  induction n generalizing i a b with
  | zero => simp [oddFibsAux]
  | succ n ih =>
    rw [oddFibsAux]
    split_ifs
    · simpa [List.length_cons] using Nat.succ_le_succ (ih (i + 1) b (a + b))
    · exact Nat.le_succ_of_le (ih (i + 1) b (a + b))

private def oddFibs : List (ℕ × ℕ × ℕ × ℕ) := oddFibsAux 236 1 1 1

private lemma mem_oddFibsAux_one {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N)
    (hodd : Nat.fib k % 2 = 1) :
    (k, Nat.fib k, Nat.fib k % mod20, invMod20 (Nat.fib k % mod20)) ∈ oddFibsAux N 1 1 1 := by
  simpa [show Nat.fib 1 = 1 from rfl, show Nat.fib 2 = 1 from rfl] using
    mem_oddFibsAux (n := N) (i := 1) (k := k) hk1 (by omega) hodd

private lemma fib_lt_pow_170 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 236) (hodd : Nat.fib k % 2 = 1) :
    Nat.fib k < 2 ^ 170 := by
  have hcheck : oddFibs.all (fun p => p.2.1 < 2 ^ 170) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hcheck _ (mem_oddFibsAux_one hk1 hk2 hodd))

private lemma oddFibs_inv_spec {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 236)
    (hodd : Nat.fib k % 2 = 1) :
    (Nat.fib k % mod20) * invMod20 (Nat.fib k % mod20) % mod20 = 1 := by
  have hcheck : oddFibs.all (fun p => p.2.2.1 * p.2.2.2 % mod20 == 1) = true := by decide
  have hmem : (k, Nat.fib k, Nat.fib k % mod20, invMod20 (Nat.fib k % mod20)) ∈ oddFibs :=
    mem_oddFibsAux_one hk1 hk2 hodd
  exact beq_iff_eq.mp (List.all_eq_true.mp hcheck
    (k, Nat.fib k, Nat.fib k % mod20, invMod20 (Nat.fib k % mod20)) hmem)

private def oddFibsTree28 : BalTree (ℕ × ℕ × ℕ × ℕ) :=
  reduceList BalTree.node .empty 6 ((oddFibsAux 28 1 1 1).map .leaf)

private def oddFibsTree : BalTree (ℕ × ℕ × ℕ × ℕ) :=
  reduceList BalTree.node .empty 10 (oddFibs.map .leaf)

private lemma mem_oddFibsTreeN {N f k : ℕ} (hN : N ≤ 2 ^ f) (hk1 : 1 ≤ k) (hk2 : k ≤ N)
    (hodd : Nat.fib k % 2 = 1) :
    BalTree.Mem (k, Nat.fib k, Nat.fib k % mod20, invMod20 (Nat.fib k % mod20))
      (reduceList BalTree.node .empty f ((oddFibsAux N 1 1 1).map .leaf)) :=
  reduceList_prop BalTree.node .empty _ (fun _ _ => Or.inl) (fun _ _ => Or.inr) f _
    (by rw [List.length_map]; exact (length_oddFibsAux_le N 1 1 1).trans hN)
    ⟨.leaf _, List.mem_map.mpr ⟨_, mem_oddFibsAux_one hk1 hk2 hodd, rfl⟩, rfl⟩

private def fibTrie20 : BitTrie :=
  reduceList (BitTrie.merge 20) .empty 10 (oddFibs.map fun p => BitTrie.singleton 20 p.2.2.1)

private lemma mem_fibTrie20 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 236) (hodd : Nat.fib k % 2 = 1) :
    BitTrie.mem 20 (Nat.fib k % mod20) fibTrie20 = true :=
  reduceList_prop (BitTrie.merge 20) .empty
    (fun t => BitTrie.mem 20 (Nat.fib k % mod20) t = true)
    (fun _ _ => BitTrie.mem_merge_left 20 _ _ _)
    (fun _ _ => BitTrie.mem_merge_right 20 _ _ _) 10 _
    (by rw [List.length_map]; exact (length_oddFibsAux_le 236 1 1 1).trans (by decide))
    ⟨_, List.mem_map.mpr ⟨_, mem_oddFibsAux_one hk1 hk2 hodd, rfl⟩, BitTrie.mem_singleton 20 _⟩

private def isAllowedSmall (k l m : ℕ) : Bool :=
  (k ≤ 2 && l ≤ 2 && m ≤ 2) || (k ≤ 2 && l ≤ 2 && m == 4) ||
    (k ≤ 2 && l ≤ 2 && m == 5) || (k ≤ 2 && l ≤ 2 && m == 8) ||
    (k == 5 && l == 7 && m == 8)

private def checkSmall : Bool :=
  oddFibsTree28.all fun (m, fm, _, _) =>
    oddFibsTree28.all fun (l, fl, _, _) =>
      if l ≤ m then
        oddFibsTree28.all fun (k, fk, _, _) =>
          if k ≤ l then
            if isAllowedSmall k l m then true
            else !(isPow2Fuel 600 (3 * (fk * fl * fm) + 1) ||
              isPow2Fuel 600 (3 * (fk * fl * fm) - 1))
          else true
      else true

private def inv3 : ℕ := invMod20 3

private def checkLargeBody (m fm fmInv : ℕ) : Bool :=
  oddFibsTree.all fun (l, fl, _, flInv) =>
    if l ≤ m then
      let inv := (inv3 * flInv % mod20) * fmInv % mod20
      if !(BitTrie.mem 20 inv fibTrie20) && !(BitTrie.mem 20 (mod20 - inv) fibTrie20) then true
      else
        oddFibsTree.all fun (k, fk, _, _) =>
          if k ≤ l then
            !(isPow2Fuel 600 (3 * (fk * fl * fm) + 1) ||
              isPow2Fuel 600 (3 * (fk * fl * fm) - 1))
          else true
    else true

private def checkLargeRange (lo hi : ℕ) : Bool :=
  oddFibsTree.all fun (m, fm, _, fmInv) =>
    if lo ≤ m && m ≤ hi then checkLargeBody m fm fmInv else true

private lemma checkSmall_true : checkSmall = true := by decide
private lemma checkLarge_1 : checkLargeRange 29 110 = true := by decide
private lemma checkLarge_2 : checkLargeRange 111 160 = true := by decide
private lemma checkLarge_3 : checkLargeRange 161 200 = true := by decide
private lemma checkLarge_4 : checkLargeRange 201 236 = true := by decide

/-! ### Modular cancellation, bounded classification, and erratum witness -/

private lemma checkLargeBody_true {m : ℕ} (hm1 : 29 ≤ m) (hm2 : m ≤ 236)
    (hm_odd : Nat.fib m % 2 = 1) :
    checkLargeBody m (Nat.fib m) (invMod20 (Nat.fib m % mod20)) = true := by
  have hmem := mem_oddFibsTreeN (N := 236) (f := 10) (by decide) (by omega) hm2 hm_odd
  rcases (by omega : (29 ≤ m ∧ m ≤ 110) ∨ (111 ≤ m ∧ m ≤ 160) ∨
      (161 ≤ m ∧ m ≤ 200) ∨ (201 ≤ m ∧ m ≤ 236)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simpa [h1, h2] using BalTree.all_eq_true checkLarge_1 hmem
  · simpa [h1, h2] using BalTree.all_eq_true checkLarge_2 hmem
  · simpa [h1, h2] using BalTree.all_eq_true checkLarge_3 hmem
  · simpa [h1, h2] using BalTree.all_eq_true checkLarge_4 hmem

private lemma fib_mod_eq_of_mod20 {fk fl fm flInv fmInv : ℕ}
    (hfl : (fl % mod20) * flInv % mod20 = 1) (hfm : (fm % mod20) * fmInv % mod20 = 1)
    (h0 : (3 * (fk * fl * fm) + 1) % mod20 = 0 ∨ (3 * (fk * fl * fm)) % mod20 = 1) :
    let inv := (inv3 * flInv % mod20) * fmInv % mod20
    fk % mod20 = mod20 - inv ∨ fk % mod20 = inv := by
  intro inv
  have hml (x y : ℕ) : (x % mod20) * y % mod20 = x * y % mod20 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmr (x y : ℕ) : x * (y % mod20) % mod20 = x * y % mod20 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h3 : 3 * inv3 % mod20 = 1 := by decide
  have hfl' : fl * flInv % mod20 = 1 := by rwa [hml] at hfl
  have hfm' : fm * fmInv % mod20 = 1 := by rwa [hml] at hfm
  have hcancel : (3 * fl * fm) * inv % mod20 = 1 := by
    calc (3 * fl * fm) * inv % mod20
        = (3 * fl * fm) * ((inv3 * flInv % mod20) * fmInv) % mod20 := by dsimp [inv]; rw [hmr]
      _ = ((3 * fl * fm) * (inv3 * flInv % mod20)) * fmInv % mod20 := by rw [← mul_assoc]
      _ = ((3 * fl * fm) * (inv3 * flInv)) * fmInv % mod20 := by rw [← hml _ fmInv, hmr, hml]
      _ = (3 * inv3) * (fl * flInv) * (fm * fmInv) % mod20 := by congr 1; ring
      _ = ((3 * inv3 % mod20) * (fl * flInv % mod20) % mod20) * (fm * fmInv % mod20) % mod20 := by
            rw [Nat.mul_mod, Nat.mul_mod (3 * inv3)]
      _ = 1 := by rw [h3, hfl', hfm']; decide
  have hinv_lt : inv < mod20 := Nat.mod_lt _ (by decide)
  have hinv_pos : 0 < inv := by
    by_contra h0'; rw [show inv = 0 by omega, Nat.mul_zero, Nat.zero_mod] at hcancel; cases hcancel
  rcases h0 with hplus | hminus
  · left
    have hsum_mod : (fk % mod20 + inv) % mod20 = 0 := by
      have h1 : (fk + inv) % mod20 = ((3 * fl * fm * inv) * fk + inv) % mod20 := by
        rw [Nat.add_mod, Nat.add_mod ((3 * fl * fm * inv) * fk),
          Nat.mul_mod (3 * fl * fm * inv), hcancel, Nat.one_mul, Nat.mod_mod]
        simp only [Nat.mod_mod]
      rw [show (fk % mod20 + inv) % mod20 = (fk + inv) % mod20 by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod], h1,
        show (3 * fl * fm * inv) * fk + inv = (3 * (fk * fl * fm) + 1) * inv by ring,
        ← hml, hplus, Nat.zero_mul, Nat.zero_mod]
    have hdiv := Nat.div_add_mod (fk % mod20 + inv) mod20
    have hfk_lt : fk % mod20 < mod20 := Nat.mod_lt _ (by decide)
    have hM : mod20 = 1048576 := rfl
    rw [hsum_mod, hM] at hdiv; rw [hM] at hinv_lt hfk_lt ⊢; omega
  · right
    rw [show fk % mod20 = ((3 * fl * fm * inv) * fk) % mod20 by
      rw [Nat.mul_mod (3 * fl * fm * inv), hcancel, Nat.one_mul, Nat.mod_mod],
      show (3 * fl * fm * inv) * fk = (3 * (fk * fl * fm)) * inv by ring,
      ← hml, hminus, Nat.one_mul, Nat.mod_eq_of_lt hinv_lt]

private lemma isPow2Fuel_600_prod_of_sol {k l m n : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hm : m ≤ 236)
    (h : IsFibProdJacobsthal k l m n) :
    isPow2Fuel 600 (3 * (Nat.fib k * Nat.fib l * Nat.fib m) + 1) = true ∨
      isPow2Fuel 600 (3 * (Nat.fib k * Nat.fib l * Nat.fib m) - 1) = true := by
  obtain ⟨hk_odd, hl_odd, hm_odd⟩ := fib_mod_two_of_isFibProdJacobsthal h
  have hB_lt : Nat.fib k * Nat.fib l * Nat.fib m < 2 ^ 510 :=
    (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (fib_lt_pow_170 hk (by omega) hk_odd)
      (fib_lt_pow_170 (by omega) (by omega) hl_odd))
      (fib_lt_pow_170 (by omega) hm hm_odd)).trans_eq (by rw [← pow_add, ← pow_add])
  have hlt600 : 3 * (Nat.fib k * Nat.fib l * Nat.fib m) + 1 < 2 ^ 600 :=
    calc 3 * (Nat.fib k * Nat.fib l * Nat.fib m) + 1
        ≤ 3 * 2 ^ 510 := Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left hB_lt (by decide))
      _ ≤ 4 * 2 ^ 510 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 512 := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
      _ < 2 ^ 600 := pow_lt_pow_right₀ (by decide) (by decide)
  have hn600 : n < 600 := (pow_lt_pow_iff_right₀ (by decide : 1 < 2)).mp (by
    rcases three_mul_prod_eq_pow_two_pm h with hpm | hpm
    · rw [← hpm]; exact hlt600
    · rw [← hpm]; exact lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.le_succ _)) hlt600)
  rcases three_mul_prod_eq_pow_two_pm h with hpm | hpm
  · left; rw [hpm]; exact isPow2Fuel_two_pow hn600
  · right; rw [hpm]; exact isPow2Fuel_two_pow hn600

private lemma fib_eq_one_of_le_two {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) : Nat.fib k = 1 := by
  interval_cases k <;> decide

private lemma eq_exp_of_ne {n e bad : ℕ} (hlt : bad < 2 ^ 15) (hbad : isPow2Fuel 15 bad = false)
    (h : 2 ^ n = 2 ^ e ∨ 2 ^ n = bad) : n = e := by
  rcases h with h1 | h1
  · exact Nat.pow_right_injective (le_refl 2) h1
  · have hn : n < 15 := (pow_lt_pow_iff_right₀ (by decide : 1 < 2)).mp (h1 ▸ hlt)
    have ht := isPow2Fuel_two_pow hn; rw [h1, hbad] at ht; cases ht

private lemma sol_le_two {k l m n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hk2 : k ≤ 2) (hl2 : l ≤ 2) (hm : 0 < m) (hn : 0 < n)
    (heq : Nat.fib m = Nat.jacobsthal n) : IsFibProdJacobsthal k l m n :=
  ⟨hk, hl, hm, hn, by
    rw [fib_eq_one_of_le_two hk hk2, fib_eq_one_of_le_two hl hl2, one_mul, one_mul, heq]⟩

/-- Complete classification of positive-integer solutions to $F_k F_l F_m = J_n$ with
$1 \le k \le l \le m \le 236$. -/
theorem isFibProdJacobsthal_iff_of_ordered_le_236 {k l m n : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (hm : m ≤ 236) :
    IsFibProdJacobsthal k l m n ↔
      (k ≤ 2 ∧ l ≤ 2 ∧ m ≤ 2 ∧ (n = 1 ∨ n = 2)) ∨
        (k ≤ 2 ∧ l ≤ 2 ∧ m = 4 ∧ n = 3) ∨
        (k ≤ 2 ∧ l ≤ 2 ∧ m = 5 ∧ n = 4) ∨
        (k ≤ 2 ∧ l ≤ 2 ∧ m = 8 ∧ n = 6) ∨
        (k = 5 ∧ l = 7 ∧ m = 8 ∧ n = 12) := by
  constructor
  · intro h
    have hn : 0 < n := (isFibProdJacobsthal_iff k l m n).mp h |>.2.2.2.1
    obtain ⟨hk_odd, hl_odd, hm_odd⟩ := fib_mod_two_of_isFibProdJacobsthal h
    have hnot :
        (!(isPow2Fuel 600 (3 * (Nat.fib k * Nat.fib l * Nat.fib m) + 1) ||
          isPow2Fuel 600 (3 * (Nat.fib k * Nat.fib l * Nat.fib m) - 1))) = false := by
      rcases isPow2Fuel_600_prod_of_sol hk hkl hlm hm h with h1 | h1 <;> simp [h1]
    by_cases hm28 : m ≤ 28
    · have h1 := BalTree.all_eq_true (BalTree.all_eq_true checkSmall_true
          (mem_oddFibsTreeN (N := 28) (f := 6) (by decide) (by omega) hm28 hm_odd))
        (mem_oddFibsTreeN (N := 28) (f := 6) (by decide) (by omega) (by omega) hl_odd)
      simp only [hlm, ↓reduceIte] at h1
      have hbody := BalTree.all_eq_true h1
        (mem_oddFibsTreeN (N := 28) (f := 6) (by decide) hk (by omega) hk_odd)
      simp only [hkl, ↓reduceIte, hnot] at hbody
      have hall : isAllowedSmall k l m = true := by by_contra hne; simp [hne] at hbody
      have hpm := three_mul_prod_eq_pow_two_pm h
      simp only [isAllowedSmall, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, and_assoc] at hall
      rcases hall with (((⟨hk2, hl2, hm2⟩ | ⟨hk2, hl2, rfl⟩) | ⟨hk2, hl2, rfl⟩) |
          ⟨hk2, hl2, rfl⟩) | ⟨rfl, rfl, rfl⟩
      · rw [fib_eq_one_of_le_two hk hk2, fib_eq_one_of_le_two (by omega) hl2,
          fib_eq_one_of_le_two (by omega) hm2] at hpm
        have : n ≤ 2 := (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp
          (by rcases hpm with h1 | h1 <;> omega)
        exact Or.inl ⟨hk2, hl2, hm2, by omega⟩
      · rw [fib_eq_one_of_le_two hk hk2, fib_eq_one_of_le_two (by omega) hl2,
          show Nat.fib 4 = 3 from by decide] at hpm
        exact Or.inr (Or.inl ⟨hk2, hl2, rfl, eq_exp_of_ne (e := 3) (bad := 10)
          (by decide) (by decide) (by rcases hpm with h1 | h1 <;> [right; left] <;> omega)⟩)
      · rw [fib_eq_one_of_le_two hk hk2, fib_eq_one_of_le_two (by omega) hl2,
          show Nat.fib 5 = 5 from by decide] at hpm
        exact Or.inr (Or.inr (Or.inl ⟨hk2, hl2, rfl, eq_exp_of_ne (e := 4) (bad := 14)
          (by decide) (by decide) (by rcases hpm with h1 | h1 <;> [left; right] <;> omega)⟩))
      · rw [fib_eq_one_of_le_two hk hk2, fib_eq_one_of_le_two (by omega) hl2,
          show Nat.fib 8 = 21 from by decide] at hpm
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk2, hl2, rfl, eq_exp_of_ne (e := 6) (bad := 62)
          (by decide) (by decide) (by rcases hpm with h1 | h1 <;> [left; right] <;> omega)⟩)))
      · rw [show Nat.fib 5 = 5 from by decide, show Nat.fib 7 = 13 from by decide,
          show Nat.fib 8 = 21 from by decide] at hpm
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, eq_exp_of_ne (e := 12) (bad := 4094)
          (by decide) (by decide) (by rcases hpm with h1 | h1 <;> [left; right] <;> omega)⟩)))
    · exfalso
      have hm29 : 29 ≤ m := by omega
      have hP_ge : 514229 ≤ Nat.fib k * Nat.fib l * Nat.fib m :=
        ((show 514229 ≤ Nat.fib 29 by decide).trans (Nat.fib_mono hm29)).trans
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.fib_pos.mpr hk)
            (Nat.fib_pos.mpr (by omega))))
      have hpm := three_mul_prod_eq_pow_two_pm h
      have hn20 : 20 ≤ n := (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp (by
        calc 2 ^ 20 ≤ 3 * 514229 - 1 := by decide
          _ ≤ 3 * (Nat.fib k * Nat.fib l * Nat.fib m) - 1 := by omega
          _ ≤ 2 ^ n := by rcases hpm with h1 | h1 <;> omega)
      have hdvd : mod20 ∣ 2 ^ n := by change 2 ^ 20 ∣ 2 ^ n; exact pow_dvd_pow 2 hn20
      have hmod0 : (3 * (Nat.fib k * Nat.fib l * Nat.fib m) + 1) % mod20 = 0 ∨
          (3 * (Nat.fib k * Nat.fib l * Nat.fib m)) % mod20 = 1 := by
        rcases hpm with h1 | h1
        · left; rw [h1]; exact Nat.mod_eq_zero_of_dvd hdvd
        · right; rw [show 3 * (Nat.fib k * Nat.fib l * Nat.fib m) = 2 ^ n + 1 by omega,
            Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by decide)]
      have hfk_mod := fib_mod_eq_of_mod20 (oddFibs_inv_spec (by omega) (by omega) hl_odd)
        (oddFibs_inv_spec (by omega) hm hm_odd) hmod0
      have htri := mem_fibTrie20 hk (by omega) hk_odd
      have hhit : (!(BitTrie.mem 20 ((inv3 * invMod20 (Nat.fib l % mod20) % mod20) *
          invMod20 (Nat.fib m % mod20) % mod20) fibTrie20) &&
          !(BitTrie.mem 20 (mod20 - (inv3 * invMod20 (Nat.fib l % mod20) % mod20) *
          invMod20 (Nat.fib m % mod20) % mod20) fibTrie20)) = false := by
        rcases hfk_mod with h1 | h1 <;> rw [← h1, htri] <;> simp
      have hbody := BalTree.all_eq_true (checkLargeBody_true hm29 hm hm_odd)
        (mem_oddFibsTreeN (N := 236) (f := 10) (by decide) (by omega) (by omega) hl_odd)
      simp only [hlm, ↓reduceIte, hhit] at hbody
      have hk_check := BalTree.all_eq_true hbody
        (mem_oddFibsTreeN (N := 236) (f := 10) (by decide) hk (by omega) hk_odd)
      simp only [hkl, ↓reduceIte, hnot] at hk_check
      cases hk_check
  · intro hsol
    rcases hsol with ⟨hk2, hl2, hm2, hn⟩ | ⟨hk2, hl2, rfl, rfl⟩ | ⟨hk2, hl2, rfl, rfl⟩ |
        ⟨hk2, hl2, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases hn with rfl | rfl <;> exact sol_le_two hk (by omega) hk2 hl2 (by omega) (by omega)
        (by rw [fib_eq_one_of_le_two (by omega) hm2]; decide)
    · exact sol_le_two hk (by omega) hk2 hl2 (by decide) (by decide) (by decide)
    · exact sol_le_two hk (by omega) hk2 hl2 (by decide) (by decide) (by decide)
    · exact sol_le_two hk (by omega) hk2 hl2 (by decide) (by decide) (by decide)
    · exact ⟨by omega, by omega, by omega, by omega, by decide⟩

/-- Uniqueness of $(5, 7, 8, 12)$ among strictly increasing solutions of $F_k F_l F_m = J_n$ with
$2 < k < l < m \le 236$. -/
theorem unique_strict_of_le_236 {k l m n : ℕ}
    (hk : 2 < k) (hkl : k < l) (hlm : l < m) (hm : m ≤ 236) :
    IsFibProdJacobsthal k l m n ↔ k = 5 ∧ l = 7 ∧ m = 8 ∧ n = 12 := by
  rw [isFibProdJacobsthal_iff_of_ordered_le_236 (by omega) (by omega) (by omega) hm]; omega

/-- Witness showing that the golden ratio $\varphi$ does not satisfy the misprinted characteristic
polynomial $\Psi(X) = X^2 - X + 1$. -/
theorem goldenRatio_not_root_charPoly_typo :
    Real.goldenRatio ^ 2 - Real.goldenRatio + 1 ≠ 0 := by
  rw [Real.goldenRatio_sq]; norm_num

end Papers.arxiv_2607_20763
