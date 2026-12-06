module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean degree one functions
   on the Grassmann scheme", arXiv:2606.23465, https://arxiv.org/abs/2606.23465. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23465.Defs

import Papers.arxiv_2606_23465.Restriction
import Papers.arxiv_2606_23465.FieldTwo

/-!
# Boolean Degree One Functions on the Grassmann Scheme (`arXiv:2606.23465v2`)

Lean 4 formalization of Yuval Filmus, *"Boolean degree one functions on the Grassmann scheme"*
(`arXiv:2606.23465v2`), proving under standard Lean axioms that for every prime power $q$ there
exists $N_{\mathrm{main}}(q) \in \mathbb{N}$ such that every Boolean degree one function on the
Grassmann scheme $J_q(n, k)$ with $n \ge N_{\mathrm{main}}(q)$ and $\min(k, n - k) \ge 2$ is
trivial, and that $N_{\mathrm{main}}(2) = 4$.
-/

namespace Papers.arxiv_2606_23465

/-- Over $\mathbb{F}_2$, the Grassmann scheme $J_2(n, k)$ is degree-one trivial whenever
$n \ge 4$ and $\min(k, n - k) \ge 2$, establishing $N_{\mathrm{main}}(2) = 4$
(Section 5, `exposition.tex:492-496`). -/
public theorem isDegreeOneTrivial_zmod2 {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ min k (n - k)) :
    IsDegreeOneTrivial (ZMod 2) n k := by
  have hstep := dot_step_both (F := ZMod 2) (a := 2) (b := 2) le_rfl le_rfl
    isDegreeOneTrivial_zmod2_four_two
    (max k (n - k)) (by omega) (min k (n - k)) hk
  rw [show max k (n - k) + min k (n - k) = n by omega] at hstep
  rcases le_total k (n - k) with hle | hge
  · rwa [min_eq_left hle] at hstep
  · rw [min_eq_right hge] at hstep
    have hnk_k : (n - k) + k = n := Nat.sub_add_cancel (by omega : k ≤ n)
    have hdual := dot_duality (by rwa [hnk_k] : IsDegreeOneTrivial (ZMod 2) ((n - k) + k) (n - k))
    rwa [hnk_k] at hdual

end Papers.arxiv_2606_23465
