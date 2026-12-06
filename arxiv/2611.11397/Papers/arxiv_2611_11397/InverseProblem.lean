module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyong Feng, "Inverse problem in difference
   Galois theory", arXiv:2611.11397 (v1), https://arxiv.org/abs/2611.11397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11397.Defs
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Group
import Papers.arxiv_2611_11397.Criterion
import Papers.arxiv_2611_11397.MainTheorem

/-!
# Inverse Problem for Linear Algebraic Groups with Cyclic Component Group (Theorem 1.1)

This module combines `MainTheorem.exists_rigidity_coeffMatrix_of_isCyclic_componentGroup` with
`Criterion.criterion` to obtain **Theorem 1.1** (`\label{result_original_1_1,main}`) of
Ruyong Feng's *Inverse problem in difference Galois theory*: every linear algebraic group
$G = V(I) \subseteq \mathrm{GL}_n(C)$ over an algebraically closed field $C$ of characteristic $0$
whose component group $G / G^\circ$ is cyclic is realizable as a difference Galois group over the
rational shift field $(C(x), \sigma)$, with $A \in G(C(x))$ satisfying the rigidity hypothesis.

The theorem `inverse_problem_of_isCyclic_componentGroup` is proved for all $n : \mathbb{N}$ (hence
the $n \ge 1$ case stated in the paper holds immediately as a specialization).
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory

/-- **Theorem 1.1** (`\label{result_original_1_1,main}`): Let
$G = V(I) \subseteq \mathrm{GL}_n(C)$ be a linear algebraic group over an algebraically closed
field $C$ of characteristic $0$ whose component group $G / G^\circ$ is cyclic (for any
$n : \mathbb{N}$, and in particular $n \ge 1$). Then there exist $A \in G(C(x))$, a difference
Picard--Vessiot ring $(R, \sigma_R)$ for $\sigma(Y) = A Y$ over $(C(x), \sigma)$, and a
fundamental matrix $Z \in G(R)$ whose difference Galois group equals $G(C)$. -/
theorem inverse_problem_of_isCyclic_componentGroup {C : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (hcyc :
      let _ : Group (ConnectedComponents (PrimeSpectrum
          (TauCeti.FiniteTypeCommHopfAlgCat.quotient
            (TauCeti.FiniteTypeCommHopfAlgCat.of C
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I).obj)) :=
        TauCeti.FiniteTypeCommHopfAlgCat.instGroupConnectedComponents _
      IsCyclic (ConnectedComponents (PrimeSpectrum
        (TauCeti.FiniteTypeCommHopfAlgCat.quotient
          (TauCeti.FiniteTypeCommHopfAlgCat.of C
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I).obj))) :
    ∃ (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
      (R : Type u) (_ : CommRing R) (_ : Algebra (RatFunc C) R) (_ : Algebra C R)
      (_ : IsScalarTower C (RatFunc C) R) (σ_R : R →+* R)
      (Z : Matrix.GeneralLinearGroup (Fin n) R),
      σ_R.IsDifferencePicardVessiotRingFor (shiftHom C)
          (TauCeti.GeneralLinear.pointsMulEquiv n A.1 : Matrix (Fin n) (Fin n) (RatFunc C)) Z ∧
        (TauCeti.GeneralLinear.pointsMulEquiv n).symm Z ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C R) ∧
        Set.range (fun τ : RingHom.DifferenceGal (shiftHom C) σ_R ↦
            RingHom.differenceGalMatrix Z τ.toAlgEquiv) =
          Set.range (fun g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C) ↦
            Matrix.GeneralLinearGroup.map (algebraMap C R)
              (TauCeti.GeneralLinear.pointsMulEquiv n g.1)) := by
  obtain ⟨A, hrig, hTA⟩ := exists_rigidity_coeffMatrix_of_isCyclic_componentGroup I hcyc
  exact ⟨A, criterion I A hrig hTA⟩

end

end Papers.arxiv_2611_11397
