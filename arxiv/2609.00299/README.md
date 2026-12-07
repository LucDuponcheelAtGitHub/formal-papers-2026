# The Absolute Twistor Line and the Geometry of $\overline{\mathrm{Spec}\,\mathbf{Z}}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alain Connes and Caterina Consani, *The Absolute Twistor Line and the Geometry of $\overline{\mathrm{Spec}\,\mathbf{Z}}$*, compiled from `CC.tex` (`arXiv:2609.00299`, submitted 2026-08-31).

## Source & Attribution

- **Title**: *The Absolute Twistor Line and the Geometry of $\overline{\mathrm{Spec}\, \mathbf{Z}}$*
- **Author(s)**: Alain Connes, Caterina Consani
- **Copyright**: Copyright © 2026 Alain Connes, Caterina Consani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00299 (`arXiv:2609.00299v1`, submitted 2026-08-31); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, construction, proposition, and theorem in `CC.tex` is formalized and proved in `namespace Papers.arxiv_2609_00299` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Notes on scope:
- **Section 2.2**: The convolution product on $X(A) = \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathbf{F}_{1^2}[M], A)$ yields a commutative semigroup in general (`instCommSemigroupF12Points`) and a commutative monoid under `[Nontrivial M]` and `[NoZeroDivisors M]` (`instCommMonoidF12Points`); counterexamples when either hypothesis fails and the group case (`[CommGroupWithZero M]`, `instCommGroupF12Points`) are detailed under `## Formalization Notes` below.
- **Introductory motivational remarks**: Passing historical remarks in Section 1 regarding external prior work on the pericyclic category and cyclic-cohomological L-function factors (`\cite{CC4,CC8,H}` in `CC.tex:419-421`) are informal commentary with no formal statement or proof in `CC.tex` and lie outside the formalizable mathematical claims.

## Formalization Notes

- **Section 2.2, Proposition 2.2 (`CC.tex:471-489`, `arXiv:2609.00299`) — non-degeneracy and no-zero-divisors hypotheses for the convolution monoid identity**:
  - *Source statement*: For a spherical $\mathbf{F}_{1^2}$-algebra $\mathbf{F}_{1^2}[M]$ and $\mathbf{F}_{1^2}$-algebra $A$, Proposition 2.2 states that $X(A) = \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathbf{F}_{1^2}[M], A)$ canonically forms a monoid under the convolution product $\phi_1 \ast \phi_2 := (\phi_1 \otimes \phi_2) \circ \Delta$ (and a group when $M \setminus \{0\}$ is a group).
  - *Exact condition and counterexamples*: For an arbitrary commutative monoid with zero $M$, convolution always defines a commutative associative semigroup (`instCommSemigroupF12Points` in [`SphericalHopf.lean`](Papers/arxiv_2609_00299/SphericalHopf.lean)). The indicator map $e : M \to A(1_+)$ sending $0 \mapsto 0$ and $m \mapsto 1$ for $m \neq 0$ is a multiplicative monoid-with-zero homomorphism (giving a two-sided identity in $X(A)$) if and only if $1 \neq 0$ in $M$ (`[Nontrivial M]`) and $M$ has no zero divisors (`[NoZeroDivisors M]`). When either hypothesis fails, $X(A)$ need not admit an identity element:
    1. *Nilpotent zero divisor over $H(\mathbf{Z}/4\mathbf{Z})$*: For the three-element monoid $M = \{0, 1, \eta\}$ with $\eta^2 = 0$ (`NilThree`), $X(H(\mathbf{Z}/4\mathbf{Z}))$ has at least two distinct points (`nilThreeZeroPoint_ne_twoPoint`), yet no left convolution identity exists (`not_exists_leftId_nilThree_zmodFour`).
    2. *Zero divisors over the integral domain $H\mathbf{Z}$*: For $M = \mathbf{Z}/2\mathbf{Z} \times \mathbf{Z}/2\mathbf{Z}$ and $A = H\mathbf{Z}$, $X(H\mathbf{Z})$ is nonempty (`nonempty_f12Points_zmodTwoProd_int`) but admits no two-sided convolution identity (`not_exists_twoSided_id_zmodTwoProd`).
    3. *Trivial monoid ($1 = 0$) over $H\mathbf{Z}$*: For $M = \mathrm{PUnit}$ and $A = H\mathbf{Z}$, $X(H\mathbf{Z})$ is empty (`isEmpty_f12Points_punit_int`) and admits no identity (`not_exists_twoSided_id_punit`).
  - *Sharp repair and downstream preservation*: Under `[Nontrivial M]` and `[NoZeroDivisors M]` (satisfied by all coordinate monoids $T^{\mathbb{Z}_{\ge 0}}$, $T^{\mathbb{Z}_{\le 0}}$, $T^{\mathbb{Z}}$, and $T^{\mathbb{Z}[1/p]_{\ge 0}}$ in the paper), convolution defines a canonical `CommMonoid` (`instCommMonoidF12Points`, `f12ConvOne_homEquiv`). The second sentence of Proposition 2.2 (`[CommGroupWithZero M]`, `instCommGroupF12Points`) holds verbatim since `[CommGroupWithZero M]` implies both `[Nontrivial M]` and `[NoZeroDivisors M]`.

## Supporting Library Modules (`PaperLib`)

Paper-independent algebraic and sheaf-theoretic infrastructure added under `PaperLib/AlgebraicTopology/SegalGammaSet/`:

| Module | Mathematical scope |
| :--- | :--- |
| `PaperLib.AlgebraicTopology.SegalGammaSet.MonoidSmash` | Smash products $M \wedge N$ of pointed commutative monoids with zero, universal properties, and diagonal homomorphisms. |
| `PaperLib.AlgebraicTopology.SegalGammaSet.DayConvolution` | Symmetric monoidal Lydakis–Day convolution on $\Gamma$-sets and $\mathbb{S}$-modules/algebras. |
| `PaperLib.AlgebraicTopology.SegalGammaSet.SphericalAlgebra` | Spherical algebras $\mathbf{F}_1[M]$ and $\mathbf{F}_{1^2}[M]$, base change to Eilenberg–MacLane algebras $HR$, Hopf coproduct, convolution of points, and odd Frobenius fixed-point rigidity. |
| `PaperLib.AlgebraicTopology.SegalGammaSet.SheafLimits` | Equalizers, pullbacks, and sheaf verification criteria in `CommSAlgebraOver A`. |

## Paper Modules (`Papers/arxiv_2609_00299/`)

| Module | `CC.tex` Sections / Labels | Key Declarations |
| :--- | :--- | :--- |
| `PrimeSpectrumZ.lean` | Sec 1, Sec 7 | `PrimeSpectrum ℤ` point/Zariski open classification, `zInvPNonneg`, Sierpiński space `Prop`, `GlobalCurveSpace` amalgam pushout (`isPushout_globalCurveSpace`), $T_0$/irreducibility/compactness. |
| `ArithToposDiagram.lean` | Sec 1 | `RankOneSubgroup`, `PicSpecZ`, `OrderedRankOne`, `linearOrder_rankOneSubgroup_eq_orderedRankOne`, `ArithToposPoint`, `JacSpecZBar`, commutative diagrams `arithKappa_comp_arithTheta` and `extArithKappa_comp_extArithTheta`. |
| `RiemannSphereTwistor.lean` | Sec 1, 5, 6, 7.2 | `onePointComplexHomeomorphCP1`, `twistorRealInvolution` ($z \mapsto -1/\bar{z}$ matching `TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0`), anti-holomorphicity (`contMDiff_twistorRealInvolution`, `mfderiv_twistorRealInvolution_smul`, `not_mdifferentiableAt_twistorRealInvolution`), Simpson's `twistorRealInvolution_units_smul`, `OddNatPos`, `oddFrobTwistorMap`. |
| `SphericalHopf.lean` | Sec 1, Sec 2 | `f12Base`, `f12ToEmHom`, `sphericalF12TensorIso`, `naivePointwise_eps_ne_neg_one`, `f12Coproduct`, `f12Points`, `instCommMonoidF12Points`, `instCommGroupF12Points`, `NilThree` and `ZMod 2 × ZMod 2` counterexamples. |
| `BombelliAlgebra.lean` | Sec 3 | `BombelliMu4`, `bombelliAlg`, `bombelliGenJ`, `bombelliHomEquiv`, `bombelliMap`, `bombelliEmHomEquiv`. |
| `P1SpaceSheaf.lean` | Sec 3 | `P1Point` (`{+, -, η}`), `P1Space`, `opens_p1Space_eq_cases`, `p1GluedPresheaf`, `p1GluedSheaf`. |
| `P1F12Line.lean` | Sec 3 | `ZGe0Mon`, `ZLe0Mon`, `ZIntMon`, `p1StructureSheaf`, `p1AlgTopIsoF12`, `P1F12Points`, `isColimitP1F12PointsCocone`, `p1F12PointsEquivOnePoint`, `p1F12PointsEquivProjLine`. |
| `UnfoldedLine.lean` | Sec 3 | `bombelliQuotientAlgIso`, `xAlgPlus`, `xAlgMinus`, `xAlgGeneric`, `xStructureSheaf`, `xAlgTopIsoBombelliBase`. |
| `UnfoldedPoints.lean` | Sec 3 | `XF12Points`, `isColimitXF12PointsCocone`, `isEmpty_xF12Points_of_no_sqrt_neg_one`, `isEmpty_xF12Points_real`, `xF12PointsEquivSumOnePoint`, `xF12PointsComplexEquiv`, `xF12PointsEquivOnePointOfCharTwo`. |
| `TwistorLine.lean` | Sec 1, Sec 4 | `alphaP1Point`, `p1AlphaQuotientHomeomorphSierpinski`, `stabilizer_alphaZMod2_eta`, `alphaPlusIso`, `alphaPlusHom_unique`, `alphaGeneric_genJ_unique_of_plus_compat`, `alphaGenericFixedIsoF12`, `cInftySheaf`. |
| `TwistorEquivariance.lean` | Sec 4, Sec 5, Sec 6 | `CInftyPoints`, `cInftyComplexEquiv`, `conjCInftyPoints`, `cInftyComplexEquiv_conjCInftyPoints`, `mfderiv_conjCInftyPoints_via_equiv_smul`, `omegaSpatialComplexEquiv`, `omegaSmulCInftyPoints`, `simpson_twisted_equivariance`. |
| `FiniteCurveSheaf.lean` | Sec 7 | `FinPrimeMonoid`, `finPrimeStalkAlg`, `finCurveSheaf`, `finCurveToF12`, `finCurveGenericStalkIsoF12`, `finCurvePrimeStalkIso`, `finCurveFrobenius`, `finCurveOpenFrobFixedIsoF12`. |
| `GlobalCurve.lean` | Sec 7.1 | `globalCurveSheaf`, `globalCurveToGeneric`, `globalCurveEvalPrime`, `globalCurveGenericStalkIsoF12`, `globalCurvePrimeStalkIso`, `bombelliFrobenius`, `globalCurveFrobenius`, `not_exists_even_pow_globalCurveTop_endomorphism`. |
| `GlobalCurveRigidity.lean` | Sec 7.1 | `OddArithToposObj`, `globalCurveSectionsOddArithObj`, `xPlusFrobFixedIsoF12`, `finPrimeLocalStalkFrobFixedIsoF12`, `globalCurveTopFrobFixedIsoF12`, `globalCurveTop_frobFixed_stalk_compat`, `globalCurveOddArithGlobalSectionsEquiv`, `exists_globalCurveTop_not_frobFixed`. |
| `TwistorFrobenius.lean` | Sec 7.2 | `frobXF12Points`, `frobCInftyPoints`, `frobCInftyPoints_conjCInftyPoints`, `cInftyComplexEquiv_frobCInftyPoints`, `frobCInftyPoints_omegaSmul_of_mod_{one,three}`, `not_exists_even_pow_xAlgTop_endomorphism`. |
