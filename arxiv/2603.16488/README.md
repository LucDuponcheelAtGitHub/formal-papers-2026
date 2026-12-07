# A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 3: Loops for Kinematics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Allan McRobie's preprint *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 3: Loops for Kinematics* (`arXiv:2603.16488v1`, 2026-03-17).

## Source & Attribution

- **Title**: *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 3: Loops for Kinematics*
- **Author(s)**: Allan McRobie
- **Copyright**: Copyright © 2026 Allan McRobie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16488 (`arXiv:2603.16488v1`); arXiv math.MG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled mathematical definition, equation, loop construction, geometric integration-by-parts identity, canonical cantilever example, $\Gamma$-frame Force-Method deflection calculation, and general 3D rigid-jointed frame virtual work theorem in `arXiv:2603.16488v1` (including the explicit coordinate tables, sign conventions, and geometric decompositions in Figures 1–15 under `Figures3/`) is formalized in `namespace Papers.arxiv_2603_16488` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **4D exterior algebra & Virtual Work top form** (`Exterior4D.lean`):
  - Canonical 4D Euclidean space $\mathbb{R}^4$ (`E4`, with stress-function coordinate $\mathbf{e}_0$ and physical spatial coordinates $\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3$) and its exterior algebra $\Lambda(\mathbb{R}^4)$ (`Ext4`), equipped with a coordinate-transported Bochner interval integral (`extIntegral`).
  - 6-component bivector representations of stress resultants $\mathbf{R} = \mathbf{F} + \mathbf{e}_0 \wedge \mathbf{m}$ (`stressBivector`) and generalized infinitesimal displacements $\mathbf{Y} = \boldsymbol{\Theta} + \mathbf{e}_0 \wedge \mathbf{u}$ (`dispBivector`), corresponding to Equations (3)–(8) and Figure 3.
  - The 4D Virtual Work theorem (`virtualWork4D_eq`, Equations (9)–(10)): $\mathbf{R} \wedge \mathbf{Y} = (\mathbf{f} \cdot \mathbf{u} + \mathbf{m} \cdot \boldsymbol{\theta})\,\mathbf{e}_0 \wedge \mathbf{e}_1 \wedge \mathbf{e}_2 \wedge \mathbf{e}_3$, together with the general Clifford-to-exterior product decomposition $\mathbf{u}\mathbf{v} = \mathbf{u}\cdot\mathbf{v} + \mathbf{u}\wedge\mathbf{v}$ (`equivExterior_cl4_mul_general`) and orthogonal basis shorthand bridge (`equivExterior_cl4_mul`, `clifford_virtualWork4D_eq`, Section 1.1).

- **4D loops & rigid-body transport** (`LoopsAndTransport.lean`):
  - Smooth $C^1$ closed loops (`ClosedLoop4D`) and polygonal closed loops (`PolygonalLoop4D`) in $\mathbb{R}^4$ with oriented bivector areas $\frac{1}{2}\int_a^b \gamma(t) \wedge \gamma'(t)\,dt$ (`loopBivectorArea`) and $\frac{1}{2}\sum_k p_k \wedge p_{k+1}$ (`polyBivectorArea`), translation invariance (`loopBivectorArea_translate`, `polyBivectorArea_translate`), linear pushforward (`loopBivectorArea_mapLinear`, `polyBivectorArea_mapLinear`), coordinate projection formulas (`extCoordEquiv_loopBivectorArea_pair`, `extCoordEquiv_polyBivectorArea_pair`), and universal realization of arbitrary stress and displacement bivectors (`exists_closedLoop4D_stressBivector`, `exists_closedLoop4D_dispBivector`, `exists_polygonalLoop4D_stressBivector`, `exists_polygonalLoop4D_dispBivector`).
  - Bar moment equilibrium (`IsBarEquilibrium`, Equation (1), Figure 1a), rigid-body infinitesimal displacement kinematics (`IsRigidBodyKinematics`, Equation (2), Figure 1b), equivalence with conserved origin moments and reference velocities (`isBarEquilibrium_iff_totalMoment_eq`, `isRigidBodyKinematics_iff_refVelocity_eq`), the 4D shear transport map (`shearMap4D`), and transport invariance of 4D Virtual Work (`virtualWork4D_transport_invariant`).
  - Legendre-hybrid stress-space transformation $F(x,y,z) = -\phi + x\xi + y\eta + z\zeta$ (`legendreHybridMap`, `exteriorMap_legendreHybridMap_stressBivector`), dual stress-space triangular force loop (`beamForceLoop`, `polyBivectorArea_beamForceLoop`, Figure 6a), evolving local bending-moment loop (`beamLocalStressLoop`, `beamLocalStressLoop_vertices`, `polyBivectorArea_beamLocalStressLoop`, Figure 6b), the $u = 2$ specialization (`beamTriangularStressLoop`, `polyBivectorArea_beamTriangularStressLoop`), and the Figure 7 flag-bivector shorthand (`beamTriangularStressLoop_moment_eq_flag`).

- **Euler-Bernoulli beam Virtual Work** (`BeamVirtualWork.lean`):
  - Compatibility (`BeamCompatibility`) and equilibrium (`BeamEquilibrium`) systems for straight Euler-Bernoulli beams on $[0, L]$, bivector slope increment (`slopeBivector_sub_eq_integral`, Equation (11), Figure 8), 3D and 4D internal virtual work volume integrals (`beamVirtualWork3D_eq`, `beamVirtualWork4D_eq`, `e4_zero_mul_beamVirtualWork3D`, Equations (12)–(13), Figure 9), 3D and 4D shear-slice volume integrals (`shear_slice_integral_eq`, `shear_slice_volume_3D`, `shear_slice_volume_4D`, Figure 11), geometric integration-by-parts decomposition (`beamVirtualWork3D_ibp_decomp`, `beamVirtualWork4D_ibp_decomp`, Equation (14), Figures 10 and 12), and the Principle of Virtual Work (`beam_principle_of_virtual_work_3D`, `beam_principle_of_virtual_work_4D`, `beam_principle_of_virtual_work_scalar`, Equations (15)–(16)).

- **Canonical elastic examples, $\Gamma$ frame, and 3D frames** (`ElasticExamplesAndFrames.lean`):
  - Material-independent cantilever virtual work decompositions (`cantilever_endMoment_virtualWork4D_general`, `cantilever_tipLoad_virtualWork4D_general`, Figure 13).
  - Linear elastic Euler-Bernoulli beams (`ElasticBeam`) and clamped cantilevers (`IsCantilever`, Figure 14): end-moment cantilever (`cantilever_endMoment_virtualWork4D`, `cantilever_endMoment_slope`: $\theta_K = M_K L / EI$; `cantilever_endMoment_tipDeflection`: $v_K = M_K L^2 / (2 EI)$; witness `cantileverEndMomentBeam`) and tip-loaded cantilever (`cantilever_tipLoad_virtualWork4D`, `cantilever_tipLoad_deflection`: $v_K = S L^3 / (3 EI)$, $\theta_K = S L^2 / (2 EI)$; witness `cantileverTipLoadBeam`; counterexample `cantilever_tipLoad_erratum_counterexample`).
  - Rigidly-jointed $\Gamma$ frame (`GammaFrame`, Section 2.4, Figure 15): member-by-member 4D integration by parts cancelling corner joint rotation virtual work (`gammaFrame_virtualWork4D_eq_tipDeflection`), general Force-Method cuboid + pyramid 4D virtual work decomposition and tip deflection $\delta_C = \frac{F L^2}{EI}(H + \frac{L}{3})$ for any tip-loaded $\Gamma$ frame (`gammaFrame_tipLoad_colVirtualWork4D`, `gammaFrame_tipLoad_beamVirtualWork4D`, `gammaFrame_tipLoad_virtualWork4D`, `gammaFrame_tipLoad_deflection`), and explicit non-degenerate witness (`gammaFrameUnderTipLoad`, `gammaFrameUnderTipLoad_hypotheses`, `gammaFrameUnderTipLoad_tipDeflection`).
  - General rigid-jointed 3D spatial frames (`Frame3D`, `FrameEquilibrium`, Abstract, Sections 1, 1.2, 2, and 3): 4D Principle of Virtual Work (`frame3D_virtualWork4D_eq`), vanishing virtual work under global infinitesimal rigid-body motions (`frame3D_rigidMotion_virtualWork4D_eq_zero`), and a concrete non-degenerate 3D spatial L-frame witness (`spatialLFrame`, `spatialLFrameEquilibrium`, `spatialLFrameEquilibrium_nondegenerate`).

## Formalization Notes

- **Tip deflection of a uniform elastic cantilever with transverse tip load** (Section 2.3, `main3.tex:346`, `arXiv:2603.16488v1`):
  In the second paragraph of Section 2.3, equating the pyramidal internal virtual work $\frac{1}{3} (S L / EI) \cdot (S L) \cdot L = \frac{S^2 L^3}{3 EI}$ (explicitly stated in the preceding sentence at `main3.tex:345` and in Figure 14b, `Figures3/TwoExamples3D2025.pdf`) to the external virtual work $S v_K$ yields $v_K = \frac{S L^3}{3 EI}$, whereas `main3.tex:346` prints $v_K = S L^3 / EI$ without the factor $1/3$.
  - Formal counterexample (under standard Lean axioms and all standing cantilever hypotheses): `Papers.arxiv_2603_16488.cantilever_tipLoad_erratum_counterexample` in [ElasticExamplesAndFrames.lean](Papers/arxiv_2603_16488/ElasticExamplesAndFrames.lean) constructs the unit uniform elastic cantilever `cantileverTipLoadBeam 1 1 1` ($L = 1$, $EI = 1$, $S = 1$, $M_K = 0$) and proves $v_K = \frac{1}{3} \neq \frac{S L^3}{EI} = 1$.
  - Sharp repaired theorem: `Papers.arxiv_2603_16488.cantilever_tipLoad_deflection` proves $v_K = \frac{S L^3}{3 EI}$ and $\theta_K = \frac{S L^2}{2 EI}$ for every clamped uniform linear-elastic cantilever with $M_K = 0$ and tip shear $S$.

## Module Structure

| Module | Source Section(s) | Main Declarations |
| :--- | :--- | :--- |
| [Exterior4D.lean](Papers/arxiv_2603_16488/Exterior4D.lean) | Sections 1.1, 1.2, 2 (Eqns. 3–10, Figs. 2–3) | `E4`, `E3`, `Ext4`, `extIntegral`, `stressBivector`, `dispBivector`, `unitVol4`, `virtualWork4D_eq`, `equivExterior_cl4_mul_general`, `clifford_virtualWork4D_eq` |
| [LoopsAndTransport.lean](Papers/arxiv_2603_16488/LoopsAndTransport.lean) | Sections 1, 1.2, 2.2.1 (Eqns. 1–2, Figs. 1, 3–4, 6–7) | `ClosedLoop4D`, `loopBivectorArea`, `PolygonalLoop4D`, `IsBarEquilibrium`, `IsRigidBodyKinematics`, `shearMap4D`, `virtualWork4D_transport_invariant`, `legendreHybridMap`, `beamForceLoop`, `beamLocalStressLoop`, `beamTriangularStressLoop` |
| [BeamVirtualWork.lean](Papers/arxiv_2603_16488/BeamVirtualWork.lean) | Section 2.2 (Eqns. 11–16, Figs. 5, 8–12) | `BeamCompatibility`, `BeamEquilibrium`, `slopeBivector_sub_eq_integral`, `beamVirtualWork3D_eq`, `beamVirtualWork4D_eq`, `shear_slice_volume_3D`, `shear_slice_volume_4D`, `beamVirtualWork4D_ibp_decomp`, `beam_principle_of_virtual_work_4D` |
| [ElasticExamplesAndFrames.lean](Papers/arxiv_2603_16488/ElasticExamplesAndFrames.lean) | Abstract, Sections 1, 1.2, 2, 2.3, 2.4, 3 (Figs. 13–15) | `cantilever_*_general`, `ElasticBeam`, `cantilever_endMoment_*`, `cantilever_tipLoad_*`, `GammaFrame`, `gammaFrame_tipLoad_*`, `gammaFrameUnderTipLoad*`, `Frame3D`, `frame3D_virtualWork4D_eq`, `spatialLFrameEquilibrium` |
| [../arxiv-2603.16488.lean](Papers/arxiv_2603_16488/) | Umbrella export | Re-exports all four modules |
