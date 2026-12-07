# Maximal Equidistant Spacings (`arXiv:2602.18440v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical statement discrepancies encountered while formalizing Michael Puthawala, *Maximal Equidistant Spacings* (`arXiv:2602.18440v1`, `main.tex`), together with the compiling Lean 4 counterexamples and sharpened hypotheses or formulas verified in `Papers/arxiv_2602_18440/`.

All references below cite exact `\label{...}` identifiers and line numbers in `main.tex` (`arXiv:2602.18440v1`).

### 1. Equilateral Simplex Circumradius Index Shift (`prop:circumcenter-of-equi-simplex`)

- **Compiled location**: Appendix B, Proposition B.0.7 (`\label{prop:circumcenter-of-equi-simplex}`, `main.tex:2862–2887`).
- **Source statement**: For an equilateral simplex $E_{\ell,k}$ with $k$ vertices and side length $\ell$, the circumradius $\lVert v - c \rVert$ is stated as $\ell \sqrt{\frac{k}{2(k + 1)}}$.
- **Note**: $k$ vertices at pairwise distance $\ell$ form a $(k - 1)$-simplex (not a $k$-simplex). In the proof at `main.tex:2873`, replacing $\alpha^2$ by $k\alpha$ drops a coordinate term from the $k$ orthogonal axes of $\mathbb{R}^k$, yielding $\frac{k}{2(k+1)}$ in place of $\frac{k - 1}{2k}$.
- **Counterexample & repair (`Papers/arxiv_2602_18440/Background.lean`)**:
  - Counterexample: `exists_equilateral_simplex_circumradius_ne_shifted` ($k = 2$, $\ell = 1$ in $\mathbb{R}^1$, vertices $0$ and $1$, circumradius $1/2 \neq \sqrt{1/3}$).
  - Amended statement: `circumcenter_and_circumradius_of_equilateral` establishes circumradius $\ell\sqrt{(k - 1)/(2k)}$ for $1 \le k$ and $\ell \ge 0$.

### 2. Subspace-Aligning Rotation Requires Pairwise Orthogonality (`lem:existence-of-rotation-that-aligns-subspaces`)

- **Compiled location**: Appendix B, Lemma B.0.8 (`\label{lem:existence-of-rotation-that-aligns-subspaces}`, `main.tex:2889–2916`).
- **Source statement**: For $k$-tuples of vector subspaces $(V_1, \dots, V_k)$ and $(V'_1, \dots, V'_k)$ of $\mathbb{R}^n$ forming direct sums $V_1 \oplus \dots \oplus V_k$ and $V'_1 \oplus \dots \oplus V'_k$ with $\dim V_i = \dim V'_i$, there exists a rotation $U$ mapping $U V_i = V'_i$ for all $i$.
- **Note**: A general direct sum in $\mathbb{R}^n$ does not preserve pairwise angles between distinct summands, so orthonormal bases of individual $V_i$ are only mutually orthonormal when the subspaces are pairwise orthogonal ($V_i \perp V_j$ for $i \neq j$).
- **Counterexample & repair (`Papers/arxiv_2602_18440/Background.lean`)**:
  - Counterexample: `exists_iSupIndep_subspaces_no_isometry_map` (two orthogonal lines in $\mathbb{R}^2$ vs. two lines meeting at $45^\circ$, both forming direct sums of matching dimensions).
  - Amended statement: `exists_rotation_map_subspaces` requires `Pairwise (· ⟂ ·)` on both tuples and produces a determinant-$1$ linear isometry `U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`.

### 3. Orthocentric System Symmetry Requires Vertex Distinctness (`def:orthocentric-simplex`, `prop:equiv-conditions-for-orthocentricity`)

- **Compiled location**: Subsection 2.3, Definition 2.3.11 (`\label{def:orthocentric-simplex}`, `main.tex:822–827`) and Proposition 2.3.12 (`\label{prop:equiv-conditions-for-orthocentricity}`, `main.tex:831–860`).
- **Source statement**: If $x_1, \dots, x_{n+1}$ form an orthocentric $n$-simplex with orthocenter $x_0$, then omitting any point from $x_0, x_1, \dots, x_{n+1}$ yields an orthocentric simplex whose orthocenter is the omitted point.
- **Note**: When the simplex has a right angle at vertex $x_1$, its orthocenter is $x_0 = x_1$; omitting a third vertex $x_2$ leaves the repeated pair $x_0 = x_1$, which is not affinely independent.
- **Counterexample & repair (`Papers/arxiv_2602_18440/Orthocentric.lean`)**:
  - Counterexample: `exists_orthocenter_coinciding_vertex_not_isOrthocentricSystem` (vertices $(0, 0), (1, 0), (0, 1)$ in $\mathbb{R}^2$ with $x_0 = (0, 0) = x_1$).
  - Amended statement: `IsOrthocentricSystem.of_isOrthocenterOf` adds $d \ge 1$ and $x_0 \neq x_j$ for all $j \ge 1$.

### 4. Scaled and Normalized Lift in the Orthocentric Orthogonal-Matrix Criterion (`prop:equiv-conditions-for-orthocentricity`)

- **Compiled location**: Subsection 2.3, Proposition 2.3.12 part 3 (`\label{prop:equiv-conditions-for-orthocentricity}`, `main.tex:847–852`).
- **Source statement**: With $p(x) = (x, 1)$, the matrix $A$ with columns $p(x_j - x_i)$ ($j \neq i$) is orthogonal for some $i$.
- **Note**: Since $\lVert p(v) \rVert^2 = \lVert v \rVert^2 + 1 > 1$ whenever $v \neq 0$, the unscaled unnormalized columns never have unit norm, and column orthogonality requires the Egerváry scale $s = \sqrt{-\lambda_i} > 0$ in the $(d+1)$-st coordinate rather than fixed $1$.
- **Counterexample & repair (`Papers/arxiv_2602_18440/Orthocentric.lean`)**:
  - Counterexample: `exists_orthocentricSystem_unscaled_lift_not_orthogonal` exhibits an orthocentric $4$-point configuration in $\mathbb{R}^2$ and its scaling by $2$, proving the unscaled matrix is non-orthogonal for every $i$ and the scaled matrix loses column orthogonality with vertical coordinate $1$.
  - Amended statement: `isOrthocentricSystem_euclidean_tfae` characterizes orthocentric systems in $\mathbb{R}^d$ ($d \ge 1$) via the existence of $s > 0$ making the column-normalized matrix of $\mathrm{liftVec}\,(x_j - x_i)\,s$ orthogonal.

### 5. Ortho-Reflection Orthocentric Non-Degeneracy and Class Count (`prop:the-ortho-reflection-lemma-produces-orthocentric-systems`, `thm:small-orthocentric-systems-correspond-to-centers-in-mps`)

- **Compiled location**: Subsection 2.3, Proposition 2.3.15 (`\label{prop:the-ortho-reflection-lemma-produces-orthocentric-systems}`, `main.tex:920–923`) and Theorem 2.3.17 (`\label{thm:small-orthocentric-systems-correspond-to-centers-in-mps}`, `main.tex:949–966`).
- **Source statements**:
  1. If $c_1, \dots, c_I$ are affinely independent centers of $\mathcal{Y} \in \mathcal{E}\mathcal{S}$, then $c_1, \dots, c_{I-1}, c^*_I$ is an orthocentric system.
  2. An orthocentric system $c_0, \dots, c_{n+1} \in \mathbb{R}^m$ scales to centers in $\widehat{\mathcal{E}\mathcal{S}}_{\neq}(n+1, \mathbb{R}^m)$.
- **Discrepancies**:
  1. $c^*_I$ is always an orthocenter of $\triangle_{c_1, \dots, c_{I-1}}$, but $c^*_I$ coincides with $c_j$ precisely when $r_j = \sqrt{2}/2$, failing the distinctness/leave-one-out affine independence required for an $I$-point orthocentric system.
  2. The $n + 2$ points $c_0, \dots, c_{n+1}$ give a spacing with $n + 2$ classes in $\widehat{\mathcal{E}\mathcal{S}}_{\neq}(n + 2, \mathbb{R}^m)$ (as written in the proof at `main.tex:961`), not $n + 1$ classes.
- **Counterexample & repair (`Papers/arxiv_2602_18440/OrthoReflection.lean`)**:
  - Counterexample: `exists_affineIndependent_centers_projCenterCompl_not_isOrthocentricSystem` gives a $3$-class spacing in $\mathbb{R}^3$ with radii $(\sqrt{2}/2, 0, 0)$ and affinely independent centers where $c^*_2 = c_0$.
  - Amended statements: `isOrthocenterOf_projCenterCompl` (unconditional orthocenter property), `isOrthocentricSystem_update_projCenterCompl` (adds $r_j \neq \sqrt{2}/2$ for $j \neq i$ and $I \ge 3$), and `exists_isMaximalNonCoinciding_smul_of_isOrthocentricSystem` (produces `EquidistantSpacing (d + 2) m` with $2d + 2 \le m$).

### 6. Gluing Center Assignment, `0/0` Boundary Case, and Glued Extent ≤ 1 (`prop:extent-of-glueable-equidistant-spacings`, `cor:glue-site-of-gluing`, `prop:outer-inner-squash-stretch`)

- **Compiled locations**: Subsection 2.4, Proposition 2.4.8 (`\label{prop:extent-of-glueable-equidistant-spacings}`, `main.tex:1245–1297`), Corollary 2.4.9 (`\label{cor:glue-site-of-gluing}`, `main.tex:1299–1320`), and Subsection 2.6, Proposition 2.6.1 (`\label{prop:outer-inner-squash-stretch}`, `main.tex:1578–1581`).
- **Source statements & discrepancies**:
  1. In Proposition 2.4.8, when $\mathrm{ext}(\mathcal{Y})^2 + \mathrm{ext}(\mathcal{Y}')^2 = 1$ with $\mathrm{ext}(\mathcal{Y}) = \mathrm{ext}(\mathcal{Y}') = \sqrt{2}/2$, the glued extent is $\sqrt{2}/2$, whereas the rational expression $\frac{\sqrt{1 - 4e_1^2 e_2^2}}{2\sqrt{1 - e_1^2 - e_2^2}}$ degenerates to $0/0$.
  2. In Corollary 2.4.9, two glueable spacings with $\mathrm{ext}(\mathcal{Y})^2 + \mathrm{ext}(\mathcal{Y}')^2 < 1$ can glue to a spacing whose circumradius exceeds $1$, so the glued spacing need not have a glue site ($\mathrm{ext} \le 1$).
  3. In the proof of Proposition 2.6.1 (`main.tex:1580`), the definitions $c_{I-1} \coloneqq c^* + \beta e_1$ and $c_I \coloneqq c^* + (\alpha + \beta) e_1$ have their $\beta$ and $\alpha + \beta$ roles swapped relative to $c_I \in \overline{c_{I-1} c^*}$ and the norm identities at `main.tex:1598` (with $\alpha = \sqrt{1 - r_I^2 - r_{I-1}^2}$).
- **Counterexamples & repairs (`Papers/arxiv_2602_18440/GluingFormulas.lean`, `NormalForm.lean`)**:
  - Counterexamples: `glued_extent_formula_div_zero_counterexample` ($e_1 = e_2 = \sqrt{2}/2$) and `exists_glueable_not_hasGlueSite_glued` ($Y_1 = \{(\pm \sqrt{4/5}, 0)\}$, $Y_2 = \{(0, \sqrt{1/5})\}$ in $\mathbb{R}^2$, giving circumradius $\sqrt{5}/2 > 1$ and `extent = ⊤`).
  - Amended statements: `glueRadius_directGlue_of_eq_glueRadius`, `glueRadius_directGlue_eq`, `glueSite_directGlue_eq`, and `exists_outerInnerExtension` (with $c_{\mathrm{in}} = c^* + \beta e$, $c_{\mathrm{out}} = c^* + (\alpha + \beta) e$).

### 7. Inner-Class Radius Lower Bound at $I = 2$ (`cor:nec-conditions-on-radius-for-maximal-equidistant-spacing`)

- **Compiled location**: Subsection 2.6, Corollary 2.6.2 (`\label{cor:nec-conditions-on-radius-for-maximal-equidistant-spacing}`, `main.tex:1621–1627`).
- **Source statement**: Let $\mathcal{Y} \in \widehat{\mathcal{E}\mathcal{S}}$ have inner class $I$; then $r_I \ge \frac{\sqrt{2}}{2}$.
- **Note**: For $I = 2$, both centers coincide and both classes are inner classes satisfying $r_0^2 + r_1^2 = 1$; thus one class can have $r_i < \frac{\sqrt{2}}{2}$ (while at least one class satisfies $r_i \ge \frac{\sqrt{2}}{2}$). Universal $r_i \ge \frac{\sqrt{2}}{2}$ holds for all inner classes when $I \ge 3$ (and strictly when $\mathcal{Y} \in \widehat{\mathcal{E}\mathcal{S}}_{\neq}$).
- **Counterexample & repair (`Papers/arxiv_2602_18440/RadiusCriteria.lean`)**:
  - Counterexample: `exampleRhombus_inner_radius_lt` uses `exampleStretchedRhombus` ($I = 2$, radii $3/5 < \sqrt{2}/2$ and $4/5$).
  - Amended statements: `EquidistantSpacing.IsMaximal.sqrt_two_div_two_le_radius_of_isInnerClass` ($3 \le I$) and `EquidistantSpacing.IsMaximal.exists_isInnerClass_and_sqrt_two_div_two_le_radius` ($I = 2$).

### 8. Calc III Formula and $k \ge 3$ Constant-Radius Hypothesis (`cor:calc-3`)

- **Compiled location**: Subsection 2.6, Corollary 2.6.6 (`\label{cor:calc-3}`, `main.tex:1700–1716`).
- **Source statement**: If $\mathcal{Y}$ has centers $\{c_i\}_{i=1}^k = E_{\ell,k}$ with $\ell^2 = 1 - 2r^2$, then $\mathrm{ext}(\mathcal{Y})^2 = \frac{2r^2 + k}{2(k + 1)}$.
- **Discrepancies**:
  1. The claim in the proof (`main.tex:1708`) that $\lVert c_i - c_j \rVert^2 = 1 - 2r^2$ forces $r_i = r$ requires $k \ge 3$; for $k = 2$, any $r_0, r_1$ with $r_0^2 + r_1^2 = 2r^2$ satisfies $\lVert c_0 - c_1 \rVert^2 = 1 - 2r^2$.
  2. Via the equilateral simplex circumradius formula $\ell^2 \frac{k - 1}{2k}$ (Item 1 above), the squared glue radius is $\frac{2r^2 + k - 1}{2k}$ rather than $\frac{2r^2 + k}{2(k + 1)}$.
- **Counterexamples & repair (`Papers/arxiv_2602_18440/NormalForm.lean`)**:
  - Counterexamples: `exists_two_classes_center_dist_radii_ne` ($k = 2$ in $\mathbb{R}^3$ with $r_0 = 3/10$, $r_1 = 4/10$, $r = \sqrt{2}/4$) and `exists_equilateral_centers_glueRadius_sq_ne_shifted` ($k = 2$, $r = 0$ in $\mathbb{R}^1$, giving squared glue radius $1/4 \neq 1/3$).
  - Amended statements: `EquidistantSpacing.radius_eq_of_three_le_of_pairwise_center_dist` ($3 \le k$) and `EquidistantSpacing.glueRadius_sq_of_equilateral_centers`.

### 9. Positive-Radius Squash-and-Stretch Reduction Scope and Inner Radius Formula (`lem:squash-stretches-of-maximal-positive-radius-equidistant-spacings`)

- **Compiled location**: Subsection 2.6, Lemma 2.6.7 (`\label{lem:squash-stretches-of-maximal-positive-radius-equidistant-spacings}`, `main.tex:1718–1759`).
- **Source statement**: Let $\mathcal{Y} \in \mathcal{E}\mathcal{S}(I)$ have an inner class and positive radii; for $r \in (0, \frac{\sqrt{2}}{2})$, there is a squash-and-stretch isometry $f$ making the inner radius $\sqrt{\frac{I + 1 - 2r^2}{2I}}$ and all other radii $r$.
- **Discrepancies**:
  1. For coinciding centers ($\mathcal{Y} \in \widehat{\mathcal{E}\mathcal{S}}_=$ with $I \ge 3$), all classes are inner and must have radius $\sqrt{2}/2$ under any squash-and-stretch, so the outer radii cannot be moved to $r \in (0, \sqrt{2}/2)$.
  2. For $I$ total classes ($I - 1$ outer centers forming a $(I-2)$-simplex of circumradius squared $(1 - 2r^2)(I - 2)/(2(I - 1))$), the inner radius is $\sqrt{\frac{I - 2r^2}{2(I - 1)}}$ rather than $\sqrt{\frac{I + 1 - 2r^2}{2I}}$.
- **Counterexamples & repair (`Papers/arxiv_2602_18440/NormalForm.lean`)**:
  - Counterexamples: `exists_coinciding_posRadius_inner_no_squashStretch_radius` ($3$-class coinciding spacing in $\mathbb{R}^3$) and `no_spacing_three_classes_outer_half_inner_shifted` ($I = 3$, outer radii $1/2$, inner radius $\sqrt{5/8} \neq \sqrt{7/12}$).
  - Amended statements: `EquidistantSpacing.inner_radius_eq_of_outer_radii_eq` and `EquidistantSpacing.IsMaximalNonCoinciding.exists_innerSquashStretchIso_posRadius`.

### 10. Normal Form Characterization at $I = 2$ and $(k' + 1, k)$ Simplex Parameter Shift (`prop:characterization-of-equilateral-normal-form`, `prop:equidistant-spacings-from-signatures`)

- **Compiled locations**: Subsection 2.6, Proposition 2.6.9 (`\label{prop:characterization-of-equilateral-normal-form}`, `main.tex:1780–1841`) and Subsection 2.7, Proposition 2.7.9 (`\label{prop:equidistant-spacings-from-signatures}`, `main.tex:2052–2088`).
- **Source statements & discrepancies**:
  1. In Proposition 2.6.9 part 2(a), coinciding maximal spacings with $I = 2$ are automatically in equilateral normal form (`exampleStretchedRhombus` has radii $3/5, 4/5 \neq \sqrt{2}/2$ because there are no non-inner classes), so $r_i = \sqrt{2}/2$ up to rigid motion requires $I \ge 3$.
  2. In Proposition 2.6.9 (`main.tex:1793, 1797, 1801`) and Proposition 2.7.9 (`main.tex:2067–2068, 2085`), the $k'$ zero-radius centers form an equilateral simplex of $k'$ vertices (squared circumradius $\frac{k' - 1}{2k'}$) and the $k - 1$ non-inner positive-radius centers form an equilateral simplex of $k - 1$ vertices (squared circumradius $(1 - 2r^2)\frac{k - 2}{2(k - 1)}$), shifting $(k' + 1, k)$ to $(k', k - 1)$ and denominator $k' + k + 1 - 2(k'+1)r^2$ to $k' + k - 1 - 2k' r^2$.
- **Counterexamples & repairs (`Papers/arxiv_2602_18440/CanonicalCenters.lean`, `NormalFormCharacterization.lean`)**:
  - Counterexamples: `exampleStretchedRhombus_isEquilateralNormalForm_radius_ne`, `canonicalInnerRadius_two_one_ne_unshifted`, and `no_spacing_two_zero_one_pos_inner_radius_unshifted` (for $(k', k) = (2, 1)$, $r = 1/2$, any $3$-class spacing with two zero-radius classes has inner radius $\sqrt{3/4} \neq \sqrt{5/8}$).
  - Amended statements: `normalFormDenom`, `normalFormAlphaZero`, `normalFormAlphaPos`, `normalFormInnerRadius`, `EquidistantSpacing.CentersCoincide.isEquilateralNormalForm_iff_of_three_le`, and `EquidistantSpacing.IsMaximalNonCoinciding.isEquilateralNormalForm_iff_canonical`.

### 11. Full Sorting Requirement in Coinciding Signature Realization (`prop:equidistant-spacings-from-signatures`)

- **Compiled location**: Subsection 2.7, Proposition 2.7.9 part 2 (`\label{prop:equidistant-spacings-from-signatures}`, `main.tex:2057`).
- **Source statement**: For any signature $s = (0, (d_1, \dots, d_k))$ with $k \ge 1$, there exists $\mathcal{Y} \in \widehat{\mathcal{E}\mathcal{S}}_=(k, \mathbb{R}^{\sum d_i})$ with $\mathrm{sig}(\mathcal{Y}) = s$.
- **Note**: Because coinciding-center spacings have no distinguished inner class, $\mathrm{sig}(\mathcal{Y})$ sorts all positive class dimensions $d_1 \ge d_2 \ge \dots \ge d_k$ in nonincreasing order (`s.IsFullySorted`). Thus an unsorted signature such as $(0, (1, 2))$ cannot be realized with coinciding centers.
- **Counterexample & repair (`Papers/arxiv_2602_18440/CanonicalRealization.lean`)**:
  - Counterexample: `not_exists_centersCoincide_signature_eq_of_not_isFullySorted` (proving no coinciding-center spacing of any $(I, n)$ can have signature $s$ unless `s.IsFullySorted`).
  - Amended statement: `realizeSignatureEqZero` and `exists_isMaximalCoinciding_of_mem_maxValidSignaturesEq` assume `s.IsFullySorted` (built into `maxValidSignaturesEq`).

### 12. Inner-Swap Squash-and-Stretch in $n \ge 4$ and Rigid-Motion Hypothesis in `lem:signatures-coincide-means-isometric-by-rotation`

- **Compiled locations**: Subsection 2.5 Definition 2.5.2 (`\label{def:squash-stretch}`, `main.tex:1388–1412`), Subsection 2.7 Lemma 2.7.2 (`\label{lem:signatures-are-invariant-under-isometries}`, `main.tex:1926–1938`), Lemma 2.7.4 (`\label{lem:signatures-coincide-means-isometric-by-rotation}`, `main.tex:1960–1987`), Theorem 2.7.6 (`\label{thm:maximal-equidistant-spacings-are-isometric-iff-same-signature}`, `main.tex:1995`), Proposition 2.7.12 (`\label{prop:sig-as-a-map-on-iso-classes-of-mps}`, `main.tex:2193`), and Theorem 2.7.13 (`\label{thm:sig-is-a-bijection-on-maximal-equidistant-spacings}`, `main.tex:2214`).
- **Discrepancies**:
  1. In Lemma 2.7.2, Theorem 2.7.6, Proposition 2.7.12, and Theorem 2.7.13: for $n \ge 4$, an unrestricted squash-and-stretch map can swap the inner class with a positive-radius outer class of different dimension, turning $(1, [1, 2])$ into $(1, [2, 1])$ in $\mathbb{R}^4$. Hence `AreSpacingIsometric` preserves `sortedSignature` and collapses these two signatures to a single isomorphism class, whereas preserving the inner class (`AreInnerSpacingIsometric`) makes `signature` an exact invariant and yields bijections onto all of $\hat{\mathcal{S}}_=(I, n)$ and $\hat{\mathcal{S}}_{\neq}(I, n)$ in every dimension $n$. For $n \le 3$, all signatures are automatically sorted and both relations coincide.
  2. In Lemma 2.7.4 part 1(ii), two non-coinciding maximal spacings in equilateral normal form with $k \ge 2$ and equal signatures can have distinct outer radii $r \neq r'$ (e.g. $r = 1/2$ vs. $r' = 1/3$ for signature $(1, [1, 1])$ in $\mathbb{R}^3$), in which case they require a squash-and-stretch isomorphism and cannot be related solely by a rigid motion and class permutation.
- **Counterexamples & repairs (`Papers/arxiv_2602_18440/CanonicalRealization.lean`, `NormalFormCharacterization.lean`, `SignatureProperties.lean`, `SignatureClassification.lean`)**:
  - Counterexamples: `exists_squashStretchIso_signature_ne`, `exists_areSpacingIsometric_not_areInnerSpacingIsometric`, `exists_same_maxSpacingNeqIsoClass_signature_ne` (`(1, [1, 2])` vs. `(1, [2, 1])` in $\mathbb{R}^4$), and `exists_equilateralNormalForm_same_signature_not_rigid_permute` ($r = 1/2$ vs. $r' = 1/3$ for $(1, [1, 1])$ in $\mathbb{R}^3$).
  - Amended statements: `EquidistantSpacing.IsMaximal.areInnerSpacingIsometric_iff_signature_eq`, `EquidistantSpacing.IsMaximal.areSpacingIsometric_iff_sortedSignature_eq`, `EquidistantSpacing.IsMaximal.areSpacingIsometric_iff_signature_eq_of_le_three`, `exists_properRigid_permute_of_nonCoinciding_same_outerRadius_signature_eq`, `areInnerSpacingIsometric_of_nonCoinciding_signature_eq`, and both `MaxSpacingInnerIsoClass` / `MaxSpacingIsoClass` bijection equivalences.

### 13. Class Count Lower Bound $m + k \ge 2$ at $I = 1$ (`prop:properties-of-signatures`)

- **Compiled location**: Subsection 2.7, Proposition 2.7.8 part 3 (`\label{prop:properties-of-signatures}`, `main.tex:2024`).
- **Source statement**: For $\mathcal{Y} \in \widehat{\mathcal{E}\mathcal{S}}(I, \mathbb{R}^n)$ with $n \ge 1$ and $\mathcal{Y} \in \widehat{\mathcal{E}\mathcal{S}}_=$, $m + k \ge 2$.
- **Note**: When $I = 1$ and $n \ge 1$, the centered sphere $S^{n-1}_{1/2}(0)$ (signature $(0, [n])$) is maximal in $\widehat{\mathcal{E}\mathcal{S}}_=(1, \mathbb{R}^n)$ with $m + k = 1 < 2$. (When $I = 1$ is excluded or $I \ge 2$, $m + k \ge 2$ holds.)
- **Counterexample & repair (`Papers/arxiv_2602_18440/SignatureProperties.lean`)**:
  - Counterexample: `exists_isMaximalCoinciding_one_one_signature` at $(I, n) = (1, 1)$ with signature `(0, [1])`.
  - Amended statement: `EquidistantSpacing.IsMaximal.signature_properties` asserts `1 ≤ Y.signature.classCount` alongside the $I = 2$ and $I \ge 3$ conditions.

### 14. Valid-Signature Inequality and Generator Bounds (`def:valid-signatures`, `alg:generation-of-all-hat-sc-eq`, `alg:generation-of-all-hat-sc-neq`)

- **Compiled locations**: Subsection 2.7, Definition 2.7.10 (`\label{def:valid-signatures}`, `main.tex:2154–2167`), Algorithm 1 (`\label{alg:generation-of-all-hat-sc-eq}`, `main.tex:2425–2440`), and Algorithm 2 (`\label{alg:generation-of-all-hat-sc-neq}`, `main.tex:2443–2459`).
- **Source statements & discrepancies**:
  1. Definition 2.7.10 defines $\mathcal{S}(I, n)$ via $m + k + \sum_{i=1}^k d_i - 2 \le n$ and $\hat{\mathcal{S}}_=(I, n) \subseteq \mathcal{S}(I, n)$. For any coinciding maximal spacing with $I \ge 3$ and $m = 0$, $\sum d_i = n$ so $m + k + \sum d_i - 2 = I + n - 2 > n$, excluding $(0, [2, 1, 1]) \in \hat{\mathcal{S}}_=(3, 4)$ and $(0, [1, 1, 1]) \in \hat{\mathcal{S}}_=(3, 3)$.
  2. In Algorithm 1 (`alg:generation-of-all-hat-sc-eq`), the $N = 0$ branch inserts $(1, (-1))$; mathematically $N = 0$ has no valid signatures (all total sums satisfy $m + \sum d_i \ge 1$). In Algorithm 2 (`alg:generation-of-all-hat-sc-neq`), $\in \{0, N - 1\}$ and $\in \{1, N - m\}$ represent integer intervals $\{0, \dots, N - 1\}$ and $\{1, \dots, N - m\}$.
- **Counterexample & repairs (`Papers/arxiv_2602_18440/SignatureCombinatorics.lean`)**:
  - Counterexample: `not_naiveIneq_example_0_211` for $(0, [2, 1, 1]) \in \mathrm{maxValidSignaturesEq}\,3\,4$.
  - Amended definitions: `validSignatures` splits the coinciding inequality $\sum d_i \le n$ from the non-coinciding inequality $m + k + \sum d_i - 2 \le n$, and `genMaxSignaturesEqWithSum` / `genMaxSignaturesNeqWithSum` use `Finset.Icc` intervals and return `∅` at $N = 0$.

### 15. Partition Counting Formulas at $n = 0$ and $n \ge 4$ (`prop:counting-maximal-equidistant-spacings`)

- **Compiled location**: Subsection 2.7, Proposition 2.7.16 (`\label{prop:counting-maximal-equidistant-spacings}`, `main.tex:2463–2499`).
- **Source statements**: For every $n \in \mathbb{N}$:
  (1) $\#(\bigcup_I \widehat{\mathcal{E}\mathcal{S}}_=(I, n)/\cong) = 1 + p(n)$,
  (2) $\#(\bigcup_I \widehat{\mathcal{E}\mathcal{S}}_{\neq}(I, n)/\cong) = \sum_{i=1}^{n-1} p(i)$,
  (3) $\#(\bigcup_I \widehat{\mathcal{E}\mathcal{S}}(I, n)/\cong) = \sum_{i=0}^{n} p(i)$.
- **Discrepancies**:
  1. At $n = 0$, the unique coinciding maximal signature is $(1, [])$ (since $(0, [])$ has $I = 0$ classes), giving count $1$ rather than $1 + p(0) = 2$. Formula (1) holds for all $n \ge 1$.
  2. For non-coinciding spacings, there are two obstructions to (2) and (3) when $n \ge 4$: first, under `AreInnerSpacingIsometric`, $d_1$ is unordered relative to $d_2 \ge \dots \ge d_k$, and the exact count for all $n$ is $\sum_{t < n} \sum_{p \vdash t} ((n + 1 - t) - \max(2, \#p))$ (at $n = 4$, giving $7$ non-coinciding and $13$ total classes vs. $6$ and $12$); second, for $n \ge 5$, even under unrestricted `AreSpacingIsometric` (`MaxSpacingNeqIsoClass`), partitions $p$ of $t$ with $\#p > n + 2 - t$ (such as $[1, 1, 1, 1]$ at $n = 5$, $t = 4$, requiring $I \ge 4$ while $n + 2 - t = 3$) violate $m \ge 0$, so the class count is strictly smaller than $\sum_{i=1}^{n-1} p(i)$.
- **Counterexamples & repairs (`Papers/arxiv_2602_18440/SignatureCombinatorics.lean`, `SignatureClassification.lean`)**:
  - Counterexamples: `card_allMaxSignaturesEqInDim_zero_ne_one_add_partition`, `natCard_maxSpacing_dim_zero_eq_and_ne` ($n = 0$); `card_finsetAllMaxSignaturesNeqInDim_four_ne_sum_partition`, `card_finsetAllMaxSignaturesInDim_four_ne_sum_partition`, `natCard_maxSpacing_dim_four` ($n = 4$); `natCard_sigmaMaxSpacingNeqIsoClass_five_lt` ($n = 5$).
  - Amended statements: `natCard_sigmaMaxSpacingEqIsoClass` ($1 \le n$), `natCard_sigmaMaxSpacingNeqInnerIsoClass` (all $n$), `natCard_sigmaMaxSpacingNeqInnerIsoClass_of_le_three` ($n \le 3$), and `natCard_sigmaMaxSpacingInnerIsoClass_of_le_three` ($n \le 3$).

### 16. Self-Pair Guard $i \neq j$ in Verification Algorithm (`alg:verification-of-equidistant-spacing`)

- **Compiled location**: Subsection 2.8, Algorithm 3 (`\label{alg:verification-of-equidistant-spacing}`, `main.tex:2577–2583`).
- **Source statement**: The pairwise orthogonality loop iterates over `for i, j in I × I` and rejects whenever $\langle e_i^{(k_i)}, e_j^{(k_j)} \rangle \neq 0$.
- **Note**: Including diagonal pairs $i = j$ tests $\langle e_i^{(1)}, e_i^{(1)} \rangle = 1 \neq 0$ whenever class $i$ has positive-dimensional affine span ($d_i \ge 1$), causing the unfiltered loop to return `false` on any valid equidistant spacing with at least two points in some class.
- **Counterexample & repair (`Papers/arxiv_2602_18440/Algorithm.lean`)**:
  - Counterexamples: `step2_unfiltered_self_pair_false` (general theorem showing the unfiltered step returns `false` on every positive-dimensional spacing) and `step2UnfilteredCheck_benchmarkRhombus_eq_false` (unit-side rhombus witness).
  - Amended statement: `verifySpacingLists` and `verifySpacingFinsets` guard the orthogonality loop with $i \neq j$, proved sound and complete in `verifySpacingLists_eq_true_iff` and `verifySpacingFinsets_eq_true_iff`.

## Source & Attribution

- **Title**: *Maximal Equidistant Spacings*
- **Author(s)**: Michael Puthawala
- **Copyright**: Copyright © 2025 Michael Puthawala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18440 (`arXiv:2602.18440v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory formalizes Michael Puthawala's paper *Maximal Equidistant Spacings* (`arXiv:2602.18440v1`, `main.tex`, Sections 2.1–2.8 and Appendix B) in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All declarations live inside `namespace Papers.arxiv_2602_18440` and build directly on canonical `Mathlib` carriers (`EuclideanSpace ℝ (Fin n)`, `AffineSubspace ℝ`, `Affine.Simplex`, `Affine.Triangle.orthocenter`, `Metric.sphere`, `≃ᵃⁱ[ℝ]`, `≃ₗᵢ[ℝ]`, `Submodule.reflection`, `ℝ≥0∞`, `Nat.Partition`, `Multiset.sort (· ≥ ·)`, and `Asymptotics.IsBigO`).

Several edge cases, index-shift conventions, and `n ≥ 4` / `n = 0` / `n = 4` / `n = 5` statement discrepancies in `arXiv:2602.18440v1` are resolved with sharp boundary hypotheses and compiling counterexamples; these are documented in detail in `## Formalization Notes`. In particular, for Subsection 2.7 in `n ≥ 4`, the formalization verifies both the inner-preserving equivalence (`AreInnerSpacingIsometric`, which preserves `signature` and bijects with $\hat{\mathcal{S}}(I, n)$ in every dimension) and the unrestricted equivalence (`AreSpacingIsometric`, which preserves `sortedSignature` and merges `(1, [1, 2])` with `(1, [2, 1])` in $\mathbb{R}^4$).

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2602_18440.lean` | Full paper umbrella | Re-exports all 17 modules in `Papers.arxiv_2602_18440`. |
| `Papers/arxiv_2602_18440/Background.lean` | Appendix B (`Def B.0.1`–`Lem B.0.8`) | Affine spans, convex hulls, point reflection, edge-difference spans, orthogonal projection, equilateral simplex circumradius $\ell\sqrt{(k-1)/(2k)}$, and subspace-aligning rotations. |
| `Papers/arxiv_2602_18440/Orthocentric.lean` | Subsection 2.3 & Appendix B (`Def 2.3.11`–`Prop 2.3.12`, `Prop B.0.6`) | Orthocentric simplices, face-projection invariance, Monge point characterization, $(d+2)$-point orthocentric systems, Egerváry parameters, scaled lifted orthogonal matrices, unique interior convex-hull point, and Gram realization. |
| `Papers/arxiv_2602_18440/Basic.lean` | Subsections 2.1–2.2 (`Def 2.1.1`–`Cor 2.2.16`) | `IsEquidistantSpacing`, bundled `EquidistantSpacing`, benchmark examples, orthogonality and recoloring lemmas, projection theorem, centers/radii, tri-part orthogonality, `constructSpacing`, and dimension feasibility. |
| `Papers/arxiv_2602_18440/OrthoReflection.lean` | Subsection 2.3 (`Lem 2.3.1`–`Lem 2.3.19`) | Ortho-reflection lemma, Zorn maximality, leave-one/two-out center projections, coinciding vs. non-coinciding partition, orthocentric centers, ambient dimension identity, small orthocentric realization, and inner-class existence/uniqueness. |
| `Papers/arxiv_2602_18440/Gluing.lean` | Subsection 2.4 (`Def 2.4.1`, `Rmk 2.4.2`, `Def 2.4.4`) | Glue sites, `ENNReal` extent, Euclidean isometry lifts, and $N$-way, binary, and direct gluings. |
| `Papers/arxiv_2602_18440/GluingExtent.lean` | Subsection 2.4 (`Ex 2.4.3`, `Prop 2.4.5`–`Cor 2.4.7`) | 2D/3D gluing benchmarks, `ext ≤ 1` characterization, squared-extent glueability characterizations, minimal dimension bounds, and same-space gluing. |
| `Papers/arxiv_2602_18440/GluingFormulas.lean` | Subsection 2.4 (`Prop 2.4.8`–`Prop 2.4.12`) | Glued extent and glue-site formulas, `0/0` boundary case, $r > 1$ counterexample, equilateral spacing extent, and Calc I & II. |
| `Papers/arxiv_2602_18440/Isometries.lean` | Subsections 2.5 & 2.7 (`Def 2.5.1`–`Rmk 2.5.6`, quotients) | Rigid-motion and class-permutation isomorphisms, squash-and-stretch maps, rhombus benchmark, combined `AreSpacingIsometric` equivalence, and `MaxSpacing*IsoClass` quotients. |
| `Papers/arxiv_2602_18440/SignatureCombinatorics.lean` | Subsection 2.7 (`Def 2.7.1`, `Def 2.7.10`–`Prop 2.7.16` combinatorial) | `SpacingSignature`, valid and maximal signature sets, `(0, [2, 1, 1])` overlap, computable target-sum and fixed-dimension enumerations, `Nat.Partition` bijections, and $n = 0, 4$ formula discrepancies. |
| `Papers/arxiv_2602_18440/RadiusCriteria.lean` | Subsections 2.6–2.7 (`Cor 2.6.2`–`Lem 2.6.5`, `Def 2.6.8`, `Def 2.7.1`) | Radius characterizations of coinciding centers and inner classes, extent-equation solvability, `IsEquilateralNormalForm`, geometric `signature` / `sortedSignature`, and `AreInnerSpacingIsometric` quotients. |
| `Papers/arxiv_2602_18440/NormalForm.lean` | Subsection 2.6 (`Prop 2.6.1`, `Cor 2.6.6`–`Lem 2.6.7`, `Thm 2.6.10`, `Prop 2.6.11`) | Outer-inner squash-and-stretch extensions, Calc III equilateral center glue radius, iterated positive-radius reduction, existence of equilateral normal forms, and isometry invariance. |
| `Papers/arxiv_2602_18440/CanonicalCenters.lean` | Subsection 2.6 (`Prop 2.6.9` parameters & coordinates) | Explicit equilateral normal form parameters (`normalFormDenom`, $\alpha_0$, $\alpha_{>0}$, $r_{\mathrm{in}}$), canonical coordinate centers, pairwise distances, orthocentricity, and off-by-one shift witness. |
| `Papers/arxiv_2602_18440/CanonicalRealization.lean` | Subsection 2.7 (`Prop 2.7.9`, 4D inner-swap) | Canonical normal-form realizations for `maxValidSignaturesNeq` and `maxValidSignaturesEq`, `IsFullySorted` witness, and the 4D `(1, [1, 2])` vs. `(1, [2, 1])` squash-and-stretch counterexample. |
| `Papers/arxiv_2602_18440/NormalFormCharacterization.lean` | Subsections 2.6–2.7 (`Prop 2.6.9`, `Lem 2.7.4`) | Orthogonal-complement proper-rotation alignment, full characterization of equilateral normal forms, signature invariance under `AreInnerSpacingIsometric`, and rigid-motion/squash-and-stretch classification lemmas. |
| `Papers/arxiv_2602_18440/SignatureProperties.lean` | Subsection 2.7 (`Lem 2.7.2`–`Prop 2.7.8`) | Invariance of `sortedSignature` and `signature`, coinciding-center determination by `dimSum = n`, combinatorial bounds (`m + k` witness at `(1, 1)`), and maximal signature membership. |
| `Papers/arxiv_2602_18440/SignatureClassification.lean` | Subsection 2.7 (`Thm 2.7.6`–`Prop 2.7.16` geometric) | Spacing-isometry iff equal signature theorems, surjectivity, quotient bijection theorems (`MaxSpacingInnerIsoClass` and `MaxSpacingIsoClass`), `n = 0..3` counts, partition counting formulas, and `n = 0, 4, 5` counterexamples. |
| `Papers/arxiv_2602_18440/Algorithm.lean` | Subsection 2.8 (`Alg 3`, `Thm 2.8.1`) | Recursive Gram–Schmidt orthonormalization, `verifySpacingLists` / `verifySpacingFinsets`, soundness and completeness, `i ≠ j` guard witness, and $O(n^2 \#(\mathcal{Y}) + n^2 I^2)$ operation-count bound. |

## Verification

All modules build cleanly and pass all linter, axiom (`propext`, `Classical.choice`, `Quot.sound`), and module-system checks via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2602_18440'
lake exe axioms --module 'Papers.arxiv_2602_18440'
```
