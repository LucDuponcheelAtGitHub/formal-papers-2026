module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17846.Preliminaries.Operators
public import Papers.arxiv_2607_17846.Preliminaries.MixedNorms
public import Papers.arxiv_2607_17846.Preliminaries.Bloch
public import Papers.arxiv_2607_17846.Preliminaries.Toeplitz

/-!
# Preliminaries for the Köthe Dual of the Matricial Bloch Space

This module re-exports the Section 2 preliminary infrastructure for
Liviu-Gabriel Marcoci's paper *"Structural Properties of the Köthe Dual of the Matricial Bloch
Space"*, organized into four focused submodules:

* `Papers.«arxiv-2607.17846».Preliminaries.Operators`: $\ell_2(\mathbb{N}^+)$, bounded operator
  representation, upper-triangular matrices, diagonals, row/column sequences, Schur products,
  diagonal shifts, and diagonal operator and trace-class norms with compactness criteria.
* `Papers.«arxiv-2607.17846».Preliminaries.MixedNorms`: dyadic blocks $I_n$, mixed-norm sequence
  space $\ell(2, 1)$, matrix spaces $\mathcal{M}_{S_1}(2, 1)$, $\mathcal{M}_\infty(2, 1)$,
  $\mathcal{R}(2, 1)$, and $\mathcal{C}(2, 1)$ (`def:mixed`, `def:rowcol`), Minkowski inequalities
  (`eq:minkowski`), and Köthe duals (`eq:kothe`).
* `Papers.«arxiv-2607.17846».Preliminaries.Bloch`: diagonal projections (`lem:diagproj`), the
  matricial Bloch space $\mathcal{B}(D, \ell_2)$ and little Bloch space
  $\mathcal{B}_{0,c}(D, \ell_2)$ (`def:bloch`), and uniform coefficient and dyadic row/column
  estimates (`lem:coeff`).
* `Papers.«arxiv-2607.17846».Preliminaries.Toeplitz`: finite-support boundedness extension,
  scalar $H^\infty(D)$ and $\mathcal{B}$, upper-triangular Toeplitz matrices $T(f)$, and
  isometric Toeplitz embeddings (`lem:toeplitz`).
-/
