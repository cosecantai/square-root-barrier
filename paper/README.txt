Ancillary files for the paper

    "Beyond the Square-Root Barrier: Sharp Coefficient Inequalities and Extremal Rooted Forests"
    by Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

The ancillary material includes formal proofs in Lean 4 with Mathlib and finite
checks of the examples.

FILES

  README.md
      The statements proved, the layout of the development, the list of axioms used,
      the differences from the proofs in the paper, and the build instructions.

  SquareRootBarrier.lean, SquareRootBarrier/, lakefile.toml, lean-toolchain, lake-manifest.json
      The Lean development.

      SquareRootBarrier/Order.lean, Gap.lean, Steps.lean
          Coefficients, ratios and the shifted expansion under block replacements.
      SquareRootBarrier/Compact.lean, Family.lean
          Compact families of products and existence of extremal rows.
      SquareRootBarrier/Variation.lean, Products.lean, Roots.lean, Move.lean
          Separation by alternating signs, Newton's identities, real roots and perturbation.
      SquareRootBarrier/Main.lean, Consequences.lean, Ratios.lean
          The simultaneous comparisons of Theorem 2.1 and the expansion in Theorem 3.1.
      SquareRootBarrier/Spectral.lean
          The spectral comparison used in Theorem 5.1.
      SquareRootBarrier/Graph.lean, Forest.lean
          The determinant inequality of Theorem 1.1.
      SquareRootBarrier/Fourier.lean
          The Fourier coefficient comparison of Lemma 6.2.

      The paper gives the matrix-forest identity, the graph equality cases, the
      general Moore component arguments and the uniform analytic estimates of
      Theorem 6.1. See README.md for the precise scope of the formalization.

  scripts/checks.py
      Integer checks for the coefficient inequalities and the graph examples.

HOW TO REPRODUCE

  Install elan (the Lean toolchain manager) and Git. In the directory containing
  lakefile.toml run

  lake exe cache get && lake build

  To list the axioms, put the following lines in a file Axioms.lean and run
  "lake env lean Axioms.lean".

      import SquareRootBarrier
      #print axioms SquareRootBarrier.coefficient_comparison
      #print axioms SquareRootBarrier.Strong.explicit
      #print axioms SquareRootBarrier.Strong.rigid
      #print axioms SquareRootBarrier.Strong.strict
      #print axioms SquareRootBarrier.strict_ratios
      #print axioms SquareRootBarrier.expand_injective
      #print axioms SquareRootBarrier.Cone.adjacent
      #print axioms SquareRootBarrier.Below.tails
      #print axioms SquareRootBarrier.spectral_comparison
      #print axioms SquareRootBarrier.newton_gap
      #print axioms SquareRootBarrier.triangle_free_comparison
      #print axioms SquareRootBarrier.laplacian_lower_bound
      #print axioms SquareRootBarrier.mass_distance
      #print axioms SquareRootBarrier.transfer_bound
      #print axioms SquareRootBarrier.transfer_cases

  Each line of the output must list exactly propext, Classical.choice and Quot.sound.

  To run the finite checks with Python 3.10 or later, use

  python3 scripts/checks.py

  To typeset the paper, run pdflatex square_root_barrier.tex in paper/ three times.
