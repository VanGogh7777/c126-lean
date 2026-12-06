/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

import SolutionCatalysis

/-! Standard-axiom audit for the seven C126 v0.6 catalysis statements. -/

/- Theorem 1. Residual symmetry and attainable targets. -/

#print axioms _root_.C126Qualitative.approximate_reachable_iff
#print axioms _root_.C126Qualitative.positiveDefinite_exact_reachable_iff
#print axioms _root_.C126Qualitative.approximate_separable_small_correlation
#print axioms _root_.C126Qualitative.positiveDefinite_exact_separable_small_information

/- Theorem 2. A sufficient bound on retained memory. -/

#print axioms _root_.C126Memory.retained_memory

/- Supplement S4.1. Physical projector ranks and sector support. -/

#print axioms _root_.C126Pilot.Dimensions.physical_content_and_row_support
#print axioms _root_.C126Pilot.Dimensions.physical_mixed_rank_and_support
