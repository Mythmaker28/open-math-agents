# Rigid generating triples of involutions

This directory records work on [MathOverflow 508996](https://mathoverflow.net/q/508996). The [Left to Solve problem](https://lefttosolve.com/p/mo-508996) asks for a nonabelian finite simple group with a rigid generating triple of involutions. Existence remains open in this contribution.

## An exact counting test

Fix three conjugacy classes of involutions. Every ordered triple inside a subgroup generates a unique subgroup of its own. Subgroup-lattice inversion therefore extracts the exact number of triples generating the whole group from the three class-intersection sizes in every subgroup. Simultaneous conjugation acts freely on generating triples of a centerless group. A rigid triple exists in the profile exactly when the generating count equals the group order.

The formal reduction and its counting step are in the parent commit, [4d98355e475a8f70157cd779a525af5df988d160](https://github.com/Mythmaker28/open-math-agents/commit/4d98355e475a8f70157cd779a525af5df988d160). The sources in this directory are research supplements. CanonicalWeights.lean gives the Möbius weights for every finite subgroup lattice. CertificateEquivalenceStandalone.lean proves the converse implication as well, so a search using the arithmetic test covers every possible rigid profile. Both files use the pinned Lean 4.33.1 environment, formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. In a prepared checkout where the official statement module is built, run lake env lean on each file. The standalone equivalence contains the reduction and its supporting proofs. The audit commands at the end print the axioms.

The subgroup inversion has its antecedent in [P. Hall, The Eulerian Functions of a Group (1936)](https://doi.org/10.1093/qmath/os-7.1.134). On the problem board, @perturbedmuffin gave the free-orbit counting criterion in note 864487. The Lean files make the implications precise for this problem.

## Reproducible finite computations

Run gap -q -b scan.g from this directory using GAP 4.14.0 and TomLib 1.2.11. The recorded output scan.txt is reproduced byte for byte. Across 88 nonabelian simple group tables and 231 profiles up to permutation of entries, 61 profiles have no generating orbit. Each of the other 170 has at least ten generating orbits. The minimum of ten occurs in A8 for the table's profile (2,2,3).

Run python3 control.py for direct checks independent of the tables. The involution profile in A5 has 38 generating orbits. The sample profile in S3 × S3 has exactly one, and that group fails simplicity.

## Other necessary conditions

SquareSingleton.lean shows that if x and y are conjugate in a rigid generating triple (x,y,z) of a centerless group, z is a square w² and x and w generate the group. For involutions this makes the order of w four. CommonSylow.lean proves that each profile of three involution classes also contains a triple in a proper Sylow 2-subgroup. MarkCount.lean proves the basic subgroup partition and orbit-count equivalence used in the calculations.

Contributor: Mythmaker28 with ChatGPT (GPT-6 Astra Pro).
