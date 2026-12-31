# All equilibria of three and four identical point vortices on the square and hexagonal tori

Cyrus White (whiteshade15), December 2026. Computer-assisted proof, written with the help of Claude (Anthropic).

## Problem
Put N point vortices of equal circulation in a doubly periodic cell, i.e. on the torus C/(Z+tau Z).
Which arrangements do not move? They solve, for every i,

    sum_{j != i} Z(z_i - z_j) = 0,   Z(z) = zeta(z) - 2 eta_1 z + 2 pi i Im(z)/Im(tau),

and are the critical points of the periodic logarithmic energy. Since the circulations are equal, the velocities sum to zero,
so every uniformly translating equilibrium is in fact at rest. Everything is counted modulo translation.
"Labelled" counts distinguish the vortices; "types" are counted up to relabelling, z -> -z and the symmetries of the lattice.

## Results
| N | torus | labelled equilibria | types |
|---|---|---|---|
| 3 | square, tau = i | exactly 26 | 4 |
| 3 | hexagonal, tau = exp(i pi/3) | exactly 14 | 3 |
| 3 | tau = 1/10 + i | exactly 26 | 6, one of them (12 labelled) without inversion symmetry |
| 4 | square | exactly 234 | 9 |
| 4 | hexagonal | exactly 162 | 5 |

* For three vortices an equilibrium with inversion symmetry either has all three differences equal to half-periods,
  or has one vortex at a midpoint, modulo the lattice, of the other two. At tau = 1/10 + i there is a further, non-centrosymmetric type.
  It is nondegenerate, so it exists for an open set of tori (no size of that set is claimed); its Hessian determinant is negative, so it is a saddle and linearly unstable
  (the absence of inversion symmetry and the sign for these 12 are certified by `independent_check/indep3.cpp`).
* The hexagonal N=4 type with 48 labelled members also lacks inversion symmetry, but keeps a rotation of order 3 (a centre and a triangle).
* `map_N3.txt`: N = 3 on the 554 grid points tau = (i + j sqrt(-1))/40 with |tau| >= 1, 0 <= i <= 20, j <= 64.
  The complete labelled count is certified at 531 of them: 14 (166 points), 26 (359 points), 38 (6 points).
  Non-centrosymmetric equilibria occur at 15 certified points, all in a thin band running from (i,j) = (3..5, 40) to (7, 52).
  The other 23 points (`cert=0`) are numerically nearly degenerate, probably close to bifurcations; their counts are numerical only. Nothing is claimed between grid points.

## Method
1. `table.py` tabulates Z and its derivatives with rigorous error bounds (Arb ball arithmetic).
2. `enumerate.cpp` certifies each numerical solution with a Krawczyk test (existence and uniqueness in a box), then subdivides
   the whole configuration space. A box is discarded only if it lies in a uniqueness box, if a mean-value test shows F != 0,
   or by a collision lemma: for a cluster S of c nearby vortices and o in S, sum_{i in S} (z_i - z_o) F_i = 0 forces
   c(c-1)/2 <= L sum |d_ij|^2 + sum |z_i - z_o| |outer field|. The run ends with no box left.
   For N=4 only cells sorted by the labels of z_1, z_2, z_3 are visited; the program checks that the certified list is closed under these relabellings.
3. The sign of each Jacobian determinant is certified by the same Krawczyk test. Check: for the Jacobian of F they add up to
   2 (N=3) and 6 (N=4); for the Hessian this is (-1)^(N-1) times that, 2 and -6, the Euler characteristics Morse theory requires.
4. `independent_check/`: `indep3.cpp` and `indep4.cpp`, two other rigorous programs written by a separate reviewing agent (another Claude session),
   without our seeds and with their own evaluation of Z, give the same counts 26, 14, 26, 234, 162. `indep4` also uses the relabelling
   reduction; its raw lists become 234 and 162 through `merge4.py`. `closure.py` recounts the types (4, 3, 6, 9, 5). Everything shares the FLINT/Arb library.
5. `lean/Vortex.lean` (Lean 4.37.1, Mathlib v4.37.1, no `sorry`, standard axioms only) proves: velocities of identical vortices sum to
   zero and a translating equilibrium is at rest (assuming Z odd); the inversion-symmetry statement for three vortices; the collision lemma;
   the Krawczyk test, abstract and row by row as in the program. NOT in Lean: the properties of Z and the constant L, the tables, the interval
   computation, the fact that the hypotheses hold in each box, the relabelling check, the determinant signs, hence the counts themselves.

## Reproduce
`./run_all.sh` (g++, python3, numpy, scipy, python-flint; about 5 min) reproduces the column of labelled counts. Expected: every run ends
with `VERDICT ... COMPLET`, and 26/26, 14/14, 26/26, 234/234, 162/162. Independent programs (package libflint-dev), in `independent_check/`:

    g++ -O2 -w -o indep3 indep3.cpp -lflint
    ./indep3 0 1 1 ; ./indep3 0 1 hex ; ./indep3 1 10 10          # about 1 min each
    g++ -O2 -march=native -frounding-math -w -o indep4 indep4.cpp -lflint   # -frounding-math is required
    ./indep4 0 1 1 P 2 > i4_sq_P.txt ; ./indep4 0 1 hex P 2 > i4_hex_P.txt   # P = 0 and 1; 10 min and 32 min
    python3 merge4.py sq ; python3 merge4.py hex ; python3 closure.py

## Caveats
* An earlier version of the enumeration had a bug (an uninitialised read in the collision lemma) and lacked the relabelling check.
  Both were found in review and fixed, and everything was rerun.
* C++ part: ordinary double precision with a 1e-9 safety margin in every test, not directed rounding.
* Priority is not established. We found no complete list of these equilibria, but we could read only abstracts or previews
  (31 December 2026), not the full texts, of the closest works:
  - Krishnamurthy and Sakajo, Physica D 448 (2023) 133728, doi 10.1016/j.physd.2023.133728 (abstract, introduction and section openings read):
    they "obtain several fixed lattice equilibrium configurations" with 1 to 4 vortices per cell, some with unequal strengths.
    The parts we read do not claim completeness. Their introduction says that O'Neil gives a count of relative equilibria for some
    domains with particular symmetry; we have not seen that count, so it may overlap with the table above.
  - O'Neil, J. Math. Phys. 30 (1989) 1373 (abstract): some special stationary lattice configurations are shown to exist.
  - Kilin and Artemova, Regul. Chaotic Dyn. 24 (2019) 101 (abstract): steady states, three and four vortices, centrally symmetric four-vortex motions.
  - Krishnamurthy and Sakajo, Phys. Rev. E 114 (2026) 025105 (abstract): families of asymmetric stationary vortex lattices. So asymmetric
    equilibria as such are not new; whether those families include three or four identical vortices is not known to us.
  - Stremler, TCFD 24 (2010) 25 (abstract): relative equilibria of two and three vortices in periodic domains.
  Some of the equilibria listed here may appear there. What we claim is the complete, certified list for the tori above.
* Planar analogue for four identical vortices: Kim, arXiv:2609.15090.
