# Spec for the third search code, check of P={1,3,5,7}, no half-pivots
(Packaged copy: paths of the private working tree have been redacted, marked [redacted]; otherwise unchanged. The files it names are not packaged under those names.)
Write it from this spec without reading rv.rs, main.rs or myenum.rs; compare with the old outputs only at the end. Put everything in [redacted] and run every job through the memory-capped launcher, ceiling 300 MB.
Old outputs for the final comparison: [redacted]/SigmaA.txt and SigmaB.txt; the HJ files k88c / k87 / k87c under [redacted].

1. **Model.**
   - k = 8; holes C = {0,2,4,6,8}; R(0) = {0} and R(c) = [-c, c].
   - A type is given by (c, c', n, rho, rho'), with c != c' in C, D = c' - c, and n a nonzero integer of the same sign as D. Then s = D/n, j = (n(N-c') + rho - rho')/D, and Q(N) = j(N-c) - rho.
   - The class of the type is {x in C : n(x-c)/D is an integer}. With e = n(x-c)/D, the residue at x is r_x = rho + e(c'-x) - (x-c)(rho-rho')/D. Discard the type if any r_x is not an integer, or if its own integrality class mod 2520 (D divides n(N-c') + rho - rho') is empty.
   - The interval at x is [(r_x-1)s, (r_x+1)s]. It must meet R at both c and c'; at hole 0, "meets" means |r_0| <= 1.
   - Identify types by the exact rational coefficients of Q.
   - Diagnostic checks before any search:
     - A = (2,8,1,0,-1) gives (N-2)(N-7)/6 with class {2,8}.
     - B = (0,4,1,-9,0) gives (N-4)(N-9)/4 with r_8 = 1.
     - C1 = (0,6,1,-1,0) gives (N-1)(N-6)/6.
2. **Method I (complete, and different from earlier codes).** Search depth-first over at most 4 types, kept in canonical order: step non-increasing, ties broken by coefficients.
   - At each node let U(c) be the uncovered measure of R(c) for c >= 1, M = sum U(c), and r = 4 - depth.
   - The next type must satisfy all of:
     - s <= the previous step, and strictly later in the order when steps tie;
     - r*cap(s) >= M, where cap(s) = sum min(2s, U(c));
     - positive-measure overlap with the uncovered set.
   - Last slot: build it directly, so its interval contains every uncovered piece and its class contains every hole that still has pieces.
   - Record a set when M = 0 and it passes an explicit range-minimality check. Apply the joint residue condition only at record time.
   - Completeness note to write in NOTES:
     - each remaining member has step at most the next one's, so it covers at most cap of what is left;
     - a necessary member's private region has positive measure.
   - Cap: 5*10^9 nodes; report UNRESOLVED if the cap is hit. Progress and ETA every 30 s, and a checkpoint per depth-0 candidate.
3. **Expected results**, taken from HJ k88c/k87 and HI SigmaA:
   - With the joint residue condition: 519 range-minimal covers (1 of size 7, which must equal Sigma_B(a), and 518 of size 8). Exactly 32 have T empty, and they must match, as sets of polynomials, the 32 `P=1,3,5,7|H=` lines of [redacted]/SigmaA.txt. Entries there are (c, c', n, rho, rho') with signed n.
   - Without it: 6 covers of size 7. The size-8 count has no prior value; report it.
   - Also report a strict-hole-0 variant (r_0 = 0). Its covers must be a subset of the above.
4. **Controls.**
   - The same code run over all configurations:
     - k=6, 6 slots, no joint condition: 575 covers (433 + 142);
     - k=8, 6 slots: 0 covers;
     - k=8, 7 slots: 8 without the joint condition, 3 with it, element-wise equal to k87 / k87c.
   - Negative control: requiring r*cap(s)/2 >= M must lose solutions in this configuration.
   - Deleting any one type from each of the 32 families must leave a set that is not a cover.
5. **Meaning.** If element-wise equality holds with RESOLVED status, the 32 families stand on three independent runs. Any extra T-empty family is a TENSION row: it blocks, and it needs a certificate or a cover search.

(T is the set of holes among C at which no member has residue 0. "Configuration": P = set of a with pivot speed N-a present; H = half-pivots 2N-2a-1 present, a in {1..7}; the holes are the segments left uncovered. For the all-configurations controls you need the hole ranges: for hole c, range [-c/zL, c/zR] where zL = 2 if half-pivot h_{c-1} is present (else 1) and zR = 2 if h_c is present (else 1); see [redacted: private classification document] and its corrections for which (P,H) cover every unit segment. Reading that document is allowed.)
