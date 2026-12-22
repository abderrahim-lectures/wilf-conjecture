# Coordinator erratum on new layers and the q=4 partial search (m1)

Relative to the actual prior frontier (results/corrected-q1112-2.md Theorem 9.1 and
results/corrected-q1112-3.md Theorem E), the genuinely new completion layers certified by this
package are the 33 layers
(5,22),(5,23);
(13,54),(13,55),(13,56);
(14,57),...,(14,62);
(15,60),...,(15,65);
(16,63),...,(16,68);
(17,66),...,(17,70);
(18,69),...,(18,73).
The other 40 of the 73 re-verified layers were already inside the earlier frontiers.
Combined L_max(q) for q=4..18 is 20,23,27,31,35,39,45,48,52,56,62,65,68,70,73.

The q=4, |L|=21 branch-and-bound outputs are not checked by run.sh and are not used for any
proved statement.  The layer (4,21) remains open; 174 of its 403 residual pairs have no
certified closure.
