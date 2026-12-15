# Path TSP integrality gap

**Hong Li**<br>
School of Mathematics and Statistics, Yunnan University

We [prove in Lean 4](PathTSP/Final.lean#L42) that the integrality gap of the Held–Karp relaxation for Path TSP with prescribed endpoints $s$ and $t$ is exactly $3/2$.

For rational distances, we also verify a deterministic algorithm that returns a Hamiltonian $s$–$t$ path $P$ satisfying

$$
c(P) \le \frac{3}{2}\,c^\top x
$$

for every feasible LP solution $x$. The algorithm's work is polynomial in the input length under the formalized cost model for finite arrays and exact rational arithmetic.

OpenAI Codex assisted with the formal verification.

**Preprint** · [The Integrality Gap for Path TSP is 3/2 (arXiv:2612.22861)](https://arxiv.org/abs/2612.22861)

Some details of the Lean proof differ from those in the paper.
