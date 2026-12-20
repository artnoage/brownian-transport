# Where the questions came from

[Film and subtitles](https://github.com/artnoage/brownian-transport/releases/tag/v1.0) · [Transcript](transcript.md) · [Proof guide](../paper/brownian-transport.pdf)

The opening seam, the taps and cups, and the coin are teaching examples. The dates below concern the literature. Preprint dates can precede journal publication.

**01:13 · From moving earth to a table.** Monge's 1781 problem asks how to move mass economically. Kantorovich's formulation allows mass from one source to be split across destinations. The table in the film is a finite coupling. [Historical background on optimal transport](https://link.springer.com/chapter/10.1007/978-3-030-38438-8_1).

**03:47 · The scale of a gap.** The count of visits based on a typical Brownian time is a heuristic. [Huesmann, Mattesini and Trevisan](https://arxiv.org/abs/2205.01025) studied rates for fractional Brownian motion on the flat torus. An exponent leaves the leading coefficient undetermined.

**05:12 · A second experiment.** [Sznitman's 2012 preprint](https://arxiv.org/abs/1209.4531) introduced the Brownian interlacement model used in this story. [Mariani and Trevisan](https://arxiv.org/abs/2307.10325v2) obtained the positive ball limit and an upper bound on the torus. See their Theorems 1.1 and 1.2 and §1.3, question 1. The proof here constructs the common local law using the occupation moments. The motion in the film is a finite discrete illustration of the geometry.

**12:05 · Different boundary conditions.** [Huesmann and Wachtel](https://arxiv.org/abs/2611.17066) and [Goldman, Huesmann, Trevisan and Wachtel](https://hexagonmath.org/2611.01214v1) studied closely related comparisons in random matching. The latter Hexagon preprint includes Brownian interlacements. The smooth cutoff, the separation of scales and the role of signed displacements fit into this line of work. The film describes how the Lean argument was assembled without claiming historical priority for those methods.

**21:03 · What the proof establishes.** [Result.lean](../Torus/Result.lean) proves the original target, the three R1 propositions and the additional growing-box formula. Consult the [formal statement](../statements/arxiv-2307.10325.lean) for the probability-space hypotheses. The two-dimensional illustrations do not extend the theorem to dimension two.
