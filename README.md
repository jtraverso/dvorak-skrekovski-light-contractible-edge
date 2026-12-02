# A theorem about a contractible and light edge (Dvořák–Škrekovski) in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A Lean 4 / Mathlib formalization of Z. Dvořák and R. Škrekovski, *A theorem about a contractible
and light edge*, SIAM J. Discrete Math. 20 (2006) 55–61, doi:10.1137/05062189X. The *weight* of an
edge `uv` is `deg u + deg v`; an edge of a `3`-connected graph is *contractible* if the contracted
graph is again `3`-connected.

| Lean (namespace `DvorakSkrekovskiTheorem`) | Statement |
|---|---|
| `dvorak_skrekovski` | **Theorem 3.** A `3`-connected planar graph other than `K₄` has a contractible edge of weight at most `13`, and one of weight at most `11` if its minimum degree is at least four. |
| `light_edge_avoiding_face` | **Lemma 1.** If the triangle `xyz` bounds a face of a `3`-connected planar graph other than `K₄`, there is an edge avoiding `x, y, z` of weight at most `13`, and at most `11` if all other vertices have degree at least four. |
| `splitConstructible` | **Corollary 1.** Every `3`-connected planar graph is obtained from `K₄` by successive splittings of vertices of degree at most `11`, through `3`-connected planar graphs. |

All graphs are finite simple graphs (Mathlib `SimpleGraph` on a `Fintype`).

## Definitions

* Planarity is combinatorial (rotation systems of genus zero), with the definitions copied verbatim
  from the registered entries [Kuratowski's theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-15-000018&version=1)
  and [Kotzig's theorem on light edges](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000023&version=2).
* `ThreeConnected` is the definition of the Kotzig entry: at least four vertices, and connected
  after deleting any two vertices. "`G ≠ K₄`" is "at least five vertices".
* `contractEdge G u v` is `G / uv` on the vertices other than `v`.
* "`xyz` bounds a face" is expressed by the planarity of `capGraph G x y z` (a new vertex joined
  to `x, y, z` only, which can be drawn inside that face).
* `SplitConstructible` is the inductive predicate of Corollary 1.

## The proof

The library `DvorakSkrekovski/` follows the paper's minimal-counterexample structure (fewest
vertices, then most edges), with these changes:

* Separations are handled with *closed vertex sets* (`Sep.lean`, `Cuts.lean`): a set `A` is closed
  relative to `S` if all neighbours of `A` lie in `A ∪ S`.
* **Lemmas 6–7** (face structure around a `3`-cut) are replaced by purely graph-theoretic
  statements (`Key.lean`: `key_case_one`, `key_case_two`); the only facial fact needed for
  Lemma 8 is that two non-adjacent vertices of a `3`-cut share a face, so the edge between them can
  be added keeping planarity (`Faces.lean`, using the combinatorial Jordan lemmas
  `PlaneMap.eq_of_sameCycle_face_of_fst` and `PlaneMap.two_faces_share` of the Kuratowski entry).
* In **Lemma 8**, Case 1 is closed directly: the degree-three vertex `c` is adjacent to the light
  edge `xy`, so `cx`, `cy` are light, and Lemma 3 gives a triangle of degree-three vertices,
  excluded by Lemma 5. The paper's second use of maximality is only needed in Case 2.
* **Lemma 1** is not proved by gluing copies into a double wheel; instead the counterexample is
  saturated (as in the paper) and a discharging argument relative to the capped triangle
  (`Discharge.lean`, reusing the charges and arithmetic lemmas of the Kotzig entry) contradicts
  Euler's formula.
* **Lemma 5** (`TriContract*.lean`): contraction of a triangle of degree-three vertices, its
  `3`-connectivity, planarity (as a minor) and the transfer of contractibility (the direction of
  Lemma 4 that is used).
* **Theorem 3** end (`Endgame*.lean`): the graph induced on a minimal side of a separating
  triangle is `3`-connected and its capped triangle is a minor of `G`, so Lemma 1 applies.
* The base case `n ≤ 6` uses Thomassen's contractible-edge lemma of the Kuratowski entry.

## Dependencies

* [`jtraverso/kotzig-light-edges`](https://github.com/jtraverso/kotzig-light-edges) @ `ccf55b1`
  (PALOMAR-2026-11-01-000023), and transitively
  [`jtraverso/kuratowski`](https://github.com/jtraverso/kuratowski) @ `696ec89`
  (PALOMAR-2026-10-15-000018). Mathlib `v4.35.0-rc3`.

## Not included

The optimality examples of Kotzig's bounds, Steinitz's theorem (the link between `3`-connected
planar graphs and `3`-polytopes), Tutte's Theorem 2 in its general form, and the correspondence
between rotation systems and topological embeddings.

## Files

- `DvorakSkrekovskiChallenge.lean`: definitions and statements (imports only Mathlib).
- `DvorakSkrekovskiSolution.lean`: the same definitions, bridges to the libraries, proofs.
- `DvorakSkrekovski/`: the development. `papers/`: the source paper.
- `comparator.json`, `formalization.yaml`.

The Lean development is AI-written under the author's direction (see `formalization.yaml`).

## Checks

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`: `lake build` succeeds; no
`sorry`; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for the three
theorems; the elaborated statements and definitions of the Challenge and the Solution are identical
(`pp.all`, see `checks/`).
