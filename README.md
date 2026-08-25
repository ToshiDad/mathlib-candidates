# Mathlib lemma candidates (from the Erdos 504 formalisation)

Two files, both compile with axioms propext, Classical.choice, Quot.sound only,
against Mathlib commit 54771e1 (Lean 4.33.0).

- AreaFormSin.lean: areaForm = norm * norm * sin(oangle), the sin counterpart
  of inner_eq_norm_mul_norm_mul_cos_oangle, with degeneracy corollaries
  (areaForm = 0 iff linearly dependent / collinear).
- TriangleInterior.lean: an interior point of a triangle sees a side under a
  strictly larger angle than the opposite vertex, and the three angles at an
  interior point sum to 2*pi. General real inner product space, no dimension
  hypothesis.
