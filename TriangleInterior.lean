import Mathlib

/-!
# Angles at an interior point of a triangle

Two classical facts of plane geometry, stated for an arbitrary real inner
product space (the barycentric hypothesis keeps everything inside the
affine plane of `a`, `b`, `c`, so no dimension assumption is needed):

* `angle_lt_angle_of_interior` — an interior point of a triangle sees a
  side under a strictly larger angle than the opposite vertex does.
* `angle_sum_eq_two_pi_of_interior` — the three angles under which an
  interior point sees the three sides add up to `2 * π`.

Ported from the `ℂ`-specific versions in the Erdős 504 project
(github.com/ToshiDad/erdos-504); all `Complex` casts replaced by
`match_scalars` vector algebra.  Intended for
`Mathlib/Geometry/Euclidean/Angle/Unoriented/Affine.lean` (or nearby),
pending Zulip discussion about the preferred statement form.
-/

open Real EuclideanGeometry

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **An interior point of a triangle sees the opposite side under a strictly
larger angle than the vertex does.**  Here `x = α•a + β•b + γ•c` with positive
barycentric coordinates summing to `1`. -/
theorem angle_lt_angle_of_interior {a b c x : V} {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1)
    (hx : x = α • a + β • b + γ • c)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set V)) :
    EuclideanGeometry.angle a b c < EuclideanGeometry.angle a x c := by
  have hβeq : β = 1 - α - γ := by linarith
  subst hβeq
  have hαγ : (0 : ℝ) < α + γ := by linarith
  have hαγne : α + γ ≠ 0 := ne_of_gt hαγ
  have hab : a ≠ b := ne₁₂_of_not_collinear hnc
  have hacne : a ≠ c := ne₁₃_of_not_collinear hnc
  have hbcne : b ≠ c := ne₂₃_of_not_collinear hnc
  -- `d` is the point where the ray `b → x` meets the side `a c`
  obtain ⟨d, hd_def⟩ : ∃ d : V, d = (α / (α + γ)) • a + (γ / (α + γ)) • c :=
    ⟨_, rfl⟩
  have hwad : Wbtw ℝ a d c := by
    rw [← mem_segment_iff_wbtw]
    exact ⟨α / (α + γ), γ / (α + γ), by positivity, by positivity, by field_simp,
      hd_def.symm⟩
  have hbd : b ≠ d := by
    intro h
    exact hnc (by rw [h]; exact hwad.collinear)
  -- the four elementary difference identities, now by scalar matching
  have hdiff_da : d - a = (γ / (α + γ)) • (c - a) := by
    rw [hd_def]; match_scalars <;> field_simp <;> ring
  have hdiff_dc : d - c = (α / (α + γ)) • (a - c) := by
    rw [hd_def]; match_scalars <;> field_simp <;> ring
  have hdiff_xb : x - b = (α + γ) • (d - b) := by
    rw [hx, hd_def]; match_scalars <;> field_simp <;> ring
  have hdiff_xd : x - d = (1 - α - γ) • (b - d) := by
    rw [hx, hd_def]; match_scalars <;> field_simp <;> ring
  have hdane : d ≠ a := by
    rw [← sub_ne_zero, hdiff_da]
    exact smul_ne_zero (div_ne_zero (ne_of_gt hγ) hαγne)
      (sub_ne_zero.mpr (Ne.symm hacne))
  have hdcne : d ≠ c := by
    rw [← sub_ne_zero, hdiff_dc]
    exact smul_ne_zero (div_ne_zero (ne_of_gt hα) hαγne)
      (sub_ne_zero.mpr hacne)
  have hxbne : x ≠ b := by
    rw [← sub_ne_zero, hdiff_xb]
    exact smul_ne_zero hαγne (sub_ne_zero.mpr (Ne.symm hbd))
  have hxdne : x ≠ d := by
    rw [← sub_ne_zero, hdiff_xd]
    exact smul_ne_zero (by linarith) (sub_ne_zero.mpr hbd)
  have hwbxd : Wbtw ℝ b x d := by
    rw [← mem_segment_iff_wbtw]
    refine ⟨1 - α - γ, α + γ, by linarith, by linarith, by ring, ?_⟩
    rw [hx, hd_def]; match_scalars <;> field_simp
  have hsad : Sbtw ℝ a d c := ⟨hwad, hdane, hdcne⟩
  have hsbxd : Sbtw ℝ b x d := ⟨hwbxd, hxbne, hxdne⟩
  -- splitting the angle at `x` by the ray `x → d`
  have hsplitx : EuclideanGeometry.angle a x d + EuclideanGeometry.angle d x c
      = EuclideanGeometry.angle a x c :=
    EuclideanGeometry.angle_add_angle_eq_of_sbtw hsad
  -- the exterior angle theorem in the triangles `a b x` and `c b x`
  have hext1 : EuclideanGeometry.angle a x d
      = EuclideanGeometry.angle x a b + EuclideanGeometry.angle a b x :=
    EuclideanGeometry.exterior_angle_eq_angle_add_angle d hsbxd.symm
  have hext2 : EuclideanGeometry.angle c x d
      = EuclideanGeometry.angle x c b + EuclideanGeometry.angle c b x :=
    EuclideanGeometry.exterior_angle_eq_angle_add_angle d hsbxd.symm
  have hcomm1 : EuclideanGeometry.angle d x c = EuclideanGeometry.angle c x d :=
    EuclideanGeometry.angle_comm d x c
  -- `x` and `d` lie on the same ray from `b`
  have hray1 : EuclideanGeometry.angle a b x = EuclideanGeometry.angle a b d :=
    Sbtw.angle_eq_right a hsbxd
  have hray2 : EuclideanGeometry.angle c b x = EuclideanGeometry.angle c b d :=
    Sbtw.angle_eq_right c hsbxd
  -- splitting the angle at `b` by the ray `b → d`
  have hsplitb : EuclideanGeometry.angle a b d + EuclideanGeometry.angle d b c
      = EuclideanGeometry.angle a b c :=
    EuclideanGeometry.angle_add_of_ne_of_ne (Ne.symm hab) hbcne hwad
  have hcomm2 : EuclideanGeometry.angle d b c = EuclideanGeometry.angle c b d :=
    EuclideanGeometry.angle_comm d b c
  -- the two remote interior angles cannot both vanish
  have hpos : 0 < EuclideanGeometry.angle x a b + EuclideanGeometry.angle x c b := by
    rcases lt_or_eq_of_le (EuclideanGeometry.angle_nonneg x a b) with h | h
    · linarith [EuclideanGeometry.angle_nonneg x c b]
    rcases lt_or_eq_of_le (EuclideanGeometry.angle_nonneg x c b) with h' | h'
    · linarith
    exfalso
    apply hnc
    have hca : Collinear ℝ ({x, a, b} : Set V) :=
      EuclideanGeometry.collinear_of_angle_eq_zero h.symm
    have hcc : Collinear ℝ ({x, c, b} : Set V) :=
      EuclideanGeometry.collinear_of_angle_eq_zero h'.symm
    have hbx : b ≠ x := Ne.symm hxbne
    have hA : a ∈ line[ℝ, b, x] :=
      hca.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbx
    have hC : c ∈ line[ℝ, b, x] :=
      hcc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbx
    have hB : b ∈ line[ℝ, b, x] := left_mem_affineSpan_pair ℝ b x
    exact collinear_triple_of_mem_affineSpan_pair hA hB hC
  linarith

/-- **A point strictly inside a triangle sees the three sides under angles
adding up to a full turn.** -/
theorem angle_sum_eq_two_pi_of_interior {a b c x : V} {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1)
    (hx : x = α • a + β • b + γ • c)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set V)) :
    EuclideanGeometry.angle a x b + EuclideanGeometry.angle b x c
      + EuclideanGeometry.angle c x a = 2 * π := by
  have hαeq : α = 1 - β - γ := by linarith
  subst hαeq
  have hβγ : (0 : ℝ) < β + γ := by linarith
  have hβγne : β + γ ≠ 0 := ne_of_gt hβγ
  have hbcne : b ≠ c := ne₂₃_of_not_collinear hnc
  -- `d` is the point where the ray `a → x` meets the side `b c`
  obtain ⟨d, hd_def⟩ : ∃ d : V, d = (β / (β + γ)) • b + (γ / (β + γ)) • c :=
    ⟨_, rfl⟩
  have hwbdc : Wbtw ℝ b d c := by
    rw [← mem_segment_iff_wbtw]
    exact ⟨β / (β + γ), γ / (β + γ), by positivity, by positivity, by field_simp,
      hd_def.symm⟩
  have hda : d ≠ a := by
    intro h
    apply hnc
    have hcol := hwbdc.collinear
    rw [h] at hcol
    rwa [Set.insert_comm] at hcol
  have hdiff_db : d - b = (γ / (β + γ)) • (c - b) := by
    rw [hd_def]; match_scalars <;> field_simp <;> ring
  have hdiff_dc : d - c = (β / (β + γ)) • (b - c) := by
    rw [hd_def]; match_scalars <;> field_simp <;> ring
  have hdb : d ≠ b := by
    rw [← sub_ne_zero, hdiff_db]
    exact smul_ne_zero (div_ne_zero (ne_of_gt hγ) hβγne)
      (sub_ne_zero.mpr (Ne.symm hbcne))
  have hdc : d ≠ c := by
    rw [← sub_ne_zero, hdiff_dc]
    exact smul_ne_zero (div_ne_zero (ne_of_gt hβ) hβγne)
      (sub_ne_zero.mpr hbcne)
  have hdiff_xa : x - a = (β + γ) • (d - a) := by
    rw [hx, hd_def]; match_scalars <;> field_simp <;> ring
  have hdiff_xd : x - d = (1 - β - γ) • (a - d) := by
    rw [hx, hd_def]; match_scalars <;> field_simp <;> ring
  have hxane : x ≠ a := by
    rw [← sub_ne_zero, hdiff_xa]
    exact smul_ne_zero hβγne (sub_ne_zero.mpr hda)
  have hxdne : x ≠ d := by
    rw [← sub_ne_zero, hdiff_xd]
    exact smul_ne_zero (by linarith) (sub_ne_zero.mpr (Ne.symm hda))
  have hwaxd : Wbtw ℝ a x d := by
    rw [← mem_segment_iff_wbtw]
    refine ⟨1 - β - γ, β + γ, by linarith, by linarith, by ring, ?_⟩
    rw [hx, hd_def]; match_scalars <;> field_simp
  have hsaxd : Sbtw ℝ a x d := ⟨hwaxd, hxane, hxdne⟩
  have hsbdc : Sbtw ℝ b d c := ⟨hwbdc, hdb, hdc⟩
  have hpi : EuclideanGeometry.angle a x d = π := Sbtw.angle₁₂₃_eq_pi hsaxd
  have h1 : EuclideanGeometry.angle b x a + EuclideanGeometry.angle b x d = π :=
    EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi b hpi
  have h2 : EuclideanGeometry.angle c x a + EuclideanGeometry.angle c x d = π :=
    EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi c hpi
  have h3 : EuclideanGeometry.angle b x d + EuclideanGeometry.angle d x c
      = EuclideanGeometry.angle b x c :=
    EuclideanGeometry.angle_add_angle_eq_of_sbtw hsbdc
  have hc1 : EuclideanGeometry.angle a x b = EuclideanGeometry.angle b x a :=
    EuclideanGeometry.angle_comm a x b
  have hc2 : EuclideanGeometry.angle d x c = EuclideanGeometry.angle c x d :=
    EuclideanGeometry.angle_comm d x c
  linarith

end EuclideanGeometry
#print axioms EuclideanGeometry.angle_lt_angle_of_interior
#print axioms EuclideanGeometry.angle_sum_eq_two_pi_of_interior
