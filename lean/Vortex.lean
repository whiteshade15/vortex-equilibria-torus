import Mathlib

/-! Lean-checked parts of "All equilibria of three and four identical point vortices on a flat torus".
The interval computation itself is NOT formalised. -/

open Finset

namespace VortexTorus

/-- Odd velocity kernel: the velocities of identical vortices sum to zero. -/
theorem sum_velocity_zero {G V ι : Type*} [AddCommGroup G] [AddCommGroup V] [IsAddTorsionFree V]
    [Fintype ι] [DecidableEq ι] (Z : G → V) (hZ : ∀ x, Z (-x) = -Z x) (z : ι → G) :
    ∑ i, ∑ j ∈ univ.erase i, Z (z i - z j) = 0 := by
  have h0 : Z 0 = 0 := by
    have h := hZ 0
    rw [neg_zero] at h
    exact self_eq_neg.mp h
  have h1 : ∀ i, ∑ j ∈ univ.erase i, Z (z i - z j) = ∑ j, Z (z i - z j) := by
    intro i
    rw [← Finset.add_sum_erase univ _ (mem_univ i)]
    simp [h0]
  simp_rw [h1]
  have h2 : ∑ i, ∑ j, Z (z i - z j) = -∑ i, ∑ j, Z (z i - z j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hZ, neg_sub]
  exact self_eq_neg.mp h2

/-- A uniformly translating configuration (all velocities equal to `v`) is at rest. -/
theorem relative_equilibrium_is_fixed {G V ι : Type*} [AddCommGroup G] [AddCommGroup V]
    [IsAddTorsionFree V] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Z : G → V) (hZ : ∀ x, Z (-x) = -Z x) (z : ι → G) (v : V)
    (h : ∀ i, ∑ j ∈ univ.erase i, Z (z i - z j) = v) : v = 0 := by
  have hs := sum_velocity_zero Z hZ z
  simp only [h, Finset.sum_const, Finset.card_univ] at hs
  exact (nsmul_eq_zero_iff_right Fintype.card_ne_zero).mp hs

/-- Three distinct points of an abelian group (e.g. a torus) whose set is invariant under a point
reflection `x ↦ c - x`: either all differences are 2-torsion, or one point is a midpoint of the
other two (`2 z i = z j + z k`, i.e. midpoint modulo the lattice). -/
theorem inversion_symmetric_three {G : Type*} [AddCommGroup G] (z : Fin 3 → G)
    (hz : Function.Injective z) (c : G) (hc : ∀ i, ∃ j, c - z i = z j) :
    (∀ i j, (2 : ℕ) • (z i - z j) = 0) ∨
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (2 : ℕ) • z i = z j + z k := by
  choose s hs using hc
  have hadd : ∀ i, z i + z (s i) = c := fun i => by rw [← hs i]; abel
  have hinv : ∀ i, s (s i) = i := fun i => hz (by
    have h1 := hadd i
    have h2 := hadd (s i)
    rw [← h1, add_comm (z i)] at h2
    exact add_left_cancel h2)
  have key : ∀ i j k : Fin 3, s i = i → s j = k → (2 : ℕ) • z i = z j + z k := by
    intro i j k h1 h2
    have e1 := hadd i
    have e2 := hadd j
    rw [h1] at e1; rw [h2] at e2
    rw [two_nsmul, e1, e2]
  have hcase : (∀ i, s i = i) ∨ ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ s i = i ∧ s j = k := by
    clear key hadd hs
    revert s
    decide
  rcases hcase with h | ⟨i, j, k, hij, hjk, hik, h1, h2⟩
  · left
    intro i j
    have e1 := hadd i
    have e2 := hadd j
    rw [h] at e1 e2
    rw [nsmul_sub, two_nsmul, two_nsmul, e1, e2, sub_self]
  · exact Or.inr ⟨i, j, k, hij, hjk, hik, key i j k h1 h2⟩

/-- Collision lemma. `S` is a cluster, `z i` are complex lifts, `W i j` is the velocity kernel at
`z i - z j`, `E i` the field at `i` of the vortices outside `S`. If every vortex of `S` is at rest and
`(z i - z j) * W i j` is within `L |z i - z j|^2` of 1, then for every `o ∈ S`
`c (c-1) ≤ ∑_{i ≠ j} L |z i - z j|^2 + 2 ∑_i |z i - z o| |E i|`, with `c = |S|`
(twice the inequality of the text, sums over ordered pairs). -/
theorem collision_lemma {ι : Type*} [DecidableEq ι] (S : Finset ι) (z E : ι → ℂ) (W : ι → ι → ℂ)
    (L : ℝ) (hodd : ∀ i ∈ S, ∀ j ∈ S, W i j = -W j i)
    (hrest : ∀ i ∈ S, ∑ j ∈ S.erase i, W i j + E i = 0)
    (hnear : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖(z i - z j) * W i j - 1‖ ≤ L * ‖z i - z j‖ ^ 2)
    (o : ι) :
    (S.card : ℝ) * (S.card - 1) ≤
      ∑ i ∈ S, ∑ j ∈ S.erase i, L * ‖z i - z j‖ ^ 2 + 2 * ∑ i ∈ S, ‖z i - z o‖ * ‖E i‖ := by
  have hW0 : ∀ i ∈ S, W i i = 0 := fun i hi => self_eq_neg.mp (hodd i hi i hi)
  have herase : ∀ (f : ι → ι → ℂ), (∀ i ∈ S, f i i = 0) →
      ∀ i ∈ S, ∑ j ∈ S.erase i, f i j = ∑ j ∈ S, f i j := by
    intro f hf i hi
    rw [← Finset.add_sum_erase S _ hi, hf i hi, zero_add]
  -- antisymmetrisation
  have hsym : ∑ i ∈ S, ∑ j ∈ S, (z i - z j) * W i j
      = 2 * ∑ i ∈ S, (z i - z o) * ∑ j ∈ S, W i j := by
    have h1 : ∑ i ∈ S, ∑ j ∈ S, (z i - z j) * W i j
        = ∑ i ∈ S, ∑ j ∈ S, (z i - z o) * W i j - ∑ i ∈ S, ∑ j ∈ S, (z j - z o) * W i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i ∈ S, ∑ j ∈ S, (z j - z o) * W i j = -∑ i ∈ S, ∑ j ∈ S, (z i - z o) * W i j := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj => by rw [hodd j hj i hi]; ring
    rw [h1, h2]
    simp_rw [Finset.mul_sum]
    rw [sub_neg_eq_add, ← two_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hsum : ∑ i ∈ S, ∑ j ∈ S.erase i, (z i - z j) * W i j = -(2 * ∑ i ∈ S, (z i - z o) * E i) := by
    rw [Finset.sum_congr rfl (herase (fun i j => (z i - z j) * W i j) (by simp)), hsym,
      ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← herase W hW0 i hi, eq_neg_of_add_eq_zero_left (hrest i hi), mul_neg]
  have hcard : ∑ i ∈ S, ∑ _j ∈ S.erase i, (1 : ℂ) = (S.card : ℂ) * (S.card - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => (S.card : ℂ) - 1)]
    · rw [Finset.sum_const, nsmul_eq_mul]
    · intro i hi
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
      simp [Finset.card_erase_of_mem hi, Nat.cast_sub this]
  have hsplit : (S.card : ℂ) * (S.card - 1)
      = -(∑ i ∈ S, ∑ j ∈ S.erase i, ((z i - z j) * W i j - 1)) - 2 * ∑ i ∈ S, (z i - z o) * E i := by
    simp_rw [Finset.sum_sub_distrib]
    rw [hsum, hcard]; ring
  have hb1 : ‖∑ i ∈ S, ∑ j ∈ S.erase i, ((z i - z j) * W i j - 1)‖
      ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, L * ‖z i - z j‖ ^ 2 :=
    norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ fun j hj =>
      hnear i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have hb2 : ‖∑ i ∈ S, (z i - z o) * E i‖ ≤ ∑ i ∈ S, ‖z i - z o‖ * ‖E i‖ :=
    norm_sum_le_of_le _ fun i _ => (norm_mul _ _).le
  calc (S.card : ℝ) * (S.card - 1) ≤ ‖(S.card : ℂ) * (S.card - 1)‖ := by
        have : ((S.card : ℂ) * (S.card - 1)) = (((S.card : ℝ) * (S.card - 1) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real]; exact le_abs_self _
    _ ≤ ‖∑ i ∈ S, ∑ j ∈ S.erase i, ((z i - z j) * W i j - 1)‖ + ‖2 * ∑ i ∈ S, (z i - z o) * E i‖ := by
        rw [hsplit]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
    _ ≤ _ := by
        rw [norm_mul, Complex.norm_two]
        gcongr

/-- Krawczyk / Newton-type test: if `x ↦ x - B (F x)` contracts the closed ball of radius `ρ` about
`c` with constant `t < 1`, and `‖B (F c)‖ + t ρ ≤ ρ`, with `B` linear and injective, then `F` has
exactly one zero in that ball. -/
theorem krawczyk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (B : E →ₗ[ℝ] E) (hB : Function.Injective B) (c : E) (ρ t : ℝ) (hρ : 0 ≤ ρ)
    (ht0 : 0 ≤ t) (ht : t < 1)
    (hlip : ∀ x ∈ Metric.closedBall c ρ, ∀ y ∈ Metric.closedBall c ρ,
      ‖(x - B (F x)) - (y - B (F y))‖ ≤ t * ‖x - y‖)
    (hc : ‖B (F c)‖ + t * ρ ≤ ρ) :
    ∃! x, x ∈ Metric.closedBall c ρ ∧ F x = 0 := by
  have hcm : c ∈ Metric.closedBall c ρ := Metric.mem_closedBall_self hρ
  let T : E → E := fun x => x - B (F x)
  have hmaps : Set.MapsTo T (Metric.closedBall c ρ) (Metric.closedBall c ρ) := by
    intro x hx
    have h1 := hlip x hx c hcm
    have hx' : ‖x - c‖ ≤ ρ := by simpa [dist_eq_norm] using hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖T x - c‖ = ‖((x - B (F x)) - (c - B (F c))) - B (F c)‖ := by congr 1; simp only [T]; abel
      _ ≤ t * ‖x - c‖ + ‖B (F c)‖ := (norm_sub_le _ _).trans (by gcongr)
      _ ≤ t * ρ + ‖B (F c)‖ := by gcongr
      _ ≤ ρ := by linarith
  have hfix : ∀ x, T x = x ↔ F x = 0 := by
    intro x
    simp only [T, sub_eq_self]
    exact ⟨fun h => hB (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  have hcontr : ContractingWith ⟨t, ht0⟩ (hmaps.restrict T _ _) := by
    refine ⟨by exact_mod_cast ht, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hlip x x.2 y y.2
  obtain ⟨x, hx, hxT, -⟩ := hcontr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete)
    hmaps hcm (edist_ne_top _ _)
  refine ⟨x, ⟨hx, (hfix x).1 hxT⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  have h := hlip y hy x hx
  have e1 : y - B (F y) = y := (hfix y).2 hy0
  have e2 : x - B (F x) = x := hxT
  rw [e1, e2] at h
  have : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- Contraction on a closed ball that is mapped into itself. -/
theorem fixed_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (B : E →ₗ[ℝ] E) (hB : Function.Injective B) (c : E) (ρ t : ℝ) (hρ : 0 ≤ ρ)
    (ht0 : 0 ≤ t) (ht : t < 1)
    (hlip : ∀ x ∈ Metric.closedBall c ρ, ∀ y ∈ Metric.closedBall c ρ,
      ‖(x - B (F x)) - (y - B (F y))‖ ≤ t * ‖x - y‖)
    (hmaps : ∀ x ∈ Metric.closedBall c ρ, x - B (F x) ∈ Metric.closedBall c ρ) :
    ∃! x, x ∈ Metric.closedBall c ρ ∧ F x = 0 := by
  have hcm : c ∈ Metric.closedBall c ρ := Metric.mem_closedBall_self hρ
  let T : E → E := fun x => x - B (F x)
  have hm : Set.MapsTo T (Metric.closedBall c ρ) (Metric.closedBall c ρ) := hmaps
  have hfix : ∀ x, T x = x ↔ F x = 0 := by
    intro x
    simp only [T, sub_eq_self]
    exact ⟨fun h => hB (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  have hcontr : ContractingWith ⟨t, ht0⟩ (hm.restrict T _ _) := by
    refine ⟨by exact_mod_cast ht, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hlip x x.2 y y.2
  obtain ⟨x, hx, hxT, -⟩ := hcontr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete)
    hm hcm (edist_ne_top _ _)
  refine ⟨x, ⟨hx, (hfix x).1 hxT⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  have h := hlip y hy x hx
  have e1 : y - B (F y) = y := (hfix y).2 hy0
  have e2 : x - B (F x) = x := hxT
  rw [e1, e2] at h
  have : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- Row-by-row test, exactly the one of `kraw()`: for each row `i`, `s i + t i * ρ ≤ ρ` and `t i < 1`,
where `t i` is the i-th row sum of `|I - B J|`. Injectivity of `B` is a consequence, not a hypothesis. -/
theorem krawczyk_rows {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (c : Fin d → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (t : Fin d → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht : ∀ i, t i < 1)
    (hlip : ∀ x ∈ Metric.closedBall c ρ, ∀ y ∈ Metric.closedBall c ρ, ∀ i,
      |(x - B (F x)) i - (y - B (F y)) i| ≤ t i * ‖x - y‖)
    (hc : ∀ i, |B (F c) i| + t i * ρ ≤ ρ) :
    ∃! x, x ∈ Metric.closedBall c ρ ∧ F x = 0 := by
  have hcm : c ∈ Metric.closedBall c ρ := Metric.mem_closedBall_self hρ.le
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ i, t i ≤ m := by
    rcases isEmpty_or_nonempty (Fin d) with h | h
    · exact ⟨0, le_rfl, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ t univ_nonempty
      exact ⟨t i, ht0 i, ht i, fun j => hi j (mem_univ j)⟩
  have hl : ∀ x ∈ Metric.closedBall c ρ, ∀ y ∈ Metric.closedBall c ρ,
      ‖(x - B (F x)) - (y - B (F y))‖ ≤ m * ‖x - y‖ := by
    intro x hx y hy
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (hlip x hx y hy i).trans (by gcongr; exact hm i)
  have hB : Function.Injective B := by
    rw [LinearMap.injective_iff_surjective]
    by_contra hs
    have hne : ∃ v, v ∉ LinearMap.range B := by
      by_contra h
      push Not at h
      exact hs fun v => LinearMap.mem_range.1 (h v)
    obtain ⟨v, hvn, hv⟩ := riesz_lemma (Submodule.isClosed_of_finiteDimensional (LinearMap.range B)) hne
      (show (m + 1) / 2 < 1 by linarith)
    have hv0 : 0 < ‖v‖ := by
      rw [norm_pos_iff]; rintro rfl; exact hvn (zero_mem _)
    let e : ℝ := ρ / ‖v‖
    have he : 0 < e := by positivity
    have hx : c + e • v ∈ Metric.closedBall c ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos he]
      exact (div_mul_cancel₀ ρ hv0.ne').le
    have h1 := hl _ hx c hcm
    have h2 := hv (e⁻¹ • (B (F (c + e • v)) - B (F c)))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)))
    have h3 : (c + e • v - B (F (c + e • v))) - (c - B (F c))
        = e • (v - e⁻¹ • (B (F (c + e • v)) - B (F c))) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ he.ne', one_smul]; abel
    rw [h3, norm_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos he] at h1
    have h4 : ‖v - e⁻¹ • (B (F (c + e • v)) - B (F c))‖ ≤ m * ‖v‖ := by
      have : e * ‖v - e⁻¹ • (B (F (c + e • v)) - B (F c))‖ ≤ e * (m * ‖v‖) := by linarith
      exact le_of_mul_le_mul_left this he
    nlinarith
  refine fixed_test F B hB c ρ m hρ.le hm0 hm1 hl fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun i => ?_
  have h := hlip x hx c hcm i
  have hx' : ‖x - c‖ ≤ ρ := by simpa [dist_eq_norm] using hx
  have h5 : t i * ‖x - c‖ ≤ t i * ρ := mul_le_mul_of_nonneg_left hx' (ht0 i)
  have h6 := hc i
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h ⊢
  rw [abs_le] at h ⊢
  have h7 := abs_le.1 (le_refl |B (F c) i|)
  constructor <;> linarith [h.1, h.2, h7.1, h7.2]

end VortexTorus

#print axioms VortexTorus.sum_velocity_zero
#print axioms VortexTorus.relative_equilibrium_is_fixed
#print axioms VortexTorus.inversion_symmetric_three
#print axioms VortexTorus.collision_lemma
#print axioms VortexTorus.krawczyk
#print axioms VortexTorus.krawczyk_rows
