import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1

/-! Conditional Lean proof of the Bhargava–Shankar average-rank bound,
using the repository's accepted reduction and the corrected Selmer rank. -/

/- The rank-zero estimate in the finite-averaging part of Bhargava–Shankar. -/

namespace AverageRank0885

open scoped BigOperators

private lemma parity_bound (n : ℕ) :
    20 * (if Even n then (1 : ℝ) else 0) + 5 ≤
      (5 : ℝ) ^ n + 24 * (if n = 0 then (1 : ℝ) else 0) := by
  by_cases hz : n = 0
  · subst n
    norm_num
  by_cases he : Even n
  · have hn : 2 ≤ n := by
      obtain ⟨k, hk⟩ := he
      omega
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hn
    norm_num [he, hz] at hp ⊢
    exact hp
  · have hn : 1 ≤ n := by omega
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hn
    norm_num [he, hz] at hp ⊢
    exact hp

theorem zero_count_bound {α : Type*} (S : Finset α) (s : α → ℕ) :
    20 * ((S.filter fun x => Even (s x)).card : ℝ) + 5 * (S.card : ℝ) ≤
      (∑ x ∈ S, (5 : ℝ) ^ s x) + 24 * ((S.filter fun x => s x = 0).card : ℝ) := by
  have h := Finset.sum_le_sum (s := S) (fun x _ => parity_bound (s x))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul, mul_comm _ (5 : ℝ)] using h

theorem rank_zero_from_sample {α : Type*} (T S : Finset α) (r s : α → ℕ)
    (hST : S ⊆ T) (hrs : ∀ x ∈ S, r x ≤ s x)
    (δ : ℝ)
    (hdensity : (5501 / 10000 : ℝ) * T.card - δ * T.card ≤ S.card)
    (hparity : (S.card : ℝ) / 2 - δ * T.card ≤
      (S.filter (fun x => Even (s x))).card)
    (hmoment : (∑ x ∈ S, (5 : ℝ) ^ s x) ≤ 6 * S.card + δ * T.card) :
    (16503 / 80000 - 5 / 4 * δ : ℝ) * T.card ≤
      (T.filter (fun x => r x = 0)).card := by
  have hsub : S.filter (fun x => s x = 0) ⊆ T.filter (fun x => r x = 0) := by
    intro x hx
    obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hST hxS, Nat.eq_zero_of_le_zero (hx0 ▸ hrs x hxS)⟩
  have hcard : ((S.filter fun x => s x = 0).card : ℝ) ≤
      (T.filter (fun x => r x = 0)).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h := zero_count_bound S s
  linarith only [h, hcard, hdensity, hparity, hmoment]

end AverageRank0885

#print axioms AverageRank0885.rank_zero_from_sample



/- Connect the finite parity estimate to the exact height-ordered average-rank target. -/

namespace AverageRank0885

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped BigOperators

theorem height_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  let I : Set ℤ := Set.Icc (-(H : ℤ)) (H : ℤ)
  have hI : I.Finite := Set.finite_Icc _ _
  apply Set.Finite.of_finite_image (f := f) ((hI.prod hI).subset ?_)
  · intro E _ E' _ he
    have hA := congrArg Prod.fst he
    have hB := congrArg Prod.snd he
    cases E
    cases E'
    simp only [f] at hA hB
    subst_vars
    rfl
  · rintro _ ⟨E, hE, rfl⟩
    change max (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2) ≤ H at hE
    have ha := (le_max_left _ _).trans hE
    have hb := (le_max_right _ _).trans hE
    have ha' : E.A.natAbs ≤ H :=
      (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (by omega)
    have hb' : E.B.natAbs ≤ H :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by omega)
    change (-(H : ℤ) ≤ E.A ∧ E.A ≤ (H : ℤ)) ∧
      (-(H : ℤ) ≤ E.B ∧ E.B ≤ (H : ℤ))
    omega

private theorem height_nonempty {H : ℕ} (hH : 4 ≤ H) : (heightLE H).Nonempty := by
  let e : RatEllipticCurve := {
    A := 1
    B := 0
    reduced := by
      intro p hp h
      have habs : ((p : ℤ) ^ 4).natAbs ≤ 1 :=
        Int.natAbs_le_of_dvd_ne_zero h.1 (by decide)
      have hp4 : p ≤ p ^ 4 := Nat.le_self_pow (by decide) p
      simp at habs
      have := hp.two_le
      omega
    Δ_ne_zero := by norm_num }
  exact ⟨e, show e.naiveHeight ≤ H by simpa [e, naiveHeight] using hH⟩

open OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1

/-- The Selmer-rank comparison, density, parity and moment estimates for the chosen
subfamily imply the precise rank-zero density hypothesis in the accepted reduction. -/
theorem exact_density_bridge (S : ℕ → Finset RatEllipticCurve) (s : RatEllipticCurve → ℕ)
    (hS : ∀ H, ↑(S H) ⊆ heightLE H)
    (hrs : ∀ H x, x ∈ S H → x.rank ≤ s x)
    (hstats : ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
      (5501 / 10000 : ℝ) * (heightLE H).ncard - δ * (heightLE H).ncard ≤ (S H).card ∧
      ((S H).card : ℝ) / 2 - δ * (heightLE H).ncard ≤
        ((S H).filter fun x => Even (s x)).card ∧
      (∑ x ∈ S H, (5 : ℝ) ^ s x) ≤ 6 * (S H).card + δ * (heightLE H).ncard) :
    H2 := by
  intro ε hε
  have he : 0 < (ε / 2 : ℝ) := by positivity
  filter_upwards [hstats (ε / 2) he, eventually_ge_atTop 4] with H h Hlarge
  obtain ⟨hd, hp, hm⟩ := h
  let hf := height_finite H
  let T := hf.toFinset
  have hT : T.card = (heightLE H).ncard := (Set.ncard_eq_toFinset_card _ hf).symm
  have hsubset : S H ⊆ T := by
    intro x hx
    exact hf.mem_toFinset.mpr (hS H hx)
  have hzero : {x ∈ heightLE H | x.rank = 0} =
      (↑(T.filter fun x => x.rank = 0) : Set RatEllipticCurve) := by
    ext x
    simp [T]
  have hnum := rank_zero_from_sample T (S H) rank s hsubset (hrs H)
    (ε / 2) (by simpa only [hT] using hd)
    (by simpa only [hT] using hp) (by simpa only [hT] using hm)
  rw [hT, ← Set.ncard_coe_finset, ← hzero] at hnum
  have hpos : (0 : ℝ) < (heightLE H).ncard :=
    Nat.cast_pos.mpr ((height_nonempty Hlarge).ncard_pos (height_finite H))
  apply (le_div_iff₀ hpos).2
  exact (mul_le_mul_of_nonneg_right (by linarith) hpos.le).trans hnum

/-- Pointwise comparison to the corrected Selmer rank transfers the global moment. -/
theorem exact_moment_bridge (s : RatEllipticCurve → ℕ) (hrs : ∀ x, x.rank ≤ s x)
    (hmoment : ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      (∑ᶠ E : heightLE H, (5 : ℝ) ^ s E.1) / (heightLE H).ncard ≤ 6 + ε) : H1 := by
  intro ε hε
  filter_upwards [hmoment ε hε] with H h
  have hf := height_finite H
  have hsum : (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) ≤
      (∑ᶠ E : heightLE H, (5 : ℝ) ^ s E.1) := by
    let : Fintype (heightLE H) := hf.fintype
    simp only [finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum (fun x _ => pow_le_pow_right₀ (by norm_num) (hrs x))
  exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans h

/-- The exact original statement follows from the global moment and the
parity-balanced subfamily estimate. The rank parameter can be the dimension
of the 5-Selmer group minus the dimension of the rational 5-torsion. -/
theorem exact_average_rank_from_statistics
    (S : ℕ → Finset RatEllipticCurve) (s : RatEllipticCurve → ℕ)
    (hS : ∀ H, ↑(S H) ⊆ heightLE H)
    (hrs : ∀ x, x.rank ≤ s x)
    (hglobal : ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      (∑ᶠ E : heightLE H, (5 : ℝ) ^ s E.1) / (heightLE H).ncard ≤ 6 + ε)
    (hstats : ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
      (5501 / 10000 : ℝ) * (heightLE H).ncard - δ * (heightLE H).ncard ≤ (S H).card ∧
      ((S H).card : ℝ) / 2 - δ * (heightLE H).ncard ≤
        ((S H).filter fun x => Even (s x)).card ∧
      (∑ x ∈ S H, (5 : ℝ) ^ s x) ≤ 6 * (S H).card + δ * (heightLE H).ncard) :
    type_of% @EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885 :=
  main (exact_moment_bridge s hrs hglobal)
    (exact_density_bridge S s hS (fun _ x _ => hrs x) hstats)

end AverageRank0885

#print axioms AverageRank0885.exact_density_bridge
#print axioms AverageRank0885.exact_average_rank_from_statistics


#print axioms AverageRank0885.exact_moment_bridge





