import ProofOfSpace.DRSample.GeneralBlocks
import ProofOfSpace.DRSample.LogEstimates

namespace ProofOfSpace.DRSample
open Finset Filter

set_option maxHeartbeats 800000 in
-- The rounded parameters are bounded uniformly in both laws and exponents.
/-- The full parameter selection, including any prescribed product fraction. -/
theorem eventually_avoidance_product {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ n : ℕ in atTop, 2 ^ 120 ≤ n ∧ ∃ e b : ℕ,
        c * (ε * n / robustnessScale n) ≤ e ∧
        (e : ℝ) ≤ C * (ε * n / robustnessScale n) ∧
        c * (robustnessScale n / ε) ≤ b ∧
        (b : ℝ) ≤ C * (robustnessScale n / ε) ∧
        β * n ≤ (e : ℝ) * b ∧
        ∀ p : ℕ → FiniteLaw (Finset (Fin n)),
          (∀ v < n, ∀ U : Finset (Fin n),
            (p v).probability (fun parents => Disjoint parents U) ≤
              Real.exp (-(1 / (Real.logb 2 n + 1)) * ∑ u ∈ U, harmonicAt n v u)) →
          (FiniteLaw.pi (fun v : Fin n => p v.val)).probability (fun sets =>
            BlockDepthRobust (incomingGraph sets) e (c * n / (Real.logb 2 n) ^ ε) b) ≥
            1 - Real.exp (-c * (ε * n / robustnessScale n)) := by
  let α := (1 + β) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hgap : 0 < α - β := by dsimp [α]; linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (β / (α - β))
  have hqβ := (div_lt_iff₀ hgap).mp hq
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hden : 0 < (q : ℝ) + 1 := by positivity
  let γ := α * q / (q + 1 : ℝ)
  have hγ : β < γ := (lt_div_iff₀ hden).mpr (by nlinarith only [hqβ])
  have hγ0 : 0 < γ := hβ.trans hγ
  let k := multiscaleConstant α hα hα1
  have hk : 0 < k := multiscaleConstant_pos α hα hα1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- A times the paper's scale is the leading term of the third width.
  let A := 3 * k / Real.log 2
  let D := 3 * (2 * A + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let c := min (β / (q * D)) (min (3 * q * A) (min (1 / (6 * k)) (1 / (2 * D))))
  let C := max (q * D) (1 / (3 * A))
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < (q : ℝ) * D) (le_max_left _ _)
  have hcE : c ≤ β / (q * D) := min_le_left _ _
  have hcB : c ≤ 3 * q * A := (min_le_right _ _).trans (min_le_left _ _)
  have hcD : c ≤ 1 / (6 * k) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcP : c ≤ 1 / (2 * D) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, C, hc, hC, ?_⟩
  intro ε hε hε1
  let Q := 2 * D + (γ + q) * D / (γ - β)
  have hQ : 0 < Q := by dsimp [Q]; positivity [sub_pos.mpr hγ]
  filter_upwards [eventually_scale_small_const Q hQ hε] with n hn
  let L := Real.logb 2 n
  let R := robustnessScale n / ε
  have hL : 120 ≤ L := (log_parameters hn.1).1
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hR : 1 ≤ R := (le_div_iff₀ hε).mpr (by linarith [(robustnessScale_bounds hn.1).1])
  have hR0 : 0 < R := by linarith
  have hscale : 0 < robustnessScale n := by linarith [(robustnessScale_bounds hn.1).1]
  have hratio : ε * n / robustnessScale n = (n : ℝ) / R := by dsimp [R]; field_simp
  have hQR : Q * R ≤ n :=
    (mul_le_mul_of_nonneg_left (show R ≤ R ^ 2 by nlinarith) hQ.le).trans hn.2
  -- Round the third width up and retain only complete blocks.
  let s := ⌈3 * k * (L + 1) / (ε * Real.log L)⌉₊
  let B := 3 * s
  let M := n / B
  let b := q * B
  let e := ⌊α * M / (q + 1 : ℝ)⌋₊
  have hsLo : 3 * k * (L + 1) / (ε * Real.log L) ≤ s := Nat.le_ceil _
  have hsHi : (s : ℝ) < 3 * k * (L + 1) / (ε * Real.log L) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hs0 : 0 < s := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 3 * k * (L + 1) / (ε * Real.log L)) hsLo)
  have hAR : A * R = 3 * k * L / (ε * Real.log L) := by
    change 3 * k / Real.log 2 * (L / (Real.log L / Real.log 2) / ε) = _
    field_simp
  have hstep : 3 * k / (ε * Real.log L) ≤ A * R := by
    rw [hAR]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg hk.le (show 0 ≤ L - 1 by linarith)]
  have hsum : 3 * k * (L + 1) / (ε * Real.log L) = A * R + 3 * k / (ε * Real.log L) := by
    rw [hAR]; ring
  rw [hsum] at hsHi
  have hARs : A * R ≤ s := by
    rw [hsum] at hsLo
    linarith only [hsLo, show 0 < 3 * k / (ε * Real.log L) by positivity]
  have hBR : (B : ℝ) = 3 * s := by simp [B]
  have hBlo : 3 * A * R ≤ B := by rw [hBR]; linarith only [hARs]
  have hBhi : (B : ℝ) ≤ D * R := by rw [hBR]; dsimp [D]; nlinarith only [hsHi, hstep, hR]
  have hB0 : 0 < B := by dsimp [B]; omega
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB0
  have hsmall : 2 * (B : ℝ) ≤ n := by
    have h := mul_le_mul_of_nonneg_right (show 2 * D ≤ Q by
      dsimp [Q]
      linarith [show 0 ≤ (γ + q) * D / (γ - β) by positivity [sub_pos.mpr hγ]]) hR0.le
    linarith only [hBhi, h, hQR]
  -- The gap γ - β absorbs the losses of one partial block and one rounded interval.
  have hround : (γ + q) * (B : ℝ) ≤ (γ - β) * n := by
    have h := mul_le_mul_of_nonneg_right (show (γ + q) * D / (γ - β) ≤ Q by dsimp [Q]; linarith) hR0.le
    have h' : (γ + q) * D * R / (γ - β) ≤ n := by
      calc _ = ((γ + q) * D / (γ - β)) * R := by ring
           _ ≤ _ := h.trans hQR
    have h'' := (div_le_iff₀ (sub_pos.mpr hγ)).mp h'
    nlinarith only [h'', mul_le_mul_of_nonneg_left hBhi (show 0 ≤ γ + q by positivity)]
  have hfull : B ≤ n := by exact_mod_cast (show (B : ℝ) ≤ n by linarith)
  have hMlo : (n : ℝ) ≤ (M + 1 : ℝ) * B := by
    have h : n < M * B + B := Nat.lt_div_mul_add hB0
    rw [add_mul, one_mul]
    exact_mod_cast h.le
  have hMhi : (M : ℝ) * B ≤ n := by exact_mod_cast Nat.div_mul_le_self n B
  have hhalf : (n : ℝ) / 2 ≤ M * (B : ℝ) := by nlinarith only [hMlo, hsmall]
  have heHi : (e : ℝ) * (q + 1) ≤ α * M := (le_div_iff₀ hden).mp (Nat.floor_le (by positivity))
  have heLo : α * M < ((e : ℝ) + 1) * (q + 1) := (div_lt_iff₀ hden).mp (by
    linarith only [Nat.sub_one_lt_floor (α * M / (q + 1 : ℝ))])
  have heBudget : e * (q + 1) ≤ ⌊α * M⌋₊ := Nat.le_floor (by exact_mod_cast heHi)
  have hbEq : (b : ℝ) = q * (B : ℝ) := by simp [b]
  have hbHi : (b : ℝ) ≤ (q * D) * R := by
    rw [hbEq, mul_assoc]; exact mul_le_mul_of_nonneg_left hBhi hq0.le
  have hproduct : β * n ≤ (e : ℝ) * b := by
    have hγeq : γ * (q + 1) = α * q := div_mul_cancel₀ _ hden.ne'
    have hγM : γ * M ≤ ((e : ℝ) + 1) * q := by
      apply (mul_le_mul_iff_left₀ hden).mp
      calc γ * M * (q + 1) = (α * M) * q := by linear_combination (M : ℝ) * hγeq
           _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right heLo.le hq0.le]
    rw [hbEq]
    nlinarith only [hround, mul_le_mul_of_nonneg_left hMlo hγ0.le,
      mul_le_mul_of_nonneg_right hγM hBpos.le]
  have heM : (e : ℝ) ≤ M := by
    nlinarith only [heHi, mul_nonneg (Nat.cast_nonneg e : (0 : ℝ) ≤ e) hq0.le,
      mul_nonneg (sub_nonneg.mpr hα1.le) (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  refine ⟨hn.1, e, b, ?_, ?_, ?_, ?_, hproduct, ?_⟩
  · rw [hratio]
    apply (mul_le_mul_of_nonneg_right hcE (by positivity)).trans
    calc β / (q * D) * (n / R) = β * n / (q * D * R) := by rw [div_mul_div_comm]
         _ ≤ e := (div_le_iff₀ (by positivity)).mpr
           (hproduct.trans (mul_le_mul_of_nonneg_left hbHi (Nat.cast_nonneg e)))
  · rw [hratio]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _ : 1 / (3*A) ≤ C) (by positivity))
    have h := (mul_le_mul_of_nonneg_right heM hBpos.le).trans hMhi
    have hg := mul_le_mul_of_nonneg_left hBlo (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    calc (e : ℝ) ≤ n / (3 * A * R) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hg, h])
         _ = _ := by ring
  · change c * R ≤ b
    rw [hbEq]
    nlinarith only [mul_le_mul_of_nonneg_right hcB hR0.le, mul_le_mul_of_nonneg_left hBlo hq0.le]
  · change (b : ℝ) ≤ C * R
    exact hbHi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le)
  intro p havoid
  have heta : 0 < 1 / (L + 1) := by positivity
  have hfinite := finite_avoidance_fraction hα hα1 hs0 hfull q e heBudget p heta havoid
  have hprob : c * (ε * n / robustnessScale n) ≤ M := by
    rw [hratio]
    apply (mul_le_mul_of_nonneg_right hcP (by positivity)).trans
    calc 1 / (2 * D) * (n / R) = n / (2 * D * R) := by rw [div_mul_div_comm, one_mul]
         _ ≤ M := (div_le_iff₀ (by positivity)).mpr (by
           nlinarith only [hhalf, mul_le_mul_of_nonneg_left hBhi (Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  refine (le_trans ?_ hfinite).trans ?_
  · apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg hprob
  apply FiniteLaw.probability_mono
  intro sets hs
  apply hs.mono le_rfl
  have hexp : (L ^ ε)⁻¹ ≤ Real.exp (-k / (1 / (L + 1) * s / 3)) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < L), ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    apply neg_le_neg
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_le_iff₀ (by positivity)).mp hsLo
    field_simp
    nlinarith only [hh]
  change c * n / L ^ ε ≤ s * (M / k * Real.exp (-k / (1 / (L + 1) * s / 3)))
  rw [div_eq_mul_inv, ← mul_assoc]
  apply mul_le_mul _ hexp (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_right hcD hn0.le
  calc c * n ≤ 1 / (6 * k) * n := hh
       _ ≤ s * (M / k) := by
         field_simp
         rw [hBR] at hhalf
         nlinarith only [hhalf]

end ProofOfSpace.DRSample
