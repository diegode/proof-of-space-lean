import ProofOfSpace.DRSample.GeneralMultiscale
import ProofOfSpace.DRSample.Registry

/-! # The fixed partition in the sampler-avoidance lemma -/
namespace ProofOfSpace.DRSample
open Finset

noncomputable def multiscaleConstant (α : ℝ) (hα : 0 < α) (hα1 : α < 1) : ℝ :=
  (multiscale_fraction hα hα1).choose

theorem multiscaleConstant_pos (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    0 < multiscaleConstant α hα hα1 := (multiscale_fraction hα hα1).choose_spec.1

/-- An interval of at most `q` block lengths meets at most `q+1` full blocks. -/
theorem card_discardedBlocks_multiple {n B : ℕ} (hB : 0 < B) (q M : ℕ)
    (T : Finset (Fin n)) :
    (discardedBlocks B M (blockDeleted (q * B) T)).card ≤ T.card * (q + 1) := by
  apply (card_discardedBlocks_le _ _ _).trans
  let candidates := T ×ˢ range (q + 1)
  have hsub : touched B (blockDeleted (q * B) T) ⊆
      candidates.image (fun vk => vk.1.val / B - vk.2) := by
    rintro i hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨v, hv, huv, hwidth⟩ := mem_blockDeleted.mp hu
    have hlo : u.val / B ≤ v.val / B := Nat.div_le_div_right huv
    have hhi : v.val / B ≤ u.val / B + q := by
      calc v.val / B ≤ (u.val + q * B) / B := Nat.div_le_div_right hwidth.le
           _ = _ := Nat.add_mul_div_right _ _ hB
    exact mem_image.mpr ⟨(v, v.val / B - u.val / B),
      mem_product.mpr ⟨hv, mem_range.mpr (by omega)⟩, Nat.sub_sub_self hlo⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp [candidates]))

/-- Use only the first and last thirds of full blocks. The middle third
contributes `s` vertices per visited block, even after arbitrary interval deletions. -/
theorem finite_avoidance_fraction {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {n s : ℕ} (hs : 0 < s) (hfull : 3 * s ≤ n) (q e : ℕ)
    (he : e * (q + 1) ≤ Nat.floor (α * (n / (3 * s) : ℕ)))
    (p : ℕ → FiniteLaw (Finset (Fin n))) {eta : ℝ} (heta : 0 < eta)
    (havoid : ∀ v < n, ∀ U : Finset (Fin n),
      (p v).probability (fun parents => Disjoint parents U) ≤
        Real.exp (-eta * ∑ u ∈ U, harmonicAt n v u)) :
    let M := n / (3 * s)
    let c := multiscaleConstant α hα hα1
    (FiniteLaw.pi (fun v : Fin n => p v.val)).probability (fun sets =>
      BlockDepthRobust (incomingGraph sets) e
        (s * ((M : ℝ) / c * Real.exp (-c / (eta * s / 3)))) (q * (3 * s))) ≥
      1 - Real.exp (-(M : ℝ)) := by
  let B := 3 * s
  let M := n / B
  have hB : 3 ≤ B := by dsimp [B]; omega
  have hB0 : 0 < B := by omega
  have hM : 0 < M := Nat.div_pos hfull hB0
  have hn : M * B ≤ n := Nat.div_mul_le_self n B
  let c := multiscaleConstant α hα hα1
  have hc : 0 < c := multiscaleConstant_pos α hα hα1
  let d := (M : ℝ) / c * Real.exp (-c / (eta * s / 3))
  have hd : 0 < d := by dsimp [d]; positivity
  have hav (j : ℕ) (hj : j < M) (A : Finset (Fin M)) :=
    metaParents_avoidance_sharp hB hn hj p heta.le havoid A
  have hcoef : eta * (B / 3 : ℕ) ^ 2 / (B : ℝ) = eta * s / 3 := by
    simp only [B, Nat.mul_div_cancel_left _ (by decide : 0 < 3), Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hmeta := (multiscale_fraction hα hα1).choose_spec.2 M hM
    (fun j => (rowLaw B p j).map (metaParents hB hn j)) (eta * s / 3) (by positivity)
    (by intro j hj A; rw [FiniteLaw.probability_map]; simpa only [hcoef] using hav j hj A)
  rw [independentSamples_map_probability] at hmeta
  let good (rows : SampleSpace (Fin B → Finset (Fin n)) M) :=
    DepthRobust (exposedGraph M (mapSamples (metaParents hB hn) M rows)) ⌊α * M⌋₊ d
  change _ ≤ (independentSamples (rowLaw B p) M).probability good at hmeta
  change _ ≤ (FiniteLaw.pi _).probability (fun sets =>
    BlockDepthRobust (incomingGraph sets) e (s * d) (q * B))
  rw [← graphLaw_probability_as_pi hB0 p
    (fun G => BlockDepthRobust G e (s * d) (q * B))]
  change _ ≤ ((independentSamples (rowLaw B p) M).product (rowLaw B p M)).probability _
  rw [← FiniteLaw.probability_product_fst _ (rowLaw B p M) good] at hmeta
  apply hmeta.trans
  apply FiniteLaw.probability_mono
  intro rows hgood T hT
  have hcard := (card_discardedBlocks_multiple hB0 q M T).trans
    ((Nat.mul_le_mul_right (q+1) hT).trans he)
  have hpath := hgood _ hcard
  have hlift := lift_meta_path _ _ (rowGraph_hasLine hB0 rows.1) hB hn
    (mapped_meta_edge_port hB hn rows.1) _ hd hpath
  have hthird : (B : ℝ) / 3 = s := by simp [B]
  rw [hthird] at hlift
  exact hlift.mono_graph (fun _ _ h => rowGraph_mono hB0 rows.1 rows.2 h)

end ProofOfSpace.DRSample
