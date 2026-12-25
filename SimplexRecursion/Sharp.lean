import SimplexRecursion.Release

/-!
What happens when a number is changed. For each rank and every real `c`:
- `*_lower_iff`: the lower bound theorem with `c` for the endpoint is true exactly when `c` is at most the endpoint;
- `*_exact_iff`: the exact theorem with `c` for the endpoint is true exactly when `c` is at least the endpoint;
- `*_pair_iff`: both are true exactly when `c` is the endpoint.
So neither theorem alone pins the number, and the two together do. Rank 7 is done with and without the plane bound.
-/
namespace SimplexRecursion.Sharp
open SimplexRecursion

/-- `b` raised by `δ` at every `(d + 1, d)`. -/
noncomputable def raise (b : ℕ → ℕ → ℝ) (δ : ℝ) : ℕ → ℕ → ℝ := fun k d => b k d + if k = d + 1 then δ else 0

theorem le_raise (b : ℕ → ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k d : ℕ) : b k d ≤ raise b δ k d := by
  unfold raise; split_ifs <;> linarith

/-- The inputs only bound from below: they survive raising the full simplices by any `δ ≥ 0`. -/
theorem inputs_raise {b : ℕ → ℕ → ℝ} (h : Inputs b) {δ : ℝ} (hδ : 0 ≤ δ) : Inputs (raise b δ) :=
  ⟨fun d hd => (h.one d hd).trans (le_raise b hδ _ _),
  fun k d h1 hd h2 hk => (h.packing k d h1 hd h2 hk).trans (le_raise b hδ _ _),
  fun a d hd h2 ha => (h.lefmann a d hd h2 ha).trans (le_raise b hδ _ _),
  fun k l d hd h1 hl hk => by
    have h0 := h.recursion k l d hd h1 hl hk
    have hl' : ¬ l = d + 1 := by omega
    have hiff : (k - l = d - l + 1) ↔ k = d + 1 := by omega
    simp only [raise, hl', hiff, if_false]; linarith⟩

theorem plane_raise {b : ℕ → ℕ → ℝ} (h : Plane b) {δ : ℝ} (hδ : 0 ≤ δ) : Plane (raise b δ) :=
  le_trans h (le_raise b hδ 3 2)

theorem raise_top (b : ℕ → ℕ → ℝ) (δ : ℝ) (d : ℕ) : raise b δ (d + 1) d = b (d + 1) d + δ := by simp [raise]

/-! ### Rank 4 -/

theorem four_lower_iff (c : ℝ) : (∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 4 + 2 * b 4 3) ↔ c ≤ 16 / 3 := by
  constructor
  · intro H; obtain ⟨b, h, hp, he⟩ := Release.rank_four_exact; linarith [H b h]
  · intro hc b h; linarith [Release.rank_four b h]

theorem four_exact_iff (c : ℝ) : (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 4 + 2 * b 4 3 = c) ↔ 16 / 3 ≤ c := by
  constructor
  · rintro ⟨b, h, hp, he⟩; linarith [Release.rank_four b h]
  · intro hc; obtain ⟨b, h, hp, he⟩ := Release.rank_four_exact
    have hd : 0 ≤ (c - 16 / 3) / 2 := by linarith
    refine ⟨raise b ((c - 16 / 3) / 2), inputs_raise h hd, plane_raise hp hd, ?_⟩
    rw [raise_top b _ 3]; linarith

theorem four_pair_iff (c : ℝ) : ((∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 4 + 2 * b 4 3) ∧
    (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 4 + 2 * b 4 3 = c)) ↔ c = 16 / 3 := by
  rw [four_lower_iff, four_exact_iff]; exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### Rank 5 -/

theorem five_lower_iff (c : ℝ) : (∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 5 + 2 * b 5 4) ↔ c ≤ 13 / 2 := by
  constructor
  · intro H; obtain ⟨b, h, hp, he⟩ := Release.rank_five_exact; linarith [H b h]
  · intro hc b h; linarith [Release.rank_five b h]

theorem five_exact_iff (c : ℝ) : (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 5 + 2 * b 5 4 = c) ↔ 13 / 2 ≤ c := by
  constructor
  · rintro ⟨b, h, hp, he⟩; linarith [Release.rank_five b h]
  · intro hc; obtain ⟨b, h, hp, he⟩ := Release.rank_five_exact
    have hd : 0 ≤ (c - 13 / 2) / 2 := by linarith
    refine ⟨raise b ((c - 13 / 2) / 2), inputs_raise h hd, plane_raise hp hd, ?_⟩
    rw [raise_top b _ 4]; linarith

theorem five_pair_iff (c : ℝ) : ((∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 5 + 2 * b 5 4) ∧
    (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 5 + 2 * b 5 4 = c)) ↔ c = 13 / 2 := by
  rw [five_lower_iff, five_exact_iff]; exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### Rank 6 -/

theorem six_lower_iff (c : ℝ) : (∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 6 + 2 * b 6 5) ↔ c ≤ 153 / 20 := by
  constructor
  · intro H; obtain ⟨b, h, hp, he⟩ := Release.rank_six_exact; linarith [H b h]
  · intro hc b h; linarith [Release.rank_six b h]

theorem six_exact_iff (c : ℝ) : (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 6 + 2 * b 6 5 = c) ↔ 153 / 20 ≤ c := by
  constructor
  · rintro ⟨b, h, hp, he⟩; linarith [Release.rank_six b h]
  · intro hc; obtain ⟨b, h, hp, he⟩ := Release.rank_six_exact
    have hd : 0 ≤ (c - 153 / 20) / 2 := by linarith
    refine ⟨raise b ((c - 153 / 20) / 2), inputs_raise h hd, plane_raise hp hd, ?_⟩
    rw [raise_top b _ 5]; linarith

theorem six_pair_iff (c : ℝ) : ((∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 6 + 2 * b 6 5) ∧
    (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 6 + 2 * b 6 5 = c)) ↔ c = 153 / 20 := by
  rw [six_lower_iff, six_exact_iff]; exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### Rank 7 -/

theorem seven_lower_iff (c : ℝ) : (∀ b : ℕ → ℕ → ℝ, Inputs b → Plane b → (c : ℝ) ≤ 7 + 2 * b 7 6) ↔ c ≤ 87 / 10 := by
  constructor
  · intro H; obtain ⟨b, h, hp, he⟩ := Release.rank_seven_exact; linarith [H b h hp]
  · intro hc b h hp; linarith [Release.rank_seven b h hp]

theorem seven_exact_iff (c : ℝ) : (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 7 + 2 * b 7 6 = c) ↔ 87 / 10 ≤ c := by
  constructor
  · rintro ⟨b, h, hp, he⟩; linarith [Release.rank_seven b h hp]
  · intro hc; obtain ⟨b, h, hp, he⟩ := Release.rank_seven_exact
    have hd : 0 ≤ (c - 87 / 10) / 2 := by linarith
    refine ⟨raise b ((c - 87 / 10) / 2), inputs_raise h hd, plane_raise hp hd, ?_⟩
    rw [raise_top b _ 6]; linarith

theorem seven_pair_iff (c : ℝ) : ((∀ b : ℕ → ℕ → ℝ, Inputs b → Plane b → (c : ℝ) ≤ 7 + 2 * b 7 6) ∧
    (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 7 + 2 * b 7 6 = c)) ↔ c = 87 / 10 := by
  rw [seven_lower_iff, seven_exact_iff]; exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### Rank 8 -/

theorem eight_lower_iff (c : ℝ) : (∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 8 + 2 * b 8 7) ↔ c ≤ 1371 / 140 := by
  constructor
  · intro H; obtain ⟨b, h, hp, he⟩ := Release.rank_eight_exact; linarith [H b h]
  · intro hc b h; linarith [Release.rank_eight b h]

theorem eight_exact_iff (c : ℝ) : (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 8 + 2 * b 8 7 = c) ↔ 1371 / 140 ≤ c := by
  constructor
  · rintro ⟨b, h, hp, he⟩; linarith [Release.rank_eight b h]
  · intro hc; obtain ⟨b, h, hp, he⟩ := Release.rank_eight_exact
    have hd : 0 ≤ (c - 1371 / 140) / 2 := by linarith
    refine ⟨raise b ((c - 1371 / 140) / 2), inputs_raise h hd, plane_raise hp hd, ?_⟩
    rw [raise_top b _ 7]; linarith

theorem eight_pair_iff (c : ℝ) : ((∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 8 + 2 * b 8 7) ∧
    (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 8 + 2 * b 8 7 = c)) ↔ c = 1371 / 140 := by
  rw [eight_lower_iff, eight_exact_iff]; exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### Rank 9 -/

theorem nine_lower_iff (c : ℝ) : (∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 9 + 2 * b 9 8) ↔ c ≤ 109 / 10 := by
  constructor
  · intro H; obtain ⟨b, h, hp, he⟩ := Release.rank_nine_exact; linarith [H b h]
  · intro hc b h; linarith [Release.rank_nine b h]

theorem nine_exact_iff (c : ℝ) : (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 9 + 2 * b 9 8 = c) ↔ 109 / 10 ≤ c := by
  constructor
  · rintro ⟨b, h, hp, he⟩; linarith [Release.rank_nine b h]
  · intro hc; obtain ⟨b, h, hp, he⟩ := Release.rank_nine_exact
    have hd : 0 ≤ (c - 109 / 10) / 2 := by linarith
    refine ⟨raise b ((c - 109 / 10) / 2), inputs_raise h hd, plane_raise hp hd, ?_⟩
    rw [raise_top b _ 8]; linarith

theorem nine_pair_iff (c : ℝ) : ((∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 9 + 2 * b 9 8) ∧
    (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ Plane b ∧ 9 + 2 * b 9 8 = c)) ↔ c = 109 / 10 := by
  rw [nine_lower_iff, nine_exact_iff]; exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### Rank 7 without the plane bound -/

theorem seven_plain_lower_iff (c : ℝ) : (∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 7 + 2 * b 7 6) ↔ c ≤ 26 / 3 := by
  constructor
  · intro H; obtain ⟨b, h, he⟩ := Release.rank_seven_plain_exact; linarith [H b h]
  · intro hc b h; linarith [Release.rank_seven_plain b h]

theorem seven_plain_exact_iff (c : ℝ) : (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ 7 + 2 * b 7 6 = c) ↔ 26 / 3 ≤ c := by
  constructor
  · rintro ⟨b, h, he⟩; linarith [Release.rank_seven_plain b h]
  · intro hc; obtain ⟨b, h, he⟩ := Release.rank_seven_plain_exact
    have hd : 0 ≤ (c - 26 / 3) / 2 := by linarith
    refine ⟨raise b ((c - 26 / 3) / 2), inputs_raise h hd, ?_⟩
    rw [raise_top b _ 6]; linarith

theorem seven_plain_pair_iff (c : ℝ) : ((∀ b : ℕ → ℕ → ℝ, Inputs b → (c : ℝ) ≤ 7 + 2 * b 7 6) ∧
    (∃ b : ℕ → ℕ → ℝ, Inputs b ∧ 7 + 2 * b 7 6 = c)) ↔ c = 26 / 3 := by
  rw [seven_plain_lower_iff, seven_plain_exact_iff]; exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### The hypotheses are used -/

/-- Without the plane bound, `87/10` at rank 7 is false; `rank_seven_plain` still gives `26/3`. -/
theorem seven_needs_plane : ¬ ∀ b : ℕ → ℕ → ℝ, Inputs b → (87 / 10 : ℝ) ≤ 7 + 2 * b 7 6 := by
  rw [seven_plain_lower_iff]; norm_num

/-- No constant function meets the inputs. -/
theorem const_fails (c : ℝ) : ¬ Inputs (fun _ _ => c) := by
  intro h
  have h1 : (0 : ℝ) ≤ c := h.one 0 (by norm_num)
  have h2 : c + c ≤ c := h.recursion 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h.packing 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h3; linarith

end SimplexRecursion.Sharp
