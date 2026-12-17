import Transfer38.Statement
import Transfer38.Proof

/-! The Transfer38 results, each stated in full and tied by `rfl` to the pinned `Transfer38/Statement.lean`. -/
namespace Transfer38.Release
open Matrix FramesCeiling

theorem complement_five_three :
    ∀ F : Matrix (Fin 5) (Fin 8) ℂ, F * Fᴴ = 1 →
      ∃ G : Matrix (Fin 3) (Fin 8) ℂ, G * Gᴴ = 1 ∧ Transfer38.Complementary G F :=
  Transfer38.complement_five_three_proof
example : type_of% @complement_five_three = Transfer38.complement_five_three := rfl

theorem complement_three_five :
    ∀ F : Matrix (Fin 3) (Fin 8) ℂ, F * Fᴴ = 1 →
      ∃ G : Matrix (Fin 5) (Fin 8) ℂ, G * Gᴴ = 1 ∧ Transfer38.Complementary G F :=
  Transfer38.complement_three_five_proof
example : type_of% @complement_three_five = Transfer38.complement_three_five := rfl

theorem moment58_lower :
    ∀ Φ : Matrix (Fin 5) (Fin 8) ℂ, Φ * Φᴴ = 1 → (1 : ℝ) / 48 ≤ Transfer38.momentd Φ :=
  Transfer38.moment58_lower_proof
example : type_of% @moment58_lower = Transfer38.moment58_lower := rfl

theorem moment58_min :
    IsLeast {m : ℝ | ∃ Φ : Matrix (Fin 5) (Fin 8) ℂ, Φ * Φᴴ = 1 ∧ Transfer38.momentd Φ = m} (1 / 48) :=
  Transfer38.moment58_min_proof
example : type_of% @moment58_min = Transfer38.moment58_min := rfl

theorem moment58_equality :
    ∀ (Φ : Matrix (Fin 5) (Fin 8) ℂ) (G : Matrix (Fin 3) (Fin 8) ℂ), Φ * Φᴴ = 1 → G * Gᴴ = 1 →
      Transfer38.Complementary G Φ → (Transfer38.momentd Φ = 1 / 48 ↔ SharpMoment38.IsWhitenedSICDeletion G) :=
  Transfer38.moment58_equality_proof
example : type_of% @moment58_equality = Transfer38.moment58_equality := rfl

theorem M_compl : ∀ d n : ℕ, d ≤ n → M ℂ d n = M ℂ (n - d) n :=
  Transfer38.M_compl_proof
example : type_of% @M_compl = Transfer38.M_compl := rfl

theorem five_eight : M ℂ 5 8 = M ℂ 3 8 ∧ rho ℂ 5 8 = rho ℂ 3 8 :=
  Transfer38.five_eight_proof
example : type_of% @five_eight = Transfer38.five_eight := rfl

theorem rho_transfer :
    ∀ d n : ℕ, 3 ≤ d → 3 ≤ n - d → (9 ≤ n ∨ (n = 8 ∧ (d = 3 ∨ d = 5))) → rho ℂ d n ≤ rho ℂ 3 8 :=
  Transfer38.rho_transfer_proof
example : type_of% @rho_transfer = Transfer38.rho_transfer := rfl

theorem pointwise_transfer :
    ∀ c : ℝ, 0 ≤ c →
      (∀ F : Matrix (Fin 3) (Fin 8) ℂ, F * Fᴴ = 1 → ((8 : ℕ).choose 3 : ℝ) * minDet F (by norm_num) ≤ c) →
      ∀ d n : ℕ, 3 ≤ d → ∀ h : 3 ≤ n - d, (9 ≤ n ∨ (n = 8 ∧ (d = 3 ∨ d = 5))) →
        ∀ F : Matrix (Fin d) (Fin n) ℂ, F * Fᴴ = 1 → (n.choose d : ℝ) * minDet F (by omega) ≤ c :=
  Transfer38.pointwise_transfer_proof
example : type_of% @pointwise_transfer = Transfer38.pointwise_transfer := rfl

theorem TheoremB_of_A :
    rho ℂ 3 8 < 20 / 29 →
      ∀ d n : ℕ, 3 ≤ d → 3 ≤ n - d → (9 ≤ n ∨ (n = 8 ∧ (d = 3 ∨ d = 5))) → rho ℂ d n < 20 / 29 :=
  Transfer38.TheoremB_of_A_proof
example : type_of% @TheoremB_of_A = Transfer38.TheoremB_of_A := rfl

end Transfer38.Release
