import TwoRow.Bounds
import TwoRow.Witnesses

/-! Exact suprema and attaining Parseval frames in the FramesLean formulation. -/
namespace TwoRow
noncomputable section
open Matrix CeilingProof FramesCeiling

variable {n : ℕ} {m a : ℝ}

theorem feasible_of_witness
    (h : ∃ F : Mat 2 n, F * Fᴴ = 1 ∧ Floor F m ∧ ∀ i, energy F i = a) :
    FeasibleFloor ℂ 2 n m := by
  obtain ⟨F,hf,hg,_⟩ := h
  exact ⟨F,hf,hg⟩

theorem sharp (hn : 2 ≤ n) (att : FeasibleFloor ℂ 2 n m)
    (up : ∀ t : ℝ, FeasibleFloor ℂ 2 n t → t ≤ m) : M ℂ 2 n = m :=
  le_antisymm (csSup_le (floors_nonempty ℂ 2 n hn) (fun t ht => up t ht))
    (le_csSup (floors_bddAbove 2 n hn) att)

theorem attained (hn : 2 ≤ n)
    (h : ∃ F : Mat 2 n, F * Fᴴ = 1 ∧ Floor F m ∧ ∀ i, energy F i = a)
    (up : ∀ t : ℝ, FeasibleFloor ℂ 2 n t → t ≤ m) :
    ∃ F : Mat 2 n, F * Fᴴ = 1 ∧ minDet F hn = m ∧ ∀ i, energy F i = a := by
  obtain ⟨F,hF,hf,he⟩ := h
  exact ⟨F,hF, le_antisymm (up _ ⟨F,hF,min_le F hn⟩) (le_min F hn _ hf), he⟩

theorem M_six : M ℂ 2 6 = 1/18 :=
  sharp (by decide) (feasible_of_witness octahedron) six_bound

theorem M_twelve : M ℂ 2 12 = (5 - Real.sqrt 5)/360 :=
  sharp (by decide) (feasible_of_witness icosahedron) twelve_bound

theorem six_attained :
    ∃ F : Mat 2 6, F * Fᴴ = 1 ∧ minDet F (by decide) = 1/18 ∧ ∀ i, energy F i = 1/3 :=
  attained (by decide) octahedron six_bound

theorem twelve_attained :
    ∃ F : Mat 2 12, F * Fᴴ = 1 ∧ minDet F (by decide) = (5 - Real.sqrt 5)/360 ∧
      ∀ i, energy F i = 1/6 :=
  attained (by decide) icosahedron twelve_bound

theorem six_pointwise (F : Mat 2 6) (h : F * Fᴴ = 1) :
    minDet F (by decide) ≤ 1/18 :=
  six_bound _ ⟨F,h,min_le F (by decide)⟩

theorem twelve_pointwise (F : Mat 2 12) (h : F * Fᴴ = 1) :
    minDet F (by decide) ≤ (5 - Real.sqrt 5)/360 :=
  twelve_bound _ ⟨F,h,min_le F (by decide)⟩

theorem eleven_lower : (5 - Real.sqrt 5)/300 ≤ M ℂ 2 11 :=
  le_csSup (floors_bddAbove 2 11 (by decide)) eleven_feasible

end
end TwoRow
