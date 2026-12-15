import Eight.Ascent

/-! Exact cost comparison for a change in just one column. -/
namespace Eight
noncomputable section
open Finset Matrix FramesCeiling CeilingProof TwoRow

theorem double_cost (F : Mat 2 8) :
    ∑ i, ∑ j, readSq (colsOf F i) (colsOf F j) = 2 * mass F := by
  have e (i j : Site) : readSq (colsOf F i) (colsOf F j) =
      ((F 0 i * star (F 0 i)) * (F 1 j * star (F 1 j)) +
       (F 1 i * star (F 1 i)) * (F 0 j * star (F 0 j)) -
       (F 0 i * star (F 1 i)) * (F 1 j * star (F 0 j)) -
       (F 1 i * star (F 0 i)) * (F 0 j * star (F 1 j))).re := by
    rw [readSq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      ← Complex.star_def, wedge, colsOf, colsOf, star_sub, star_mul, star_mul]
    congr 1
    ring
  simp only [e, ← Complex.re_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [mass, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [show ∀ a b c d : ℂ, a*b+b*a-c*d-d*c = (a*b-c*d)+(a*b-c*d) by intros; ring,
    Complex.add_re, two_mul]

theorem cost_floor (f : Family) (hf : ∀ i j, i ≠ j → opt ≤ readSq (f i) (f j)) :
    2 ≤ ∑ i, ∑ j, readSq (f i) (f j) := by
  let F : Mat 2 8 := Matrix.of ![fun i => (f i).1,fun i => (f i).2]
  have cf : colsOf F = f := by funext i; rfl
  have fl : Floor F opt := (floor_iff_pairs F _).mpr hf
  have hp := opt_pos.trans_le (floor_le_mass fl (by decide))
  obtain ⟨G,hg,hn⟩ := normalize_floor F fl hp
  have hi : opt / mass F ≤ opt :=
    le_csSup (floors_bddAbove 2 8 (by decide)) ⟨G,hg,hn⟩
  have m := (div_le_iff₀ hp).mp hi
  rw [← cf, double_cost]
  apply (mul_le_mul_iff_right₀ opt_pos).mp
  linarith only [m]

def awayCost (f : Family) (i : Site) (v : Col) : ℝ :=
  ∑ k ∈ univ.erase i, readSq v (f k)

private theorem cost_split (f : Family) (i : Site) :
    (∑ x, ∑ y, readSq (f x) (f y)) = 2 * awayCost f i (f i) +
      ∑ x ∈ univ.erase i, ∑ y ∈ univ.erase i, readSq (f x) (f y) := by
  have cut (g : Site → ℝ) : ∑ k, g k = g i + ∑ k ∈ univ.erase i, g k :=
    (add_sum_erase _ g (mem_univ i)).symm
  rw [cut]
  simp only [cut (fun y => readSq _ (f y)), read_self, sum_add_distrib, read_sym _ (f i)]
  unfold awayCost
  ring

theorem replace_cost (F : Mat 2 8) (hf : F * Fᴴ = 1)
    (hm : minDet F (by decide) = M ℂ 2 8) (i : Site) (v : Col)
    (hv : ∀ k, k ≠ i → opt ≤ readSq v (colsOf F k)) :
    awayCost (colsOf F) i (colsOf F i) ≤ awayCost (colsOf F) i v := by
  let f := colsOf F
  let g : Family := fun k => if k = i then v else f k
  have gi : g i = v := if_pos rfl
  have go (k) (hk : k ≠ i) : g k = f k := if_neg hk
  have fl : ∀ x y, x ≠ y → opt ≤ readSq (g x) (g y) := by
    intro x y xy
    by_cases h : x = i
    · subst x; rw [gi,go y xy.symm]; exact hv _ xy.symm
    rw [go x h]
    by_cases q : y = i
    · subst y; rw [gi,read_sym]; exact hv _ xy
    rw [go y q]
    exact (optimal_of_matrix F hf hm).2 _ _ xy
  have e : (∑ x ∈ univ.erase i, ∑ y ∈ univ.erase i, readSq (g x) (g y)) =
      ∑ x ∈ univ.erase i, ∑ y ∈ univ.erase i, readSq (f x) (f y) := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [go x (mem_erase.mp hx).1, go y (mem_erase.mp hy).1]
  have c : awayCost g i (g i) = awayCost f i v := by
    apply sum_congr rfl
    intro x hx
    rw [gi,go x (mem_erase.mp hx).1]
  have low := cost_floor g fl
  rw [cost_split g i,e,c] at low
  have eq := double_cost F
  rw [mass,hf,Matrix.det_one,Complex.one_re,cost_split _ i] at eq
  change awayCost f i (f i) ≤ awayCost f i v
  change 2 * awayCost f i (f i) +
    (∑ x ∈ univ.erase i, ∑ y ∈ univ.erase i, readSq (f x) (f y)) = _ at eq
  linarith only [low,eq]

end
end Eight
