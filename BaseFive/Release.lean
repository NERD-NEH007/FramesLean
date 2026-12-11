import BaseFive.Statement
import BaseFive.Attain

/-! Exact complex two-by-five optimum in the frame and feasible-floor conventions. -/
namespace BaseFive.Release
open Matrix FramesCeiling

theorem min_le (F : Frame) (c : Fin 2 ↪o Fin 5) :
    minDet F (by decide +kernel) ≤ ‖(F.submatrix id c).det‖ ^ 2 := by
  let _ := Fintype.ofFinite (Fin 2 ↪o Fin 5)
  unfold minDet
  apply Finset.inf'_le
  exact Finset.mem_univ _

/-- The two retained Fourier rows attain 1/12. -/
theorem attainment : W * Wᴴ = 1 ∧ minDet W (by decide +kernel) = (1 : ℝ)/12 := by
  refine ⟨W_parseval, le_antisymm (upper W W_parseval _ (min_le W)) ?_⟩
  let _ := Fintype.ofFinite (Fin 2 ↪o Fin 5)
  unfold minDet
  apply Finset.le_inf'
  exact fun c _ => W_floor c

theorem pointwise (F : Frame) (hF : F * Fᴴ = 1) : minDet F (by decide +kernel) ≤ 1/12 :=
  upper F hF _ (min_le F)

theorem feasible_upper {t : ℝ} (h : FeasibleFloor ℂ 2 5 t) : t ≤ 1/12 := by
  obtain ⟨F,hF,ht⟩ := h
  exact upper F hF t ht

theorem attained_floor : (1 : ℝ)/12 ∈ floors ℂ 2 5 := ⟨W,W_parseval,W_floor⟩
theorem nonempty : (floors ℂ 2 5).Nonempty := ⟨_, attained_floor⟩
theorem bddAbove : BddAbove (floors ℂ 2 5) := ⟨1/12, fun _ h => feasible_upper h⟩

theorem exact_value : M ℂ 2 5 = (1 : ℝ)/12 :=
  le_antisymm (csSup_le nonempty fun _ h => feasible_upper h) (le_csSup bddAbove attained_floor)

example : (type_of% @BaseFive.Release.min_le) = BaseFive.Statement.min_le := rfl
example : (type_of% @BaseFive.Release.attainment) = BaseFive.Statement.attainment := rfl
example : (type_of% @BaseFive.Release.pointwise) = BaseFive.Statement.pointwise := rfl
example : (type_of% @BaseFive.Release.feasible_upper) = BaseFive.Statement.feasible_upper := rfl
example : (type_of% @BaseFive.Release.attained_floor) = BaseFive.Statement.attained_floor := rfl
example : (type_of% @BaseFive.Release.nonempty) = BaseFive.Statement.nonempty := rfl
example : (type_of% @BaseFive.Release.bddAbove) = BaseFive.Statement.bddAbove := rfl
example : (type_of% @BaseFive.Release.exact_value) = BaseFive.Statement.exact_value := rfl

end BaseFive.Release
