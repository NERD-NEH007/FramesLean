import Eight.Volume
import TwoRow.Bounds

/-! Convert an arbitrary two-row Parseval frame into the raw real coordinates. -/
namespace Eight
noncomputable section
open TwoRow CeilingProof FramesCeiling Matrix Finset

def minor (F : Mat 2 8) (i j : Fin 8) : ℝ :=
  ‖F 0 i*F 1 j - F 1 i*F 0 j‖^2

def Pattern (F : Mat 2 8) (m : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 8), ∀ i,
    minor F (σ i) (σ (i+1)) = m ∧ minor F (σ i) (σ (i+2)) = m

def target : ℝ := (4 - Real.sqrt 2)/112

theorem target_pos : 0 < target := by
  unfold target
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem inverse_target : (32+8*Real.sqrt 2)*target = 1 := by
  unfold target
  linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem minor_eq (F : Mat 2 8) (i j : Fin 8) :
    minor F i j = detSq (F 0 i) (F 1 i) (F 0 j) (F 1 j) := by rw [minor,Complex.sq_norm]; rfl

theorem raw_coords (F : Mat 2 8) (h : F * Fᴴ = 1) {m : ℝ} (hm : 0 < m)
    (σ : Equiv.Perm (Fin 8)) :
    ∃ p : Fin 8 → V, (∀ i j, D (p i) (p j)*m = minor F (σ i) (σ j)) ∧
      (∑ i, ∑ j, D (p i) (p j))*m = 2 := by
  let w (i : Fin 8) := wt (F 0 i) (F 1 i)
  choose x hx using fun i => sphere_of_column (F 0 i) (F 1 i)
  have bal : Balanced x w := balance hx h
  have key (i j : Fin 8) :
      2*minor F i j = w i*w j - w i*w j*dot (x i) (x j) := by
    rw [minor_eq,(hx i).det (hx j)]
    unfold w
    ring
  have sum : ∑ i, ∑ j, minor F i j = 2 := by
    have mass : ∑ i, ∑ j, w i*w j = 4 := by
      simp only [← Finset.mul_sum, bal.total, ← Finset.sum_mul]
      norm_num
    have e : 2*(∑ i, ∑ j, minor F i j) = 4 := by
      simp only [Finset.mul_sum,key,sum_sub_distrib,mass,bal.energy,sub_zero]
    linarith only [e]
  let r := Real.sqrt m
  have hr : r^2 = m := Real.sq_sqrt hm.le
  have hr' : 0 < r := Real.sqrt_pos.mpr hm
  let u (i : Fin 8) : V :=
    ![w i/(2*r), w i*(x i).x/(2*r), w i*(x i).y/(2*r), w i*(x i).z/(2*r)]
  have e (i j : Fin 8) : D (u i) (u j)*m = minor F i j := by
    have hh : 2*(D (u i) (u j)*m) = w i*w j - w i*w j*dot (x i) (x j) := by
      rw [← hr]
      simp [D,B,u,dot]
      field_simp
      ring
    linarith only [hh,key i j]
  refine ⟨fun i => u (σ i), fun i j => e (σ i) (σ j), ?_⟩
  simp only [Finset.sum_mul, e]
  have re (i : Fin 8) : ∑ j, minor F (σ i) (σ j) = ∑ j, minor F (σ i) j :=
    Equiv.sum_comp σ (fun j => minor F (σ i) j)
  simp only [re]
  exact (Equiv.sum_comp σ (fun i => ∑ j, minor F i j)).trans sum

end
end Eight
