import Local37.Geometry
import Frames37.Fourier
import Frames37.Attainment

namespace Local37
open Matrix Frames37

theorem phases_comp (X : Frame) (v w : Phases) : phased (phased X v) w = phased X (v*w) := by
  ext i j; simp [phased,mul_assoc]
theorem phases_one (X : Frame) : phased X 1 = X := by ext i j; simp [phased]
theorem phase_cross (X Y : Frame) (v : Phases) : phased X v * (phased Y v)ᴴ = X * Yᴴ := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,phased,star_mul']
  apply Finset.sum_congr rfl
  intro k _
  have h : (v k : ℂ)*star (v k : ℂ)=1 := by simp [Complex.mul_conj]
  calc _ = X i k * star (Y j k) * ((v k:ℂ)*star (v k:ℂ)) := by ring
       _ = _ := by rw [h,mul_one]
theorem phase_min (X : Frame) (v : Phases) : minN (phased X v) = minN X := by
  unfold minN
  congr 1
  funext t
  let c := columns t
  change Complex.normSq ((phased X v).submatrix id c).det = Complex.normSq (X.submatrix id c).det
  have hm : (phased X v).submatrix id c = X.submatrix id c * diagonal (fun j => (v (c j):ℂ)) := by
    ext i j; simp [phased, Matrix.mul_diagonal]
  rw [hm,Matrix.det_mul,Matrix.det_diagonal,Complex.normSq_mul, map_prod]
  simp

theorem phase_left (L : Matrix (Fin 3) (Fin 3) ℂ) (X : Frame) (z : Phases) :
    phased (L*X) z = L*phased X z := by
  ext i j; simp [phased, Matrix.mul_apply,Finset.sum_mul,mul_assoc]

theorem unitary_min (U : Matrix.unitaryGroup (Fin 3) ℂ) (X : Frame) :
    minN ((U:Matrix _ _ ℂ)*X) = minN X := by
  have hu : Complex.normSq (U:Matrix (Fin 3) (Fin 3) ℂ).det=1 := by
    have he := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp U.property)
    change ((U:Matrix (Fin 3) (Fin 3) ℂ)*(U:Matrix (Fin 3) (Fin 3) ℂ)ᴴ).det = (1:Matrix (Fin 3) (Fin 3) ℂ).det at he
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj, Matrix.det_one] at he
    exact_mod_cast he
  unfold minN
  congr 1
  funext t
  let c := columns t
  change Complex.normSq (((U:Matrix _ _ ℂ)*X.submatrix id c).det) = Complex.normSq (X.submatrix id c).det
  rw [Matrix.det_mul,Complex.normSq_mul,hu,one_mul]

private def twist (b : Bool) : ℂ →+* ℂ := if b then starRingEnd ℂ else RingHom.id _
private theorem tw_norm (b : Bool) (x : ℂ) : Complex.normSq (twist b x) = Complex.normSq x := by
  cases b <;> simp [twist]
private theorem label_entry (l : Label) (X : Frame) (i j) :
    label l X i j = twist l.2 (X i (l.1 j)) := by cases hb : l.2 <;> simp [label,twist,hb]
private theorem tw_star (b : Bool) (x : ℂ) : star (twist b x) = twist b (star x) := by
  cases b <;> simp [twist]

theorem label_cross (l : Label) (X Y : Frame) :
    label l X * (label l Y)ᴴ = (X*Yᴴ).map (twist l.2) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,label_entry,Matrix.map_apply]
  change (∑ k, twist l.2 (X i (l.1 k))*star (twist l.2 (Y j (l.1 k)))) = twist l.2 ((X*Yᴴ) i j)
  simp only [tw_star,← map_mul,← map_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact congrArg _ (Equiv.sum_comp l.1 (fun k => X i k * star (Y j k)))

theorem label_parseval (l : Label) {X : Frame} (hx : X*Xᴴ=1) : label l X*(label l X)ᴴ=1 := by
  rw [label_cross,hx]; simp
theorem label_undo (l : Label) (X : Frame) : label (l.1.symm,l.2) (label l X)=X := by
  ext i j
  cases hb : l.2 <;> simp [label,hb]

theorem label_dist (l : Label) (X Y : Frame) (hx : X*Xᴴ=1) (hy : Y*Yᴴ=1) :
    chordSq (label l X) (label l Y)=chordSq X Y := by
  rw [chord_trace _ _ (label_parseval l hx) (label_parseval l hy),chord_trace _ _ hx hy,label_cross,
    frob_entries,frob_entries]
  simp [tw_norm]

private theorem sorted : ∀ (a b c : Fin 7), a≠b → a≠c → b≠c →
    ∃ t ∈ triples, ∃ p : Equiv.Perm (Fin 3), ![a,b,c] = columns t ∘ p := by
  intro a b c hab hac hbc
  let build (u v w : Fin 7) (h1 : u < v) (h2 : v < w) :
      (u,v,w) ∈ triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩
  rcases lt_or_gt_of_ne hab with h₁|h₁ <;> rcases lt_or_gt_of_ne hac with h₂|h₂ <;>
    rcases lt_or_gt_of_ne hbc with h₃|h₃
  · refine ⟨(a,b,c), build _ _ _ (by omega) (by omega), (Equiv.refl _).trans (Equiv.refl _), ?_⟩
    funext i; fin_cases i <;> rfl
  · refine ⟨(a,c,b), build _ _ _ (by omega) (by omega), (Equiv.refl _).trans (Equiv.swap (1 : Fin 3) 2), ?_⟩
    funext i; fin_cases i <;> rfl
  · omega
  · refine ⟨(c,a,b), build _ _ _ (by omega) (by omega), (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2), ?_⟩
    funext i; fin_cases i <;> rfl
  · refine ⟨(b,a,c), build _ _ _ (by omega) (by omega), (Equiv.refl _).trans (Equiv.swap (0 : Fin 3) 1), ?_⟩
    funext i; fin_cases i <;> rfl
  · omega
  · refine ⟨(b,c,a), build _ _ _ (by omega) (by omega), (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2), ?_⟩
    funext i; fin_cases i <;> rfl
  · refine ⟨(c,b,a), build _ _ _ (by omega) (by omega), (Equiv.refl _).trans (Equiv.swap (0 : Fin 3) 2), ?_⟩
    funext i; fin_cases i <;> rfl

private theorem label_le (l : Label) (X : Frame) : minN X ≤ minN (label l X) := by
  apply Finset.le_inf'
  intro t ht
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp ht
  obtain ⟨v,hv,p,hp⟩ := sorted (l.1 t.1) (l.1 t.2.1) (l.1 t.2.2)
    (l.1.injective.ne ha.ne) (l.1.injective.ne (lt_trans ha hb).ne) (l.1.injective.ne hb.ne)
  have hh : (label l X).submatrix id (columns t) = ((X.submatrix id (columns v)).submatrix id p).map (twist l.2) := by
    ext i j
    have he : l.1 (columns t j) = columns v (p j) := by
      rw [← Function.comp_apply (f := columns v), ← hp]
      fin_cases j <;> rfl
    simp only [Matrix.map_apply,Matrix.submatrix_apply,id_eq,label_entry]
    change twist l.2 (X i (l.1 (columns t j))) = twist l.2 (X i (columns v (p j)))
    rw [he]
  change minN X ≤ Complex.normSq ((label l X).submatrix id (columns t)).det
  rw [hh]
  change minN X ≤ Complex.normSq (((twist l.2).mapMatrix ((X.submatrix id (columns v)).submatrix id p)).det)
  rw [← RingHom.map_det, tw_norm, Matrix.det_permute', Complex.normSq_mul]
  have hv' : minN X ≤ tripleN X v := Finset.inf'_le _ hv
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;> simpa [h,tripleN] using hv'

theorem label_min (l : Label) (X : Frame) : minN (label l X)=minN X := by
  have h := label_le (l.1.symm,l.2) (label l X)
  rw [label_undo] at h
  exact le_antisymm h (label_le l X)
end Local37
