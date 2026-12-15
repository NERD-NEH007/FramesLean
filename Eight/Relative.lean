import Eight.Star

/-! The relative orientations of the contact stars determine the continuation
of a plan once one star has been fixed. The sign premise is explicit. -/
namespace Eight.Rebuild
noncomputable section
open Masks

def StarAt (m : Mask) (t : Step) : Prop :=
  sep t.2 ∧ edge m t.1 t.2.1 = true ∧ edge m t.1 t.2.2.1 = true ∧ edge m t.1 t.2.2.2 = true

def Inside (L : List Site) (t : Step) : Prop := t.1 ∈ L ∧ seen L t.2

def Relative (P Q : Model) (m : Mask) : Prop :=
  ∀ t u, StarAt m t → StarAt m u →
    (0 ≤ P.height t.2 t.1 * P.height u.2 u.1 ↔ 0 ≤ Q.height t.2 t.1 * Q.height u.2 u.1)

variable {P Q : Model} {L : List Site} {m : Mask} {t u : Step}

theorem usable_iff : usable m L t = true ↔ StarAt m t ∧ seen L t.2 := by
  simp only [usable,StarAt,Bool.and_eq_true,decide_eq_true_eq]
  tauto

theorem StarAt.nz (hu : StarAt m u) (p : P.realizes m) (s : P.X.Screen) :
    P.height u.2 u.1 ≠ 0 :=
  P.star s hu.1 ((p _ _).mp hu.2.1) ((p _ _).mp hu.2.2.1) ((p _ _).mp hu.2.2.2)

theorem Agree.cross (e : Agree P Q L) (ht : Inside L t) (hu : Inside L u) :
    P.height t.2 t.1 * P.height u.2 u.1 = Q.height t.2 t.1 * Q.height u.2 u.1 := by
  let z (T : Model) (i) := T.X.p (T.order i)
  have same (i j : Site) (hi : i ∈ L) (hj : j ∈ L) :
      B (z P i) (z P j) = B (z Q i) (z Q j) := by
    have g : D (z P i) (z P j) = D (z Q i) (z Q j) :=
      (P.X.coords _ _).trans ((e _ hi _ hj).trans (Q.X.coords _ _).symm)
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) g
  have idn (T : Model) := mixed (z T t.2.1) (z T t.2.2.1) (z T t.2.2.2) (z T t.1)
    (z T u.2.1) (z T u.2.2.1) (z T u.2.2.2) (z T u.1)
  have l := idn P
  have r := idn Q
  obtain ⟨hi,ha,hb,hc⟩ := ht
  obtain ⟨hj,hd,he,hf⟩ := hu
  simp only [same _ _ ha hd,same _ _ ha he,same _ _ ha hf,same _ _ ha hj,
    same _ _ hb hd,same _ _ hb he,same _ _ hb hf,same _ _ hb hj,
    same _ _ hc hd,same _ _ hc he,same _ _ hc hf,same _ _ hc hj,
    same _ _ hi hd,same _ _ hi he,same _ _ hi hf,same _ _ hi hj] at l
  rw [neg_mul] at l r
  have h := neg_injective (l.symm.trans r)
  unfold Model.height Stationary.ht heightAt
  rw [mul_mul_mul_comm,mul_mul_mul_comm (4:ℝ) _ (4:ℝ)]
  exact congrArg (fun w : ℝ => 4*4*w) h

theorem Agree.by_relative (e : Agree P Q L) (p : P.realizes m) (q : Q.realizes m)
    (s : P.X.Screen) (orient : Relative P Q m)
    (hu : StarAt m u) (ins : Inside L u) (ok : usable m L t = true) :
    Agree P Q (t.1 :: L) := by
  obtain ⟨ht,seen'⟩ := usable_iff.mp ok
  have mat : Match P Q t.2 t.1 :=
    ⟨((p _ _).mp ht.2.1).trans ((q _ _).mp ht.2.1).symm,
     ((p _ _).mp ht.2.2.1).trans ((q _ _).mp ht.2.2.1).symm,
     ((p _ _).mp ht.2.2.2).trans ((q _ _).mp ht.2.2.2).symm⟩
  have base := e.cross ins ins
  have sq : (P.height t.2 t.1 * P.height u.2 u.1)^2 =
      (Q.height t.2 t.1 * Q.height u.2 u.1)^2 := by
    rw [mul_pow,mul_pow,P.sq_height,Q.sq_height,e.project seen' mat mat,
      pow_two,base,pow_two]
  have same : P.height t.2 t.1 * P.height u.2 u.1 =
      Q.height t.2 t.1 * Q.height u.2 u.1 := by
    have signs := orient _ _ ht hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with g|g
    · exact g
    by_cases v : 0 ≤ P.height t.2 t.1 * P.height u.2 u.1
    · linarith only [g,v,signs.mp v]
    · linarith only [g,v,mt signs.mpr v]
  have add (y : Site) (hy : y ∈ L) : P.d t.1 y = Q.d t.1 y := by
    have j : Inside L (y,t.2) := ⟨hy,seen'⟩
    have prod := congrArg₂ (· * ·) same (e.cross j ins)
    rw [mul_mul_mul_comm,mul_mul_mul_comm (Q.height t.2 t.1) (Q.height u.2 u.1),← base] at prod
    have eq : P.height t.2 t.1 * P.height t.2 y = Q.height t.2 t.1 * Q.height t.2 y :=
      mul_right_cancel₀ (mul_ne_zero (hu.nz p s) (hu.nz p s)) prod
    rw [P.height_product,Q.height_product,e.project seen' mat (e.matches seen' hy),
      e.factor seen'] at eq
    exact mul_left_cancel₀ (Q.factor_pos ht.1).ne' (by linarith only [eq])
  intro i hi j hj
  rcases List.mem_cons.mp hi with rfl|a
  · rcases List.mem_cons.mp hj with rfl|b
    · rw [P.self,Q.self]
    · exact add _ b
  rcases List.mem_cons.mp hj with rfl|b
  · rw [P.symm,Q.symm]; exact add _ a
  exact e _ a _ b

end
end Eight.Rebuild
