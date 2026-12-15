import Eight.QuadForm

/-! A fixed support compares adjacent outside points. A fixed point compares
two supports. Positive linear combinations suffice for both assertions. -/
namespace Eight.Quad
noncomputable section
open Rim

theorem expand (x y a b z : V) (L : Form) :
    test x y a b L z = L a * vol x y b z - L y * vol x a b z := by
  simp [test,vol,expand4,gram4]
  ring

theorem join (x y b z w : V) (r s : ℝ) :
    vol x y b (r • z + s • w) = r * vol x y b z + s * vol x y b w := by
  simp [vol,expand4,gram4]
  ring

private theorem kernel_vol {x y b z a : V} (L : Form)
    (h : L x = 0) (i : L y = 0) (j : L b = 0) (k : L z = 0) (l : 0 < L a) :
    vol x y b z = 0 := by
  by_contra ne
  let v : Fin 4 → V := ![x,y,b,z]
  have ind : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_det_ne_zero
    (A := Matrix.of v) ne
  have ker : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases t <;> assumption
  rw [ind.span_eq_top_of_card_eq_finrank (by simp [V])] at ker
  exact l.ne' (LinearMap.mem_ker.mp (ker (Submodule.mem_top (x := a))))

variable {x y a b z w : V} {S : Square x y a b} {L M : Form}

theorem start (p : Support x y a b z L) (e : L x = 0) :
    test x y a b L z = L b * vol x y a z := by
  have h := kernel_vol (y := L a • y - L y • a) (b := L a • b - L b • a)
    L e (by simp [mul_comm]) (by simp [mul_comm]) p.lz p.la
  apply mul_left_cancel₀ p.la.ne'
  rw [expand]
  have r : vol x (L a • y - L y • a) (L a • b - L b • a) z =
      L a * (L a * vol x y b z - L y * vol x a b z) - L a * (L b * vol x y a z) := by
    simp [vol,expand4,gram4]
    ring
  exact sub_eq_zero.mp (r.symm.trans h)

theorem finish (_p : Support x y a b z L) (e : L y = 0) :
    test x y a b L z = L a * vol x y b z := by rw [expand,e,zero_mul,sub_zero]

private theorem signs {f g : ℝ} (nf : f ≠ 0) (ng : g ≠ 0)
    (h : ∀ r s : ℝ, 0 < r → 0 < s → r*f+s*g ≠ 0) : 0 < f ↔ 0 < g := by
  constructor
  · intro hf
    rcases ng.lt_or_gt with u|u
    · exact False.elim (h (-g) f (neg_pos.mpr u) hf (by ring))
    exact u
  intro hg
  rcases nf.lt_or_gt with u|u
  · exact False.elim (h g (-f) hg (neg_pos.mpr u) (by ring))
  exact u

theorem fixed_point (o : Outside S z) (p : Support x y a b z L) (q : Support x y a b z M) :
    0 < test x y a b L z ↔ 0 < test x y a b M z := by
  apply signs (nz o p) (nz o q)
  intro r s hr hs
  have u : Support x y a b z (r • L + s • M) := by
    constructor <;> simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,p.lz,q.lz]
    · exact add_nonneg (mul_nonneg hr.le p.lx) (mul_nonneg hs.le q.lx)
    · exact add_nonneg (mul_nonneg hr.le p.ly) (mul_nonneg hs.le q.ly)
    · exact add_pos (mul_pos hr p.la) (mul_pos hs q.la)
    · exact add_pos (mul_pos hr p.lb) (mul_pos hs q.lb)
    · ring
  intro eq
  apply nz o u
  simp only [expand,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at eq ⊢
  linear_combination eq

theorem fixed_form (o : Outside S z) (t : Outside S w)
    (p : Support x y a b z L) (q : Support x y a b w L) :
    0 < test x y a b L z ↔ 0 < test x y a b L w := by
  apply signs (nz o p) (nz t q)
  intro r s hr hs
  have u : Outside S (r • z + s • w) := by
    constructor <;> simp only [map_add,map_smul,smul_eq_mul]
    · exact add_pos (mul_pos hr o.xy) (mul_pos hs t.xy)
    · exact add_pos (mul_pos hr o.ab) (mul_pos hs t.ab)
    · exact add_pos (mul_pos hr o.xa) (mul_pos hs t.xa)
    · exact add_pos (mul_pos hr o.yb) (mul_pos hs t.yb)
  have v : Support x y a b (r • z + s • w) L :=
    ⟨p.lx,p.ly,p.la,p.lb,by simp [p.lz,q.lz]⟩
  unfold test
  rw [← join]
  exact nz u v

end
end Eight.Quad
