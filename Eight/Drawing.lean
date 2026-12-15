import Eight.Plane

/-! A straight segment and ray drawing in the complex plane for every pole.
The common endpoint of all outward rays represents the pole at infinity. -/
namespace Eight.Stationary
noncomputable section

variable (X : Stationary)
def disk (z : Site → ℂ) (o x y : Site) (w : ℂ) :=
  X.r x * X.d o y * ‖w-z y‖^2 + X.r y * X.d o x * ‖w-z x‖^2 - X.r o * (‖w‖^2 + X.S)

structure Drawing (o : Site) (z : Site → ℂ) : Prop where
  chart : X.Chart o z
  injective : ∀ x y, o ≠ x → o ≠ y → x ≠ y → z x ≠ z y
  lower : ∀ x y, o ≠ x → o ≠ y → X.d x y = 1 → ∃ L, OnEdge z o x y L
  radial : ∀ x, X.d o x = 1 → Radial z o x
  no_vertex : ∀ x y k, o ≠ x → o ≠ y → o ≠ k → X.d x y = 1 →
    ∀ t : ℝ, 0 < t → t < 1 → mix t (z x) (z y) ≠ z k
  no_cross : ∀ x y a b, o ≠ x → o ≠ y → o ≠ a → o ≠ b → a ≠ x → a ≠ y →
    X.d x y = 1 → X.d a b = 1 → ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
    mix t (z x) (z y) ≠ mix u (z a) (z b)
  ray_clear : ∀ x a b, X.d o x = 1 → o ≠ a → o ≠ b → ∀ c t : ℝ, 1 < c → 0 ≤ t → t ≤ 1 →
    (c:ℂ)*z x ≠ mix t (z a) (z b)
  ray_disjoint : ∀ x y, X.d o x = 1 → X.d o y = 1 → x ≠ y →
    ∀ c d : ℝ, 0 < c → 0 < d → (c:ℂ)*z x ≠ (d:ℂ)*z y

theorem pos_d {x y : Site} (xy : x ≠ y) : 0 < X.d x y := by linarith only [X.floor x y xy]
theorem pos_r (x : Site) : 0 < X.r x := by linarith only [X.row_min x]

variable {X} {o x y : Site} {z : Site → ℂ}

theorem Chart.injective (h : X.Chart o z) (ox : o ≠ x) (oy : o ≠ y) (xy : x ≠ y) :
    z x ≠ z y := by
  have p := div_pos (mul_pos (sq_pos_of_pos (X.pos_r o)) (X.pos_d xy))
    (mul_pos (X.pos_d ox) (X.pos_d oy))
  rw [← h.2 x y ox oy] at p
  intro e
  simp [e] at p

theorem Chart.disk_eval (h : X.Chart o z) (ox : o ≠ x) (oy : o ≠ y)
    {k : Site} (ok : o ≠ k) :
    X.disk z o x y (z k) =
      X.r o^2 / X.d o k * (X.r x * X.d y k + X.r y * X.d x k - X.r k) := by
  have p := X.pos_d ox
  have q := X.pos_d oy
  have r := X.pos_d ok
  rw [disk,h.2 _ _ ok oy,h.2 _ _ ok ox,h.1 _ ok,X.ds k y,X.ds k x]
  field_simp
  ring

theorem Chart.lower (h : X.Chart o z) (bounds : X.RowBounds)
    (ox : o ≠ x) (oy : o ≠ y) (xy : X.d x y = 1) : ∃ L, OnEdge z o x y L := by
  let c := X.r x * X.d o y + X.r y * X.d o x - X.r o
  have cp : 0 < c := by
    unfold c
    rw [X.ds o y,X.ds o x]
    exact sub_pos.mpr (bounds.edge_gap xy ox.symm oy.symm)
  let L := fun w : ℂ => ‖w‖^2 - X.disk z o x y w / c
  refine ⟨L,?_,?_,?_,?_⟩
  · intro t u v
    have e := mix_norm t u v 0
    simp only [sub_zero] at e
    unfold L disk
    rw [mix_norm,mix_norm,e]
    field_simp
    unfold c
    ring
  · simp [L,h.disk_eval ox oy ox,X.diag,X.ds y x,xy]
  · simp [L,h.disk_eval ox oy oy,X.diag,xy]
  · intro k ok kx ky
    apply sub_lt_self
    rw [h.disk_eval ox oy ok]
    exact div_pos (mul_pos (div_pos (sq_pos_of_pos (X.pos_r _)) (X.pos_d ok))
      (sub_pos.mpr (bounds.edge_gap xy kx.symm ky.symm))) cp

theorem Chart.radial (h : X.Chart o z) (bounds : X.RowBounds) (ox : X.d o x = 1) :
    Radial z o x := by
  have ne := X.distinct ox
  have p := X.pos_r o
  constructor
  · rw [h.1 _ ne,ox,div_one]
    linarith only [X.upper,X.row_min o,X.row_min x,
      mul_nonneg (sub_nonneg.mpr (X.row_min o)) (sub_nonneg.mpr (X.row_min x))]
  · intro k ok kx
    have t := X.pos_d ok
    have g : 0 < X.r o * X.d x k + X.r x * X.d o k - X.r k :=
      sub_pos.mpr (bounds.edge_gap ox ok kx.symm)
    have e : 2*(‖z x‖^2 - rp (z x) (z k)) =
        X.r o / X.d o k * (X.r o * X.d x k + X.r x * X.d o k - X.r k) := by
      rw [mul_sub,norm_dot,h.1 _ ne,h.1 _ ok,h.2 _ _ ne ok,ox]
      field_simp
      ring
    linarith only [e,mul_pos (div_pos p t) g]

theorem Chart.drawing (h : X.Chart o z) (bounds : X.RowBounds) : X.Drawing o z := by
  refine ⟨h,fun _ _ => h.injective,fun _ _ => h.lower bounds,fun _ => h.radial bounds,?_,?_,?_,?_⟩
  · intro x y k ox oy ok xy t ht ht'
    obtain ⟨_,p⟩ := h.lower bounds ox oy xy
    exact p.clear (h.injective ox oy (X.distinct xy)) ok ht ht'
  · intro x y a b ox oy oa ob ax ay xy ab t u ht ht' hu hu'
    obtain ⟨_,p⟩ := h.lower bounds ox oy xy
    obtain ⟨_,q⟩ := h.lower bounds oa ob ab
    exact p.disjoint q ox oy oa ob ax ay ht ht' hu hu'
  · intro x a b ox oa ob c t hc ht ht'
    exact (h.radial bounds ox).clear oa ob hc ht ht'
  · intro x y ox oy xy c d hc hd
    exact (h.radial bounds ox).disjoint (h.radial bounds oy)
      (X.distinct ox) (X.distinct oy) xy hc hd

end
end Eight.Stationary
