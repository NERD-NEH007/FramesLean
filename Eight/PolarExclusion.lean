import Eight.PolarTriple

namespace Eight.Stationary
noncomputable section
open Finset Polar
variable {X : Stationary} {a b x y z s u v : Site}

theorem TripleCut.impossible (t : X.TripleCut a b x y z s u v)
    (ph : X.Phases) (test : X.ClusterTest) : False := by
  obtain ⟨w,h⟩ := ph a b
  have xx := ray_unit h x
  have yy := ray_unit h y
  have ss := ray_unit h s
  have zz := ray_unit h z
  rw [t.ax,t.bx,one_mul] at xx
  rw [t.ay,t.by',one_mul] at yy
  rw [t.as',t.bs,one_mul] at ss
  rw [t.az,one_mul] at zz
  have p := X.pos_d t.ab
  have lo := X.floor a b t.ab
  have xy : 2 * ip (w x) (w y) ≤ 2-X.d a b := by
    rw [ray_at h t.ax t.bx,t.ay,t.by']
    linarith only [mul_le_mul_of_nonneg_left (X.floor _ _ t.xy) p.le]
  have xs := ray_strict h t.ab t.ax t.bx t.as' t.bs t.xs
  have ys := ray_strict h t.ab t.ay t.by' t.as' t.bs t.ys
  have p3 := Polar.three _ _ _ xx yy ss xy xs ys
  have zx : 2 * ip (w z) (w x) = 1+X.d b z-X.d a b := by
    rw [comm,ray_at h t.ax t.bx,t.az,X.ds x z,t.zx,mul_one]
  have zy : 2 * ip (w z) (w y) = 1+X.d b z-X.d a b := by
    rw [comm,ray_at h t.ay t.by',t.az,X.ds y z,t.zy,mul_one]
  have zs : 2 * ip (w z) (w s) < 1+X.d b z-X.d a b := by
    rw [comm,ray_at h t.as' t.bs,t.az,X.ds s z]
    linarith only [mul_lt_mul_of_pos_left t.zs p]
  have neg := shadow _ _ _ _ xx yy ss (by linarith only [lo,xy])
    (by linarith only [lo,xs]) (by linarith only [lo,ys])
    (by linarith only [zz,X.floor _ _ t.bz]) (by linarith only [zx,zy])
    (by linarith only [zx,zs]) (by linarith only [zx,zz,p3,X.floor _ _ t.bz])
  have left : (∑ i ∈ ({x,y,z} : Finset Site), X.ray a b s i) < 0 := by
    rw [sum_insert (by simp [t.xy,(X.distinct t.zx).symm] : x ∉ ({y,z} : Finset Site)),
        sum_pair (X.distinct t.zy).symm,X.ray_comm a b s x,X.ray_comm a b s y,X.ray_comm a b s z,
        ← h,← h,← h]
    linarith only [neg]
  apply t.cut.incompatible t.ab test s left _ (X.triple_mass h _ _ left)
  rw [t.tail,(X.ray_zero _ _ _).1,(X.ray_zero _ _ _).2,← h,← h,← h,ss,
    ray_at h t.as' t.bs,t.su]
  rcases t.other with sv|⟨av,bv⟩
  · rw [ray_at h t.as' t.bs,sv]
    linarith only [p3,X.floor _ _ t.au,X.floor _ _ t.bu,X.floor _ _ t.av,X.floor _ _ t.bv]
  · have vv := ray_unit h v
    rw [av,bv,one_mul] at vv
    have xv := ray_strict h t.ab t.ax t.bx av bv t.xv
    have yv := ray_strict h t.ab t.ay t.by' av bv t.yv
    have sv : 2 * ip (w s) (w v) ≤ 2-X.d a b := by
      rw [ray_at h t.as' t.bs,av,bv]
      linarith only [mul_le_mul_of_nonneg_left (X.floor _ _ t.sv) p.le]
    have p2 : X.d a b < 2 := by
      by_contra! bad
      exact Polar.four _ _ _ _ xx yy (by linarith only [bad,xy]) (by linarith only [bad,sv])
        (by linarith only [bad,xs]) (by linarith only [bad,ys]) (by linarith only [bad,xv])
        (by linarith only [bad,yv])
    have d : 0 ≤ ip (w s) (w s) + ip (w v) (w v) + 2 * ip (w s) (w v) := by
      convert positive (w s+w v) using 1
      simp only [ip,Complex.add_re,Complex.add_im]
      ring
    linarith only [p2,d,ss,vv,X.floor _ _ t.au,X.floor _ _ t.bu]

end
end Eight.Stationary
