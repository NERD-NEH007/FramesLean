import Eight.Volume

/-! Determinants of the sum and difference blocks for four opposite pairs. -/
namespace Eight
noncomputable section

theorem B_sum (p q r s : V) :
    B (p+q) (r+s) = (D p r+D p s+D q r+D q s)/2 := by
  simp only [B,D,Pi.add_apply]; ring

theorem B_diff (p q r s : V) :
    B (p-q) (r-s) = (D p r-D p s-D q r+D q s)/2 := by
  simp only [B,D,Pi.sub_apply]; ring

theorem B_both (p q r s : V) :
    B (p+q) (r-s) = (D p r-D p s+D q r-D q s)/2 := by
  simp only [B,D,Pi.add_apply,Pi.sub_apply]; ring

theorem project {P Q R S : V} {u v w a b : ℝ}
    (hu : 0 < u) (hw : 0 < w)
    (pp : B P P = u) (qq : B Q Q = -u) (rr : B R R = -w) (ss : B S S = -v)
    (pq : B P Q = 0) (pr : B P R = 0) (ps : B P S = 0)
    (qr : B Q R = 0) (qs : B Q S = a) (rs : B R S = b) :
    a^2/u + b^2/w ≤ v := by
  have k := mixed P Q R S P Q R S
  rw [pp,qq,rr,ss,pq,pr,ps,qr,qs,rs,B_comm Q P,B_comm R P,B_comm S P,
    B_comm R Q,B_comm S Q,B_comm S R,pq,pr,ps,qr,qs,rs] at k
  unfold gram4 at k
  have e : a^2*w + b^2*u ≤ v*u*w := by
    apply (mul_le_mul_iff_right₀ hu).mp
    linarith only [k,sq_nonneg (vol P Q R S)]
  rw [div_add_div _ _ hu.ne' hw.ne', div_le_iff₀ (mul_pos hu hw)]
  linarith only [e]

theorem block_id {Q R : V} {u w : ℝ}
    (qq : B Q Q = -u) (rr : B R R = -w) (qr : B Q R = 0)
    {X Y Z W : V}
    (xq : B X Q = 0) (xr : B X R = 0)
    (yq : B Y Q = 0) (yr : B Y R = 0)
    (zq : B Z Q = 0) (zr : B Z R = 0)
    (wq : B W Q = 0) (wr : B W R = 0) :
    u*w*(B X Z*B Y W-B X W*B Y Z) = -vol X Y Q R * vol Z W Q R := by
  have k := mixed X Y Q R Z W Q R
  rw [xq,xr,yq,yr,qq,rr,qr,B_comm R Q,qr,B_comm Q Z,B_comm Q W,
    B_comm R Z,B_comm R W,zq,wq,zr,wr] at k
  unfold gram4 at k
  linarith only [k]

set_option maxHeartbeats 700000 in
theorem cross_id {Q R : V} {u w : ℝ}
    (hu : 0 < u) (hw : 0 < w)
    (qq : B Q Q = -u) (rr : B R R = -w) (qr : B Q R = 0)
    {X Y Z W : V}
    (xq : B X Q = 0) (xr : B X R = 0)
    (yq : B Y Q = 0) (yr : B Y R = 0)
    (zq : B Z Q = 0) (zr : B Z R = 0)
    (wq : B W Q = 0) (wr : B W R = 0) :
    (B X Z*B Y W-B X W*B Y Z)^2 =
      (B X X*B Y Y-B X Y*B X Y)*(B Z Z*B W W-B Z W*B Z W) := by
  have a := block_id qq rr qr xq xr yq yr xq xr yq yr
  have b := block_id qq rr qr zq zr wq wr zq zr wq wr
  have c := block_id qq rr qr xq xr yq yr zq zr wq wr
  rw [B_comm Y X] at a
  rw [B_comm W Z] at b
  apply mul_left_cancel₀ (show (u*w)^2 ≠ 0 by positivity)
  rw [← mul_pow, c, pow_two (u*w), mul_mul_mul_comm (u*w) (u*w), a,b]
  ring

end
end Eight
