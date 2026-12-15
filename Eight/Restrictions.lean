import Eight.HeightSign

/-! Local restrictions on a stationary contact graph. -/
namespace Eight.Stationary
noncomputable section
open Finset
variable {X : Stationary}

theorem flip (X : Stationary) (i j k l : Site) :
    X.ht i j k l = -X.ht i j l k := by
  unfold ht heightAt vol
  rw [expand4,expand4]
  simp [gram4]
  ring

theorem RowBounds.at_most_two (h : X.RowBounds) {i j k l m : Site}
    (ij : X.d i j = 1) (ik : X.d i k = 1) (jk : X.d j k = 1)
    (il : X.d i l = 1) (jl : X.d j l = 1) (im : X.d i m = 1) (jm : X.d j m = 1)
    (kl : k ≠ l) (km : k ≠ m) (lm : l ≠ m) : False := by
  have ki := (X.distinct ik).symm
  have kj := (X.distinct jk).symm
  have li := (X.distinct il).symm
  have lj := (X.distinct jl).symm
  have mi := (X.distinct im).symm
  have mj := (X.distinct jm).symm
  have a := h.same ij ik jk li lj kl.symm mi mj km.symm
  have b := h.same ij il jl ki kj kl mi mj lm.symm
  have c := h.same ij im jm ki kj km li lj lm
  rw [X.flip i j l k] at b
  rw [X.flip i j m k,X.flip i j m l] at c
  linarith only [mul_pos (mul_pos a b) c,
    sq_nonneg (X.ht i j k l * X.ht i j k m * X.ht i j l m)]

private theorem extra_eq {i j k l x : Site}
    (ij : X.d i j = 1) (ik : X.d i k = 1) (jk : X.d j k = 1)
    (il : X.d i l = 1) (jl : X.d j l = 1) (kl : X.d k l = 1) :
    X.ht i j k l * X.ht i j k x = X.d x i+X.d x j+X.d x k-2*X.d x l := by
  rw [mixed_triangle ij ik jk,X.ds l i,X.ds l j,X.ds l k,X.ds l x,il,jl,kl]
  ring

theorem RowBounds.no_clique (h : X.RowBounds) {i j k l : Site}
    (ij : X.d i j = 1) (ik : X.d i k = 1) (jk : X.d j k = 1)
    (il : X.d i l = 1) (jl : X.d j l = 1) (kl : X.d k l = 1) : False := by
  have hc : ({i,j,k,l} : Finset Site).card = 4 :=
    card_eq_four.mpr ⟨i,j,k,l,X.distinct ij,X.distinct ik,X.distinct il,
      X.distinct jk,X.distinct jl,X.distinct kl,rfl⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ({i,j,k,l} : Finset Site)ᶜ.card by
    rw [card_compl,hc]; decide)
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hx
  obtain ⟨xi,xj,xk,xl⟩ := hx
  have ne := (X.distinct il).symm
  have nf := (X.distinct jl).symm
  have ng := (X.distinct kl).symm
  have a := h.same ij ik jk ne nf ng xi xj xk
  have b := h.same ij il jl (X.distinct ik).symm (X.distinct jk).symm ng.symm xi xj xl
  have c := h.same ik il kl (X.distinct ij).symm (X.distinct jk) nf.symm xi xk xl
  have d := h.same jk jl kl (X.distinct ij) (X.distinct ik) ne.symm xj xk xl
  rw [extra_eq ij ik jk il jl kl] at a
  rw [extra_eq ij il jl ik jk ((X.ds _ _).trans kl)] at b
  rw [extra_eq ik il kl ij ((X.ds _ _).trans jk) ((X.ds _ _).trans jl)] at c
  rw [extra_eq jk jl kl ((X.ds _ _).trans ij) ((X.ds _ _).trans ik) ((X.ds _ _).trans il)] at d
  have sq := congrArg (fun t : ℝ => t^2) (extra_eq (x := x) ij ik jk il jl kl)
  rw [mul_pow,pow_two,pow_two (X.ht i j k x),extra_eq ij ik jk il jl kl,
    X.ds l i,X.ds l j,X.ds l k,il,jl,kl,X.diag,mixed_triangle ij ik jk,X.diag] at sq
  have pos (u) (hn : x ≠ u) : 0 < X.d x u := by linarith [X.floor _ _ hn]
  linarith only [sq,mul_pos (pos l xl) a,mul_pos (pos k xk) b,
    mul_pos (pos j xj) c,mul_pos (pos i xi) d]

theorem RowBounds.third (h : X.RowBounds) {i j k : Site} (ij : X.d i j = 1)
    (ik : X.d i k = 1) (jk : X.d j k = 1) :
    ∃ v, v ≠ j ∧ v ≠ k ∧ 0 < X.a i v := by
  by_contra! hn
  have eq (v) (hj : v ≠ j) (hk : v ≠ k) : X.a i v = 0 := le_antisymm (hn v hj hk) (X.nn i v)
  have ne := X.distinct jk
  have sum (f : Site → ℝ) : ∑ v, X.a i v*f v = X.a i j*f j + X.a i k*f k := by
    rw [← sum_pair (f := fun v => X.a i v*f v) ne]
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv
    simp at hv
    rw [eq _ hv.1 hv.2,zero_mul]
  have t := sum (fun _ => 1)
  simp only [mul_one,X.load] at t
  have u := X.equilibrium i j
  have v := X.equilibrium i k
  rw [sum,X.diag,ij,X.ds k j,jk] at u
  rw [sum,X.diag,ik,jk] at v
  have low := h.high ij ik jk
  rw [total_height ij ik jk] at low
  have r : 0 < X.r i := by linarith [X.row_min i]
  have e : X.r i * (X.a i j-X.a i k-X.r k+X.r j) = 0 := by linarith only [u,v]
  have b := (mul_eq_zero.mp e).resolve_left r.ne'
  have c : 2 * X.a i j = X.r i+X.r k-X.r j := by linarith only [t,b]
  have d : 2 * X.a i k = X.r i+X.r j-X.r k := by linarith only [t,b]
  linarith only [low,u,congrArg (fun q => q*X.r j) c,congrArg (fun q => q*X.r k) d,
    congrArg (fun q => q*X.r i) d]

end
end Eight.Stationary
