import Five.Exponents

namespace Five
open Finset

theorem dephased_classification (H : HMatrix) (hc : Orthogonal H) (hd : Dephased H)
    {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    ∃ σ τ : P, ∀ i j, (H i j : ℂ)=z^((σ i)*(τ j)).val := by
  classical
  have roots (i j) : ∃ n : Index, z^n.val=(H i j : ℂ) := by
    have h : (H i j : ℂ)^5=1 := by rw [← Circle.coe_pow,fifth_roots H hc hd];rfl
    obtain ⟨n,hn,he⟩ := hz.eq_pow_of_pow_eq_one h
    exact ⟨⟨n,hn⟩,he⟩
  choose e he using roots
  have e0 (i j : Index) (h : H i j=1) : e i j=0 := by
    apply Fin.ext
    apply hz.pow_inj (e i j).isLt (by decide : 0<5)
    rw [he,h,pow_zero,Circle.coe_one]
  have diff (j k : Index) (hjk : j≠k) : Function.Bijective (fun i => e i j-e i k) := by
    apply vanishing_five hz
    rw [← if_neg hjk (t:=5) (e:=0),← hc]
    apply Finset.sum_congr rfl
    intro i _
    have mod5 : ∀ a b : Index, Nat.ModEq 5 ((a-b).val+b.val) a.val := by decide +kernel
    have hpow : z^(e i j-e i k).val*z^(e i k).val=z^(e i j).val := by
      rw [← pow_add,← pow_mod_orderOf z ((e i j-e i k).val+(e i k).val),← hz.eq_orderOf,
        (mod5 _ _ : ((e i j-e i k).val+(e i k).val)%5=(e i j).val%5),Nat.mod_eq_of_lt (e i j).isLt]
    rw [he,he] at hpow
    have t : (H i k : ℂ)*star (H i k : ℂ)=1 := by simp [Complex.mul_conj,Circle.normSq_coe]
    linear_combination (star (H i k : ℂ))*hpow - z^(e i j-e i k).val*t
  have each (j : Index) (hj : j≠0) : Function.Bijective (fun i => e i j) := by
    simpa only [fun i => e0 i 0 (hd.2 i),sub_zero] using diff j 0 hj
  let σ := Equiv.ofBijective _ (each 1 (by decide))
  have s0 : σ 0=0 := e0 0 1 (hd.1 1)
  let t := fun j => e (σ.symm 1) j
  have lin (j i : Index) : e i j=t j*σ i := by
    by_cases hj : j=0
    · subst j; simp [t,e0 _ 0 (hd.2 _)]
    by_cases h1 : j=1
    · subst j; change σ i=σ (σ.symm 1)*σ i; simp
    let f := fun x => e (σ.symm x) j
    have f0 : f 0=0 := by simp [f,show σ.symm 0=0 from σ.symm_apply_eq.mpr s0.symm,e0 0 j (hd.1 j)]
    have f1 : Function.Injective f := (each j hj).injective.comp σ.symm.injective
    have f2 : Function.Injective (fun x => f x-x) := by
      have h := (diff j 1 h1).injective.comp σ.symm.injective
      have e1 (x) : e (σ.symm x) 1=x := σ.apply_symm_apply x
      simpa only [Function.comp_def,f,e1] using h
    simpa only [f,t,σ.symm_apply_apply] using orthomorphisms f f0 f1 f2 (σ i)
  have ht : Function.Injective t := by
    intro j k eq
    by_contra hjk
    have h := (diff j k hjk).injective
    have eq0 (i) : e i j-e i k=0 := by rw [lin j,lin k,eq,sub_self]
    exact (by decide : (0:Index)≠1) (h ((eq0 0).trans (eq0 1).symm))
  refine ⟨σ,Equiv.ofBijective t (Finite.injective_iff_bijective.mp ht),fun i j => ?_⟩
  rw [← he,lin]
  simp [mul_comm]

/-- All order-five complex Hadamard matrices are monomially equivalent to Fourier. -/
theorem classification (H : HMatrix) (hc : Orthogonal H) {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    ∃ (u v : Index → Circle) (σ τ : P), ∀ i j,
      (H i j : ℂ)=(u i : ℂ)*(v j : ℂ)*z^((σ i)*(τ j)).val := by
  let u := fun i => H i 0
  let v := fun j => H 0 j/(H 0 0)
  let K : HMatrix := fun i j => H i j/(u i*v j)
  have hd : Dephased K := by
    constructor <;> intro x <;> simp [K,u,v]
  have hk : Orthogonal K := by
    intro j k
    calc ∑ i, (K i j : ℂ)*star (K i k : ℂ) =
        ∑ i,(((v j/v k)⁻¹ : Circle):ℂ)*((H i j : ℂ)*star (H i k : ℂ)) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [← Circle.coe_inv_eq_conj,Complex.star_def, ← Circle.coe_mul]
          apply congrArg (fun x : Circle => (x:ℂ))
          dsimp [K]; simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
          rw [mul_left_comm (u i) (v k),mul_inv_cancel_left]
      _ = _ := by rw [← Finset.mul_sum,hc]; by_cases h : j=k <;> simp [h]
  obtain ⟨σ,τ,he⟩ := dephased_classification K hk hd hz
  refine ⟨u,v,σ,τ,fun i j => ?_⟩
  rw [← he,← Circle.coe_mul,← Circle.coe_mul]
  exact congrArg (fun x : Circle => (x:ℂ)) (by dsimp [K]; simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc])
end Five
