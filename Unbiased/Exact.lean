import Unbiased.Spectrum
import Unbiased.Two
import Unbiased.Three
import Unbiased.Four
import Five.Minimum

namespace Unbiased
open Matrix
private def twoIndex {d : ℕ} (i j : Fin d) (h : i≠j) : Fin 2 ↪ Fin d :=
  ⟨![i,j],by intro a b e; fin_cases a <;> fin_cases b <;> first | rfl | exact (h e).elim | exact (h e.symm).elim⟩

theorem exact_two (H : Matrix (Fin 2) (Fin 2) ℂ) (hu : H*Hᴴ=1) (hf : ∀ i j,Complex.normSq (H i j)=1/2) :
    IsLeast (fullValues H) (1/8) := by
  obtain ⟨floor,hit⟩ := dimension_two H hu hf
  let s : Fin 2 ↪ Column := ⟨![Sum.inl 0,Sum.inr 0],by decide +kernel⟩
  refine ⟨⟨s,hit.symm⟩,?_⟩
  rintro _ ⟨v,rfl⟩
  have h : (![v 0,v 1] : Fin 2 → Column)=v := by funext i;fin_cases i <;> rfl
  simpa only [squaredPair,h] using floor (v 0) (v 1) (v.injective.ne (by decide))

theorem exact_three (H : Matrix (Fin 3) (Fin 3) ℂ) (hu : H*Hᴴ=1) (hf : ∀ i j,Complex.normSq (H i j)=1/3) :
    IsLeast (fullValues H) (1/24) := by
  obtain ⟨hd,_,h2⟩ := dimension_three H hu hf
  rw [paired_spectrum]
  constructor
  · let f : Fin 1 ↪ Fin 3 := Fin.castLEEmb (by decide)
    exact ⟨1,f,f,by rw [Matrix.det_unique];change 1/24=(1/2:ℝ)^3*Complex.normSq (H (f 0) (f 0));rw [hf]; norm_num⟩
  · rintro _ ⟨k,r,c,rfl⟩
    have hk : k≤3 := by simpa using Fintype.card_le_of_injective r r.injective
    interval_cases k
    · norm_num [Matrix.det_isEmpty]
    · rw [Matrix.det_unique];change _≤(1/2:ℝ)^3*Complex.normSq (H (r 0) (c 0));rw [hf];norm_num
    · have cover : ∀ f : Fin 2 → Fin 3, Function.Injective f → ∃ a : Fin 3, ∃ s : Fin 2 → Fin 2,
          Function.Bijective s ∧ ∀ i, f i=a.succAbove (s i) := by decide +kernel
      obtain ⟨a,p,hp,ep⟩ := cover r r.injective
      obtain ⟨b,q,hq,eq⟩ := cover c c.injective
      let e := Equiv.ofBijective p hp
      let g := Equiv.ofBijective q hq
      have he : H.submatrix r c=(H.submatrix a.succAbove b.succAbove).submatrix e g := by
        ext i j;change H (r i) (c j)=H (a.succAbove (p i)) (b.succAbove (q j));rw [ep,eq]
      rw [he,reindex_volume,h2];norm_num
    · let p := Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
      let q := Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
      change 1/24≤(1/2:ℝ)^3*Complex.normSq (H.submatrix p q).det
      rw [reindex_volume,hd];norm_num

theorem exact_four (H : Matrix I4 I4 ℂ) (hu : H*Hᴴ=1) (hf : ∀ i j, Complex.normSq (H i j)=1/4) :
    IsLeast (fullValues H) 0 := by
  let K (i j : I4) : Circle := ⟨2*H i j,mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq,map_mul,hf];norm_num)⟩
  have orth (i k : I4) (h : i≠k) : ∑ j,(K i j:ℂ)*star (K k j:ℂ)=0 := by
    have e := congrFun (congrFun hu i) k
    rw [mul_apply,one_apply_ne h] at e
    calc _ = ∑ j,4*(H i j*star (H k j)) := by
                apply Finset.sum_congr rfl; intro j _;change (2*H i j)*star (2*H k j)=_;simp;ring
         _ = 0 := by rw [← Finset.mul_sum]; simpa [conjTranspose_apply] using congrArg (fun x : ℂ => 4*x) e
  obtain ⟨i,k,a,b,hi,hb,e⟩ := dimension_four K orth
  constructor
  · rw [paired_spectrum]
    refine ⟨2,twoIndex i k hi,twoIndex a b hb,?_⟩
    rw [det_fin_two]
    change 0=(1/2:ℝ)^4*Complex.normSq (H i a*H k b-H i b*H k a)
    have he : H i a*H k b-H i b*H k a=0 := by
      change (2*H i a)*(2*H k b)=(2*H i b)*(2*H k a) at e;linear_combination e/4
    rw [he,map_zero,mul_zero]
  · rintro _ ⟨_,rfl⟩;exact Complex.normSq_nonneg _

theorem exact_five (H : Matrix (Fin 5) (Fin 5) ℂ) (hu : H*Hᴴ=1) (hf : ∀ i j, Complex.normSq (H i j)=1/5) :
    IsLeast (fullValues H) ((5-Real.sqrt 5)/1600) := by
  let s : ℂ := (Real.sqrt 5:ℂ)
  have sn : Complex.normSq s=5 := by rw [Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)]
  have su : s*star s=5 := by rw [Complex.star_def,Complex.mul_conj,sn];norm_num
  have s0 : s≠0 := by intro h; rw [h,map_zero] at sn;norm_num at sn
  let K (i j : Fin 5) : Circle := ⟨s*H i j,mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp; rw [← Complex.normSq_eq_norm_sq,map_mul,sn,hf];norm_num)⟩
  have orth : Five.Orthogonal K := by
    intro j k
    have hu' : Hᴴ*H=1 := mul_eq_one_comm.mp hu
    have e := congrFun (congrFun hu' k) j
    rw [mul_apply,one_apply] at e
    calc ∑ i, (K i j:ℂ)*star (K i k:ℂ)=∑ i, 5*(star (H i k)*H i j) := by
           apply Finset.sum_congr rfl;intro i _;change (s*H i j)*star (s*H i k)=_
           rw [star_mul];linear_combination (H i j*star (H i k))*su
         _ = _ := by
           rw [← Finset.mul_sum]
           simp only [conjTranspose_apply] at e
           rw [e]
           by_cases h : j=k
           · simp [h]
           · simp [h,Ne.symm h]
  have eq : FiveCensus.unitaryForm K=H := by
    ext i j;change s⁻¹*(s*H i j)=_;rw [inv_mul_cancel_left₀ s0]
  rw [paired_spectrum,← eq]
  exact FiveCensus.exact_unbiased_five K orth
end Unbiased
