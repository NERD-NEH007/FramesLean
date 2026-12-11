import Unbiased.Minor
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Card

namespace Unbiased
open Matrix
noncomputable def fullValues {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Set ℝ :=
  {x | ∃ s : Fin d ↪ Fin d ⊕ Fin d, x=Complex.normSq ((pair H).submatrix id s).det}

def smallValues {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Set ℝ :=
  {x | ∃ (k : ℕ) (r c : Fin k ↪ Fin d), x=(1/2:ℝ)^d*Complex.normSq (H.submatrix r c).det}

theorem reindex_volume {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (p q : β ≃ α) : Complex.normSq (A.submatrix p q).det=Complex.normSq A.det := by
  let σ := p.symm.trans q
  have he : A.submatrix p q=(A.submatrix id σ).submatrix p p := by ext i j; simp [σ]
  rw [he,det_submatrix_equiv_self,Matrix.det_permute',map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

private theorem joined_inj {ι κ M : Type*} (l : ι ↪ M) (r : κ ↪ M) :
    Function.Injective (Sum.elim (fun i => Sum.inl (l i)) (fun i => Sum.inr (r i)) : ι ⊕ κ → M ⊕ M) := by
  intro a b h; cases a <;> cases b <;> simp_all [l.injective.eq_iff,r.injective.eq_iff]

theorem paired_spectrum {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : fullValues H=smallValues H := by
  classical
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    let L := fun i : Fin d => Sum.inl i ∈ Set.range s
    let R := fun i : Fin d => Sum.inr i ∈ Set.range s
    let l : Subtype L ↪ Fin d := Function.Embedding.subtype L
    let r : Subtype R ↪ Fin d := Function.Embedding.subtype R
    let q := Sum.elim (fun i => Sum.inl (l i)) (fun j => Sum.inr (r j))
    have hq (t) : q t ∈ Set.range s := by cases t with | inl i => exact i.property | inr j => exact j.property
    choose θ hθ using hq
    have hi : Function.Injective θ := by
      intro a b h; apply joined_inj l r
      exact (hθ a).symm.trans ((congrArg s h).trans (hθ b))
    have onto : Function.Surjective θ := by
      intro i
      rcases he : s i with a|b
      · refine ⟨.inl ⟨a,i,he⟩,s.injective ((hθ _).trans he.symm)⟩
      · refine ⟨.inr ⟨b,i,he⟩,s.injective ((hθ _).trans he.symm)⟩
    let e := Equiv.ofBijective θ ⟨hi,onto⟩
    have hc1 := Fintype.card_congr e
    have hc2 := Fintype.card_congr (Equiv.sumCompl L)
    simp only [Fintype.card_sum] at hc1 hc2
    let τ : Subtype R ≃ {i // ¬L i} := Fintype.equivOfCardEq (Nat.add_left_cancel (hc1.trans hc2.symm))
    let p := (Equiv.sumCongr (Equiv.refl (Subtype L)) τ).trans (Equiv.sumCompl L)
    let f := (Fintype.equivFin (Subtype R)).symm
    let rr : Fin (Fintype.card (Subtype R)) ↪ Fin d := f.toEmbedding.trans (τ.toEmbedding.trans (Function.Embedding.subtype _))
    let cc := f.toEmbedding.trans r
    refine ⟨_,rr,cc,?_⟩
    have e1 := reindex_volume ((pair H).submatrix id s) p e
    have he : (((pair H).submatrix id s).submatrix p e)=(pair H).submatrix p q := by
      ext i j; exact congrArg ((pair H) (p i)) (hθ j)
    rw [he] at e1
    rw [← e1]
    have hval := paired_minor H p r
    change Complex.normSq ((pair H).submatrix p q).det=_ at hval
    rw [hval]
    congr 1
    exact (reindex_volume (H.submatrix (fun j => p (Sum.inr j)) r) f f).symm
  · rintro ⟨k,r,c,rfl⟩
    let R := Set.range r
    let z : Fin k ≃ ↥R := Equiv.ofInjective r r.injective
    let p := ((Equiv.sumCongr (Equiv.refl {i // i∉R}) z).trans (Equiv.sumComm _ _)).trans (Equiv.sumCompl (·∈R))
    let l : {i // i∉R} ↪ Fin d := Function.Embedding.subtype _
    let q : {i // i∉R} ⊕ Fin k ↪ Fin d ⊕ Fin d := ⟨_,joined_inj l c⟩
    let s := p.symm.toEmbedding.trans q
    refine ⟨s,?_⟩
    have e1 := reindex_volume ((pair H).submatrix id s) p p
    have he : (((pair H).submatrix id s).submatrix p p)=(pair H).submatrix p q := by
      ext i j; change (pair H) (p i) (q (p.symm (p j)))=_;rw [p.symm_apply_apply];rfl
    rw [← e1,he]
    exact (paired_minor H p c).symm
end Unbiased
