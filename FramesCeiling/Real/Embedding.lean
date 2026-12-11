module
public import FramesCeiling.Objective

/-! Embedding a real frame into complex coordinates preserves its row Gram matrix and each minor. -/
@[expose] public section
namespace RealCeilingProof
open Matrix FramesCeiling

def embed {d n} (F : Matrix (Fin d) (Fin n) ℝ) : CeilingProof.Mat d n := F.map Complex.ofRealHom

theorem embed_gram {d n} (F : Matrix (Fin d) (Fin n) ℝ) :
    embed F * (embed F)ᴴ = embed (F * Fᴴ) := by
  ext i j
  change (∑ k, (F i k : ℂ) * star (F j k : ℂ)) = ↑(∑ k, F i k * star (F j k))
  simp

theorem embed_parseval {d n} {F : Matrix (Fin d) (Fin n) ℝ} (h : F * Fᴴ = 1) :
    embed F * (embed F)ᴴ = 1 := by
  rw [embed_gram, h]
  ext i j
  simp [embed, Matrix.one_apply, apply_ite]

theorem embed_minor {d n} (F : Matrix (Fin d) (Fin n) ℝ) (c : Fin d → Fin n) :
    ‖((embed F).submatrix id c).det‖^2 = ‖(F.submatrix id c).det‖^2 := by
  change ‖(Complex.ofRealHom.mapMatrix (F.submatrix id c)).det‖^2 = _
  rw [← RingHom.map_det]
  simp

theorem embed_min {d n} (F : Matrix (Fin d) (Fin n) ℝ) (hd : d ≤ n) :
    minDet (embed F) hd = minDet F hd := by
  apply le_antisymm
  · apply CeilingProof.le_min
    intro c
    rw [← embed_minor F c]
    exact CeilingProof.min_le _ _ c
  · apply CeilingProof.le_min
    intro c
    rw [embed_minor]
    exact CeilingProof.min_le _ _ c

theorem embed_floor {d n t} (h : FeasibleFloor ℝ d n t) : FeasibleFloor ℂ d n t := by
  obtain ⟨F,hF,ht⟩ := h
  exact ⟨embed F,embed_parseval hF,fun c => (ht c).trans_eq (embed_minor F c).symm⟩

theorem bddAbove : Signatures.floors_bddAbove ℝ := by
  intro d n hd
  exact ⟨1,fun _ h => CeilingProof.floor_le_one hd (embed_floor h)⟩

theorem real_of_complex (h : ComplexCeiling) : RealCeiling := by
  intro d n hd he hn F hF
  simpa only [embed_min] using h d n hd he hn (embed F) (embed_parseval hF)

end RealCeilingProof
