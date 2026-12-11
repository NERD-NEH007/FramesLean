module
public import FramesCeiling.Objective

/-! The rank-lowering link step through deletion on the complementary row space. -/
public section
namespace CeilingProof

theorem link_transfer {d n : ℕ} (hd : d ≤ n)
    (dual : ∀ a b : ℕ, a ≤ b → AtRank (b-a) b → AtRank a b)
    (erase : ∀ a b : ℕ, a ≤ b → AtRank a b → AtRank a (b+1))
    (h : AtRank d n) : AtRank (d+1) (n+1) := by
  apply dual _ _ (by omega)
  rw [Nat.succ_sub_succ]
  apply erase _ _ (by omega)
  apply dual _ _ (by omega)
  rwa [Nat.sub_sub_self hd]

end CeilingProof
