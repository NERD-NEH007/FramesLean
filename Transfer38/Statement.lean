import FramesCeiling.Statement
import SharpMoment38.Statement

/-! Pinned statements for the (d, n) transfer of the 3 × 8 results, (3,8) and (5,8) first.

Source of the transfer: "A shared row and a sharper determinant bound" (Hendren, doi 10.5281/zenodo.25221427),
Section "Higher dimensions": deletion, whitening and complementation carry a bound on ρ_C(3,8) to ρ_C(d,n) for
n ≥ 9, 3 ≤ d ≤ n - 3, and to (d,n) = (5,8) ("Complementary minors interchange rank and corank"). The same
complementation carries the Sharp Moment theorem (SharpMoment38, imported unchanged) from three rows to five rows.

* `qd Φ S = |det Φ_S|²` for a set S of d columns of a d × n matrix (zero if |S| ≠ d); for d = 3 this is
  `SharpMoment38.qT`. `momentd Φ = ∑_{|S| = d} q_S²`.
* `Complementary G F` (G with e rows, F with d rows, d + e = n columns): every e-set T of columns has
  q_T(G) = q_{Tᶜ}(F). (The rows of G complete the rows of F to a unitary matrix; this is the Naimark complement.)
* `M`, `rho`, `minDet` are those of the pinned `FramesCeiling/Statement.lean`: M ℂ d n is the supremum of the
  feasible floors (the largest min_T q_T over d × n Parseval frames) and rho ℂ d n = C(n,d) · M ℂ d n.

Note on the input: ρ_C(3,8) < 20/29 is Theorem A of the shared-row paper, which is computer-assisted and not
formalized. It enters only as the hypothesis of `TheoremB_of_A`. The Sharp Moment bound Σ q_T² ≥ 1/48 does not by
itself bound ρ_C(3,8) (it is a lower bound on a second moment, not an upper bound on the least reading). -/
namespace Transfer38
open Matrix Finset FramesCeiling

/-- The reading `q_S = |det Φ_S|²` of a set `S` of `d` columns (zero if `|S| ≠ d`). -/
noncomputable def qd {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℂ) (S : Finset (Fin n)) : ℝ :=
  if h : S.card = d then Complex.normSq (Φ.submatrix id (S.orderEmbOfFin h)).det else 0

/-- The second moment `∑_{|S| = d} q_S²`. -/
noncomputable def momentd {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℂ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, qd Φ S ^ 2

/-- `G` is complementary to `F`: the readings of `G` on `T` are those of `F` on the complement of `T`. -/
def Complementary {d e n : ℕ} (G : Matrix (Fin e) (Fin n) ℂ) (F : Matrix (Fin d) (Fin n) ℂ) : Prop :=
  ∀ T : Finset (Fin n), T.card = e → qd G T = qd F Tᶜ

/-- Every 5 × 8 Parseval frame has a complementary 3 × 8 Parseval frame. -/
def complement_five_three : Prop :=
  ∀ F : Matrix (Fin 5) (Fin 8) ℂ, F * Fᴴ = 1 →
    ∃ G : Matrix (Fin 3) (Fin 8) ℂ, G * Gᴴ = 1 ∧ Complementary G F

/-- Every 3 × 8 Parseval frame has a complementary 5 × 8 Parseval frame. -/
def complement_three_five : Prop :=
  ∀ F : Matrix (Fin 3) (Fin 8) ℂ, F * Fᴴ = 1 →
    ∃ G : Matrix (Fin 5) (Fin 8) ℂ, G * Gᴴ = 1 ∧ Complementary G F

/-- The Sharp Moment lower bound for five rows: every complex 5 × 8 Parseval frame has Σ_{|S|=5} q_S² ≥ 1/48. -/
def moment58_lower : Prop :=
  ∀ Φ : Matrix (Fin 5) (Fin 8) ℂ, Φ * Φᴴ = 1 → (1 : ℝ) / 48 ≤ momentd Φ

/-- The minimum is 1/48 for five rows. -/
def moment58_min : Prop :=
  IsLeast {m : ℝ | ∃ Φ : Matrix (Fin 5) (Fin 8) ℂ, Φ * Φᴴ = 1 ∧ momentd Φ = m} (1 / 48)

/-- Equality for five rows: a 5 × 8 Parseval frame attains 1/48 exactly when a (equivalently, every)
complementary 3 × 8 Parseval frame is a whitened SIC deletion. -/
def moment58_equality : Prop :=
  ∀ (Φ : Matrix (Fin 5) (Fin 8) ℂ) (G : Matrix (Fin 3) (Fin 8) ℂ), Φ * Φᴴ = 1 → G * Gᴴ = 1 →
    Complementary G Φ → (momentd Φ = 1 / 48 ↔ SharpMoment38.IsWhitenedSICDeletion G)

/-- Complementation in general: M ℂ d n = M ℂ (n - d) n for d ≤ n. -/
def M_compl : Prop := ∀ d n : ℕ, d ≤ n → M ℂ d n = M ℂ (n - d) n

/-- (3,8) and (5,8): M_C(5,8) = M_C(3,8) and ρ_C(5,8) = ρ_C(3,8). -/
def five_eight : Prop := M ℂ 5 8 = M ℂ 3 8 ∧ rho ℂ 5 8 = rho ℂ 3 8

/-- The (d, n) transfer: ρ_C(d,n) ≤ ρ_C(3,8) for n ≥ 9 and 3 ≤ d ≤ n - 3, and for (d,n) = (5,8). -/
def rho_transfer : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 3 ≤ n - d → (9 ≤ n ∨ (n = 8 ∧ (d = 3 ∨ d = 5))) → rho ℂ d n ≤ rho ℂ 3 8

/-- The same transfer for a pointwise threshold: if every 3 × 8 Parseval frame has C(8,3) · min_T q_T ≤ c, then
every d × n Parseval frame in the range has C(n,d) · min_T q_T ≤ c. -/
def pointwise_transfer : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (∀ F : Matrix (Fin 3) (Fin 8) ℂ, F * Fᴴ = 1 → ((8 : ℕ).choose 3 : ℝ) * minDet F (by norm_num) ≤ c) →
    ∀ d n : ℕ, 3 ≤ d → ∀ h : 3 ≤ n - d, (9 ≤ n ∨ (n = 8 ∧ (d = 3 ∨ d = 5))) →
      ∀ F : Matrix (Fin d) (Fin n) ℂ, F * Fᴴ = 1 → (n.choose d : ℝ) * minDet F (by omega) ≤ c

/-- Theorem B of the shared-row paper from its Theorem A: if ρ_C(3,8) < 20/29 then ρ_C(d,n) < 20/29 for n ≥ 9 and
3 ≤ d ≤ n - 3, and for (d,n) = (5,8). (Theorem A itself is computer-assisted and is only a hypothesis here.) -/
def TheoremB_of_A : Prop :=
  rho ℂ 3 8 < 20 / 29 →
    ∀ d n : ℕ, 3 ≤ d → 3 ≤ n - d → (9 ≤ n ∨ (n = 8 ∧ (d = 3 ∨ d = 5))) → rho ℂ d n < 20 / 29

end Transfer38
