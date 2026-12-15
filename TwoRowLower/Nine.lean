import TwoRowLower.Statement
import TwoRow.Optima

/-! Two weighted squares and a pole: a complex 2 × 9 Parseval frame with least squared minor
L9 = 1/(4(1 + R) + 16(2 + √2/2)), R > 1 the root of (R − 1)⁴ = 2R².
Write s = √2 and K = 72 + 8R + 16s = 2/L9. Bloch form, weights 2W/K:
pole (0, 0, 1) with W = P = 4 + 4R;
lower square A_k = (r_A cos(kπ/2), r_A sin(kπ/2), z_A), W = S = 8 + R + 2s, S·z_A = 4 + 2s − 5R, S·r_A = √K;
upper square B_k at azimuths π/4 + kπ/2, height z_B, W = T = 9 + 2s, T·z_B = P − T, T·r_B = √K.
Every identity used reduces to the root relation R² = (2 + s)R − 1 alone. -/
namespace TwoRowLower
noncomputable section
open Matrix CeilingProof FramesCeiling TwoRow

/-- The root relation: R > 1 and (R − 1)⁴ = 2R² give R² = (2 + √2)R − 1. -/
theorem root_rel {R : ℝ} (h1 : 1 < R) (h : (R - 1) ^ 4 = 2 * R ^ 2) :
    R ^ 2 = (2 + Real.sqrt 2) * R - 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : ((R - 1) ^ 2) ^ 2 = (Real.sqrt 2 * R) ^ 2 := by
    rw [mul_pow, hs]; linear_combination h
  have h0 : 0 ≤ (R - 1) ^ 2 := sq_nonneg _
  have h0' : 0 ≤ Real.sqrt 2 * R := by positivity
  have := (sq_eq_sq₀ h0 h0').1 hsq
  linear_combination this

set_option maxHeartbeats 8000000 in
theorem squares {R : ℝ} (h1 : 1 < R) (h : (R - 1) ^ 4 = 2 * R ^ 2) :
    ∃ F : Mat 2 9, F * Fᴴ = 1 ∧ Floor F (1 / (4 * (1 + R) + 16 * (2 + Real.sqrt 2 / 2))) := by
  have hR := root_rel h1 h
  set s := Real.sqrt 2 with hsdef
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = 4 + 4*R := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ x : ℝ, x = 8 + R + 2*s := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = 9 + 2*s := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = 72 + 8*R + 16*s := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have hT0 : 0 < T := by rw [hT]; linarith
  have hK0 : 0 < K := by rw [hK]; linarith
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Real.sqrt K := ⟨_, rfl⟩
  have hk2 : k ^ 2 = K := by rw [hk]; exact Real.sq_sqrt hK0.le
  obtain ⟨zA, hzA⟩ : ∃ x : ℝ, x = (4 + 2*s - 5*R) / S := ⟨_, rfl⟩
  obtain ⟨zB, hzB⟩ : ∃ x : ℝ, x = (P - T) / T := ⟨_, rfl⟩
  obtain ⟨rA, hrA⟩ : ∃ x : ℝ, x = k / S := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x : ℝ, x = k * s / (2 * T) := ⟨_, rfl⟩
  have eA : S * zA = 4 + 2*s - 5*R := by rw [hzA]; field_simp
  have eB : T * zB = P - T := by rw [hzB]; field_simp
  have erA : S * rA = k := by rw [hrA]; field_simp
  have eu : 2 * T * u = k * s := by rw [hu]; field_simp
  -- the root identities (each is a constant multiple of R² − (2 + s)R + 1)
  have J3 : S^2 - (S*zA)^2 = K := by rw [eA, hS, hK]; linear_combination (-24 : ℝ) * hR
  have J4 : T^2 - (T*zB)^2 = K := by rw [eB, hP, hT, hK]; linear_combination (-16 : ℝ) * hR
  have J5 : S*T - (S*zA)*(T*zB) = K * (1 + s/2) := by
    rw [eA, eB, hP, hS, hT, hK]; linear_combination (20 : ℝ) * hR
  have J6 : P*S - P*(S*zA) = R * K := by rw [eA, hP, hS, hK]; linear_combination (16 : ℝ) * hR
  -- units
  have uA : rA^2 + 0^2 + zA^2 = 1 := by
    have : S^2 * (rA^2 + zA^2) = S^2 * 1 := by
      have e : S^2 * (rA^2 + zA^2) = (S*rA)^2 + (S*zA)^2 := by ring
      rw [e, erA, hk2]; linarith
    have := mul_left_cancel₀ (by positivity : S^2 ≠ 0) this
    linarith
  have uB : u^2 + u^2 + zB^2 = 1 := by
    have : T^2 * (2*u^2 + zB^2) = T^2 * 1 := by
      have e : T^2 * (2*u^2 + zB^2) = (2*T*u)^2/2 + (T*zB)^2 := by ring
      rw [e, eu, mul_pow, hk2, hs]; linarith
    have := mul_left_cancel₀ (by positivity : T^2 ≠ 0) this
    linarith
  have uA1 : 0^2 + rA^2 + zA^2 = 1 := by linarith
  have uA2 : (-rA)^2 + 0^2 + zA^2 = 1 := by linarith
  have uA3 : 0^2 + (-rA)^2 + zA^2 = 1 := by linarith
  have uB1 : (-u)^2 + u^2 + zB^2 = 1 := by linarith
  have uB2 : (-u)^2 + (-u)^2 + zB^2 = 1 := by linarith
  have uB3 : u^2 + (-u)^2 + zB^2 = 1 := by linarith
  let p : Fin 9 → Point :=
    ![⟨0,0,1,by norm_num⟩,
      ⟨rA,0,zA,uA⟩, ⟨0,rA,zA,uA1⟩, ⟨-rA,0,zA,uA2⟩, ⟨0,-rA,zA,uA3⟩,
      ⟨u,u,zB,uB⟩, ⟨-u,u,zB,uB1⟩, ⟨-u,-u,zB,uB2⟩, ⟨u,-u,zB,uB3⟩]
  let W : Fin 9 → ℝ := ![P,S,S,S,S,T,T,T,T]
  let w : Fin 9 → ℝ := fun i => 2 * W i / K
  have hW : ∀ i, 0 < W i := by intro i; fin_cases i <;> simp [W, hP0, hS0, hT0]
  have hw : ∀ i, 0 < w i := fun i => by have := hW i; positivity
  have bal : Balanced p w := by
    have tot : P + 4*S + 4*T = K := by rw [hP, hS, hT, hK]; ring
    have zb : P + 4*(S*zA) + 4*(T*zB) = 0 := by rw [eA, eB, hP, hT]; ring
    constructor
    · simp only [w, W, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp
      field_simp; linear_combination tot
    · simp [w, W, p, Fin.sum_univ_succ]
    · simp [w, W, p, Fin.sum_univ_succ]
    · simp [w, W, p, Fin.sum_univ_succ]
      field_simp; linear_combination 2 * zb
  -- the pair classes, as K ≤ W_i W_j (1 − dot)
  have erA2 : S^2 * rA^2 = K := by rw [← hk2, ← erA]; ring
  have eu2 : 4 * (T^2 * u^2) = 2 * K := by
    have : (2*T*u)^2 = k^2 * s^2 := by rw [eu]; ring
    rw [hk2, hs] at this; linear_combination this
  have eru : S * T * rA * u = K * s / 2 := by
    have : (S*rA) * (2*T*u) = k * (k*s) := by rw [erA, eu]
    have e2 : k * (k*s) = K * s := by rw [← hk2]; ring
    linarith
  have J4' := J4
  rw [eB] at J4'
  have cPA : K ≤ P * S * (1 - zA) := by
    have : P * S * (1 - zA) = R * K := by rw [← J6]; ring
    rw [this]; nlinarith [mul_pos (sub_pos.2 h1) hK0]
  have cPB : K ≤ P * T * (1 - zB) := by
    have e : P * T * (1 - zB) = P*T - P*(T*zB) := by ring
    rw [e, eB]; linarith [J4']
  have cAA : K ≤ S * S * (1 - zA * zA) := by linarith [J3]
  have cAAo : K ≤ S * S * (1 + rA * rA - zA * zA) := by linarith [J3, erA2]
  have cBB : K ≤ T * T * (1 - zB * zB) := by linarith [J4]
  have cBBo : K ≤ T * T * (1 + 2 * u * u - zB * zB) := by linarith [J4, eu2]
  have cABn : K ≤ S * T * (1 - rA * u - zA * zB) := by
    have : S * T * (1 - rA * u - zA * zB) = (S*T - (S*zA)*(T*zB)) - S*T*rA*u := by ring
    rw [this, J5, eru]; linarith
  have cABf : K ≤ S * T * (1 + rA * u - zA * zB) := by
    have : S * T * (1 + rA * u - zA * zB) = (S*T - (S*zA)*(T*zB)) + S*T*rA*u := by ring
    rw [this, J5, eru]; nlinarith [mul_pos hK0 hs0]
  have conv : ∀ x y d : ℝ, K ≤ x * y * (1 - d) → 2 * (2 / K) ≤ (2 * x / K) * (2 * y / K) * (1 - d) := by
    intro x y d hxy
    have hKne : K ≠ 0 := hK0.ne'
    have e : (2 * x / K) * (2 * y / K) * (1 - d) = 4 / K^2 * (x * y * (1 - d)) := by field_simp; ring
    rw [e]
    have e2 : 2 * (2 / K) = 4 / K^2 * K := by field_simp; norm_num
    rw [e2]
    exact mul_le_mul_of_nonneg_left hxy (by positivity)
  obtain ⟨F, hF, hfl, -⟩ := of_points p w hw bal (2 / K) (by
    intro i j h
    apply conv
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      (simp [dot, p, W]; linarith [cPA, cPB, cAA, cAAo, cBB, cBBo, cABn, cABf]))
  have hm : 1 / (4 * (1 + R) + 16 * (2 + s / 2)) = 2 / K := by
    rw [hK]; field_simp; ring
  exact ⟨F, hF, by rw [hm]; exact hfl⟩

/-- The root exists and is unique. -/
theorem nine_root : Statement.nine_root := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  set s := Real.sqrt 2
  have hD : 0 ≤ 2 + 4 * s := by positivity
  set t := Real.sqrt (2 + 4 * s) with ht
  have ht2 : t ^ 2 = 2 + 4 * s := Real.sq_sqrt hD
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  refine ⟨(2 + s + t) / 2, ⟨?_, ?_⟩, ?_⟩
  · have : 0 < t := Real.sqrt_pos.2 (by positivity)
    linarith
  · have hq : ((2 + s + t)/2 - 1)^2 = s * ((2 + s + t)/2) := by
      linear_combination (1/4 : ℝ) * ht2 + (-1/4 : ℝ) * hs
    calc ((2 + s + t)/2 - 1)^4 = (((2 + s + t)/2 - 1)^2)^2 := by ring
      _ = s^2 * ((2 + s + t)/2)^2 := by rw [hq]; ring
      _ = 2 * ((2 + s + t)/2)^2 := by rw [hs]
  · rintro R ⟨h1, h⟩
    have hR := root_rel h1 h
    have hR0 : ((2 + s + t)/2)^2 = (2 + s) * ((2 + s + t)/2) - 1 := by
      linear_combination (1/4 : ℝ) * ht2 + (-1/4 : ℝ) * hs
    -- both are roots of x² − (2 + s)x + 1; their product would be 1 if distinct
    by_contra hne
    have hsum : R + (2 + s + t)/2 = 2 + s := by
      have : (R - (2 + s + t)/2) * (R + (2 + s + t)/2 - (2 + s)) = 0 := by
        linear_combination hR - hR0
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd (sub_eq_zero.1 h') hne
      · linarith
    have hprod : R * ((2 + s + t)/2) = 1 := by
      have hx : (2 + s + t)/2 = 2 + s - R := by linarith
      rw [hx]; linear_combination -hR
    have : 1 < (2 + s + t)/2 := by
      have : 0 < t := Real.sqrt_pos.2 (by positivity)
      linarith
    nlinarith

theorem nine_lower : Statement.nine_lower := by
  intro R h1 h
  obtain ⟨F, hF, hfl⟩ := squares h1 h
  exact le_csSup (floors_bddAbove 2 9 (by decide)) ⟨F, hF, hfl⟩

end
end TwoRowLower
