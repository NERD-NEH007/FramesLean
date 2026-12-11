import PrimeFourier.Normalized
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

namespace PrimeFourier
open Filter
open scoped Topology
/-- The exact quadratic-residue ratio tends to zero even along all integer k. -/
theorem relative_density_limit : Tendsto
    (fun k : ℕ => ((4*k+3).choose (2*k+1):ℝ)/(4*k+3:ℝ)^(k+1)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)) :
      Tendsto (fun k : ℕ => (8:ℝ)/k) atTop (𝓝 0))
  · exact Eventually.of_forall fun k => by positivity
  · filter_upwards [eventually_ge_atTop 4] with k hk
    have pos : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
    have hk' : 4≤(k:ℝ) := by exact_mod_cast hk
    have h1 : ((4*k+3).choose (2*k+1):ℝ)≤(2:ℝ)^(4*k+3) := by exact_mod_cast Nat.choose_le_two_pow _ _
    have h2 : (2:ℝ)^(4*k+3)=16^k*8 := by rw [pow_add,pow_mul];norm_num
    have h3 : (16:ℝ)^k≤(4*k+3:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by linarith) _
    change _≤8/(k:ℝ)
    rw [div_le_div_iff₀ (by positivity) pos,pow_succ]
    calc _ ≤ ((2:ℝ)^(4*k+3))*k := mul_le_mul_of_nonneg_right h1 pos.le
         _ ≤ ((4*k+3:ℝ)^k*8)*k := by rw [h2];gcongr
         _ ≤ 8*((4*k+3:ℝ)^k*(4*k+3)) := by
           nlinarith [mul_nonneg (pow_nonneg (show 0≤4*(k:ℝ)+3 by positivity) k) (show 0≤3*(k:ℝ)+3 by positivity)]
end PrimeFourier
