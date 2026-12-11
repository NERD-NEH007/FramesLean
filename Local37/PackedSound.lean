import Local37.Digits
import Mathlib.Data.List.OfFn

namespace Local37
/-- Signed entries of the factor and lower matrix in the wide-lane representation. -/
def factorEntry (col i : Nat) : Int := digit col i - (2^24 : Int)
def matrixEntry (row j : Nat) : Int := digit row j - (2^40 : Int)

private theorem packed_products (i ones : Nat) (cols : List Nat) :
    (List.zipWith (fun f (c : Nat) => f*((c:Int)-2^24*(ones:Int))) (lanes cols i) cols).sum =
    ∑ s : Fin cols.length, factorEntry cols[s] i * ((cols[s]:Int)-2^24*(ones:Int)) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [lanes]
  · intro j hj hh
    simp only [List.getElem_zipWith,lanes,List.getElem_map,List.getElem_ofFn,factorEntry,digit_bits]
    rfl

private theorem row_sound (n k srow : Nat) (cols : List Nat) (i : Fin n)
    (hc : cols.length < 256) (hk : boundedDigits k (repunit n) n 41=true)
    (hs : boundedDigits srow (repunit n) n 99=true)
    (hf : ∀ c ∈ cols, boundedDigits c (repunit n) n 25=true)
    (h : packedRow k srow (repunit n) cols i=true) (j : Fin n) :
    (∑ a : Fin cols.length, factorEntry cols[a] i * factorEntry cols[a] j) <
      4096*matrixEntry k j := by
  let p := fun t => ∑ a : Fin cols.length, factorEntry cols[a] i * factorEntry cols[a] t
  let difference := fun t => 4096*matrixEntry k t - p t - ((digit srow t : Int)+1)
  have hk' := checked_bounds (by decide) hk
  have hs' := checked_bounds (by decide) hs
  have hcol (a : Fin cols.length) := checked_bounds (by decide) (hf cols[a] (List.getElem_mem _))
  have hb (a : Fin cols.length) (t) (ht : t<n) :
      |factorEntry cols[a] t| ≤ 2^24 := by
    have bound := (hcol a).2 t ht
    unfold factorEntry
    rw [abs_le]; omega
  have hm (t) (ht : t<n) : |p t| ≤ 2^56 := by
    calc |p t| ≤ ∑ a : Fin cols.length, |factorEntry cols[a] i * factorEntry cols[a] t| :=
           Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _a : Fin cols.length, (2^24 : Int)*(2^24 : Int) := Finset.sum_le_sum fun a _ => by
           rw [abs_mul]; exact mul_le_mul (hb a i i.isLt) (hb a t ht) (abs_nonneg _) (by decide)
         _ ≤ _ := by simp; omega
  have hsize (t) (ht : t<n) : -(radix:Int) < difference t ∧ difference t < radix := by
    have h1 := hk'.2 t ht
    have h2 := hs'.2 t ht
    have h3 := abs_le.mp (hm t ht)
    dsimp only [difference,matrixEntry]
    norm_num [radix] at *
    omega
  have hone : evalDigits n (fun _ => (1:Int)) = repunit n := eval_ones n
  have ec (a : Fin cols.length) : evalDigits n (factorEntry cols[a]) =
      (cols[a]:Int)-2^24*(repunit n:Int) := by
    unfold factorEntry
    change evalDigits n (fun j => (digit cols[a] j:Int) - (2^24:Int)*1) = _
    rw [eval_sub,eval_decode _ _ (hcol a).1,eval_mul,hone]
  have ek : evalDigits n (matrixEntry k) = (k:Int)-2^40*(repunit n:Int) := by
    unfold matrixEntry
    change evalDigits n (fun j => (digit k j:Int) - (2^40:Int)*1) = _
    rw [eval_sub,eval_decode _ _ hk'.1,eval_mul,hone]
  have ep : evalDigits n p = ∑ a : Fin cols.length,
      factorEntry cols[a] i*((cols[a]:Int)-2^24*(repunit n:Int)) := by
    dsimp only [p]
    rw [eval_fin_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [eval_mul,ec]
  have hz : evalDigits n difference = 0 := by
    change evalDigits n (fun j => (4096 * matrixEntry k j - p j) - ((digit srow j:Int)+1))=0
    rw [eval_sub,eval_sub,eval_mul,ek,ep,eval_add,eval_decode _ _ hs'.1,hone]
    simp only [packedRow,decide_eq_true_eq,packed_products] at h
    linarith
  have eq := eval_unique n difference hsize hz j j.isLt
  change 4096 * matrixEntry k j - p j - ((digit srow j:Int)+1)=0 at eq
  change p j < _
  omega

theorem packed_entries {ks slack cols : List Nat} (h : packedOK ks slack cols=true)
    (i j : Fin ks.length) :
    ∑ a : Fin cols.length, factorEntry cols[a] i * factorEntry cols[a] j < 4096*matrixEntry ks[i] j := by
  simp only [packedOK,repunit_div,Bool.and_eq_true, beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hlen,hc⟩,hf⟩,hr⟩ := h
  let si : Fin slack.length := ⟨i.val,by rw [← hlen]; exact i.isLt⟩
  have mem : ((ks[i],slack[si]),i.val) ∈ (ks.zip slack).zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    have hh : i.val < (ks.zip slack).length := by simp [List.length_zip, ← hlen]
    rw [List.getElem?_eq_getElem hh]
    simp [si]
  obtain ⟨⟨hk,hs⟩,hi⟩ := hr _ mem
  exact row_sound _ _ _ _ i hc hk hs hf hi j

/-- A successful interval replay proves strict positivity of the scaled lower matrix
for every nonnegative barycentric vector of total mass one. -/
theorem packed_simplex {ks slack cols : List Nat} (h : packedOK ks slack cols = true)
    (p : Fin ks.length → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i,p i=1) :
    0 < ∑ i, ∑ j, p i*p j*(4096*(matrixEntry ks[i] j : ℝ)) := by
  apply gram_simplex _ (fun i (a : Fin cols.length) => (factorEntry cols[a] i : ℝ)) _ p hp hs
  intro i j
  exact_mod_cast packed_entries h i j
end Local37
