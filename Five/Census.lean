import Five.Model

namespace FiveCensus
open Finset
/-- Explicit increasing enumerations reduce checking to 252 square submatrices. -/
def sortedRows (d : ℕ) := (List.finRange 5).sublists.filterMap fun l =>
  if h : l.length=d then some (fun j : Fin d => l.get (j.cast h.symm)) else none

def checkSize (d : ℕ) : Bool := (sortedRows d).all fun r =>
  (sortedRows d).all fun c => (values d).contains (score (terms d r c))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem size0 : checkSize 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem size1 : checkSize 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem size2 : checkSize 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem size3 : checkSize 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem size4 : checkSize 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem size5 : checkSize 5=true := by decide +kernel
theorem spectrum_checked (d : Fin 6) : checkSize d.val=true := by
  fin_cases d; exacts [size0,size1,size2,size3,size4,size5]

theorem sorted_covers {d : ℕ} (r : Fin d → I) (hr : StrictMono r) : r∈sortedRows d := by
  have hs : (List.ofFn r).Sublist (List.finRange 5) := by
    apply List.sublist_of_subperm_of_pairwise (r:=(·<·))
    · apply List.subperm_of_subset (List.nodup_ofFn_ofInjective hr.injective)
      exact fun _ _ => List.mem_finRange _
    · exact List.pairwise_ofFn.mpr hr
    · exact List.pairwise_lt_finRange _
  apply List.mem_filterMap.mpr
  refine ⟨List.ofFn r,List.mem_sublists.mpr hs,?_⟩
  simp [List.length_ofFn]

theorem enumerated {d : ℕ} (r c : Fin d → I) (hr : StrictMono r) (hc : StrictMono c) :
    score (terms d r c) ∈ values d := by
  have hd : d≤5 := by simpa using Fintype.card_le_of_injective r hr.injective
  have h := spectrum_checked ⟨d,by omega⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp h r (sorted_covers r hr)) c (sorted_covers c hc))
end FiveCensus
