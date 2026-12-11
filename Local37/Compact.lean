import Local37.Statement
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FunProp

namespace Local37
open Matrix
theorem continuous_phased (A : Frame) : Continuous (phased A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))

theorem continuous_chord (Y A : Frame) : Continuous fun z => chordSq Y (phased A z) := by
  unfold chordSq frobSq
  have h := continuous_phased A
  fun_prop

theorem closest (Y : Frame) : ∃ l z, orbitDistSq Y = chordSq Y (phased (label l Frames37.F) z) := by
  classical
  let f := fun l z => chordSq Y (phased (label l Frames37.F) z)
  have h (l) : ∃ z, ∀ w, f l z ≤ f l w := by
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (continuous_chord Y (label l Frames37.F)).continuousOn
    exact ⟨z, fun w => hz (Set.mem_univ w)⟩
  choose z hz using h
  obtain ⟨l,hl⟩ := Finite.exists_min (fun l => f l (z l))
  have eqv (a) : (⨅ w, f a w) = f a (z a) := by
    exact le_antisymm (ciInf_le ⟨f a (z a), Set.forall_mem_range.mpr (hz a)⟩ _) (le_ciInf (hz a))
  refine ⟨l,z l,?_⟩
  change (⨅ a, ⨅ w, f a w) = f l (z l)
  simp_rw [eqv]
  exact le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.mpr hl⟩ l) (le_ciInf hl)

theorem maximum_overlap (Y A : Frame) : ∃ z : Phases, ∀ w,
    Complex.normSq (Y * (phased A w)ᴴ).det ≤ Complex.normSq (Y * (phased A z)ᴴ).det := by
  have h : Continuous fun w => Complex.normSq (Y * (phased A w)ᴴ).det := by
    have h := continuous_phased A
    fun_prop
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuousOn
  exact ⟨z,fun w => hz (Set.mem_univ w)⟩
end Local37
