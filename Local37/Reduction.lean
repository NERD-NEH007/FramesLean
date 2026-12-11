import Local37.Symmetry
import Local37.PhaseGauge

namespace Local37
open Matrix Frames37
local notation "A" => Frames37.F

private theorem fixed_reference (cert : ChartCertificate) (Y : Frame) (hy : Y*Yᴴ=1)
    (hr : chordSq Y A ≤ (9/41 : ℝ)^2) :
    minN Y < 1/49 ∨ ∃ (U : Matrix.unitaryGroup (Fin 3) ℂ) (v : Phases),
      Y = (U:Matrix _ _ ℂ)*phased A v := by
  have hc : Continuous fun w : Phases => Complex.normSq (phased Y w * Aᴴ).det := by
    have h := continuous_phased Y
    fun_prop
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  let X := phased Y z
  have hm (w : Phases) : Complex.normSq (phased Y w*Aᴴ).det ≤ Complex.normSq (X*Aᴴ).det :=
    hz (Set.mem_univ w)
  have hz1 := hm 1
  rw [phases_one] at hz1
  have hlo := overlap_lower Y A hy Frames37.parseval (by linarith)
  have hpos : 1-(9/41:ℝ)^2 ≤ Complex.normSq (X*Aᴴ).det := by linarith
  have hu : IsUnit (X*Aᴴ).det := isUnit_iff_ne_zero.mpr (Complex.normSq_pos.mp (by linarith : 0 < Complex.normSq (X*Aᴴ).det))
  obtain ⟨C,he⟩ := graph_exists X hu
  have hx : X*Xᴴ=1 := (phase_cross Y Y z).trans hy
  by_cases hn : C=0
  · right
    rw [hn,Matrix.zero_mul,add_zero] at he
    obtain ⟨U,hU⟩ := chart_zero hx he
    refine ⟨U,z⁻¹,?_⟩
    have back : phased X z⁻¹ = Y := by rw [show X=phased Y z from rfl, phases_comp,mul_inv_cancel,phases_one]
    rw [← back,hU,phase_left]
  · left
    have hh := horizontal_of_max X C hu he (fun k t => by
      change Complex.normSq (phased (phased Y z) (phaseAt k t)*Aᴴ).det ≤ _
      rw [phases_comp]; exact hm _)
    have hs := strict_minor cert hx he hh hn (radius_bound hx he hpos)
    exact (phase_min Y z) ▸ hs

private theorem label_left_phase (l : Label) (U : Matrix.unitaryGroup (Fin 3) ℂ) (w : Phases) :
    ∃ (V : Matrix.unitaryGroup (Fin 3) ℂ) (v : Phases),
    label l ((U:Matrix _ _ ℂ)*phased A w) = (V:Matrix _ _ ℂ)*phased (label l A) v := by
  obtain ⟨p,b⟩ := l
  cases b with
  | false =>
    refine ⟨U,fun k => w (p k),?_⟩
    ext i j
    simp [label,phased, Matrix.mul_apply]
  | true =>
    let V := (U:Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ)
    have hh : V * Vᴴ = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff.mp U.property
      have hmap := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M.map (starRingEnd ℂ)) hu
      rw [Matrix.map_mul] at hmap
      exact hmap.trans (by simp)
    refine ⟨⟨V, Matrix.mem_unitaryGroup_iff.mpr hh⟩,fun k => (w (p k))⁻¹,?_⟩
    ext i j
    have hphase (u : Circle) : (starRingEnd ℂ) (u:ℂ) = (u:ℂ)⁻¹ := by
      rw [← Circle.coe_inv]; exact (Circle.coe_inv_eq_conj u).symm
    simp [label,phased,Matrix.mul_apply,V,star_mul',hphase]

theorem orbit_value {Y : Frame} (ho : Orbit Y) : minN Y = 1/49 := by
  obtain ⟨l,z,U,rfl⟩ := ho
  rw [unitary_min,phase_min,label_min,Frames37.minN_eq]

/-- Chordal radius 9/41, equality exactly on the full Fourier orbit.
The squared distance avoids a square root at the endpoint. -/
theorem local_theorem (cert : ChartCertificate) (Y : Frame) (hy : Y*Yᴴ=1)
    (hr : orbitDistSq Y ≤ (9/41:ℝ)^2) :
    minN Y ≤ 1/49 ∧ (minN Y = 1/49 ↔ Orbit Y) := by
  obtain ⟨l,z,hz⟩ := closest Y
  let Z := label l A
  let X := phased Y z⁻¹
  let b : Label := (l.1.symm,l.2)
  have hZ := label_parseval l Frames37.parseval
  have hX : X*Xᴴ=1 := (phase_cross _ _ _).trans hy
  have close : chordSq X Z = chordSq Y (phased Z z) := by
    rw [chord_trace _ _ hX hZ,chord_trace _ _ hy ((phase_cross Z Z z).trans hZ)]
    have e := phase_cross X Z z
    rw [show X=phased Y z⁻¹ from rfl,phases_comp,inv_mul_cancel,phases_one] at e
    rw [e]
  have close' := label_dist b X Z hX hZ
  change chordSq (label b X) (label (l.1.symm,l.2) (label l A)) = _ at close'
  rw [label_undo] at close'
  have near : chordSq (label b X) A ≤ (9/41:ℝ)^2 := by rw [close',close,← hz]; exact hr
  have hv : minN (label b X) = minN Y := (label_min b X).trans (phase_min _ _)
  rcases fixed_reference cert _ (label_parseval b hX) near with ht | ⟨U,v,he⟩
  · rw [hv] at ht
    exact ⟨ht.le,⟨fun h => False.elim (ht.ne h),orbit_value⟩⟩
  · have back : label l (label b X) = X := label_undo b X
    rw [he] at back
    obtain ⟨V,w,hw⟩ := label_left_phase l U v
    rw [hw] at back
    have ho : Orbit Y := by
      refine ⟨l,w*z,V,?_⟩
      have he' := congrArg (fun M => phased M z) back
      change phased ((V:Matrix _ _ ℂ)*phased (label l A) w) z = phased (phased Y z⁻¹) z at he'
      rw [phase_left,phases_comp,phases_comp,inv_mul_cancel,phases_one] at he'
      exact he'.symm
    exact ⟨(orbit_value ho).le,⟨fun _ => ho,orbit_value⟩⟩
end Local37
