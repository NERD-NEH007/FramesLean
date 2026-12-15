import Eight.Relabel

/-! One 59-bit record for each possible neighbor set of the next vertex.
The checker permits no default acceptance for absent data. -/
namespace Eight.Census

def instruction (n : ℕ) (f : Bits) (out : List ℕ) (v : ℕ) :=
  let u := v >>> 2
  let d := digit u
  if v % 4 = 0 then invalid n f (d 0)
  else if v % 4 = 1 then clique f n (d 0) (d 1) (d 2) (d 3)
  else if v % 4 = 2 then triple f n (d 0) (d 1) (d 2) (d 3) (d 4)
  else
    let j := u % 512
    decide (j < out.length) && aligns n f (arc (out.getD j 0)) (u >>> 9)

def batch (k : ℕ) (out : List ℕ) (rules : List (ℕ × ℕ)) :=
  rules.all fun r => (List.range (2^k)).all fun w =>
    instruction (k+1) (grow k r.1 w) out (r.2 >>> (59*w))

variable {X : Stationary} {n k v : ℕ} {f : Bits} {out gs : List ℕ}

theorem advance (h : Placed X n f) (s : X.StrongScreen) (hn : n ≤ 8)
    (ok : instruction n f out v = true) : Front X n out := by
  unfold instruction at ok
  dsimp only at ok
  split at ok
  · exact (h.degree s hn _ ok).elim
  split at ok
  · exact (h.clique s.toScreen ok).elim
  split at ok
  · exact (h.triple s.toScreen ok).elim
  obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ok
  refine ⟨_,?_,h.rename r⟩
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (of_decide_eq_true l)]
  exact List.getElem_mem _

theorem promote (h : Front X k gs) (s : X.StrongScreen) (hk : k < 8)
    (rules : List (ℕ × ℕ)) (bind : rules.map Prod.fst = gs)
    (ok : batch k out rules = true) : Front X (k+1) out := by
  obtain ⟨g,e,p⟩ := h
  rw [← bind] at e
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp e
  obtain ⟨w,l,t⟩ := p.next hk
  exact advance t s hk
    (List.all_eq_true.mp (List.all_eq_true.mp ok _ m) w (List.mem_range.mpr l))

theorem join {a b : List (ℕ × ℕ)} (p : batch k out a = true) (q : batch k out b = true) :
    batch k out (a ++ b) = true := by
  simpa only [batch,List.all_append,Bool.and_eq_true] using And.intro p q

end Eight.Census
