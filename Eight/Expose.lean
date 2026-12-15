import Eight.Restrictions

/-! Linear witnesses supported exactly on contact edges and triangles. -/
namespace Eight.Stationary
noncomputable section
open Finset

def evalD (p : V) : V →ₗ[ℝ] ℝ where
  toFun x := D p x
  map_add' x y := by simp only [D,B,Pi.add_apply]; ring
  map_smul' a x := by simp only [D,B,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def traceForm (X : Stationary) : V →ₗ[ℝ] ℝ := ∑ i, evalD (X.p i)

theorem trace_eval (X : Stationary) (i : Site) : X.traceForm (X.p i) = X.r i := by
  simp only [traceForm,LinearMap.sum_apply,show ∀ p x, evalD p x = D p x from fun _ _ => rfl,
    X.coords,X.ds _ i,X.rows]

def Exposed (X : Stationary) (t : Finset Site) : Prop :=
  ∃ L : V →ₗ[ℝ] ℝ, (∀ i ∈ t, L (X.p i) = 0) ∧ (∀ i ∉ t, 0 < L (X.p i))

variable {X : Stationary}

theorem RowBounds.exposed_pair (h : X.RowBounds) {i j : Site} (ij : X.d i j = 1) :
    X.Exposed {i,j} := by
  let L := X.r i • evalD (X.p j) + X.r j • evalD (X.p i) - X.traceForm
  have e (x) : L (X.p x) = X.r i * X.d j x + X.r j * X.d i x - X.r x := by
    simp only [L,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      show ∀ p x, evalD p x = D p x from fun _ _ => rfl,X.coords,trace_eval]
  refine ⟨L,?_,?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with (hx|hx) <;> subst x <;> simp [e,X.diag,ij,X.ds j i]
  · intro x hx
    simp only [mem_insert,mem_singleton,not_or] at hx
    rw [e]
    exact sub_pos.mpr (h.edge_gap ij (Ne.symm hx.1) (Ne.symm hx.2))

theorem RowBounds.exposed_triangle (h : X.RowBounds) {i j k : Site}
    (ij : X.d i j = 1) (ik : X.d i k = 1) (jk : X.d j k = 1) :
    X.Exposed {i,j,k} := by
  let L := (X.r i+X.r j+X.r k) • (evalD (X.p i)+evalD (X.p j)+evalD (X.p k)) -
    (2:ℝ) • (X.r i • evalD (X.p i)+X.r j • evalD (X.p j)+X.r k • evalD (X.p k)) -
    (2:ℝ) • X.traceForm
  have e (x) : L (X.p x) = (X.r i+X.r j+X.r k)*(X.d i x+X.d j x+X.d k x) -
      2*(X.r i*X.d i x + X.r j*X.d j x + X.r k*X.d k x)-2*X.r x := by
    simp only [L,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      show ∀ p x, evalD p x = D p x from fun _ _ => rfl,X.coords,trace_eval]
  refine ⟨L,?_,?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with (hx|hx|hx) <;> subst x <;> simp only [e,X.diag,X.ds j i,X.ds k i,X.ds k j,ij,ik,jk] <;> ring
  · intro x hx
    simp only [mem_insert,mem_singleton,not_or] at hx
    have p := h.triangle ij ik jk hx.1 hx.2.1 hx.2.2
    rw [height_row ij ik jk,X.ds x i,X.ds x j,X.ds x k] at p
    rw [e]
    exact p

end
end Eight.Stationary
