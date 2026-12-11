import Frames37.Statement
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Local37
open Matrix
abbrev Frame := Matrix (Fin 3) (Fin 7) ℂ
abbrev Chart := Matrix (Fin 3) (Fin 4) ℂ
abbrev Phases := Fin 7 → Circle
abbrev Label := Equiv.Perm (Fin 7) × Bool

noncomputable def complement : Matrix (Fin 4) (Fin 7) ℂ := fun i j =>
  Frames37.scale * Frames37.e ((![0,3,5,6] : Fin 4 → Frames37.K) i * Frames37.idx j)
noncomputable def frobSq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) := (X * Xᴴ).trace.re
noncomputable def chordSq (Y Z : Frame) : ℝ := frobSq (Yᴴ * Y - Zᴴ * Z) / 2
noncomputable def label (l : Label) (Y : Frame) : Frame := fun i j =>
  if l.2 then star (Y i (l.1 j)) else Y i (l.1 j)
noncomputable def phased (A : Frame) (z : Phases) : Frame := fun i j => A i j * (z j : ℂ)
def Orbit (Y : Frame) : Prop := ∃ l z, ∃ U : Matrix.unitaryGroup (Fin 3) ℂ,
  Y = (U : Matrix (Fin 3) (Fin 3) ℂ) * phased (label l Frames37.F) z

/-- The squared distance is attained over the compact orbit parameters. -/
noncomputable def orbitDistSq (Y : Frame) : ℝ :=
  ⨅ l : Label, ⨅ z : Phases, chordSq Y (phased (label l Frames37.F) z)

/-- Real orthogonality to all diagonal phase directions in the Fourier chart. -/
def Horizontal (C : Chart) : Prop :=
  ∀ j, ((Frames37.Fᴴ * C * complement) j j).im = 0

/-- Cleared form of strict descent at every nonzero horizontal graph up to radius 9/40. -/
def ChartCertificate : Prop := ∀ C : Chart, Horizontal C → C ≠ 0 →
  frobSq C ≤ (9/40 : ℝ)^2 → ∃ t ∈ Frames37.triples,
    49 * Frames37.tripleN (Frames37.F + C * complement) t < (1 + C * Cᴴ).det.re

end Local37
