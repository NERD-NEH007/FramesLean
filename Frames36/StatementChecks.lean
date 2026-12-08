/- Sanity checks on the pinned statement's definitions (kept apart from Statement.lean: the kernel `decide`
over the 216 triples of Fin 6 is slow). -/
import Frames36.Statement

namespace Frames36

/-- There are exactly C(6,3) = 20 increasing triples. -/
theorem triples_card : triples.card = 20 := by decide

end Frames36
