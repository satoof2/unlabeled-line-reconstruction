module

public import Mathlib.GroupTheory.Perm.Basic

namespace Unlabeled

/-- Reindexings of the n observed lines in one view. -/
public abbrev LinePerm (n : ℕ) := Equiv.Perm (Fin n)

end Unlabeled
