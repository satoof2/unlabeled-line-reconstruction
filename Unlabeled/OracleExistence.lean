module

public import Unlabeled.DecoderOracle

public section
namespace Unlabeled.DecoderOracle.Oracle

universe u

/-- Classical existence for every system, without a dimension promise.
This gives no effective procedure for enumerating isolated points. -/
theorem nonempty {F : Type*} [Field F] (ι : F →+* ℂ) : Nonempty (Oracle.{u} ι) := by
  classical
  refine ⟨{
    test := fun x y => decide (x = y)
    correct := fun x y => by simp
    solve := fun s => (s.finite_required ι).toFinset.toList
    spec := ?_
  }⟩
  intro α _ s x
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  rfl

theorem nonempty_real : Nonempty (Oracle.{u} Complex.ofRealHom) :=
  nonempty Complex.ofRealHom

theorem nonempty_complex : Nonempty (Oracle.{u} (RingHom.id ℂ)) :=
  nonempty (RingHom.id ℂ)

end Unlabeled.DecoderOracle.Oracle
