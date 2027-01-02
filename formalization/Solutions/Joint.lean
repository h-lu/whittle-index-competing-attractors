module
public import Solutions.Integrated.PositiveTheory
public import Solutions.SameArm

/-! The full principal aggregate, with general positive theory and one simultaneous fixed-arm witness. -/
@[expose] public section
set_option autoImplicit false
namespace Competing
open Candidate Calendar
namespace Solution

theorem proves_principal : Candidate.principal :=
  ⟨proves_positiveTheory,proves_fixedArm⟩

end Solution
end Competing
