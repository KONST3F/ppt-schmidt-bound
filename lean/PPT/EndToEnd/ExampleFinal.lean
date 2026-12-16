import PPT.EndToEnd.Main
import PPT.EndToEnd.ConcreteExample

namespace PPT.EndToEnd.ConcreteExample

open scoped ComplexOrder

/-- The measured example attains the upper threshold in d=4. -/
theorem standard_schmidt_three :
    PPT.Concrete.SchmidtNumberLE 3 state ∧ ¬ PPT.Concrete.SchmidtNumberLE 2 state :=
  ⟨ppt_schmidt_le_pred (by decide) state standard_ppt.1 standard_ppt.2,not_schmidt_two⟩

end PPT.EndToEnd.ConcreteExample
