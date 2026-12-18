module

public import SharpPSD.MomentFrame

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SharpPSD
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Matrix of the fourth moment operator from Appendix A. -/
def fourthOperator (Y : Matrix ι κ ℝ) : Matrix (κ × κ) (κ × κ) ℝ :=
  of fun ab cd => ((Fintype.card κ : ℝ) / Fintype.card ι) *
    ∑ i, (Y i ab.1 * Y i ab.2) * (Y i cd.1 * Y i cd.2)


end
end SharpPSD
