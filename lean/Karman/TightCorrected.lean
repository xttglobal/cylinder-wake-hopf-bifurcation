import Karman.JetData

namespace Karman.Wake.JetData

/-- The residual subtraction in `tight.crossing` gives the corrected adjoint pairing. -/
theorem tight_corrected (S D : ℝ) :
    correctedRatio S D = tightRatio S D -
      directResidual S D * (adjointResidual S D / 0.088 - 0.00004018 - 0.00003437) /
        0.0000167 := by
  unfold correctedRatio tightRatio
  ring

#print axioms tight_corrected

end Karman.Wake.JetData
