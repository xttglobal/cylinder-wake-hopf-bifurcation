import Karman.ProductData
import Karman.DoubleRecord
import Karman.OverlapPrice
import Karman.SecondBridge
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum.NatSqrt

/-! hOverlap and hDouble evaluated on the pinned records (`ProductData.lean`, `DoubleRecord.lean`):
`roundRoot` and `pairNorm` are integer square roots of rationals, which `norm_num` evaluates. -/

namespace Karman.Wake

theorem verified_overlap : verifiedProducts.radius < 1.16097e-7 := by
  norm_num [Products.radius, Products.first, Products.second, Products.R, Products.S, Products.c₄,
    Products.W, Products.a, Products.b, roundRoot, verifiedProducts, boundUp]

#print axioms verified_overlap

theorem verified_double :
    pairNorm (verifiedDouble.center - Products.center) + verifiedDouble.rad +
        1.0011/0.0733*verifiedDouble.rh*verifiedDouble.rd < 3.922/10^9 ∧
      verifiedDouble.rh < 0.00003613 ∧ verifiedDouble.rd < 0.000006472 ∧
      verifiedDouble.a 1 < 0.001249 := by
  simp only [DoubleData.center, DoubleData.rad, DoubleData.rh, DoubleData.rd, DoubleData.a,
    DoubleData.ph, DoubleData.pd, DoubleData.pc, DoubleData.mh, DoubleData.md, DoubleData.charge,
    DoubleData.G₁, DoubleData.G₂, verifiedDouble, Products.center, pairNorm, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, posUp, doubleDL, doubleDW, H0]
  norm_num

#print axioms verified_double

end Karman.Wake
