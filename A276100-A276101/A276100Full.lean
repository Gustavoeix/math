import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import A211417
import A276100Abstract

namespace A276100
theorem real_gamma_certificate (k n : Nat) (hk : supported k) :
    ∃ j : Nat, gammaValue Real.Gamma ((n:ℝ)/k)=j :=
  gamma_integrality Real.Gamma
    (fun x hx => Real.Gamma_add_one hx.ne')
    (fun x hx => Real.Gamma_pos_of_pos hx)
    Real.Gamma_nat_eq_factorial A211417.numerator_dvd k n hk
#print axioms A276100.real_gamma_certificate
end A276100
