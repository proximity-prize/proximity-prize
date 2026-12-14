import ProximityPrize.SubmissionLower.Fast063
set_option Elab.async false
set_option maxHeartbeats 650000
namespace Shared50OrderDivision
noncomputable section
open K1_13_6_1_2 (VanishesTo hassePartial multiOrder taylorHom taylor_coeff)
open K1_13_6_1_2_2 (vanishesTo_of_hasse)
open scoped Polynomial BigOperators
private def gradedLine {n : ℕ} {B : Type*} [CommRing B] :
    MvPolynomial (Fin n) B →+* (Polynomial (MvPolynomial (Fin n) B)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)





























variable {n : ℕ} {K : Type*} [Field K]
local notation "Jet" => MvPolynomial (Fin n) K
private abbrev Direction (P : Ideal (Jet)) := MvPolynomial (Fin n) (Jet ⧸ P)
@[irreducible] private def expansion (P : Ideal (Jet)) : Jet →+* (Polynomial (Direction P)) :=
  gradedLine.comp ((MvPolynomial.map (Ideal.Quotient.mk P)).comp taylorHom)






























































































































end


end Shared50OrderDivision
