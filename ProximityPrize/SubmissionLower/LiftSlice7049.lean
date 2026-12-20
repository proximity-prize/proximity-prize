import ProximityPrize.SubmissionLower.LiftPack7049
import ProximityPrize.SubmissionLower.LiftGraph7049
import ProximityPrize.SubmissionLower.FactorBase7024

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftSlice7049 : CommRing Poly5 := inferInstance


open Koala7000.FloorBeforeFrob (specFrob hasseZ5 hasseZ4 coeff_hasseZ5 hasCap4_hasseZ4)
open Koala7000.Cascade26A (pow_dvd_of_forall_hasseZ4_dvd)

variable {p : Poly4} {H : Poly5} {x : Class4} {D T U W A B m : ℕ}

lemma z_slice (hf : Size H ((D,T,U,W),A) B) (i : ℕ) :
    Size (hasseZ5 i H) ((D,T,U,W),A) B := by
  have h := box_slice hf i 0
  rwa [Polynomial.hasseDeriv_zero] at h

lemma cap_z {p : Poly4} (hx : HasCap4 p x) : p.degreeOf 3 ≤ x.2 := by
  rw [degreeOf_eq_sup]
  exact Finset.sup_le fun r hr => (hx r hr).1

/-- A polynomial may have a larger first-seed degree when several Hasse
slices are available. At least one slice avoids the entire hypersurface. -/
lemma free_section (hp : Irreducible p) (he : 0 < p.degreeOf 2)
    (hz : 0 < p.degreeOf 3) (hd : p.degreeOf 3 < p7000) (hc : HasCap4 p x) (hf : Size H ((D,T,U,W),A) B)
    (hn : H ≠ 0) (hs : (x.1.1+x.2)*(D+A+B) < p7000)
    (ha : A < (m+1)*p.degreeOf 3) :
    ∃ i ≤ m, ¬ p ∣ specFrob (hasseZ5 i H) := by
  by_contra! hall
  have all (i) (hi : i ≤ m) (j) : p ∣ hasseZ4 i (H.coeff j) := by
    have h := lift_hypersurface hp he
      ((Nat.mul_le_mul (base_bound hc) (box_total (z_slice hf i))).trans_lt hs) (hall i hi)
    have h' : Polynomial.C p ∣ hasseZ5 i H := by
      simpa only [AlgEquiv.symm_apply_apply] using map_dvd (pack BaseField).symm h
    rw [Polynomial.C_dvd_iff_dvd_coeff] at h'
    simpa only [coeff_hasseZ5] using h' j
  apply hn
  apply Polynomial.ext_iff.mpr
  intro j
  rw [Polynomial.coeff_zero]
  by_contra hj
  have h := pow_dvd_of_forall_hasseZ4_dvd hp hz hd m (H.coeff j) (fun i hi => all i hi j)
  have hb := (deg_le_dvd 3 hj h).trans (cap_z (hf.cap j))
  rw [degreeOf_pow_eq _ _ _ hp.ne_zero] at hb
  exact (not_le_of_gt ha) hb



end
end Koala7049.Lift
