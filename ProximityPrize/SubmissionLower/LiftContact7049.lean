import ProximityPrize.SubmissionLower.LiftTang7049
import ProximityPrize.SubmissionLower.LiftOrder7049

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

local instance ringLiftContact7049 : CommRing Poly5 := inferInstance


open Koala7000.FloorBeforeFrob (specFrob)
open Koala7000.Bezout3Cap (LengthAt4)
variable {p : Poly4} {S : Ideal Poly4} {d t u w a g D T U V A B : ℕ} {H : Poly5}

lemma fall_iter (p : Poly4) (f : Jets5) (i : ℕ) :
    fall ((tang5 (base p))^[i] f) = (tang4 p)^[i] (fall f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',fall_tang,fall_base,ih,Function.iterate_succ_apply']

lemma Active.transverse (ha : Active p S) (hs : S.IsPrime) (hd : d4 S = 2)
    (hc : HasCap4 p ((d,t,u,w),a)) (hn : (d+a)*(d+a)*(d+a) < p7000) :
    tang4 p (imageP p) ∉ S := by
  obtain ⟨hfree,W,hwS,br⟩ := ha
  have h1 := Nat.mul_le_mul (base_bound hc) (dual_degree hc)
  have h2 : pderiv 3 (base p) ∉ sheet S :=
    fun h => br.pz (br.rise hs hd hfree hwS
      ((Nat.mul_le_mul h1 ((dsmall _ _).trans (base_bound hc))).trans_lt hn) h)
  have h3 : pderiv 2 (dual p) ∉ sheet S :=
    fun h => br.qe (br.rise hs hd hfree hwS
      ((Nat.mul_le_mul h1 ((dsmall _ _).trans (dual_degree hc))).trans_lt hn) h)
  have hn' : tang5 (base p) (dual p) ∉ sheet S := by
    rw [tang5_eq,br.qa,mul_zero,sub_zero]
    exact fun hh => h3 (((sheet_prime hs).mem_or_mem hh).resolve_left h2)
  rw [sheet_iff,fall_tang,fall_base,dual,fall_pack] at hn'
  exact hn'

/-- If the first g derivatives in the new seed vanish on this surface, then
the order of the original specialized equation against p is at least g+1. -/
lemma Active.multiplicity (ha : Active p S) (hs : S.IsPrime) (hd : d4 S = 2)
    (hp : p ∈ S) (hq : imageP p ∈ S) (hc : HasCap4 p ((d,t,u,w),a))
    (hf : Size H ((D,T,U,V),A) B)
    (hn : (d+a)*(d+a)*(d+a) < p7000)
    (hN : (d+a)*(d+a)*(D+A+B) < p7000) (hg : g < p7000)
    (hv : ∀ j ≤ g, specFrob (Polynomial.hasseDeriv j H) ∈ S) :
    ((g+1 : ℕ) : ℕ∞) ≤ LengthAt4 (Ideal.span {p,specFrob H}) S hs := by
  refine length_iterate (tang4 p) hg hs hq (ha.transverse hs hd hc hn) ?_ ?_
  · intro i _
    cases i with
    | zero => exact hp
    | succ i =>
      have h : tang4 p p = 0 := by rw [tang4_eq]; ring
      rw [Function.iterate_succ_apply,h]
      have he : (tang4 p)^[i] 0 = 0 := Function.iterate_fixed (map_zero _) i
      rw [he]
      exact S.zero_mem
  · intro i hi
    obtain ⟨hfree,W,hwS,br⟩ := ha
    rw [← fall_pack,← fall_iter,← sheet_iff]
    apply hwS
    apply br.tang_iter
    intro j hj
    apply br.rise hs hd hfree hwS
    · exact (Nat.mul_le_mul (Nat.mul_le_mul (base_bound hc) (dual_degree hc))
        ((iter_small _ _ _).trans (box_total hf))).trans_lt hN
    · rw [pack_v_iter,nsmul_eq_mul]
      exact (sheet S).mul_mem_left _ (sheet_mem.mpr (hv j (by omega)))


end
end Koala7049.Lift
