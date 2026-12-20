import ProximityPrize.SubmissionLower.LiftCases7049
import ProximityPrize.SubmissionLower.LiftContact7049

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

local instance ringLiftShare7049 : CommRing Poly5 := inferInstance


open Koala7014.CascadePair (ceilDivInt div_le_ceilDivInt sum_surfs_weighted minimalPrime_pair_dim2)
open Koala7014.CascadePair.Surface (md)
open Koala7000.Bezout3Cap (LengthAt4)
variable {p q : Poly4} {x y A B h : Class4} {T : Finset (Ideal Poly4)}
variable {v w : Stamp} {e e' : Entry} {k : ℕ}

def Contact (p q : Poly4) (k : ℕ) (S : Ideal Poly4) : Prop :=
  q ∈ S ∧ ∀ hs : S.IsPrime, (k : ℕ∞) ≤ LengthAt4 (Ideal.span {p,q}) S hs

lemma PairBound.shared (b : PairBound p q x y) (hu : Under p q T)
    (hc : ∀ S ∈ T, Contact p q k S) (ha : Chamber4 A.1) (hb : Chamber4 B.1) :
    (k : ℚ) * ∑ S ∈ T, md S A B ≤ (I4 x y A B : ℚ) := by
  rw [Finset.mul_sum]
  exact sum_surfs_weighted b.hx b.hy ha hb b.irr b.nd b.hp b.hq T hu (fun _ => k)
    (fun S hS => (hc S hS).2 _)

lemma PairBound.sharePay (b : PairBound p q x y) (hu : Under p q T)
    (hc : ∀ S ∈ T, Contact p q k S) (hk : 0 < k) (h : Up v w) (hv : v.good) :
    (∑ S ∈ T, w.val S) ≤ (∑ S ∈ T, v.val S) + (ceilDivInt (jumpFee x y v w) k : ℚ) := by
  rw [←sub_le_iff_le_add',←Finset.sum_sub_distrib]
  refine le_trans ?_ (div_le_ceilDivInt _ hk)
  rw [le_div_iff₀ (by exact_mod_cast hk : (0:ℚ) < k), mul_comm]
  have he := Finset.sum_congr (s₂:=T) rfl fun S hS => h.diff hv
    (minimalPrime_pair_dim2 b.irr b.nd (hu S hS)).1
  rw [he,Finset.sum_add_distrib,mul_add,jumpFee,Int.cast_add]
  exact add_le_add (b.shared hu hc h.1.2 (h.good hv).2) (b.shared hu hc hv.1 h.2.2)

lemma Ready.shareDelta (r : Ready x y h e) (hu : Up e.stamp e'.stamp)
    {z : Poly4} (b : PairBound p z x e.test) (ht : Under p z T)
    (hc : ∀ S ∈ T, Contact p z k S) (hk : 0 < k) :
    (∑ S ∈ T, due e' h S) ≤ (∑ S ∈ T, due e h S) +
      (ceilDivInt (jumpFee x e.test e.stamp e'.stamp) k : ℚ) := by
  unfold due
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith only [b.sharePay ht hc hk hu r.good]


end
end Koala7049.Lift
