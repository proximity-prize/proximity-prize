import ProximityPrize.SubmissionLower.Checks99_0
import ProximityPrize.SubmissionLower.Checks99_1
import ProximityPrize.SubmissionLower.Checks99_2
import ProximityPrize.SubmissionLower.Checks99_3
import ProximityPrize.SubmissionLower.Checks99_4
import ProximityPrize.SubmissionLower.Checks99_5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
noncomputable section
namespace Koala6980.Height2415
open Koala6971.HeightFactors

open K1 K1_13 K1_13_4
open Koala6971.HeightFactors
open MvPolynomial
open Low6969FatQuotient (top_axes)

theorem sizes99 {i : ℕ} (hi:i≤5) {R:GenericRow}
    (h:Sized99 (main99 i) false R) :
    jetTotal R ≤ fixedB99 i ∧ jetIndex R ≤ fixedJ99 i := by
  have p : 48651*(15206*21445461275685)<(main99 i).rank*(fixedB99 i+1) ∧
      48651*(15206*6053692758425)<(main99 i).rank*(fixedJ99 i+1) := by
    interval_cases i <;> decide +kernel
  exact ⟨Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.b.trans_lt p.1)),
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.j.trans_lt p.2))⟩

theorem plain99 {R:GenericRow} (h:Sized99 (main99 0) true R) :
    jetTotal R ≤ 10 ∧ jetIndex R ≤ 2 ∧ seedDegree R ≤ 26 := by
  have p : 7281*(15206*21445461275685)<(main99 0).rank*11 ∧
    7281*(15206*6053692758425)<(main99 0).rank*3 ∧
    7281*868523771349092665<(main99 0).rank*27 := by decide +kernel
  exact ⟨Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.b.trans_lt p.1)),
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.j.trans_lt p.2.1)),
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.u.trans_lt p.2.2))⟩

theorem maxB99 {i:ℕ} (hi:i≤5) {R:GenericRow} (h:Sized99 (main99 i) true R) :
    jetTotal R ≤ 17 ∧ seedDegree R ≤ 45:=by
  have p : 7281*(15206*21445461275685)<(main99 i).rank*18 ∧
    7281*868523771349092665<(main99 i).rank*46 := by interval_cases i <;> decide +kernel
  exact ⟨Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.b.trans_lt p.1)),
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (h.u.trans_lt p.2))⟩

theorem maxSeed99 {i:ℕ} (hi:i≤5) {R:GenericRow} (h:Sized99 (main99 i) true R)
    (hb:1≤jetTotal R) (hj:2≤jetIndex R):seedDegree R ≤ maxU99 i (jetTotal R):=by
  have lim:jetTotal R≤17:=(maxB99 hi h).1
  by_contra! hbad
  have hn := h.mix rfl (jetTotal R-1) 2 (maxU99 i (jetTotal R)+1)
    (by omega) le_rfl (by omega) hj hbad
  rw [fast_eq99] at hn
  change req99 i < _ at hn
  interval_cases i
  · exact (not_lt_of_ge (stop99_0 _ hb lim)) hn
  · exact (not_lt_of_ge (stop99_1 _ hb lim)) hn
  · exact (not_lt_of_ge (stop99_2 _ hb lim)) hn
  · exact (not_lt_of_ge (stop99_3 _ hb lim)) hn
  · exact (not_lt_of_ge (stop99_4 _ hb lim)) hn
  · exact (not_lt_of_ge (stop99_5 _ hb lim)) hn

theorem primary99 {R:GenericRow} (h:Sized99 (main99 0) true R)
    (hR:R≠0) (ht:0<R.degreeOf (some 2)) (ha:0<seedDegree R) :
    jetIndex R=2 ∧ Ticket99 (jetTotal R) (seedDegree R):=by
  obtain ⟨hb,hj⟩ := top_axes hR ht
  obtain ⟨lb,lj,_⟩:=plain99 h
  refine ⟨by omega,?_⟩
  have lim:=maxSeed99 (by decide) h hb hj
  generalize jetTotal R=b at lim hb lb ⊢
  generalize seedDegree R=u at lim ha ⊢
  interval_cases b
  · change u ≤ 13 at lim
    interval_cases u
    · exact ticket99_1_1
    · exact ticket99_1_2
    · exact ticket99_1_3
    · exact ticket99_1_4
    · exact ticket99_1_5
    · exact ticket99_1_6
    · exact ticket99_1_7
    · exact ticket99_1_8
    · exact ticket99_1_9
    · exact ticket99_1_10
    · exact ticket99_1_11
    · exact ticket99_1_12
    · exact ticket99_1_13
  · change u ≤ 11 at lim
    interval_cases u
    · exact ticket99_2_1
    · exact ticket99_2_2
    · exact ticket99_2_3
    · exact ticket99_2_4
    · exact ticket99_2_5
    · exact ticket99_2_6
    · exact ticket99_2_7
    · exact ticket99_2_8
    · exact ticket99_2_9
    · exact ticket99_2_10
    · exact ticket99_2_11
  · change u ≤ 9 at lim
    interval_cases u
    · exact ticket99_3_1
    · exact ticket99_3_2
    · exact ticket99_3_3
    · exact ticket99_3_4
    · exact ticket99_3_5
    · exact ticket99_3_6
    · exact ticket99_3_7
    · exact ticket99_3_8
    · exact ticket99_3_9
  · change u ≤ 7 at lim
    interval_cases u
    · exact ticket99_4_1
    · exact ticket99_4_2
    · exact ticket99_4_3
    · exact ticket99_4_4
    · exact ticket99_4_5
    · exact ticket99_4_6
    · exact ticket99_4_7
  · change u ≤ 4 at lim
    interval_cases u
    · exact ticket99_5_1
    · exact ticket99_5_2
    · exact ticket99_5_3
    · exact ticket99_5_4
  · change u ≤ 0 at lim
    omega
  · change u ≤ 0 at lim
    omega
  · change u ≤ 0 at lim
    omega
  · change u ≤ 0 at lim
    omega
  · change u ≤ 0 at lim
    omega

theorem tax99 {i a u r n c t B J U:ℕ} (ha:0<a) (hu:0<u)
    (ht:conditions99 a u i r n c t)
    (hbt:∀ B:ℕ,1≤B → B≤17 → fixedB99 i + 2*(B-a)*(maxU99 i B-u)≤342)
    {R:GenericRow} (h:Sized99 (main99 i) true R)
    (hb:jetTotal R=a+B) (hj:jetIndex R=2+J) (hs:seedDegree R=u+U)
    (head:0<J → 0<B ∧ 0<U) :
    B≤17 ∧ J≤1 ∧ fixedB99 i+2*B*U≤smallMax97 i ∧
       fixedJ99 i+(2*J+1)*U≤smallIdx97 i:=by
  obtain ⟨il,ih,_,_,_,_,_,_,_,pair,one⟩:=ht
  obtain ⟨lim,um⟩:=maxB99 ih h
  have jp : J≤1:=by
    by_contra! h2
    have := head (by omega)
    have hh:=h.mix rfl (a-1) 4 (u+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [fast_eq99] at hh
    exact (not_lt_of_ge pair) hh
  have hc:=maxSeed99 ih h (by omega) (by omega)
  have he:smallMax97 i=342 ∧ smallIdx97 i=88 ∧ fixedJ99 i≤32:=by
    interval_cases i <;> decide
  rw [he.1,he.2.1]
  refine ⟨by omega,jp,?_,?_⟩
  · have hd:=hbt (jetTotal R) (by omega) lim
    rw [hb,Nat.add_sub_cancel_left] at hd
    rw [hb] at hc
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left (2*B) (by omega :
      U≤maxU99 i (a+B)-u)) _).trans hd
  · interval_cases J
    · have hJ:=he.2.2
      omega
    · by_contra! hbig
      obtain ⟨lp,lu⟩:=head (by decide)
      have hh:=h.mix rfl (a-1) 3 (u+1+(88-fixedJ99 i)/3)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [fast_eq99] at hh
      exact (not_lt_of_ge one) hh

end Koala6980.Height2415
end
