import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucw
def ABx:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987]
theorem ujt:ABx.length<=7+1/\ pI ABx 7 ≠ 0:=by decide+kernel
def AAZ:List BF64:=[HE 90132330843689587,HE 10350846048616532803,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,1]
theorem unA:AAZ.length<=13+1/\ pI AAZ 13 ≠ 0:=by decide+kernel
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG.uk4
open Polynomial
open scoped Classical BigOperators
variable {F:Type} [Field F]
theorem Er0 {u v:F[X]} (vn:v≠0) (WU:IsCoprime v u)
  (n:ℕ) (w:Fin (n+1)->F[X]) (pass:∀i,v∣w i->w i=0)
  (z:(∑ i:Fin (n+1),w i*u^i.val*v^(n-i.val))=0):∀i,w i=0:=by
 induction n with
 | zero=>
  intro i
  simpa [Fin.eq_zero i] using z
 | succ n ih=>
  let w' (i:Fin (n+1)):=w i.castSucc
  let W:=∑i:Fin (n+1),w' i*u^i.val*v^(n-i.val)
  have step:W*v+w (Fin.last (n+1))*u^(n+1)=0:=by
   rw[Fin.sum_univ_castSucc] at z
   simp only[Fin.val_last,Nat.sub_self,pow_zero,mul_one] at z
   refine Eq.trans (congrArg (·+w (Fin.last (n+1))*u^(n+1)) ?_) z
   unfold W
   rw[Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fin.val_castSucc,show n+1-i.val=n-i.val+1 by omega,pow_succ,mul_assoc]
  have wl:w (Fin.last (n+1))=0:=by
   apply pass
   apply WU.pow_right.dvd_of_dvd_mul_right (z:=u^(n+1))
   rw[eq_neg_of_add_eq_zero_right step]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  rw[wl,zero_mul,add_zero] at step
  have ht:=ih w' (fun i=>pass i.castSucc) ((mul_eq_zero.mp step).resolve_right vn)
  intro i
  exact Fin.lastCases (motive:=fun i=>w i=0) wl (fun j=>ht j) i
end ProximityPrize.SubmissionBinaryLower.ucG.uk4
