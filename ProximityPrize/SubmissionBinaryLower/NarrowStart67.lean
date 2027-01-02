import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Fq
def Ih:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987]
lemma ujt:Ih.length<=7+1/\Gg Ih 7≠0:=by decide+kernel
def FY:List BF64:=[iU 90132330843689587,iU 10350846048616532803,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,1]
lemma unA:FY.length<=13+1/\Gg FY 13≠0:=by decide+kernel
end ProximityPrize.SubmissionBinaryLower.Fq
namespace ProximityPrize.SubmissionBinaryLower.DE.uk4
open Polynomial
open scoped Classical BigOperators
variable {F:Type} [Field F]
lemma b2b{u v:F[X]}(g:v≠0)(c:IsCoprime v u)
  (n:ℕ)(w:Fin (n+1)->F[X])(b:∀i,v∣w i->w i=0)
  (z:(∑ i:Fin (n+1),w i*u^i.val*v^(n-i.val))=0): ∀i,w i=0:=by
 induction n with
 | zero=>
  intro i
  simpa [Fin.eq_zero i] using z
 | succ n ih=>
  let d (i:Fin (n+1)):=w i.castSucc
  let W:=∑i:Fin (n+1),d i*u^i.val*v^(n-i.val)
  have a:W*v+w (Fin.last (n+1))*u^(n+1)=0:=by
   rw[Fin.sum_univ_castSucc] at z
   simp only[Fin.val_last,Nat.sub_self,pow_zero,mul_one] at z
   refine Eq.trans (congrArg (·+w (Fin.last (n+1))*u^(n+1)) ?_) z
   unfold W
   rw[Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fin.val_castSucc,show n+1-i.val=n-i.val+1 by omega,pow_succ,mul_assoc]
  have e:w (Fin.last (n+1))=0:=by
   apply b
   apply c.pow_right.dvd_of_dvd_mul_right (z:=u^(n+1))
   rw[eq_neg_of_add_eq_zero_right a]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  rw[e,zero_mul,add_zero] at a
  have f:=ih d (fun i=>b i.castSucc) ((mul_eq_zero.mp a).resolve_right g)
  intro i
  exact Fin.lastCases (motive:=fun i=>w i=0) e (fun j=>f j) i
