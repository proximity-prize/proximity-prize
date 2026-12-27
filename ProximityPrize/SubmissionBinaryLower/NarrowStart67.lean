import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
def low6:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73]
theorem degreeCheck67low6 : low6.length ≤ 7+1∧atIndex low6 7 ≠ 0:=by decide +kernel
def high6:List BF64:=[elt 90132330843689587,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,1]
theorem degreeCheck67high6 : high6.length ≤ 13+1∧atIndex high6 13 ≠ 0:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6444Field
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Pole53
open Polynomial
open scoped Classical BigOperators
variable {F : Type} [Field F]
theorem layers {u v:F[X]} (vn:v≠0) (cop:IsCoprime v u)
  (n:ℕ) (w:Fin (n+1)→F[X]) (pass:∀i,v∣w i→w i=0)
  (z:(∑ i:Fin (n+1),w i*u^i.val*v^(n-i.val))=0): ∀i,w i=0:=by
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
   apply cop.pow_right.dvd_of_dvd_mul_right (z:=u^(n+1))
   rw[eq_neg_of_add_eq_zero_right step]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  rw[wl,zero_mul,add_zero] at step
  have ht:=ih w' (fun i=>pass i.castSucc) ((mul_eq_zero.mp step).resolve_right vn)
  intro i
  exact Fin.lastCases (motive:=fun i=>w i=0) wl (fun j=>ht j) i
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Pole53
