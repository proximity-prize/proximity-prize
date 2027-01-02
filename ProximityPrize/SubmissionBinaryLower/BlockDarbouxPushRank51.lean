import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
section
lemma flc(a b c y l:K[X])
  (g:l^2∣b)(mc:l^4∣a*y^4+b*y^2+c):
  l^8∣(a*c).derivative^2+(a*b).derivative*(b*c).derivative:=by
 let d:=a*y^4+b*y^2+c
 have f (u v:K[X]):(u^2*v).derivative=u^2*v.derivative:=by
  rw[derivative_mul,RA,zero_mul,zero_add]
 have e {u v:K[X]}(h:u^2∣v):u^2∣v.derivative:=by
  obtain⟨z,rfl⟩:=h
  rw[f];exact dvd_mul_right _ _
 have j:(a*d).derivative=(a*c).derivative+y^2*(a*b).derivative:=by
  rw[show a*d=(a*y^2)^2*1+(y^2*(a*b)+a*c) by unfold d;ring,
   map_add,map_add,f,f,derivative_one,mul_zero,zero_add,add_comm]
 have k:(b*d).derivative=(b*c).derivative+(y^2)^2*(a*b).derivative:=by
  rw[show b*d=(b*y)^2*1+((y^2)^2*(a*b)+b*c) by unfold d;ring,
   map_add,map_add,f,f,derivative_one,mul_zero,zero_add,add_comm]
 have m:(a*c).derivative^2+(a*b).derivative*(b*c).derivative=
   (a*d).derivative^2+(a*b).derivative*(b*d).derivative:=by
  rw[j,k,add_pow_char _ _ 2]
  linear_combination -CharTwo.two_eq_zero (R:=K[X])*y^4*(a*b).derivative^2
 rw[m]
 apply dvd_add
 ·have n:l^4∣(a*d).derivative:=by
   rw[show (4:ℕ)=2*2 by decide,pow_mul];apply e
   rw[<-pow_mul];exact dvd_mul_of_dvd_right mc _
  simpa only[<-pow_mul] using pow_dvd_pow_of_dvd n 2
 ·have o:l^6∣(b*d).derivative:=by
   rw[show (6:ℕ)=3*2 by decide,pow_mul];apply e
   rw[<-pow_mul,show (3:ℕ)*2=2+4 by decide,pow_add]
   exact mul_dvd_mul g mc
  rw[show (8:ℕ)=2+6 by decide,pow_add]
  exact mul_dvd_mul (e (dvd_mul_of_dvd_right g _)) o
lemma hTF(a b c δ R M κ:K[X])(x y:K)
  (l:hasseDeriv 2 M=κ*M.derivative)(j:δ.derivative=0)
  (k:M.eval x=0)(e:(X-C x)∣a)(h:(X-C x)^2∣b)
  (g:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) /\
  (R.eval x=δ.eval x*y->(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x
 have n:ℓ≠0:=X_sub_C_ne_zero _
 have f:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans h
 have m:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans g)
   (dvd_add (dvd_mul_of_dvd_left e ((C y)^4)) (dvd_mul_of_dvd_left f ((C y)^2)))
  rwa [add_sub_cancel_left] at d
 obtain⟨A,ha⟩: ∃ A,a=ℓ*A:=e
 obtain⟨B,hb⟩: ∃ B,b=ℓ*B:=f
 obtain⟨G,hc⟩: ∃ G,c=ℓ*G:=m
 have o:ℓ∣B:=by
  rw[hb,pow_two] at h
  exact(mul_dvd_mul_iff_left n).mp h
 have p:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply(mul_dvd_mul_iff_left n).mp
  rw[mul_add,mul_add,<- mul_assoc,<- mul_assoc ℓ B,<- ha,<- hb,<- hc,<- pow_succ']
  exact g
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  ujV.u0w]
 refine⟨dvd_mul_right _ _,fun on=> ?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (u42 A B G δ R M κ l j x y k on
  (dvd_iff_isRoot.mp o) p)
lemma jef(a b c δ R M κ:K[X])(x y:K)(n:hasseDeriv 2 M=κ*M.derivative)
  (h:δ.derivative=0)(m:M.eval x=0)(on:R.eval x=δ.eval x*y)
  (r:δ.eval x=0)(g:δ∣(a*R).derivative)
  (o:(X-C x)^2∣b)(k:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^5∣op a κ (M*(b*R^2+c*δ^2)):=by
 by_cases s:a.eval x=0
 ·exact(pow_dvd_pow _ (by decide:(5:ℕ)<=7)).trans
   ((hTF a b c δ R M κ x y n h m (dvd_iff_isRoot.mpr s) o k).2 on)
 let l:=X-C x
 have p:l∣M:=dvd_iff_isRoot.mpr m
 have t:l^2∣δ:=hS0 δ x r h
 have w:R.eval x=0:=by rw[on,r,zero_mul]
 have q:R.derivative.eval x=0:=by
  have e:l∣(a*R).derivative:=(dvd_iff_isRoot.mpr (show IsRoot δ x from r)).trans g
  have u:=dvd_iff_isRoot.mp e
  rw[IsRoot,derivative_mul,eval_add,eval_mul,eval_mul,w,mul_zero,zero_add] at u
  exact(mul_eq_zero.mp u).resolve_left s
 have B:l^2∣R:=by
  obtain⟨P,ep⟩:=(dvd_iff_isRoot.mpr (show IsRoot R x from w))
  rw[ep,derivative_mul] at q
  simp at q
  rw[ep,pow_two]
  exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr q)
 have j:l^2∣R+δ*C y:=dvd_add B (dvd_mul_of_dvd_left t _)
 let d:=a*(C y)^4+b*(C y)^2+c
 let J:=M*(b*(R+δ*C y)^2+d*δ^2)
 have v:l^7∣J:=by
  rw[show (7:ℕ)=1+6 by decide,pow_add,pow_one]
  apply mul_dvd_mul p
  apply dvd_add
  ·rw[show (6:ℕ)=2+2*2 by decide,pow_add,pow_mul]
   exact mul_dvd_mul o (pow_dvd_pow_of_dvd j 2)
  ·apply(pow_dvd_pow _ (by decide:(6:ℕ)<=8)).trans
   rw[show (8:ℕ)=4+2*2 by decide,pow_add,pow_mul]
   exact mul_dvd_mul k (pow_dvd_pow_of_dvd t 2)
 have A:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
  unfold J d
  rw[add_pow_char _ _ 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
 have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
  have z:(δ*C y^2).derivative=0:=by rw[derivative_mul,h,RA];ring
  rw[A,op_add,ukk a κ _ _ (RA _) (by rw[ulk,z];simp),
   a6w _ _ _ n,mul_zero,add_zero]
 rw[<-e]
 rw[show (7:ℕ)=4+3 by decide,pow_add] at v
 obtain⟨Wx,hz⟩:=v
 rw[hz,mul_assoc,ukk a κ _ _ (ufG _) (uku _),
   show (5:ℕ)=4+1 by decide,pow_add,pow_one]
 apply mul_dvd_mul (dvd_refl _)
 rw[show l^3*Wx=l^2*(l*Wx) by ring,op,unR,ulk,RA,derivative_mul (f:=l^2),RA]
 apply dvd_iff_isRoot.mpr
 simp[IsRoot,l]
end
section
attribute [local irreducible] jF
namespace DF
variable {s:pX D}(f:DF s)
lemma u8i{u a:ℕ}(x:K){M P:K[X]}(e:M.derivative=C f.μ)
  (b:(X-C x)^(u+a)∣M^u*P)(z:M.eval x=0):(X-C x)^a∣P:=by
 obtain⟨G,eq⟩:=dvd_iff_isRoot.mpr (show IsRoot M x from z)
 have c:IsCoprime (X-C x) G:=by
  apply(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro d
  have g:G.eval x=0:=dvd_iff_isRoot.mp d
  have h:=congrArg (fun p:K[X]=>p.eval x) e
  rw[eq,derivative_mul] at h
  simp[g,Ne.symm f.mn] at h
 rw[pow_add,eq,mul_pow,mul_assoc] at b
 exact(c.pow).dvd_of_dvd_mul_left
  ((mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero _))).mp b)
lemma l2o(i:I)(n:i∈ueL s)
  (b:(X-C (BinaryIRSProfile.domain i))^2∣D.gj 1)
  (a:(X-C (BinaryIRSProfile.domain i))^4∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0):
  (X-C (BinaryIRSProfile.domain i))∣f.E \/
  (X-C (BinaryIRSProfile.domain i))^2∣f.C0:=by
 let x:=BinaryIRSProfile.domain i
 let l:=X-C x
 have k:jF.eval x=0:=ujw i
 have z:l∣loc (ueL s):=atn _ _ n
 have A: ¬ l∣loc (off s):=by
  intro B
  have d:l^2∣jF:=by
   rw[aWS s,pow_two]
   exact mul_dvd_mul (dvd_mul_of_dvd_right B _) z
  obtain⟨P,e⟩:=d
  have u:=f.md
  rw[e,derivative_mul,RA,zero_mul,zero_add] at u
  have G:=congrArg (fun p:K[X]=>p.eval x) u
  simp[l,Ne.symm f.mn] at G
 by_cases m:(delta s).eval x=0
 ·have w:(delta s).derivative=0:=by rw[<-f.dd,RA]
  have on:s.R.eval x=(delta s).eval x*D.y i:=by
   have o:=(Finset.mem_filter.mp (Finset.mem_filter.mp n).1).2
   rw[pX.arQ,aUT] at o
   unfold x
   rw[eq_neg_of_add_eq_zero_right o,CharTwo.neg_eq,delta,eval_comp,eval_pow,eval_X]
  have v:l^5∣atw s f.κ:=jef (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R jF f.κ
   x (D.y i) f.mh w k on m ⟨_,uk2 s 2⟩ b a
  rw[f.oe] at v
  left
  change l∣f.E
  rw[<-pow_one l]
  refine f.u8i (u:=4) x f.md ?_ k
  rw[aWS s,mul_pow,mul_assoc]
  exact dvd_mul_of_dvd_right v _
 right
 have H:l^8∣(f.p^2+f.q*f.r)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2]
  exact flc _ _ _ _ _ b a
 have j:l^4∣f.p^2+f.q*f.r:=by
  exact(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp
   (by rw[<-pow_mul];exact H)
 rw[f.ck] at j
 have c:IsCoprime l (delta s):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  (fun h=>m (dvd_iff_isRoot.mp h))
 have g:IsCoprime l (loc (off s)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr A
 rw[show delta s*loc (ueL s)^2*loc (off s)^4*f.C0=
   (delta s*loc (off s)^4)*(loc (ueL s)^2*f.C0) by ring] at j
 have t:=((c.mul_right g.pow_right).pow_left).dvd_of_dvd_mul_left j
 refine f.u8i (u:=2) x f.md ?_ k
 rw[aWS s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right t _
end DF
def utl(D:kA)(i:I):Prop:=
 (X-C (BinaryIRSProfile.domain i))^2∣D.gj 1 /\
 (X-C (BinaryIRSProfile.domain i))^4∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0
noncomputable def b9Z {D:kA}(s:pX D):Finset I:=
 (ueL s).filter fun i=>D.k i<3/\utl D i
lemma DF.cpI{s:pX D}(f:DF s):
  loc (b9Z s)∣f.E*f.C0^2:=by
 rw[<-pow_one (loc _)]
 apply umV
 intro i c
 rw[pow_one]
 obtain⟨inc,_,mb,mc⟩:=Finset.mem_filter.mp c
 rcases f.l2o i inc mb mc with a|b
 ·exact dvd_mul_of_dvd_left a _
 exact dvd_mul_of_dvd_right (((dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans b).trans
  (dvd_pow_self _ (by decide:(2:ℕ)≠0))) _
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial NQ ubl ubi lY
open Ew ubQ.ub2 Ew.TK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
variable {D:kA}
private lemma iuo(W j b i:ℕ)
 (a:j<=4)(e:b+j*1048575<=W-1048574):
 b+j*(1048575+i)<=4*(1048575+i)+(W+1-5*1048575):=by
 have h:=Nat.mul_le_mul_right i a
 simp only[Nat.mul_add,show j*1048575=1048575*j from Nat.mul_comm _ _] at e ⊢
 norm_num at e ⊢
 omega
private lemma mfu(W j b i:ℕ)
 (a:j<=5)(e:b+j*1048575<=W):
 b+j*(1048575+i)<=4*(1048575+i)+(W+1-5*1048575)+(1048575+i)-1:=by
 have h:=Nat.mul_le_mul_right i a
 simp only[Nat.mul_add,show j*1048575=1048575*j from Nat.mul_comm _ _] at e ⊢
 norm_num at e ⊢
 omega
lemma fnp(b:adH D)(ix:ℕ):
  let w:=1048575+ix
  let H:=4*w+cost D
  (h D).natDegree<=4/\(f D).natDegree<=5/\amw w H (h D) /\
   amw w (H+w-1) (f D):=by
  dsimp only
  refine⟨b.hc.le,b.fc,?_,?_⟩
  ·intro j c
   have e:=b.hw j c
   have a:j<=4:=(le_natDegree_of_ne_zero c).trans b.hc.le
   exact iuo D.W_F j _ ix a e
  ·intro j c
   have e:=b.fw j c
   have a:j<=5:=(le_natDegree_of_ne_zero c).trans b.fc
   exact mfu D.W_F j _ ix a e
