import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
section
lemma uA8e (a b c y l:K[X])(g:l^2∣b)(mc:l^4∣a*y^4+b*y^2+c):
  l^8∣(a*c).derivative^2+(a*b).derivative*(b*c).derivative:=by
 let d:=a*y^4+b*y^2+c
 have e (u v:K[X]):(u^2*v).derivative=u^2*v.derivative:=by
  rw[derivative_mul,uc9,zero_mul,zero_add]
 have f {u v:K[X]} (h:u^2∣v):u^2∣v.derivative:=by
  obtain ⟨z,rfl⟩:=h;rw[e];exact dvd_mul_right _ _
 have i:(a*d).derivative=(a*c).derivative+y^2*(a*b).derivative:=by
  rw[show a*d=(a*y^2)^2*1+(y^2*(a*b)+a*c) by unfold d;ring,
   map_add,map_add,e,e,derivative_one,mul_zero,zero_add,add_comm]
 have j:(b*d).derivative=(b*c).derivative+(y^2)^2*(a*b).derivative:=by
  rw[show b*d=(b*y)^2*1+((y^2)^2*(a*b)+b*c) by unfold d;ring,
   map_add,map_add,e,e,derivative_one,mul_zero,zero_add,add_comm]
 have k:(a*c).derivative^2+(a*b).derivative*(b*c).derivative=
   (a*d).derivative^2+(a*b).derivative*(b*d).derivative:=by
  rw[i,j,add_pow_char _ _ 2];linear_combination -CharTwo.two_eq_zero (R:=K[X])*y^4*(a*b).derivative^2
 rw[k];apply dvd_add
 .have m:l^4∣(a*d).derivative:=by
   rw[show (4:ℕ)=2*2 by decide,pow_mul];apply f
   rw[<-pow_mul];exact dvd_mul_of_dvd_right mc _
  simpa only [<-pow_mul] using pow_dvd_pow_of_dvd m 2
 .have n:l^6∣(b*d).derivative:=by
   rw[show (6:ℕ)=3*2 by decide,pow_mul];apply f
   rw[<-pow_mul,show (3:ℕ)*2=2+4 by decide,pow_add]
   exact mul_dvd_mul g mc
  rw[show (8:ℕ)=2+6 by decide,pow_add]
  exact mul_dvd_mul (f (dvd_mul_of_dvd_right g _)) n
lemma uBP7 (a b c δ R M κ:K[X])(x y:K)(l:hasseDeriv 2 M=κ*M.derivative)(j:δ.derivative=0)(k:M.eval x=0)(f:(X-C x)∣a)(e:(X-C x)^2∣b)(h:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) /\
  (R.eval x=δ.eval x*y->(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x;have i:ℓ≠0:=X_sub_C_ne_zero _;have g:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans e
 have m:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans h)
   (dvd_add (dvd_mul_of_dvd_left f ((C y)^4)) (dvd_mul_of_dvd_left g ((C y)^2)))
  rwa [add_sub_cancel_left] at d
 obtain ⟨A,ha⟩: ∃ A,a=ℓ*A:=f;obtain ⟨B,hb⟩: ∃ B,b=ℓ*B:=g;obtain ⟨G,hc⟩: ∃ G,c=ℓ*G:=m
 have n:ℓ∣B:=by
  rw[hb,pow_two] at e;exact (mul_dvd_mul_iff_left i).mp e
 have o:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply (mul_dvd_mul_iff_left i).mp;rw[mul_add,mul_add,<- mul_assoc,<- mul_assoc ℓ B,<- ha,<- hb,<- hc,<- pow_succ'];exact h
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  ujV.u0w]
 refine ⟨dvd_mul_right _ _,fun on=> ?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (u42 A B G δ R M κ l j x y k on
  (dvd_iff_isRoot.mp n) o)
lemma vop_m4 (a b c δ R M κ:K[X])(x y:K)(m:hasseDeriv 2 M=κ*M.derivative)(g:δ.derivative=0)(k:M.eval x=0)(on:R.eval x=δ.eval x*y)(i:δ.eval x=0)(r:δ∣(a*R).derivative)(n:(X-C x)^2∣b)(j:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^5∣op a κ (M*(b*R^2+c*δ^2)):=by
 by_cases o:a.eval x=0
 .exact (pow_dvd_pow _ (by decide:(5:ℕ)<=7)).trans
   ((uBP7 a b c δ R M κ x y m g k (dvd_iff_isRoot.mpr o) n j).2 on)
 let l:=X-C x;have t:l∣M:=dvd_iff_isRoot.mpr k;have p:l^2∣δ:=uBOP δ x i g;have q:R.eval x=0:=by rw[on,i,zero_mul]
 have h:R.derivative.eval x=0:=by
  have e:l∣(a*R).derivative:=(dvd_iff_isRoot.mpr (show IsRoot δ x from i)).trans r;have ev:=dvd_iff_isRoot.mp e;rw[IsRoot,derivative_mul,eval_add,eval_mul,eval_mul,q,mul_zero,zero_add] at ev;exact (mul_eq_zero.mp ev).resolve_left o
 have w:l^2∣R:=by
  obtain ⟨P,ep⟩:=(dvd_iff_isRoot.mpr (show IsRoot R x from q));rw[ep,derivative_mul] at h;simp at h;rw[ep,pow_two];exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr h)
 have s:l^2∣R+δ*C y:=dvd_add w (dvd_mul_of_dvd_left p _);let d:=a*(C y)^4+b*(C y)^2+c;let J:=M*(b*(R+δ*C y)^2+d*δ^2)
 have h7:l^7∣J:=by
  rw[show (7:ℕ)=1+6 by decide,pow_add,pow_one]
  apply mul_dvd_mul t;apply dvd_add
  .rw[show (6:ℕ)=2+2*2 by decide,pow_add,pow_mul]
   exact mul_dvd_mul n (pow_dvd_pow_of_dvd s 2)
  .apply (pow_dvd_pow _ (by decide:(6:ℕ)<=8)).trans
   rw[show (8:ℕ)=4+2*2 by decide,pow_add,pow_mul]
   exact mul_dvd_mul j (pow_dvd_pow_of_dvd p 2)
 have eq:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
  unfold J d;rw[add_pow_char _ _ 2];linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
 have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
  have v:(δ*C y^2).derivative=0:=by rw[derivative_mul,g,uc9];ring
  rw[eq,op_add,ukk a κ _ _ (uc9 _) (by rw[ulk,v];simp),
   op_aM _ _ _ m,mul_zero,add_zero]
 rw[<-e];rw[show (7:ℕ)=4+3 by decide,pow_add] at h7
 obtain ⟨Wx,hz⟩:=h7
 rw[hz,mul_assoc,ukk a κ _ _ (ufG _) (uku _),
   show (5:ℕ)=4+1 by decide,pow_add,pow_one]
 apply mul_dvd_mul (dvd_refl _);rw[show l^3*Wx=l^2*(l*Wx) by ring,op,unR,ulk,uc9,derivative_mul (f:=l^2),uc9]
 apply dvd_iff_isRoot.mpr;simp[IsRoot,l]
end
section
attribute [local irreducible] Ndom
namespace Twin
variable {s:ubh D}(f:Twin s)
lemma u8i {u a:ℕ}(x:K) {M P:K[X]}(d:M.derivative=C f.μ)(b:(X-C x)^(u+a)∣ M^u*P)(z:M.eval x=0):(X-C x)^a∣P:=by
 obtain ⟨G,eq⟩:=dvd_iff_isRoot.mpr (show IsRoot M x from z)
 have c:IsCoprime (X-C x) G:=by
  apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr;intro dt;have rr:G.eval x=0:=dvd_iff_isRoot.mp dt;have h:=congrArg (fun p:K[X]=>p.eval x) d
  rw[eq,derivative_mul] at h;simp[rr,Ne.symm f.mn] at h
 rw[pow_add,eq,mul_pow,mul_assoc] at b
 exact (c.pow).dvd_of_dvd_mul_left
  ((mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero _))).mp b)
lemma uCWb (i:I)(k:i∈ueL s)(g:(X-C (BinaryIRSProfile.domain i))^2∣D.gj 1)(c:(X-C (BinaryIRSProfile.domain i))^4∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0):
  (X-C (BinaryIRSProfile.domain i))∣f.E \/
  (X-C (BinaryIRSProfile.domain i))^2∣f.C0:=by
 let x:=BinaryIRSProfile.domain i;let l:=X-C x;have b:Ndom.eval x=0:=ujw i;have z:l∣loc (ueL s):=loc_factor _ _ k
 have gn: ¬ l∣loc (off s):=by
  intro od
  have d:l^2∣Ndom:=by
   rw[loc_split s,pow_two];exact mul_dvd_mul (dvd_mul_of_dvd_right od _) z
  obtain ⟨P,e⟩:=d;have u:=f.md;rw[e,derivative_mul,uc9,zero_mul,zero_add] at u;have pc:=congrArg (fun p:K[X]=>p.eval x) u
  simp[l,Ne.symm f.mn] at pc
 by_cases j:(delta s).eval x=0
 .have w:(delta s).derivative=0:=by rw[<-f.dd,uc9]
  have on:s.R.eval x=(delta s).eval x*D.y i:=by
   have m:=(Finset.mem_filter.mp (Finset.mem_filter.mp k).1).2;rw[ubh.isU0,U_eval] at m;unfold x;rw[eq_neg_of_add_eq_zero_right m,CharTwo.neg_eq,delta,eval_comp,eval_pow,eval_X]
  have v:l^5∣OpSite s f.κ:=vop_m4 (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
   x (D.y i) f.mh w b on j ⟨_,uk2 s 2⟩ g c
  rw[f.oe] at v
  left
  change l∣f.E;rw[<-pow_one l];refine f.u8i (u:=4) x f.md ?_ b;rw[loc_split s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right v _
 right
 have si:l^8∣(f.p^2+f.q*f.r)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2];exact uA8e _ _ _ _ _ g c
 have a:l^4∣f.p^2+f.q*f.r:=by
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp
   (by rw[<-pow_mul];exact si)
 rw[f.ck] at a
 have n:IsCoprime l (delta s):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  (fun h=>j (dvd_iff_isRoot.mp h))
 have o:IsCoprime l (loc (off s)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr gn
 rw[show delta s*loc (ueL s)^2*loc (off s)^4*f.C0=
   (delta s*loc (off s)^4)*(loc (ueL s)^2*f.C0) by ring] at a
 have t:=((n.mul_right o.pow_right).pow_left).dvd_of_dvd_mul_left a;refine f.u8i (u:=2) x f.md ?_ b;rw[loc_split s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right t _
end Twin
def utl (D:ubN)(i:I):Prop:=
  (X-C (BinaryIRSProfile.domain i))^2∣D.gj 1 /\
  (X-C (BinaryIRSProfile.domain i))^4∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0
noncomputable def uASB {D:ubN}(s:ubh D):Finset I:=
  (ueL s).filter fun i=> D.k i<3/\utl D i
lemma Twin.uAZy {s:ubh D}(f:Twin s):
  loc (uASB s)∣f.E*f.C0^2:=by
 rw[<-pow_one (loc _)];apply umV;intro i hi;rw[pow_one];obtain ⟨inc,_,mb,mc⟩:=Finset.mem_filter.mp hi;rcases f.uCWb i inc mb mc with a|b
 .exact dvd_mul_of_dvd_left a _
 exact dvd_mul_of_dvd_right (((dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans b).trans
  (dvd_pow_self _ (by decide:(2:ℕ)≠0))) _
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucn ubl ubi ubY
open ucD ubQ.ub2 ucD.N47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
variable {D:ubN}
private lemma weightRaise (W j b i:ℕ)(a:j<=4)(e:b+j*1048575<= W-1048574):
  b+j*(1048575+i)<=4*(1048575+i)+(W+1-5*1048575):=by
  have h:=Nat.mul_le_mul_right i a;simp only[Nat.mul_add,show j*1048575=1048575*j from Nat.mul_comm _ _] at e ⊢;norm_num at e ⊢;omega
private lemma uD1K (W j b i:ℕ)(a:j<=5)(e:b+j*1048575<= W):
  b+j*(1048575+i)<=4*(1048575+i)+(W+1-5*1048575)+(1048575+i)-1:=by
  have h:=Nat.mul_le_mul_right i a;simp only[Nat.mul_add,show j*1048575=1048575*j from Nat.mul_comm _ _] at e ⊢;norm_num at e ⊢;omega
lemma uAaE (b:ChartNative47 D)(ix:ℕ):
  let w:=1048575+ix;let H:=4*w+cost D
  (h D).natDegree<=4/\(f D).natDegree<=5/\WeightedCap w H (h D) /\
   WeightedCap w (H+w-1) (f D):=by
  dsimp only;refine ⟨b.hc.le,b.fc,?_,?_⟩
  .intro j ne
   have e:=b.hw j ne;have a:j<=4:=(le_natDegree_of_ne_zero ne).trans b.hc.le;exact weightRaise D.W_F j _ ix a e
  .intro j ne
   have e:=b.fw j ne;have a:j<=5:=(le_natDegree_of_ne_zero ne).trans b.fc;exact uD1K D.W_F j _ ix a e
