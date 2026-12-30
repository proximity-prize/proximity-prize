import ProximityPrize.SubmissionBinaryLower.PairQuote69
import ProximityPrize.SubmissionBinaryLower.FlexOutsideBound63
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEarth51
set_option Elab.async false
set_option linter.all false
section UnitFlexDisc60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
open ucD ucD.N47 ucD.uc3
open ucH.Push
namespace Yx
noncomputable def Ams (e:ℕ):ℝ:=(if e=13 then 19 else if e=14 then 387/20 else 27)/3
noncomputable def uig (D:Mt) (i:I) (q e:ℕ):ℝ:=
 if utl D i/\q<=2 then 22-Ams e else 0
variable {s:Ra D} (f:Yx s)
include f
theorem SPj (ct:AYY D) (i:I) (hi:2<=D.k i) (Kw:D.k i<=3) (d e:ℕ) (he:13<=e) (high:e<=15)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  (if 0<d then BF7 e else 0)+(if utl D i then Ba8 e d (3<=D.k i) (GBk D i d) else 0)<=
   BF7 e*(if i∈AYU D then (1:ℝ) else 0)+
   Ams e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):ℝ)-
    11*(if 3<=D.k i then 1 else 0))+
    (if e=14 then 182/5 else 37)*(if 3<=D.k i then 1 else 0)+
   uig D i ((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)) e:=by
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  let q:=(f.E*f.C0^2).rootMultiplicity x
  have nn:=u80 high
  have un:0<=Ams e:=by unfold Ams;split_ifs<;>norm_num
  have exn:0<=uig D i q e:=by unfold uig Ams;split_ifs<;>norm_num
  have ht:(if 0<d then BF7 e else 0)<=BF7 e*(if i∈AYU D then (1:ℝ) else 0):=by
   split_ifs with v n
   .norm_num
   .exact False.elim (n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,
     dvd_iff_isRoot.mp ((dvd_pow_self _ v.ne').trans (div 2))⟩))
   all_goals norm_num<;>assumption
  dsimp only[q,x] at exn
  rw[add_assoc (BF7 e*_),add_assoc (BF7 e*_)]
  refine add_le_add ht ?_
  by_cases h3:3<=D.k i
  .have hq:11<=q:=f.CqJ i 11
    ((pow_dvd_pow_of_dvd (BYm i (uhr.Bj6 D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,h3⟩)) _).trans (uhr.EGh f))
   have ed:d<=1:=by
    rw[<-HDU ct i (by omega)]
    exact (le_rootMultiplicity_iff D.ucc).mpr (div 2)
   have hq':(11:ℝ)<=q:=by exact_mod_cast hq
   dsimp only[q,x] at hq'
   rw[if_pos h3]
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   rcases show d=0\/d=1 by omega with rfl|rfl<;>norm_num[Ba8,Ams]<;>split_ifs<;>linarith only[hq']
  rw[if_neg h3]
  by_cases m:utl D i
  case neg=>
   rw[if_neg m]
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   norm_num<;>positivity
  rw[if_pos m]
  by_cases hd:d=0
  .have hq:1<=q:=by
    refine f.CqJ i 1 ?_
    rw[pow_one]
    by_cases os:i∈off s
    .exact dvd_mul_of_dvd_left ((BYm _ _ os).trans (Yx.AUq.ATM.AeS.u1a.Eq6 f)) _
    have inc:i∈FW7 s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,nf⟩),hi⟩,by omega,m⟩
    exact (BYm _ _ inc).trans f.uAZy
   have hq':(1:ℝ)<=q:=by exact_mod_cast hq
   dsimp only[q,x] at hq'
   rw[hd]
   by_cases one:q<=2
   .dsimp only[q,x] at one
    norm_num[Ba8,uig,Ams,m,one]<;>split_ifs<;>linarith only[hq']
   have h2:(3:ℝ)<=q:=by exact_mod_cast (by omega:3<=q)
   dsimp only[q,x] at h2
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   norm_num[Ba8,Ams];split_ifs<;>linarith only[h2]
  refine le_trans ?_ (le_add_of_nonneg_right exn)
  have hh:3<=q:=f.IEX i hi m ((dvd_pow_self _ hd).trans (div 2))
  have ht:3*d<=q:=f.HXK i hi m d div
  have hq':(3:ℝ)<=q:=by exact_mod_cast hh
  have ht':3*(d:ℝ)<=q:=by exact_mod_cast ht
  dsimp only[q,x] at hq' ht'
  by_cases d1:d=1
  .norm_num[Ba8,Ams,d1,h3]<;>split_ifs<;>linarith only[hq']
  by_cases deep:GBk D i d
  .have s0:(3:ℝ)*d<=q:=by exact_mod_cast f.Rsu i hi d deep div
   dsimp only[q,x] at s0
   norm_num[Ba8,Ams,hd,d1,deep]
   split_ifs<;>linarith only[s0]
  norm_num[Ba8,Ams,hd,d1,deep]
  have d2:(2:ℝ)<=d:=by exact_mod_cast (by omega:2<=d)
  split_ifs<;>linarith only[hq',ht',d2]
end Yx
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open Yx (Ams uig)
def uk6 (x:Option L):ℝ:=
 let z:ℝ:=ueJ t.PI.e
 let n:ℝ:=Fintype.card (↥t.ABT)
 let p:=Axz t.P t.Q (target D) (A7O D T)
 let η:=ue3 t.PI.e
 6*(z/n)*(∑i,(AhP W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))+
 6*(z/n)*η*(∑i,(p x i:ℝ))+29*(token D x:ℝ)-3*(η+3)^2*(token D x:ℝ)+
 uhc t.PI.e*(Ayc W₀ t.PI.G a x:ℝ)-
 (CW7 W₀ H₀ t.PI.J t.PI.e h₀ A x:ℝ)-
 3*(z/n)^2*(∑i,∑j,B9F W₀ t.PI.G H₀ a h₀ t.P t.Q p (token D) x i j)
theorem FXL (j:I) (kj:2<=D.k j):
  let x:=some (jJ j)
  t.uk6 x=
  umF (Push.AHN W₀ H₀ h₀ x) (Push.AHN W₀ t.PI.J A x) t.PI.e
   (up W₀ t.P t.Q x) (dn t.Q x) (AhP W₀ H₀ 4 h₀ t.P t.Q x)
   (Axz t.P t.Q (target D) (A7O D T) x) (Ayc W₀ t.PI.G a x):=by
  simp only[uk6,umF,B9F,CW7,token,CxF,CqW,if_pos kj,Nat.cast_one,mul_one]
private theorem JuA {f:Nd L} (x:L) (fd:f.natDegree<=5)
 (fp:f.map (evalRingHom 0)≠0) (fz:(f.coeff 5).eval 0=0):
 ¬AE8 (f.comp (C (C x)+X)) 5:=by
 intro ht
 let F:=f.map (evalRingHom 0)
 have fl:F.natDegree<5:=by
  have le:F.natDegree<=5:=natDegree_map_le.trans fd
  apply lt_of_le_of_ne le
  intro a
  have c:=leadingCoeff_ne_zero.mpr fp
  rw[leadingCoeff,show (f.map (evalRingHom 0)).natDegree=5 from a,coeff_map,coe_evalRingHom] at c
  exact c fz
 have z:F.comp (C x+X)=0:=by
  ext j
  rw[coeff_zero]
  by_cases sm:j<5
  .have h:=ht 0 j (by omega)
   rw[coeff_zero_eq_eval_zero,<-coe_evalRingHom,<-coeff_map,Polynomial.map_comp,Polynomial.map_add,
     map_C,map_X,coe_evalRingHom,eval_C] at h
   exact h
  apply coeff_eq_zero_of_natDegree_lt
  have deg:(C x+X).natDegree<=1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ deg) (by rw[mul_one];omega)
 apply fp
 have h:=congrArg (fun p:L[X]=>p.comp (X-C x)) z
 simpa only [comp_assoc,add_comp,C_comp,X_comp,add_sub_cancel,add_sub_cancel_left,comp_X,zero_comp,
   show C x+(X-C x)=X by ring] using h
include NL in
private theorem K2 (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (hj:2<=D.k j):
  ∃d:ℕ,(∀k,(X-C (BinaryIRSProfile.domain j))^d∣D.gj k)/\
   t.uk6 (some (jJ j))<=(if 0<d then BF7 t.PI.e else 0)+
    (if utl D j then Ba8 t.PI.e d (3<=D.k j) (GBk D j d) else 0):=by
  letI:Nonempty (↥t.ABT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (jJ j)
  have b:=t.HC3 NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=CQ8 b.hn
  have p:=t.JtQ NL clear j hj fac
  obtain ⟨rk,y,ye,sl,Abh⟩:=t.frame.E10 (jJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=Jta (D:=D) (ix:=ix) j hj
  have fp:0<d->((D.f0.map μ).map (AHX (jJ j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (AHX (jJ j))=C (X^d)*u:=fac
   have flat (p:Nd L):residue (VZ (jJ j) 0 p)=(p.map (AHX (jJ j))).map (evalRingHom 0):=by
    rw[VZ,Dzs,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (jJ j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have ATb:¬3<=D.k j->¬AE8 (N47.sf D j) 5\/¬AE8 (N47.sh D j) 5:=by
   intro no
   exact (t.ct.two j (by omega)).2.2.2.2
  unfold N47.sf N47.sh at ATb
  rw[VZ,VZ,Dzs] at ATb
  have AYb:d=3->¬AE8 (((D.f0.map μ).map (AHX (jJ j))).comp (C (C (ι (D.y j)))+X)) 5:=by
   intro eq
   refine JuA (f:=(D.f0.map μ).map (AHX (jJ j))) _ (natDegree_map_le.trans t.ct.fc) (fp (by omega)) ?_
   have h:(X-C (BinaryIRSProfile.domain j))^2∣D.gj 2:=
    (pow_dvd_pow _ (by omega:2<=d)).trans (E13 j fac 2)
   have dh:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 2).derivative:=by
    obtain ⟨A,eq⟩:=h
    rw[eq,derivative_mul,uc9,zero_mul,zero_add]
    exact dvd_mul_right _ _
   have h5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ulj D 2).symm
   rw[coeff_map,coeff_map,h5,<-coeff_zero_eq_eval_zero]
   exact X_pow_dvd_iff.mp ((uxO j 2 _).mpr dh) _ (by decide)
  have q:=b.uBCa NL t.PI.high fac pr p (u5q j) b0 h0 (natDegree_map_le.trans t.ct.fc) fp rk y ye (3<=D.k j) ATb AYb sl Abh
  simp only[IFG] at q
  simp only[IEo,uxO] at q
  rw[t.FXL j hj]
  exact ⟨d,E13 j fac,q⟩
include NL in
theorem JrF (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
  {s:Ra D} (f:Yx s) (j:I) (hj:2<=D.k j):
  t.uk6 (some (jJ j))<=
   BF7 t.PI.e*(if j∈AYU D then (1:ℝ) else 0)+
   Ams t.PI.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3<=D.k j then 1 else 0))+
    (if t.PI.e=14 then 182/5 else 37)*(if 3<=D.k j then 1 else 0)+
   uig D j ((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)) t.PI.e:=by
  obtain ⟨d,div,MO⟩:=t.K2 NL clear j hj
  exact MO.trans (f.SPj t.ct j hj (t.Kw j) d t.PI.e t.PI.low t.PI.high div)
end AmD
end ugi
end
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.uAYp
open Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
section
variable {R:Type} [CommRing R] [IsDomain R] [CharP R 2]
omit [IsDomain R] in
theorem bracket {a b u v x y δ r s:R}
  (l:x*r+a*s=δ*u) (m:y*r+b*s=δ*v) (P Q:R):
 (x*b+a*y)*(r*Q+δ*P)=δ*(a*(y*P+v*Q)+b*(x*P+u*Q)):=by
 linear_combination b*Q*l+a*Q*m-CharTwo.two_eq_zero (R:=R)*(a*b*Q*s)
theorem Bjj {a b c l m n q p r U δ ξ:R} (P Q π:R)
 (hd:δ≠0) (ha:p^2*U=δ*(a*n+c*l)) (hb:q^2*U=δ*(a*m+b*l))
 (hc:r^2*U=δ*(b*n+c*m)) (KX:p^2+q*r=δ*ξ)
 (mb:π^2∣b) (mm:π^2∣m)
 (H:π^5∣a*P^4+b*P^2*Q^2+c*Q^4)
 (F:π^5∣l*P^4+m*P^2*Q^2+n*Q^4):
 π^9∣(ξ*U*Q^4)^2:=by
 let h:=a*P^4+b*P^2*Q^2+c*Q^4
 let f:=l*P^4+m*P^2*Q^2+n*Q^4
 let k:=a*m+b*l
 have eq:(ξ*U)^2=(a*n+c*l)^2+k*(b*n+c*m):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw[<-mul_pow,<-mul_assoc,<-KX,mul_pow,add_pow_char _ _ 2,mul_pow]
  unfold k
  linear_combination (p^2*U+δ*(a*n+c*l))*ha+r^2*U*hb+δ*(a*m+b*l)*hc
 have ae:(a*n+c*l)*Q^4=(a*f+h*l)+k*(P^2*Q^2):=by
  unfold h f k
  linear_combination -CharTwo.two_eq_zero (R:=R)*(a*l*P^4+(a*m+b*l)*P^2*Q^2)
 have be:(b*n+c*m)*Q^4=(b*f+h*m)+k*P^4:=by
  unfold h f k
  linear_combination -CharTwo.two_eq_zero (R:=R)*(b*m*P^2*Q^2+(a*m+b*l)*P^4)
 have out:(ξ*U*Q^4)^2=(a*f+h*l)^2+k*(b*f+h*m)*Q^4:=by
  rw[mul_pow,eq,add_mul,<-mul_pow,ae,add_pow_char _ _ 2,
   show k*(b*n+c*m)*(Q^4)^2=k*((b*n+c*m)*Q^4)*Q^4 by ring,be]
  linear_combination CharTwo.two_eq_zero (R:=R)*(k^2*P^4*Q^4)
 rw[out]
 apply dvd_add
 .have d:π^5∣a*f+h*l:=dvd_add (dvd_mul_of_dvd_right F _) (dvd_mul_of_dvd_left H _)
  have y:=pow_dvd_pow_of_dvd d 2
  rw[<-pow_mul] at y
  exact dvd_trans (pow_dvd_pow _ (by decide:9<=5*2)) y
 have u:π^2∣k:=dvd_add (dvd_mul_of_dvd_right mm _) (dvd_mul_of_dvd_left mb _)
 have v:π^7∣b*f+h*m:=by
  apply dvd_add
  .rw[show (7:ℕ)=2+5 by decide,pow_add];exact mul_dvd_mul mb F
  rw[show (7:ℕ)=5+2 by decide,pow_add];exact mul_dvd_mul H mm
 rw[show (9:ℕ)=2+7 by decide,pow_add]
 exact dvd_mul_of_dvd_left (mul_dvd_mul u v) _
end
end ProximityPrize.SubmissionBinaryLower.uAYp
end UnitFlexDisc60
section UnitFlexSingle60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ujA
set_option maxHeartbeats 3000000
private theorem u1D {F:Type*} [Field F] (f:Nd F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(VZ x y f).coeff j:=by
 let BPm:=compRingHom (C x+X)
 have inside:(X+C (C y):Nd F).map BPm=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map BPm=VZ x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:Nd F=>p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem u5W (D:Mt) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y/\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(VZ 0 y D.f0).coeff j:=by
  have e:=u1D D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.uwD,Fin.sum_univ_three]
 constructor<;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]<;>
  norm_num[ulj,Mt.AlS,Mt.Bsh,add_comp,mul_comp,C_comp]<;>ring
theorem Pcz (j:I) (kj:2<=D.k j) (m:utl D j):
 X^2∣CUK j (D.gj 1).derivative/\X^2∣CUK j ((D.Pj 1).comp (X^2)):=by
 rw[uxO,uxO]
 have hd:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 1).derivative:=by
  obtain ⟨u,e⟩:=m.1
  rw[e,derivative_mul,uc9,zero_mul,zero_add]
  exact dvd_mul_right _ _
 refine ⟨hd,?_⟩
 have g:=(pow_dvd_pow _ (by omega:2<=2*D.k j-2)).trans
   (u7s (D:=D) j 2 (.inr (.inl rfl)))
 rw[(u5W D (D.y j)).1] at g
 exact (dvd_add_left (dvd_mul_of_dvd_left hd _)).mp g
theorem M6Y (j:I) (r:K[X]):
 (CUK j r).eval 0=ι (r.eval (BinaryIRSProfile.domain j)):=by
 change (taylor (ι (BinaryIRSProfile.domain j)) (r.map ι)).eval 0=_
 rw[taylor_eval,zero_add,eval_map_apply]
theorem S23 (j:I) {r:K[X]} (hr:r≠0):CUK j r≠0:=by
 intro e
 have h:=(uxO j (r.natDegree+1) r).mp (by rw[e];exact dvd_zero _)
 have le:=natDegree_le_of_dvd h hr
 rw[natDegree_pow,natDegree_X_sub_C,mul_one] at le
 omega
variable {s:Ra D} (f:Yx s)
theorem Pc4 (j:I) (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2):
 ¬(X-C (BinaryIRSProfile.domain j))^2∣f.C0:=by
 intro h
 have v:=f.CqJ j (2*2) (by rw[pow_mul];exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _)
 omega
theorem M1j (j:I) (kj:2<=D.k j) (m:utl D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2):s.Cxv j≠0:=by
 let x:=BinaryIRSProfile.domain j
 let l:=X-C x
 intro z
 have hp:j∈DzL s:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩
 have hi:j∈ueL s:=Finset.mem_filter.mpr ⟨hp,kj⟩
 by_cases dz:(delta s).eval x=0
 .have rz:s.R.eval x=0:=by
   rw[show s.R.eval x=(delta s).eval x*D.y j from uvu s hp,dz,zero_mul]
  have rn:s.R.derivative.eval x≠0:=by
   have u:=dR (RingHom.id K) x s ((BJ3 _ _ (uiH s)).mpr (by simpa using dz)) (by simpa using rz)
   simpa using u
  have t:(D.gj 2).eval x=0:=by
   have u:=congrArg (fun p:K[X]=>p.eval x) (uk2 s 2)
   rw[derivative_mul] at u
   change ((D.gj 2).derivative*s.R+D.gj 2*s.R.derivative).eval x=
    (delta s*((D.Pj 2).comp (X^2))).eval x at u
   rw[eval_add,eval_mul,rz,mul_zero,zero_add,eval_mul,eval_mul,dz,zero_mul] at u
   exact (mul_eq_zero.mp u).resolve_right rn
  have y:=f.IEX j kj m (dvd_iff_isRoot.mpr t)
  omega
 have gd:l∣loc (ueL s):=BYm _ _ hi
 have gn:¬ l∣loc (off s):=by
  intro od
  have d:l^2∣LY:=by
   rw[C6C s,pow_two]
   exact mul_dvd_mul (dvd_mul_of_dvd_right od _) gd
  obtain ⟨P,e⟩:=d
  have u:=f.md
  rw[e,derivative_mul,uc9,zero_mul,zero_add] at u
  have pc:=congrArg (fun p:K[X]=>p.eval x) u
  simp[l,Ne.symm f.mn] at pc
 have si:l^8∣(f.p^2+f.q*f.r)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2]
  exact MrO _ _ _ _ _ m.1 m.2
 have tf:l^4∣f.p^2+f.q*f.r:=by
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp
   (by rw[<-pow_mul];exact si)
 rw[f.ck] at tf
 have cp1:IsCoprime l (delta s):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  (fun h=>dz (dvd_iff_isRoot.mp h))
 have cp2:IsCoprime l (loc (off s)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr gn
 rw[show delta s*loc (ueL s)^2*loc (off s)^4*f.C0=
   (delta s*loc (off s)^4)*(loc (ueL s)^2*f.C0) by ring] at tf
 have df:=((cp1.mul_right cp2.pow_right).pow_left).dvd_of_dvd_mul_left tf
 apply Pc4 f j one
 refine f.u8i (u:=2) x f.md ?_ (ujw j)
 rw[C6C s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right df _
theorem SFv (j:I) (P Q:L[X]):
 form (Push.AHN W₀ H₀ h₀ (some (jJ j))) 4 P Q=
 CUK j (D.gj 2)*P^4+CUK j (D.gj 1)*P^2*Q^2+CUK j (D.gj 0)*Q^4:=by
 rw[u5q]
 norm_num[form,Finset.sum_range_succ,coeff_C_mul,coeff_X_pow,coeff_C]
 <;>ring
theorem SFu (j:I) (P Q:L[X]):
 let u:=fun k=>CUK j (D.gj k).derivative*P+CUK j ((D.Pj k).comp (X^2))*Q
 form ((D.f0.map μ).map (AHX (jJ j))) 5 P Q=u 2*P^4+u 1*P^2*Q^2+u 0*Q^4:=by
 intro u
 unfold u
 rw[D.uwq,Fin.sum_univ_three]
 simp only[form,Finset.sum_range_succ,coeff_map,coeff_add,coeff_C_mul_X_pow,ulj,
   CUK,RingHom.comp_apply]
 norm_num<;>ring
theorem M8M (j:I) (kj:2<=D.k j) (m:utl D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2)
 (P Q:L[X]) (qe:Q.eval 0≠0) (UZ:P.eval 0=ι (D.y j)*Q.eval 0)
 (H:X^5∣form (Push.AHN W₀ H₀ h₀ (some (jJ j))) 4 P Q)
 (F:X^5∣form ((D.f0.map μ).map (AHX (jJ j))) 5 P Q):False:=by
 let τ:=CUK j
 let G:=fun k=>τ (D.gj k)
 let B:=fun k=>τ (D.gj k).derivative
 let M:=fun k=>τ ((D.Pj k).comp (X^2))
 let J:=fun k=>B k*P+M k*Q
 let U:=τ s.R*Q+τ (delta s)*P
 let ξ:=loc (ueL s)^2*loc (off s)^4*f.C0
 have sy (k:Fin 3):B k*τ s.R+G k*τ s.R.derivative=τ (delta s)*M k:=by
  have d:=uk2 s k
  rw[derivative_mul] at d
  simpa only [B,G,M,delta,_root_.map_add,_root_.map_mul] using congrArg τ d
 have br (i k:Fin 3) (z:K[X]) (sq:z^2=(D.gj i*D.gj k).derivative):
    (τ z)^2*U=τ (delta s)*(G i*J k+G k*J i):=by
  rw[<-_root_.map_pow,sq,derivative_mul,_root_.map_add,_root_.map_mul,_root_.map_mul]
  exact uAYp.bracket (sy i) (sy k) P Q
 have ck:(τ f.p)^2+τ f.q*τ f.r=τ (delta s)*τ ξ:=by
  unfold ξ
  simpa only [_root_.map_add,_root_.map_mul,_root_.map_pow,mul_assoc] using congrArg τ f.ck
 obtain ⟨hd,hm⟩:=Pcz j kj m
 have mm:X^2∣J 1:=dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hm _)
 rw[SFv] at H
 rw[SFu] at F
 have nine:=uAYp.Bjj P Q X (S23 j (uiH s))
   (br 2 0 _ f.p2) (br 2 1 _ f.q2) (br 1 0 _ f.r2) ck
   ((uxO j _ _).mpr m.1) mm H F
 have un:U.eval 0≠0:=by
  have nn:ι (s.Cxv j)≠0:=(_root_.map_ne_zero_iff ι ι.injective).mpr (M1j f j kj m one)
  have eq:U.eval 0=ι (s.Cxv j)*Q.eval 0:=by
   unfold U τ
   rw[eval_add,eval_mul,eval_mul,M6Y,M6Y,UZ,Cxv,delta,eval_comp,eval_pow,eval_X,
    _root_.map_add,_root_.map_mul]
   ring
  rw[eq];exact mul_ne_zero nn qe
 have cp:IsCoprime X (U*Q^4):=by
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_pow]
  exact mul_ne_zero un (pow_ne_zero _ qe)
 rw[mul_assoc,mul_pow] at nine
 have raw:(X-C (BinaryIRSProfile.domain j))^9∣ξ^2:=by
  rw[<-uxO,_root_.map_pow]
  exact cp.pow.dvd_of_dvd_mul_right nine
 have tail:(X-C (BinaryIRSProfile.domain j))^1∣f.C0^2:=by
  refine f.u8i (u:=8) _ f.md ?_ (ujw j)
  apply dvd_trans raw
  rw[C6C s]
  exact ⟨loc (low D)^8*loc (ueL s)^4,by unfold ξ;ring⟩
 rw[pow_one] at tail
 have oo:j∈off s:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj,?_⟩
  intro on
  exact M1j f j kj m one (Finset.mem_filter.mp on).2
 have ee:=(BYm _ _ oo).trans (Yx.AUq.ATM.AeS.u1a.Eq6 f)
 have v:=f.CqJ j 3 (by rw[show (3:ℕ)=1+2 from rfl,pow_add,pow_one];exact mul_dvd_mul ee (pow_dvd_pow_of_dvd ((prime_X_sub_C _).dvd_of_dvd_pow tail) 2))
 omega
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:AEP (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem CC9.Foq [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h f B:L[X][X]} {e g:ℕ} {P Q:I->L[X]}
  {a p:I->ℕ} {x:L} (v:CC9 h B e P Q a p x g)
  (he:e<=15)
  (pr:h.map (evalRingHom 0)≠0) (no:∀U V:L[X],V.eval 0≠0->U.eval 0=x*V.eval 0->
   X^5∣form h 4 U V->X^5∣form f 5 U V->False)
  {A₄ A8U AmG r:L[X]}
  (src:h=C A₄*X^4+C A8U*X^2+C AmG)
  (b0:X^2∣A8U) (h0:X^4∣h.eval (C x))
  (fd:f.natDegree<=5) (rk:X^(2*g)∣r)
  (y:I->FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (Abh:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g<=51/10:=by
 have tr:=CiN (w:=4) v.hd v.UZ (EsG src pr x)
 by_cases gh:1<g
 .have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
   rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  refine GBj (v.repair (u:=0) (c:=0+1) (fun _=>pr) tr (fun _=>rfl) ?_)
    (by omega) v.vK he (by norm_num) (.inr (.inl gh))
  intro _
  simp only[EWY,pow_zero,map_one,one_mul]
  exact LK1 N x P Q a v.hd.le fd v.bd v.vK v.qn v.pq
   y ye slo Abh (by omega) rk kh
 have bd:∀i,p i=1→a i<=4:=by
  intro i UZ
  have h0:(P i).eval 0=x*(Q i).eval 0:=by
   by_contra KG
   simp only[v.UZ i,if_neg KG] at UZ
   contradiction
  have qe:(Q i).eval 0≠0:=by
   intro z
   rw[z,mul_zero] at h0
   exact (v.pq i).elim (fun u=>u h0) (fun u=>u z)
  by_contra! hi
  have hh:X^5∣form h 4 (P i) (Q i):=by
   rw[v.eq i] at hi
   apply dvd_trans (pow_dvd_pow _ (Nat.succ_le_of_lt hi))
   simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  apply no _ _ qe h0 hh
  apply DnX (v.qn i) (ye i) fd
  rw[slo i]
  have yf:=(Ep6 (v.pq i) h0 (ye i)).1
  have RA:=DPk (h:=h) (k:=5) qe (v.qn i) (ye i) v.hd.le hh
  have pp:=RA.mul (usU N yf).1
  exact pp
 exact Rty (v.repair (fun _=>pr) tr (fun _=>rfl) (by omega)) bd v.vK he (by omega)
  (M5W N src b0 h0 pr fd v.hd.le v.pq ye slo v.UZ)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open Yx (Ams uig)
set_option maxHeartbeats 1800000
include NL in
private theorem GSk (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
  {s:Ra D} (f:Yx s) (j:I) (hj:2<=D.k j)
  (small:utl D j/\(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2):
  t.uk6 (some (jJ j))<=23/4:=by
  obtain ⟨m,one⟩:=small
  letI:Nonempty (↥t.ABT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (jJ j)
  have b:=t.HC3 NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=CQ8 b.hn
  have dz:d=0:=by
   by_contra nz
   have hh:=f.IEX j hj m ((dvd_pow_self _ nz).trans (E13 j fac 2))
   omega
  subst d
  rw[pow_zero,map_one,one_mul] at fac
  rw[<-fac] at pr
  obtain ⟨rk,y,ye,sl,Abh⟩:=t.frame.E10 (jJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=(IFG (D:=D) (ix:=ix) j).mpr m
  have q:=b.Foq NL t.PI.high pr (M8M (ix:=ix) f j hj m one) (u5q j)
    b0 h0 (natDegree_map_le.trans t.ct.fc) rk y ye sl Abh
  rw [t.FXL j hj]
  exact q.trans (by norm_num)
include NL in
theorem JtW (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
  {s:Ra D} (f:Yx s) (j:I) (hj:2<=D.k j):
  t.uk6 (some (jJ j))<=
   BF7 t.PI.e*(if j∈AYU D then (1:ℝ) else 0)+
   Ams t.PI.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3<=D.k j then 1 else 0))+
    (if t.PI.e=14 then 182/5 else 37)*(if 3<=D.k j then 1 else 0):=by
  by_cases small:utl D j/\(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2
  case neg=>
   have u:=t.JrF NL clear f j hj
   rw[uig,if_neg small,add_zero] at u
   exact u
  obtain ⟨m,one⟩:=small
  have K4:¬3<=D.k j:=by
   intro KG
   have hh:=f.CqJ j 11
    ((pow_dvd_pow_of_dvd (BYm j (uhr.Bj6 D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ j,KG⟩)) _).trans (uhr.EGh f))
   omega
  have q:=t.GSk NL clear f j hj ⟨m,one⟩
  have mn:1<=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by
   refine f.CqJ j 1 ?_
   rw[pow_one]
   by_cases os:j∈off s
   .exact dvd_mul_of_dvd_left ((BYm _ _ os).trans (Yx.AUq.ATM.AeS.u1a.Eq6 f)) _
   have inc:j∈FW7 s:=Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨by
    by_contra nf
    exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,m⟩
   exact (BYm _ _ inc).trans f.uAZy
  have K6:(1:ℝ)<=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by exact_mod_cast mn
  rw[if_neg K4]
  refine q.trans ?_
  have nn:=u80 t.PI.high
  have cn:0<=BF7 t.PI.e*(if j∈AYU D then (1:ℝ) else 0):=mul_nonneg nn (by split<;>norm_num)
  rw[mul_zero,sub_zero,mul_zero,add_zero]
  apply le_trans _ (le_add_of_nonneg_left cn)
  unfold Ams
  split_ifs<;>linarith only[K6]
include NL in
theorem TGp (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
  {s:Ra D} (f:Yx s) (j:I) (hj:2<=D.k j) (e:t.PI.e=14):
  let k:ℕ:=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j)
  let q:ℕ:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
  t.uk6 (some (jJ j))<=(156:ℝ)/25*((q:ℝ)-11*(if 3<=D.k j then 1 else 0))+
    (182:ℝ)/5*(if 3<=D.k j then 1 else 0)+(189:ℝ)/200*((k-k%2:ℕ):ℝ):=by
  intro k q
  have kc:0<=((k-k%2:ℕ):ℝ):=Nat.cast_nonneg _
  by_cases pk:3<=D.k j
  .have first:=t.JtW NL clear f j hj
   have m:11<=q:=f.CqJ j 11
    ((pow_dvd_pow_of_dvd (BYm j (uhr.Bj6 D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.EGh f))
   have mr:(11:ℝ)<=q:=by exact_mod_cast m
   obtain ⟨d,div,MO⟩:=t.K2 NL clear j hj
   have one:d<=1:=by
    rw[<-HDU t.ct j (by have:=t.Kw j;omega)]
    exact (le_rootMultiplicity_iff D.ucc).mpr (div 2)
   rcases show d=0\/d=1 by omega with rfl|rfl<;>
    rw[if_pos pk]<;>norm_num[e,pk,Ba8,BF7] at MO ⊢<;>
    split_ifs at MO<;>linarith only[MO,mr,kc]
  rw[if_neg pk]
  norm_num only[Nat.cast_zero,mul_zero,sub_zero,add_zero]
  by_cases small:utl D j/\q<=2
  .have MO:=t.GSk NL clear f j hj small
   have mn:1<=q:=by
    refine f.CqJ j 1 ?_
    rw[pow_one]
    by_cases os:j∈off s
    .exact dvd_mul_of_dvd_left ((BYm _ _ os).trans (Yx.AUq.ATM.AeS.u1a.Eq6 f)) _
    have inc:j∈FW7 s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,small.1⟩
    exact (BYm _ _ inc).trans f.uAZy
   have mr:(1:ℝ)<=q:=by exact_mod_cast mn
   linarith only[MO,mr,kc]
  obtain ⟨d,div,MO⟩:=t.K2 NL clear j hj
  have nn:0<=(q:ℝ):=Nat.cast_nonneg _
  by_cases marks:utl D j
  case neg=>
   norm_num[e,BF7,marks] at MO
   linarith only[MO,nn,kc]
  have three:3<=q:=by by_contra! lt;exact small ⟨marks,by omega⟩
  have qr:(3:ℝ)<=q:=by exact_mod_cast three
  by_cases dz:d=0
  .subst d
   norm_num[e,BF7,marks,Ba8] at MO
   linarith only[MO,qr,kc]
  have kd:d<=k:=(le_rootMultiplicity_iff D.ucc).mpr (div 2)
  have qd:3*d<=q:=f.HXK j hj marks d div
  have qdr:3*(d:ℝ)<=q:=by exact_mod_cast qd
  rcases eq_or_lt_of_le (Nat.one_le_of_lt (Nat.pos_of_ne_zero dz)) with de|de
  .subst d
   norm_num [e,BF7,marks,pk,Ba8] at MO
   norm_num at qdr
   linarith only[MO,qr,kc]
  have kk:2*d<=3*(k-k%2):=by omega
  have kr:2*(d:ℝ)<=3*((k-k%2:ℕ):ℝ):=by exact_mod_cast kk
  have db:(2:ℝ)<=d:=by exact_mod_cast (by omega:2<=d)
  have out:t.uk6 (some (jJ j))<=(387:ℝ)/20*d:=by
   norm_num[e,BF7,marks,pk,Ba8,dz,show d≠1 by omega] at MO
   split_ifs at MO<;>linarith only[MO,db]
  linarith only[out,qdr,kr]
include NL in
theorem OUX (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
  {s:Ra D} (f:Yx s) (j:I) (hj:2<=D.k j) (e:t.PI.e=13):
  let q:ℕ:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
  t.uk6 (some (jJ j))<=(23/4)*((q:ℝ)-11*(if 3<=D.k j then 1 else 0))+
    36*(if 3<=D.k j then 1 else 0):=by
  intro q
  obtain ⟨d,div,MO⟩:=t.K2 NL clear j hj
  have hd:0<=(d:ℝ):=Nat.cast_nonneg _
  by_cases pk:3<=D.k j
  .have m:11<=q:=f.CqJ j 11
    ((pow_dvd_pow_of_dvd (BYm j (uhr.Bj6 D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.EGh f))
   have mr:(11:ℝ)<=q:=by exact_mod_cast m
   have one:d<=1:=by
    rw[<-HDU t.ct j (by have:=t.Kw j;omega)]
    exact (le_rootMultiplicity_iff D.ucc).mpr (div 2)
   rcases show d=0\/d=1 by omega with rfl|rfl<;>
    rw[if_pos pk]<;>norm_num[e,pk,Ba8,BF7] at MO ⊢<;>
    split_ifs at MO<;>linarith only[MO,mr]
  rw[if_neg pk]
  norm_num only[Nat.cast_zero,mul_zero,sub_zero,add_zero]
  have nonneg:0<=(q:ℝ):=Nat.cast_nonneg _
  by_cases mt:utl D j
  case neg=>
   simp only[if_neg mt,add_zero] at MO
   have nonpos:(if 0<d then BF7 t.PI.e else 0)=0:=by simp[e,BF7]
   rw[nonpos] at MO
   linarith only[MO,nonneg]
  by_cases dz:d=0
  .subst d
   by_cases qs:q<=2
   .have KX:=t.GSk NL clear f j hj ⟨mt,qs⟩
    have mn:1<=q:=by
     refine f.CqJ j 1 ?_
     rw[pow_one]
     by_cases os:j∈off s
     .exact dvd_mul_of_dvd_left ((BYm _ _ os).trans (Yx.AUq.ATM.AeS.u1a.Eq6 f)) _
     have inc:j∈FW7 s:=Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by
      by_contra nf
      exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,mt⟩
     exact (BYm _ _ inc).trans f.uAZy
    have mr:(1:ℝ)<=q:=by exact_mod_cast mn
    linarith only[KX,mr]
   have mr:(3:ℝ)<=q:=by exact_mod_cast (by omega:3<=q)
   norm_num[e,mt,Ba8] at MO
   linarith only[MO,mr]
  have lo:3*d<=q:=f.HXK j hj mt d div
  have lr:3*(d:ℝ)<=q:=by exact_mod_cast lo
  have pos:(0:ℝ)<d:=by exact_mod_cast Nat.pos_of_ne_zero dz
  by_cases one:d=1
  .subst d
   norm_num[e,mt,pk,Ba8,BF7] at MO
   have lower:(3:ℝ)<=q:=by exact_mod_cast (by omega:3<=q)
   linarith only[MO,lower]
  by_cases deep:GBk D j d
  .norm_num[e,mt,pk,Ba8,BF7,dz,one,deep,Nat.pos_of_ne_zero dz] at MO
   linarith only[MO,lr]
  by_cases two:d=2
  .subst d
   norm_num[e,mt,pk,Ba8,BF7,deep] at MO
   have lower:(6:ℝ)<=q:=by exact_mod_cast (by omega:6<=q)
   linarith only[MO,lower]
  norm_num[e,mt,pk,Ba8,BF7,dz,one,two,deep,Nat.pos_of_ne_zero dz] at MO
  linarith only[MO,lr]
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexSingle60
section UnitFlexLowSingle60
section EarlierProof
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:AEP (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e APg g w c:ℕ} {P Q:I->L[X]}
  {a p:I->ℕ} {x:L} {z:ℝ}
theorem S2U {F:Nd L} (low:X^2∣F.coeff 1)
 (KG:¬ucD.AE8 F 3):
 ¬X^3∣F.eval 0 \/¬X^3∣F.eval X:=by
 by_contra! z
 have zz:X^3∣F.coeff 0:=by simpa [coeff_zero_eq_eval_zero] using z.1
 have aux (p:Nd L):p.divX.eval X*X+p.coeff 0=p.eval X:=by
  simpa only[eval_add,eval_C,eval_mul,eval_X] using congrArg (fun b:Nd L=>b.eval X) (divX_mul_X_add p)
 have eq:F.eval X=F.divX.divX.divX.eval X*X^3+F.coeff 2*X^2+F.coeff 1*X+F.coeff 0:=by
  rw[<-aux F,<-aux F.divX,<-aux F.divX.divX]
  norm_num only[coeff_divX]
  ring
 have box:=z.2
 rw[eq] at box
 have one:X^3∣F.coeff 1*X:=by
  rw[show (3:ℕ)=2+1 by decide,pow_add,pow_one]
  exact mul_dvd_mul low dvd_rfl
 have tj:X^3∣F.coeff 2*X^2:=by
  exact (dvd_add_right (dvd_mul_left _ _)).mp ((dvd_add_left one).mp ((dvd_add_left zz).mp box))
 rw[show (3:ℕ)=1+2 by decide,pow_add] at tj
 have tl:X^1∣F.coeff 2:=(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp tj
 apply KG
 intro i j e
 have j2:j<=2:=by omega
 interval_cases j
 .exact X_pow_dvd_iff.mp zz i (by omega)
 .exact X_pow_dvd_iff.mp low i (by omega)
 .exact X_pow_dvd_iff.mp tl i (by omega)
theorem M6e (fd:f.natDegree<=5)
 (UZ:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (KG:¬ucD.AE8 (f.comp (C (C x)+X)) 3)
 (fc:X^2∣(f.comp (C (C x)+X)).coeff 1):ABt f 5 P Q p 2:=by
 have choose:∃T:L[X],T.eval 0=x/\¬X^3∣f.eval T:=by
  rcases S2U fc KG with l|r
  .refine ⟨C x,eval_C,?_⟩
   simpa only[eval_comp,eval_add,eval_C,eval_X,add_zero] using l
  refine ⟨C x+X,by simp,?_⟩
  simpa only[eval_comp,eval_add,eval_C,eval_X] using r
 obtain ⟨T,te,no⟩:=choose
 right
 refine ⟨T,?_,?_,by rw[te];exact UZ⟩
 .rw[Dm3 _ _ _ fd]
  intro h;exact no (h ▸ dvd_zero _)
 rw[Dm3 _ _ _ fd]
 have nn:f.eval T≠0:=by intro h;exact no (h ▸ dvd_zero _)
 by_contra! h
 apply no
 simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 3<=(f.eval T).rootMultiplicity 0 by omega)
theorem SPR [Infinite L] (r:Bjt h B e P Q a p w 0 0 0)
 (sh:uwB P Q p) (fd:f.natDegree<=5)
 (KX:∀i,X^(a i)∣form f 5 (P i) (Q i)) (tr:ABt f 5 P Q p 2)
 (alt:(∃i,p i=1/\a i<=3)\/(GAw P Q p/\ ∀i,p i=1->4<=a i)):
 uqx h B e P Q a p 0<=uiI e:=by
 have Kw (i:I):3*a i+0+0*p i<=AW3 a p 0 0 i:=by unfold AW3 AzB;omega
 have pm (i:I):2*p i<=AW3 a p 0 0 i:=by unfold AW3 AzB;omega
 have data:AqX h B 4 e P Q a a (AW3 a p 0 0):=by
  have oY:BQo a p 0 0=a:=by funext i;simp[BQo]
  simpa only [oY,pow_zero,map_one,one_mul] using r.inputs Kw
 rcases alt with sm|⟨th,Avx⟩
 .have q:=data.Mwh pm sh sm r.AUK (ue3 e) (ueJ e/Fintype.card I)
    (by unfold ue3;split_ifs<;>norm_num)
  have MO:3*(ue3 e)^2*((1:ℝ)/2)+6*ue3 e*(3/2)<=uiI e:=by
   unfold ue3 uiI;split_ifs<;>norm_num
  norm_num[uqx] at q ⊢
  linarith only[q,MO]
 have pm3(i:I):3*p i<=AW3 a p 0 0 i:=by
  have h:p i=0\/p i=1:=by
   rcases tr with h|⟨_,_,_,e⟩
   .exact .inl (h i)
   rw[e];split<;>simp
  have:=Avx i
  unfold AW3 AzB
  omega
 have q:=data.Rd5 pm3 th r.AUK fd KX tr (ue3 e) (ueJ e/Fintype.card I)
  (by unfold ue3;split_ifs<;>norm_num)
 have MO:3*(ue3 e)^2*((1:ℝ)/3)+6*ue3 e*2<=uiI e:=by
  unfold ue3 uiI;split_ifs<;>norm_num
 norm_num[uqx] at q ⊢
 linarith only[q,MO]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end EarlierProof
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:AEP (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e APg g w c:ℕ} {P Q:I->L[X]}
  {a p:I->ℕ} {x:L} {z:ℝ}
include N in
theorem CC9.uCWB [Nonempty I] [Infinite L] (v:CC9 h B e P Q a p x g)
  (he:e<=15)
  (fac:h=C (X^APg)*H) (pr:H.map (evalRingHom 0)≠0)
  {A₄ A8U AmG r:L[X]}
  (src:h=C A₄*X^4+C A8U*X^2+C AmG)
  (ex:¬ucD.AE8 (f.comp (C (C x)+X)) 3\/¬ucD.AE8 (h.comp (C (C x)+X)) 3)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
  (fd:f.natDegree<=5) (fp:0<APg→f.map (evalRingHom 0)≠0)
  (cl:0<APg->∀i,(Q i).eval 0≠0) (rk:X^(2*g)∣r) (nz:g=0 ->(r.eval 0) ≠ 0)
  (y:I->FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (Abh:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (APv:ℝ) (Pc:e=14->APv=0) (RA:APv=0\/APv=1/\A₄.eval 0=0/\(B.coeff e).eval 0=0/\∀i,(Q i).eval 0≠0):
  uqx h B e P Q a p g+APv<=uiI e+(0:ℝ)+
   (if e=13 then (69:ℝ)/4 else if e=14 then 81/5 else 27)*APg:=by
 obtain ⟨v',eq,_⟩:=v.toCjw.reduce fac
 have unique:=SEX N src ex fe v.pq ye slo v.UZ
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have fa(hd:0<APg)(i:I):X^(a i)∣form f 5 (P i) (Q i):=by
  have qe:=cl hd i
  have yf:high 0 (y i):=Bx9 qe (by rw[ye i];exact high.basic _)
  apply DnX (v.qn i) (ye i) fd
  rw[slo i]
  have RA:=DPk (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=RA.mul (usU N yf).1
  exact pp
 have nn:(0:ℝ)<=0:=le_rfl
 have lift (MO:uqx h B e P Q a p g<=unT e+(0:ℝ)+
      (if e=13 then (69:ℝ)/4 else if e=14 then 81/5 else 27)*APg):
    uqx h B e P Q a p g+APv<=uiI e+(0:ℝ)+
      (if e=13 then (69:ℝ)/4 else if e=14 then 81/5 else 27)*APg:=by
   have r1:APv<=1:=by rcases RA with u|⟨u,_⟩<;>rw[u]<;>norm_num
   have rz:APv<=(if e=14 then (0:ℝ) else 1):=by split;exact (Pc ‹_›).le;exact r1
   unfold uiI unT at*
   split_ifs at* <;>linarith only[MO,r1,rz]
 by_cases lo:0<APg
 .apply lift
  by_cases cc:X^3∣h.eval (C x)
  .have bb:X∣A8U:=by
    have h2:h.coeff 2=A8U:=by rw[src];simp[coeff_C_mul,coeff_X_pow]
    rw[<-h2,fac,coeff_C_mul]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ lo.ne') _
   have ho:=A90 x src bb cc
   have fc:X^2∣(f.comp (C (C x)+X)).coeff 1:=by
    rw[fe,X_pow_dvd_iff]
    intro i hi
    rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
   have via:=M6e (P:=P) (Q:=Q) (x:=x) (f:=f) fd v.UZ (ex.resolve_right (fun no=>no ho)) fc
   exact v.uAGP he fac pr (CiN (w:=4) v'.hd v.UZ (EsG (GBi src fac) pr x))
    (.inl lo) nn (ρ:=1/2) (.inr (.inr ⟨rfl,rfl,unique bb cc⟩)) fd fp (fun _=>fa lo) (fun _=>via)
  have no:¬X^2∣H.eval (C x):=by
   intro k
   apply cc
   rw[fac,eval_mul,eval_C,show (3:ℕ)=1+2 by decide,pow_add]
   exact mul_dvd_mul (pow_dvd_pow _ lo) k
  exact v.uAGP he fac pr (CiN (w:=1) v'.hd v.UZ ⟨C x,eval_C,no⟩)
   (.inl lo) nn (ρ:=1) (.inl ⟨rfl,rfl⟩) fd fp (fun _=>fa lo) (by intro h;omega)
 have dz:APg=0:=by omega
 subst APg
 have oY:h=H:=by simpa using fac
 subst H
 have base:unT e<=unT e+(0:ℝ)+(if e=13 then (69:ℝ)/4 else if e=14 then 81/5 else 27)*(0:ℕ):=by
  rw[Nat.cast_zero,mul_zero,add_zero]
  exact le_add_of_le_of_nonneg le_rfl nn
 by_cases two:X^2∣h.eval (C x)
 case neg=>
  apply lift
  have tr:=CiN (w:=1) v.hd v.UZ ⟨C x,eval_C,two⟩
  rcases Nat.eq_zero_or_pos g with rfl|gg
  .exact (SPA (v.repair (fun _=>pr) tr (fun _=>rfl) (by omega))).trans base
  exact v.uAGP he fac pr tr (.inr gg) nn (ρ:=1) (.inl ⟨rfl,rfl⟩) fd fp (by intro h;omega) (by intro;omega)
 by_cases thick:X∣A8U/\X^3∣h.eval (C x)
 case neg=>
  have s:∃T:L[X],T.eval 0=x/\¬X^3∣h.eval T:=by
   by_cases e:X^3∣h.eval (C x)
   .exact Swn src (fun w=>thick ⟨w.1,e⟩)
   exact ⟨C x,eval_C,e⟩
  have fan:=Swh N src two thick fe fd v.hd.le v.pq ye slo v.UZ
  have tr:=CiN (w:=2) v.hd v.UZ s
  rcases Nat.eq_zero_or_pos g with rfl|gg
  .have rr:Bjt h B e P Q a p 2 0 0 0:=v.repair (fun _=>pr) tr (fun _=>rfl) (by omega)
   by_cases lb:∀i,p i=1→a i<=2
   .apply lift
    refine le_trans ?_ base
    obtain ⟨S,c,k⟩:=fan
    exact SPS rr ⟨S,c,k⟩ lb
   push Not at lb
   obtain ⟨i,ip,hi⟩:=lb
   have qn:(Q i).eval 0≠0:=by
    have UZ:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[v.UZ,ne] at ip
    rcases v.pq i with t|t
    .exact right_ne_zero_of_mul (UZ ▸ t)
    exact t
   have B5P:high 3 (V(y i) h):=(DPk (h:=h) (k:=a i) qn (v.qn i) (ye i) v.hd.le (kh i)).down hi
   have K3:=Swi N src two thick fe fd v.hd.le v.pq ye slo v.UZ ⟨i,ip,B5P⟩
   have At3:uqx h B e P Q a p 0+APv<=uiI e:=by
    by_cases small:e=13
    .subst e
     have FpV (k:I) (kp:p k=1) (n:ℕ) (lb:n<=a k):high n (V(y k) h):=by
      have q:(Q k).eval 0≠0:=by
       have UZ:(P k).eval 0=x*(Q k).eval 0:=by by_contra ne;simp[v.UZ,ne] at kp
       rcases v.pq k with t|t
       .exact right_ne_zero_of_mul (UZ ▸ t)
       exact t
      exact (DPk (h:=h) (k:=a k) q (v.qn k) (ye k) v.hd.le (kh k)).down lb
     have r:=SVq N rr src two thick fe fe3 fe5 fd v.hd.le v.pq ye slo v.UZ ⟨i,ip,B5P⟩ FpV (nz rfl) Abh
      (ueJ 13/Fintype.card I) APv (by
       rcases RA with eq|⟨eq,lo,hi,qu⟩
       .exact .inl eq
       exact .inr ⟨eq,pr,by rw[src];simp[coeff_C_mul,coeff_X_pow,lo],hi,qu⟩)
     norm_num [uqx,uiI,ue3] at r ⊢
     linarith only[r]
    have AAO:2*(ue3 e)^2+12*ue3 e<=uiI e:=by
     simp [ue3,uiI,small];split_ifs<;>norm_num
    rcases RA with RA|⟨rfl,low,top,qu⟩
    .rw[RA,add_zero]
     exact SPV (F:=uiI e) (W:=2) rr (by decide) K3
      (.inr (.inr (.inr rfl))) (.inl (by norm_num))
      (by linarith only[AAO])
    let M:=AW3 a p 0 0
    have Kw (j:I):3*a j+2*0+0*p j<=M j:=by unfold M AW3 AzB;omega
    have pm (j:I):2*p j<=M j:=by unfold M AW3 AzB;omega
    have data:AqX h B 4 e P Q a a M:=by
     have oY:BQo a p 0 0=a:=by funext j;simp[BQo]
     simpa only [oY,pow_zero,map_one,one_mul] using rr.inputs Kw
    have DgM:(h.coeff 4).eval 0=0:=by rw[src];simp[coeff_C_mul,coeff_X_pow,low]
    have MO:=data.S2D pm K3 tr (c:=0) (V:=0) (fun j=>by simp)
     (by omega) v.hd pr DgM top qu (ue3 e) (ueJ e/Fintype.card I)
     (by unfold ue3;split_ifs<;>norm_num)
    norm_num [uqx,M] at MO ⊢
    linarith only[MO,AAO]
   exact At3.trans (by rw[Nat.cast_zero,mul_zero,add_zero];linarith only[nn])
  apply lift
  exact v.uAGP he fac pr tr (.inr gg) nn (ρ:=3/4) (.inr (.inl ⟨rfl,rfl,rfl,fan⟩)) fd fp (by intro h;omega) (by intro;omega)
 have ne:A₄.eval 0≠0:=by
  intro a4
  apply pr
  have a2:A8U.eval 0=0:=by simpa only[X_dvd_iff,coeff_zero_eq_eval_zero] using thick.1
  have a0:=thick.2
  have h0:X∣h.eval (C x):=(dvd_pow_self _ (by decide:3≠0)).trans a0
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
  simp [a4,a2] at h0
  simp [src,a4,a2,h0]
 have lift':unT e<=uiI e:=by unfold unT uiI;split_ifs<;>norm_num
 have r0:APv=0:=RA.resolve_right (fun h=>ne h.2.1)
 rw[r0,add_zero]
 have sh:=unique thick.1 thick.2
 have tr:=CiN (w:=4) v.hd v.UZ (EsG src pr x)
 have ho:=A90 x src thick.1 thick.2
 have fc:X^2∣(f.comp (C (C x)+X)).coeff 1:=by
  rw[fe,X_pow_dvd_iff]
  intro i hi
  rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
 have tf:=M6e (P:=P) (Q:=Q) (x:=x) (f:=f) fd v.UZ (ex.resolve_right (fun no=>no ho)) fc
 have fa' (i:I):X^(a i)∣form f 5 (P i) (Q i):=by
  by_cases qi:(Q i).eval 0=0
  .have pn:=(v.pq i).resolve_right (not_not.mpr qi)
   have nn:(form h 4 (P i) (Q i)).eval 0≠0:=by
    rw[Ihx h 4 _ _ _ qi,show h.coeff 4=A₄ by rw[src];simp[coeff_C_mul,coeff_X_pow]]
    exact mul_ne_zero ne (pow_ne_zero _ pn)
   have zero:a i=0:=(v.eq i).trans (rootMultiplicity_eq_zero (p:=form h 4 (P i) (Q i)) (x:=(0:L)) nn)
   rw[zero,pow_zero]
   exact one_dvd _
  apply DnX (v.qn i) (ye i) fd
  rw[slo i]
  have yf:high 0 (y i):=Bx9 qi (by rw[ye i];exact high.basic _)
  have RA:=DPk (h:=h) (k:=a i) qi (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=RA.mul (usU N yf).1
  exact pp
 rcases Nat.eq_zero_or_pos g with rfl|gg
 .have rr:Bjt h B e P Q a p 4 (2*0) 0 0:=v.repair (u:=0) (c:=0) (fun _=>pr) tr (fun _=>rfl) (by omega)
  have alt:(∃i,p i=1/\a i<=3)\/(GAw P Q p/\ ∀i,p i=1->4<=a i):=by
   by_cases sm:∃i,p i=1/\a i<=3
   .exact .inl sm
   have Avx:∀i,p i=1->4<=a i:=by
    intro i hi
    exact by have q:¬a i<=3:=fun h=>sm ⟨i,hi,h⟩;omega
   exact .inr ⟨v.uDyt N src (ex.resolve_right (fun no=>no ho)) thick.1 fe fe3 fe5 fd fc ye slo kh sh Avx,Avx⟩
  refine (SPR rr sh fd fa' tf alt).trans ?_
  simp only[Nat.cast_zero,mul_zero,add_zero]
  exact le_rfl
 have core:=v.uAGP he fac pr tr (.inr gg) nn (ρ:=1/2) (.inr (.inr ⟨rfl,rfl,sh⟩))
   fd fp (fun _=>fa') (fun _=>tf)
 exact le_trans core (by gcongr)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'->L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
set_option maxHeartbeats 2000000
include NL in
theorem Jtx (j:I) (hj:D.k j=1)
  (cl:T.eval (BinaryIRSProfile.domain j)≠0)
  (APv:ℝ) (RA:APv=0\/APv=1/\(μ (D.gj 2)).eval (jJ j)=0/\t.PI.e=13/\μ (D.gj 2)∣A.coeff 13):
  ∃d:ℕ,(C (X^d):Nd L)∣Push.AHN W₀ H₀ h₀ (some (jJ j))/\
   t.uk6 (some (jJ j))+APv<=uiI t.PI.e+
    (if t.PI.e=13 then (69:ℝ)/4 else if t.PI.e=14 then 81/5 else 27)*d:=by
  letI:Nonempty (↥t.ABT):=Finset.card_pos.mp
   (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (jJ j)
  have b:CC9 (Push.AHN W₀ H₀ h₀ x) (Push.AHN W₀ t.PI.J A x) t.PI.e
    (up W₀ t.P t.Q x) (dn t.Q x)
    (AhP W₀ H₀ 4 h₀ t.P t.Q x)
    (Axz t.P t.Q (target D) (A7O D T) x) (ι (D.y j)) (Ayc W₀ t.PI.G a x):=by
   apply t.frame.Mtw _ _ _ t.PI.low
   .intro i
    rw[Axz,target_eq,u0n,C6H,if_pos (Or.inr ⟨hj,cl⟩)]
   intro i
   have r:=t.raw NL x i
   have tp:A51 (μ T) x=0:=by
    apply rootMultiplicity_eq_zero
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι (ι).injective).mpr cl
   rw[tp,mul_zero,pow_zero,one_mul] at r
   exact r
  obtain ⟨d,u,fac,pr⟩:=CQ8 b.hn
  obtain ⟨rk,y,ye,sl,Abh⟩:=t.frame.E10 (jJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨m,mk,_,_,one⟩:=t.ct.low j (by omega)
  have ex:¬AE8 (N47.sf D j) 3\/¬AE8 (N47.sh D j) 3:=by
   have HXe (g:Nd L) (o:AE8 g 3):AE8 g (m+1):=by
    intro i k h
    exact o i k (by omega)
   exact one.imp (fun u e=>u (HXe _ e)) (fun u e=>u (HXe _ e))
  have fe:=t.ct.fe j 0
  have fe3:=t.ct.fe j 1
  have fe5:=t.ct.fe j 2
  unfold N47.sf N47.sh at ex fe fe3 fe5
  rw[VZ,VZ,Dzs] at ex fe fe3 fe5
  have fp:0<d->((D.f0.map μ).map (AHX (jJ j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (AHX (jJ j))=C (X^d)*u:=fac
   have flat (p:Nd L):residue (VZ (jJ j) 0 p)=(p.map (AHX (jJ j))).map (evalRingHom 0):=by
    rw[VZ,Dzs,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (jJ j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have K5:0<d->∀i,(dn t.Q x i).eval 0≠0:=by
   intro hd i
   let AFb:=jJ j
   have hp:(h₀).map (AHX (jJ j))=C (X^d)*u:=fac
   have hy:(h₀).map (evalRingHom AFb)=0:=by
    unfold AFb
    rw[<-IDr,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul]
   have nh:((h₀).coeff 4).eval AFb=0:=by
    have k:=congrArg (fun q:L[X]=>q.coeff 4) hy
    simpa only [coeff_map,coe_evalRingHom,coeff_zero] using k
   have tc:(μ T).eval AFb≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι ι.injective).mpr cl
   obtain ⟨R,br,_,_,cp⟩:=t.clean i
   have rn:R.eval AFb≠0:=(EqD cp AFb).resolve_right (by rw[eval_mul,nh,zero_mul];simp)
   have bz:(R*μ T).eval AFb≠0:=by rw[eval_mul];exact mul_ne_zero rn tc
   obtain ⟨m,hm⟩:=br
   rw[hm,eval_mul] at bz
   change eval 0 (taylor AFb (t.Q i))≠0
   rw[taylor_eval,zero_add]
   exact left_ne_zero_of_mul bz
  have ev:(CUK j (D.gj 2)).eval 0=(μ (D.gj 2)).eval (jJ j):=by
   change eval 0 (taylor (jJ j) (μ (D.gj 2)))=_
   rw[taylor_eval,zero_add]
  have AD0:APv=0\/APv=1/\(CUK j (D.gj 2)).eval 0=0/\
     ((Push.AHN W₀ t.PI.J A x).coeff t.PI.e).eval 0=0/\∀i,(dn t.Q x i).eval 0≠0:=by
   rcases RA with u|⟨u,vx,he,div⟩
   .exact .inl u
   refine .inr ⟨u,ev.trans vx,?_,?_⟩
   .unfold x
    rw[Push.AHN,coeff_map,he]
    change (taylor (jJ j) _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
   intro i
   have tx:(μ T).eval (jJ j)≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι ι.injective).mpr cl
   have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
   obtain ⟨R,dv,_,_,WU⟩:=t.clean i
   have rn:R.eval (jJ j)≠0:=by
    refine (EqD WU (jJ j)).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   change eval 0 (taylor (jJ j) (t.Q i))≠0
   rw[taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have q:=b.uCWB NL t.PI.high fac pr (u5q j) ex fe fe3 fe5 (natDegree_map_le.trans t.ct.fc) fp K5 rk (by
    intro e
    rw[eval_pow]
    apply pow_ne_zero
    intro h
    have hn:(AHN W₀ t.PI.G a x).coeff 0≠0:=by
     have gd:(AHN W₀ t.PI.G a x).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_map_le.trans t.frame.Auc.gd)
     rw[<-gd]
     exact leadingCoeff_ne_zero.mpr (CWb t.frame.Auc.gn W₀ t.PI.G x).1
    exact (Nat.ne_of_gt ((rootMultiplicity_pos hn).mpr h)) e) y ye sl Abh APv (by intro u;rcases RA with x|x;exact x;have:=x.2.2.1;omega) AD0
  dsimp only[x] at q fac
  refine ⟨d,⟨u,fac⟩,?_⟩
  have H:¬2<=D.k j:=by omega
  simpa only [uk6,uqx,B9F,CW7,token,CxF,CqW,if_neg H,Nat.cast_zero,
   mul_zero,add_zero,sub_zero] using q
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexLowSingle60
