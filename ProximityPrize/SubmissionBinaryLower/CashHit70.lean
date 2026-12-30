import ProximityPrize.SubmissionBinaryLower.FlexSignal60
set_option Elab.async false
set_option linter.all false
section ProofsCashHit70
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK}(N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])}(NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
def idle70 (D:ubN):L->ℕ:=Function.extend point (fun i=>if D.k i=0 then 1 else 0) (fun _=>0)
lemma u2K (D:ubN)(i:I):
 idle70 D (point i)=if D.k i=0 then 1 else 0:=point_inj.extend_apply _ _ _
lemma u7T (D:ubN) {x:L}(a:¬∃i,point i=x):
 idle70 D x=0:=Function.extend_apply' _ _ _ a
def zero70 (D:ubN):Option L->ℕ
 | none=>0
 | some x=>idle70 D x
lemma uBQZ (V:Finset L)(a:spots⊆V):
 (∑x∈places V,(zero70 D x:ℝ))=D.n0:=by
 rw[on_grid a _ (by simp[zero70]) (fun x off=>by simp[zero70,u7T D off])]
 simp only[zero70,u2K,Nat.cast_ite,Nat.cast_one,Nat.cast_zero];rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one];unfold n0;congr 2
lemma uCbR (d:ChartNative47 D)(j:I)(l:D.k j=0)(P:K[X])(b:D.f0.eval P=D.f1.eval P*P.derivative)(c:(μ P).eval (point j)=ι (D.y j)):
 (D.f1.eval P).eval (BinaryIRSProfile.domain j)≠0:=by
 obtain ⟨m,hm,_,_,u⟩:=d.low j (by omega)
 obtain rfl:m=0:=by omega
 have a (q:BiPoly K) (eq:(q.eval P).eval (BinaryIRSProfile.domain j)=0):
   OrdinaryOrder (shiftBi (point j) (ι (D.y j)) (q.map μ)) (0+1):=by
  intro i k h;obtain rfl:i=0:=by omega
  obtain rfl:k=0:=by omega
  rw[shiftBi,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero];have e:=Polynomial.eval_map_apply (f:=evalRingHom (0:L)) (x:=compRingHom (C (point j)+X) (μ P)) (p:=(q.map μ).map (compRingHom (C (point j)+X)));simp only[coe_evalRingHom] at e
  have g:eval 0 ((C (ι (D.y j))):L[X])=eval 0 ((compRingHom (C (point j)+X)) (μ P)):=by
    rw[eval_C,coe_compRingHom,eval_comp,eval_add,eval_C,eval_X,add_zero,c]
  rw[<-coe_evalRingHom,<-Polynomial.eval_map_apply,coe_evalRingHom,g,e,
    Polynomial.eval_map_apply,Polynomial.eval_map_apply,
    coe_compRingHom,eval_comp,eval_add,eval_C,eval_X,add_zero]
  change eval (ι (BinaryIRSProfile.domain j)) ((q.eval P).map ι)=0;rw[eval_map_apply,eq,map_zero]
 intro z;exact u.elim (fun n=>n (a D.f0 (by rw[b,eval_mul,z,zero_mul]))) (fun n=>n (a D.f1 z))
lemma uCDs (a:ChartNative47 D)(P:K[X])(b:D.f0.eval P=D.f1.eval P*P.derivative)(j:I)(d:D.k j=0)(c:(μ P).eval (point j)=ι (D.y j)):
 valueG 1048575 (4*1048575+cost D) 4 (D.f1.map μ) (fun _:Unit=>μ P) (fun _=>1) (some (point j)) ()=0:=by
 unfold valueG up dn;apply rootMultiplicity_eq_zero;change eval 0 _≠0
 rw[show uni (1:L[X]).natDegree 1 (some (point j))=1 by simp[uni],form_one _ _ _
    (show (Push.chart 1048575 (4*1048575+cost D) (D.f1.map μ) (some (point j))).natDegree<=4 from
      natDegree_map_le.trans a.hc.le)]
 change eval 0 (((D.f1.map μ).map (shifted (point j))).eval (shifted (point j) (μ P)))≠0;rw[Polynomial.eval_map_apply,Polynomial.eval_map_apply];change eval 0 (taylor (point j) ((D.f1.eval P).map ι))≠0;rw[taylor_eval,zero_add,point,eval_map_apply];exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (uCbR a j d P b c)
lemma uCXk (P:K[X])(ℓ:ℕ)(b:1479061<=(uff D P 1 1).card+(ℓ+2401)):
 (1476660:ℝ)-ℓ<=∑j:I,((wage (fun _:Unit=>μ P) (fun _=>1) (target D) (marksLow D 1) (some (point j)) ():ℝ)+
 (wage (fun _:Unit=>μ P) (fun _=>1) (target D) (idle70 D) (some (point j)) ():ℝ)):=by
 let J:=uff D P 1 1;change 1479061<=J.card+(ℓ+2401) at b;have h:(1476660:ℝ)<=(J.card:ℝ)+ℓ:=by exact_mod_cast (by omega:1476660<=J.card+ℓ)
 apply le_trans (sub_le_iff_le_add.mpr h)
 rw[show (J.card:ℝ)=∑i:I,if i∈J then (1:ℝ) else 0 by
    rw[<-Finset.sum_filter,show Finset.univ.filter (fun i=>i∈J)=J by ext i;exact
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
      Finset.sum_const,nsmul_eq_mul,mul_one]]
 refine Finset.sum_le_sum fun i _=>?_
 by_cases a:i∈J
 .obtain ⟨_,_,e⟩:=Finset.mem_filter.mp a
  rw[eval_one,mul_one] at e
  have eq:(μ P).eval (point i)=ι (D.y i):=by
   change (P.map ι).eval _=_;rw[point,eval_map_apply,e]
  simp only[a,if_true,wage,target_eq,eval_one,mul_one,eq,u0n,u2K,badgeLow];clear*-D i
  by_cases h:D.k i=0
  .simp [h]
  have v:2<=D.k i\/D.k i=1:=by omega
  simp [h,v]
 rw[if_neg a];positivity
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsCashHit70
section ProofsPole69
set_option maxHeartbeats 2200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove ucn ucD
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])}(N:Native (F:=L) d)
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
section
variable {j:ℕ} {y:E}
include N in
private lemma uC8m (j:ℕ):
 ∃a b:L[X],φ X*d.d1 (φ (X^j))=φ a*φ (X^j) /\
   φ X^2*d.d2 (φ (X^j))=φ b*φ (X^j):=by
 have e:hasseDeriv 2 (X:L[X])=0:=by ext i;rw[hasseDeriv_coeff,coeff_X];simp
 induction j with
 | zero =>
   have c:hasseDeriv 2 (1:L[X])=0:=by ext i;rw[hasseDeriv_coeff,coeff_one];simp
   refine ⟨0,0,?_,?_⟩
   .rw[N.map1,pow_zero,hasseDeriv_one,derivative_one,map_zero,mul_zero,zero_mul]
   rw[N.map2,pow_zero,c,map_zero,mul_zero,zero_mul]
 | succ j ih =>
   obtain ⟨a,b,ha,hb⟩:=ih;refine ⟨a+1,b+a,?_,?_⟩
   .rw[pow_succ,map_mul,d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,map_add,map_one]
    linear_combination φ X*ha
   rw[pow_succ X j,map_mul,d.m2,N.map1 X,N.map2 X,e,map_zero,hasseDeriv_one,derivative_X,map_one,map_add];linear_combination φ X*ha + φ X*hb
include N in
lemma uCQ2 (j:ℕ)(T:L[X]):
 ∃A B C₀:L[X],∀ y:E,high j (y+φ T) ->
  high (j+2) (φ X^2*d.d2 y+φ A*φ X*d.d1 y+φ B*y+φ C₀):=by
 obtain ⟨a,b,ha,hb⟩:=uC8m N j;refine ⟨-a,a^2-b,X^2*hasseDeriv 2 T+(-a)*X*hasseDeriv 1 T+(a^2-b)*T,?_⟩;intro y hy;obtain ⟨p,q,qn,eq⟩:=hy
 have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
   (by intro h;rw[h,eval_zero] at qn;exact qn rfl)
 let z:=φ p/φ q;have er:φ q*z=φ p:=mul_div_cancel₀ _ n;have c:high 0 z:=⟨p,q,qn,by rwa [pow_zero,one_mul]⟩
 have h:y+φ T=φ (X^j)*z:=by
  apply mul_left_cancel₀ n;rw[eq,map_mul,mul_left_comm,er]
 have d1:=congrArg d.d1 h;have d2:=congrArg d.d2 h;rw[map_add,d.m1,N.map1] at d1;rw[map_add,d.m2,N.map2] at d2;have w:=high.mul (high.axis (K:=L) (j+2)) (usU N c).2;rw[pow_add,map_mul,map_pow _ _ 2,Nat.add_zero] at w
 convert w using 1
 simp only[map_add,map_mul,map_neg,map_sub,map_pow _ _ 2]
 linear_combination φ X^2*d2 - φ a*φ X*d1 + (φ a^2-φ b)*h +
    (φ X*d.d1 z-φ a*z)*ha + z*hb
end
section
variable {I:Type} [Nonempty I] {P Q:I-> L[X]} {B:L[X][X]} {r:L[X]} {v j n:ℕ}
private lemma uAbC {y:I-> FractionRing L[X]}(un:∀i,(Q i).eval 0≠0)(b:∀i k,X^j∣P i*Q k-Q i*P k)(a:∀i,φ (Q i)*y i=φ (P i)):∃T:L[X],∀i,high (K:=L) j (y i+φ T):=by
 let k:=Classical.arbitrary I;have c:high 0 (y k):=divreg (un k) (by rw[a];exact high.basic _)
 obtain ⟨T,ht⟩:=approxTag j c;refine ⟨T,?_⟩;intro i
 have hi:high j (y i-y k):=by
  apply divreg (un i);apply divreg (un k);have h:=hpoly (b i k);rw[map_sub,map_mul,map_mul,<-a,<-a] at h
  convert h using 1
  ring
 simpa only [<-add_assoc,sub_add_cancel] using hi.add ht
include N in
lemma uDCL {y:I-> FractionRing L[X]}(un:∀i,(Q i).eval 0≠0)(t:∀i k,X^j∣P i*Q k-Q i*P k)(l:h.natDegree<=4)(z:f.natDegree<=5)(x:B.natDegree<=14)(dv:0<v)(rk:X^(2*v)∣r)(e:∀i,φ (Q i)*y i=φ (P i))(w:∀i,V(y i) f=V(y i) h*d.d1 (y i))(s:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))(kh:∀i,X^n∣form h 4 (P i) (Q i)):
 ∃G:BiPoly L,G.natDegree<=14 /\ G.coeff 14=B.coeff 14 /\ resultant h G 4 14=resultant h B 4 14 /\
  (1<v->B.map (evalRingHom 0)≠0->G.map (evalRingHom 0)≠0) /\
  ∀i,X^(3*n+2*v+j)∣form G 14 (P i) (Q i):=by
 obtain ⟨T,hit⟩:=uAbC un t e;obtain ⟨a,b,c,k⟩:=uCQ2 N j T;obtain ⟨p,hp⟩:=rk;let q:=X^(2*v-2)*p
 have q2:(X:L[X])^2*q=r:=by
  dsimp only[q];rw[<-mul_assoc,<-pow_add,Nat.add_sub_of_le (by omega:2<=2*v),hp]
 let F:BiPoly L:=C (a*X)*f+h*(C b*X+C c);let D:BiPoly L:=C q*(h*F)
 have df:F.natDegree<=5:=by
  have u:(C b*X+C c).natDegree<=1:=by
   refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
   .exact (natDegree_mul_le).trans (by simp)
   simp
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans z)
    (natDegree_mul_le.trans (by omega)))
 have dd:D.natDegree<=9:=(natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
 have du:(h*D).natDegree<=13:=natDegree_mul_le.trans (by omega)
 have g:(B+h*D).natDegree<=14:=(natDegree_add_le _ _).trans (max_le x (by omega))
 refine ⟨B+h*D,g,?_,?_,?_,?_⟩
 .rw[coeff_add,coeff_eq_zero_of_natDegree_lt (by omega:(h*D).natDegree<14),add_zero]
 .exact resultant_add_mul_right _ _ _ _ _ (by omega) l
 .intro m bn
  have q0:q.eval 0=0:=by simp[q,zero_pow (by omega:2*v-2≠0)]
  simpa [D,q0] using bn
 intro i;have o:Q i≠0:=by intro h;have:=un i;rw[h,eval_zero] at this;contradiction
 apply formPay o (e i) g;have m:=valForm (un i) o (e i) l (kh i);have hq:high (2*v-2) (φ q):=hpoly (dvd_mul_right _ _);have u:=(hq.mul (m.pow 3)).mul (k (y i) (hit i));rw[show 2*v-2+n*3+(j+2)=3*n+2*v+j by omega] at u
 convert u using 1
 dsimp only[D,F];simp only[map_add,map_mul];rw[s,<-q2,map_mul,map_pow,w];simp only[coe_eval₂RingHom,eval₂_C,eval₂_X,map_mul];ring
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I-> L[X]} {B:L[X][X]} {M:I->ℕ}
lemma uAsE (g:0<Fintype.card I)(d:B.natDegree<=14)(k:B.map (evalRingHom 0)≠0)(l:∀i,Q i≠0)(h:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)(D:ℕ)(cap:∀i,D<=M i)(raw:∀i,X^D∣form B 14 (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  (D:ℝ)<=14*(1/n)^2*∑i,∑j,kernel P Q M i j:=by
 intro n;let a:I->ℕ:=fun _=>0
 let b:I->ℕ:=fun _=>D
 have e (i:I):form (1:L[X][X]) 0 (P i) (Q i)=1:=by simp[form]
 have unitRoot : rootMultiplicity (0:L) (1:L[X])=0:=rootMultiplicity_eq_zero (by simp[IsRoot])
 have data:Inputs 1 B 0 14 P Q a b M:=by
  refine ⟨by simp,one_ne_zero,d,by simp,.inl (by simp),l,h,?_,?_,?_,?_⟩
  .intro i;rw[e];exact one_ne_zero
  .intro i;rw[e,unitRoot]
  .intro i;simpa only[a,b,mul_zero,zero_add] using cap i
  .intro i
   refine ⟨B,d,one_dvd _,fun _=>rfl,fun j _=>?_⟩
   simpa only[a,b,mul_zero,zero_add] using raw j
 have f:Seal (1:L[X][X]) B 0 14 P Q a b:=by
  intro i;refine ⟨B,d,one_dvd _,rfl,fun _=>rfl,fun j _=>?_⟩
  simpa only[a,b,mul_zero,zero_add] using raw j
 have v:=data.uBO3 (p:=a) (w:=0) (V:=D) (c:=0)
  (fun i=>Nat.zero_le _) (.inl (fun i=>rfl)) (fun i=>by simp[a,b])
  (fun _=>⟨k,f⟩) 0 (14/3/n) (by norm_num)
 have np:0<n:=by unfold n;exact_mod_cast g
 have er:resultant (1:L[X][X]) B 0 14=1:=by simp
 rw[er] at v
 simp only[a,Nat.cast_zero,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   unitRoot] at v
 have m:n≠0:=ne_of_gt np;rw[show (Fintype.card I:ℝ)=n from rfl] at v
 push_cast at v
 field_simp at v ⊢;linarith only[v]
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I-> L[X]} {B:L[X][X]} {c v j:ℕ}
lemma uCRs (P Q:I-> L[X])(M:I->ℕ)(j:ℕ)(a:∀i,12*j<=M i)(i l:I):
 11*kernel P Q (fun i=>M i+j) i l+(j:ℝ)<=12*kernel P Q M i l \/
 kernel P Q (fun i=>M i+j) i l=kernel P Q M i l:=by
 have c:=a i;have d:=a l;unfold kernel
 split
 .left
  exact_mod_cast (show 11*min (M i+j) (M l+j)+j<=12*min (M i) (M l) by omega)
 by_cases b:(P i*Q l-Q i*P l).rootMultiplicity 0<=min (M i) (M l)
 .right
  exact_mod_cast (show min (min (M i+j) (M l+j)) ((P i*Q l-Q i*P l).rootMultiplicity 0)=min (min (M i) (M l)) ((P i*Q l-Q i*P l).rootMultiplicity 0) by omega)
 left
 exact_mod_cast (show 11*min (min (M i+j) (M l+j)) ((P i*Q l-Q i*P l).rootMultiplicity 0)+j<=
    12*min (min (M i) (M l)) ((P i*Q l-Q i*P l).rootMultiplicity 0) by omega)
lemma uCRt (P Q:I-> L[X])(M:I->ℕ)(j:ℕ)(a:∀i,12*j<=M i)(b:∀i l,(j:ℝ)<=kernel P Q M i l):
 let n:ℝ:=Fintype.card I
 11*(∑i,∑l,kernel P Q (fun i=>M i+j) i l)+n*n*j<=12*(∑i,∑l,kernel P Q M i l):=by
 intro n
 have v(i l:I):11*kernel P Q (fun i=>M i+j) i l+(j:ℝ)<=12*kernel P Q M i l:=by
  rcases uCRs P Q M j a i l with h|h
  .exact h
  rw[h];linarith only[b i l]
 have p:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
   Finset.sum_le_sum (s:=Finset.univ) fun l _=>v i l
 simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,<-Finset.mul_sum,mul_assoc,n] using p
lemma uBgO {n j u v r K a R t:ℝ}(p:0<n)(i:0<=j)(o:0<=v)(uu:0<=u)(l:0<=r)(e:n*n*j<=K)(c:11*a+n*n*j<=12*K)(d:r<=t)(b:v<=j \/ r=0)(f:13*j+3*u+2*v<=14*(1/n)^2*a+r)(fee:6*((14/3)/n)*(n*(4*j+u))+28/3*v+14/3*j-R-3*((14/3)/n)^2*a<=2/3*r):
  6*((89/10)/n)*(n*(4*j+u))+17271/1000*v-R-3*((89/10)/n)^2*K<=
   31*u-7071/100*j+t/(500/2317):=by
 have k:j<=(1/n)^2*K:=by field_simp;linarith only[e]
 have g:11*((1/n)^2*a)+j<=12*((1/n)^2*K):=by field_simp;linarith only[c]
 have h (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
 have m (q:ℝ) (x:ℝ):3*(q/n)^2*x=3*q^2*((1/n)^2*x):=by ring
 rw[h,m] at fee ⊢;rcases b with b|b<;>linarith only[k,g,fee,f,d,b,i,uu,o,l]
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I-> L[X]} {B:L[X][X]} {c v j u:ℕ}
namespace Outside
lemma uBcC (t:0<Fintype.card I)(hd:(C (X^c)*h).natDegree=4)(w:B.natDegree<=14)(e:resultant (C (X^c)*h) B 4 14 ≠0)(hn:h.map (evalRingHom 0)≠0)(vp:1<v-> B.map (evalRingHom 0)≠0)(top:B.coeff 14≠0)(qn:∀i,Q i≠0)(pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)(y:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)(raw:∀i,X^(3*(4*j+u)+2*v+j) ∣form B 14 (P i) (Q i))(ac:∀i,rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))=4*j+u)(ke:∀i l,(j:ℝ)<=kernel P Q (fun _=>3*(4*j+u)+2*v) i l)(jp:0<j):
  let n:ℝ:=Fintype.card I
  6*((89/10)/n)*(n*(4*j+u))+17271/1000*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14)-3*((89/10)/n)^2*
     (∑i,∑l,kernel P Q (fun _=>3*(4*j+u)+2*v) i l)
    <=31*u-7071/100*j+((B.coeff 14).rootMultiplicity 0:ℝ)/(500/2317):=by
  intro n;let a:I->ℕ:=fun _=>4*j+u
  let M:I->ℕ:=fun _=>3*(4*j+u)+2*v
  let d:I->ℕ:=fun i=>M i+j
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have p (i:I):a i=b i+c:=(ac i).symm.trans (charge h _ _ _ _ (y i)).2;have bn:B≠0:=by intro e0;rw[e0] at e;simp at e
  obtain ⟨r,G,fac,pr⟩:=primitiveFactor bn
  have sp:v<=j\/r=0:=by
   by_cases hv:v<=j
   .exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have tr:r<=(B.coeff 14).rootMultiplicity 0:=by
   apply (le_rootMultiplicity_iff top).mpr;rw[fac,coeff_C_mul,C_0,sub_zero];exact dvd_mul_right _ _
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree<=14:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at w;exact w
  have g:resultant (C (X^c)*h) G 4 14≠0:=by
   rw[fac,resultant_C_mul_right] at e;exact right_ne_zero_of_mul e
  let V:=3*c+2*v+j-r;let k:=r-(3*c+2*v+j);have ab:V+r=3*c+2*v+j+k:=by unfold V k;omega
  have dv (i:I):X^(d i-r)∣form G 14 (P i) (Q i):=by
   have z:=raw i;rw[fac,formC] at z
   by_cases aa:d i<=r
   .rw[Nat.sub_eq_zero_of_le aa,pow_zero];exact one_dvd _
   apply (mul_dvd_mul_iff_left (pow_ne_zero r (X_ne_zero (R:=L)))).mp;rwa[<-pow_add,Nat.add_sub_of_le (by omega:r<=d i)]
  have re:Repair h (C (X^k)*G) 14 P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs g _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (y i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   .have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd;exact hd
   .intro hp
    rw[show k=0 by unfold V at hp;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i;have di:=dv i;have o:=p i;dsimp only[d,M,a] at di o;rw[formC];apply dvd_trans (pow_dvd_pow X (show 3*b i+V<=k+(3*(4*j+u)+2*v+j-r) by omega))
   rw[pow_add];exact mul_dvd_mul_left _ di
  have m (i:I):3*b i+V+0*0<=d i:=by
   have o:=p i;dsimp only[a] at o;unfold d M V;omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 ((14/3)/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 14):ℝ)+(c:ℝ)*14+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 14)+r*4:=by
    rw[fac,resultant_C_mul_right,<-pow_mul,mul_comm];simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) g
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 14)+c*14+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14)+4*k by have:=(costs g k).2;omega)
  have te:n*(4*(j:ℝ)+u)=(∑i,(b i:ℝ))+n*c:=by
   have z:∑i,(a i:ℝ)=(∑i,(b i:ℝ))+n*c:=by
    simp only[p,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n]
   simpa only[a,n,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using z
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast t
  have sum:(V:ℝ)+r=3*c+2*v+j+k:=by exact_mod_cast ab
  have hq:6*((14/3)/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*((14/3)/n)*(n*(4*j+u))-28*c+28/3*V:=by rw[te];field_simp;ring
  rw[hq] at q;norm_num at q cost
  have dm:n*n*j<=∑i,∑l,kernel P Q M i l:=by
   have a:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun l _=>ke i l
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,mul_assoc] using a
  have km:=uCRt P Q M j (by intro i;dsimp[M];omega) ke
  refine uBgO np (by positivity) (by positivity) (by positivity) (Nat.cast_nonneg r) dm km
     (by exact_mod_cast tr) (by exact_mod_cast sp) ?_ ?_
  .have x:=uAsE (P:=P) (Q:=Q) (M:=d) t gd pr qn pq
     (3*(4*j+u)+2*v+j-r) (by intro i;unfold d M;omega) dv
   have z:13*j+3*u+2*v<=3*(4*j+u)+2*v+j-r+r:=by omega
   exact le_trans (by exact_mod_cast z) (add_le_add_left x (r:ℝ))
  linarith only[q,cost,sum,Nat.cast_nonneg (α:=ℝ) k]
end Outside
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I-> L[X]} {w G H J e:ℕ} {g B:BiPoly L}
namespace Frame
include N in
lemma pole69 (a:Frame w G H J e g h B P Q)(q:0<Fintype.card I)(he:e=14)(x:L)(j u:ℕ)(jp:0<j)(s:0<varG w G g (some x))(p:Option L-> I->ℕ)(pe:p (some x)=fun _=>0)(b:∀i,valueG w H 4 h P Q (some x) i=4*j+u)(k:∀i l,(j:ℝ)<=metric w G H g h P Q p (some x) i l)(un:∀i,(dn Q (some x) i).eval 0≠0)(v:∀i l,X^j∣up w P Q (some x) i*dn Q (some x) l-dn Q (some x) i*up w P Q (some x) l)(top:B.coeff 14≠0)(fd:f.natDegree<=5)(eq:∀i,let y:=φ (P i)/φ (Q i)
     V(y) f=V(y) h*d.d1 y /\ V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y):
 let n:ℝ:=Fintype.card I
 6*(ueJ e/n)*(∑i,(valueG w H 4 h P Q (some x) i:ℝ))+uhc e*varG w G g (some x)-
  varRes w H J e h B (some x)-3*(ueJ e/n)^2*(∑i,∑l,metric w G H g h P Q p (some x) i l)
  <=31*u-7071/100*j+urT e (chart w J B (some x)):=by
 subst e;intro n
 letI:Nonempty I:=Fintype.card_pos_iff.mp q
 have r:=chart_ne a.hSheet.gn w H (some x);obtain ⟨c,U,fac,pr⟩:=primitiveFactor r.1;have hd:=r.2.trans a.hd;have bd:(chart w J B (some x)).natDegree<=14:=natDegree_map_le.trans a.sheet.bd;have m:=a.chart_rn (some x)
 have fn (i:I):form (chart w H h (some x)) 4 (up w P Q (some x) i) (dn Q (some x) i)≠0:=by
  rw[up,dn,form_place 4 a.hc (a.sheet.pd i)];exact uni_ne (a.fn i) _ _
 have kh(i:I):X^(4*j+u)∣form (chart w H h (some x)) 4 (up w P Q (some x) i) (dn Q (some x) i):=by
  rw[<- b i,valueG];simpa using pow_rootMultiplicity_dvd (form (chart w H h (some x)) 4 (up w P Q (some x) i) (dn Q (some x) i)) (0:L)
 obtain ⟨rk,y,ye,sl,recov⟩:=a.uAFl x N eq;obtain ⟨D,dd,dt,de,dp,dk⟩:=uDCL N un v hd.le (natDegree_map_le.trans fd) bd s rk ye sl recov kh;have t:D.coeff 14≠0:=by rw[dt,coeChart];exact uni_ne top _ _
 have z:1<varG w G g (some x)->D.map (evalRingHom 0)≠0:=fun p=>dp p (a.posPrim _ s)
 have o:capV (valueG w H 4 h P Q (some x)) (p (some x)) (varG w G g (some x))=
     fun _=>3*(4*j+u)+2*varG w G g (some x):=by funext i;rw[capV,b,pe];simp
 unfold metric at k ⊢;rw[o];simp only[o] at k
 have aa:(∑i,(valueG w H 4 h P Q (some x) i:ℝ))=n*(4*j+u):=by
   simp only[b,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,n]
 rw[aa,varRes,<-de];unfold urT;rw[if_pos rfl,<-dt];rw[<-de] at m;unfold valueG at b;rw[fac] at hd m fn b ⊢
 exact Outside.uBcC q hd dd m pr z t (fun i=>uni_ne (a.sheet.qn i) _ _)
    (a.sheet.local_pair _) fn dk b k jp
end Frame
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end ProofsPole69
