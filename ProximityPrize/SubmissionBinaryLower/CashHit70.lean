import ProximityPrize.SubmissionBinaryLower.FlexSignal60
set_option Elab.async false
set_option linter.all false
section ProofsCashHit70
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
def bdU (D:kA):L->ℕ:=Function.extend DJ (fun i=>if D.k i=0 then 1 else 0) (fun _=>0)
lemma u2K (D:kA) (i:I):
 bdU D (DJ i)=if D.k i=0 then 1 else 0:=cug.extend_apply _ _ _
lemma u7T (D:kA) {x:L} (a:¬∃i,DJ i=x):
 bdU D x=0:=Function.extend_apply' _ _ _ a
def aCv (D:kA):Option L->ℕ
 | none=>0
 | some x=>bdU D x
lemma hUK (V:Finset L) (a:aC2⊆V):
 (∑x∈MA V,(aCv D x:ℝ))=D.n0:=by
 rw[b1j a _ (by simp[aCv]) (fun x b=>by simp[aCv,u7T D b])]
 simp only[aCv,u2K,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 unfold n0;congr 2
lemma l6A (d:adH D) (j:I) (o:D.k j=0)
 (P:K[X]) (a:D.f0.eval P=D.f1.eval P*P.derivative)
 (b:(μ P).eval (DJ j)=ι (D.y j)):
 (D.f1.eval P).eval (BinaryIRSProfile.domain j)≠0:=by
 obtain⟨m,l,_,_,u⟩:=d.low j (by omega)
 obtain rfl:m=0:=by omega
 have c (q:BiPoly K) (eq:(q.eval P).eval (BinaryIRSProfile.domain j)=0):
   Oi (tU (DJ j) (ι (D.y j)) (q.map μ)) (0+1):=by
  intro i k h
  obtain rfl:i=0:=by omega
  obtain rfl:k=0:=by omega
  rw[tU,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e:=Polynomial.eval_map_apply (f:=evalRingHom (0:L)) (x:=compRingHom (C (DJ j)+X) (μ P)) (p:=(q.map μ).map (compRingHom (C (DJ j)+X)))
  simp only[coe_evalRingHom] at e
  have g:eval 0 ((C (ι (D.y j))):L[X])=eval 0 ((compRingHom (C (DJ j)+X)) (μ P)):=by
    rw[eval_C,coe_compRingHom,eval_comp,eval_add,eval_C,eval_X,add_zero,b]
  rw[<-coe_evalRingHom,<-Polynomial.eval_map_apply,coe_evalRingHom,g,e,
    Polynomial.eval_map_apply,Polynomial.eval_map_apply,
    coe_compRingHom,eval_comp,eval_add,eval_C,eval_X,add_zero]
  change eval (ι (BinaryIRSProfile.domain j)) ((q.eval P).map ι)=0
  rw[eval_map_apply,eq,map_zero]
 intro z
 exact u.elim (fun n=>n (c D.f0 (by rw[a,eval_mul,z,zero_mul]))) (fun n=>n (c D.f1 z))
lemma lPo (c:adH D) (P:K[X])
 (a:D.f0.eval P=D.f1.eval P*P.derivative) (j:I) (d:D.k j=0)
 (b:(μ P).eval (DJ j)=ι (D.y j)):
 agb 1048575 (4*1048575+cost D) 4 (D.f1.map μ) (fun _:Unit=>μ P) (fun _=>1) (some (DJ j)) ()=0:=by
 unfold agb up dn
 apply rootMultiplicity_eq_zero
 change eval 0 _≠0
 rw[show uni (1:L[X]).natDegree 1 (some (DJ j))=1 by simp[uni],bro _ _ _
    (show (Push.RG 1048575 (4*1048575+cost D) (D.f1.map μ) (some (DJ j))).natDegree<=4 from
      natDegree_map_le.trans c.hc.le)]
 change eval 0 (((D.f1.map μ).map (Xd (DJ j))).eval (Xd (DJ j) (μ P)))≠0
 rw[Polynomial.eval_map_apply,Polynomial.eval_map_apply]
 change eval 0 (taylor (DJ j) ((D.f1.eval P).map ι))≠0
 rw[taylor_eval,zero_add,DJ,eval_map_apply]
 exact(_root_.map_ne_zero_iff ι (ι).injective).mpr (l6A c j d P a b)
lemma l3j (P:K[X]) (ℓ:ℕ)
 (a:1478981<=(uff D P 1 1).card+(ℓ+2560)):
 (1476421:ℝ)-ℓ<=∑j:I,((anH (fun _:Unit=>μ P) (fun _=>1) (target D) (arA D 1) (some (DJ j)) ():ℝ)+
 (anH (fun _:Unit=>μ P) (fun _=>1) (target D) (bdU D) (some (DJ j)) ():ℝ)):=by
 let J:=uff D P 1 1
 change 1478981<=J.card+(ℓ+2560) at a
 have h:(1476421:ℝ)<=(J.card:ℝ)+ℓ:=by exact_mod_cast (by omega:1476421<=J.card+ℓ)
 apply le_trans (sub_le_iff_le_add.mpr h)
 rw[show (J.card:ℝ)=∑i:I,if i∈J then (1:ℝ) else 0 by
    rw[<-Finset.sum_filter,show Finset.univ.filter (fun i=>i∈J)=J by ext i;exact
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
      Finset.sum_const,nsmul_eq_mul,mul_one]]
 refine Finset.sum_le_sum fun i _=>?_
 by_cases b:i∈J
 ·obtain⟨_,_,e⟩:=Finset.mem_filter.mp b
  rw[eval_one,mul_one] at e
  have c:(μ P).eval (DJ i)=ι (D.y i):=by
   change (P.map ι).eval _=_
   rw[DJ,eval_map_apply,e]
  simp only[b,if_true,anH,target_eq,eval_one,mul_one,c,u0n,u2K,bdc]
  clear*-D i
  by_cases h:D.k i=0
  ·simp[h]
  have v:2<=D.k i\/D.k i=1:=by omega
  simp[h,v]
 rw[if_neg b];positivity
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsCashHit70
section ProofsPole69
set_option maxHeartbeats 2200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV NQ Ew
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
section
variable {j:ℕ} {y:E}
include N in
private lemma lKN (j:ℕ):
 ∃a b:L[X],φ X*d.d1 (φ (X^j))=φ a*φ (X^j) /\
   φ X^2*d.d2 (φ (X^j))=φ b*φ (X^j):=by
 have f:hasseDeriv 2 (X:L[X])=0:=by ext i;rw[hasseDeriv_coeff,coeff_X];simp
 induction j with
 | zero =>
   have e:hasseDeriv 2 (1:L[X])=0:=by ext i;rw[hasseDeriv_coeff,coeff_one];simp
   refine⟨0,0,?_,?_⟩
   ·rw[N.map1,pow_zero,hasseDeriv_one,derivative_one,map_zero,mul_zero,zero_mul]
   rw[N.map2,pow_zero,e,map_zero,mul_zero,zero_mul]
 | succ j ih =>
   obtain⟨a,b,c,g⟩:=ih
   refine⟨a+1,b+a,?_,?_⟩
   ·rw[pow_succ,map_mul,d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,map_add,map_one]
    linear_combination φ X*c
   rw[pow_succ X j,map_mul,d.m2,N.map1 X,N.map2 X,f,map_zero,hasseDeriv_one,derivative_X,map_one,map_add]
   linear_combination φ X*c + φ X*g
include N in
lemma lYS (j:ℕ) (T:L[X]):
 ∃A B C₀:L[X], ∀ y:E,high j (y+φ T) ->
  high (j+2) (φ X^2*d.d2 y+φ A*φ X*d.d1 y+φ B*y+φ C₀):=by
 obtain⟨a,b,k,l⟩:=lKN N j
 refine⟨-a,a^2-b,X^2*hasseDeriv 2 T+(-a)*X*hasseDeriv 1 T+(a^2-b)*T,?_⟩
 intro y m
 obtain⟨p,q,c,f⟩:=m
 have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
   (by intro h;rw[h,eval_zero] at c;exact c rfl)
 let z:=φ p/φ q
 have g:φ q*z=φ p:=mul_div_cancel₀ _ n
 have e:high 0 z:=⟨p,q,c,by rwa [pow_zero,one_mul]⟩
 have h:y+φ T=φ (X^j)*z:=by
  apply mul_left_cancel₀ n
  rw[f,map_mul,mul_left_comm,g]
 have d1:=congrArg d.d1 h
 have d2:=congrArg d.d2 h
 rw[map_add,d.m1,N.map1] at d1
 rw[map_add,d.m2,N.map2] at d2
 have w:=high.mul (high.auu (K:=L) (j+2)) (usU N e).2
 rw[pow_add,map_mul,map_pow _ _ 2,Nat.add_zero] at w
 convert w using 1
 simp only[map_add,map_mul,map_neg,map_sub,map_pow _ _ 2]
 linear_combination φ X^2*d2 - φ a*φ X*d1 + (φ a^2-φ b)*h +
    (φ X*d.d1 z-φ a*z)*k + z*l
end
section
variable {I:Type} [Nonempty I] {P Q:I-> L[X]} {B:L[X][X]} {r:L[X]} {v j n:ℕ}
private lemma k3K {y:I-> FractionRing L[X]}
 (c:∀i,(Q i).eval 0≠0) (a:∀i k,X^j∣P i*Q k-Q i*P k)
 (d:∀i,φ (Q i)*y i=φ (P i)):∃T:L[X],∀i,high (K:=L) j (y i+φ T):=by
 let k:=Classical.arbitrary I
 have b:high 0 (y k):=aGk (c k) (by rw[d];exact high.basic _)
 obtain⟨T,f⟩:=fP9 j b
 refine⟨T,?_⟩
 intro i
 have e:high j (y i-y k):=by
  apply aGk (c i)
  apply aGk (c k)
  have h:=aTm (a i k)
  rw[map_sub,map_mul,map_mul,<-d,<-d] at h
  convert h using 1
  ring
 simpa only[<-add_assoc,sub_add_cancel] using e.add f
include N in
lemma mik {y:I-> FractionRing L[X]} (o:∀i,(Q i).eval 0≠0) (g:∀i k,X^j∣P i*Q k-Q i*P k)
 (w:h.natDegree<=4) (A:f.natDegree<=5) (bd:B.natDegree<=14)
 (dv:0<v) (S:X^(2*v)∣r) (s:∀i,φ (Q i)*y i=φ (P i))
 (m:∀i,V(y i) f=V(y i) h*d.d1 (y i))
 (e:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
 (M:∀i,X^n∣form h 4 (P i) (Q i)):
 ∃G:BiPoly L,G.natDegree<=14/\G.coeff 14=B.coeff 14/\resultant h G 4 14=resultant h B 4 14 /\
  (1<v->B.map (evalRingHom 0)≠0->G.map (evalRingHom 0)≠0) /\
  ∀i,X^(3*n+2*v+j)∣form G 14 (P i) (Q i):=by
 obtain⟨T,l⟩:=k3K o g s
 obtain⟨a,b,c,k⟩:=lYS N j T
 obtain⟨p,H⟩:=S
 let q:=X^(2*v-2)*p
 have R:(X:L[X])^2*q=r:=by
  dsimp only[q]
  rw[<-mul_assoc,<-pow_add,Nat.add_sub_of_le (by omega:2<=2*v),H]
 let F:BiPoly L:=C (a*X)*f+h*(C b*X+C c)
 let D:BiPoly L:=C q*(h*F)
 have W:F.natDegree<=5:=by
  have u:(C b*X+C c).natDegree<=1:=by
   refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
   ·exact(natDegree_mul_le).trans (by simp)
   simp
  exact(natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans A)
    (natDegree_mul_le.trans (by omega)))
 have U:D.natDegree<=9:=(natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
 have du:(h*D).natDegree<=13:=natDegree_mul_le.trans (by omega)
 have t:(B+h*D).natDegree<=14:=(natDegree_add_le _ _).trans (max_le bd (by omega))
 refine⟨B+h*D,t,?_,?_,?_,?_⟩
 ·rw[coeff_add,coeff_eq_zero_of_natDegree_lt (by omega:(h*D).natDegree<14),add_zero]
 ·exact resultant_add_mul_right _ _ _ _ _ (by omega) w
 ·intro hv z
  have O:q.eval 0=0:=by simp[q,zero_pow (by omega:2*v-2≠0)]
  simpa [D,O] using z
 intro i
 have x:Q i≠0:=by intro h;have:=o i;rw[h,eval_zero] at this;contradiction
 apply bzY x (s i) t
 have hv:=bh9 (o i) x (s i) w (M i)
 have J:high (2*v-2) (φ q):=aTm (dvd_mul_right _ _)
 have u:=(J.mul (hv.pow 3)).mul (k (y i) (l i))
 rw[show 2*v-2+n*3+(j+2)=3*n+2*v+j by omega] at u
 convert u using 1
 dsimp only[D,F]
 simp only[map_add,map_mul]
 rw[e,<-R,map_mul,map_pow,m]
 simp only[coe_eval₂RingHom,eval₂_C,eval₂_X,map_mul]
 ring
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I-> L[X]} {B:L[X][X]} {M:I->ℕ}
lemma hHB (g:0<Fintype.card I) (bd:B.natDegree<=14)
  (m:B.map (evalRingHom 0)≠0) (o:∀i,Q i≠0)
  (l:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (D:ℕ) (cap:∀i,D<=M i) (raw:∀i,X^D∣form B 14 (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  (D:ℝ)<=14*(1/n)^2*∑i,∑j,kernel P Q M i j:=by
 intro n
 let zero:I->ℕ:=fun _=>0
 let a:I->ℕ:=fun _=>D
 have f (i:I):form (1:L[X][X]) 0 (P i) (Q i)=1:=by simp[form]
 have b:rootMultiplicity (0:L) (1:L[X])=0:=rootMultiplicity_eq_zero (by simp[IsRoot])
 have e:aiO 1 B 0 14 P Q zero a M:=by
  refine⟨by simp,one_ne_zero,bd,by simp,.inl (by simp),o,l,?_,?_,?_,?_⟩
  ·intro i;rw[f];exact one_ne_zero
  ·intro i;rw[f,b]
  ·intro i;simpa only[zero,a,mul_zero,zero_add] using cap i
  ·intro i
   refine⟨B,bd,one_dvd _,fun _=>rfl,fun j _=>?_⟩
   simpa only[zero,a,mul_zero,zero_add] using raw j
 have d:aEi (1:L[X][X]) B 0 14 P Q zero a:=by
  intro i
  refine⟨B,bd,one_dvd _,rfl,fun _=>rfl,fun j _=>?_⟩
  simpa only[zero,a,mul_zero,zero_add] using raw j
 have v:=e.hSM (p:=zero) (w:=0) (V:=D) (c:=0)
  (fun i=>Nat.zero_le _) (.inl (fun i=>rfl)) (fun i=>by simp[zero,a])
  (fun _=>⟨m,d⟩) 0 (14/3/n) (by norm_num)
 have k:0<n:=by unfold n;exact_mod_cast g
 have h:resultant (1:L[X][X]) B 0 14=1:=by simp
 rw[h] at v
 simp only[zero,Nat.cast_zero,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   b] at v
 have q:n≠0:=ne_of_gt k
 rw[show (Fintype.card I:ℝ)=n from rfl] at v
 push_cast at v
 field_simp at v ⊢
 linarith only[v]
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I-> L[X]} {B:L[X][X]} {c v j:ℕ}
lemma lZJ (P Q:I-> L[X]) (M:I->ℕ) (j:ℕ) (a:∀i,12*j<=M i) (i l:I):
 11*kernel P Q (fun i=>M i+j) i l+(j:ℝ)<=12*kernel P Q M i l \/
 kernel P Q (fun i=>M i+j) i l=kernel P Q M i l:=by
 have c:=a i
 have d:=a l
 unfold kernel
 split
 ·left
  exact_mod_cast (show 11*min (M i+j) (M l+j)+j<=12*min (M i) (M l) by omega)
 by_cases b:(P i*Q l-Q i*P l).rootMultiplicity 0<=min (M i) (M l)
 ·right
  exact_mod_cast (show min (min (M i+j) (M l+j)) ((P i*Q l-Q i*P l).rootMultiplicity 0)=min (min (M i) (M l)) ((P i*Q l-Q i*P l).rootMultiplicity 0) by omega)
 left
 exact_mod_cast (show 11*min (min (M i+j) (M l+j)) ((P i*Q l-Q i*P l).rootMultiplicity 0)+j<=
    12*min (min (M i) (M l)) ((P i*Q l-Q i*P l).rootMultiplicity 0) by omega)
lemma lZK (P Q:I-> L[X]) (M:I->ℕ) (j:ℕ) (a:∀i,12*j<=M i)
 (b:∀i l,(j:ℝ)<=kernel P Q M i l):
 let n:ℝ:=Fintype.card I
 11*(∑i,∑l,kernel P Q (fun i=>M i+j) i l)+n*n*j<=12*(∑i,∑l,kernel P Q M i l):=by
 intro n
 have v(i l:I):11*kernel P Q (fun i=>M i+j) i l+(j:ℝ)<=12*kernel P Q M i l:=by
  rcases lZJ P Q M j a i l with h|h
  ·exact h
  rw[h];linarith only[b i l]
 have p:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
   Finset.sum_le_sum (s:=Finset.univ) fun l _=>v i l
 simpa only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,<-Finset.mul_sum,mul_assoc,n] using p
lemma lqS {n j u v r K c R t:ℝ} (p:0<n) (jj:0<=j) (o:0<=v)
 (uu:0<=u) (l:0<=r) (e:n*n*j<=K) (a:11*c+n*n*j<=12*K)
 (b:r<=t) (d:v<=j\/r=0)
 (f:13*j+3*u+2*v<=14*(1/n)^2*c+r)
 (kO:6*((14/3)/n)*(n*(4*j+u))+28/3*v+14/3*j-R-3*((14/3)/n)^2*c<=2/3*r):
  6*((89/10)/n)*(n*(4*j+u))+17271/1000*v-R-3*((89/10)/n)^2*K<=
   31*u-7139/100*j+t/(500/2317):=by
 have k:j<=(1/n)^2*K:=by field_simp;linarith only[e]
 have g:11*((1/n)^2*c)+j<=12*((1/n)^2*K):=by field_simp;linarith only[a]
 have h (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
 have m (q:ℝ) (x:ℝ):3*(q/n)^2*x=3*q^2*((1/n)^2*x):=by ring
 rw[h,m] at kO ⊢
 rcases d with d|d<;>linarith only[k,g,kO,f,b,d,jj,uu,o,l]
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I-> L[X]} {B:L[X][X]} {c v j u:ℕ}
namespace aG5
lemma lod (t:0<Fintype.card I)
  (F:(C (X^c)*h).natDegree=4) (bd:B.natDegree<=14)
  (w:resultant (C (X^c)*h) B 4 14 ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:1<v-> B.map (evalRingHom 0)≠0) (top:B.coeff 14≠0)
  (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (U:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*(4*j+u)+2*v+j) ∣form B 14 (P i) (Q i))
  (O:∀i,rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))=4*j+u)
  (ke:∀i l,(j:ℝ)<=kernel P Q (fun _=>3*(4*j+u)+2*v) i l)
  (jp:0<j):
  let n:ℝ:=Fintype.card I
  6*((89/10)/n)*(n*(4*j+u))+17271/1000*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14)-3*((89/10)/n)^2*
     (∑i,∑l,kernel P Q (fun _=>3*(4*j+u)+2*v) i l)
    <=31*u-7139/100*j+((B.coeff 14).rootMultiplicity 0:ℝ)/(500/2317):=by
  intro n
  let a:I->ℕ:=fun _=>4*j+u
  let M:I->ℕ:=fun _=>3*(4*j+u)+2*v
  let e:I->ℕ:=fun i=>M i+j
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have D (i:I):a i=b i+c:=(O i).symm.trans (charge h _ _ _ _ (U i)).2
  have bn:B≠0:=by intro e0;rw[e0] at w;simp at w
  obtain⟨r,G,d,J⟩:=aSB bn
  have sp:v<=j\/r=0:=by
   by_cases hv:v<=j
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp[d,hr]
  have tr:r<=(B.coeff 14).rootMultiplicity 0:=by
   apply(le_rootMultiplicity_iff top).mpr
   rw[d,coeff_C_mul,C_0,sub_zero]
   exact dvd_mul_right _ _
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at J;contradiction
  have W:G.natDegree<=14:=by
   rw[d,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have o:resultant (C (X^c)*h) G 4 14≠0:=by
   rw[d,resultant_C_mul_right] at w
   exact right_ne_zero_of_mul w
  let V:=3*c+2*v+j-r
  let k:=r-(3*c+2*v+j)
  have H:V+r=3*c+2*v+j+k:=by unfold V k;omega
  have T (i:I):X^(e i-r)∣form G 14 (P i) (Q i):=by
   have z:=raw i
   rw[d,bNC] at z
   by_cases p:e i<=r
   ·rw[Nat.sub_eq_zero_of_le p,pow_zero];exact one_dvd _
   apply(mul_dvd_mul_iff_left (pow_ne_zero r (X_ne_zero (R:=L)))).mp
   rwa[<-pow_add,Nat.add_sub_of_le (by omega:r<=e i)]
  have re:aCt h (C (X^k)*G) 14 P Q b (fun _=>0) 0 V 0 0:=by
   refine⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans W,(costs o _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (U i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at F
    exact F
   ·intro hp
    rw[show k=0 by unfold V at hp;unfold k;omega,pow_zero,C_1,one_mul]
    exact⟨rfl,J⟩
   intro i
   have S:=T i
   have A:=D i
   dsimp only[e,M,a] at S A
   rw[bNC]
   apply dvd_trans (pow_dvd_pow X (show 3*b i+V<=k+(3*(4*j+u)+2*v+j-r) by omega))
   rw[pow_add]
   exact mul_dvd_mul_left _ S
  have m (i:I):3*b i+V+0*0<=e i:=by
   have A:=D i
   dsimp only[a] at A
   unfold e M V
   omega
  have q:=re.aY0 m (fun i=>Nat.zero_le _) 0 ((14/3)/n) (by norm_num)
  have g:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 14):ℝ)+(c:ℝ)*14+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 14)+r*4:=by
    rw[d,resultant_C_mul_right,<-pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) o
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 14)+c*14+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14)+4*k by have:=(costs o k).2;omega)
  have te:n*(4*(j:ℝ)+u)=(∑i,(b i:ℝ))+n*c:=by
   have z:∑i,(a i:ℝ)=(∑i,(b i:ℝ))+n*c:=by
    simp only[D,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n]
   simpa only[a,n,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using z
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast t
  have N:(V:ℝ)+r=3*c+2*v+j+k:=by exact_mod_cast H
  have hq:6*((14/3)/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*((14/3)/n)*(n*(4*j+u))-28*c+28/3*V:=by rw[te];field_simp;ring
  rw[hq] at q
  norm_num at q g
  have dm:n*n*j<=∑i,∑l,kernel P Q M i l:=by
   have a:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun l _=>ke i l
   simpa only[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,mul_assoc] using a
  have km:=lZK P Q M j (by intro i;dsimp[M];omega) ke
  refine lqS np (by positivity) (by positivity) (by positivity) (Nat.cast_nonneg r) dm km
     (by exact_mod_cast tr) (by exact_mod_cast sp) ?_ ?_
  ·have x:=hHB (P:=P) (Q:=Q) (M:=e) t W J qn pq
     (3*(4*j+u)+2*v+j-r) (by intro i;unfold e M;omega) T
   have z:13*j+3*u+2*v<=3*(4*j+u)+2*v+j-r+r:=by omega
   exact le_trans (by exact_mod_cast z) (add_le_add_left x (r:ℝ))
  linarith only[q,g,N,Nat.cast_nonneg (α:=ℝ) k]
end aG5
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I-> L[X]} {w G H J e:ℕ} {g B:BiPoly L}
namespace Frame
include N in
lemma jaM (a:Frame w G H J e g h B P Q)
 (o:0<Fintype.card I) (he:e=14) (x:L) (j u:ℕ)
 (jp:0<j) (R:0<ald w G g (some x))
 (p:Option L-> I->ℕ) (pe:p (some x)=fun _=>0)
 (b:∀i,agb w H 4 h P Q (some x) i=4*j+u)
 (v:∀i l,(j:ℝ)<=aDV w G H g h P Q p (some x) i l)
 (un:∀i,(dn Q (some x) i).eval 0≠0)
 (r:∀i l,X^j∣up w P Q (some x) i*dn Q (some x) l-dn Q (some x) i*up w P Q (some x) l)
 (top:B.coeff 14≠0) (fd:f.natDegree<=5)
 (F:∀i,let y:=φ (P i)/φ (Q i)
     V(y) f=V(y) h*d.d1 y/\V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y):
 let n:ℝ:=Fintype.card I
 6*(UT e/n)*(∑i,(agb w H 4 h P Q (some x) i:ℝ))+uhc e*ald w G g (some x)-
  aSx w H J e h B (some x)-3*(UT e/n)^2*(∑i,∑l,aDV w G H g h P Q p (some x) i l)
  <=31*u-7139/100*j+urT e (RG w J B (some x)):=by
 subst e
 intro n
 letI:Nonempty I:=Fintype.card_pos_iff.mp o
 have O:=aUL a.btC.gn w H (some x)
 obtain⟨c,U,t,pr⟩:=aSB O.1
 have hd:=O.2.trans a.hd
 have bd:(RG w J B (some x)).natDegree<=14:=natDegree_map_le.trans a.sheet.bd
 have z:=a.b0j (some x)
 have fn (i:I):form (RG w H h (some x)) 4 (up w P Q (some x) i) (dn Q (some x) i)≠0:=by
  rw[up,dn,aIo 4 a.hc (a.sheet.pd i)]
  exact ay3 (a.fn i) _ _
 have kh(i:I):X^(4*j+u)∣form (RG w H h (some x)) 4 (up w P Q (some x) i) (dn Q (some x) i):=by
  rw[<- b i,agb]
  simpa using pow_rootMultiplicity_dvd (form (RG w H h (some x)) 4 (up w P Q (some x) i) (dn Q (some x) i)) (0:L)
 obtain⟨rk,y,ye,sl,m⟩:=a.cpp x N F
 obtain⟨D,S,M,C,W,T⟩:=mik N un r hd.le (natDegree_map_le.trans fd) bd R rk ye sl m kh
 have q:D.coeff 14≠0:=by rw[M,bdf];exact ay3 top _ _
 have s:1<ald w G g (some x)->D.map (evalRingHom 0)≠0:=fun p=>W p (a.bPQ _ R)
 have k:aoi (agb w H 4 h P Q (some x)) (p (some x)) (ald w G g (some x))=
     fun _=>3*(4*j+u)+2*ald w G g (some x):=by funext i;rw[aoi,b,pe];simp
 unfold aDV at v ⊢
 rw[k]
 simp only[k] at v
 have A:(∑i,(agb w H 4 h P Q (some x) i:ℝ))=n*(4*j+u):=by
   simp only[b,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,n]
 rw[A,aSx,<-C]
 unfold urT
 rw[if_pos rfl,<-M]
 rw[<-C] at z
 unfold agb at b
 rw[t] at hd z fn b ⊢
 exact aG5.lod o hd S z pr s q (fun i=>ay3 (a.sheet.qn i) _ _)
    (a.sheet.brn _) fn T b v jp
