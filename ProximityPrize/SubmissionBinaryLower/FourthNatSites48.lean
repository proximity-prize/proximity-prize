import ProximityPrize.SubmissionBinaryLower.BlockFourthTJetInput50
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.DarbouxM4Lift51
set_option Elab.async false
set_option linter.all false
section UnitBlockFourthPoleDuoCount50
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
lemma hzf(x:Pin f w g P Az){j:K}(k:j∈u.V)(G:q=1\/q=2)(y:IsCoprime (p.r j) v.t):
  aDZ (x.d j (u.good j k).mem).D v.t:=by
 let d:=x.d j (u.good j k).mem
 obtain⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.hze x k G y
 rw[x.m2 _ (u.good j k).mem] at pe
 rw[x.m1 _ (u.good j k).mem] at pm
 rw[x.c _ (u.good j k).mem] at dc
 have l:7<=u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.umv j (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have XA (i l:Fin 7)(h:i≠l):IsCoprime (v.t^2) (m l*n i-m i*n l):=by
  exact(u.ftr j G y (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have H (i:Fin 7):=T47.hIP d.D v.t (p.r j) v.V p.r₁ A B M E m n i
  ((x.a j (u.good j k).mem).symm.trans pa) ((x.b j (u.good j k).mem).symm.trans pb) pm pe v.tn
  ((x.aRv p j (u.good j k).mem _ _).symm.trans (u.fvN x k (e i).property)) da db dc
  (p.r j*w.P (z i)) (C (j^q)+C ((z i)^q)) (by simp only[map_add,derivative_C,zero_add]) (by unfold m umv denom NO.u HE.x;ring)
  (by unfold n Iu.r HE.x;linear_combination -C (j^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have o:=T47.solve m n _ _ XA H
 have s (R:K[X])(h:v.t^2∣v.t*R):v.t∣R:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-pow_two])
 exact⟨A,B,M,E,_,_,(x.a j (u.good j k).mem).symm.trans pa,(x.b j (u.good j k).mem).symm.trans pb,
  pm,pe,y.symm.mul_right v.XA,o 5,o 3,o 1,s _ (o 2),s _ (o 4),s _ (o 6)⟩
end HE.Iu.NO.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace akH
structure bOQ (t:K[X])(f h H:BiPoly K):Prop where
 td:anO t H 0
 hd:H.natDegree<=4
 XA:IsCoprime t (H.coeff 0)
 lift: ∃(g:K[X])(A Z₀:BiPoly K),h=C g*H/\f=A+Z₀*H /\
  anO t A 0/\A.natDegree<=6/\anO t Z₀ 1/\Z₀.natDegree<=2
def bQh(t:K[X])(H:BiPoly K)(m U D:ℕ)(Q:BiPoly K):Prop:=
 ∃P R:BiPoly K,Q=H^m*P+R/\P.natDegree<=U/\anO t R D
variable {t:K[X]}{H f h:BiPoly K}{s n J m U D:ℕ}
lemma bQh.sum{ι:Type}{I:Finset ι}(F:ι->BiPoly K)
  (b:∀i∈I,bQh t H m U D (F i)):bQh t H m U D (∑i∈I,F i):=by
 classical
 induction I using Finset.induction_on with
 | empty=>exact⟨0,0,by simp,by simp,fun _=>by simp⟩
 | @insert a S ha ih=>
  obtain⟨P₁,R₁,p₁,d₁,t₁⟩:=b a (Finset.mem_insert_self _ _)
  obtain⟨P₂,R₂,p₂,d₂,t₂⟩:=ih (fun i c=>b i (Finset.mem_insert_of_mem c))
  refine⟨P₁+P₂,R₁+R₂,?_,(natDegree_add_le _ _).trans (max_le d₁ d₂),?_⟩
  ·rw[Finset.sum_insert ha,p₁,p₂];ring
  ·intro k;rw[coeff_add];exact dvd_add (t₁ k) (t₂ k)
lemma bOQ.fk1(p:bOQ t f h H)(z:n<=s)(B:s<=J)
  (j:ℕ)(x:j<=s)(W:BiPoly K)(b:W.natDegree<=J-j):
  bQh t H (s-n) (J+s+4*n) (J-n) (W*f^j*h^(s-j)):=by
 obtain⟨g,A,Z₀,hg,fg,at₀,ad,zt,zd⟩:=p.lift
 rw[hg,fg,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply bQh.sum
 intro i r
 have w:i<=j:=Nat.le_of_lt_succ (Finset.mem_range.mp r)
 let P:=W*A^i*Z₀^(j-i)*(↑(j.choose i):BiPoly K)*(C g)^(s-j)
 have e:W*(A^i*(Z₀*H)^(j-i)*↑(j.choose i))*(C g*H)^(s-j)=H^(s-i)*P:=by
  unfold P
  rw[mul_pow,mul_pow,show s-i=(j-i)+(s-j) by omega,pow_add]
  ring
 rw[e]
 by_cases y:i<=n
 ·refine⟨H^(n-i)*P,0,by rw[add_zero,<-mul_assoc (H^(s-n)) (H^(n-i)),<-pow_add,show s-n+(n-i)=s-i by omega],?_,fun _=>by simp⟩
  have c:(A^i).natDegree<=i*6:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ ad
  have d:(Z₀^(j-i)).natDegree<=(j-i)*2:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ zd
  have l:(H^(n-i)).natDegree<=(n-i)*4:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ p.hd
  have m:(↑(j.choose i):BiPoly K).natDegree<=0:=by simp
  have o:((C g)^(s-j)).natDegree<=0:=by simp[natDegree_pow]
  have q:P.natDegree<=J-j+i*6+(j-i)*2+0+0:=
   natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add b c)) d)) m)) o)
  exact natDegree_mul_le.trans ((Nat.add_le_add l q).trans (by omega))
 ·refine⟨0,H^(s-i)*P,by rw[mul_zero,zero_add],by simp,?_⟩
  have v:anO t (↑(j.choose i):BiPoly K) 0:=anO.small (by simp)
  have u:anO t (C g) 0:=anO.small (by simp)
  have a:=(p.td.pow (s-i)).mul ((((anO.small (t:=t) b).mul (at₀.pow i)).mul (zt.pow (j-i))).mul v |>.mul (u.pow (s-j)))
  intro k
  exact(pow_dvd_pow _ (by omega)).trans (a k)
lemma bOQ.res{F G:ContactPoly K}(p:bOQ t (F.coeff 0) (F.coeff 1) H)
  (c:n<=s)(d:s<=J)(a:∀j,(G.coeff j).natDegree<=J-j):
  bQh t H (s-n) (J+s+4*n) (J-n) (F.resultant G 1 s):=by
 rw[unr]
 apply bQh.sum
 intro j b
 exact p.fk1 c d j (Nat.le_of_lt_succ (Finset.mem_range.mp b)) _ (a j)
end akH
end
end ProximityPrize.SubmissionBinaryLower.DC
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open Ew jZ ubw TK ucZ ucK ucb
open ubr ugW DC DC.akH
namespace UG
noncomputable section
section
set_option maxHeartbeats 2000000
variable {t:K[X]}
structure fPE (D:kA)(t:K[X]) where
 g:K[X]
 A:K[X]
 B:K[X]
 C₀:K[X]
 ρ:K[X]
 κ:K[X]
 XA:IsCoprime t C₀
 a:D.gj 2=t^4*(g*A)
 b:D.gj 1=t^2*(g*B)
 c:D.gj 0=g*C₀
 m:∃m:K[X],Mi D 1=t*m/\t∣m-κ*C₀
 n:∃n:K[X],Mi D 2=t^3*n/\t∣n-κ*B
 k:t∣κ*A
 da:t∣(g*A).derivative-ρ*A
 db:t∣(g*B).derivative-ρ*B
 dc:t∣(g*C₀).derivative-ρ*C₀
lemma lKv(y:t≠0)(q:aDZ D t)
  (e:∀x:L₀,VH x t=0->VH x (D.gj 0)=0->VH x (D.gj 0).derivative≠0):
  Nonempty (fPE D t):=by
 obtain⟨A,B,m,n,H,W,ha,hb,hm,hn,cp,da,db,dc,pm,pn,pk⟩:=q
 let g:=EuclideanDomain.gcd t (D.gj 0)
 have w:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have o:g∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 have C:IsCoprime g (D.gj 0).derivative:=by
  apply(amh _ _).mpr
  intro x
  by_cases h:VH x g=0
  ·have l {p:K[X]}(d:g∣p):VH x p=0:=by obtain⟨u,rfl⟩:=d;rw[map_mul,h,zero_mul]
   exact .inr (e x (l w) (l o))
  exact .inl h
 have k (a:K[X])(da:t^2∣(t*H*a).derivative):g∣a:=by
  have d:=w.trans (uhr.uw3 y cp da dc)
  rw[derivative_mul] at d
  exact C.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right o a.derivative)).mp d)
 obtain⟨a,rfl⟩:=k A da
 obtain⟨b,rfl⟩:=k B db
 obtain⟨c,hc⟩:=o
 have s:IsCoprime t c:=by
  apply(amh _ _).mpr
  intro x
  by_contra! h
  have v:VH x (D.gj 0)=0:=by rw[hc,map_mul,h.2,mul_zero]
  have E:VH x g=0:=by
   unfold g
   rw[EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,h.1,v]
   ring
  apply e x h.1 v
  rw[hc,derivative_mul,map_add,map_mul,map_mul,h.2,E]
  ring
 rw[hc] at dc pm
 have z:t∣(t*H).derivative*g:=by
  apply s.dvd_of_dvd_mul_right
  rw[mul_assoc]
  rw[derivative_mul] at dc
  exact(dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right t H) (g*c).derivative)).mp
   ((dvd_pow_self _ (by decide:2≠0)).trans dc)
 obtain⟨L,hl⟩:=z
 obtain⟨U,V,uv⟩:=cp
 have j (p r:K[X])(d:t∣H*p+r):t∣p-(-V)*r:=by
  rw[show p-(-V)*r=V*(H*p+r)+t*(U*p) by linear_combination -p*uv]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _)
 have f (p:K[X])(dp:t^2∣(t*H*(g*p)).derivative):t∣(g*p).derivative-(-V*L)*p:=by
  rw[derivative_mul,<-mul_assoc (t*H).derivative g,hl,pow_two,add_comm]
   at dp
  rw[mul_assoc t H,mul_assoc t L,<-mul_add] at dp
  rw[mul_assoc (-V) L]
  exact j _ _ ((mul_dvd_mul_iff_left y).mp dp)
 refine⟨⟨g,a,b,c,-V*L,-V*(W*g),s,ha,hb,hc,⟨m,hm,?_⟩,⟨n,hn,?_⟩,?_,f _ da,f _ db,f _ dc⟩⟩
 ·rw[mul_assoc (-V),mul_assoc W]
  exact j _ _ pm
 ·rw[mul_assoc (-V),mul_assoc W]
  exact j _ _ pn
 ·rw[mul_assoc (-V),mul_assoc W]
  exact dvd_mul_of_dvd_right pk _
end
section
set_option maxHeartbeats 700000
variable {t:K[X]}
lemma utF{A B:BiPoly K}{d:ℕ}(a:anO t A d)(b:anO t B d):
 anO t (A+B) d:=fun k=>by rw[coeff_add];exact dvd_add (a k) (b k)
lemma u83{d i:ℕ}{u:K[X]}(h:t^(i-d)∣u):
  anO t (C u*X^i) d:=by
 intro k
 rw[coeff_C_mul_X_pow]
 split_ifs with e
 ·subst k;exact h
 ·exact dvd_zero _
lemma uzb(t:K[X])(k:ℕ)(u:K[X]):anO t (C (t^k*u)*X^k) 0:=by
 apply u83
 rw[Nat.sub_zero]
 exact dvd_mul_right _ _
lemma eij(u t:K[X]):anO t (C u) 0:=anO.small (by simp)
lemma uqp(d:ℕ)(u:K[X]){i:ℕ}(a:i<=d):
  (C u*X^i).natDegree<=d:=by
 apply natDegree_mul_le.trans
 simpa using a
lemma lKr(p:fPE D t):
  ∃H,bOQ t D.f0 D.f1 H:=by
 obtain⟨m,hm,α₂,hα₂⟩:=p.m
 obtain⟨n,hn,α₄,hα₄⟩:=p.n
 obtain⟨α₆,hα₆⟩:=p.k
 obtain⟨α₅,hα₅⟩:=p.da
 obtain⟨α₃,hα₃⟩:=p.db
 obtain⟨α₁,hα₁⟩:=p.dc
 let H:BiPoly K:=C (t^4*p.A)*X^4+C (t^2*p.B)*X^2+C p.C₀
 let A:BiPoly K:=C (Mi D 0)+C (t^1*α₁)*X^1+C (t^2*α₂)*X^2+C (t^3*α₃)*X^3+
  C (t^4*α₄)*X^4+C (t^5*α₅)*X^5+C (t^6*(-α₆))*X^6
 let W:BiPoly K:=C p.ρ*X^1+C (t*p.κ)*X^2
 refine⟨H,?_,?_,?_,⟨p.g,A,W,?_,?_,?_,?_,?_,?_⟩⟩
 ·unfold H
  exact utF (utF (u83 (dvd_mul_right _ _)) (u83 (dvd_mul_right _ _))) (eij _ _)
 ·unfold H
  exact(natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (uqp _ _ (by decide)))) (by simp))
 ·simpa [H,coeff_add,coeff_C_mul_X_pow] using p.XA
 ·rw[h0,p.a,p.b,p.c]
  unfold H
  simp only[map_mul]
  ring
 ·rw[ugW.f0,p.c,p.b,p.a,hm,hn,show derivative (t^2*(p.g*p.B))=t^2*(p.g*p.B).derivative by rw[derivative_mul,RA,zero_mul,zero_add],
   show derivative (t^4*(p.g*p.A))=t^4*(p.g*p.A).derivative by rw[derivative_mul,ufG,zero_mul,zero_add]]
  rw[sub_eq_iff_eq_add.mp hα₁,sub_eq_iff_eq_add.mp hα₂,sub_eq_iff_eq_add.mp hα₃,
   sub_eq_iff_eq_add.mp hα₄,sub_eq_iff_eq_add.mp hα₅]
  unfold H W A
  simp only[map_mul,map_add,map_neg,map_pow]
  have q:=congrArg (C:K[X]→+*(BiPoly K)) hα₆
  simp only[map_mul] at q
  linear_combination -(C t)^5*(X:BiPoly K)^6*q
 ·exact utF (utF (utF (utF (utF (utF (eij (Mi D 0) t) (uzb t 1 α₁)) (uzb t 2 α₂)) (uzb t 3 α₃)) (uzb t 4 α₄)) (uzb t 5 α₅)) (uzb t 6 (-α₆))
 ·have d {u v:BiPoly K}:u.natDegree<=6->v.natDegree<=6->(u+v).natDegree<=6:=fun a b=>(natDegree_add_le _ _).trans (max_le a b)
  exact d (d (d (d (d (d (show (C (Mi D 0):BiPoly K).natDegree<=6 by simp) (uqp 6 (t^1*α₁) (i:=1) (by decide))) (uqp 6 (t^2*α₂) (i:=2) (by decide))) (uqp 6 (t^3*α₃) (i:=3) (by decide))) (uqp 6 (t^4*α₄) (i:=4) (by decide))) (uqp 6 (t^5*α₅) (i:=5) (by decide))) (uqp 6 (t^6*(-α₆)) (i:=6) (by decide))
 ·unfold W
  apply utF
  ·exact u83 (i:=1) (u:=p.ρ) (one_dvd _)
  ·exact u83 (i:=2) (u:=t*p.κ) (by change t^1∣t*p.κ;rw[pow_one];exact dvd_mul_right _ _)
 ·unfold W
  exact(natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (uqp _ _ (by decide)))
lemma mkc{F G H:BiPoly K}(h:bOQ t F G H){u:K[X]}(b:u∣t):bOQ u F G H:=by
 have a {q:ℕ}{A:BiPoly K}(v:anO t A q):anO u A q:=fun k=>(pow_dvd_pow_of_dvd b _).trans (v k)
 obtain⟨g,A,Z₀,hm,fm,at₀,ad,zt,zd⟩:=h.lift
 exact⟨a h.td,h.hd,h.XA.of_isCoprime_of_dvd_left b,⟨g,A,Z₀,hm,fm,a at₀,ad,a zt,zd⟩⟩
end
end
end UG
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace akH
section
variable {t:K[X]}{H f h P Q R:BiPoly K}{s n J m U D:ℕ}
lemma anO.jaT(d:anO t H 0)(f:IsCoprime t (H.coeff 0))
  (o:P.natDegree<=U)
  (b:∀l ≤ U,t^(l-D)∣(H*P).coeff l):anO t P D:=by
 intro l
 induction l using Nat.strong_induction_on with
 | ind l ih=>
  by_cases n:l<=U
  ·have h:=b l n
   rw[coeff_mul,<-Finset.sum_erase_add _ _ (show (0,l)∈_root_.Finset.HasAntidiagonal.antidiagonal l by simp)] at h
   apply f.pow_left.dvd_of_dvd_mul_left
   refine(dvd_add_right ?_).mp h
   apply Finset.dvd_sum
   intro g c
   have⟨ne,c⟩:=Finset.mem_erase.mp c
   obtain⟨j,k⟩:=g
   have e:j+k=l:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp c
   have m:k< l:=by by_contra! h;exact ne (by simp[show j=0 by omega,show k=l by omega])
   have a:=mul_dvd_mul (d j) (ih k m)
   rw[<-pow_add] at a
   exact(pow_dvd_pow _ (by omega)).trans a
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< l)]
   exact dvd_zero _
lemma hO6(e:K[X])(b:anO t R D):anO t (projection e R) (D+1):=by
 intro k
 rw[byP]
 have a:=cRV e _ t ((k-D)/2) ((pow_dvd_pow _ (by omega:2*((k-D)/2)<=k-D)).trans (b k))
 exact(pow_dvd_pow _ (by omega:k-(D+1)<=2*((k-D)/2))).trans a
lemma l9S(e:K[X])(c:bQh t H m U D Q)(j:m%2=0)
  (u:anO t H 0)(o:IsCoprime t (H.coeff 0))
  (g:∀l ≤ U,t^(l-(D+1))∣(projection e Q).coeff l):
  anO t (projection e Q) (D+1):=by
 obtain⟨P,R,eQ,pd,rt⟩:=c
 have s:KN (H^m)=0:=by
  rw[show m=m/2+m/2 by omega,pow_add,ar0,mul_comm (H^(m/2)),CharTwo.add_self_eq_zero]
 have h:projection e Q=H^m*projection e P+projection e R:=by
  have d:KN (H^m*P+R)=KN (H^m*P)+KN R:=by apply Polynomial.ext;intro k;rw[coeff_dXBi,coeff_add,derivative_add,coeff_add,coeff_dXBi,coeff_dXBi]
  rw[eQ,projection,d,ar0,s,projection,projection]
  ring
 have b:anO t (H^m) 0:=by simpa using u.pow m
 have f:IsCoprime t ((H^m).coeff 0):=by rw[coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero];exact o.pow_right
 have p:(projection e P).natDegree<=U:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k q
  rw[byP,coeff_eq_zero_of_natDegree_lt (pd.trans_lt q),derivative_zero,mul_zero,zero_add]
 have a:=hO6 e rt
 have v:anO t (projection e P) (D+1):=by
  apply b.jaT f p
  intro l r
  have n:=g l r
  rw[h,coeff_add] at n
  exact(dvd_add_left (a l)).mp n
 intro k
 rw[h,coeff_add]
 exact dvd_add (by simpa using (b.mul v) k) (a k)
end
section
def uwe(s J k:ℕ):=min (3*s/10-1) ((k-J-(s+16))/8)
def urf(s J k:ℕ):=(k-J)/2+uwe s J k
def a5W(s J d:ℕ):=
 Σ k:Fin (J+4*s+1),Fin ((2*s-urf s J k.val)*d)
instance (s J d:ℕ):Fintype (a5W s J d):=by unfold a5W;infer_instance
private lemma m2t(e t:K[X])(m:ℕ)(p q:K[X])(i:ℕ):
  ((span e (p+q))%ₘ(t^m)).coeff i=((span e p)%ₘ(t^m)).coeff i+((span e q)%ₘ(t^m)).coeff i:=by
 simp only[span,derivative_add,mul_add,add_add_add_comm,add_modByMonic,coeff_add]
private lemma m2r(e t:K[X])(m:ℕ)(c:K)(p:K[X])(i:ℕ):
  ((span e (c•p))%ₘ(t^m)).coeff i=c*((span e p)%ₘ(t^m)).coeff i:=by
 simp only[span,derivative_smul,mul_smul_comm,<-smul_add,smul_modByMonic,Polynomial.coeff_smul,smul_eq_mul]
def fqK(e t:K[X])(s J:ℕ):
  BiPoly K→ₗ[K] (a5W s J t.natDegree->K) where
 toFun Q k:=((span e (Q.coeff k.1))%ₘ(t^(4*s))).coeff
  (2*(urf s J k.1.val*t.natDegree+k.2))
 map_add' Q R:=funext fun k=>by rw[coeff_add,m2t];rfl
 map_smul' c Q:=funext fun k=>by rw[Polynomial.coeff_smul,m2r];rfl
open ul7
lemma jco(e t:K[X])(s J:ℕ)(a:Monic t)(b:e.derivative=1)
  (Q:BiPoly K)(j:Q.natDegree<=J+4*s)
  (base:∀k,(∀l< k,t^(4*s)∣(projection e Q).coeff l)->
    t^(2*urf s J k)∣(projection e Q).coeff k)
  (zero:fqK e t s J Q=0):
  C (t^(4*s))∣projection e Q:=by
 refine(C_dvd_iff_dvd_coeff _ _).mpr ?_
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases g:k<=J+4*s
  ·have h:=base k ih
   rw[show 4*s=2*(2*s) by omega]
   have f:t^(2*urf s J k)∣span e (Q.coeff k):=by rw[byP] at h;exact h
   have c:span e (span e (Q.coeff k))=span e (Q.coeff k):=by
    rw[span,dyX _ _ b,mul_zero,add_zero]
   have d:=mFX e (span e (Q.coeff k)) t (urf s J k) (2*s) b f a (by
    intro i
    rw[c,show 2*(2*s)=4*s by omega]
    exact congrFun zero ⟨⟨k,Nat.lt_succ_of_le g⟩,i⟩)
   rw[c] at d
   rw[byP]
   exact d
  ·rw[byP,coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),derivative_zero,mul_zero,zero_add]
   exact dvd_zero _
lemma mLB(e t:K[X])(s J:ℕ)(a:Monic t)(m:e.derivative=1)
  (h f H Q:BiPoly K)(p:als f h Q=0)
  (q:KN f=0)(XA:IsCoprime (C t) (projection e h))
  (v:Q.natDegree<=J+4*s)(c:anO t Q J)
  (g:s%2=0)(x:s<=J)(d:bOQ t f h H)
  (b:∀n ≤ s,bQh t H (s-n) (J+s+4*n) (J-n) Q)
  (zero:fqK e t s J Q=0):
  C (t^(4*s))∣Q:=by
 apply recover t e h f Q p q XA
 refine jco e t s J a m Q v ?_ zero
 intro k u
 by_cases r:uwe s J k=0
 ·rw[byP,urf,r,add_zero]
  exact cRV e _ t _ ((pow_dvd_pow _ (by omega:2*((k-J)/2)<=k-J)).trans (c k))
 let n:=2*(uwe s J k+1)
 have j:n<=s/\J+s+4*n< k/\s+5*n<=4*s:=by
  unfold n
  unfold uwe at *
  omega
 have o:=l9S e (b n j.1) (by unfold n;omega) d.td d.XA (by
  intro l w
  exact(pow_dvd_pow _ (by omega:l-(J-n+1)<=4*s)).trans (u l (by omega)))
 exact(pow_dvd_pow _ (by unfold urf;unfold n;omega:2*urf s J k<=k-(J-n+1))).trans (o k)
end
section
structure bQ2 (t e:K[X])(f h H:BiPoly K):Prop where
 td:anO t H 0
 hd:H.natDegree<=4
 XA:IsCoprime t (H.coeff 0)
 lift: ∃(g:K[X])(A Z₀:BiPoly K),h=C g*H/\f=C (e^2)*A+Z₀*H /\
  anO t A 0/\A.natDegree<=5/\anO t Z₀ 1/\Z₀.natDegree<=1
def bQg(t e:K[X])(H:BiPoly K)(m U D n:ℕ)(Q:BiPoly K):Prop:=
 ∃P R:BiPoly K,Q=H^m*P+C (e^(2*n))*R/\P.natDegree<=U/\anO t R D
variable {t e:K[X]}{H f h:BiPoly K}{s n J m U D:ℕ}
lemma bQg.sum{ι:Type}{I:Finset ι}(F:ι->BiPoly K)
  (b:∀i∈I,bQg t e H m U D n (F i)):bQg t e H m U D n (∑i∈I,F i):=by
 classical
 induction I using Finset.induction_on with
 | empty=>exact⟨0,0,by simp,by simp,fun _=>by simp⟩
 | @insert a S ha ih=>
  obtain⟨P₁,R₁,p₁,d₁,t₁⟩:=b a (Finset.mem_insert_self _ _)
  obtain⟨P₂,R₂,p₂,d₂,t₂⟩:=ih (fun i c=>b i (Finset.mem_insert_of_mem c))
  refine⟨P₁+P₂,R₁+R₂,?_,(natDegree_add_le _ _).trans (max_le d₁ d₂),?_⟩
  ·rw[Finset.sum_insert ha,p₁,p₂];ring
  ·intro k;rw[coeff_add];exact dvd_add (t₁ k) (t₂ k)
lemma bQ2.fk1(p:bQ2 t e f h H)(L:n<=s)(M:s<=J)
  (j:ℕ)(E:j<=s)(W:BiPoly K)(d:W.natDegree<=J-j):
  bQg t e H (s-n) (J+4*n) (J-n) n (W*f^j*h^(s-j)):=by
 obtain⟨g,A,Z₀,hg,fg,at₀,ad,zt,zd⟩:=p.lift
 rw[hg,fg,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply bQg.sum
 intro i x
 have D:i<=j:=Nat.le_of_lt_succ (Finset.mem_range.mp x)
 let a:=W*A^i*Z₀^(j-i)*(↑(j.choose i):BiPoly K)*(C g)^(s-j)
 let P:=(C (e^2))^i*a
 have w:W*((C (e^2)*A)^i*(Z₀*H)^(j-i)*↑(j.choose i))*(C g*H)^(s-j)=H^(s-i)*P:=by
  unfold P a
  rw[mul_pow,mul_pow,show s-i=(j-i)+(s-j) by omega,pow_add]
  ring
 rw[w]
 by_cases G:i<=n
 ·refine⟨H^(n-i)*P,0,by rw[mul_zero,add_zero,<-mul_assoc (H^(s-n)) (H^(n-i)),<-pow_add,show s-n+(n-i)=s-i by omega],?_,fun _=>by simp⟩
  have m:(A^i).natDegree<=i*5:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ ad
  have o:(Z₀^(j-i)).natDegree<=(j-i)*1:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ zd
  have q:(H^(n-i)).natDegree<=(n-i)*4:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ p.hd
  have l:((C (e^2))^i).natDegree<=0:=by simp[natDegree_pow]
  have r:(↑(j.choose i):BiPoly K).natDegree<=0:=by simp
  have u:((C g)^(s-j)).natDegree<=0:=by simp[natDegree_pow]
  have b:a.natDegree<=J-j+i*5+(j-i)*1+0+0:=
   natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add d m)) o)) r)) u)
  have v:P.natDegree<=0+(J-j+i*5+(j-i)*1+0+0):=natDegree_mul_le.trans (Nat.add_le_add l b)
  exact natDegree_mul_le.trans ((Nat.add_le_add q v).trans (by omega))
 ·refine⟨0,H^(s-i)*a*(C (e^2))^(i-n),?_,by simp,?_⟩
  ·rw[mul_zero,zero_add,pow_mul,map_pow]
   unfold P
   rw[show (C (e^2))^i=(C (e^2))^n*(C (e^2))^(i-n) by rw[<-pow_add,Nat.add_sub_of_le (by omega)]]
   ring
  have B:anO t (↑(j.choose i):BiPoly K) 0:=anO.small (by simp)
  have z:anO t (C g) 0:=anO.small (by simp)
  have c:=(p.td.pow (s-i)).mul ((((anO.small (t:=t) d).mul (at₀.pow i)).mul (zt.pow (j-i))).mul B |>.mul (z.pow (s-j)))
  have y:anO t ((C (e^2))^(i-n)) 0:=anO.small (by simp[natDegree_pow])
  intro k
  exact(pow_dvd_pow _ (by omega)).trans ((c.mul y) k)
lemma bQ2.res{F G:ContactPoly K}(p:bQ2 t e (F.coeff 0) (F.coeff 1) H)
  (c:n<=s)(d:s<=J)(a:∀j,(G.coeff j).natDegree<=J-j):
  bQg t e H (s-n) (J+4*n) (J-n) n (F.resultant G 1 s):=by
 rw[unr]
 apply bQg.sum
 intro j b
 exact p.fk1 c d j (Nat.le_of_lt_succ (Finset.mem_range.mp b)) _ (a j)
end
section
variable {t T E:K[X]}{H f h P Q R:BiPoly K}{s n J m U D:ℕ}
lemma anO.iX2(f:anO t H 0)(g:IsCoprime t (H.coeff 0))
  (m:E∣t)(d:ℕ)(q:P.natDegree<=U)
  (b:∀l ≤ U,t^(l-D)*E^d∣(H*P).coeff l): ∀l,t^(l-D)*E^d∣P.coeff l:=by
 intro l
 induction l using Nat.strong_induction_on with
 | ind l ih=>
  by_cases p:l<=U
  ·have h:=b l p
   rw[coeff_mul,<-Finset.sum_erase_add _ _ (show (0,l)∈_root_.Finset.HasAntidiagonal.antidiagonal l by simp)] at h
   apply(g.pow_left.mul_left (g.of_isCoprime_of_dvd_left m).pow_left).dvd_of_dvd_mul_left
   refine(dvd_add_right ?_).mp h
   apply Finset.dvd_sum
   intro n c
   have⟨ne,c⟩:=Finset.mem_erase.mp c
   obtain⟨j,k⟩:=n
   have e:j+k=l:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp c
   have o:k< l:=by by_contra! h;exact ne (by simp[show j=0 by omega,show k=l by omega])
   have a:=mul_dvd_mul (f j) (ih k o)
   rw[<-mul_assoc,<-pow_add] at a
   exact(mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_refl _)).trans a
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< l)]
   exact dvd_zero _
lemma l9A(e:K[X])(g:bQg t E H m U D n Q)(w:E∣t){r:ℕ}(M:r<=n)(q:m%2=0)
  (G:anO t H 0)(u:IsCoprime t (H.coeff 0))
  (o:∀l ≤ U,t^(l-(D+1))*E^(2*r)∣(projection e Q).coeff l):
  ∀l,t^(l-(D+1))*E^(2*r)∣(projection e Q).coeff l:=by
 obtain⟨P,R,eQ,pd,rt⟩:=g
 have B:KN (H^m)=0:=by
  rw[show m=m/2+m/2 by omega,pow_add,ar0,mul_comm (H^(m/2)),CharTwo.add_self_eq_zero]
 have p:projection e Q=H^m*projection e P+C (E^(2*n))*projection e R:=by
  let b:BiPoly K:=C (E^(2*n))
  have d:KN (H^m*P+b*R)=KN (H^m*P)+KN (b*R):=by apply Polynomial.ext;intro k;rw[coeff_dXBi,coeff_add,derivative_add,coeff_add,coeff_dXBi,coeff_dXBi]
  have x:KN b=0:=by
   apply Polynomial.ext;intro k
   simp only[b,coeff_dXBi,coeff_C,coeff_zero]
   split<;>simp only[even_pow,derivative_zero]
  rw[eQ,projection,d,ar0,ar0 b,B,x,projection,projection]
  unfold b
  ring
 have f:anO t (H^m) 0:=by simpa using G.pow m
 have h:IsCoprime t ((H^m).coeff 0):=by rw[coeff_zero_eq_eval_zero,eval_pow,<-coeff_zero_eq_eval_zero];exact u.pow_right
 have v:(projection e P).natDegree<=U:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k z
  rw[byP,coeff_eq_zero_of_natDegree_lt (pd.trans_lt z),derivative_zero,mul_zero,zero_add]
 have c(l:ℕ):t^(l-(D+1))*E^(2*r)∣(C (E^(2*n))*projection e R).coeff l:=by
  rw[coeff_C_mul,mul_comm (E^(2*n))]
  exact mul_dvd_mul (hO6 e rt l) (pow_dvd_pow _ (by omega))
 have L:∀l,t^(l-(D+1))*E^(2*r)∣(projection e P).coeff l:=by
  apply f.iX2 h w _ v
  intro l A
  have s:=o l A
  rw[p,coeff_add] at s
  exact(dvd_add_left (c l)).mp s
 intro k
 rw[p,coeff_add]
 refine dvd_add ?_ (c k)
 rw[coeff_mul]
 apply Finset.dvd_sum
 intro J y
 obtain⟨j,l⟩:=J
 have e:j+l=k:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp y
 have a:=mul_dvd_mul (f j) (L l)
 rw[<-mul_assoc,<-pow_add] at a
 exact(mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_refl _)).trans a
end
section
lemma iH6(e P t a:K[X])(n:ℕ)(p:e.derivative=1)
  (s:a≠0)(u:a^2∣P)(d:a∣t^n)(f:Monic t)
  (test:∀i:Fin (n*t.natDegree-a.natDegree),
   ((span e P)%ₘ(t^(2*n))).coeff (2*(a.natDegree+i))=0):
  t^(2*n)∣span e P:=by
 have r:=cRV e P a 1 (by rwa [mul_one])
 let R:=(span e P)%ₘ(t^(2*n))
 have b:=f.pow (2*n)
 have g:R.derivative=0:=fTs _ _ b (dyX _ _ p) (even_pow _ _)
 apply(modByMonic_eq_zero_iff_dvd b).mp
 change R=0
 by_contra l
 have j:a^2∣R:=by
  unfold R
  rw[modByMonic_eq_sub_mul_div]
  exact dvd_sub r (dvd_mul_of_dvd_left (show a^2∣t^(2*n) by rw[mul_comm 2 n,pow_mul];exact pow_dvd_pow_of_dvd d _) _)
 have k:=natDegree_le_of_dvd j l
 have c:degree R< degree (t^(2*n)):=degree_modByMonic_lt _ b
 rw[degree_eq_natDegree l,degree_eq_natDegree b.ne_zero,Nat.cast_lt,natDegree_pow] at c
 rw[natDegree_pow] at k
 have q:R.coeff R.natDegree=0:=by
  rcases(show ∃m:ℕ,R.natDegree=2*m\/R.natDegree=2*m+1 from ⟨R.natDegree/2,by omega⟩)
    with ⟨m,o|o⟩
  ·rw[mul_assoc] at c
   have h:m-a.natDegree< n*t.natDegree-a.natDegree:=by omega
   have e:=test ⟨_,h⟩
   change R.coeff (2*(a.natDegree+(m-a.natDegree)))=0 at e
   rwa [show 2*(a.natDegree+(m-a.natDegree))=R.natDegree by omega] at e
  ·have h:=congrArg (fun Q:K[X]=>Q.coeff (2*m)) g
   simp only[coeff_derivative,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,
    CharTwo.two_eq_zero (R:=K),zero_mul,zero_add,mul_one] at h
   rwa [o]
 exact leadingCoeff_ne_zero.mpr l q
def avl(s J k:ℕ):=min (2*s/5) ((k-J)/8-1)
def lo50(s J k:ℕ):=5*avl s J k
def av9(s J k:ℕ):=min (2*s) (7*avl s J k)
def u6i(s J k d l:ℕ):=lo50 s J k*d+(av9 s J k-lo50 s J k)*l
def uru(s J d l:ℕ):=
 Σ k:Fin (J+4*s+1),Fin (2*s*d-u6i s J k.val d l)
instance (s J d l:ℕ):Fintype (uru s J d l):=by unfold uru;infer_instance
def b4g(t E:K[X])(s J k:ℕ):=t^(lo50 s J k)*E^(av9 s J k-lo50 s J k)
lemma liK(t E:K[X])(a:E∣t)(s J k:ℕ):
  b4g t E s J k∣t^(2*s):=by
 refine(mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd a _)).trans ?_
 rw[<-pow_add]
 apply pow_dvd_pow
 unfold lo50 av9 avl
 omega
def en3(e t E:K[X])(s J:ℕ):
  BiPoly K→ₗ[K] (uru s J t.natDegree E.natDegree->K) where
 toFun Q k:=((span e (Q.coeff k.1))%ₘ(t^(4*s))).coeff
  (2*(u6i s J k.1.val t.natDegree E.natDegree+k.2))
 map_add' Q R:=funext fun k=>by rw[coeff_add,m2t];rfl
 map_smul' c Q:=funext fun k=>by rw[Polynomial.coeff_smul,m2r];rfl
open ul7
lemma iYU(e t E:K[X])(f:E∣t)(s J:ℕ)(a:Monic t)(c:e.derivative=1)
  (Q:BiPoly K)(q:Q.natDegree<=J+4*s)
  (base:∀k,(∀l< k,t^(4*s)∣(projection e Q).coeff l)->
    (b4g t E s J k)^2∣(projection e Q).coeff k)
  (zero:en3 e t E s J Q=0):
  C (t^(4*s))∣projection e Q:=by
 refine(C_dvd_iff_dvd_coeff _ _).mpr ?_
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases p:k<=J+4*s
  ·have h:=base k ih
   rw[show 4*s=2*(2*s) by omega]
   have n:(b4g t E s J k)^2∣span e (Q.coeff k):=by rw[byP] at h;exact h
   have d:span e (span e (Q.coeff k))=span e (Q.coeff k):=by
    rw[span,dyX _ _ c,mul_zero,add_zero]
   have b:=liK t E f s J k
   have m:=ne_zero_of_dvd_ne_zero (pow_ne_zero _ a.ne_zero) b
   have o:=ne_zero_of_dvd_ne_zero a.ne_zero f
   have j:(b4g t E s J k).natDegree=u6i s J k t.natDegree E.natDegree:=by
    rw[b4g,natDegree_mul (pow_ne_zero _ a.ne_zero) (pow_ne_zero _ o),natDegree_pow,natDegree_pow]
    rfl
   have g:=iH6 e (span e (Q.coeff k)) t (b4g t E s J k) (2*s) c m n b a (by
    rw[j]
    intro i
    rw[d,show 2*(2*s)=4*s by omega]
    exact congrFun zero ⟨⟨k,Nat.lt_succ_of_le p⟩,i⟩)
   rw[d] at g
   rw[byP]
   exact g
  ·rw[byP,coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),derivative_zero,mul_zero,zero_add]
   exact dvd_zero _
end
section
open ul7
lemma iY9(e t E:K[X])(g:E∣t)(s J:ℕ)(b:Monic t)(q:e.derivative=1)
  (h f H Q:BiPoly K)(u:als f h Q=0)
  (v:KN f=0)(XA:IsCoprime (C t) (projection e h))
  (x:Q.natDegree<=J+4*s)(y:anO t Q J)
  (o:s%2=0)(A:s<=J)(m:bQ2 t E f h H)
  (c:∀n ≤ s,bQg t E H (s-n) (J+4*n) (J-n) n Q)
  (zero:en3 e t E s J Q=0):
  C (t^(4*s))∣Q:=by
 apply recover t e h f Q u v XA
 refine iYU e t E g s J b q Q x ?_ zero
 intro k w
 let a:=avl s J k
 let d:=av9 s J k-lo50 s J k
 by_cases p:avl s J k=0
 ·simp[b4g,av9,lo50,p]
 have j:2*a<=s/\J+4*(2*a)< k/\d<=2*a /\
   2*lo50 s J k<=k-(J-2*a+1)/\J+4*(2*a)-(J-2*a+1)+2*d<=4*s:=by
  unfold d av9 lo50 a avl;unfold avl at p
  omega
 have r:=l9A e (c (2*a) j.1) g j.2.2.1 (by omega) m.td m.XA (by
  intro l z
  apply dvd_trans _ (w l (by omega))
  refine(mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd g _)).trans ?_
  rw[<-pow_add]
  exact pow_dvd_pow _ (by omega))
 rw[b4g,mul_pow,<-pow_mul,<-pow_mul]
 exact(mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by unfold d;omega))).trans (r k)
end
section
lemma ei8(n:ℕ):(∑k∈Finset.range (8*n),(k/8+1))=4*n*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[show 8*(n+1)=8*n+8 by omega,Finset.sum_range_add,ih]
  have v:(∑k∈Finset.range 8,((8*n+k)/8+1))=8*(n+1):=by
   calc
    _ = ∑_∈Finset.range 8,(n+1):=by
     apply Finset.sum_congr rfl
     intro k a;replace a:=Finset.mem_range.mp a;omega
    _=_:=by simp
  rw[v];ring
lemma hFl(f:ℕ->ℕ)(n k r a:ℕ)(e:8*n+k=8785)(bound:∀j∈Finset.range 22338,f j<=4400)
  (b:∀i<13553,f i=0)
  (d:∀i<8*n,f (13553+i)=r*(i/8+1))
  (last:∀i< k,f (13553+(8*n+i))=a):
  (∑i∈Finset.range 22338,(4400-f i))+r*(4*n*(n+1))+k*a=22338*4400:=by
 have g:(∑i∈Finset.range 22338,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 22338=13553+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 13553) (fun i c=>b i (Finset.mem_range.mp c)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[<-ei8,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i c=>d i (Finset.mem_range.mp c))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i c=>last i (Finset.mem_range.mp c))
   _=_:=by simp
 rw[add_assoc,<-g,<-Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 22338,(4400:ℕ):=Finset.sum_congr rfl (fun j h=>Nat.sub_add_cancel (bound j h))
  _=_:=by simp
lemma ehl(d l:ℕ)(b:l<=d):
  Fintype.card (uru 2200 13537 d l)=75103600*(d-l)+70678464*l:=by
 have c:(∑i∈Finset.range 22338,(4400-lo50 2200 13537 i))=75103600:=by
  have:=hFl (lo50 2200 13537) 879 1753 5 4400 (by decide)
   (by intros;unfold lo50 avl;omega)
   (by intros;unfold lo50 avl;omega) (by intros;unfold lo50 avl;lia)
   (by intros;unfold lo50 avl;omega)
  exact(show ∀u:ℕ,u+5*(4*879*(879+1))+1753*4400=22338*4400->u=75103600 by intro u;omega) _ this
 have a:(∑i∈Finset.range 22338,(4400-av9 2200 13537 i))=70678464:=by
  have:=hFl (av9 2200 13537) 628 3761 7 4400 (by decide)
   (by intros;unfold av9 avl;omega)
   (by intros;unfold av9 avl;omega) (by intros;unfold av9 avl;lia)
   (by intros;unfold av9 avl;omega)
  exact(show ∀u:ℕ,u+7*(4*628*(628+1))+3761*4400=22338*4400->u=70678464 by intro u;omega) _ this
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*2200*d-u6i 2200 13537 k d l
 rw[Fin.sum_univ_eq_sum_range f,<-c,<-a,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i a
 unfold f u6i
 have E:lo50 2200 13537 i<=av9 2200 13537 i/\av9 2200 13537 i<=4400:=by
  unfold lo50 av9 avl;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*2200=4400 by decide]
 zify [b,E.1,E.2,E.1.trans E.2]
 ring
end
end akH
end
end ProximityPrize.SubmissionBinaryLower.DC
end
end UnitBlockFourthPoleDuoCount50
section UnitFourthPoleJoint48
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace akH
lemma hHc[Fintype K](t c:K[X])(w:t≠0)(m:t.natDegree< Fintype.card K)
  (E:∀g:K[X],g∣t->g∣c->g∣c.derivative->IsUnit g):
  ∃e:K[X],e.derivative=1/\IsCoprime t (c+e*c.derivative):=by
 let f:=fun z:K=>c+(X+C z)*c.derivative
 let b:=fun z:K=>EuclideanDomain.gcd t (f z)
 have o (z:K):b z∣t:=EuclideanDomain.gcd_dvd_left _ _
 have n (z:K):b z∣f z:=EuclideanDomain.gcd_dvd_right _ _
 have v (z:K):b z≠0:=ne_zero_of_dvd_ne_zero w (o z)
 have p (z y:K)(ne:z≠y):IsCoprime (b z) (b y):=by
  let d:=EuclideanDomain.gcd (b z) (b y)
  have l:d∣b z:=EuclideanDomain.gcd_dvd_left _ _
  have r:d∣b y:=EuclideanDomain.gcd_dvd_right _ _
  have D:f z-f y=C (z-y)*c.derivative:=by unfold f;rw[map_sub];ring
  have k:=dvd_sub (l.trans (n z)) (r.trans (n y))
  rw[D] at k
  have h:IsUnit (C (z-y)):=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map C
  have x:IsCoprime d (C (z-y)):=by
   obtain⟨b,hb⟩:=h.exists_left_inv
   exact⟨0,b,by rw[zero_mul,zero_add,hb]⟩
  have u:d∣c.derivative:=x.dvd_of_dvd_mul_left k
  have A:d∣c:=(dvd_add_left (dvd_mul_of_dvd_right u (X+C z))).mp (l.trans (n z))
  exact EuclideanDomain.gcd_isUnit_iff.mp (E _ (l.trans (o z)) A u)
 have H: ∃z:K,IsCoprime t (f z):=by
  by_contra! h
  have q (z:K):1<=(b z).natDegree:=by
   by_contra! d
   apply h z
   apply EuclideanDomain.gcd_isUnit_iff.mp
   apply isUnit_iff_degree_eq_zero.mpr
   change degree (b z)=0
   rw[degree_eq_natDegree (v z),show (b z).natDegree=0 by omega]
   rfl
  have B:(∏z:K,b z)∣t:=
   Finset.prod_dvd_of_coprime (fun z _ y _ h=>p z y h) (fun z _=>o z)
  have j:=natDegree_le_of_dvd B w
  rw[natDegree_prod _ _ (fun z _=>v z)] at j
  have a:=(Finset.sum_le_sum (s:=Finset.univ) (f:=fun _:K=>1)
   (g:=fun z=>(b z).natDegree) (fun z _=>q z)).trans j
  simp only[Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Nat.cast_id] at a
  exact m.not_ge a
 obtain⟨z,hz⟩:=H
 exact⟨X+C z,by simp,hz⟩
structure Shape (t:K[X])(F:ContactPoly K):Prop where
 relief50: ∃H,bOQ t (F.coeff 0) (F.coeff 1) H
 th:anO t (F.coeff 1) 0
 tf:anO t (F.coeff 0) 1
 high: ∀k:ℕ,k≠0->t^2∣(F.coeff 1).coeff k
 pr: ∀g:K[X],g∣t->g∣(F.coeff 1).coeff 0->g∣((F.coeff 1).coeff 0).derivative->IsUnit g
lemma DJ[Fintype K](t:K[X])(F:ContactPoly K)(s J:ℕ)
  (c:Monic t)(d:t.natDegree< Fintype.card K)(a:Shape t F):
  ∃T:BiPoly K→ₗ[K] (a5W s J t.natDegree->K), ∀G:ContactPoly K,
   s<=J->s%2=0->F.natDegree<=1->G.natDegree<=s->contactDeriv F=0->contactDeriv G=0 ->
   (∀j,(G.coeff j).natDegree<=J-j) ->
   ∀Q:BiPoly K,Q=F.resultant G 1 s->Q.natDegree<=J+4*s->T Q=0 ->
   C (t^(4*s))∣Q:=by
 obtain⟨e,de,XA⟩:=hHc _ _ c.ne_zero d a.pr
 refine⟨fqK e t s J,?_⟩
 intro G h b o r k m l Q g f zero
 have q:KN (F.coeff 0)=0:=by
  simpa [uhv] using congrArg (fun p:ContactPoly K=>p.coeff 0) k
 obtain⟨H,hs⟩:=a.relief50
 exact mLB e t s J c de _ _ H Q (by rw[g];exact fQs F G s o r k m b)
  q (hO5 _ _ _ a.high XA) f
  (by rw[g];exact anO.res _ _ _ _ h a.th a.tf l) b h hs
   (fun n u=>by rw[g];exact hs.res u h l) zero
end akH
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace akH
open uht
lemma gate[Fintype K](t:K[X])(F:ContactPoly (Polynomial K))(s J top:ℕ)
  (f:Monic t)(d:t.natDegree< Fintype.card K)
  (z:Fin (top+1)↪K)(b:∀i,Shape t (ubu F (z i))):
  ∃T:BiPoly (Polynomial K)→ₗ[K] (Fin (top+1)×a5W s J t.natDegree->K),
   ∀G:ContactPoly (Polynomial K),
   s<=J->s%2=0->F.natDegree<=1->G.natDegree<=s->contactDeriv F=0->contactDeriv G=0 ->
   totalDegree G<=J ->
   ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s ->
   Q.natDegree<=J+4*s->(∀k i,((Q.coeff k).coeff i).natDegree<=top) ->
   T Q=0->C ((t^(4*s)).map C)∣Q:=by
 have a:=fun i:Fin (top+1)=>DJ t (ubu F (z i)) s J f d (b i)
 refine⟨LinearMap.pi (fun i:Fin (top+1)×a5W s J t.natDegree=>
  (LinearMap.proj i.2).comp ((a i.1).choose.comp (eOU (z i.1)))),?_⟩
 intro G p c n o g l q Q m e r zero
 refine interpolate z Q _ (fun k i=>by rw[Fintype.card_fin];exact Nat.lt_succ_of_le (r k i)) ?_
 intro i
 refine(a i).choose_spec (ubu G (z i)) p c
  (natDegree_map_le.trans n) (natDegree_map_le.trans o) (cKP _ _ g) (cKP _ _ l)
  ?_ (specialize Q (z i)) (by rw[m,aQ8]) (natDegree_map_le.trans e) ?_
 ·intro j
  rw[ubu,coeff_map,Polynomial.coe_mapRingHom]
  refine natDegree_map_le.trans ?_
  by_cases h:G.coeff j=0
  ·simp[h]
  have:=u5n (upw.mp q) j h
  omega
 ·ext v
  exact congrFun zero (i,v)
lemma eDl(n:ℕ):(∑k∈Finset.range (2*n),(k+1)/2)=n*n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[show 2*(n+1)=2*n+2 by omega,Finset.sum_range_add,ih]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw[show (2*n+0+1)/2=n by omega,show (2*n+1+1)/2=n+1 by omega]
  ring
lemma fxb(n:ℕ):(∑k∈Finset.range (8*n),(k+1)/8)+3*n=4*n*n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[show 8*(n+1)=8*n+8 by omega,Finset.sum_range_add]
  have v:(∑k∈Finset.range 8,(8*n+k+1)/8)=8*n+1:=by
   simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
   lia
  rw[v]
  nlinarith only[ih]
lemma fQm(d:ℕ):Fintype.card (a5W 2200 13537 d)=76761722*d:=by
 unfold a5W
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,<-Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*2200-urf 2200 13537 k
 rw[Fin.sum_univ_eq_sum_range f]
 rw[show 13537+4*2200+1=13538+(7480+(3+1317)) by decide,
   Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 13538,f k)=13538*4400:=by
  calc
   _ = ∑_∈Finset.range 13538,4400:=Finset.sum_congr rfl fun k b=>by
    replace b:=Finset.mem_range.mp b
    unfold f urf uwe;omega
   _=_:=by simp
 have c:(∑k∈Finset.range 3,f (13538+(7480+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f urf uwe;omega
 have last:(∑k∈Finset.range 1317,f (13538+(7480+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k b
  unfold f urf uwe;omega
 have a:(∑k∈Finset.range 7480,(f (13538+k)+(k+1)/2+(k+1-2216)/8))=7480*4400:=by
  calc
   _ = ∑_∈Finset.range 7480,4400:=Finset.sum_congr rfl fun k b=>by
    replace b:=Finset.mem_range.mp b
    unfold f urf uwe;omega
   _=_:=by simp
 have h:(∑k∈Finset.range 7480,(k+1-2216)/8)+3*658=4*658*658:=by
  rw[show 7480=2216+8*658 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 2216)
   (by intro k b;replace b:=Finset.mem_range.mp b;omega),zero_add]
  simp only[show ∀k,2216+k+1-2216=k+1 by intro k;omega]
  exact fxb 658
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at a
 have j:(∑k∈Finset.range 7480,(k+1)/2)=3740*3740:=eDl 3740
 rw[first,c,last]
 rw[j] at a
 set e:=∑k∈Finset.range 7480,f (13538+k)
 set g:=∑k∈Finset.range 7480,(k+1-2216)/8
 clear_value e g
 clear*-a h
 omega
end akH
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace aBP
section
def Order(R:K[X])(P:BiPoly K)(n:ℕ):= ∀k,R^(n-k)∣P.coeff k
lemma f2k(P Q:K[X][X])(d k:ℕ)(r:K[X])(c:∀i,i<d->P.coeff i=0)
  (b:∀i,i<k->r∣Q.coeff i):
  r∣(P*Q).coeff (d+k)-P.coeff d*Q.coeff k:=by
 have a:(d,k)∈_root_.Finset.HasAntidiagonal.antidiagonal (d+k):=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
 rw[coeff_mul,<-Finset.sum_erase_eq_sub (f:=fun i:ℕ×ℕ=>P.coeff i.1*Q.coeff i.2) a]
 apply Finset.dvd_sum
 intro i e
 obtain⟨ne,en⟩:=Finset.mem_erase.mp e
 have g:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp en
 by_cases h:i.1<d
 ·rw[c _ h,zero_mul]
  exact dvd_zero _
 apply dvd_mul_of_dvd_right
 apply b
 by_contra! j
 exact ne (Prod.ext (by omega) (by omega))
lemma izg(H F V:BiPoly K)(R:K[X])(n k:ℕ)
  (g:H*KN V=F*V.derivative)(h:F.coeff 0=0)
  (f:F.coeff 1=(H.coeff 0).derivative)
  (a:∀i,i<k->R^(n-i)∣V.coeff i):
  R^(n-k)∣(H.coeff 0)*(V.coeff k).derivative-
   (H.coeff 0).derivative*(V.coeff k*k):=by
 have d:=f2k H (KN V) 0 k (R^(n-k)) (by simp) (fun i b=>by
  obtain⟨U,hu⟩:=a i b
  rw[coeff_dXBi,hu,derivative_mul,derivative_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
   (pow_dvd_pow _ (by omega:n-k<=n-i-1)) _) _) _)
   (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _))
 have c:=f2k F (X*V.derivative) 1 k (R^(n-k)) (fun i j=>by rwa [show i=0 by omega])
  (fun i b=>by
   rw[dC5]
   exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega:n-k<=n-i)).trans (a i b)) _)
 rw[zero_add,coeff_dXBi,g] at d
 rw[show F*(X*V.derivative)=X*(F*V.derivative) by ring,
  show 1+k=k+1 by omega,coeff_X_mul,dC5,f] at c
 have e:=dvd_sub c d
 rw[sub_sub_sub_cancel_left] at e
 exact e
lemma iNH(R B v:K[X])(j k:ℕ)(p:R≠0)
  (g:IsCoprime R (R*B).derivative)
  (m:R^(j+1)∣(R*B)*v.derivative-(R*B).derivative*(v*k))
  (c:R^j∣v)(o:j%2≠k%2):R^(j+1)∣v:=by
 obtain⟨w,rfl⟩:=c
 have e:R*(R^j).derivative=(j:K[X])*R^j*R.derivative:=by
  cases j with
  | zero=>simp
  | succ i =>
   rw[derivative_pow,Nat.succ_sub_one,pow_succ,map_natCast]
   ring
 have h:(R*B)*(R^j*w).derivative-(R*B).derivative*(R^j*w*k)=
   R^j*(R*(B*w.derivative-(j:K[X])*B.derivative*w)+
    (R*B).derivative*w*((j:K[X])-k)):=by
  rw[derivative_mul (f:=R^j),derivative_mul (f:=R)]
  linear_combination B*w*e
 rw[h,pow_succ] at m
 have l:=(mul_dvd_mul_iff_left (pow_ne_zero _ p)).mp m
 have d:=(dvd_add_right (dvd_mul_right _ _)).mp l
 rw[CharTwo.natCast_eq_mod j,CharTwo.natCast_eq_mod k] at d
 have n:((j%2:ℕ):K[X])-((k%2:ℕ):K[X])=1:=by
  rcases(show (j%2=1/\k%2=0)\/(j%2=0/\k%2=1) by omega) with ⟨a,b⟩|⟨a,b⟩<;>
   rw[a,b]<;>simp[CharTwo.neg_eq]
 rw[n,mul_one] at d
 rw[pow_succ]
 exact mul_dvd_mul (dvd_refl _) (g.dvd_of_dvd_mul_left d)
end
section
abbrev Box(n d:ℕ):=(Σ p:Fin n,Fin (2*p.val+1))×Fin d
lemma count(n d:ℕ):Fintype.card (Box n d)=n^2*d:=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=>2*i+1)]
 congr 1
 induction n with
 | zero=>simp
 | succ n ih=>rw[Finset.sum_range_succ,ih];ring
def record(R:K[X])(n:ℕ):BiPoly K→ₗ[K] (Box n R.natDegree->K) where
 toFun Q a:=(Q.coeff (2*a.1.1.val-a.1.2.val)%ₘ(R^(a.1.2.val+1))).coeff
  (a.1.2.val*R.natDegree+a.2.val)
 map_add' P Q:=by funext i;simp only[coeff_add,add_modByMonic,Pi.add_apply]
 map_smul' c Q:=by
  funext i
  simp only[Polynomial.coeff_smul,smul_modByMonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
lemma iFM(R:K[X])(n j k:ℕ)(Q:BiPoly K)(m:Monic R)
  (test:record R n Q=0)(r:j+k<2*n)(e:j%2=k%2)
  (f:R^j∣Q.coeff k):R^(j+1)∣Q.coeff k:=by
 let V:=Q.coeff k%ₘ(R^(j+1))
 have d:R^j∣V:=by
  unfold V
  rw[modByMonic_eq_sub_mul_div,pow_succ]
  exact dvd_sub f (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
 have q:∀i,j*R.natDegree<=i->i<(j+1)*R.natDegree->V.coeff i=0:=by
  intro i o p
  let a:Fin n:=⟨(j+k)/2,by omega⟩
  let b:Fin (2*a.val+1):=⟨j,by dsimp[a];omega⟩
  let c:Fin R.natDegree:=⟨i-j*R.natDegree,by rw[Nat.succ_mul] at p;omega⟩
  have H:=congrFun test (⟨a,b⟩,c)
  change (Q.coeff (2*((j+k)/2)-j)%ₘ(R^(j+1))).coeff (j*R.natDegree+(i-j*R.natDegree))=0 at H
  rw[Nat.add_sub_of_le o,show 2*((j+k)/2)-j=k by omega] at H
  exact H
 apply(modByMonic_eq_zero_iff_dvd (m.pow (j+1))).mp
 change V=0
 by_contra g
 have h:degree V< degree (R^(j+1)):=degree_modByMonic_lt _ (m.pow _)
 rw[degree_eq_natDegree g,degree_eq_natDegree (m.pow _).ne_zero,Nat.cast_lt,natDegree_pow] at h
 have l:=natDegree_le_of_dvd d g
 rw[natDegree_pow] at l
 exact leadingCoeff_ne_zero.mpr g (q _ l h)
lemma bRX(H F V:BiPoly K)(R:K[X])(n:ℕ)
  (f:H*KN V=F*V.derivative)(g:F.coeff 0=0)
  (d:F.coeff 1=(H.coeff 0).derivative)
  (l:R∣H.coeff 0)(b:IsCoprime R (H.coeff 0).derivative)
  (m:Monic R)(test:record R n V=0):Order R V (2*n):=by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  have c:=izg H F V R (2*n) k f g d ih
  obtain⟨B,hb⟩:=l
  rw[hb] at b c
  have h (j:ℕ)(hj:j<=2*n-k):R^j∣V.coeff k:=by
   induction j with
   | zero=>rw[pow_zero];exact one_dvd _
   | succ j ih =>
    have a:=ih (by omega)
    by_cases e:j%2=k%2
    ·exact iFM R n j k V m test (by omega) e a
    exact iNH R B _ j k m.ne_zero b ((pow_dvd_pow _ hj).trans c) a e
  exact h _ le_rfl
end
end aBP
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace aBP
section
open uht ul7
def cbZ(P:K[X]):BiPoly K→ₗ[K] BiPoly K where
 toFun Q:=taylor P Q
 map_add' Q V:=by rw[map_add]
 map_smul' c Q:=by
  simp only[taylor_apply,RingHom.id_apply,Algebra.smul_def]
  change (C (C c)*Q).comp _=C (C c)*_
  rw[mul_comp,C_comp]
lemma l1d(R P:K[X])(F:ContactPoly K)(Q:BiPoly K)(n:ℕ)
  (D:F.natDegree<=1)(r:contactDeriv F=0)
  (q:(F.coeff 0).eval P=(F.coeff 1).eval P*P.derivative)
  (u:als (F.coeff 0) (F.coeff 1) Q=0)
  (m:Monic R)(y:R∣(F.coeff 1).eval P)(g:IsCoprime R ((F.coeff 1).eval P).derivative)
  (test:record R n (taylor P Q)=0):Order R (taylor P Q) (2*n):=by
 let f:=F.coeff 0
 let h:=F.coeff 1
 let a:=X+C P
 have o:KN h+f.derivative=0:=by
  simpa [h,f,uhv] using congrArg (fun p:ContactPoly K=>p.coeff 1) r
 have v:f.derivative=KN h:=(eq_neg_of_add_eq_zero_right o).trans (CharTwo.neg_eq _)
 have t:h.derivative=0:=by
  have e:=coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
  have z:KN (0:BiPoly K)=0:=by ext j;simp[coeff_dXBi]
  simpa [h,uhv,e,z] using congrArg (fun p:ContactPoly K=>p.coeff 2) r
 have s (G:BiPoly K):(G.comp a).coeff 0=G.eval P:=by
  rw[coeff_zero_eq_eval_zero,eval_comp]
  simp[a]
 let b:=h.comp a
 let c:=f.comp a+b*C P.derivative
 have k:c.derivative=KN b:=by
  unfold c b
  rw[derivative_add,derivative_mul,derivative_C,mul_zero,add_zero,derivative_comp,
   derivative_comp,t,zero_comp,mul_zero,zero_mul,add_zero,v,dcomp,t,zero_comp,zero_mul,add_zero]
  simp[a]
 have d:h*KN Q=f*Q.derivative:=
  (eq_neg_of_add_eq_zero_left u).trans (CharTwo.neg_eq _)
 have w:b*KN (taylor P Q)=c*(taylor P Q).derivative:=by
  have x:KN a=C P.derivative:=by rw[show a=X+C P from rfl,aEX,dxX,dxC,zero_add]
  have B:a.derivative=1:=by simp[a]
  unfold c b
  rw[taylor_apply,dcomp,derivative_comp,x,B,one_mul,mul_add,<-mul_comp,d,mul_comp]
  ring
 have l:b.coeff 0=h.eval P:=s h
 refine bRX b c (taylor P Q) R n w ?_ ?_ (by rw[l];exact y) (by rw[l];exact g) m test
 ·rw[show c=f.comp a+b*C P.derivative from rfl,coeff_add,coeff_mul_C,s,l]
  change (F.coeff 0).eval P+(F.coeff 1).eval P*P.derivative=0
  rw[q,CharTwo.add_self_eq_zero]
 ·have A:=congrArg (fun W:BiPoly K=>W.coeff 0) k
  simpa only[coeff_dXBi,coeff_derivative,Nat.cast_zero,zero_add,mul_one] using A
end
section
def scale(Q:BiPoly K)(B:K[X])(J:ℕ):BiPoly K:=
 C (B^(J-Q.natDegree))*Q.scaleRoots B
lemma fvB(Q:BiPoly K)(B:K[X])(J k:ℕ)(a:Q.natDegree<=J):
  (scale Q B J).coeff k=Q.coeff k*B^(J-k):=by
 rw[scale,coeff_C_mul,coeff_scaleRoots]
 by_cases h:k<=Q.natDegree
 ·rw[mul_left_comm,<-pow_add,show J-Q.natDegree+(Q.natDegree-k)=J-k by omega]
 rw[coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),zero_mul,mul_zero,zero_mul]
lemma hRW(Q:BiPoly K)(B P:K[X])(J:ℕ)(d:Q.natDegree<=J)(c:B≠0):
  scale (taylor P Q) B J=taylor (B*P) (scale Q B J):=by
 apply eq_of_infinite_eval_eq
 have a:Function.Injective (fun b:K[X]=>B*b):=fun _ _ h=>mul_left_cancel₀ c h
 apply(Set.infinite_range_of_injective a).mono
 rintro _ ⟨b,rfl⟩
 change (scale (taylor P Q) B J).eval (B*b)=(taylor (B*P) (scale Q B J)).eval (B*b)
 rw[taylor_apply (B*P),eval_comp,eval_add,eval_X,eval_C,<-mul_add,
  scale,scale,eval_mul,eval_mul,eval_C,eval_C,
  scaleRoots_eval_mul,scaleRoots_eval_mul,natDegree_taylor,
  taylor_apply,eval_comp,eval_add,eval_X,eval_C]
lemma hTX(Q:BiPoly K)(A:K[X])(J k:ℕ)(a:Q.natDegree<=J):
  (taylor A Q).coeff k=∑i∈Finset.range (J+1),(i.choose k:K[X])*Q.coeff i*A^(i-k):=by
 conv_lhs=>rw[Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le a)]
 simp only[map_sum,udi]
 apply Finset.sum_congr rfl
 intro i _
 rw[C_mul_X_pow_eq_monomial,taylor_coeff,hasseDeriv_monomial,eval_monomial]
lemma translate(Q:BiPoly K)(A R:K[X])(n:ℕ)(b:R∣A)(a:Order R Q n):
  Order R (taylor A Q) n:=by
 intro k
 rw[hTX _ _ _ _ le_rfl]
 refine Finset.dvd_sum fun i _=>?_
 have h:=mul_dvd_mul (dvd_mul_of_dvd_right (a i) (i.choose k:K[X])) (pow_dvd_pow_of_dvd b (i-k))
 rw[<-pow_add] at h
 exact(pow_dvd_pow _ (by omega:n-k<=n-i+(i-k))).trans h
lemma transport(Q:BiPoly K)(A B R P:K[X])(J n:ℕ)(f:Q.natDegree<=J)
  (b:IsCoprime R B)(d:R∣A-B*P):
  Order R (taylor P Q) n↔Order R (taylor A (scale Q B J)) n:=by
 by_cases c:B=0
 ·have u:IsUnit R:=b.isUnit_of_dvd (by rw[c];exact dvd_zero _)
  exact⟨fun _ k=>(u.pow _).dvd,fun _ k=>(u.pow _).dvd⟩
 have a:(taylor P Q).natDegree<=J:=by rwa [natDegree_taylor]
 constructor
 ·intro h
  have H:Order R (scale (taylor P Q) B J) n:=by
   intro k
   rw[fvB _ _ _ _ a]
   exact dvd_mul_of_dvd_left (h k) _
  rw[hRW _ _ _ _ f c] at H
  simpa only[taylor_taylor,sub_add_cancel] using translate _ _ _ _ d H
 intro h
 have H:=translate _ _ _ _ (dvd_sub_comm.mp d) h
 rw[taylor_taylor,sub_add_cancel,<-hRW _ _ _ _ f c] at H
 intro k
 have e:=H k
 rw[fvB _ _ _ _ a] at e
 exact b.pow.dvd_of_dvd_mul_right e
end
section
def Cap(P:K[X][X])(n:ℕ):= ∀i,(P.coeff i).natDegree<=n
lemma Cap.iff(P:K[X][X])(n:ℕ):
  Cap P n↔(Bivariate.swap P).natDegree<=n:=by
 refine⟨Graph.fy9 P n,?_⟩
 intro h i
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j a
 rw[<-Graph.dx5,coeff_eq_zero_of_natDegree_lt (h.trans_lt a),coeff_zero]
lemma Cap.mul{P Q:K[X][X]}{m n:ℕ}(p:Cap P m)(q:Cap Q n):Cap (P*Q) (m+n):=by
 rw[Cap.iff,map_mul]
 exact natDegree_mul_le.trans (Nat.add_le_add ((Cap.iff _ _).mp p) ((Cap.iff _ _).mp q))
lemma Cap.pow{P:K[X][X]}{m:ℕ}(p:Cap P m)(n:ℕ):Cap (P^n) (n*m):=by
 rw[Cap.iff,map_pow,natDegree_pow]
 exact Nat.mul_le_mul_left _ ((Cap.iff _ _).mp p)
def ad4(Q:BiPoly (Polynomial K))(A B:K[X][X])(J k:ℕ):=
 ∑i∈Finset.range (J+1),(i.choose k:K[X][X])*
  (Q.coeff i*B^(J-i))*A^(i-k)
lemma iIG(Q:BiPoly (Polynomial K))(A B:K[X][X])(J k top H:ℕ)
  (f:∀i,Cap (Q.coeff i) top)(c:Cap A H)(d:Cap B H):
  Cap (ad4 Q A B J k) (top+J*H):=by
 intro l
 rw[ad4,udi]
 apply natDegree_sum_le_of_forall_le
 intro i b
 replace b:=Finset.mem_range.mp b
 have a:Cap (i.choose k:K[X][X]) 0:=by rw[Cap.iff,map_natCast,natDegree_natCast]
 have e:=(a.mul ((f i).mul (d.pow (J-i)))).mul (c.pow (i-k)) l
 apply e.trans
 rw[zero_add,add_assoc,<-Nat.add_mul]
 exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))
lemma fPb(Q:BiPoly (Polynomial K))(A B:K[X][X])(J k:ℕ)(z:K)
  (b:Q.natDegree<=J):
  (ad4 Q A B J k).map (evalRingHom z) =
   (taylor (A.map (evalRingHom z)) (scale (specialize Q z) (B.map (evalRingHom z)) J)).coeff k:=by
 have a:(specialize Q z).natDegree<=J:=natDegree_map_le.trans b
 have h:(scale (specialize Q z) (B.map (evalRingHom z)) J).natDegree<=J:=
  (natDegree_C_mul_le _ _).trans (by rw[natDegree_scaleRoots];exact a)
 rw[ad4,Polynomial.map_sum,hTX _ _ J _ h]
 apply Finset.sum_congr rfl
 intro i _
 rw[fvB _ _ _ _ a,a5m]
 simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_natCast]
lemma mix{ι:Type*} [Fintype ι](z:ι↪K)(Q:BiPoly (Polynomial K))(A B:K[X][X])(J n top H:ℕ)
  (s:∀i,Cap (Q.coeff i) top)(m:Cap A H)(o:Cap B H)
  (f:Q.natDegree<=J)(b:top+J*H< Fintype.card ι)
  (R:K[X])(P:ι->K[X])
  (g:∀i,IsCoprime R (B.map (evalRingHom (z i))))
  (a:∀i,R∣A.map (evalRingHom (z i))-B.map (evalRingHom (z i))*P i)
  (l:∀i,Order R (taylor (P i) (specialize Q (z i))) n):
  ∀w:K,∀p:K[X],IsCoprime R (B.map (evalRingHom w)) ->
   R∣A.map (evalRingHom w)-B.map (evalRingHom w)*p ->
   Order R (taylor p (specialize Q w)) n:=by
 intro w p r q
 apply(transport (specialize Q w) _ _ _ _ J _ (natDegree_map_le.trans f) r q).mpr
 intro k
 rw[<-fPb _ _ _ _ _ _ f]
 have c:(R^(n-k)).map C∣ad4 Q A B J k:=by
  rw[akH.reconstruction z _ (fun j=>(iIG Q A B J k top H s m o j).trans_lt b)]
  apply Finset.dvd_sum
  intro i _
  apply dvd_mul_of_dvd_left
  have d:=(transport (specialize Q (z i)) _ _ _ _ J n (natDegree_map_le.trans f) (g i) (a i)).mp (l i) k
  rw[<-fPb _ _ _ _ _ _ f] at d
  obtain⟨V,h⟩:=d
  rw[h,Polynomial.map_mul]
  exact dvd_mul_right _ _
 obtain⟨V,v⟩:=c
 rw[v,Polynomial.map_mul,Polynomial.map_map]
 have e:(evalRingHom w).comp C=RingHom.id K:=by ext x;simp
 rw[e,Polynomial.map_id]
 exact dvd_mul_right _ _
end
end aBP
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
open ul7 uht
section
abbrev Tri(K:Type) [Field K]:=BiPoly (Polynomial K)
lemma iVV(t:K[X])(d:t≠0):
  ∃f:Tri K→ₗ[K] Tri K,∀Q:Tri K,C (t.map C)∣Q->Q=C (t.map C)*f Q:=by
 let L:Tri K:=C (t.map C)
 have b:L≠0:=C_ne_zero.mpr ((Polynomial.map_eq_zero_iff C_injective).not.mpr d)
 let m:Tri K→ₗ[K] Tri K:=
  {toFun:=fun Q=>L*Q
   map_add':=fun _ _=>mul_add _ _ _
   map_smul':=fun c Q=>mul_smul_comm c L Q}
 have a:Function.Injective m:=fun _ _ h=>mul_left_cancel₀ b h
 obtain⟨f,e⟩:=m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr a)
 refine⟨f,?_⟩
 rintro Q ⟨V,rfl⟩
 have E:=LinearMap.congr_fun e V
 change f (C (t.map C)*V)=V at E
 rw[E]
lemma fv3(Q R:Tri K)(z:K)(t:K[X])
  (e:Q=C (t.map C)*R):specialize Q z=C t*specialize R z:=by
 rw[e,specialize,Polynomial.map_mul,map_C,Polynomial.coe_mapRingHom,Polynomial.map_map]
 have h:(evalRingHom z).comp C=RingHom.id K:=by ext x;simp
 rw[h,Polynomial.map_id]
 rfl
lemma iY2(h f Q:BiPoly K)(t:K[X])(c:t≠0)(b:t.derivative=0)
  (a:als f h (C t*Q)=0):als f h Q=0:=by
 rw[als,ar0,dxC,b,map_zero,zero_mul,zero_add,derivative_C_mul] at a
 rw[als]
 apply mul_left_cancel₀ (C_ne_zero.mpr c)
 rw[mul_zero]
 linear_combination a
lemma mjZ(F G:ContactPoly (Polynomial K))(s:ℕ)
  (d:F.natDegree<=1)(f:G.natDegree<=s)
  (b:contactDeriv F=0)(c:contactDeriv G=0)(a:s%2=0)
  (t:K[X])(g:t≠0)(R:Tri K)(e:F.resultant G 1 s=C ((t^(4*s)).map C)*R)
  (z:K):als ((ubu F z).coeff 0) ((ubu F z).coeff 1) (specialize R z)=0:=by
 have E:=cuk F G s d f b c a z
 rw[fv3 _ R z _ e] at E
 exact iY2 _ _ _ _ (pow_ne_zero _ g)
  (by rw[show 4*s=2*(2*s) by omega];exact akH.even_pow _ _) E
end
namespace aBP
section
structure avg (R:K[X])(A B:K[X][X])(F:ContactPoly (Polynomial K))(z:K)(P:K[X]):Prop where
 XA:IsCoprime R (B.map (evalRingHom z))
 center:R∣A.map (evalRingHom z)-B.map (evalRingHom z)*P
 hf:R∣((ubu F z).coeff 1).eval P
 unit:IsCoprime R (((ubu F z).coeff 1).eval P).derivative
 aed:((ubu F z).coeff 0).eval P=((ubu F z).coeff 1).eval P*P.derivative
lemma gate(R:K[X])(F:ContactPoly (Polynomial K))(A B:K[X][X])
  (n J top H:ℕ)
  (c:Monic R)(f:Cap A H)(g:Cap B H)
  (z:Fin (top+J*H+1)↪K)(e:∀i,∃P,avg R A B F (z i) P):
  ∃T:Tri K→ₗ[K] (Fin (top+J*H+1)×Box n R.natDegree->K),
   ∀Q:Tri K,
   F.natDegree<=1->contactDeriv F=0 ->
   (∀w:K,als ((ubu F w).coeff 0) ((ubu F w).coeff 1) (specialize Q w)=0) ->
   Q.natDegree<=J->(∀i,Cap (Q.coeff i) top) ->
   T Q=0 -> ∀w:K,∀p:K[X],avg R A B F w p ->
    Order R (taylor p (specialize Q w)) (2*n):=by
 let P:=fun i=>(e i).choose
 have a (i):avg R A B F (z i) (P i):=(e i).choose_spec
 refine⟨LinearMap.pi (fun i:Fin (top+J*H+1)×Box n R.natDegree=>
  (LinearMap.proj i.2).comp ((record R n).comp
   ((cbZ (P i.1)).comp (akH.eOU (z i.1))))),?_⟩
 intro Q j h k m l zero w p d
 refine mix z Q A B J (2*n) top H l f g m (by simp) R P
  (fun i=>(a i).XA) (fun i=>(a i).center) ?_ w p d.XA d.center
 intro i
 exact l1d R (P i) (ubu F (z i)) _ _
  (natDegree_map_le.trans j) (cKP _ _ h) (a i).aed (k _) c
  (a i).hf (a i).unit (funext fun b=>congrFun zero (i,b))
lemma Order.dvd(R:K[X])(P:K[X])(Q:BiPoly K)(m:ℕ)
  (a:Order R (taylor P Q) m):R^m∣Q.eval P:=by
 simpa only[Nat.sub_zero,taylor_apply,coeff_zero_eq_eval_zero,eval_comp,
  eval_add,eval_X,eval_C,zero_add] using a 0
end
section
lemma hit(Q:Tri K)(R:K[X])(P:K[X])(x z:K)(y:K[X])(n:ℕ)
  (xr:X-C x∣R)(b:P.eval x=y.eval z)
  (c:Order R (taylor P (specialize Q z)) n):
  ∀k,(X-C x)^(n-k)∣(bmH Q y k).map (evalRingHom z):=by
 have a:X-C x∣C (y.eval z)-P:=dvd_iff_isRoot.mpr (by simp[IsRoot,b])
 have e:=translate (taylor P (specialize Q z)) _ _ n a (fun k=>
  (pow_dvd_pow_of_dvd xr _).trans (c k))
 rw[taylor_taylor,sub_add_cancel] at e
 intro k
 rw[fRa]
 exact e k
lemma fST(Q:Tri K)(x:K)(y:K[X])(n:ℕ)
  (a:∀k,((X-C x)^(n-k)).map C∣bmH Q y k):ahY Q x y n:=by
 intro i k b
 rw[<-u0S]
 unfold uiq
 rw[RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map]
 change ((bmH Q y k).comp (X+C (C x))).coeff i=0
 apply X_pow_dvd_iff.mp _ i (show i< n-k by omega)
 obtain⟨U,hu⟩:=a k
 rw[hu,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
  add_sub_cancel_right]
 exact dvd_mul_right _ _
lemma iGj{ι:Type*} [Fintype ι](z:ι↪K)(Q:Tri K)(R:K[X])(P:ι->K[X])
  (x:K)(y:K[X])(n top J q:ℕ)
  (xr:X-C x∣R)(b:∀i,(P i).eval x=y.eval (z i))
  (c:∀i,Order R (taylor (P i) (specialize Q (z i))) n)
  (a:top+q*J< Fintype.card ι)(g:Q.natDegree<=J)(yd:y.natDegree<=q)
  (zz:∀k l,((Q.coeff k).coeff l).natDegree<=top):
  ahY Q x y n:=by
 apply fST
 intro k
 let m:=(Q.coeff k).natDegree+(Q.support.sup (fun i=>(Q.coeff i).natDegree))
 have d:∀i,(Q.coeff i).natDegree<=m:=by
  intro i
  by_cases h:Q.coeff i=0
  ·simp[h]
  exact(Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) (mem_support_iff.mpr h)).trans
   (Nat.le_add_left _ _)
 have e:=(dxj Q y k m top J q g yd d zz).2
 rw[akH.reconstruction z _ (fun j=>(e j).trans_lt a)]
 refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left ?_ _
 obtain⟨V,h⟩:=hit Q R (P i) x (z i) y n xr (b i) (c i) k
 rw[h,Polynomial.map_mul]
 exact dvd_mul_right _ _
lemma hBD(Q R:Tri K)(L:K[X][X])(x:K)(y:K[X])(n:ℕ)
  (b:Q=C L*R)(a:ahY R x y n):ahY Q x y n:=by
 apply fST
 intro k
 rw[b,bmH,taylor_mul,taylor_C,coeff_C_mul]
 exact dvd_mul_of_dvd_right (fQ9 _ x y k n a) _
end
end aBP
namespace aBP
lemma lZt(D I t L H V W:K[X])(s b:ℕ)
  (k:I∣t)(e:IsCoprime D I)(j:H≠0)
  (f:t^(4*s)*V=H^s*W)
  (c:H=D*I*L)(a:IsCoprime t L)
  (g:D^s∣V)(h:I^(s+2*b)∣V):
  t^(4*s)*I^(2*b)∣W:=by
 obtain⟨P,hP⟩:=e.pow.mul_dvd g h
 have E:(D*I)^s*(t^(4*s)*I^(2*b)*P)=(D*I)^s*(L^s*W):=by
  rw[c,hP,mul_pow (D*I),pow_add] at f
  rw[mul_pow D I] at f ⊢
  linear_combination f
 have l:D*I≠0:=left_ne_zero_of_mul (c ▸ j)
 have d:IsCoprime (t^(4*s)*I^(2*b)) (L^s):=a.pow.mul_left (a.of_isCoprime_of_dvd_left k).pow
 exact d.dvd_of_dvd_mul_left ⟨P,(mul_left_cancel₀ (pow_ne_zero _ l) E).symm⟩
lemma iYk(z:K)(P D I t L:K[X])(F G:ContactPoly (Polynomial K))(s b:ℕ)(Q:Tri K)
  (k:F.natDegree<=1)(l:G.natDegree<=s)
  (f:evalContact (ubu F z) P=0)
  (n:I∣t)(c:IsCoprime D I)(m:((ubu F z).coeff 1).eval P≠0)
  (j:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
  (d:((ubu F z).coeff 1).eval P=D*I*L)(a:IsCoprime t L)
  (g:Order D (taylor P (specialize Q z)) s)
  (h:Order I (taylor P (specialize Q z)) (s+2*b)):
  t^(4*s)*I^(2*b)∣evalContact (ubu G z) P:=by
 have e:=uzM _ (ubu G z) P s (natDegree_map_le.trans k)
   (natDegree_map_le.trans l) f
 change ((ubu F z).resultant _ 1 s).eval P=_ at e
 rw[<-aQ8,fv3 _ _ _ _ j,eval_mul,eval_C] at e
 exact lZt D I t L _ _ _ s b n c m e d a
  (Order.dvd _ _ _ _ g) (Order.dvd _ _ _ _ h)
end aBP
lemma aJQ(Q R M:Tri K)(x:K)(y:K[X]){q h:ℕ}
  (e:y.natDegree<=q)(d:ah1 0 q 1 h Q)
  (f:Q≠0)(a:Q=M*R):
  ∀j i,(((uiq x y R).coeff j).coeff i).natDegree<=h:=by
 apply umc.u8K (uiq x y Q) (uiq x y M)
 ·exact(u4k Q x y).not.mpr f
 ·rw[a,map_mul]
 intro j i
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro l g
 by_contra c
 have b:=ut7.uw4 Q x y q h d e i j l c
 simp only[zero_mul,zero_add,one_mul] at b
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end UnitFourthPoleJoint48
section UnitFourthPoleSweep48
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace bh6
section
open ul7 uht
def equations(F:ContactPoly (Polynomial K))(x:K)(y:K[X])
  (d cap:ℕ):Tri K→ₗ[K] (Box d cap->K) where
 toFun Q r:=(bY3 (alk F x y 0) (alk F x y 1)
  (uiq x y Q) (2*r.1.2.val) (r.1.1.val-r.1.2.val)).coeff r.2.val
 map_add' u v:=by
  funext r
  simp only[map_add,bY3,coeff_add,mul_add,add_mul,Finset.sum_add_distrib,Pi.add_apply]
 map_smul' c Q:=by
  have e:uiq x y (c • Q)=c • uiq x y Q:=by
   rw[Algebra.smul_def,Algebra.smul_def]
   change uiq x y (C (C (C c))*Q)=C (C (C c))*uiq x y Q
   rw[map_mul,u7h]
  funext r
  simp only[e,bY3,Polynomial.coeff_smul,mul_smul_comm,smul_mul_assoc,
   <-Finset.smul_sum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
def cTr(F:ContactPoly (Polynomial K))(x:K)(y:K[X])(Q:Tri K)(d:ℕ):Prop:=
 ∀a b:ℕ,a+b< d->bY3 (alk F x y 0) (alk F x y 1) (uiq x y Q) (2*a) b=0
lemma iB3(F:ContactPoly (Polynomial K))(x:K)(y:K[X])(Q:Tri K)(d top q H:ℕ)
  (k:y.natDegree<=q)(e:mixed q F<=H)
  (zz:∀j i,(((uiq x y Q).coeff j).coeff i).natDegree<=top)
  (test:equations F x y d (top+2*d*H) Q=0):
  cTr F x y Q d:=by
 intro a b c
 ext l
 rw[coeff_zero]
 by_cases g:l< top+2*d*H+1
 ·have h:=congrFun test ⟨⟨⟨a+b,c⟩,⟨a,by simp⟩⟩,⟨l,g⟩⟩
  change (bY3 _ _ (uiq x y Q) (2*a) (a+b-a)).coeff l=0 at h
  simpa only[Nat.add_sub_cancel_left] using h
 apply coeff_eq_zero_of_natDegree_lt
 refine lt_of_le_of_lt ?_ (Nat.lt_of_succ_le (Nat.le_of_not_gt g))
 unfold bY3
 apply natDegree_sum_le_of_forall_le
 intro j f
 replace f:=Finset.mem_range.mp f
 refine le_trans (b:=0+top+j*H+(2*a-j)*H) ?_ ?_
 ·refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
   (add_le_add (natDegree_mul_le.trans (add_le_add ?_ (zz _ _)))
     (by rw[natDegree_pow];exact Nat.mul_le_mul_left j (fibre_cap x y k e 0))))
     (by rw[natDegree_pow];exact Nat.mul_le_mul_left (2*a-j) (fibre_cap x y k e 1)))
  simp
 rw[zero_add,add_assoc,<-Nat.add_mul]
 exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))
end
section
open uzp ul7 uht Ew NQ ukA
lemma Xd(Q:Tri K)(x:K)(y:K[X])(z:K):
  blv x y z Q=tU x (y.eval z) (specialize Q z):=by
 rw[blv,u0S]
 exact hSc Q x y z
lemma solved(F:ContactPoly (Polynomial K))(Q:Tri K)(x:K)(y:K[X])(d:ℕ)
  (u:F.natDegree<=1)(p:contactDeriv F=0)(test:cTr F x y Q d)
  (z:K)(l:(alk F x y 1).eval z≠0)
  (s:als ((ubu F z).coeff 0) ((ubu F z).coeff 1) (specialize Q z)=0):
  Oi (blv x y z Q) d/\∀P:K[X],P.eval x=y.eval z ->
   evalContact (ubu F z) P=0 ->
   (X-C x)^(2*d)∣(specialize Q z).eval P:=by
 let A:=ubu F z
 have c:A.natDegree<=1:=natDegree_map_le.trans u
 have g:(A.coeff 1)*KN (specialize Q z)=(A.coeff 0)*(specialize Q z).derivative:=
  (eq_neg_of_add_eq_zero_left s).trans (CharTwo.neg_eq _)
 have e:blv x y z (F.coeff 1)*KN (blv x y z Q)=
   blv x y z (F.coeff 0)*(blv x y z Q).derivative:=by
  rw[b9I,b9I,Xd,(a9C _ _ _).1,(a9C _ _ _).2,<-ukZ,<-ukZ,g]
 have k:=cKP F z p
 have H:=mnf A A x (y.eval z) 2 c (c.trans (by decide)) (by decide) k k
 dsimp only[A] at H
 rw[<-b9I,<-b9I] at H
 have t:=fs3 _ _ _ d (by rw[cRT];exact l) H.1 H.2.1 H.2.2.1 e
  (by intro a b h;rw[cRT,cRT];exact lKO _ _ _ _ _ z l (test a b h))
 refine⟨t.1,?_⟩
 intro P f j
 let V:=P.comp (C x+X)-C (y.eval z)
 have v:V.eval 0=0:=by simp[V,eval_comp,f]
 have o:(A.coeff 0).eval P=(A.coeff 1).eval P*P.derivative:=by
  have r:=uzM A (X:ContactPoly K) P 1 c (by simp) j
  simp[unr,Finset.sum_range_succ,evalContact] at r
  exact r
 have q:(blv x y z (F.coeff 0)).eval V=(blv x y z (F.coeff 1)).eval V*V.derivative:=by
  rw[b9I,b9I,dgH,dgH,o,mul_comp]
  simp[V,derivative_comp,A]
 have n:=t.2 V v q
 rw[Xd,dgH] at n
 have m:=map_dvd (compRingHom (X-C x)) n
 simp only[map_pow,coe_compRingHom,X_comp,comp_assoc,add_comp,C_comp,X_comp,
   add_sub_cancel,comp_X] at m
 exact m
end
section
open ul7 uht Ew NQ ukA
lemma lift[Fintype K](F:ContactPoly (Polynomial K))(Q:Tri K)(x:K)(y:K[X])
  (q H top d:ℕ)
  (n:F.natDegree<=1)(e:contactDeriv F=0)(test:cTr F x y Q d)
  (l:y.natDegree<=q)(g:mixed q F<=H)
  (zz:∀j i,(((uiq x y Q).coeff j).coeff i).natDegree<=top)
  (f:∀z:K,als ((ubu F z).coeff 0) ((ubu F z).coeff 1) (specialize Q z)=0)
  (b:top+H< Fintype.card K)
  (k:alk F x y 1≠0):ahY Q x y d:=by
 intro i j m
 let a:=((uiq x y Q).coeff j).coeff i
 suffices h:a*alk F x y 1=0 from (mul_eq_zero.mp h).resolve_right k
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
 ·intro z
  rw[id_eq,eval_mul]
  by_cases c:(alk F x y 1).eval z=0
  ·rw[c,mul_zero]
  have o:=(solved F Q x y d n e test z c (f z)).1 i j m
  simp only[blv,coeff_map,coe_mapRingHom,coe_evalRingHom] at o
  exact mul_eq_zero_of_left o _
 exact natDegree_mul_le.trans_lt ((Nat.add_le_add (zz j i) (fibre_cap x y l g 1)).trans_lt b)
lemma iBC(F:ContactPoly (Polynomial K))(x:K)(y:K[X])
  (z:K)(P:K[X])(a:P.eval x=y.eval z)(c:(alk F x y 1).eval z≠0):
  IsCoprime (X-C x) (((ubu F z).coeff 1).eval P):=by
 let A:=ubu F z
 let V:=P.comp (C x+X)-C (y.eval z)
 have v:V.eval 0=0:=by simp[V,eval_comp,a]
 refine(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp ?_)
 change ((A.coeff 1).eval P).eval x≠0
 have r:=congrArg (fun p:K[X]=>p.eval 0) (dgH x (y.eval z) P (A.coeff 1))
 change ((tU x _ (A.coeff 1)).eval V).eval 0=_ at r
 have b (R:BiPoly K):(R.eval V).eval 0=(R.map (evalRingHom 0)).eval (V.eval 0):=
  (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) V).symm
 rw[b,v,<-coeff_zero_eq_eval_zero,
  coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at r
 unfold A at r ⊢
 rw[<-r,<-b9I,cRT]
 exact c
lemma al6(F G:ContactPoly (Polynomial K))(Q:Tri K)(x:K)(y:K[X])(z:K)
  (s d:ℕ)(P W t:K[X])(g:F.natDegree<=1)(l:G.natDegree<=s)
  (h:contactDeriv F=0)(test:cTr F x y Q d)
  (k:als ((ubu F z).coeff 0) ((ubu F z).coeff 1) (specialize Q z)=0)
  (j:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
  (m:t≠0)(n:evalContact (ubu G z) P=t^(4*s)*W)
  (a:P.eval x=y.eval z)(f:(alk F x y 1).eval z≠0)(b:evalContact (ubu F z) P=0):
  (X-C x)^(2*d)∣W:=by
 have c:=(solved F Q x y d g h test z f k).2 P a b
 have e:=uzM (ubu F z) (ubu G z) P s
  (natDegree_map_le.trans g) (natDegree_map_le.trans l) b
 rw[<-aQ8,fv3 _ _ _ _ j,eval_mul,eval_C,n,mul_left_comm _ (t^(4*s))] at e
 have q:=mul_left_cancel₀ (pow_ne_zero _ m) e
 rw[q] at c
 exact(iBC F x y z P a f).pow.dvd_of_dvd_mul_left c
end
end bh6
end
end ProximityPrize.SubmissionBinaryLower.DC
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace akH
def upc(a:Bool)(s J d l:ℕ):Type:=if a then uru s J d l else a5W s J d
instance (tight:Bool)(s J d l:ℕ):Fintype (upc tight s J d l):=by
 cases tight<;>unfold upc<;>simp only[Bool.false_eq_true,if_false,if_true]<;>infer_instance
abbrev dg7(t E:K[X])(F:ContactPoly K):=
 ∃H,bQ2 t E (F.coeff 0) (F.coeff 1) H
lemma iOh[Fintype K](t E:K[X])(o:E∣t)(F:ContactPoly K)(s J:ℕ)
  (c:Monic t)(d:t.natDegree< Fintype.card K)(a:Shape t F)(p:dg7 t E F):
  ∃T:BiPoly K→ₗ[K] (uru s J t.natDegree E.natDegree->K), ∀G:ContactPoly K,
   s<=J->s%2=0->F.natDegree<=1->G.natDegree<=s->contactDeriv F=0->contactDeriv G=0 ->
   (∀j,(G.coeff j).natDegree<=J-j) ->
   ∀Q:BiPoly K,Q=F.resultant G 1 s->Q.natDegree<=J+4*s->T Q=0 ->
   C (t^(4*s))∣Q:=by
 obtain⟨e,de,XA⟩:=hHc _ _ c.ne_zero d a.pr
 refine⟨en3 e t E s J,?_⟩
 intro G h b q u k m l Q g f zero
 have r:KN (F.coeff 0)=0:=by
  simpa [uhv] using congrArg (fun p:ContactPoly K=>p.coeff 0) k
 obtain⟨H,hs⟩:=p
 exact iY9 e t E o s J c de _ _ H Q (by rw[g];exact fQs F G s q u k m b)
  r (hO5 _ _ _ a.high XA) f
  (by rw[g];exact anO.res _ _ _ _ h a.th a.tf l) b h hs
   (fun n v=>by rw[g];exact hs.res v h l) zero
open uht
lemma iWr[Fintype K](t E:K[X])(o:E∣t)(a:Bool)(F:ContactPoly (Polynomial K))(s J top:ℕ)
  (f:Monic t)(d:t.natDegree< Fintype.card K)
  (z:Fin (top+1)↪K)(b:∀i,Shape t (ubu F (z i)))
  (p:a=true->∀i,dg7 t E (ubu F (z i))):
  ∃T:BiPoly (Polynomial K)→ₗ[K] (Fin (top+1)×upc a s J t.natDegree E.natDegree->K),
   ∀G:ContactPoly (Polynomial K),
   s<=J->s%2=0->F.natDegree<=1->G.natDegree<=s->contactDeriv F=0->contactDeriv G=0 ->
   totalDegree G<=J ->
   ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s ->
   Q.natDegree<=J+4*s->(∀k i,((Q.coeff k).coeff i).natDegree<=top) ->
   T Q=0->C ((t^(4*s)).map C)∣Q:=by
 cases a with
 | false=>exact gate t F s J top f d z b
 | true=>
  have c:=fun i:Fin (top+1)=>iOh t E o (ubu F (z i)) s J f d (b i) (p rfl i)
  refine⟨LinearMap.pi (fun i:Fin (top+1)×upc true s J t.natDegree E.natDegree=>
   (LinearMap.proj i.2).comp ((c i.1).choose.comp (eOU (z i.1)))),?_⟩
  intro G u e q r l m w Q n g x zero
  refine interpolate z Q _ (fun k i=>by rw[Fintype.card_fin];exact Nat.lt_succ_of_le (x k i)) ?_
  intro i
  refine(c i).choose_spec (ubu G (z i)) u e
   (natDegree_map_le.trans q) (natDegree_map_le.trans r) (cKP _ _ l) (cKP _ _ m)
   ?_ (specialize Q (z i)) (by rw[n,aQ8]) (natDegree_map_le.trans g) ?_
  ·intro j
   rw[ubu,coeff_map,Polynomial.coe_mapRingHom]
   refine natDegree_map_le.trans ?_
   by_cases h:G.coeff j=0
   ·simp[h]
   have:=u5n (upw.mp w) j h
   omega
  ·ext v
   exact congrFun zero (i,v)
end akH
section
open ujb umc BCHKSSubstitutionVanish
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def stack{A B V:Type} [AddCommMonoid V] [Module K V]
  (f:V→ₗ[K] (A->K))(g:V→ₗ[K] (B->K)):V→ₗ[K] (A⊕B->K) where
 toFun x:=Sum.elim (f x) (g x)
 map_add' x y:=by funext a;cases a<;>simp
 map_smul' c x:=by funext a;cases a<;>simp
omit [CharP K 2] in
lemma byT{A B V:Type} [AddCommMonoid V] [Module K V]
  (f:V→ₗ[K] (A->K))(g:V→ₗ[K] (B->K))(x:V)
  (test:stack f g x=0):f x=0/\g x=0:=
 ⟨funext (fun a=>congrFun test (.inl a)),funext (fun b=>congrFun test (.inr b))⟩
structure auN (F:ContactPoly (Polynomial K))(x:ι↪K)(y:ι->K[X])
  (k:ι->ℕ)(U:Finset ι)(S:Finset K)(P:K->K[X])(t:K[X])(H:ℕ) where
 D:K[X]
 E:K[X]
 A:K[X][X]
 B:K[X][X]
 dm:D.Monic
 em:E.Monic
 tm:t.Monic
 it:E∣t
 XA:IsCoprime D E
 ac:aBP.Cap A H
 bc:aBP.Cap B H
 shape: ∀z∈S,akH.Shape t (ubu F z)
 dc: ∀z∈S,aBP.avg D A B F z (P z)
 ec: ∀z∈S,aBP.avg E A B F z (P z)
 fac: ∀z∈S,∃L:K[X],((ubu F z).coeff 1).eval (P z)=D*E*L/\IsCoprime t L
 hn: ∀z∈S,((ubu F z).coeff 1).eval (P z)≠0
 te: ∀i∈U,X-C (x i)∣E
 force: ∀i∈U,∀z∈S,(P z).eval (x i)=(y i).eval z
 tight:Bool
 avK:tight=true->∀z∈S,akH.dg7 t E (ubu F z)
 free: ∀i,k i≠0->i∉U->IsCoprime (X-C (x i)) t
def bsf(F G:ContactPoly (Polynomial K))(x:ι↪K)(y:ι->K[X])
  (k:ι->ℕ)(U:Finset ι)(S:Finset K)(P:K->K[X])(t:K[X])(s d b:ℕ):Prop:=
 (∀i,k i=0->uht.alk F (x i) (y i) 1≠0 ->
  ahY (F.resultant G 1 s) (x i) (y i) d) /\
 (∀i∈U,ahY (F.resultant G 1 s) (x i) (y i) (s+2*b)) /\
 ∀z∈S,evalContact (ubu F z) (P z)=0 ->
  ∃W:K[X],evalContact (ubu G z) (P z)=t^(4*s)*W /\
   (∀i,k i=0->(P z).eval (x i)=(y i).eval z->(uht.alk F (x i) (y i) 1).eval z≠0 ->
     (X-C (x i))^(2*d)∣W) /\
   (∀i∈U,(X-C (x i))^(2*b)∣W)
variable {F:ContactPoly (Polynomial K)}{x:ι↪K}{y:ι->K[X]}{k:ι->ℕ}{U:Finset ι}
 {S:Finset K}{P:K->K[X]}{t:K[X]}{H:ℕ}
namespace auN
variable (p:auN F x y k U S P t H)
abbrev aBU(s J top d b:ℕ):=
 (Fin (top+1)×akH.upc p.tight s J t.natDegree p.E.natDegree) ⊕
 (Fin (top+(J+4*s)*H+1)×aBP.Box (s/2) p.D.natDegree) ⊕
 (Fin (top+(J+4*s)*H+1)×aBP.Box (s/2+b) p.E.natDegree) ⊕
 ({i // k i=0}×uht.Box d (top+2*d*H))
end auN
end
section
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)}{x:ι↪K}{y:ι->K[X]}{k:ι->ℕ}{U:Finset ι}
section
variable {S:Finset K}{P:K->K[X]}{t:K[X]}{H:ℕ}
namespace auN
variable (p:auN F x y k U S P t H)
include p
lemma aXG[Fintype K](s J top d b q:ℕ)(G:ContactPoly (Polynomial K))(Q:Tri K)
  (n:F.natDegree<=1)(r:contactDeriv F=0)(A:G.natDegree<=s)
  (v:∀i,(y i).natDegree<=q)(M:mixed q F<=H)
  (g:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
  (zd:∀i j,((Q.coeff i).coeff j).natDegree<=top)
  (zz:∀i j l,(((uiq (x i) (y i) Q).coeff j).coeff l).natDegree<=top)
  (N:Q.natDegree<=J)(e:top+H< Fintype.card K)
  (u:∀z:K,als ((ubu F z).coeff 0) ((ubu F z).coeff 1) (specialize Q z)=0)
  (z:Fin (top+J*H+1)↪K)(zs:∀i,z i∈S)(O:q<=H)
  (B:∀z∈S,aBP.Order p.D (taylor (P z) (specialize Q z)) s)
  (o:∀z∈S,aBP.Order p.E (taylor (P z) (specialize Q z)) (s+2*b))
  (sh:∀i,k i=0->bh6.cTr F (x i) (y i) Q d):
  bsf F G x y k U S P t s d b:=by
 refine⟨?_,?_,?_⟩
 ·intro i a hn
  exact aBP.hBD _ _ _ _ _ _ g
   (bh6.lift F Q (x i) (y i) q H top d n r (sh i a) (v i) M (zz i) u e hn)
 ·intro i a
  apply aBP.hBD _ _ _ _ _ _ g
  refine aBP.iGj z Q p.E (fun j=>P (z j)) (x i) (y i) (s+2*b) top J q
   (p.te i a) (fun j=>p.force i a _ (zs j)) (fun j=>o _ (zs j)) ?_ N (v i) zd
  rw[Fintype.card_fin,mul_comm q J]
  exact Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left J O) top)
 intro w h c
 obtain⟨L,fac,free⟩:=p.fac w h
 obtain⟨V,hV⟩:=aBP.iYk w (P w) p.D p.E t L F G s b Q n A c p.it p.XA (p.hn w h)
  g fac free (B w h) (o w h)
 rw[mul_assoc] at hV
 refine⟨p.E^(2*b)*V,hV,?_,?_⟩
 ·intro i a m f
  exact bh6.al6 F G Q (x i) (y i) w s d (P w) _ t n A r (sh i a) (u w)
   g p.tm.ne_zero hV m f c
 ·intro i a
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (p.te i a) _) _
end auN
end
section
variable {S:Finset K}{P:K->K[X]}{t:K[X]}{H:ℕ}
namespace auN
variable (p:auN F x y k U S P t H)
lemma samples{A:Finset K}{n:ℕ}(a:n<=A.card):
  ∃z:Fin n ↪ K,∀i,z i∈A:=by
 let f:Fin n ↪ A:=(Fin.castLEEmb (show n<=Fintype.card A by simpa using a)).trans
  (Fintype.equivFin A).symm.toEmbedding
 exact⟨⟨fun i=>(f i).val,fun _ _ h=>f.injective (Subtype.ext h)⟩,fun i=>(f i).property⟩
set_option maxHeartbeats 1300000 in
lemma gate[Fintype K](s J top d b q:ℕ)
  (f:F.natDegree<=1)(c:contactDeriv F=0)
  (C:∀i,(y i).natDegree<=q)(R:mixed q F<=H)
  (g:top+H< Fintype.card K)(tr:t.natDegree< Fintype.card K)
  (h:top+(J+4*s)*H< S.card)(qh:q<=H)(sj:s<=J)(a:s%2=0):
  ∃T:Tri K→ₗ[K] (p.aBU s J top d b->K),
   ∀G:ContactPoly (Polynomial K),G.natDegree<=s->contactDeriv G=0->totalDegree G<=J ->
   ∀Q:Tri K,Q=F.resultant G 1 s->Q≠0->Q.natDegree<=J+4*s ->
   (∀k i,((Q.coeff k).coeff i).natDegree<=top)->ah1 0 q 1 top Q ->
   T Q=0->bsf F G x y k U S P t s d b:=by
 obtain⟨z,zs⟩:=samples h
 obtain⟨w,ws⟩:=samples (show top+1<=S.card by omega)
 obtain⟨Tf,lfixed⟩:=akH.iWr t p.E p.it p.tight F s J top p.tm tr w (fun i=>p.shape _ (ws i)) (fun e i=>p.avK e _ (ws i))
 obtain⟨Td,ld⟩:=aBP.gate p.D F p.A p.B (s/2) (J+4*s) top H p.dm p.ac p.bc z
  (fun i=>⟨_,p.dc _ (zs i)⟩)
 obtain⟨Te,le⟩:=aBP.gate p.E F p.A p.B (s/2+b) (J+4*s) top H p.em p.ac p.bc z
  (fun i=>⟨_,p.ec _ (zs i)⟩)
 let m:Tri K→ₗ[K] (({i // k i=0}×uht.Box d (top+2*d*H))->K):=
  LinearMap.pi (fun r=>(LinearMap.proj r.2).comp (bh6.equations F (x r.1.val) (y r.1.val) d _))
 obtain⟨jS,clear⟩:=iVV (t^(4*s)) (pow_ne_zero _ p.tm.ne_zero)
 refine⟨stack Tf ((stack Td (stack Te m)).comp jS),?_⟩
 intro G u O td Q n L V zd wt j
 obtain⟨tf,aiJ⟩:=byT _ _ _ j
 obtain⟨td0,aiJ⟩:=byT Td (stack Te m) (jS Q) aiJ
 obtain⟨te,tk⟩:=byT Te m (jS Q) aiJ
 have E:=clear Q (lfixed G sj a f u c O td Q n V zd tf)
 have o:=mjZ F G s f u c O a t p.tm.ne_zero (jS Q) (n.symm.trans E)
 have N:=u8K Q _ (jS Q) L E _ zd
 have W:=(fun i=>aJQ Q (jS Q) _ (x i) (y i) (C i) wt L E)
 have M:(jS Q).natDegree<=J+4*s:=(natDegree_le_of_dvd ⟨_,E.trans (mul_comm _ _)⟩ L).trans V
 apply p.aXG s (J+4*s) top d b q G (jS Q) f c u C R (n.symm.trans E) N W M
  g o z zs qh
 ·intro l v
  have:=ld _ f c o M N td0 l _ (p.dc l v)
  rwa [show 2*(s/2)=s by omega] at this
 ·intro l v
  have:=le _ f c o M N te l _ (p.ec l v)
  rwa [show 2*(s/2+b)=s+2*b by omega] at this
 intro i hi
 apply bh6.iB3 F _ _ _ d top q H (C i) R (W i)
 exact funext fun r=>congrFun tk (⟨i,hi⟩,r)
end auN
end
end
section
open ul7 BCHKSSubstitutionVanish
variable {ι:Type}{q d:ℕ}
def bBb(x:ι↪K)(S:Finset K)(P:K->K[X])(t:K[X])(bonus:K->ℕ)
  (F G:ContactPoly (Polynomial K)):Prop:=
 ∀z∈S,evalContact (ubu F z) (P z)=0 ->
  ∃R:K[X],R≠0/\bonus z<=R.natDegree/\IsCoprime R t /\
   (∀i,IsCoprime (X-C (x i)) R)/\R∣evalContact (ubu G z) (P z)
def azj(E:Type)(F:ContactPoly (Polynomial K))(x:ι↪K)(y:ι->K[X])(U:Finset ι)
  (S:Finset K)(P:K->K[X])(t:K[X])(s J w W top h:ℕ)(bonus:K->ℕ):Prop:=
 ∃T:Tri K→ₗ[K] (E->K),
  ∀G:ContactPoly (Polynomial K),G.natDegree<=s->contactDeriv G=0 ->
  ∀Q:Tri K,Q=F.resultant G 1 s->Q.natDegree<=J->(∀k i,((Q.coeff k).coeff i).natDegree<=top) ->
  (∀k,(Q.coeff k).natDegree<=W-w*k)->(∀i∈U,ahY Q (x i) (y i) h) ->
  T Q=0->bBb x S P t bonus F G
omit [CharP K 2] in
lemma cMt(F:ContactPoly (Polynomial K))(x:ι↪K)(y:ι->K[X])(U:Finset ι)
  (S:Finset K)(P:K->K[X])(t:K[X])(s J w W top h:ℕ):
  azj Empty F x y U S P t s J w W top h 0:=
 ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ _ _=>⟨1,one_ne_zero,Nat.zero_le _,isCoprime_one_left,
  fun _=>isCoprime_one_right,one_dvd _⟩⟩
namespace Graph
variable (g:Graph K q d)
def aZz(A:K[X])(F:ContactPoly (Polynomial K))(x:ι↪K)
  (P:K->K[X])(t:K[X])(a:ℕ)(bonus:K->ℕ):Prop:=
 ∀z∈g.S,∃μ b e h:K[X],Nonempty (Frame (g.r z) A μ (ubu F z)) /\
  IsCoprime (g.r z) t/\(∀i,IsCoprime (X-C (x i)) (g.r z)) /\
  g.r z=b*e/\b∣P z-μ/\IsCoprime (g.r z) h/\((ubu F z).coeff 1).eval (P z)=b^4*h /\
  bonus z<=a*d+4*a*e.natDegree
lemma bH2[Fintype K](D s a J w W top h:ℕ)(bonus:K->ℕ)(A:K[X])(n:ℕ->ℕ)
  (x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (dt:top+q*J<=q*D)(nz:A≠0)
  (l:∀k ≤ J,A.natDegree+(h-k)*U.card+n k<=Fintype.card K)
  (m:d+2*(A.natDegree+(W+D*d))< g.S.card*d)(hd:5*a<=D)
  (c:∀k ≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (M:F.natDegree<=1)(df:contactDeriv F=0)(j:s%2=0)(V:a<=s)
  (O:g.aZz A F x P t a bonus):
  azj (rows s a J q n) F x y U g.S P t s J w W top h bonus:=by
 obtain⟨T,law⟩:=g.gate D s a J w W top h A n x y U yd dt nz l m hd c
 refine⟨T,?_⟩
 intro G N dg Q H u zc wc C o z v B
 have f:=law F G M N df dg j (fun i hi=>by
  obtain⟨μ,_,_,_,p,_⟩:=O i hi
  exact⟨μ,p⟩) Q H u zc wc C o z v
 obtain⟨μ,b,e,h',⟨p⟩,ct,cx,br,bp,ch,eh,bon⟩:=O z v
 have E:e≠0:=right_ne_zero_of_mul (br ▸ p.rn)
 have R:e∣g.r z:=⟨b,by rw[br,mul_comm]⟩
 refine⟨g.r z^a*e^(4*a),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ E),?_,
  ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left R).pow_left,
  fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right R).pow_right,?_⟩
 ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ E),natDegree_pow,natDegree_pow]
  have rd:(g.r z).natDegree=d:=g.rd z v
  rwa [rd]
 ·have L:=uzM (ubu F z) (ubu G z) (P z) s (natDegree_map_le.trans M)
   (natDegree_map_le.trans N) B
  rw[eh] at L
  rw[H] at f
  simp only[aQ8] at f
  exact(p.cone (ubu G z) s).lI a V f (P z) b e h' _ br bp ch L
section
set_option maxHeartbeats 2400000
lemma lOS(r b e h V:K[X])(m s:ℕ)
 (c:r=b*e)(f:IsCoprime r h)(d:IsCoprime b e)
 (base:r^m*e^(4*m)∣V)(a:e^(5*m+1764)∣(b^4*h)^s*V):
 r^m*e^(4*m+1764)∣V:=by
 have g:IsCoprime e h:=f.of_isCoprime_of_dvd_left ⟨b,by rw[c,mul_comm]⟩
 have u:e^(5*m+1764)∣V:=((d.symm.pow_right.mul_right g).pow).dvd_of_dvd_mul_left a
 rw[c,mul_pow] at base ⊢
 rw[mul_assoc,<-pow_add,show m+(4*m+1764)=5*m+1764 by omega]
 exact d.pow.mul_dvd ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans base)) u
lemma eCo{α β:Type}(M:BiPoly (Polynomial K)→ₗ[K] (α->K))(N:BiPoly (Polynomial K)→ₗ[K] (β->K)):
 ∃T:BiPoly (Polynomial K)→ₗ[K] (α ⊕ β->K),∀Q,T Q=0->M Q=0/\N Q=0:=by
 refine⟨LinearMap.pi (Sum.elim (fun i=>(LinearMap.proj i).comp M)
   (fun j=>(LinearMap.proj j).comp N)),?_⟩
 intro Q a
 exact⟨funext fun i=>congrFun a (.inl i),funext fun i=>congrFun a (.inr i)⟩
def dhk(A:K[X])(F:ContactPoly (Polynomial K))(x:ι↪K)
  (P:K->K[X])(t:K[X])(a:ℕ)(bonus:K->ℕ):Prop:=
 ∃N H:K[X],N.natDegree<=3500000/\H.natDegree<=2500000/\
 ∀z∈g.S,∃μ b e h:K[X],Nonempty (Frame (g.r z) A μ (ubu F z)) /\
  IsCoprime (g.r z) t/\(∀i,IsCoprime (X-C (x i)) (g.r z)) /\
  g.r z=b*e/\b∣P z-μ/\IsCoprime (g.r z) h/\((ubu F z).coeff 1).eval (P z)=b^4*h /\
  (IsCoprime b e/\IsCoprime e H/\e∣H*P z-N/\
  bonus z<=a*d+(4*a+1764)*e.natDegree\/bonus z<=a*d+4*a*e.natDegree)
lemma mMA[Fintype K](D s a J w W top h:ℕ)(bonus:K->ℕ)(A:K[X])(n:ℕ->ℕ)
  (x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (dt:top+q*J<=q*D)(nz:A≠0)
  (L:∀k ≤ J,A.natDegree+(h-k)*U.card+n k<=Fintype.card K)
  (M:d+2*(A.natDegree+(W+D*d))< g.S.card*d)(hd:5*a+1764<=D)
  (f:∀k ≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (fd:F.natDegree<=1)(df:contactDeriv F=0)(B:s%2=0)(al:a<=s)
  (pa:g.dhk A F x P t a bonus)
  (hw:w=1048575)(dj:D=470114800)(wj:W<=24500000000)(jj:J<=22337)(ld:36<=d)(sz:7000000000<=g.S.card):
  azj (rows s a J q n ⊕ dFB q d) F x y U g.S P t s J w W top h bonus:=by
 subst w D
 obtain⟨N,H,hn,hh,pass⟩:=pa
 obtain⟨T,law⟩:=g.gate 470114800 s a J 1048575 W top h A n x y U yd dt nz L M (by omega) f
 obtain⟨R,split⟩:=eCo T (g.dHo 470114800 (5*a) (90000000000+470114800*d) (uqF H N J))
 refine⟨R,?_⟩
 intro G gd dg Q eq v zc wc wd O z m C
 obtain⟨base,added⟩:=split Q O
 have j:=law F G fd gd df dg B (fun i hi=>by
  obtain⟨μ,_,_,_,p,_⟩:=pass i hi
  exact⟨μ,p⟩) Q eq v zc wc wd base
 have u:=g.lN5 H N J (5*a) W top Q hh hn wj jj wc zc (by omega) hd ld sz j added
 obtain⟨μ,b,e,h',⟨p⟩,ct,cx,br,bp,ch,eh,budget⟩:=pass z m
 have V:e≠0:=right_ne_zero_of_mul (br ▸ p.rn)
 have E:e∣g.r z:=⟨b,by rw[br,mul_comm]⟩
 rcases budget with ⟨cb,ce,wb,wa⟩|wa
 case inr=>
  refine⟨g.r z^a*e^(4*a),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ V),?_,
   ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left E).pow_left,
   fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right E).pow_right,?_⟩
  ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ V),natDegree_pow,natDegree_pow]
   have rd:(g.r z).natDegree=d:=g.rd z m
   rwa [rd]
  ·have o:=uzM (ubu F z) (ubu G z) (P z) s (natDegree_map_le.trans fd)
    (natDegree_map_le.trans gd) C
   rw[eh] at o
   have c:=j z m
   simp only[eq,aQ8] at c
   exact(p.cone (ubu G z) s).lI a al c (P z) b e h' _ br bp ch o
 have l:=fxd H N (P z) (g.r z) e J (5*a) 1764 Q z v E ce wb (j z m)
  (fun k hk=>u k hk z m)
 refine⟨g.r z^a*e^(4*a+1764),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ V),?_,
  ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left E).pow_left,
  fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right E).pow_right,?_⟩
 ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ V),natDegree_pow,natDegree_pow]
  have rd:(g.r z).natDegree=d:=g.rd z m
  rwa [rd]
 ·have o:=uzM (ubu F z) (ubu G z) (P z) s (natDegree_map_le.trans fd)
   (natDegree_map_le.trans gd) C
  rw[eh] at o
  rw[eq,aQ8,o] at l
  have c:=j z m
  simp only[eq,aQ8] at c
  exact lOS _ _ _ _ _ a s br ch cb ((p.cone (ubu G z) s).lI a al c (P z) b e h' _ br bp ch o) l
lemma eiD(r b e h V:K[X])(m s a:ℕ)
 (d:r=b*e)(g:IsCoprime r h)(f:IsCoprime b e)
 (base:r^m*e^(4*m)∣V)(c:e^(5*m+a)∣(b^4*h)^s*V):
 r^m*e^(4*m+a)∣V:=by
 have j:IsCoprime e h:=g.of_isCoprime_of_dvd_left ⟨b,by rw[d,mul_comm]⟩
 have u:e^(5*m+a)∣V:=((f.symm.pow_right.mul_right j).pow).dvd_of_dvd_mul_left c
 rw[d,mul_pow] at base ⊢
 rw[mul_assoc,<-pow_add,show m+(4*m+a)=5*m+a by omega]
 exact f.pow.mul_dvd ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans base)) u
def ech(c:ℕ)(A:K[X])(F:ContactPoly (Polynomial K))(x:ι↪K)
  (P:K->K[X])(t:K[X])(a:ℕ)(bonus:K->ℕ):Prop:=
 ∃N H:K[X],N.natDegree<=1831000/\H.natDegree<=780000/\
 ∀z∈g.S,∃μ b e h:K[X],Nonempty (Frame (g.r z) A μ (ubu F z)) /\
  IsCoprime (g.r z) t/\(∀i,IsCoprime (X-C (x i)) (g.r z)) /\
  g.r z=b*e/\b∣P z-μ/\IsCoprime (g.r z) h/\((ubu F z).coeff 1).eval (P z)=b^4*h /\
  (IsCoprime b e/\IsCoprime e H/\e∣H*P z-N/\
  bonus z<=a*d+(4*a+(2*k76 c))*e.natDegree\/bonus z<=a*d+4*a*e.natDegree)
lemma mMB[Fintype K](f:ℕ)(D s a J w W top h:ℕ)(bonus:K->ℕ)(A:K[X])(n:ℕ->ℕ)
  (x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (dt:top+q*J<=q*D)(nz:A≠0)
  (M:∀k ≤ J,A.natDegree+(h-k)*U.card+n k<=Fintype.card K)
  (O:d+2*(A.natDegree+(W+D*d))< g.S.card*d)(hd:5*a+(2*k76 f)<=D)
  (j:∀k ≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (fd:F.natDegree<=1)(df:contactDeriv F=0)(C:s%2=0)(al:a<=s)
  (pa:g.ech f A F x P t a bonus)
  (hw:w=1048575)(dj:D=460114800)(wj:W<=21815000000)(jj:J<=19589)(ld:36<=d)(sz:7000000000<=g.S.card):
  azj (rows s a J q n ⊕ dFC q d f) F x y U g.S P t s J w W top h bonus:=by
 subst w D
 obtain⟨N,H,hn,hh,pass⟩:=pa
 obtain⟨T,law⟩:=g.gate 460114800 s a J 1048575 W top h A n x y U yd dt nz M O (by omega) j
 obtain⟨R,split⟩:=eCo T (g.a9y (k76 f) 460114800 (5*a) (38000000000+460114800*d) (uqF H N J))
 refine⟨R,?_⟩
 intro G gd dg Q eq B zc wc wd V z o E
 obtain⟨base,added⟩:=split Q V
 have l:=law F G fd gd df dg C (fun i hi=>by
  obtain⟨μ,_,_,_,p,_⟩:=pass i hi
  exact⟨μ,p⟩) Q eq B zc wc wd base
 have v:=g.lN6 f H N J (5*a) W top Q hh hn wj jj wc zc (by omega) hd ld sz l added
 obtain⟨μ,b,e,h',⟨p⟩,ct,cx,br,bp,ch,eh,budget⟩:=pass z o
 have en:e≠0:=right_ne_zero_of_mul (br ▸ p.rn)
 have L:e∣g.r z:=⟨b,by rw[br,mul_comm]⟩
 rcases budget with ⟨cb,ce,wb,wa⟩|wa
 case inr=>
  refine⟨g.r z^a*e^(4*a),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ en),?_,
   ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left L).pow_left,
   fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right L).pow_right,?_⟩
  ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
   have rd:(g.r z).natDegree=d:=g.rd z o
   rwa [rd]
  ·have u:=uzM (ubu F z) (ubu G z) (P z) s (natDegree_map_le.trans fd)
    (natDegree_map_le.trans gd) E
   rw[eh] at u
   have c:=l z o
   simp only[eq,aQ8] at c
   exact(p.cone (ubu G z) s).lI a al c (P z) b e h' _ br bp ch u
 have m:=fxd H N (P z) (g.r z) e J (5*a) (2*k76 f) Q z B L ce wb (l z o)
  (fun k hk=>v k hk z o)
 refine⟨g.r z^a*e^(4*a+(2*k76 f)),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ en),?_,
  ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left L).pow_left,
  fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right L).pow_right,?_⟩
 ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
  have rd:(g.r z).natDegree=d:=g.rd z o
  rwa [rd]
 ·have u:=uzM (ubu F z) (ubu G z) (P z) s (natDegree_map_le.trans fd)
   (natDegree_map_le.trans gd) E
  rw[eh] at u
  rw[eq,aQ8,u] at m
  have c:=l z o
  simp only[eq,aQ8] at c
  exact eiD _ _ _ _ _ a s (2*k76 f) br ch cb ((p.cone (ubu G z) s).lI a al c (P z) b e h' _ br bp ch u) m
end
end Graph
end
section
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)}{x:ι↪K}{y:ι->K[X]}{k:ι->ℕ}{U:Finset ι}
 {S:Finset K}{P:K->K[X]}{t:K[X]}{H:ℕ}
open uf8
def raw(F:ContactPoly (Polynomial K))(w W s q T:ℕ):afD K w W s q T→ₗ[K] Tri K where
 toFun u:=F.resultant (source q T u) 1 s
 map_add' u v:=by
  simp only[cbY,unr,coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  simp only[cMh,unr,cC,coeff_C_mul,mul_assoc,<- Finset.mul_sum]
  rw[RingHom.id_apply,Algebra.smul_def];rfl
namespace auN
variable (p:auN F x y k U S P t H)
end auN
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end UnitFourthPoleSweep48
section UnitFlexRow60
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)}{x:ι↪K}{y:ι->K[X]}{k:ι->ℕ}{U:Finset ι}
 {S:Finset K}{P:K->K[X]}{t:K[X]}{H:ℕ}
def OZ(k m s d b:ℕ)(u:Prop) [Decidable u]:ℕ:=
 if k=0 then d else if u then s+2*b else UL m k s
def al6(k m d b:ℕ)(u:Prop) [Decidable u]:ℕ:=
 if k=0 then d else if u then b else m
namespace auN
variable (p:auN F x y k U S P t H)
include p
lemma line(s d b:ℕ)(G:ContactPoly (Polynomial K))
  (e:bsf F G x y k U S P t s d b)
  (i:ι)(m:ℕ)
  (u:k i=0->uht.alk F (x i) (y i) 1≠0)
  (a:ahY (F.resultant G 1 s) (x i) (y i) (UL m (k i) s)):
  ahY (F.resultant G 1 s) (x i) (y i) (OZ (k i) m s d b (i∈U)):=by
 by_cases c:k i=0
 ·rw[OZ,ite_eq_left c]
  exact e.1 i c (u c)
 rw[OZ,ite_eq_right c]
 split
 ·exact e.2.1 i (by assumption)
 ·exact a
set_option maxHeartbeats 1300000 in
lemma vanish(s d b W:ℕ)(bonus:K->ℕ)(G:ContactPoly (Polynomial K))
  (w:bsf F G x y k U S P t s d b)(B:bBb x S P t bonus F G)
  (z:K)(v:z∈S)(o:evalContact (ubu F z) (P z)=0)
  (A:Finset ι)(m r:ι->ℕ)
  (c:∀i,i∈A↔(P z).eval (x i)=(y i).eval z)
  (e:∀i,k i=0->i∈A->(uht.alk F (x i) (y i) 1).eval z≠0)
  (l:∀i,k i=0->r i=0)
  (a:∀i,(X-C (x i))^(if i∈A then 2*m i else 2*r i)∣evalContact (ubu G z) (P z))
  (deg:(evalContact (ubu G z) (P z)).natDegree<=W)
  (j:W<(∑i,if i∈A then 2*al6 (k i) (m i) d b (i∈U) else 2*r i)+4*s*t.natDegree+bonus z):
  evalContact (ubu G z) (P z)=0:=by
 obtain⟨R,rn,rd,ct,cx,rs⟩:=B z v o
 obtain⟨V,ve,v0,v1⟩:=w.2.2 z v o
 rw[ve] at rs deg ⊢
 obtain⟨L,le⟩:=ct.pow_right.dvd_of_dvd_mul_left rs
 rw[le] at deg v0 v1 ⊢
 by_cases q:L=0
 ·simp[q]
 rw[natDegree_mul (pow_ne_zero _ p.tm.ne_zero) (mul_ne_zero rn q),
  natDegree_mul rn q,natDegree_pow] at deg
 let n (i:ι):=if i∈A then 2*al6 (k i) (m i) d b (i∈U) else 2*r i
 have u (i:ι):(X-C (x i))^(n i)∣L:=by
  refine(cx i).pow_left.dvd_of_dvd_mul_left ?_
  by_cases g:k i=0
  ·by_cases f:i∈A
   ·simp only[n,f,ite_true,al6,g]
    exact v0 i g ((c i).mp f) (e i g f)
   simp[n,f,l i g]
  by_cases f:i∈U
  ·have h:i∈A:=(c i).mpr (p.force i f z v)
   simp only[n,h,ite_true,al6,g,ite_false,f]
   exact v1 i f
  refine IsCoprime.dvd_of_dvd_mul_left (y:=t^(4*s)) (p.free i g f).pow ?_
  specialize a i
  rw[ve,le] at a
  simpa only[n,al6,g,f,ite_false] using a
 change W<(∑i,n i)+_+_ at j
 exact False.elim (q (ueP.cNe x L n u (by omega)))
end auN
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace adz
section
def height(d k:ℕ):ℕ:=
 if k<608 then
  (24475000000+470114800*d-1048575*k-2039000*(15776-k))/2+1
 else if k<2768 then
  (24415000000+470114800*d-1048575*k-2039000*(15776-k))/2+1
 else if k<10776 then
  (24315000000+470114800*d-1048575*k-2039000*(15776-k))/2+1
 else
  (24310000000+470114800*d-1048575*k-2094152*(15776-k))/2+1
def charge(d k:ℕ):ℤ:=(5250-free 2200 1050 k:ℕ)*(height d k:ℤ)
def ant(a b c e:ℤ)(k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
lemma delta(a b c e:ℤ)(k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
lemma chunk(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 2200 1050 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold charge
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma total(d:ℕ)(l:36<=d):
  ∑ k∈Finset.range 22338,charge d k<=159135565359579688+19297477985625000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=24310000002+470114800*(d:ℤ)
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24315000002+470114800*(d:ℤ)-2039000*15776
 have b:=chunk d 4600 8800 5 (-23000) 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have c:=chunk d 8800 10776 0 21000 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=chunk d 10776 15776 0 21000 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have h:=chunk d 15776 22338 0 21000 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 4600<=8800 by decide),z]
 unfold ant at b c h j
 dsimp[e,f,g] at b c h j
 linarith only[b,c,h,j]
end
section
abbrev Rows(q d:ℕ):=rows 2200 1050 22337 q (height d)
lemma MS(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(318271130719159376+38594955971250000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 22338,(5250-free 2200 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
def uji(d k:ℕ):ℤ:=(8880-free 2200 1776 k:ℕ)*(height d k:ℤ)
lemma uoq(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8880-free 2200 1776 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold uji
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma u88(d:ℕ)(n:36<=d):
  ∑ k∈Finset.range 22338,uji d k<=245833090769978260+35671079323224000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 1696,uji d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:8880-free 2200 1776 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=24310000002+470114800*(d:ℤ)
 let f:ℤ:=e-2094152*15776
 let b:ℤ:=24415000002+470114800*(d:ℤ)-2039000*15776
 let g:ℤ:=24315000002+470114800*(d:ℤ)-2039000*15776
 have c:=uoq d 1696 2768 5 (-8480) 990425 b (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,b];split_ifs<;>omega)
 have h:=uoq d 2768 8800 5 (-8480) 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=uoq d 8800 10776 0 35520 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have m:=uoq d 10776 15776 0 35520 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have l:=uoq d 15776 22338 0 35520 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 2768<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 1696<=2768 by decide),z]
 unfold ant at c h j l m
 dsimp[e,f,g,b] at c h j l m
 linarith only[c,h,j,l,m]
end
section
abbrev utV(q d:ℕ):=rows 2200 1776 22337 q (height d)
lemma u8F(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(491666181539956520+71342158646448000*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 22338,(8880-free 2200 1776 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
end
section
def uop(d k:ℕ):ℤ:=(10240-free 2200 2048 k:ℕ)*(height d k:ℤ)
lemma uxu(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(10240-free 2200 2048 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uop d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold uop
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma fwA(d:ℕ)(n:36<=d):
  ∑ k∈Finset.range 22338,uop d k<=270417825814559040+42443618948096000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 608,uop d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:10240-free 2200 2048 k=0:=by unfold free;omega
  simp[uop,e]
 let e:ℤ:=24310000002+470114800*(d:ℤ)
 let f:ℤ:=e-2094152*15776
 let b:ℤ:=24415000002+470114800*(d:ℤ)-2039000*15776
 let g:ℤ:=24315000002+470114800*(d:ℤ)-2039000*15776
 have c:=uxu d 608 2768 5 (-3040) 990425 b (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,b];split_ifs<;>omega)
 have h:=uxu d 2768 8800 5 (-3040) 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=uxu d 8800 10776 0 40960 990425 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have m:=uxu d 10776 15776 0 40960 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have l:=uxu d 15776 22338 0 40960 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uop d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 2768<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 608<=2768 by decide),z]
 unfold ant at c h j l m
 dsimp[e,f,g,b] at c h j l m
 linarith only[c,h,j,l,m]
end
section
abbrev u6B(q d:ℕ):=rows 2200 2048 22337 q (height d)
lemma fuV(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (u6B q d)<=q*(540835651629118080+84887237896192000*(d:ℤ)):=by
 have E:Fintype.card (u6B q d)=(∑ k∈Finset.range 22338,(10240-free 2200 2048 k)*height d k)*q:=by
  unfold u6B rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (fwA d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uop at h
 linarith only[h]
def ue2(a:Bool)(d:ℕ):ℕ:=
 if d=0 then 0 else if a then (660427630*d+555046127)/555046128 else d
def ufI(a:Bool):ℕ:=if a then 2048 else 1776
end
section
lemma u1q(a:Bool)(q d:ℕ)(b:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (ufI a) 22337 q (height (d+1)))<=
   q*(626239996725310080+71342158646448000*(ue2 a d:ℤ)):=by
 cases a
 ·apply(u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply(fuV q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true,if_neg (show d≠0 by omega)]
  omega
private lemma ups(x a b u m W C:ℕ)(d:a<=x)(e:x<=b)
  (j:a*m+W<=C+a*u)(k:b*m+W<=C+b*u):
  x*m+W<=C+x*u:=by
 obtain h|h:=le_total m u
 ·have c:=Nat.mul_le_mul_left (x-a) h
  rw[Nat.sub_mul,Nat.sub_mul] at c
  have f:=Nat.mul_le_mul_right m d
  have g:=Nat.mul_le_mul_right u d
  omega
 ·have c:=Nat.mul_le_mul_left (b-x) h
  rw[Nat.sub_mul,Nat.sub_mul] at c
  have f:=Nat.mul_le_mul_right m e
  have g:=Nat.mul_le_mul_right u e
  omega
lemma u7L(a:ℕ)(E:a<=2048) [Fintype K]{ι:Type}{q d:ℕ}(g:Graph K q d)
  (w W j h:ℕ)(B:K->ℕ)(A:K[X])(x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (N:36<=d)(J:d<=11650)(v:A≠0)(D:A.natDegree<=382597)
  (C:100000000000<=g.S.card)(p:1000000000000000<=Fintype.card K)
  (o:W+15130*2097152<=25687000000+15130*U.card)
  (f:W+5000*2097152<=24629000000+5000*U.card)
  (l:1940000<=U.card)(c:U.card<=2097152)(m:W<=24330000000+75000000)
  (L:w=1048575)(M:j=22337)(H:h=15738)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (s:F.natDegree<=1)(r:contactDeriv F=0)
  (z:g.aZz A F x P t a B)
  (top:ℕ)(O:top<=470092400*q):
  azj (rows 2200 a 22337 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.bH2 470114800 2200 a 22337 1048575 W top 15738 B A (height (d+1)) x y U yd
  ?_ v ?_ ?_ (by omega) ?_ F P t s r (by decide) (by omega) z
 ·omega
 ·intro k u
  have G:=Nat.mul_le_mul (show 15738-k<=15776 by omega) c
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d C
  omega
 intro k u
 have b:=Nat.mul_le_mul_left (15776-k) l
 have n:(15776-k)*U.card<=(15738-k)*U.card+38*U.card:=by
  have t:=Nat.mul_le_mul_right U.card (show 15776-k<=15738-k+38 by omega)
  rw[Nat.add_mul] at t
  exact t
 unfold height
 split
 ·have e:=ups (15776-k) 5000 15776 U.card 2039000 (W+38*U.card) 24945000000
   (by omega) (by omega) (by linarith only[f,m]) (by linarith only[o,l])
  rw[mul_comm _ 2039000] at e
  omega
 split
 ·have e:=ups (15776-k) 5000 15168 U.card 2039000 (W+38*U.card) 24885000000
   (by omega) (by omega) (by linarith only[f,m]) (by linarith only[o])
  rw[mul_comm _ 2039000] at e
  omega
 split
 ·have e:=ups (15776-k) 5000 13008 U.card 2039000 (W+38*U.card) 24785000000
   (by omega) (by omega) (by linarith only[f,m]) (by linarith only[f,o])
  rw[mul_comm _ 2039000] at e
  omega
 ·have e:=ups (15776-k) 0 5000 U.card 2094152 (W+38*U.card) 24692000000
   (by omega) (by omega) (by linarith only[m,c]) (by linarith only[f,m])
  rw[mul_comm _ 2094152] at e
  omega
lemma frp(a:ℕ)(G:a<=2048) [Fintype K]{ι:Type}{q d:ℕ}(g:Graph K q d)
  (w W j h:ℕ)(B:K->ℕ)(A:K[X])(x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (z:36<=d)(L:d<=11650)(C:A≠0)(E:A.natDegree<=382597)
  (r:7000000000<=g.S.card)(p:1000000000000000<=Fintype.card K)
  (o:W+15130*2097152<=25687000000+15130*U.card)
  (f:W+5000*2097152<=24629000000+5000*U.card)
  (l:1940000<=U.card)(c:U.card<=2097152)(m:W<=24330000000+75000000)
  (M:w=1048575)(N:j=22337)(J:h=15738)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (u:F.natDegree<=1)(s:contactDeriv F=0)
  (D:g.dhk A F x P t a B)
  (top:ℕ)(O:top<=470092400*q):
  azj (rows 2200 a 22337 q (height (d+1)) ⊕ Graph.dFB q d) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.mMA 470114800 2200 a 22337 1048575 W top 15738 B A (height (d+1)) x y U yd
  ?_ C ?_ ?_ (by omega) ?_ F P t u s (by decide) (by omega) D rfl rfl (by omega) (by decide) z r
 ·omega
 ·intro k v
  have H:=Nat.mul_le_mul (show 15738-k<=15776 by omega) c
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d r
  omega
 intro k v
 have b:=Nat.mul_le_mul_left (15776-k) l
 have n:(15776-k)*U.card<=(15738-k)*U.card+38*U.card:=by
  have t:=Nat.mul_le_mul_right U.card (show 15776-k<=15738-k+38 by omega)
  rw[Nat.add_mul] at t
  exact t
 unfold height
 split
 ·have e:=ups (15776-k) 5000 15776 U.card 2039000 (W+38*U.card) 24945000000
   (by omega) (by omega) (by linarith only[f,m]) (by linarith only[o,l])
  rw[mul_comm _ 2039000] at e
  omega
 split
 ·have e:=ups (15776-k) 5000 15168 U.card 2039000 (W+38*U.card) 24885000000
   (by omega) (by omega) (by linarith only[f,m]) (by linarith only[o])
  rw[mul_comm _ 2039000] at e
  omega
 split
 ·have e:=ups (15776-k) 5000 13008 U.card 2039000 (W+38*U.card) 24785000000
   (by omega) (by omega) (by linarith only[f,m]) (by linarith only[f,o])
  rw[mul_comm _ 2039000] at e
  omega
 ·have e:=ups (15776-k) 0 5000 U.card 2094152 (W+38*U.card) 24692000000
   (by omega) (by omega) (by linarith only[m,c]) (by linarith only[f,m])
  rw[mul_comm _ 2094152] at e
  omega
end
end adz
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end UnitFlexRow60
section UnitFourthMotionToll48
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace UG
section
def A48:ℕ:=1476421
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(L:ℕ):ℕ:=
 9138*A48+392*(regular f).card+6262*L+2200*(three f).card+10384*(U).card-1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4569)
 else if f.k i=2 then (if i∈regular f then 4765 else 4569)
 else 5669
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 196 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*tH m 2200 -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 2199)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b M:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 0 0 +
 (n₁:ℤ)*Ka q T H 4569 1 +
 (b:ℤ)*Ka q T H 4569 2 +
 (a:ℤ)*Ka q T H 4765 2 +
 (n₃:ℤ)*Ka q T H 5669 3 +
 (M:ℤ)*(Ka q T H 0 1-Ka q T H 4569 1)
lemma un7{r s:I->K}{q:ℕ}
  (f:Model r s q)(U:Finset I)(t:∀i∈U,f.k i=1)(T H:ℕ)(p: ∀ i,f.k i<=3):
  let o:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,Ka q T H (tY f U i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card o.card (U).card:=by
 dsimp only
 let l:=Finset.univ.filter fun i:I=>f.k i=0
 let m:=Finset.univ.filter fun i:I=>f.k i=1
 let c:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let d:=regular f
 let n:=Finset.univ.filter fun i:I=>f.k i=3
 have e: ∀ i:I,
   Ka q T H (tY f U i) (f.k i) =
   (if i∈l then Ka q T H 0 0 else 0) +
   (if i∈m then Ka q T H 4569 1 else 0) +
   (if i∈c then Ka q T H 4569 2 else 0) +
   (if i∈d then Ka q T H 4765 2 else 0) +
   (if i∈n then Ka q T H 5669 3 else 0) +
   (if i∈U then Ka q T H 0 1-Ka q T H 4569 1 else 0):=by
  intro i
  have u:=p i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases j:i∈U
  ·have b:=t i j
   have g:=a (by omega)
   simp[l,m,c,d,n,b,g,tY,j]
  interval_cases b:f.k i
  ·have g:=a (by decide);simp[l,m,c,d,n,b,g,tY,j]
  ·have g:=a (by decide);simp[l,m,c,d,n,b,g,tY,j]
  ·by_cases hr:i∈regular f<;>simp[l,m,c,d,n,b,hr,tY,j]
  ·have g:=a (by decide);simp[l,m,c,d,n,b,g,tY,j]
 simp only[e,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
lemma un6{o p:I->K}{q:ℕ}(f:Model o p q)
  (U:Finset I)(x:∀i∈U,f.k i=1)(n: ∀ i,f.k i<=3)(t:5242874<=f.WF)(s:f.WF<=5625471)
  (L:ℕ)(Az:Finset I)(v:L<=(Az.filter fun i=>f.k i=0).card)(r:A48<=Az.card)(c:three f⊆Az)(j:U⊆Az)
  :
  ufJ f U L < ∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 7700 (9761) (i∈U) else 2*ufg f i:=by
 have d (i:I):
   ((if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (392:ℤ) else 0) +
    (if i∈three f then (2200:ℤ) else 0) +
    (if i∈Az then (9138:ℤ)+(if f.k i=0 then 6262 else 0) else 0) +
    (if i∈U then (10384:ℤ) else 0):=by
  have y:=n i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases g:i∈U
  ·have b:=x i g
   have l:=a (by omega)
   have e:=j g
   simp[e,l,three,b,tY,DC.al6,g]
  by_cases e:i∈Az
  ·interval_cases b:f.k i
   ·have l:=a (by decide);simp[e,l,three,b,tY,DC.al6,g]
   ·have l:=a (by decide);simp[e,l,three,b,tY,DC.al6,g]
   ·by_cases hr:i∈regular f<;>simp[e,hr,three,b,tY,DC.al6,g]
   ·have l:=a (by decide);simp[e,l,three,b,tY,DC.al6,g]
  ·have w:i ∉ three f:=fun u=>e (c u)
   by_cases hr:i∈regular f<;>simp[e,hr,w,ufg,g]
 have m:((∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   392*((regular f).card:ℤ)+2200*((three f).card:ℤ)+9138*(Az.card:ℤ) +
   6262*((Az.filter fun i=>f.k i=0).card:ℤ)+10384*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[m]
 unfold ufJ A48 at *
 omega
def uj2(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=22337 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=470092400*q) /\
  tG Q wY<=24100000000 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=251000000)
def bOk(q:ℕ):aax:=
 ⟨true,782,8714104948,177,162,427684,8039715649,(if q=1 then 16751723445 else 29484683609),0,0⟩
open ucb
lemma bBT{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:uj2 a b q S P Az):
  PC a b q S P Az (4580000000000000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (4579999999900000000*q):=
  adN.lineOrder Q 4569 22337 (470092400*q) 24100000000 251000000
   (bOk q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>by
    have h:=arE z (Finset.mem_sdiff.mp d).1
    have g:A48<=ubx.A:=by decide
    omega)
 refine⟨E,1,fun _=>S \ E,fun _=>4579999999900000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
private lemma uow:
  oN 1048575 2200 13538 2201 =
   ![2423301,3554174800,0,3726817063822600,6150179859573245650,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fqP:
  oN 1048575 2200 13538 13537 =
   ![27368169,199832871492,0,209539724014516500,1905692947762274567050,0,0,0]:=by
 apply Iq 1048575 2200 13538 2201 5668 0 2200 0 2201 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uox:
  oN 1048575 2200 13538 13538 =
   ![27370369,199862652892,0,209570952043602600,1906115681592013102750,0,0,0]:=by
 rw[show (13538:ℕ)=13537+1 by decide,Xp,fqP]
 decide+kernel
private lemma uoy:
  ae3 1048575 2200 13538 =
   (27370369,199862652892,209570952043602600,1906115681592013102750):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 2199 13533 2200 =
   ![2421100,3549332600,0,3721739656378700,6139009563196665650,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fqO:
  oN 1048575 2199 13533 13532 =
   ![27345834,199594830710,0,209290120438556684,1902717455624716511660,0,0,0]:=by
 apply Iq 1048575 2199 13533 2200 5666 0 2199 0 2200 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uou:
  oN 1048575 2199 13533 13533 =
   ![27348033,199624587578,0,209321322744003083,1903139685222017182928,0,0,0]:=by
 rw[show (13533:ℕ)=13532+1 by decide,Xp,fqO]
 decide+kernel
private lemma uov:
  ae3 1048575 2199 13533 =
   (27348033,199624587578,209321322744003083,1903139685222017182928):=by
 rw[uj1,uou];rfl
lemma un8(W q T:ℕ)(h:1048575*13537<=W)(r:q*13537<=T+1):
  (aay 1048575 W 2200 q T 13537 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*27370369-q*199862652892) -
    (((T:ℤ)+1)*209570952043602600-q*1906115681592013102750):=by
 have a:=ulF 1048575 W 2200 q T 13537 1 (by decide) (by decide) h r
 dsimp only at a
 rw[uoy] at a
 dsimp only at a
 zify at a
 linear_combination a
lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*13532<=W-WF)(r:q*13532<=T-H+1):
  (aay 1048575 (W-WF) 2199 q (T-H) 13532 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*27348033-q*199624587578) -
    (((T:ℤ)-H+1)*209321322744003083-q*1903139685222017182928):=by
 have a:=ulF 1048575 (W-WF) 2199 q (T-H) 13532 2 (by decide) (by decide) h r
 dsimp only at a
 rw[uov] at a
 dsimp only at a
 zify [c,b] at a
 linear_combination a
end
section
def agh(q H n₀ M dt:ℕ):ℤ:=
 let T:=470000000*q
 (n₀:ℤ)*29648850*((T:ℤ)+17600*H+1)+
 (dt:ℤ)*76761722*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(10861^2-1100^2))*((T:ℤ)+24537*H+1)
def amx(q o d:ℕ):ℤ:=
 (q:ℤ)*(if 2<=o then (906451396725310080+72805842271656000*d) else 626239996725310080*o+71342158646448000*d)
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d:ℕ):ℤ:=
 let T:=470000000*q
 ((W+1)*(((T:ℤ)+1)*27370369-q*199862652892) -
  (((T:ℤ)+1)*209570952043602600-q*1906115681592013102750)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*27348033-q*199624587578) -
  (((T:ℤ)-H+1)*209321322744003083-q*1903139685222017182928)) -
 2*(uhE q T H n₀ n₁ n₃ a b M +
  (a:ℤ)*(MY 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
  agh q H n₀ M dt)-amx q o d
def erF(t n₀ n₁ n₃ L M dt B o d:ℕ):Prop:=
 31964235786949+120384304*n₃+(if 2<=o then 7052307931+566434003*d else 4872183446*o+555046127*d) <
 100000000*t+138298658*n₀+129266102*n₁+511436326*L+218679125*M+148440476*dt+81673*B
end
section
lemma ulu:
  rankKerD 0 2200=0/\tH 0 2200=0:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ult:
  rankKerD 0 2199=0/\tH 0 2199=0:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulx:
  rankKerD 4569 2200=36659826565/\tH 4569 2200=140910677832230:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulw:
  rankKerD 4568 2199=36628899004/\tH 4568 2199=140753493175562:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulv:
  rankKerD 4567 2199=36611223272/\tH 4567 2199=140661718572318:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulz:
  rankKerD 4765 2200=40211457795/\tH 4765 2200=159702021265470:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uly:
  rankKerD 4763 2199=40159731634/\tH 4763 2199=159428430035622:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ul1:
  rankKerD 5669 2200=58780628015/\tH 5669 2200=268258447495630:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ul0:
  rankKerD 5666 2199=58690993789/\tH 5666 2199=267711301981640:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
abbrev Data(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X]):=
 DC.auN f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)
lemma u1k(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (b:p.E.natDegree=U.card)(e:p.D.natDegree+p.E.natDegree<=t.natDegree)
  {β:ℕ}(g:β<=1)(tight:β=0->p.tight=true):
  (Fintype.card (p.aBU 2200 13537 (470000000*q+2200*mixed q f.F) 7700 9761):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(470000000*q+2200*mixed q f.F+1)
   <= agh q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=470000000*q
 have c:p.E.natDegree<=t.natDegree:=by omega
 have a:(Fintype.card (DC.akH.upc p.tight 2200 13537 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)<=76761722*t.natDegree:=by
  rcases(show β=0\/β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (DC.akH.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    DC.akH.ehl _ _ c]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (DC.akH.upc false 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.a5W 2200 13537 t.natDegree) by rfl,
    DC.akH.fQm]
   omega
  | true=>
   rw[show Fintype.card (DC.akH.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    DC.akH.ehl _ _ c]
   omega
 have d:=mul_le_mul_of_nonneg_right a
  (show (0:ℤ)<=470000000*q+2200*mixed q f.F+1 by positivity)
 unfold DC.auN.aBU
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,DC.aBP.count,
  Fintype.card_prod,DC.aBP.count,Fintype.card_prod,cRl,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold agh count
 rw[b] at e
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=1100^2*((470000000:ℤ)*q+24537*H+1) by positivity)
 dsimp only[H] at h
 rw[show (7700*(7700+1)/2:ℕ)=29648850 by decide,show (2200/2:ℕ)=1100 by decide]
 push_cast
 rw[b] at d ⊢
 linarith only[h,d]
end
section
noncomputable def amA (U:Finset I)(L dt B:ℕ):=ufJ f U L+8800*dt+B
noncomputable def effective (U:Finset I)(L dt B:ℕ):=amA f U L dt B+2200*(f.WF-1048574)
noncomputable def exceptional:=(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card
lemma part(e:∀i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
 let c:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have j:(three f).card=count f.k 3:=rfl
 have b:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c.card=2097152:=by
  have l: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have m:=e i
   have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[a (by decide)]
   ·simp[a (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[a (by decide)]
  have g:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>l i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at g
  have d:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[d] at g
  exact g
 exact b
end
section
noncomputable def high:=Finset.univ.filter fun i:I=>f.k i=2
lemma floor(a:∀i,f.k i<=3):
  2097152=(high f).card+count f.k 0+count f.k 1+count f.k 3/\(high f).card<=2097152:=by
 refine⟨?_,(Finset.card_le_univ _).trans ahk.ahW.le⟩
 have b (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1:=by
  have:=a i
  interval_cases v:f.k i<;>simp[v]
 have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>b i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at h
 unfold high
 rw[show N=2097152 by decide] at h
 unfold count
 omega
lemma cRK(U:Finset I)(i:I)(a:i∈high f):
  15738<=UL (tY f U i) (f.k i) 2200:=by
 have h:f.k i=2:=(Finset.mem_filter.mp a).2
 simp[tY,UL,h]
 split_ifs<;>decide
def bfh(dt B:ℕ):Prop:=
 2200*(f.WF-5242874+4*count f.k 0+2*count f.k 1)+0*count f.k 0+8800*dt+B <=
  2200*(234963+2*count f.k 3)+251000000
lemma bbW(m:5242874<=f.WF)(c:∀i,f.k i<=3)(dt B:ℕ)(s:bfh f dt B)
  (Az:Finset I)(g:A48<=Az.card)(b:three f⊆Az):
  2200*G_val f.WF f.k Az+0*(count f.k 0:ℤ)+8800*dt+B<=251000000:=by
 let a i:=(Az.filter fun j=>f.k j=i).card
 have e (i:ℕ):a i<=count f.k i:=Finset.card_le_card fun j q=>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp q).2⟩
 have n:count f.k 3<=a 3:=Finset.card_le_card fun i l=>
  Finset.mem_filter.mpr ⟨b l,(Finset.mem_filter.mp l).2⟩
 have t:(Az.filter fun j=>3<=f.k j).card=a 3:=by
  unfold a
  apply congrArg Finset.card
  ext j
  simp only[Finset.mem_filter]
  exact and_congr_right fun _=>⟨fun h=>le_antisymm (c j) h,fun h=>h.ge⟩
 have d:a 0+a 1+a 2+a 3=Az.card:=by
  have r (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=2 then 1 else 0)+(if f.k i=3 then 1 else 0)=1:=by
   have:=c i
   interval_cases v:f.k i<;>simp[v]
  have h:=Finset.sum_congr (s₁:=Az) rfl (fun i (_:i∈Az)=>r i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h
 unfold G_val
 rw[t]
 have o:=e 0
 have p:=e 1
 unfold bfh at s
 unfold A48 at g
 unfold a at o p n d ⊢
 rw[show wY-1=1048574 by decide]
 omega
end
end
end UG
end ProximityPrize.SubmissionBinaryLower.ueX
end UnitFourthMotionToll48
section UnitFourthNatSites48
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
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open Ew jZ ubw TK ucZ ucK ucb
open ubr ugW DC
namespace UG
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
section
lemma bdC{a b:K[X]}{x:L₀}(d:VH x a=0)(c:a∣b):VH x b=0:=
 zero_dvd_iff.mp (d ▸ map_dvd (VH x) c)
lemma dsq(a:K[X]):(a^2).derivative=0:=by
 rw[derivative_pow,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul]
lemma fpQ(t g:K[X])(k:ℕ)(h:t^(2*k)∣g):t^(2*k)∣g.derivative:=by
 obtain⟨b,hb⟩:=h
 rw[hb,derivative_mul,show (t^(2*k)).derivative=0 by
  rw[mul_comm,pow_mul,dsq],zero_mul,zero_add]
 exact dvd_mul_right _ _
structure bh0 (D:kA)(t:K[X]):Prop where
 a:t^4∣D.gj 2
 b:t^2∣D.gj 1
 m1:t∣Mi D 1
 m2:t^3∣Mi D 2
 ct:adH D
 LS: ∃u:K[X],t∣u/\u∣t/\u≠0/\aDZ D u
namespace bh0
variable {t:K[X]}(c:bh0 D t)
include c
lemma ad:t^4∣(D.gj 2).derivative:=fpQ t _ 2 c.a
lemma bd:t^2∣(D.gj 1).derivative:=fpQ t _ 1 c.b
lemma simple(x:L₀)(d:VH x t=0)(e:VH x (D.gj 0)=0):
  VH x (D.gj 0).derivative≠0:=by
 have v {r:K[X]}{k:ℕ}(h:0< k)(v:t^k∣r):VH x r=0:=bdC d ((dvd_pow_self _ h.ne').trans v)
 exact djx c.ct x (v (by decide) c.a) (v (by decide) c.b) e
  (v (by decide) c.ad) (v (by decide) c.bd) (bdC d c.m1) (v (by decide) c.m2)
lemma shape:DC.akH.Shape t D.F:=by
 have d:D.F.coeff 1=D.f1:=by rw[kA.f1]
 have j:D.F.coeff 0=D.f0:=by rw[kA.f0]
 have l (k:ℕ):t^(k-0)∣D.f1.coeff k:=by
  rw[h0]
  simp only[coeff_add,coeff_C_mul_X_pow,coeff_C]
  refine dvd_add (dvd_add ?_ ?_) ?_
  ·split_ifs with h
   ·subst k;exact c.a
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact c.b
   ·exact dvd_zero _
  split_ifs with h
  ·subst k;exact one_dvd _
  ·exact dvd_zero _
 constructor
 ·rw[d,j]
  obtain⟨u,tu,e,un,LS⟩:=c.LS
  obtain⟨pj⟩:=lKv un LS (fun x m=>c.simple x (bdC m e))
  obtain⟨H,hp⟩:=lKr pj
  exact⟨H,mkc hp tu⟩
 ·rw[d];exact l
 ·intro k
  rw[j,ugW.f0,show C (D.gj 0).derivative*X=C (D.gj 0).derivative*(X:K[X][X])^1 by simp]
  simp only[coeff_add,coeff_C_mul_X_pow,coeff_C]
  refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
  ·split_ifs with h
   ·subst k;exact one_dvd _
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;rw[show 2-1=1 by decide,pow_one];exact c.m1
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact c.m2
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact one_dvd _
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact c.bd
   ·exact dvd_zero _
  split_ifs with h
  ·subst k;exact c.ad
  ·exact dvd_zero _
 ·intro k n
  rw[d]
  by_cases h:k=1
  ·subst k;rw[h0];simp only[coeff_add,coeff_C_mul_X_pow,coeff_C];norm_num
  ·exact(pow_dvd_pow t (show 2<=k-0 by omega)).trans (l k)
 ·intro u e h g
  have z:(D.F.coeff 1).coeff 0=D.gj 0:=by rw[d,h0];simp only[coeff_add,coeff_C_mul_X_pow,coeff_C];norm_num
  rw[z] at h g
  apply isCoprime_self.mp
  rw[amh]
  intro x
  left
  intro f
  exact c.simple x (bdC f e) (bdC f h) (bdC f g)
end bh0
end
namespace bh0
variable {t:K[X]}(c:bh0 D t)
include c
lemma dS0(W:K[X]):t^2∣D.f1.eval W-D.gj 0:=by
 rw[h0,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_C,add_sub_cancel_right]
 exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow t (show 2<=4 by decide)).trans c.a) _)
  (dvd_mul_of_dvd_left c.b _)
lemma gd(W:K[X]):t^2∣(D.f1.eval W).derivative-(D.gj 0).derivative:=by
 rw[<-derivative_sub]
 exact fpQ _ _ 1 (c.dS0 W)
lemma fg(W:K[X]):t∣D.f0.eval W-(Mi D 0+(D.gj 0).derivative*W):=by
 rw[ugW.f0]
 simp only[eval_add,eval_mul,eval_C,eval_pow,eval_X]
 rw[show ∀a b c d e f:K[X],a+b+c+d+e+f-(a+d)=b+c+e+f by intros;ring]
 exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left c.m1 _)
  (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:3≠0)).trans c.m2) _))
  (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:2≠0)).trans c.bd) _))
  (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:4≠0)).trans c.ad) _)
lemma fO1{R:K[X]}(b:R∣t)(a:R∣D.gj 0):
  IsCoprime R (D.gj 0).derivative:=by
 rw[amh]
 intro x
 by_cases h:VH x R=0
 ·exact Or.inr (c.simple x (bdC h b) (bdC h a))
 ·exact Or.inl h
lemma fT1{R:K[X]}(a:R∣t)(b:R∣D.gj 0)(W:K[X]):
  IsCoprime R (D.f1.eval W).derivative:=by
 rw[amh]
 intro x
 by_cases h:VH x R=0
 ·right
  have e:=bdC h (a.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.gd W)))
  rw[map_sub] at e
  rw[sub_eq_zero.mp e]
  exact c.simple x (bdC h a) (bdC h b)
 ·exact Or.inl h
end bh0
namespace bh0
variable {t:K[X]}(c:bh0 D t)
lemma hf(D:kA):D.f0.eval D.P=D.f1.eval D.P*D.P.derivative:=by
 rw[mul_comm]
 exact(eq_neg_of_add_eq_zero_left (dhy D)).trans (CharTwo.neg_eq _)
include c
lemma center{z:K}{A B:K[X][X]}{F:ContactPoly (Polynomial K)}
  (g:A.map (evalRingHom z)=Mi D 0)(e:B.map (evalRingHom z)=(D.gj 0).derivative)
  (b:ubu F z=D.F)
  {R:K[X]}(a:R∣t)(d:R∣D.gj 0):
  aBP.avg R A B F z D.P:=by
 have f:R∣D.f1.eval D.P:=by
  exact(dvd_sub_left d).mp (a.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.dS0 D.P)))
 have h:R∣Mi D 0-(D.gj 0).derivative*D.P:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  exact(dvd_sub_right (by rw[hf];exact dvd_mul_of_dvd_left f _:R∣D.f0.eval D.P)).mp
   (a.trans (c.fg D.P))
 constructor
 ·rw[e];exact c.fO1 a d
 ·rw[g,e];exact h
 ·rw[b,<-kA.f1];exact f
 ·rw[b,<-kA.f1];exact c.fT1 a d _
 ·rw[b,<-kA.f1,<-kA.f0];exact hf D
end bh0
noncomputable def ca (F:ContactPoly (Polynomial K)):=(F.coeff 0).coeff 0
noncomputable def cb (F:ContactPoly (Polynomial K)):=(F.coeff 0).coeff 1
lemma fQl(F:ContactPoly (Polynomial K))(q j:ℕ):
  aBP.Cap ((F.coeff 0).coeff j) (mixed q F):=by
 intro i
 by_cases h:((F.coeff 0).coeff j).coeff i=0
 ·simp[h]
 exact(Nat.le_add_right _ _).trans ((ujW q _ F).mp (le_refl _) 0 j i h)
lemma coords{z:K}(d:Hz g z (P z) (Az z)):
  (ca g.F).map (evalRingHom z)=Mi d.D 0 /\
  (cb g.F).map (evalRingHom z)=(d.D.gj 0).derivative:=by
 have e (k:ℕ):((g.F.coeff 0).coeff k).map (evalRingHom z)=d.D.f0.coeff k:=by
  rw[kA.f0,d.aed]
  simp only[ubu,coeff_map,coe_mapRingHom]
 unfold ca cb
 rw[e,e,ugW.f0]
 simp only[coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_mul_X]
 norm_num
lemma att(u:v.Equiv w)(x:Pin f w g P Az)(e:q=1\/q=2)
  {z:K}(h:z∈u.V)(j:IsCoprime (p.r z) v.t):
  bh0 (x.d z (u.good z h).mem).D (normalize v.t):=by
 let c:=(u.good z h).mem
 obtain⟨m2,m1,A,B,pa,pb,_⟩:=u.hze x h e j
 rw[x.m1 z c] at m1
 rw[x.m2 z c] at m2
 rw[x.a z c] at pa
 rw[x.b z c] at pb
 have n:normalize v.t∣v.t:=(normalize_associated _).dvd
 exact⟨(pow_dvd_pow_of_dvd n 4).trans ⟨_,pa⟩,(pow_dvd_pow_of_dvd n 2).trans ⟨_,pb⟩,
  n.trans m1,(pow_dvd_pow_of_dvd n 3).trans m2,x.RG z c,
  ⟨v.t,n,(normalize_associated _).symm.dvd,v.tn,u.hzf x h e j⟩⟩
section
open ubr.HE.Iu.NO.Equiv
section
lemma cp(x:Pin f w g P Az)(e:q=1\/q=2)(a:Xo g):
  TD.ueG S 84 f.c:=
 (cK6 e a 1 0 S).congr fun z b=>by
  rw[x.c z b]
  exact(u4g (x.d z b) 0).1.symm
def GCD(t h A:K[X]):Prop:=
 A∣t/\A∣h/\∀b:K[X],b∣t->b∣h->b∣A
lemma eBr(x:Pin f w g P Az)(o:q=1\/q=2)(j:Xo g)
  {V:Finset K}(d:V⊆S)(t:K[X])(r:t≠0)(a:t.natDegree*84< V.card):
  ∃U⊆V,V.card<=U.card+t.natDegree*84/\∃A:K[X],A.Monic/\∀z∈U,GCD t (f.c z) A:=by
 have n (z:K)(h:z∈V):f.c z≠0:=fun e=>f.noRoot z (d h) 0 1 one_ne_zero (by simp[e])
 obtain⟨U,us,cc,A,an,at₁,gc⟩:=(cp x o j).fO0 d n t r a
 refine⟨U,us,cc,normalize A,monic_normalize an,?_⟩
 intro z p
 obtain⟨ca,l⟩:=gc z p
 exact⟨normalize_dvd_iff.mpr at₁,normalize_dvd_iff.mpr ca,
  fun b m k=>dvd_normalize_iff.mpr (l b m k)⟩
namespace GCD
variable {t h A:K[X]}(f0:GCD t h A)
include f0
lemma dual{R:K[X]}(c:t∣R-h):GCD t R A:=by
 refine⟨f0.1,(dvd_sub_left f0.2.1).mp (f0.1.trans c),?_⟩
 exact fun b a d=>f0.2.2 b a ((dvd_sub_right d).mp (a.trans c))
lemma vanish(x:L₀)(c:VH x t=0)(b:VH x h=0):VH x A=0:=by
 have a:EuclideanDomain.gcd t h∣A:=f0.2.2 _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
 have e:EuclideanDomain.gcd t h=t*EuclideanDomain.gcdA t h+h*EuclideanDomain.gcdB t h:=
  EuclideanDomain.gcd_eq_gcd_ab _ _
 apply bdC _ a
 rw[e,map_add,map_mul,map_mul,c,b,zero_mul,zero_mul,zero_add]
lemma split(c:IsCoprime A h.derivative):
  ∃L:K[X],h=A*L/\IsCoprime t L:=by
 obtain⟨L,eq⟩:=f0.2.1
 refine⟨L,eq,(amh _ _).mpr ?_⟩
 intro x
 by_contra! h
 have a:=f0.vanish x h.1 (by rw[eq,map_mul,h.2,mul_zero])
 have b:=((amh _ _).mp c x).resolve_left (not_not.mpr a)
 apply b
 rw[eq,derivative_mul,map_add,map_mul,map_mul,h.2,a,mul_zero,zero_mul,zero_add]
end GCD
end
section
def GA(g:Model u₀ u₁ q)(t:K[X]):=
 Finset.univ.filter fun i:I=>g.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
lemma cRh{z:K}(d:Hz g z (P z) (Az z)){t:K[X]}(c:bh0 d.D t)
  (i:I)(k:i∈GA g t)(T:Finset K)(l:6<=T.card):
  i∈Az z/\X-C (BinaryIRSProfile.domain i)∣d.D.gj 0:=by
 obtain⟨_,hk,ti⟩:=Finset.mem_filter.mp k
 refine⟨lZv d i hk ti ((pow_dvd_pow t (show 2<=4 by decide)).trans c.a)
  c.b ((dvd_pow_self _ (by decide:3≠0)).trans c.m2) c.m1 T l,?_⟩
 have j:=upD.dz2 d.D i (by rw[d.orders,hk])
 have e:(acq d.D (C (d.D.y i)) 1).eval (BinaryIRSProfile.domain i)=0:=by
  rw[bLE,upD.bnp,eval_C];exact j.2
 have f:X-C (BinaryIRSProfile.domain i)∣t:=dvd_iff_isRoot.mpr ti
 have h:=f.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.dS0 (C (d.D.y i))))
 rw[bLE] at e
 exact(dvd_sub_right (dvd_iff_isRoot.mpr e)).mp h
lemma et{t A:K[X]}{z:K}(d:Hz g z (P z) (Az z))(c:bh0 d.D t)
  (b:GCD t (d.D.gj 0) A)(k:A.Monic)(T:Finset K)(p:6<=T.card):
  ∃R:K[X],A=R*loc (GA g t)/\R.Monic/\IsCoprime R (loc (GA g t)):=by
 let E:=loc (GA g t)
 have m:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
 have l:E∣A:=by
  rw[<-pow_one E]
  apply umV
  intro i j
  rw[pow_one]
  exact b.2.2 _ (dvd_iff_isRoot.mpr (Finset.mem_filter.mp j).2.2) (cRh d c i j T p).2
 obtain⟨R,hr⟩:=l
 have a:A=R*E:=hr.trans (mul_comm _ _)
 have o:R.Monic:=by
  have e:=(show leadingCoeff A=1 from k)
  rw[a,leadingCoeff_mul,m.leadingCoeff,mul_one] at e
  exact e
 refine⟨R,a,o,(amh R E).mpr ?_⟩
 intro x
 by_contra! h
 have f:VH x A=0:=by rw[a,map_mul,h.1,zero_mul]
 have n:=c.simple x (bdC f b.1) (bdC f b.2.1)
 obtain⟨L,hl⟩:=b.2.1
 apply n
 rw[hl,derivative_mul,map_add,map_mul,map_mul,f,zero_mul,add_zero,a,derivative_mul,
  map_add,map_mul,map_mul,h.1,h.2,zero_mul,mul_zero,zero_add,zero_mul]
lemma izj{z:K}(d:Hz g z (P z) (Az z)){t:K[X]}(c:bh0 d.D t)
  (i:I)(m:g.k i≠0)(h:i∉GA g t)(T:Finset K)(l:6<=T.card):
  IsCoprime (X-C (BinaryIRSProfile.domain i)) t:=by
 apply(irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
 rw[dvd_iff_isRoot]
 intro f
 have j:g.k i≠1:=fun e=>h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,f⟩)
 exact upD.gzq d.D i (by rw[d.orders];omega) _ c.m1 c.m2 c.a c.b
  (upD.witness d i T l) f
