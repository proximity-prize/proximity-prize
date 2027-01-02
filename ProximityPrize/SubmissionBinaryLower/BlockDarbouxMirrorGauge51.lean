import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
set_option Elab.async false
set_option linter.all false
section UnitBlockDarbouxMirror51
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:= high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
section
structure upG (x:L) (B:ℕ) (u:K[X]):Prop where
 un:u≠0
 unit:(u.map ι).eval x=1
 eig:u.derivative=0
 LS:(X-C x)^(8*B+100)∣u.map ι-1
lemma m1n (x:L) (B:ℕ) (V:Finset K) (Q:K-> K[X])
  (g:∀y∈V,((Q y).map ι).eval x≠0):
  ∃u:K[X],upG x B u/\∀y∈V,Q y∣u:=by
 let w:=∏ y∈V,Q y
 let m:=minpoly K x
 have n:(w.map ι).eval x≠0:=by
  change evalRingHom x (mapRingHom ι (∏ y∈V,Q y))≠0
  rw[map_prod,map_prod]
  exact Finset.prod_ne_zero_iff.mpr g
 have z:(m.map ι).eval x=0:=by
  rw[eval_map]
  exact minpoly.aeval K x
 have c:IsCoprime m w:=by
  apply(minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=K) x)).coprime_iff_not_dvd.mpr
  rintro⟨r,h⟩
  exact n (by rw[h,Polynomial.map_mul,eval_mul,z,zero_mul])
 obtain⟨r,s,e⟩:=c.pow_left (m:=8*B+100)
 have a:(X-C x)^(8*B+100)∣((s*w)^2).map ι-1:=by
  have d:(m.map ι)^(8*B+100)∣((s*w)^2).map ι-1:=by
   have f:m^(8*B+100)∣(s*w)^2-1:=⟨-r*(s*w+1),by linear_combination (s*w+1)*e⟩
   simpa only[coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one] using
    map_dvd (mapRingHom ι) f
  exact dvd_trans (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr z) _) d
 have b:(((s*w)^2).map ι).eval x=1:=by
  apply sub_eq_zero.mp
  suffices p:IsRoot (((s*w)^2).map ι-1) x by simpa [IsRoot] using p
  exact dvd_iff_isRoot.mp (dvd_trans (dvd_pow_self _ (by omega)) a)
 refine⟨(s*w)^2,⟨?_,b,?_,a⟩,?_⟩
 .intro l
  simp[l] at b
 .rw[sq,derivative_mul,mul_comm (s*w),CharTwo.add_self_eq_zero]
 .intro j h
  exact dvd_pow (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Q h) s) (by decide)
namespace upG
variable {x:L} {B:ℕ} {u:K[X]} (a:upG x B u)
include a
lemma scale (D:kA):
  resultant (F47 D u) (H47 D u) 5 4=(u.map ι)^20*uho D:=by
 have m:=S47.a2C D u 0
 rw[taylor_zero,taylor_zero] at m
 unfold F47 H47 ujl
 rw[resultant_map_map,m]
 unfold uho f h
 rw[resultant_map_map,map_mul,map_pow]
 rfl
lemma upper (D:kA):
  (F47 D u).natDegree<=5/\(H47 D u).natDegree=4:=by
 constructor
 .apply natDegree_map_le.trans
  unfold S47.sc
  apply(natDegree_C_mul_le _ _).trans
  rw[natDegree_scaleRoots]
  exact D.uj0
 .unfold H47 ujl
  rw[S47.hsc,natDegree_map_eq_of_injective (map_injective ι ι.injective),
   natDegree_scaleRoots,D.uhq]
lemma res (b:adH D):
  resultant (F47 D u) (H47 D u) 5 4≠0 /\
  rootMultiplicity x (resultant (F47 D u) (H47 D u) 5 4)=
   rootMultiplicity x (uho D):=by
 rw[a.scale]
 have n:(u.map ι)^20≠0:=pow_ne_zero _ (by intro e;have j:=a.unit;simp[e] at j)
 have w:=mul_ne_zero n (show uho D≠0 from b.rn)
 have t:¬IsRoot ((u.map ι)^20) x:=by simp[IsRoot,eval_pow,a.unit]
 rw[rootMultiplicity_mul w,rootMultiplicity_eq_zero t,zero_add]
 exact⟨w,rfl⟩
end upG
namespace upG
variable {x:L} {B:ℕ} {u:K[X]} (a:upG x B u)
include a
lemma fk0 {Q P b:K[X]} (e:u=Q*b) (g:alz D P Q=0/\acq D P Q≠0):
  let zz:=(b*P).map ι
  (F47 D u).eval zz=(H47 D u).eval zz*zz.derivative /\
  (H47 D u).eval zz≠0 /\
  rootMultiplicity x ((H47 D u).eval zz)=rootMultiplicity x ((acq D P Q).map ι):=by
 have c:alz D (b*P) u=0:=by rw[e,mul_comm Q,djN,g.1,mul_zero]
 have h:acq D (b*P) u=b^4*acq D P Q:=by rw[e];unfold acq;ring
 have v:liftF D (b*P) u=acq D (b*P) u*(b*P).derivative:=by
  rw[alz,a.eig,mul_zero,add_zero] at c
  apply mul_left_cancel₀ a.un
  rw[show u*(acq D (b*P) u*(b*P).derivative)=(b*P).derivative*u*acq D (b*P) u by ring]
  rw[eq_neg_of_add_eq_zero_left c,CharTwo.neg_eq]
 have d:(b.map ι).eval x≠0:=by
  intro z
  have:=a.unit
  rw[e,Polynomial.map_mul,eval_mul,z,mul_zero] at this
  exact zero_ne_one this
 have k:b.map ι≠0:=by intro z;simp[z] at d
 have l:(acq D P Q).map ι≠0:=by
  intro z
  exact g.2 ((Polynomial.map_injective ι ι.injective) (by rwa [Polynomial.map_zero]))
 have t:=mul_ne_zero (pow_ne_zero 4 k) l
 have z:¬IsRoot ((b.map ι)^4) x:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ d
 dsimp only[F47,H47,ujl]
 have j (p:BiPoly K):(p.map (mapRingHom ι)).eval ((b*P).map ι)=(p.eval (b*P)).map ι:=
  eval_map_apply (f:=mapRingHom ι) (x:=b*P) (p:=p)
 rw[j,j,S47.b7g _ a.un,S47.ao9 _ a.un,v,h,derivative_map,Polynomial.map_mul,Polynomial.map_mul,
  Polynomial.map_pow,rootMultiplicity_mul t,rootMultiplicity_eq_zero z,zero_add]
 exact⟨rfl,t,rfl⟩
end upG
end
section
lemma fuR {a b:L[X]} (w:a∣b-1) (k:ℕ):a∣b^k-1:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[pow_succ,show b^k*b-1=(b^k-1)*b+(b-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ih _) w
namespace upG
variable {x:L} {B:ℕ} {u:K[X]} (e:upG x B u)
include e
lemma close {p:BiPoly K} {d:ℕ} (k:p.natDegree<= d) (c:L):
  afk.alo (tU x c (ujl p u d)-tU x c (p.map (mapRingHom ι))) (8*B+100):=by
 let m:=(X-C x)^(8*B+100)
 have v:C m∣ujl p u d-p.map (mapRingHom ι):=by
  refine(C_dvd_iff_dvd_coeff _ _).mpr ?_
  intro j
  rw[ujl,coeff_sub,coeff_map,coeff_map,uoC _ k,map_mul,_root_.map_pow,
   show ∀ a b:L[X],a*b-a=a*(b-1) by intros;ring]
  exact dvd_mul_of_dvd_right (fuR e.LS _) _
 obtain⟨r,h⟩:=v
 have t:tU x c (C m)=C (X:L[X])^(8*B+100):=by
  rw[aLu]
  simp[m,sub_comp,pow_comp]
 unfold afk.alo
 refine⟨tU x c r,?_⟩
 rw[<-t,<-ukZ,<-h]
 unfold tU
 rw[Polynomial.map_sub,sub_comp]
end upG
lemma b2e {B:ℕ} {p q:BiPoly L} (e:afk.alo (p-q) (8*B+100)):aNq p q:=by
 unfold aNq
 rw[map_pow]
 exact dvd_trans (pow_dvd_pow _ (show 8<=8*B+100 by omega)) e
lemma upG.agX {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) (D:kA) (c:L):
  cQ5 (tU x c (F47 D u)) (tU x c (H47 D u)):=by
 have a (n:ℕ):derivative (u^n)=0:=by simp[derivative_pow,e.eig]
 have v:KN (F47 D u)=0/\(H47 D u).derivative=0/\(F47 D u).derivative=KN (H47 D u):=by
  apply fwv
  .intro j
   rw[F47,ujl,coeff_map,uoC _ D.uj0,coe_mapRingHom,
    derivative_map,derivative_mul,(uwX D j).2.1,a]
   simp
  .intro j
   rw[F47,H47,ujl,ujl,coeff_map,coeff_map,uoC _ D.uj0,
    uoC _ D.uhq.le,coe_mapRingHom,derivative_map,
    derivative_mul,(uwX D j).1,a,mul_zero,add_zero,show 5-(2*j+1)=4-2*j by omega]
  .intro j
   rw[H47,ujl,coeff_map,uoC _ D.uhq.le,(uwX D j).2.2,zero_mul,map_zero]
 have z:tU x c 0=0:=by simp[tU]
 apply fug
 .rw[(uht.a9C _ _ _).1,v.1,z]
 .rw[(uht.a9C _ _ _).2,v.2.1,z]
 .rw[(uht.a9C _ _ _).2,(uht.a9C _ _ _).1,v.2.2]
lemma upG.RG {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) (a:adH D) (y:L):
  afk.auR (F47 D u) (H47 D u) x y:=by
 have p:=e.agX D y
 have k:=e.upper D
 refine⟨k.1,k.2,(e.res a).1,?_,p.hodd,p.fe⟩
 rw[(b2e (e.close D.uj0 0)).res,(b2e (e.close D.uhq.le 0)).res]
 exact a.prim x
end
section
open afk
section
lemma ful (P:K[X]) (x:L) (σ:L≃ₐ[K]L):
  rootMultiplicity (σ x) (P.map ι)=rootMultiplicity x (P.map ι):=by
  let f:=σ.toRingEquiv.toRingHom
  have h:f.comp ι=ι:=RingHom.ext fun z=>σ.commutes z
  have e:=eq_rootMultiplicity_map (p:=P.map ι) (f:=f) σ.injective x
  rw[Polynomial.map_map,h] at e
  exact e.symm
def bjB (B:ℕ) (x:L) (P:K[X]):ℕ:=if P=0 then B else rootMultiplicity x (P.map ι)
def eKw (D:kA) (P Q:K[X]) (k:ℕ):=Q^2*D.f0.coeff k+(Q*D.f1.coeff k*P).derivative
def btH (D:kA) (P Q:K[X]) (B:ℕ) (x:L) (j:ℕ):ℕ:=if j=0 then 0 else
  min (rootMultiplicity x ((acq D P Q).map ι))
  (min (bjB B x (D.f1.coeff 4)+4*j) (min (bjB B x (D.f1.coeff 2)+2*j)
   (min (bjB B x (eKw D P Q 4)+3*j+1) (bjB B x (eKw D P Q 2)+j+1))))
lemma l2G (D:kA) (P Q:K[X]) (B:ℕ) (x:L) (j:ℕ) (σ:L≃ₐ[K]L):
  btH D P Q B (σ x) j=btH D P Q B x j:=by
  simp only[btH,bjB,ful]
lemma hE9 {x:L} (B:ℕ) (A:K[X]):
  aKZ B (taylor x (A.map ι))=bjB B x A:=by
  by_cases n:A=0
  .simp[aKZ,bjB,n]
  have m:A.map ι ≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr n
  have r:taylor x (A.map ι)≠0:=fun v=>m ((taylorEquiv x).injective (by simpa using v))
  rw[aKZ,if_neg r,bjB,if_neg n]
  exact u3Y.u2b m x
lemma fni (B:ℕ) (x:L) (A U:K[X]) (a:(U.map ι).eval x≠0):
  bjB B x (A*U)=bjB B x A:=by
  by_cases n:A=0
  .simp[n]
  have u:U.map ι≠0:=by intro z;simp[z] at a
  have b:U≠0:=by intro z;simp[z] at u
  have k:¬ IsRoot (U.map ι) x:=a
  rw[bjB,if_neg (mul_ne_zero n b),bjB,if_neg n,Polynomial.map_mul,
   rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff ι.injective).mpr n) u),
   rootMultiplicity_eq_zero k,add_zero]
lemma upG.ax {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) (j:ℕ) (l:j<=4):
  aKZ B (taylor x ((H47 D u).coeff j))=bjB B x (D.f1.coeff j):=by
  rw[H47,ujl,coeff_map,uoC _ D.uhq.le,coe_mapRingHom,hE9,
   fni _ _ _ _ (by rw[Polynomial.map_pow,eval_pow,e.unit,one_pow];exact one_ne_zero)]
lemma lui {Q u b:K[X]} (h:u=Q*b) (c:u.derivative=0)
  (P A V:K[X]) (k:ℕ):
  (V*u^(k+1)+(A*u^k*(b*P)).derivative)*Q^2=
   (Q^2*V+(Q*A*P).derivative)*u^(k+1):=by
  have e:(u^k).derivative=0:=by simp[derivative_pow,c]
  have d:Q.derivative*b+Q*b.derivative=0:=by rwa [h,derivative_mul] at c
  rw[pow_succ,derivative_mul,derivative_mul,e,
   derivative_mul,derivative_mul,derivative_mul,show u^k*u=u^k*(Q*b) by rw[<-h]]
  have a:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination u^k*Q*A*P*d-u^k*Q*b*A*P*Q.derivative*a
lemma upG.ax' {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) (j:ℕ) (l:j<=4)
  {P Q b:K[X]} (z:u=Q*b) (a:(Q.map ι).eval x≠0):
  aKZ B (taylor x ((F47 D u).coeff j)+(taylor x ((H47 D u).coeff j)*
    taylor x ((b*P).map ι)).derivative)=bjB B x (eKw D P Q j):=by
  rw[<-taylor_mul,<-taylor_derivative,<-map_add,F47,H47,ujl,ujl,coeff_map,coeff_map,
   uoC _ D.uj0,uoC _ D.uhq.le,coe_mapRingHom,
   <-Polynomial.map_mul,derivative_map,<-Polynomial.map_add,hE9,
   show 5-j=4-j+1 by omega]
  rw[<-fni B x _ (Q^2) (by rwa [Polynomial.map_pow,eval_pow,pow_ne_zero_iff (by decide)]),
   lui z e.eig,fni _ _ _ _ (by rw[Polynomial.map_pow,eval_pow,e.unit,one_pow];exact one_ne_zero)]
  rfl
end
section
lemma hUf {g p:BiPoly L} {x y:L} (e:g=tU x y p) (j:ℕ):
  (g.comp (X+C (C y))).coeff j=taylor x (p.coeff j):=by
  rw[e,tU,comp_assoc,add_comp,C_comp,X_comp,<-add_assoc,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,comp_X,coeff_map]
  simp[taylor_apply,add_comm]
lemma jd8 (g:Nx L) (y:L):
  (g.h.comp (X+C (C y))).coeff 4=g.a /\
  (g.h.comp (X+C (C y))).coeff 2=g.b /\
  (g.f.comp (X+C (C y))).coeff 4=g.u+g.a.derivative*C y /\
  (g.f.comp (X+C (C y))).coeff 2=g.v+g.b.derivative*C y:=by
  let c:BiPoly L:=C (C y)
  have d:(X+c)^2=X^2+c^2:=CharTwo.add_sq X c
  have e:(X+c)^4=X^4+c^4:=add_pow_char_pow X c 2 2
  have j:(X+c)^3=X^3+c*X^2+c^2*X+c^3:=by rw[show 3=2+1 by decide,pow_succ,d];ring
  have k:(X+c)^5=X^5+c*X^4+c^4*X+c^5:=by rw[show 5=4+1 by decide,pow_succ,e];ring
  simp only[Nx.h,Nx.f,add_comp,mul_comp,pow_comp,C_comp,X_comp]
  change (((C g.a*(X+c)^4+C g.b*(X+c)^2+C g.c).coeff 4=g.a)/\_)
  dsimp[c] at d e j k ⊢
  simp only[d,e,j,k,coeff_add,coeff_C_mul,coeff_X_pow,<-C_pow,coeff_C,coeff_X]
  norm_num
  exact⟨add_comm _ _,add_comm _ _⟩
end
section
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
lemma fzT (p:BiPoly L) (x y:L):
  tU x y p=(p.map (Xd x)).comp (C (C y)+X):=by
  have e:compRingHom (C x+X)=Xd x:=by
   ext z<;>simp[Xd,taylor_apply,add_comm]
  rw[tU,e]
lemma upG.high {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) {P Q b:K[X]}
  (d:u=Q*b) (g:(Q.map ι).eval x≠0):
  high (8*B+100) (move x (awl K L (φ P/φ Q))-ψ (taylor x ((b*P).map ι))):=by
  let T:=taylor x (Q.map ι)
  have a:T.eval 0≠0:=by rwa [show T=_ from rfl,taylor_eval,zero_add]
  have f:ψ T≠0:=fun v=>a (by rw[(IsFractionRing.injective L[X] _)
   (show ψ T=ψ 0 from v.trans (map_zero _).symm),eval_zero])
  have v:(X:L[X])^(8*B+100)∣taylor x (P.map ι)-T*taylor x ((b*P).map ι):=by
   have c:(X-C x)^(8*B+100)∣P.map ι -Q.map ι*((b*P).map ι):=by
     have p:P.map ι -Q.map ι*((b*P).map ι)= -(u.map ι-1)*P.map ι:=by
      rw[d,Polynomial.map_mul,Polynomial.map_mul];ring
     exact p ▸ dvd_mul_of_dvd_left (dvd_neg.mpr e.LS) _
   simpa only[T,taylor_mul,map_sub] using (uqU x _ _).mpr c
  obtain⟨r,v⟩:=v
  refine⟨r,T,a,?_⟩
  rw[map_div₀,unS,unS,map_div₀,aWU,aWU,<-v,map_sub,map_mul,mul_sub]
  exact congrArg (· - ψ T*ψ (taylor x ((b*P).map ι))) (mul_div_cancel₀ _ f)
end
section
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
lemma upG.mass {x y:L} {B:ℕ} {u:K[X]} (e:upG x B u)
  {P Q b:K[X]} (z:u=Q*b) (l:(Q.map ι).eval x≠0)
  (g:Nx L) (o:g.f=tU x y (F47 D u)) (p:g.h=tU x y (H47 D u))
  (s:g.IS B) (sp:s.P=taylor x ((b*P).map ι)-C y)
  (q:s.r=rootMultiplicity x ((acq D P Q).map ι)) (j:ℕ):
  s.M j=btH D P Q B x j:=by
  obtain⟨a,c,w,v⟩:=jd8 g y
  rw[hUf p] at a c
  rw[hUf o] at w v
  have n:=e.ax' (D:=D) (P:=P) 4 (by decide) z l
  have m:=e.ax' (D:=D) (P:=P) 2 (by decide) z l
  have k (r:L[X]):(r*C y).derivative=r.derivative*C y:=by rw[derivative_mul,derivative_C,mul_zero,add_zero]
  have A:g.E s.P=taylor x ((F47 D u).coeff 4)+(taylor x ((H47 D u).coeff 4)*taylor x ((b*P).map ι)).derivative:=by
   rw[Nx.E,sp,w,a,mul_sub,derivative_sub,k,
    sub_eq_add_neg,CharTwo.neg_eq,add_assoc,add_comm _ (g.a.derivative*C y)]
  have t:g.D s.P=taylor x ((F47 D u).coeff 2)+(taylor x ((H47 D u).coeff 2)*taylor x ((b*P).map ι)).derivative:=by
   rw[Nx.D,sp,v,c,mul_sub,derivative_sub,k,
    sub_eq_add_neg,CharTwo.neg_eq,add_assoc,add_comm _ (g.b.derivative*C y)]
  rw[Nx.IS.M,btH,q,Nx.IS.e,Nx.IS.d,A,t,n,m,
   Nx.IS.a,Nx.IS.b,<-a,<-c,e.ax (D:=D) 4 (by decide),e.ax (D:=D) 2 (by decide)]
lemma hG3 (q:adH D) (x y:L) (V:Finset K) (P Q:K-> K[X]) (B:ℕ)
  (l:∀t∈V,((Q t).map ι).eval x≠0)
  (c:∀t∈V,alz D (P t) (Q t)=0/\acq D (P t) (Q t)≠0)
  (cap:∀t∈V,rootMultiplicity x ((acq D (P t) (Q t)).map ι)<= B):
  ∃g:Nx L,g.a≠0/\g.asD/\resultant g.f g.h 5 4≠0 /\
   rootMultiplicity 0 (resultant g.f g.h 5 4)=rootMultiplicity x (uho D) /\
   alo (g.f-tU x y (f D)) (8*B+100)/\alo (g.h-tU x y (h D)) (8*B+100) /\
   ∀t∈V,∃s:g.IS B,
    s.r=rootMultiplicity x ((acq D (P t) (Q t)).map ι) /\
    high (8*B+100) (move x (awl K L (φ (P t)/φ (Q t)))-ψ (C y+s.P)) /\
    (s.P.eval 0=0↔((P t).map ι).eval x=y*((Q t).map ι).eval x) /\
    (∀j:ℕ,s.M j=btH D (P t) (Q t) B x j):=by
  obtain⟨u,e,d⟩:=m1n x B V Q l
  obtain⟨g,m,n,w,E,H,A⟩:=(e.RG q y).choose
  refine⟨g,w,E,H,A.trans (e.res q).2,by rw[m];exact e.close D.uj0 _,
   by rw[n];exact e.close D.uhq.le _,?_⟩
  intro t k
  obtain⟨b,z⟩:=d t k
  obtain⟨o,G,r⟩:=e.fk0 z (c t k)
  obtain⟨s,p,v⟩:=auR.dyW g m n (B:=B) _ G o (r.le.trans (cap t k))
  refine⟨s,v.trans r,?_,?_,e.mass z (l t k) g m n s p (v.trans r)⟩
  .rw[p,add_sub_cancel]
   exact e.high z (l t k)
  .rw[p,eval_sub,eval_C,taylor_eval,zero_add,sub_eq_zero,Polynomial.map_mul,eval_mul]
   rw[<-mul_right_inj' (l t k),<-mul_assoc,<-eval_mul,<-Polynomial.map_mul,<-z,e.unit,one_mul,mul_comm _ y]
end
section
lemma fww (c:adH D) (S:pX D) (i:I)
  (u:S.arQ i) (g:Nx L) (p:aNq g.f (sf D i)) (s:aNq g.h (sh D i))
  (a:g.Core 4) (t:g.a.eval 0 ≠0):
  ∃z:L,Oi (g.f+C (C z)*g.h) 5:=by
  have e:auR (f D) (h D) (x i) (y D i):=⟨c.fc,c.hc,c.rn,c.prim _,c.hodd i,c.fe i⟩
  obtain⟨q,l,o,_,_,_,_⟩:=e.choose
  have j:aNq g.f q.f:=by rw[l];exact p
  have d:aNq g.h q.h:=by rw[o];exact s
  have k:q.Core 4:=⟨(j.ord (by decide:4<=8)).mp a.pf,(d.ord (by decide:4<=8)).mp a.ph,
   by rw[<-j.ord (by decide:4+1<=8),<-d.ord (by decide:4+1<=8)];exact a.ex,a.top⟩
  have b:q.a.eval 0 ≠0:=by
   have m (r:Nx L):(residue r.h).coeff 4=r.a.eval 0:=by
     rw[residue,coeff_map]
     simp[Nx.h,coeff_add,coeff_C_mul_X_pow,coeff_C]
   rwa [<-m,<-d.res,m]
  obtain⟨z,e⟩:=DF.acG.acd.afC.l46 S i u q l o k b
  have n:aNq (g.f+C (C z)*g.h) (q.f+C (C z)*q.h):=by
   unfold aNq
   rw[add_sub_add_comm,<-mul_sub]
   exact dvd_add j (dvd_mul_of_dvd_right d _)
  exact⟨z,(n.ord (by decide:5<=8)).mpr e⟩
end
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:= high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
namespace ug1
section
def At (D:kA) (W T:ℕ):Prop:=
 (T+W)%2=0 /\
 (∀j,(h D).coeff (2*j)≠0->((h D).coeff (2*j)).natDegree+2*j*W<= T) /\
 (∀j,(f D).coeff (2*j)≠0->((f D).coeff (2*j)).natDegree+2*j*W+2<= T+W)
lemma native (D:kA) (j:ℕ):
  (f D).coeff (2*j+1)=((h D).coeff (2*j)).derivative /\
  ((f D).coeff (2*j)).derivative=0/\(h D).coeff (2*j+1)=0:=by
  simp only[TK.h,TK.f,coeff_map,coe_mapRingHom,derivative_map,(uwX D j).1,
   (uwX D j).2.1,(uwX D j).2.2,Polynomial.map_zero,and_self]
variable {W T:ℕ}
lemma At.aKA (s:At D W T):
  amw W T (h D)/\amw W (T+W-1) (f D):=by
  constructor
  .intro j c
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   .rw[<-two_mul] at e
    subst j
    exact s.2.1 k c
   .rw[e,(native D k).2.2] at c
    contradiction
  intro j b
  rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
  .rw[<-two_mul] at e
   subst j
   have:=s.2.2 k b
   omega
  rw[e,(native D k).1] at b ⊢
  have n:((h D).coeff (2*k)).natDegree≠0:=fun v=>b (derivative_of_natDegree_zero v)
  have:=natDegree_derivative_lt n
  have a:=(s.2.1 k (fun v=>n (by rw[v,natDegree_zero])))
  rw[add_mul,one_mul]
  omega
lemma At.large (s:At D W T) (a:adH D):4*W<= T:=by
  have b:(h D).coeff 4≠0:=by
   rw[<-a.hc]
   exact leadingCoeff_ne_zero.mpr (fun z=>by have:=a.hc;rw[z,natDegree_zero] at this;omega)
  exact(Nat.le_add_left _ _).trans (s.2.1 2 b)
lemma At.floor (s:At D W T) (m:adH D) (hw:1048575<= W):H D<= T:=by
  obtain⟨a,b⟩:=s.aKA
  have p:5242875<= D.W_F+1:=D.hWF_lo
  have q:H D+1048574=D.W_F:=by unfold H;omega
  by_contra! r
  have c:amw 1048575 (D.W_F-1048575) D.f1:=by
   intro j l
   have k:=a j (by rw[h,coeff_map,coe_mapRingHom];exact map_ne_zero l)
   rw[h,coeff_map,coe_mapRingHom,natDegree_map] at k
   have:=Nat.mul_le_mul_left j hw
   omega
  have d:amw 1048575 (D.W_F-1048576) D.f0.divX:=by
   intro j l
   rw[coeff_divX] at l ⊢
   have k:=b (j+1) (by rw[f,coeff_map,coe_mapRingHom];exact map_ne_zero l)
   rw[f,coeff_map,coe_mapRingHom,natDegree_map,add_mul,one_mul] at k
   have:=Nat.mul_le_mul_left j hw
   omega
  rcases m.inf with t|t
  .obtain ⟨j,n,g⟩:=cLV _ _ m.fw t
   have o:=n
   rw[f,coeff_map,coe_mapRingHom,natDegree_map] at g
   rw[f,coeff_map,coe_mapRingHom] at o
   cases j with
   | zero=>
    have:=ftJ D d c
    omega
   | succ j=>
    have h:=d j (by rw[coeff_divX];exact fun e=>o (by rw[e,Polynomial.map_zero]))
    rw[coeff_divX] at h
    rw[Nat.succ_mul] at g
    omega
  .obtain ⟨j,n,g⟩:=cLV _ _ m.hw t
   have k:=a j n
   have:=Nat.mul_le_mul_left j hw
   omega
lemma upper (a:adH D) (ix:ℕ):
  ∃ T:ℕ,At D (1048575+ix) T/\T<= H D+4*ix+2:=by
  let T:=H D+4*ix+1+(H D+4*ix+1+(1048575+ix))%2
  have q:H D+4*ix+1<= T/\T<= H D+4*ix+2:=by unfold T;omega
  refine⟨T,⟨by unfold T;omega,?_,?_⟩,q.2⟩
  .intro j n
   have d:=le_natDegree_of_ne_zero n
   have:=a.hc
   have m:=Nat.mul_le_mul_right ix (show 2*j<=4 by omega)
   have:=a.hw _ n
   rw[Nat.mul_add (2*j) 1048575 ix]
   rw[<-add_assoc]
   exact(Nat.add_le_add this m).trans ((Nat.le_succ _).trans q.1)
  intro j n
  have d:=le_natDegree_of_ne_zero n
  have:=a.fc
  have m:=Nat.mul_le_mul_right ix (show 2*j<=4 by omega)
  have:=a.fw _ n
  rw[Nat.mul_add (2*j) 1048575 ix]
  unfold H at *
  omega
end
section
variable {W T:ℕ}
lemma f8s (n W:ℕ) (s:(n+W)%2=0):(n:L)=(W:L):=by
  obtain⟨j,e⟩:=Nat.even_iff.mpr s
  have u:=congrArg (fun a:ℕ=>(a:L)) e
  simp only[Nat.cast_add,CharTwo.add_self_eq_zero] at u
  exact(eq_neg_of_add_eq_zero_left u).trans (CharTwo.neg_eq _)
lemma flip (a:L[X]) (n W:ℕ) (s:(n+W)%2=0) (k:a.natDegree<= n):
  X*(reflect n a).derivative=reflect (n-1) a.derivative+C (W:L)*reflect n a:=by
  by_cases c:n=0
  .have b:a.natDegree=0:=by omega
   have e:reflect n a=a:=by
    rw[c,eq_C_of_natDegree_eq_zero b]
    simp
   rw[<- f8s n W s,e,derivative_of_natDegree_zero b,c]
   simp
  rw[hIu a n (by omega) k,f8s n W s]
  linear_combination -(reflect n a)*CharTwo.add_self_eq_zero (C (W:L))
lemma bv9 (a:L[X]) (n:ℕ) (k:a.natDegree<= n):
  X*reflect n a=reflect (n+1) a:=by
  have z:=reflect_mul a (1:L[X]) k (show (1:L[X]).natDegree<=1 by simp)
  rw[mul_one,reflect_one,pow_one,mul_comm (reflect n a)] at z
  exact z.symm
def top (D:kA) (W T j:ℕ):=
  reflect (T-2*j*W) ((h D).coeff (2*j))
def bot (D:kA) (W T j:ℕ):=
  reflect (T+W-2*j*W-2) ((f D).coeff (2*j))
def a1H (D:kA) (W T:ℕ):Nx L:=
  ⟨top D W T 2,top D W T 1,top D W T 0,bot D W T 2,bot D W T 1,bot D W T 0⟩
lemma iZb (s:At D W T) (j:ℕ):
  X*(top D W T j).derivative=reflect (T+W-1-(2*j+1)*W) ((f D).coeff (2*j+1))+
   C (W:L)*top D W T j:=by
  rw[(native D j).1,top]
  by_cases n:(h D).coeff (2*j)=0
  .simp[n]
  have b:=s.2.1 j n
  have e:=s.1
  rw[add_mul,one_mul,show T+W-1-(2*j*W+W)=T-2*j*W-1 by omega]
  apply flip
  .rw[mul_assoc] at b ⊢
   omega
  omega
lemma iU1 (s:At D W T) (j:ℕ):
  X*bot D W T j=reflect (T+W-1-2*j*W) ((f D).coeff (2*j)):=by
  unfold bot
  by_cases n:(f D).coeff (2*j)=0
  .simp[n]
  have b:=s.2.2 j n
  rw[bv9 _ _ (by omega),show T+W-2*j*W-2+1=T+W-1-2*j*W by omega]
end
section
lemma dNZ (a:L[X]) (n:ℕ) (k:a.natDegree<= n) (b:a≠0)
  (e:(reflect n a).eval 0=0) (f:(reflect n a).derivative.eval 0=0):
  a.natDegree+2<= n:=by
  have q:a.coeff a.natDegree≠0:=leadingCoeff_ne_zero.mpr b
  by_contra! p
  rcases eq_or_lt_of_le k with r|r
  .apply q
   have u:(reflect n a).coeff 0=0:=by simpa only[coeff_zero_eq_eval_zero] using e
   rw[coeff_reflect,revAt_le (Nat.zero_le n),Nat.sub_zero,<-r] at u
   exact u
  apply q
  have u:((reflect n a).derivative).coeff 0=0:=by simpa only[coeff_zero_eq_eval_zero] using f
  rw[coeff_derivative,Nat.zero_add,Nat.cast_zero,zero_add,mul_one,coeff_reflect,
   revAt_le (by omega:1<= n),show n-1=a.natDegree by omega] at u
  exact u
lemma iOM (a:L[X]) (n:ℕ) (k:a.natDegree<= n) (e:n%2=0) (d:a.derivative=0):
  (reflect n a).derivative=0:=by
  have r:=flip a n 0 (by omega) k
  rw[d,reflect_zero,Nat.cast_zero,map_zero,zero_mul,add_zero] at r
  exact(mul_eq_zero.mp r).resolve_left X_ne_zero
end
section
variable {W T:ℕ}
lemma dC1 (a:adH D) (j:ℕ):
  ((a1H D W T).h).coeff (2*j)=top D W T j:=by
  by_cases b:j<=2
  .interval_cases j<;>simp[a1H,Nx.h,coeff_C]
  .have k:(h D).natDegree<2*j:=by have:=a.hc;omega
   simp[Nx.h,coeff_C,top,coeff_eq_zero_of_natDegree_lt k,
    show j≠0 by omega,show j≠1 by omega,show 2*j≠4 by omega]
lemma dzy (D:kA) (j:ℕ):
  ((a1H D W T).h).coeff (2*j+1)=0:=by
  simp[Nx.h,coeff_C,show 2*j≠3 by omega,show 2*j≠1 by omega]
lemma cdx (a:adH D) (j:ℕ):
  ((a1H D W T).f).coeff (2*j)=bot D W T j /\
  ((a1H D W T).f).coeff (2*j+1)=(top D W T j).derivative:=by
  by_cases b:j<=2
  .interval_cases j<;>simp[a1H,Nx.f,coeff_C]
  .have k:(h D).natDegree<2*j:=by have:=a.hc;omega
   have r:(f D).natDegree<2*j:=by have:=a.fc;omega
   rw[top,bot,coeff_eq_zero_of_natDegree_lt r,coeff_eq_zero_of_natDegree_lt k,
    reflect_zero,reflect_zero,map_zero]
   simp[Nx.f,coeff_C,coeff_X,show 1≠2*j by omega,show j≠0 by omega,show j≠1 by omega,
    show 2*j≠0 by omega,show 2*j≠1 by omega,show 2*j≠3 by omega,
    show 2*j≠4 by omega,show 2*j≠5 by omega]
end
section
variable {W T:ℕ}
lemma dzT (a:adH D) (W T:ℕ):
  (a1H D W T).h=aya W T (h D):=by
  apply Polynomial.ext
  intro i
  rw[usI]
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  .rw[<-two_mul] at e
   rw[e,dC1 a,top]
  rw[e,dzy,(native D j).2.2,reflect_zero]
lemma esr (a:adH D) (s:At D W T):
  C X*(a1H D W T).f=aya W (T+W-1) (f D)+C (C (W:L))*X*(a1H D W T).h:=by
  apply Polynomial.ext
  intro i
  rw[coeff_C_mul,coeff_add,usI,mul_assoc,coeff_C_mul]
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  .rw[<-two_mul] at e
   rw[e,(cdx a j).1,iU1 s]
   have z:(X*(a1H D W T).h).coeff (2*j)=0:=by
    cases j with
    | zero=>simp
    | succ j=>rw[show 2*(j+1)=2*j+1+1 by omega,coeff_X_mul,dzy]
   rw[z,mul_zero,add_zero]
  rw[e,(cdx a j).2,coeff_X_mul,dC1 a,iZb s]
lemma fTq (b:adH D) (W T:ℕ):(a1H D W T).a≠0:=by
  change top D W T 2≠0
  rw[top,Ne,reflect_eq_zero_iff,show 2*2=4 by decide,<-b.hc]
  exact leadingCoeff_ne_zero.mpr (fun z=>by have:=b.hc;rw[z,natDegree_zero] at this;omega)
end
section
variable {W T:ℕ}
lemma fy6 (d:adH D) (s:At D W T)
  (w:1048575<= W) (z:¬(a1H D W T).asD):At D W (T-2):=by
  have h:=s.large d
  have t:=s.1
  have q:=not_or.mp z
  have c (p:BiPoly L) (e:residue p=0) (j:ℕ):(p.coeff j).eval 0=0:=by
   simpa only[residue,coeff_map,coe_evalRingHom,coeff_zero] using congrArg (fun r:L[X]=>r.coeff j) e
  refine⟨by omega,?_,?_⟩
  .intro j n
   have a:=c _ (not_not.mp q.2) (2*j)
   have b:=c _ (not_not.mp q.1) (2*j+1)
   rw[dC1 d] at a
   rw[(cdx d j).2] at b
   have k:=s.2.1 j n
   have:=dNZ _ (T-2*j*W) (by omega) n a b
   omega
  intro j n
  have a:=c _ (not_not.mp q.1) (2*j)
  rw[(cdx d j).1] at a
  have k:=s.2.2 j n
  have b:=iOM _ (T+W-2*j*W-2) (by omega) (by rw[mul_assoc] at k ⊢;omega) (native D j).2.1
  have u:=dNZ _ (T+W-2*j*W-2) (by omega) n a (by rw[b,eval_zero])
  omega
lemma least (a:adH D) (ix:ℕ):
  let W:=1048575+ix
  ∃T:ℕ,At D W T/\T<= H D+4*ix+2/\(a1H D W T).asD:=by
  intro W
  obtain⟨m,e,k⟩:=upper a ix
  have c:∃T,At D W T:=⟨m,e⟩
  have u:=Nat.find_spec c
  refine⟨_,u,(Nat.find_min' c e).trans k,?_⟩
  by_contra x
  have q:=Nat.find_min' c (fy6 a u (by unfold W;omega) x)
  have b:=u.large a
  unfold W at b
  omega
end
section
variable {W T:ℕ}
lemma fOk (a:adH D) (s:At D W T)
  (w:1048575<= W):
  let v:=a1H D W T
  resultant v.f v.h 5 4≠0/\rootMultiplicity 0 (resultant v.f v.h 5 4)+
   (uho D).natDegree+16*W+8 <=9*T:=by
  intro v
  let d:=9*T-16*W-4
  have b:=s.large a
  have y:(T+W-1)*4+T*5=d+W*(5*4):=by unfold d;omega
  obtain⟨hc,fc⟩:=s.aKA
  have c:(uho D).natDegree<= d:=by
   have k:=ukp.urX W (T+W-1) T 5 4 (f D) (h D)
    ((u3J _ _ _).mp fc) ((u3J _ _ _).mp hc) a.fc a.hc.le
   unfold uho
   unfold d
   omega
  have j:X^4*resultant v.f v.h 5 4=reflect d (uho D):=by
   have g:=efO (f D) (h D) W (T+W-1) T 5 4 d fc hc c y
   have l:(a1H D W T).h.natDegree<=4:=by
    rw[dzT a]
    exact(uuZ _ _ _).trans a.hc.le
   have e:(C (C (W:L))*X).natDegree+4<=5:=by
    have t:=natDegree_mul_le (p:=C (C (W:L))) (q:=X)
    rw[natDegree_C,natDegree_X] at t
    omega
   rw[<-resultant_C_mul_left,esr a s,mul_comm (C (C _)*X),resultant_add_mul_left _ _ _ _ _ e l,
    dzT a]
   exact g
  have n:X^4*resultant v.f v.h 5 4≠0:=by
   rw[j,Ne,reflect_eq_zero_iff]
   exact a.rn
  have t:=rootMultiplicity_mul (x:=0) n
  have p:rootMultiplicity 0 ((X:L[X])^4)=4:=by
   simpa only[reflect_one,natDegree_one,Nat.sub_zero] using
    uuo 1 4 (one_ne_zero:(1:L[X])≠0) (by simp)
  rw[j,uuo _ _ a.rn c,p] at t
  unfold d uho at *
  exact⟨right_ne_zero_of_mul n,by omega⟩
end
end ug1
namespace ug1
end ug1
open ug1
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end
end UnitBlockDarbouxMirror51
section UnitBlockDarbouxMirrorGauge51
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:= high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
section
abbrev u9q:=aSY L (ℕ×L[X]) (L×L)
def aXs (D:kA) (P Q:K[X]) (v:L):=
 decide (∃i:I,x i=v/\P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i))
def r51 (D:kA) (P Q:K[X]) (v:L):=ME.ord v (acq D P Q)
def usW (D:kA) (P Q:K[X]) (B:ℕ) (v:L):=
 bHV (aXs D P Q v) (btH D P Q B v) (r51 D P Q v) B
def utK (D:kA) (P Q:K[X]) (B:ℕ) (v:L) (a:Bool):=
 Gy.Od.SV.a9t a (aXs D P Q v) (r51 D P Q v) (usW D P Q B v)
def bQn (S:pX D) (i:I):ℕ:=
 (if D.k i=0 then 1252 else if D.k i=1 then 1316 else
  if D.k i=3 then 2577 else if i∈off S then 1857 else 1755)+
  (if 2<=D.k i/\Oi (sh D i) 4 then 30 else 0)
def u1j (S:pX D) (v:L):ℕ:=
 if e:∃i:I,x i=v then bQn S e.choose else 0
lemma hED (S:pX D) (i:I):u1j S (x i)=bQn S i:=by
 unfold u1j
 split
 .next e=>exact congrArg (bQn S) (aer (Exists.choose_spec e))
 .next h=>exact(h ⟨i,rfl⟩).elim
lemma fTe (D:kA) (P Q:K[X]) (i:I):
  aXs D P Q (x i)=decide (P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)):=by
 unfold aXs
 rw[decide_eq_decide]
 exact⟨fun⟨j,h,e⟩=>by rwa [<-aer h],fun e=>⟨i,rfl,e⟩⟩
lemma iWu (D:kA) (P Q:K[X]) {v:L} (a:¬∃i:I,x i=v):
  aXs D P Q v=false:=by
 unfold aXs
 simp only[decide_eq_false_iff_not]
 exact fun⟨i,h,_⟩=>a ⟨i,h⟩
lemma fN8 (D:kA) (P Q:K[X]) (v:L) (σ:L≃ₐ[K]L):
  aXs D P Q (σ v)=aXs D P Q v:=by
  have e (i:I):x i=σ v ↔x i=v:=by
   have z:σ (x i)=x i:=σ.commutes _
   exact(show x i=σ v↔σ (x i)=σ v by rw[z]).trans σ.injective.eq_iff
  unfold aXs
  rw[decide_eq_decide]
  exact⟨fun⟨i,h,k⟩=>⟨i,(e i).mp h,k⟩,fun⟨i,h,k⟩=>⟨i,(e i).mpr h,k⟩⟩
end
section
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
abbrev f4B (b:Om (FractionRing L[X])):=
 ∀{g:Nx L} {cap:ℕ} {h f:BiPoly L} (a:asa g cap h f) (FU:Bool) (n:ℕ)
 (off:Bool) (S:Finset (g.IS cap)),asa.inputs g FU n off-> aw7.contract a FU n off b S
lemma iGB (D:kA) (v:L):
  Plane51 ((h D).map (Xd v)) ((f D).map (Xd v)):=by
  have a:=u2T D
  refine fQM v ⟨?_,?_,?_⟩
  .rw[h,derivative_map,a.hy,Polynomial.map_zero]
  .rw[f,<-b4o,a.fx,Polynomial.map_zero]
  .rw[f,h,derivative_map,a.fy,b4o]
include N NL in
lemma iGz (D:kA) (v:L) (u:FractionRing K[X])
  (e:eval₂RingHom φ u D.f0=eval₂RingHom φ u D.f1*d.d1 u):
  let z:=move v (awl K L u)
  V(z) ((f D).map (Xd v))=V(z) ((h D).map (Xd v))*dL.d1 z:=by
  intro z
  have e:=congrArg (move v) (congrArg (awl K L) e)
  rw[map_mul,urU,urU,(cK7 N NL u).1,map_mul,aSW,aSW,
   (u4s NL v _).1] at e
  exact e
end
section
lemma fUp {p q:BiPoly L} (h:Oi q 5) (m:Oi (aim p q) 7):
  Oi p 5:=by
  intro i j k
  have e:=m (i+1) j (by omega)
  rw[aim,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at e
  cases j with
  | zero=> simpa using e
  | succ j=>
   rwa [coeff_X_mul,h (i+1) j (by omega),add_zero] at e
lemma fTx (r:adH D) (S:pX D) (i:I) (k:D.k i<=3)
  (g:Nx L) (l:aNq g.f (sf D i)) (j:aNq g.h (sh D i)):
  ∃n:ℕ,g.Core n/\(n=3-> Oi (aim g.f g.h) 5) /\
   (n=4 -> decide (i∈off S)=false-> g.a.eval 0≠0->∃z:L,Oi (g.f+C (C z)*g.h) 5) /\
   biq true n (decide (i∈off S))<=bQn S i/\(2<= D.k i->3<= n):=by
  by_cases B:D.k i<=1
  .obtain ⟨m,t,a,b,e⟩:=r.low i B
   have G:m<=2:=by omega
   refine⟨m,⟨(l.ord (by omega)).mpr a,(j.ord (by omega)).mpr b,?_,by omega⟩,
    by intro q;omega,by intro q;omega,?_,by omega⟩
   .rw[l.ord (by omega:m+1<=8),j.ord (by omega:m+1<=8)];exact e
   .simp only[biq,bQn,ite_true];split_ifs<;>omega
  by_cases two:D.k i=2
  .obtain ⟨_,a,b,c,w⟩:=r.two i two
   have A:Oi g.h 3:=(j.ord (by decide:3<=8)).mpr b
   have x:Oi g.f 3:=(l.ord (by decide:3<=8)).mpr a
   by_cases d:Oi g.f 4/\Oi g.h 4
   .refine ⟨4,⟨d.1,d.2,?_,by decide⟩,by simp,?_,?_,by intro;decide⟩
    .rw[l.ord (by decide:4+1<=8),j.ord (by decide:4+1<=8)];exact w
    .intro _ p
     have u:S.arQ i:=by
      by_contra v
      have o:i∈off S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two.ge,
       fun h=>v (Finset.mem_filter.mp h).2⟩
      simp[o] at p
     exact fww r S i u g l j ⟨d.1,d.2,by
      rw[l.ord (by decide:4+1<=8),j.ord (by decide:4+1<=8)];exact w,by decide⟩
    .have E:Oi (sh D i) 4:=(j.ord (by decide:4<=8)).mp d.2
     by_cases s:i∈off S<;>simp[biq,bQn,two,s,E]
   refine⟨3,⟨x,A,?_,by decide⟩,fun _=>((l.aWx j).ord (by decide:5<=8)).mpr c,
    by simp,?_,by intro;decide⟩
   .exact not_and_or.mp d
   .by_cases s:i∈off S<;>simp[biq,bQn,two,s]<;>split_ifs<;>omega
  have three:D.k i=3:=by omega
  obtain⟨a,b,c⟩:=r.three i three
  refine⟨5,⟨(l.ord (by decide:5<=8)).mpr (fUp a c),
   (j.ord (by decide:5<=8)).mpr a,Or.inr (fun q=>b ((j.ord (by decide:6<=8)).mp q)),by decide⟩,
   by simp,by simp,by simp[biq,bQn,three],by intro;decide⟩
lemma target (D:kA) (v:L):
  ∃(FU:Bool) (z:L),(∀ P Q:K[X],aXs D P Q v=(FU && decide ((P.map ι).eval v=z*(Q.map ι).eval v))) /\
  ∀(S:pX D) (o:adH D) (k:∀i,D.k i<=3) (g:Nx L),
   g.a≠0-> g.asD-> resultant g.f g.h 5 4≠0-> aNq g.f (tU v z (f D))-> aNq g.h (tU v z (h D))->
   ∃(n:ℕ) (u:Bool),asa.inputs g FU n u/\biq FU n u<= u1j S v /\
    (∀i:I,x i=v->2<= D.k i-> g.Core n/\3<= n/\(4<=n->Oi (sh D i) 4)):=by
  by_cases e:∃i:I,x i=v
  .obtain ⟨i,rfl⟩:=e
   refine⟨true,y D i,?_,?_⟩
   .intro P Q
    rw[fTe,Bool.true_and,decide_eq_decide]
    unfold TK.y TK.x
    rw[eval_map_apply,eval_map_apply,<-map_mul]
    exact ι.injective.eq_iff.symm
   .intro S o k g l p q A r
    obtain⟨n,a,c,d,t,b⟩:=fTx o S i (k i) g A r
    refine⟨n,decide (i∈off S),⟨l,p,q,fun _=>⟨a,c,d⟩⟩,by rwa [hED],?_⟩
    intro j w
    rw[aer w]
    intro u
    refine⟨a,b u,?_⟩
    intro m
    apply((r.ord (by decide:4<=8))).mp
    exact fun e j s=>a.ph e j (by omega)
  .refine ⟨false,0,fun P Q=>by simp only[iWu D P Q e,Bool.false_and],?_⟩
   intro S o k g l p q _ _
   exact⟨0,false,⟨l,p,q,by simp⟩,by simp[biq],fun i B=>(e ⟨i,B⟩).elim⟩
end
section
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
def eeA (D:kA) (P Q:K[X]) (B:ℕ) (v:L):=
  let r:=r51 D P Q v
  let t:=usW D P Q B v
  3*r<=2*t/\t<=2*r/\(∀i:I,x i=v->2<= D.k i-> aXs D P Q v=true->3<= r/\(¬Oi (sh D i) 4->3*r+1<=2*t))
def hUy (D:kA) (P Q:K[X]) (B:ℕ) (v:L) (a:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L)
  (b:Om (FractionRing L[X])):=
 eeA D P Q B v/\∀plan:Bool,0< utK D P Q B v plan-> (a plan).cKK
    ((h D).map (Xd v)) ((f D).map (Xd v)) b
    (move v (awl K L (φ P/φ Q))) (utK D P Q B v plan) (usW D P Q B v)
variable {v:L} {B:ℕ} {FU:Bool} {z:L} {g:Nx L}
lemma i87 {P Q:K[X]}
  (a:aXs D P Q v=(FU && decide ((P.map ι).eval v=z*(Q.map ι).eval v)))
  (s:g.IS B) (h:s.P.eval 0=0↔(P.map ι).eval v=z*(Q.map ι).eval v):
  aXs D P Q v=aj1 FU s.P:=by
 rw[a,aj1,<-h]
lemma esS (s:g.IS B) (h:s.M 1=3):
  3*s.r+1<=2*bHV true s.M s.r B:=by
 let j:=uuM true s.M s.r B
 have q:=bhM.done s true
 change 0<j/\j<=B+1/\s.M j=s.r/\_ at q
 change 3*s.r+1<=2*bdd true (s.M 1) j s.r
 rw[h]
 have a:j=1->s.r=3:=by intro e;rw[<-q.2.2.1,e,h]
 have k:j=2->s.r<=6:=by
  intro e
  have x:=s.step 1
  have y:=s.bpp 1 (by decide)
  have r:=s.step 0
  rw[s.zero] at r
  change s.m 1<=s.m 0 at y
  change 0+s.m 0=s.M 1 at r
  change s.M 1+s.m 1=s.M 2 at x
  rw[<-q.2.2.1,e]
  omega
 have f:=s.leR 1
 by_cases d:j<=2
 ·by_cases c:j=1
  ·rw[c,a c];decide +kernel
  have b:s.r<=6:=by omega
  have l:3<=s.r:=by omega
  have n:=q.1
  generalize s.r=r at b l ⊢
  interval_cases j<;>interval_cases r<;>first|omega|decide +kernel
 simp only[bdd,bdX,aFk,bCd,aGF,decide_true,decide_false,Bool.false_and,Bool.true_and,Bool.or_true]
 split_ifs<;>omega
include N NL in
lemma jW6 (P Q:K[X]) (s:g.IS B) (C:g.asD) (h:aXs D P Q v=aj1 FU s.P)
  (r:s.r=r51 D P Q v) (M:∀j,s.M j=btH D P Q B v j)
  {n:ℕ} (t:∀i:I,x i=v->2<= D.k i-> g.Core n/\3<= n/\(4<=n->Oi (sh D i) 4))
  (l:asa g B ((TK.h D).map (Xd v)) ((f D).map (Xd v)))
  (y:high (8*B+100) (move v (awl K L (φ P/φ Q))-ψ (l.DJ s)))
  (e:eval₂RingHom φ (φ P/φ Q) D.f0=eval₂RingHom φ (φ P/φ Q) D.f1*d.d1 (φ P/φ Q))
  {a:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L} {T:Finset (g.IS B)} (E:s∈T)
  (O:aw7.cYS a FU l dL T):
  hUy D P Q B v a dL:=by
  have w:usW D P Q B v=bHV (aj1 FU s.P) s.M s.r B:=by
   rw[usW,h,<-r,<-funext M]
  have b:=hPJ (aj1 FU s.P) s C
  constructor
  .unfold eeA
   dsimp only
   rw[<-r,w,h]
   refine⟨b.1,b.2,?_⟩
   intro i G A o
   have z:s.P.eval 0=0:=(decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp o).2)
   obtain⟨k,j,u⟩:=t i G A
   have e:=s.step 0
   rw[s.zero,k.first s z] at e
   have:=s.leR (0+1)
   refine⟨by omega,?_⟩
   intro p
   rw[o]
   have R:¬4<=n:=mt u p
   change 0+n=s.M 1 at e
   exact esS s (by omega)
  .intro q
   rw[utK,h,w,<-r]
   intro m
   apply O s E _ (iGz NL N D v _ e) y _ q
   by_contra! h
   have J:aj1 FU s.P=false:=by simp at h;exact h.1
   unfold SV.a9t at m
   rw[J] at m b
   have H:s.r=0:=by omega
   have c:bHV false s.M s.r B=0:=by omega
   rw[c,H] at m
   simp at m
include N NL in
lemma iNL (H:adH D) (S:pX D) (k:∀i,D.k i<=3) (B:ℕ)
  (U:Finset K) (P Q:K-> K[X]) (v:L)
  (V:∀j∈U,((Q j).map ι).eval v≠0)
  (c:∀j∈U,alz D (P j) (Q j)=0/\acq D (P j) (Q j)≠0)
  (cap:∀j∈U,r51 D (P j) (Q j) v<= B)
  (p:∀j∈U,eval₂RingHom φ (φ (P j)/φ (Q j)) D.f0=
     eval₂RingHom φ (φ (P j)/φ (Q j)) D.f1*d.d1 (φ (P j)/φ (Q j)))
  (A:f4B dL):
  ∃a:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L,39*(a false).cost+11*(a true).cost<=
   50*(u1j S v+64*rootMultiplicity v (uho D)) /\
    ∀j∈U,hUy D (P j) (Q j) B v a dL:=by
  obtain⟨x,z,R,w⟩:=target D v
  obtain⟨g,O,M,W,e,E,G,b⟩:=hG3 H v z U P Q B V c cap
  obtain⟨n,o,q,u,C⟩:=w S H k g O M W (b2e E) (b2e G)
  rw[fzT] at E G
  let l:asa g B ((h D).map (Xd v)) ((f D).map (Xd v)):=
   ⟨z,iGB D v,ufD.b2p,E,G⟩
  choose s r h0 hv m using fun j:U=>b j.val j.property
  let T:=U.attach.image s
  obtain⟨a,t,d⟩:=A l x n o T q
  refine⟨a,t.trans (Nat.mul_le_mul_left _ (Nat.add_le_add u (by rw[e]))),?_⟩
  intro j J
  let i:U:=⟨j,J⟩
  exact jW6 NL N (P j) (Q j) (s i) M (i87 (R _ _) _ (hv i))
   (r i) (m i) C l (h0 i) (p j J) (Finset.mem_image_of_mem s (Finset.mem_attach U i)) d
end
section
def a1I (v:Σ _:L,L):L×L:=(v.fst,v.snd)
lemma iMy:Function.Injective a1I:=by
 rintro⟨x,y⟩ ⟨a,b⟩ e
 have t:x=a:=congrArg Prod.fst e
 have q:y=b:=congrArg Prod.snd e
 subst a b
 rfl
def gather (W:Finset L) (a:L-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L):u9q where
  rows:=(W.sigma (fun v=>(a v).roots)).map ⟨a1I,iMy⟩
  site:=Prod.fst
  plot:=fun v=>(a v.1).bed v.2
lemma hK5 (W:Finset L) (a:L-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L):
  (gather W a).cost= ∑v∈W,(a v).cost:=by
  rw[aSY.cost,gather]
  simp only[Finset.sum_map,Finset.sum_sigma]
  rfl
lemma lSE (W:Finset L) (a:L-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L) {h f:BiPoly L} {v:L} (c:v∈W)
  {z:EL} {m t:ℕ} (e:(a v).cKK (h.map (Xd v)) (f.map (Xd v)) dL (move v z) m t):
  (gather W a).provides h f dL z v m t:=by
  obtain⟨k,b,p⟩:=e
  exact⟨(v,k),Finset.mem_map.mpr ⟨⟨v,k⟩,Finset.mem_sigma.mpr ⟨c,b⟩,rfl⟩,rfl,p⟩
lemma fRg (D:kA) (P Q:K[X]) (B:ℕ) (v:L) (σ:L≃ₐ[K]L):
  usW D P Q B (σ v)=usW D P Q B v:=by
  have e:btH D P Q B (σ v)=btH D P Q B v:=funext fun j=>l2G D P Q B v j σ
  rw[usW,usW,e,fN8,r51,r51,ME.ord,ME.ord,ful]
lemma iCM (D:kA) (P Q:K[X]) (B:ℕ) (v:L) (σ:L≃ₐ[K]L) (a:Bool):
  utK D P Q B (σ v) a=utK D P Q B v a:=by
  rw[utK,utK,fN8,fRg,r51,r51,ME.ord,ME.ord,ful]
lemma lRN (D:kA) (P Q:K[X]) (B:ℕ) (W:Finset L)
  (d:∀σ:L≃ₐ[K]L,∀v∈W,σ v∈W) (r:K[X]) (l:∀v∈W,(r.map ι).eval v≠0)
  (a:L-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L) (c:Bool)
  (j:∀v∈W,0< utK D P Q B v c-> (a v).cKK
    ((h D).map (Xd v)) ((f D).map (Xd v)) dL
    (move v (awl K L (φ P/φ Q))) (utK D P Q B v c) (usW D P Q B v)):
  (gather W a).cRO D.f1 D.f0 r dL (φ P/φ Q)
    (∑v∈W,utK D P Q B v c) (∑v∈W,usW D P Q B v):=by
  let T:=W.filter (fun v=>0< utK D P Q B v c)
  have k:T⊆W:=Finset.filter_subset _ _
  let b:Bill K L:=⟨T,fun v=>utK D P Q B v c,usW D P Q B,by
   intro σ v g
   obtain⟨m,n⟩:=Finset.mem_filter.mp g
   have e:=iCM D P Q B v σ c
   exact⟨Finset.mem_filter.mpr ⟨d _ _ m,e.symm ▸ n⟩,e,fRg D P Q B v σ⟩⟩
  refine⟨b,⟨fun v g=>l v (k g),?_,?_⟩,?_⟩
  .apply le_of_eq
   symm
   refine Finset.sum_subset k ?_
   intro v g o
   by_contra p
   exact o (Finset.mem_filter.mpr ⟨g,Nat.pos_of_ne_zero p⟩)
  .dsimp only[b]
   exact Finset.sum_le_sum_of_subset k
  .dsimp only[b]
   intro v g
   exact lSE W a (h:=h D) (f:=f D) (z:=awl K L (φ P/φ Q)) (k g) (j v (k g) (Finset.mem_filter.mp g).2)
end
section
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
include N NL in
lemma fill (p:adH D) (S:pX D) (k:∀i,D.k i<=3) (B:ℕ)
  (U:Finset K) (P Q:K-> K[X]) (r:K[X]) (W:Finset L)
  (f:∀σ:L≃ₐ[K]L,∀v∈W,σ v∈W) (o:∀v∈W,(r.map ι).eval v≠0)
  (q:∀v∈W,∀j∈U,((Q j).map ι).eval v≠0)
  (c:∀j∈U,alz D (P j) (Q j)=0/\acq D (P j) (Q j)≠0)
  (cap:∀v∈W,∀j∈U,r51 D (P j) (Q j) v<= B)
  (g:∀j∈U,eval₂RingHom φ (φ (P j)/φ (Q j)) D.f0=
     eval₂RingHom φ (φ (P j)/φ (Q j)) D.f1*d.d1 (φ (P j)/φ (Q j)))
  (m:f4B dL):
  ∃F:Bool-> u9q,
   39*(F false).cost+11*(F true).cost<=50*∑v∈W,(u1j S v+64*rootMultiplicity v (uho D)) /\
   (∀j∈U,∀v∈W,eeA D (P j) (Q j) B v) /\
   (∀j∈U,∀b,(F b).cRO D.f1 D.f0 r dL (φ (P j)/φ (Q j))
    (∑v∈W,utK D (P j) (Q j) B v b) (∑v∈W,usW D (P j) (Q j) B v)):=by
  let e:aJ8 L:=⟨0,0,0,0,0,0,0⟩
  let l:bm7 L (ℕ×L[X]):=⟨∅,fun _=>e,fun _=>e,by simp,by simp,0,0,by simp⟩
  letI:Nonempty (_root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L):=⟨∅,fun _=>l⟩
  choose! a kO work using fun v h=>iNL NL N p S k B U P Q v (q v h) c (cap v h) g m
  refine⟨fun b=>gather W (fun v=>a v b),?_,
   fun j n v h=>(work v h j n).1,?_⟩
  .rw[hK5,hK5,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,Finset.mul_sum]
   exact Finset.sum_le_sum kO
  .intro j n b
   exact lRN D (P j) (Q j) B W f r o (fun v=>a v b) b
    (fun v h=>(work v h j n).2 b)
end
end ugI
end
end
section
set_option maxHeartbeats 180000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:= high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
structure u1X (B:ℕ) (u:L[X]):Prop where
 un:u≠0
 unit:u.eval 0=1
 eig:u.derivative=0
 LS:X^(8*B+100)∣u-1
lemma lpE (B:ℕ) (U:Finset K) (Q:K -> L[X]) (c:∀j∈U,(Q j).eval 0≠0):
  ∃u,u1X B u/\∀j∈U,Q j∣u:=by
 let w:=∏j∈U,Q j
 have n:w.eval 0≠0:=by
  change evalRingHom 0 (∏j∈U,Q j)≠0
  rw[map_prod]
  exact Finset.prod_ne_zero_iff.mpr c
 have a:IsCoprime (X:L[X]) w:=by
  simpa only[C_0,sub_zero] using ((irreducible_X_sub_C (0:L)).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp n))
 obtain⟨r,s,e⟩:=a.pow_left (m:=8*B+100)
 let u:=(s*w)^2
 have h:u.eval 0=1:=by
  have t:=congrArg (fun p:L[X]=>p.eval 0) e
  have v:(s*w).eval 0=1:=by simpa using t
  unfold u
  rw[eval_pow,v,one_pow]
 have z:X^(8*B+100)∣u-1:=⟨-r*(s*w+1),by unfold u;linear_combination (s*w+1)*e⟩
 refine⟨u,⟨fun l=>by simp[l] at h,h,?_,z⟩,?_⟩
 .unfold u
  rw[sq,derivative_mul,mul_comm (s*w),CharTwo.add_self_eq_zero]
 intro j b
 exact dvd_pow (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Q b) s) (by decide)
lemma lpH (B:ℕ) (U:Finset K) (y:K-> EL) (g:∀ j∈U,high 0 (y j)):
 ∃u,u1X B u/\∀j∈U,∃P:L[X],ψ P=ψ u*y j/\high (8*B+100) (y j-ψ P):=by
 choose! A Q qn q using g
 obtain⟨u,e,d⟩:=lpE B U Q qn
 refine⟨u,e,?_⟩
 intro j c
 obtain⟨b,h⟩:=d j c
 have v:ψ (b*A j)=ψ u*y j:=by
  rw[h,mul_comm (Q j),map_mul,map_mul,mul_assoc,q _ c,pow_zero,one_mul]
 refine⟨_,v,?_⟩
 obtain⟨a,p⟩:=e.LS
 refine⟨-a*A j,Q j,qn j c,?_⟩
 have f:(Q j)*(b*A j)=u*A j:=by rw[h,mul_assoc]
 have z:A j-Q j*(b*A j)=X^(8*B+100)*(-a*A j):=by
  rw[f,<-mul_assoc,<-neg_mul_eq_mul_neg,<-p]
  ring
 rw[<-z,map_sub,map_mul ψ (Q j),mul_sub,q _ c,pow_zero,one_mul]
end ugI
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:= high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
section
def bPT (v:Nx L) (u:L[X]):Nx L:=
 ⟨v.a,v.b*u^2,v.c*u^4,v.u*u,v.v*u^3,v.w*u^5⟩
namespace u1X
variable {B:ℕ} {u:L[X]} (e:u1X B u) (v:Nx L)
include e
lemma dgf:
  (bPT v u).h.comp (C u*X)=C (u^4)*v.h /\
  (bPT v u).f.comp (C u*X)=C (u^5)*v.f:=by
  simp only[bPT,Nx.h,Nx.f,add_comp,mul_comp,C_comp,pow_comp,X_comp,
    derivative_mul,derivative_pow,e.eig,mul_zero,add_zero,map_mul,map_pow]
  constructor<;>ring
lemma result (a:resultant v.f v.h 5 4≠0):
  let g:=bPT v u
  resultant g.f g.h 5 4≠0 /\
   rootMultiplicity 0 (resultant g.f g.h 5 4)=rootMultiplicity 0 (resultant v.f v.h 5 4):=by
  intro g
  have r:=ehB g.f g.h 5 4 u e.un
  have d:resultant g.f g.h 5 4=u^20*resultant v.f v.h 5 4:=by
   rw[(e.dgf v).2,(e.dgf v).1,resultant_C_mul_left,resultant_C_mul_right] at r
   apply mul_left_cancel₀ (pow_ne_zero 20 e.un)
   rw[show u^20*resultant g.f g.h 5 4=_ from r.symm]
   ring
  have n:=mul_ne_zero (pow_ne_zero 20 e.un) a
  rw[d,rootMultiplicity_mul n,rootMultiplicity_eq_zero (by simp[IsRoot,e.unit]),zero_add]
  exact⟨n,rfl⟩
end u1X
end
section
variable {B:ℕ} {u:L[X]} (e:u1X B u) (v:Nx L)
include e
lemma u1X.jS {a b:BiPoly L} {n:ℕ} (d:a.comp (C u*X)=C (u^n)*b):
  alo (a-b) (8*B+100):=by
  unfold alo
  rw[<-map_pow]
  refine(C_dvd_iff_dvd_coeff _ _).mpr ?_
  intro j
  have z:=congrArg (fun p:BiPoly L=>p.coeff j) d
  rw[comp_C_mul_X_coeff,coeff_C_mul] at z
  rw[coeff_sub,show a.coeff j-b.coeff j=(u^n-1)*b.coeff j-(u^j-1)*a.coeff j by linear_combination z]
  exact dvd_sub (dvd_mul_of_dvd_left (fuR e.LS n) _) (dvd_mul_of_dvd_left (fuR e.LS j) _)
lemma u1X.prim (p:v.asD):(bPT v u).asD:=by
  rw[Nx.asD,(b2e (e.jS (e.dgf v).1)).res,(b2e (e.jS (e.dgf v).2)).res]
  exact p
lemma u1X.ev {a b:BiPoly L} {n:ℕ} (d:a.comp (C u*X)=C (u^n)*b)
  {P:L[X]} {y:EL} (t:ψ P=ψ u*y):ψ (a.eval P)=ψ u^n*V(y) b:=by
  have k:=congrArg (V(y)) d
  simp only[coe_eval₂RingHom,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X,map_pow,<-t] at k
  rw[eval₂_at_apply,<-map_pow C,eval₂_C,map_pow] at k
  exact k
end
end ugI
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:= high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
lemma meY {p a:L[X]} {u:EL} {r:ℕ} (e:ψ p=ψ a*u) (d:a.eval 0≠0)
  (g:high r u) (f:¬high (r+1) u):
  p≠0/\rootMultiplicity 0 p=r:=by
  have n:p≠0:=by
   intro z
   apply f
   rw[z,map_zero] at e
   have m:ψ a≠0:= (_root_.map_ne_zero_iff ψ (IsFractionRing.injective L[X] EL)).mpr
    (fun w=>d (by rw[w,eval_zero]))
   rw[(mul_eq_zero.mp e.symm).resolve_left m]
   exact high.vanish _
  refine⟨n,le_antisymm ?_ ?_⟩
  .by_contra! h
   obtain⟨b,v⟩:=(aNl (n:=r+1) n).mpr h
   apply f
   exact⟨b,a,d,e.symm.trans (congrArg ψ v)⟩
  obtain⟨b,q,j,v⟩:=g
  have z:q*p=a*(X^r*b):=by
   apply IsFractionRing.injective L[X] EL
   rw[map_mul,map_mul,e,<-v,mul_left_comm]
  have c:IsCoprime X q:=by
   simpa only[C_0,sub_zero] using ((irreducible_X_sub_C (0:L)).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp j))
  apply(aNl n).mp
  exact(c.pow_left (m:=r)).dvd_of_dvd_mul_left (by
   rw[z]
   exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
include NL in
lemma hPP (v:Nx L) (prim:v.asD) (q:v.a≠0) (E:resultant v.f v.h 5 4≠0)
  (U:Finset K) (y:K-> EL) (r:K->ℕ) (B:ℕ)
  (o:∀ j∈U,high 0 (y j))
  (c:∀j∈U,V(y j) v.f=V(y j) v.h*dL.d1 (y j))
  (D:∀j∈U,high (r j) (V(y j) v.h))
  (x:∀j∈U,¬high (r j+1) (V(y j) v.h))
  (cap:∀j∈U,r j<= B):
  ∃g:Nx L,g.a≠0/\g.asD/\resultant g.f g.h 5 4≠0 /\
   rootMultiplicity 0 (resultant g.f g.h 5 4)=rootMultiplicity 0 (resultant v.f v.h 5 4) /\
   alo (g.f-v.f) (8*B+100)/\alo (g.h-v.h) (8*B+100) /\
   ∀j∈U,∃s:g.IS B,s.r=r j/\high (8*B+100) (y j-ψ s.P):=by
  obtain⟨u,e,g⟩:=lpH B U y o
  have m:=e.dgf v
  obtain⟨n,d⟩:=e.result v E
  refine⟨bPT v u,q,e.prim v prim,n,d,e.jS m.2,e.jS m.1,?_⟩
  intro j k
  obtain⟨P,t,z⟩:=g j k
  have h:=e.ev m.1 t
  have f:=e.ev m.2 t
  have A:ψ ((bPT v u).h.eval P)=ψ (u^4)*V(y j) v.h:=by rw[map_pow];exact h
  obtain⟨C,p⟩:=meY A (by rw[eval_pow,e.unit,one_pow];exact one_ne_zero) (D _ k) (x _ k)
  have l:(bPT v u).f.eval P=(bPT v u).h.eval P*P.derivative:=by
   apply IsFractionRing.injective L[X] EL
   have w:ψ P.derivative=ψ u*dL.d1 (y j):=by
    have b:=congrArg dL.d1 t
    rw[NL.map1,hasseDeriv_one,dL.m1,NL.map1,hasseDeriv_one,e.eig,map_zero,zero_mul,add_zero] at b;exact b
   rw[f,map_mul,h,w,c _ k]
   ring
  exact⟨⟨P,C,l,p.le.trans (cap _ k)⟩,p,z⟩
