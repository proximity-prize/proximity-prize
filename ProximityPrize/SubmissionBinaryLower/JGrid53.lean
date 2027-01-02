import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option Elab.async false
set_option linter.all false
section UnitJMass48
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Hv hDM
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] jF
lemma mey(h:K[X])(j i:ℕ)
  (b:0 < i)(c:i<2^j):(h^(2^j)).coeff i=0:=by
 have a:h = ∑ n∈h.support,monomial n (h.coeff n):=h.sum_monomial_eq.symm
 rw[a,sum_pow_char_pow,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro n _
 have ne:n*2^j≠i:=by
  by_cases z:n=0
  ·simpa [z] using b.ne
  have:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero z)
  omega
 rw[monomial_pow,coeff_monomial]
 simp[Ne.symm ne]
private lemma dxL(f b c:K[X])(j:ℕ)(m:j<=19)
  (d:allCoeffs f)(g:aSD f)
  (a:0<b.natDegree/\b.natDegree<2^(j+2))
  (split:f=b+c^(2^(j+2))):b.natDegree=2^(j+1):=by
 have h (i:ℕ)(hi:0 < i)(hlt:i<2^(j+2)):f.coeff i=b.coeff i:=by
  rw[split,coeff_add,mey _ _ _ hi hlt,add_zero]
 apply le_antisymm
 ·have e:f.coeff b.natDegree≠0:=by
   rw[h _ a.1 a.2]
   exact leadingCoeff_ne_zero.mpr (fun z=>a.1.ne' (by rw[z,natDegree_zero]))
  obtain⟨n,hn⟩:=g _ e
  have k:=a.2
  rw[hn] at k ⊢
  have l:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp k
  exact Nat.pow_le_pow_right (by decide) (by omega)
 ·have e:=d (j+1) (by omega)
  rw[h _ (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))] at e
  exact le_natDegree_of_ne_zero e
lemma cpa(j:ℕ)(b:j<=19):∃ low high:K[X],
  low.natDegree=2^(j+1)/\high.derivative.natDegree<=0/\jF=low+high^(2^(j+2)):=by
 obtain⟨low,high,lo,hi,d,split⟩:=usP (j+2) (by omega)
 have a:aSD jF:=Eq.mp (congrArg aSD upX)
  (uzT 21 le_rfl).1
 exact⟨low,high,dxL jF low high j b l1k a ⟨lo,hi⟩ split,d,split⟩
private lemma nWi(j:ℕ)(M c b a e source:K[X])(p:e≠0)
  (o:c.natDegree=2^(j+1))(split:M=c+b^(2^(j+2)))
  (q:source=M*e^(2^(j+2))+a^(2^(j+2))):
  source.natDegree=max (2^(j+1)+2^(j+2)*e.natDegree)
   (2^(j+2)*(a+b*e).natDegree):=by
 let u:=c*e^(2^(j+2))
 let v:=(a+b*e)^(2^(j+2))
 have s:(2:ℕ)^(j+1)<2^(j+2):=Nat.pow_lt_pow_right (by decide) (by omega)
 have g:0<(2:ℕ)^(j+1):=by positivity
 have r:c≠0:=fun z=>g.ne (by rw[<- o,z,natDegree_zero])
 have k:u.natDegree=2^(j+1)+2^(j+2)*e.natDegree:=by
  unfold u
  rw[natDegree_mul r (pow_ne_zero _ p),natDegree_pow,o]
 have l:v.natDegree=2^(j+2)*(a+b*e).natDegree:=natDegree_pow _ _
 have f:source=u+v:=by
  rw[q,split]
  unfold u v
  rw[add_pow_char_pow _ _ 2 (j+2),mul_pow]
  ring
 have d:u.natDegree≠v.natDegree:=by
  intro h
  have m:=congrArg (fun n:ℕ=>n%(2^(j+2))) h
  rw[k,l,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s,Nat.mul_mod_right] at m
  exact g.ne' m
 rw[f,<- k,<- l]
 rcases lt_or_gt_of_ne d with h|h
 ·rw[natDegree_add_eq_right_of_natDegree_lt h,max_eq_right h.le]
 ·rw[natDegree_add_eq_left_of_natDegree_lt h,max_eq_left h.le]
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma co3(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (d:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (j:ℕ)(a e:K[X])(g:A.tA B=a^(2^j))(f:B.den=e^(2^j)):
  j<=19:=by
 have c:=(A.uln B d width).2
 rw[g,f,natDegree_pow,natDegree_pow] at c
 have h:2^j*(a.natDegree-e.natDegree)=524288:=by
  rw[Nat.mul_sub,c]
  omega
 have b:(2:ℕ)^j<=2^19:=
  Nat.le_of_dvd (by decide:0<524288) ⟨_,h.symm⟩
 exact(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp b
lemma u0d(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(a e:K[X])(u:A.tA B=a^(2^j))(n:B.den=e^(2^j))
  (h f:K[X])(v:h.natDegree=2^(j+1))(split:jF=h+f^(2^(j+2))):
  (Kr (C A.eta) B.num B.den).natDegree =
   max (2*2^j+4*B.den.natDegree) (2^(j+2)*(a+f*e).natDegree):=by
 let H:=(2:ℕ)^j
 let d:=Kr (C A.eta) B.num B.den
 let b:=(C A.gamma)^4*d
 have r:e≠0:=fun z=>B.abU (by rw[n,z,zero_pow (by positivity)])
 have k:d≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have w:b.natDegree=d.natDegree:=by
  unfold b
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) k,natDegree_pow,natDegree_C]
  omega
 have g:(2:ℕ)^(j+2)=H*4:=by
  unfold H
  rw[pow_add]
  rfl
 have t:b=jF*e^(2^(j+2))+a^(2^(j+2)):=by
  have m:jF*B.den^4=b+(A.tA B)^4:=B.amW
  rw[u,n,<- pow_mul,<- pow_mul,<- g] at m
  linear_combination -m-(a^(2^(j+2)))*CharTwo.two_eq_zero (R:=K[X])
 have l:=nWi j jF h f a e b r v split t
 have o:2^(j+1)+2^(j+2)*e.natDegree=2*2^j+4*B.den.natDegree:=by
  rw[n,natDegree_pow,pow_succ,g]
  unfold H
  ring
 rw[w,o] at l
 exact l
end CQ
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 500000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.jZ
open Polynomial ubl lY Fl ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
lemma fui{D:kA}(x:L):
  TN D x<=Fb D x:=by
 unfold TN Fb
 by_cases h:x∈ui8 D
 ·obtain⟨i,hi,hx⟩:=Finset.mem_map.mp h
  have a:D.k i=1:=(Finset.mem_filter.mp hi).2
  rw[ite_eq_left h,ite_eq_left]
  exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hx⟩
 ·rw[ite_eq_right h]
  split<;>decide
lemma dh6(x:L)(P:K[X])(d:P.natDegree=0):
  ord x (ext (ji P))=0:=by
 rw[LD]
 have h:=(sum_rootMultiplicity_le_natDegree (W:=P.map jK) {x}).trans natDegree_map_le
 rw[Finset.sum_singleton,d] at h
 omega
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.jZ
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open Fq
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
noncomputable section
section
def Sw(G U:K[X])(a:Finset L):ℤ:=
 ∑ x∈a,if 0<ord x (ext (ji G)) then ord x (ext (ji U)) else 0
def Witness(S:Source K)(B:ℕ):Prop:=
 ∃ (r:ℕ),0< r/\∃ q:L[X],q≠0/\q.natDegree<(B+1)*r /\
  ∀ x:L,(S.J.map jK).eval x=0->(S.U.map jK).eval x=0->r<=q.rootMultiplicity x
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
lemma Frame.witness(f:Frame S P D h l p){B:ℕ}(a:Pb S B):
  Witness S B:=by
 obtain⟨r,rp,q,qn,qd,eq⟩:=a
 have c:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 refine⟨r,rp,q.map jK,c,natDegree_map_le.trans_lt qd,?_⟩
 intro x b g
 have d:(S.e.map jK).eval x≠0:=by
  intro z
  obtain⟨u,v,w⟩:=f.red
  have j:=congrArg (fun A:K[X]=>(A.map jK).eval x) w
  simp[b,z] at j
 exact(le_rootMultiplicity_iff c).mpr (a5o.mul S r q eq jK x b g d)
lemma Frame.single{xs n:List BF64}
  (f:Frame S P D (linear emb xs) (linear emb n) p)
  (r:S.e.natDegree=0)(H:p.natDegree=0)
  (m:∀ x:L,leval ((jK).comp emb) n x=0->leval ((jK).comp emb) xs x=0->x=0):
  Witness S 1:=by
 let g (x:L):=(S.J.map jK).eval x=0/\(S.U.map jK).eval x=0
 by_cases s:∃ x:L,g x
 ·obtain⟨x,l⟩:=s
  obtain⟨q,dq,_,_,hv,hu⟩:=normalize f r
  obtain⟨b,hb⟩:=natDegree_eq_zero.mp (show q.natDegree=0 by omega)
  rw[<-hb] at hv hu
  have j (y:L)(k:g y):IsUnit (S.e.eval₂ jK y):=by
   obtain⟨d,hd⟩:=natDegree_eq_zero.mp r
   have B:d≠0:=by intro z;apply f.en;rw[<-hd,z,map_zero]
   rw[<-hd,eval₂_C]
   exact(isUnit_iff_ne_zero.mpr B).map jK
  have h (y:L)(k:g y):
    leval ((jK).comp emb) n y= -jK b^P/\leval ((jK).comp emb) xs y= -jK b:=by
   have t:S.J.eval₂ jK y=0:=by rw[<-eval_map];exact k.1
   have v:S.U.eval₂ jK y=0:=by rw[<-eval_map];exact k.2
   have a:=hu L jK y 0 (by simp) t v (j y k)
   have c:=hv L jK y 0 (by simp) t v (j y k)
   simp only[add_zero,map_add,map_pow,eval₂RingHom] at a c
   constructor
   ·apply eq_neg_of_add_eq_zero_left
    rw[<-u0T]
    simpa using a
   ·apply eq_neg_of_add_eq_zero_left
    rw[<-u0T]
    simpa using c
  have u:(Polynomial.X:L[X])-C x≠0:=X_sub_C_ne_zero _
  refine⟨1,by decide,Polynomial.X-C x,u,by rw[natDegree_X_sub_C];decide,?_⟩
  intro y A G
  have a:=h x l
  have o:=h y ⟨A,G⟩
  have zero:x+y=0:=by
   apply m
   ·rw[ead,a.1,o.1,CharTwo.add_self_eq_zero]
   rw[ead,a.2,o.2,CharTwo.add_self_eq_zero]
  have w:y=x:=by
   have e:=eq_neg_of_add_eq_zero_left (by rw[add_comm];exact zero:y+x=0)
   simpa only[CharTwo.neg_eq] using e
  rw[w,le_rootMultiplicity_iff u,pow_one]
 refine⟨1,by decide,1,one_ne_zero,by rw[natDegree_one];decide,?_⟩
 exact fun x l k=>(s ⟨x,l,k⟩).elim
lemma Frame.bound(f:Frame S P D h l p)(j:ℕ)(U:K[X])
  (k:U.Separable)(γ:K)(m:S.U=C γ*U){B:ℕ}(w:Witness S B)
  (a:Finset L):Sw (S.J^(2^j)) U a<=(B:ℤ):=by
 obtain⟨r,rp,q,qn,qd,jS⟩:=w
 have e:(r:ℤ)*Sw (S.J^(2^j)) U a<=(q.natDegree:ℤ):=by
  unfold Sw
  rw[Finset.mul_sum]
  apply le_trans (b:= ∑ x∈a,((q.rootMultiplicity x):ℤ))
  ·apply Finset.sum_le_sum
   intro x _
   rw[LD,LD]
   split
   ·next pos =>
     have d:0<((S.J^(2^j)).map jK).rootMultiplicity x:=by omega
     have g:(((S.J^(2^j)).map jK).eval x)=0:=
      (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
       (pow_ne_zero _ f.jn))).mp d
     rw[Polynomial.map_pow,eval_pow] at g
     have s:(S.J.map jK).eval x=0:=by
      by_contra t
      exact(pow_ne_zero _ t) g
     by_cases o:0<(U.map jK).rootMultiplicity x
     ·have v:(U.map jK).eval x=0:=
       (rootMultiplicity_pos (k.map (f:=jK)).ne_zero).mp o
      have u:=jS x s (by simp[m,v])
      have y:=rootMultiplicity_le_one_of_separable (k.map (f:=jK)) x
      rw[show (U.map jK).rootMultiplicity x=1 by omega]
      simpa using (Int.ofNat_le.mpr u)
     rw[show (U.map jK).rootMultiplicity x=0 by omega]
     simp
   simp
  ·exact_mod_cast sum_rootMultiplicity_le_natDegree (W:=q) a
 have c:(q.natDegree:ℤ)<((B:ℤ)+1)*r:=by exact_mod_cast qd
 by_contra! h
 have n:(B:ℤ)+1<=Sw (S.J^(2^j)) U a:=by omega
 linarith only[e,c,mul_le_mul_of_nonneg_left n (show 0<=(r:ℤ) by omega)]
end
section
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
private lemma nVh{F:Type*} [Field F]{u:F[X]}{g:F}
  (h:u.Separable)(a:g≠0):(C g*u).Separable:=by
 apply Separable.of_mul_right (f:=C (g⁻¹))
 rw[<-mul_assoc,<-map_mul,inv_mul_cancel₀ a,map_one,one_mul]
 exact h
set_option maxHeartbeats 2600000 in
lemma bNk(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(jn:J≠0)(P:e≠0)
  (w:A.tA B=J^(2^j))(t:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (f:Finset L)
  (l k:List BF64)(o:ℕ)(i:2^j*o=524288)
  (ld:(linear emb l).natDegree=2^(j+1))
  (split:jF=linear emb l+(linear emb k)^(2^(j+2))):
  let U:=Kr (C A.eta) B.num B.den
  ∃ (S:Source K)(a:K[X]),
   Frame S (2^(j+2)) o (linear emb k) (linear emb l) a /\
   S.J=J/\S.U=C (A.gamma^4)*U /\
   S.U.natDegree=U.natDegree/\S.U.Separable/\B.den.natDegree=2^j*S.e.natDegree /\
   ∀ M:ℕ,Witness S M->Sw (A.tA B) U f<=(M:ℤ):=by
 intro U
 let a:=J+linear emb k*e
 let g:=A.gamma^4
 let V:=C g*U
 let S:Source K:=⟨e,J,V,2^(j+2)⟩
 have z:U.Separable:=uic (c:=C A.eta) B.coprime
 have y:g≠0:=pow_ne_zero _ A.gamma_ne
 have un:V≠0:=mul_ne_zero (C_ne_zero.mpr y) z.ne_zero
 have G:V.natDegree=U.natDegree:=natDegree_C_mul y
 have x:B.den.natDegree=2^j*e.natDegree:=by rw[t,natDegree_pow]
 have jd:J.natDegree=e.natDegree+o:=by
  apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^j by positivity)
  rw[num,Nat.mul_add,i,x,Nat.add_comm]
 have m:IsCoprime J e:=by
  have D:=A.u8l B
  rw[w,t] at D
  exact(IsCoprime.pow_iff (by positivity) (by positivity)).mp D
 have d:V=jF*e^(2^(j+2))+J^(2^(j+2)):=by
  have d:jF*B.den^4=(C A.gamma)^4*U+(A.tA B)^4:=B.amW
  rw[w,t,<- pow_mul,<- pow_mul,show (2:ℕ)^j*4=2^(j+2) by rw[pow_add];rfl] at d
  unfold V g
  rw[map_pow]
  linear_combination -d-J^(2^(j+2))*CharTwo.two_eq_zero (R:=K[X])
 have n:IsCoprime V (e^(2^(j+2))):=by
  have r:IsCoprime (J^(2^(j+2))) (e^(2^(j+2))):=m.pow
  obtain⟨u,v,eq⟩:=r
  refine⟨u,v-u*jF,?_⟩
  rw[d]
  linear_combination eq
 have O:J=linear emb k*e+a:=by
  unfold a
  linear_combination -(linear emb k*e)*CharTwo.two_eq_zero (R:=K[X])
 have W:V=linear emb l*e^(2^(j+2))+a^(2^(j+2)):=by
  unfold a
  rw[d,split,add_pow_char_pow _ _ 2,mul_pow]
  ring
 have H:V.natDegree=max (2^(j+2)*e.natDegree+2^(j+2)/2) (2^(j+2)*a.natDegree):=by
  have N:=A.u0d B j J e w t (linear emb l) (linear emb k) ld split
  rw[G]
  change (Kr (C A.eta) B.num B.den).natDegree=_
  rw[N,x,show (2:ℕ)^(j+2)=2^j*4 by rw[pow_add];rfl,
   show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
   Nat.add_comm]
 have b:Frame S (2^(j+2)) o (linear emb k) (linear emb l) a:=
  ⟨rfl,⟨j+2,rfl⟩,jn,P,un,m,n,add_linear _ _,add_linear _ _,O,W,jd,H⟩
 have h:V.Separable:=nVh z y
 refine⟨S,a,b,rfl,rfl,G,h,x,?_⟩
 intro M F
 rw[w]
 exact b.bound j U z g rfl F f
lemma urb(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(n:J≠0)(k:e≠0)
  (l:A.tA B=J^(2^j))(h:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (b:Finset L)
  (c g:List BF64)(d:ℕ)(m:2^j*d=524288)
  (o:(linear emb c).natDegree=2^(j+1))
  (split:jF=linear emb c+(linear emb g)^(2^(j+2))):
  let U:=Kr (C A.eta) B.num B.den
  ∃ (S:Source K)(a:K[X]),
   Frame S (2^(j+2)) d (linear emb g) (linear emb c) a /\
   S.U.natDegree=U.natDegree/\S.U.Separable/\B.den.natDegree=2^j*S.e.natDegree /\
   ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ):=by
 intro U
 obtain⟨S,a,f,_,_,dy,sep,de,bound⟩:=
   bNk A B j J e n k l h num b c g d m o split
 exact⟨S,a,f,dy,sep,de,bound⟩
lemma am9(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(r:J≠0)(l:e≠0)
  (n:A.tA B=J^(2^j))(k:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (b:Finset L)
  (c g:List BF64)(f:ℕ)(o:2^j*f=524288)
  (t:(linear emb c).natDegree=2^(j+1))
  (split:jF=linear emb c+(linear emb g)^(2^(j+2))):
  let U:=Kr (C A.eta) B.num B.den
  ∃ (S:Source K)(a:K[X]),
   Frame S (2^(j+2)) f (linear emb g) (linear emb c) a /\
   S.U.natDegree=U.natDegree/\B.den.natDegree=2^j*S.e.natDegree /\
   ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ):=by
 intro U
 obtain⟨S,a,h,d,_,v,m⟩:=urb A B j J e r l n k num b c g f o t split
 exact⟨S,a,h,d,v,m⟩
end
section
structure a0k (H z y m:ℤ):Prop where
 level32:H=32->y<=15104->3*m<=17408+y
 level64:H=64->y<=7808->3*m<=8448+y
 level128:H=128->(y<=4096/\100*m<=43000+59*y)\/4352<=y
 level256:H=256 ->
  (y=512/\z=0/\m<=1)\/(y=1024/\z=0/\m<=128) \/
  (y=1536/\z=256/\m<=480)\/(y=2048/\m<=880) \/
  (y=2560/\z=512/\m<=1600)\/3072<=y
 level512:H=512 ->
  (y=1024/\z=0/\m<=1)\/(y=2048/\z=0/\m<=256)\/3072<=y
 level1024:H=1024->(y=2048/\z=0/\m<=1)\/4096<=y
 pow:1024< H->2048<=H
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
private lemma pow_eq(j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
lemma aKA(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(m:J≠0)(k:e≠0)
  (l:A.tA B=J^(2^j))(g:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  a0k ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Sw (A.tA B) U b):=by
 intro U
 constructor
 ·intro d
  have w:j=5:=pow_eq _ 5 d
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e m k l g num b Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have c:=f.top
  intro h
  have:=bound _ (f.witness (f.glc (by omega)))
  omega
 ·intro d
  have x:j=6:=pow_eq _ 6 d
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e m k l g num b Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have c:=f.top
  intro h
  have:=bound _ (f.witness (f.gld (by omega)))
  omega
 ·intro d
  have y:j=7:=pow_eq _ 7 d
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e m k l g num b Qm Os 4096
   (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have c:=f.top
  by_cases h:S.U.natDegree<=4096
  ·have:=bound _ (f.witness (f8C emb f h))
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 ·intro d
  have z:j=8:=pow_eq _ 8 d
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 8 J e m k l g num b aeN aeK 2048
   (by decide) (Kt emb aeN 9 u4D.1 u4D.2) cxY
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have c:=f.top
  by_cases h:S.U.natDegree=512
  ·have:=bound _ (f.single (by omega) (by omega) (hyF _))
   exact Or.inl (by omega)
  right
  by_cases n:S.U.natDegree=1024
  ·have:=bound _ (f.witness (jbv emb f (by omega) (by omega)))
   exact Or.inl (by omega)
  right
  by_cases r:S.U.natDegree=1536
  ·obtain⟨de,jS⟩:=ljt emb f r
   have:=bound _ (f.witness jS)
   exact Or.inl (by omega)
  right
  by_cases t:S.U.natDegree=2048
  ·have:=bound _ (f.witness (lju emb f t))
   exact Or.inl (by omega)
  right
  by_cases u:S.U.natDegree=2560
  ·obtain⟨de,jS⟩:=ljv emb f u
   have:=bound _ (f.witness jS)
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 ·intro d
  have D:j=9:=pow_eq _ 9 d
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 9 J e m k l g num b apf aoc 1024
   (by decide) (Kt emb apf 10 u4E.1 u4E.2) cxZ
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have c:=f.top
  by_cases h:S.U.natDegree=1024
  ·have:=bound _ (f.single (by omega) (by omega) (hyG _))
   exact Or.inl (by omega)
  right
  by_cases n:S.U.natDegree=2048
  ·have:=bound _ (f.witness (dHJ emb f (by omega) (by omega)))
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 ·intro d
  have o:j=10:=pow_eq _ 10 d
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 10 J e m k l g num b aLX aHo 512
   (by decide) (Kt emb aLX 11 (by decide) (by decide+kernel)) fxU
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have c:=f.top
  by_cases h:S.U.natDegree=2048
  ·have:=bound _ (f.single (by omega) (by omega) (lXQ _))
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 ·intro G
  have v:11<=j:=by
   by_contra! h
   have H:(2:ℕ)^j<=1024:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j<=10 by omega)
   omega
  exact_mod_cast (show 2048<=(2:ℕ)^j from Nat.pow_le_pow_right (by decide:0<(2:ℕ)) v)
end
section
section NewGrid
variable {F:Type} [Field F]{S:Source F}{a b p:F[X]}
private lemma nvj{p q a e b c:ℕ}(n:Nat.Coprime p q)
  (s:b<p)(o:c<p)(h:a*p+b*q=e*p+c*q):a=e/\b=c:=by
 have j:b=c:=by
  rcases le_total c b with d|d
  ·have f:a<=e:=by nlinarith
   have k:p∣(b-c)*q:=⟨e-a,by zify[d,f];linarith⟩
   have g:=n.dvd_of_dvd_mul_right k
   rcases Nat.eq_zero_or_pos (b-c) with r|l
   ·omega
   ·exfalso;have:=Nat.le_of_dvd l g;omega
  ·have f:e<=a:=by nlinarith
   have k:p∣(c-b)*q:=⟨a-e,by zify[d,f];linarith⟩
   have g:=n.dvd_of_dvd_mul_right k
   rcases Nat.eq_zero_or_pos (c-b) with r|l
   ·omega
   ·exfalso;have:=Nat.le_of_dvd l g;omega
 subst j
 have m:0<p:=Nat.pos_of_ne_zero (by omega)
 exact⟨Nat.eq_of_mul_eq_mul_right m (by omega),rfl⟩
private lemma b1f{m n k g p q:ℕ}(o:Nat.Coprime p q)(t:n<p)(s:k<g):
  Function.Injective (fun z:Fin (m+1)×Fin (n+1)×Fin 1×Fin (k+1)=>
   z.1.val*(p*g)+z.2.1.val*(q*g)+z.2.2.1.val*0+z.2.2.2.val):=by
 rintro⟨a,b,u,c⟩ ⟨a',b',u',c'⟩ eq
 dsimp only at eq
 simp only[Nat.mul_zero,Nat.add_zero] at eq
 have r:((a.val*p+b.val*q)*g+c.val)=(a'.val*p+b'.val*q)*g+c'.val:=by
  rw[Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc];exact eq
 have f:c.val<g:=by omega
 have h:c'.val<g:=by omega
 have j:0<g:=by omega
 have e:c.val=c'.val:=by
  have l:=congrArg (·%g) r
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt h] at l
  exact l
 have d:a.val*p+b.val*q=a'.val*p+b'.val*q:=
  Nat.eq_of_mul_eq_mul_right j (by omega)
 obtain⟨ha,hb⟩:=nvj o (by omega) (by omega) d
 exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Prod.ext (Fin.ext (by omega)) (Fin.ext e)))
private lemma fOa{m n g M p q V:ℕ}(D:Nat.Coprime p q)(G:n<p)(C:g<M)
  (A:g<V%M)(B:V%M+g<M):
  Function.Injective (fun z:Fin (m+1)×Fin (n+1)×Fin 2×Fin (g+1)=>
   z.1.val*(p*M)+z.2.1.val*(q*M)+z.2.2.1.val*V+z.2.2.2.val):=by
 rintro⟨a,b,k,x⟩ ⟨a',b',k',x'⟩ eq
 dsimp only at eq
 have J:=x.isLt;have H:=x'.isLt
 have w:0<M:=by omega
 have d:((k.val*V+x.val)%M)=((k'.val*V+x'.val)%M):=by
  have j:=congrArg (·%M) eq
  have v:a.val*(p*M)+b.val*(q*M)+k.val*V+x.val=(a.val*p+b.val*q)*M+(k.val*V+x.val):=by ring
  have y:a'.val*(p*M)+b'.val*(q*M)+k'.val*V+x'.val=(a'.val*p+b'.val*q)*M+(k'.val*V+x'.val):=by ring
  rw[v,y,Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at j
  exact j
 have o:k.val=k'.val:=by
  have e:x.val<M:=by omega
  have f:x'.val<M:=by omega
  have j:(0*V+x.val)%M=x.val:=by simp[Nat.mod_eq_of_lt e]
  have s:(0*V+x'.val)%M=x'.val:=by simp[Nat.mod_eq_of_lt f]
  have t:(1*V+x.val)%M=V%M+x.val:=by
   rw[one_mul,Nat.add_mod,Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt (by omega)]
  have u:(1*V+x'.val)%M=V%M+x'.val:=by
   rw[one_mul,Nat.add_mod,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt (by omega)]
  rcases(show k.val=0\/k.val=1 by omega) with h|h<;>
   rcases(show k'.val=0\/k'.val=1 by omega) with l|l<;>
    simp only[h,l] at d ⊢
  ·rw[j,u] at d;omega
  ·rw[t,s] at d;omega
 have r:a.val*(p*M)+b.val*(q*M)+0*0+x.val=a'.val*(p*M)+b'.val*(q*M)+0*0+x'.val:=by
  rw[o] at eq;omega
 have c:=@b1f m n g M p q D G C ⟨a,b,⟨0,by decide⟩,x⟩ ⟨a',b',⟨0,by decide⟩,x'⟩ r
 simp only[Prod.mk.injEq] at c
 exact Prod.ext c.1 (Prod.ext c.2.1 (Prod.ext (Fin.ext o) c.2.2.2))
private lemma izH{c D T:ℕ}(q:c<T)(p:c<D)(a:T+c<D\/D+c<T):
  Function.Injective (fun z:Fin 2×Fin 2×Fin 1×Fin (c+1)=>
   z.1.val*D+z.2.1.val*T+z.2.2.1.val*0+z.2.2.2.val):=by
 rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 dsimp only at eq
 simp only[Nat.mul_zero,Nat.add_zero] at eq
 have r:=x.isLt;have o:=x'.isLt
 have m:i.val=0\/i.val=1:=by omega
 have d:i'.val=0\/i'.val=1:=by omega
 have n:j.val=0\/j.val=1:=by omega
 have e:j'.val=0\/j'.val=1:=by omega
 rcases n with h|h<;>rcases e with l|l<;>
  rcases m with g|g<;>rcases d with f|f<;>
   (simp only[h,l,g,f,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero] at eq
    have b:i.val=i'.val/\j.val=j'.val/\x.val=x'.val:=by
     rcases a with a|a<;>exact⟨by omega,by omega,by omega⟩
    exact Prod.ext (Fin.ext b.1) (Prod.ext (Fin.ext b.2.1) (Prod.ext (Subsingleton.elim k k') (Fin.ext b.2.2))))
private lemma ntP{a:ℕ}(h1:256<=a)(h2:a<=6528)(h3:2*a<=7680\/8704<=2*a):
  Function.Injective (fun z:Fin 2×Fin 3×Fin 1×Fin 256=>
   z.1.val*8192+z.2.1.val*a+z.2.2.1.val*0+z.2.2.2.val):=by
 rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 dsimp only at eq
 simp only[Nat.mul_zero,Nat.add_zero] at eq
 have o:=x.isLt;have n:=x'.isLt
 have l:i.val=0\/i.val=1:=by omega
 have d:i'.val=0\/i'.val=1:=by omega
 have m:j.val=0\/j.val=1\/j.val=2:=by omega
 have e:j'.val=0\/j'.val=1\/j'.val=2:=by omega
 rcases m with h|h|h<;>rcases e with c|c|c<;>
  rcases l with g|g<;>rcases d with f|f<;>
   (simp only[h,c,g,f,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero] at eq
    have b:i.val=i'.val/\j.val=j'.val/\x.val=x'.val:=by
     rcases h3 with h3|h3<;>exact⟨by omega,by omega,by omega⟩
    exact Prod.ext (Fin.ext b.1) (Prod.ext (Fin.ext b.2.1) (Prod.ext (Subsingleton.elim k k') (Fin.ext b.2.2))))
private lemma u1B(f:Frame S 256 8192 a b p)
  (d:S.e.natDegree<=32)(dt:S.U.natDegree=256*S.e.natDegree+128):
  Pb S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 have c:S.e.natDegree+max S.e.natDegree p.natDegree<=64:=by lia
 obtain⟨u,v⟩:=f.ae1 rfl dt c
 apply FU u v (flat S) 3 31 0 127 51 _ (by decide)
  (by rw[f.len];decide)
 ·exact b1f (g:=128) (p:=64) (q:=1) (by decide) (by decide) (by decide)
 ·lia
 ·decide
private lemma nw5(f:Frame S 256 8192 a b p)
  (k:7808< S.U.natDegree)
  (d:8*S.U.natDegree<65536+64*S.e.natDegree)
  (dt:S.U.natDegree=256*p.natDegree):
  Pb S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 let T:=S.U.natDegree-256*S.e.natDegree
 have h:S.e.natDegree+max S.e.natDegree p.natDegree<=63:=by omega
 have j:256<=T:=by unfold T;omega
 have g:T<=7936:=by unfold T;omega
 have c:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
 obtain⟨u,v⟩:=f.ae1 rfl c h
 apply FU u v (flat S) 1 1 0 192 3 _ (by decide)
  (by rw[f.len];decide)
 ·exact izH (by omega) (by decide) (Or.inl (by omega))
 ·omega
 ·decide
private lemma niV(f:Frame S 256 8192 a b p)
  (c:8*S.U.natDegree<65536+64*S.e.natDegree):
  S.U.natDegree<=8320/\Pb S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 refine⟨by omega,?_⟩
 by_cases g:S.U.natDegree<=7808
 ·exact f.gld g
 by_cases d:S.U.natDegree=256*S.e.natDegree+128
 ·exact u1B f (by omega) d
 exact nw5 f (by omega) c (by omega)
private lemma nRO(f:Frame S 512 4096 a b p)
  (dt:S.U.natDegree=4352):Pb S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have d:S.e.natDegree+max S.e.natDegree p.natDegree<=16:=by lia
 have c:S.U.natDegree=512*S.e.natDegree+256:=by lia
 obtain⟨u,v⟩:=f.ae1 rfl c d
 apply FU u v (flat S) 1 3 0 127 7 _ (by decide)
  (by rw[f.len];decide)
 ·exact b1f (g:=256) (p:=16) (q:=1) (by decide) (by decide) (by decide)
 ·lia
 ·decide
private lemma nRU(f:Frame S 128 16384 a b p)(y:S.U.natDegree<=15744):
  Pb S ((17408+S.U.natDegree)/3):=by
 by_cases c:S.U.natDegree<=15104
 ·exact f.glc c
 have t:=f.top
 have j:=f.jd
 exact f.cPN (S.e.natDegree+123) (3*(S.e.natDegree+123)) _
  (by lia) (by lia) (by lia) (by decide) (by lia) (by lia)
private lemma nVn(f:Frame S 256 8192 a b p)
  (d:S.e.natDegree<=33)(dt:S.U.natDegree=256*S.e.natDegree+128):
  Pb S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 have c:S.e.natDegree+max S.e.natDegree p.natDegree<=66:=by lia
 obtain⟨u,v⟩:=f.ae1 rfl dt c
 apply FU u v (flat S) 7 63 0 127 111 _ (by decide)
  (by rw[f.len];decide)
 ·exact b1f (g:=128) (p:=64) (q:=1) (by decide) (by decide) (by decide)
 ·lia
 ·decide
private lemma nw6(f:Frame S 256 8192 a b p)
  (dt:S.U.natDegree=8448)(j:2<=S.e.natDegree):
  Pb S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 let T:=S.U.natDegree-256*S.e.natDegree
 have g:S.e.natDegree+max S.e.natDegree p.natDegree<=65:=by omega
 have h:256<=T:=by unfold T;omega
 have d:T<=7936:=by unfold T;omega
 have c:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
 obtain⟨u,v⟩:=f.ae1 rfl c g
 apply FU u v (flat S) 1 1 0 198 3 _ (by decide)
  (by rw[f.len];decide)
 ·exact izH (by omega) (by decide) (Or.inl (by omega))
 ·omega
 ·decide
private lemma nRZ(f:Frame S 256 8192 a b p)
  (d:67*S.U.natDegree<548864+16*(64*S.e.natDegree)):
  S.U.natDegree<=8576/\Pb S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 refine⟨by lia,?_⟩
 by_cases c:8*S.U.natDegree<65536+64*S.e.natDegree
 ·exact(niV f c).2
 by_cases g:S.U.natDegree=256*S.e.natDegree+128
 ·exact nVn f (by lia) g
 exact nw6 f (by lia) (by lia)
end NewGrid
structure dD7 (H z y m:ℤ):Prop extends a0k H z y m where
 level64_46:H=64->(y<=8320/\3*m<=8448+y)\/65536+z<=8*y
 level128_46:H=128->(y<=4352/\100*m<=43000+59*y)\/4608<=y
 level32_50:H=32->(y<=15744/\3*m<=17408+y)\/15808<=y
 level64_50:H=64->(y<=8576/\3*m<=8448+y)\/548864+16*z<=67*y
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
private lemma iaD(j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
lemma cU9(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(m:J≠0)(k:e≠0)
  (l:A.tA B=J^(2^j))(g:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  dD7 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Sw (A.tA B) U b):=by
 intro U
 refine⟨aKA A B j J e m k l g num b,?_,?_,?_,?_⟩
 ·intro c
  have o:j=6:=iaD _ 6 c
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e m k l g num b Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  by_cases d:65536+B.den.natDegree<=8*U.natDegree
  ·exact .inr (by omega)
  obtain⟨upper,jS⟩:=niV f (by omega)
  have:=bound _ (f.witness jS)
  exact .inl (by omega)
 ·intro c
  have v:j=7:=iaD _ 7 c
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e m k l g num b Qm Os 4096
   (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases h:S.U.natDegree<=4096
  ·have:=bound _ (f.witness (f8C emb f h))
   exact .inl (by omega)
  by_cases n:S.U.natDegree=4352
  ·have:=bound _ (f.witness (nRO f n))
   exact .inl (by omega)
  exact .inr (by omega)
 ·intro c
  have u:j=5:=iaD _ 5 c
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e m k l g num b Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases r:S.U.natDegree<=15744
  ·have:=bound _ (f.witness (nRU f r))
   exact .inl (by omega)
  exact .inr (by omega)
 ·intro c
  have o:j=6:=iaD _ 6 c
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e m k l g num b Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  by_cases d:548864+16*B.den.natDegree<=67*U.natDegree
  ·exact .inr (by omega)
  obtain⟨upper,jS⟩:=nRZ f (by omega)
  have:=bound _ (f.witness jS)
  exact .inl (by omega)
end
end
end ProximityPrize.SubmissionBinaryLower.DE
end
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open Fq
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
noncomputable section
section NewGrid
variable {F:Type} [Field F]{S:Source F}{a b p:F[X]}
variable [CharP F 2](η:BF64 →+* F)
local notation "Lo" => (linear η Qm)
local notation "Hi" => (linear η Os)
end NewGrid
structure nwD (H z y m:ℤ):Prop extends dD7 H z y m where
 level128_48:H=128->(y<=2048/\5*m<=4100+y)\/(2304<=y/\5*m<=500+3*y) \/
  (3584<=y/\100*m<=43000+59*y)\/4608<=y
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
end
end ProximityPrize.SubmissionBinaryLower.DE
end UnitJMass48
section UnitJGrid53
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open Fq
set_option maxHeartbeats 2400000
section
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{P D r:ℕ}{h l p:F[X]}
def uxX(S:Source F)(P r:ℕ)(h:F[X])(η:BF64 →+* F)
  (w:List BF64)(v:ℕ):Prop:=
 ∃ q g:F[X],GQ S 0 (r*S.ℓ) 0 q /\
  Pattern P (denom S r) (denom S r*h+q) g/\acv η 5 w g=1 /\
  (denom S r*h+q).natDegree<=(denom S r).natDegree+v
variable {η:BF64 →+* F}{w:List BF64}
lemma Frame.mHE(f:Frame S P D h l p)(sh:aa5 h)
  (a:h.natDegree<=D)(b:acv η 5 w h=1)(r:ℕ):uxX S P r h η w D:=by
 have z:GQ S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.bF1 r).scale 0
 refine⟨0,h,z,by simpa using f.pattern sh r,b,?_⟩
 rw[add_zero]
 exact natDegree_mul_le.trans (Nat.add_le_add_left a _)
lemma Frame.ehw(f:Frame S P D h l p)(s:aa5 l){T v:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T)(i:ℕ)(c:2^i<=r)
  (b:acv η 5 w (l^(2^i))=0)
  (u:ℕ)(n:uxX S P r h η w v)(t:v=2^i*T)(o:0< v)
  (k: ∀ m:ℕ,u < m->m<v -> ¬P∣m/\¬∃ j,m=2^j):
  uxX S P r h η w u:=by
 obtain⟨q,g,z,pt,rd,d⟩:=n
 obtain⟨a,da⟩:=pt.cancel (f.bYU s i r c) u v d (by rw[t,f.cTF dt c]) o k
 let Q:=LS S r (2^i)
 refine⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.cuM c).scale a),?_,?_,?_⟩
 ·rw[<-add_assoc]
  exact pt.add ((f.bYU s i r c).scale a)
 ·rw[awk,rd,auM,b,mul_zero,add_zero]
 rw[<-add_assoc]
 exact da
end
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{P D r:ℕ}{h l p:F[X]}{η:BF64 →+* F}{w:List BF64}
lemma Frame.eeJ(f:Frame S P D h l p){d c v:ℕ}
  (o:S.e.natDegree=d)(cc:d+max d p.natDegree<=c)(pd:p.natDegree<32)
  (len:2^(5+w.length)<=P)(x:uxX S P r h η w v):
  ∃ T:ℕ,32<=T/\T<=v/\uxX S P r h η w T/\abG S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain⟨q,g,z,pt,rd,dg⟩:=x
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=bOT S r f.en
 have s:E.natDegree=r*(P*d):=by unfold E;rw[bhP,f.len,o]
 have t:E.natDegree+32<=H.natDegree:=by
  by_contra! sm
  have C:acv η 5 w g=acv η 5 w 0:=by
   apply aLq
   intro i U N
   have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) N).trans_le len
   have W: ¬P∣2^i:=fun u=>(not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have ll:32<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) U
   have j:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have M:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ W).symm.trans j
   rw[coeff_zero]
   exact(mul_eq_zero.mp M).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,aJP] at C
  exact one_ne_zero C
 let T:=H.natDegree-E.natDegree
 have G:H.natDegree=E.natDegree+T:=by unfold T;omega
 have A:32<=T:=by omega
 have y:T<=v:=by change H.natDegree<=E.natDegree+v at dg;omega
 have O:H≠0:=by intro z;rw[z,natDegree_zero] at t;omega
 obtain⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa [o])
 have k:GQ S 1 (r*P) c (S.e*E):=by
  simpa only[add_zero,zero_add,f.len] using b.mul (f.bF1 r)
 have n:GQ S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only[add_zero,zero_add,f.len] using (a.mul (f.bF1 r)).add (b.mul z)
 have j:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have R:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have B:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en O,G,o,s,add_assoc]
  have V:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[B,s];omega)
  rw[R,natDegree_add_eq_left_of_natDegree_lt V,B]
 have F:S.J*E+S.e*q≠0:=by intro Q;rw[Q,natDegree_zero] at j;omega
 exact⟨T,A,y,⟨q,g,z,pt,rd,G.le⟩,⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,o,s],k⟩,⟨_,F,j,n⟩⟩
lemma uxX.skip{u v:ℕ}(a:uxX S P r h η w u)(k:ℕ)(c:u<v)
  (b: ∀ i:ℕ,k < i->i<v -> ¬P∣i/\¬∃ j,i=2^j):
  uxX S P r h η w k:=by
 obtain⟨q,g,z,pt,rd,dg⟩:=a
 exact⟨q,g,z,pt,rd,pt.skip k v (by omega) b⟩
end
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
private def bxQ:List BF64:=[iU 9189679522729037190,iU 9095027375779743277,iU 3835939462963569642]
private lemma hi6:acv η 5 bxQ (linear η FY)=1:=by
 rw[ui0,show dot 5 bxQ FY=1 by decide+kernel,map_one]
private lemma ny5:acv η 5 bxQ ((linear η Ih)^(2^0))=0:=by
 rw[ujc,ui0,show dot 5 bxQ (shift 0 Ih)=0 by decide+kernel,map_zero]
private lemma ny6:acv η 5 bxQ ((linear η Ih)^(2^1))=0:=by
 rw[ujc,ui0,show dot 5 bxQ (shift 1 Ih)=0 by decide+kernel,map_zero]
private def iae:List BF64:=[iU 1337159863974963634,iU 16724387586854035051]
private lemma nwU:acv η 6 iae (linear η FY)=1:=by
 rw[ui0,show dot 6 iae FY=1 by decide+kernel,map_one]
private lemma nRM:acv η 6 iae ((linear η Ih)^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 iae (shift 0 Ih)=0 by decide+kernel,map_zero]
private def dtQ:List BF64:=[iU 1023422884874218265,iU 9407229660284169416,iU 7806951999081927768,iU 2382128017496103213]
private lemma hi7:acv η 5 dtQ (linear η Os)=1:=by
 rw[ui0,show dot 5 dtQ Os=1 by decide+kernel,map_one]
private lemma ny7:acv η 5 dtQ ((linear η Qm)^(2^0))=0:=by
 rw[ujc,ui0,show dot 5 dtQ (shift 0 Qm)=0 by decide+kernel,map_zero]
private lemma ny8:acv η 5 dtQ ((linear η Qm)^(2^1))=0:=by
 rw[ujc,ui0,show dot 5 dtQ (shift 1 Qm)=0 by decide+kernel,map_zero]
private lemma ny9:acv η 5 dtQ ((linear η Qm)^(2^2))=0:=by
 rw[ujc,ui0,show dot 5 dtQ (shift 2 Qm)=0 by decide+kernel,map_zero]
lemma dN0(f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  {d c:ℕ}(n:S.e.natDegree=d)(k:d+max d p.natDegree<=c)(o:p.natDegree<32)
  (dt:S.U.natDegree=256*S.e.natDegree+4096):
  ∃ V:ℕ,32<=V/\(V<=3840\/4352<=V/\V<=7936)/\abG S 1 (2*256) c (d+2*(256*d)) V:=by
 have s:(linear η FY).natDegree<=8192:=ujC η FY 13 (by decide)
 have t:=f.mHE (ueW η FY) s (hi6 η) 2
 have j:=f.ehw (ueW η Ih) dt 1 (by decide)
  (ny6 η) 7936 t (by decide) (by decide) (by
   intro m g b
   exact⟨by lia,axy 12 m (by omega) b⟩)
 by_cases q:uxX S 256 2 (linear η FY) η bxQ 4096
 ·have h:=f.ehw (ueW η Ih) dt 0 (by decide)
   (ny5 η) 3840 q (by decide) (by decide) (by
    intro m g b
    exact⟨by lia,axy 11 m (by omega) b⟩)
  obtain⟨V,l,u,_,a⟩:=f.eeJ n k o (by decide) h
  exact⟨V,l,Or.inl u,a⟩
 obtain⟨V,l,u,off,a⟩:=f.eeJ n k o (by decide) j
 refine⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! r
 exact q (off.skip 4096 r (by
  intro m g b
  exact⟨by lia,axy 12 m g (by omega)⟩))
lemma hS5(f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  {d c:ℕ}(h:S.e.natDegree=d)(g:d+max d p.natDegree<=c)(n:p.natDegree<64)
  (dt:S.U.natDegree=256*S.e.natDegree+8192):
  ∃ V:ℕ,64<=V/\V<=7936/\abG S 1 256 c (d+256*d) V:=by
 have j:(linear η FY).natDegree<=8192:=ujC η FY 13 (by decide)
 have o:=f.start (ueW η FY) j (nwU η) 1
 have b:=f.reduce (ueW η Ih) dt 0 (by decide)
  (nRM η) 7936 o (by decide) (by decide) (by
   intro m q k
   exact⟨by omega,axy 12 m (by omega) k⟩)
 simpa using (show ∃ V:ℕ,64<=V/\V<=7936/\abG S 1 (1*256) c (d+1*(256*d)) V from by
  obtain⟨V,l,u,_,a⟩:=f.finish h g n (by decide) b
  exact⟨V,l,u,a⟩)
private lemma k3N{x y u v n:ℕ}(a:u<n)(b:v<n)
  (c:x*n+u=y*n+v):x=y/\u=v:=by
 have e:x=y:=by
  rcases lt_trichotomy x y with l|e|g
  ·have h:=Nat.mul_le_mul_right n (show x+1<=y by omega)
   rw[Nat.add_mul,one_mul] at h
   omega
  ·exact e
  have h:=Nat.mul_le_mul_right n (show y+1<=x by omega)
  rw[Nat.add_mul,one_mul] at h
  omega
 rw[e] at c
 exact⟨e,by omega⟩
private lemma hZh{m n l k D T V:ℕ}
  (s₁:k<V)(s₂:l*V+k<T)(b:n*T+l*V+k<D):
  Function.Injective (fun z:Fin (m+1)×Fin (n+1)×Fin (l+1)×Fin (k+1) =>
   z.1.val*D+z.2.1.val*T+z.2.2.1.val*V+z.2.2.2.val):=by
 rintro⟨i,j,a,x⟩ ⟨i',j',a',x'⟩ eq
 dsimp only at eq
 have e:=Nat.mul_le_mul_right V (show a.val<=l by omega)
 have c:=Nat.mul_le_mul_right V (show a'.val<=l by omega)
 have f:=Nat.mul_le_mul_right T (show j.val<=n by omega)
 have d:=Nat.mul_le_mul_right T (show j'.val<=n by omega)
 simp only[Nat.add_assoc] at eq
 obtain⟨ei,ej⟩:=k3N (by omega) (by omega) eq
 obtain⟨ej,ea⟩:=k3N (by omega) (by omega) ej
 obtain⟨ea,ex⟩:=k3N (by omega) (by omega) ea
 ext<;>dsimp only<;>omega
lemma lKc(f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  (limit:S.U.natDegree<=6528):Pb S ((3*S.U.natDegree+11880-64*S.e.natDegree)/6):=by
 have t:=f.top
 have j:S.e.natDegree+max S.e.natDegree p.natDegree<=50:=by omega
 by_cases l:S.U.natDegree=256*S.e.natDegree+128
 ·obtain⟨u,v⟩:=f.ae1 rfl l j
  apply FU u v (flat S) 7 63 0 127 137 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=128) (p:=64) (q:=1) (by decide) (by decide) (by decide)
  ·omega
  ·decide
 by_cases d:S.U.natDegree=256*S.e.natDegree+4096
 ·by_cases k:3<=S.e.natDegree
  ·let c:=S.e.natDegree+p.natDegree
   apply f.cPN c (3*c) _ (by unfold c;omega) (by unfold c;omega)
    (by rw[f.jd];unfold c;omega) (by decide) (by rw[f.jd];unfold c;omega) (by omega)
  have b:S.e.natDegree+max S.e.natDegree p.natDegree<=20:=by omega
  obtain⟨u,v⟩:=f.ae1 rfl d b
  obtain⟨V,lV,uV,w⟩:=dN0 η f rfl b (by omega) d
  by_cases o:V<=255
  ·apply FU u v w 1 1 5 31 5 _ (by decide) (by rw[f.len];decide)
    (hZh (by omega) (by omega) (by omega)) (by omega) (by decide)
  apply FU u v w 1 1 1 255 6 _ (by decide)
   (by rw[f.len];decide)
  ·exact fOa (M:=4096) (p:=2) (q:=1) (by decide) (by decide) (by decide) (by omega) (by omega)
  ·omega
  ·decide
 let a:=S.U.natDegree-256*S.e.natDegree
 have h:S.U.natDegree=256*S.e.natDegree+a:=by unfold a;omega
 have n:256<=a:=by omega
 have m:2*a<=7680\/8704<=2*a:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl h j
 apply FU u v (flat S) 1 2 0 255 5 _ (by decide)
  (by rw[f.len];decide)
 ·exact ntP n (by omega) m
 ·omega
 ·decide
lemma lKb(f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  (n:8192<=S.U.natDegree)(m:S.U.natDegree<9216):Pb S ((8900+S.U.natDegree)/3):=by
 have t:=f.top
 have h:S.e.natDegree+max S.e.natDegree p.natDegree<=70:=by omega
 by_cases j:S.U.natDegree=256*S.e.natDegree+128
 ·obtain⟨u,v⟩:=f.ae1 rfl j h
  apply FU u v (flat S) 7 63 0 127 106 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=128) (p:=64) (q:=1) (by decide) (by decide) (by decide)
  ·omega
  ·decide
 by_cases c:S.U.natDegree=256*S.e.natDegree+8192
 ·have b:S.e.natDegree+max S.e.natDegree p.natDegree<=38:=by omega
  obtain⟨u,v⟩:=f.ae1 rfl c b
  obtain⟨V,lV,uV,w⟩:=hS5 η f rfl b (by omega) c
  by_cases o:V<=255
  ·apply FU u v w 1 0 2 63 2 _ (by decide) (by rw[f.len];decide)
    (hZh (by omega) (by omega) (by omega)) (by omega) (by decide)
  apply FU u (flat S) w 1 0 1 255 3 _ (by decide)
   (by rw[f.len];decide)
  ·exact fOa (M:=8192) (p:=1) (q:=0) (by decide) (by decide) (by decide) (by omega) (by omega)
  ·omega
  ·decide
 let a:=S.U.natDegree-256*S.e.natDegree
 have d:S.U.natDegree=256*S.e.natDegree+a:=by unfold a;omega
 have k:256<=a:=by omega
 have l:a<=7936\/8448<=a:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl d h
 apply FU u v (flat S) 1 1 0 210 3 _ (by decide)
  (by rw[f.len];decide)
 ·exact izH (by omega) (by decide) (by omega)
 ·omega
 ·decide
local notation "Lo" => (linear η Qm)
local notation "Hi" => (linear η Os)
private def w7:List BF64:=[iU 3749696054181710260,iU 7573532065838105382,iU 12873321131225831073]
private lemma wH7:acv η 6 w7 Hi=1:=by
 rw[ui0,show dot 6 w7 Os=1 by decide+kernel,map_one]
private lemma nak:acv η 6 w7 (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 0 Qm)=0 by decide+kernel,map_zero]
private lemma nzl:acv η 6 w7 (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 1 Qm)=0 by decide+kernel,map_zero]
private lemma nWr(f:Frame S 512 4096 Hi Lo p){d c:ℕ}
  (n:S.e.natDegree=d)(k:d+max d p.natDegree<=c)(o:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):
  ∃ V:ℕ,64<=V/\(V<=1536\/2560<=V/\V<=3584)/\abG S 1 (2*512) c (d+2*(512*d)) V:=by
 have s:(Hi).natDegree<=4096:=ujC η Os 12 (by decide)
 have t:=f.start (ueW η Os) s (wH7 η) 2
 have j:=f.reduce (ueW η Qm) dt 1 (by decide)
  (nzl η) 3584 t (by decide) (by decide) (by
   intro m g b
   exact⟨by omega,axy 11 m (by omega) b⟩)
 by_cases q:Offset S 512 2 Hi η w7 2048
 ·have h:=f.reduce (ueW η Qm) dt 0 (by decide)
    (nak η) 1536 q (by decide) (by decide) (by
     intro m g b
     exact⟨by omega,axy 10 m (by omega) b⟩)
  obtain⟨V,l,u,_,a⟩:=f.finish n k o (by decide) h
  exact⟨V,l,Or.inl u,a⟩
 obtain⟨V,l,u,off,a⟩:=f.finish n k o (by decide) j
 refine⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! r
 exact q (off.skip 2048 r (by
  intro m g b
  exact⟨by omega,axy 11 m g (by omega)⟩))
lemma hS6(f:Frame S 512 4096 Hi Lo p){d c:ℕ}
  (h:S.e.natDegree=d)(g:d+max d p.natDegree<=c)(n:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):
  ∃ V:ℕ,64<=V/\V<=3584/\abG S 1 (1*512) c (d+1*(512*d)) V:=by
 have j:(Hi).natDegree<=4096:=ujC η Os 12 (by decide)
 have o:=f.start (ueW η Os) j (wH7 η) 1
 have b:=f.reduce (ueW η Qm) dt 0 (by decide)
  (nak η) 3584 o (by decide) (by decide) (by
   intro m q k
   exact⟨by omega,axy 11 m (by omega) k⟩)
 obtain⟨V,l,u,_,a⟩:=f.finish h g n (by decide) b
 exact⟨V,l,by omega,a⟩
private lemma nWj(f:Frame S 512 4096 Hi Lo p)
  (dt:S.U.natDegree=512*S.e.natDegree+1024):
  uxX S 512 4 Hi η dtQ 2048:=by
 have g:(Hi).natDegree<=4096:=ujC η Os 12 (by decide)
 have a:Pattern 2048 (denom S 4) (denom S 4*Hi) Hi:=by
  rw[denom,f.len,<-pow_mul]
  exact fuA S.e Hi 11 (ueW η Os)
 have b:Pattern 2048 (denom S 4) (LS S 4 (2^2)) (Lo^(2^2)):=by
  have e:LS S 4 (2^2)=denom S 4*Lo^(2^2)+p^(2^11):=by
   rw[LS,show 4-2^2=0 by decide,pow_zero,one_mul,f.eu,add_pow_char_pow _ _ 2,
    mul_pow,denom,<-pow_mul p,f.len,mul_comm (Lo^(2^2))]
   rfl
  rw[e]
  have d:Pattern 2048 (denom S 4) (p^(2^11)) 0:=by
   refine⟨fun i _ k=>False.elim (k (coeff_zero _)),?_⟩
   intro i l
   rw[coeff_zero,mul_zero]
   apply a5k
   rw[bhP,f.len]
   omega
  have c:Pattern 2048 (denom S 4) (denom S 4*Lo^(2^2)) (Lo^(2^2)):=by
   rw[denom,f.len,<-pow_mul]
   exact fuA S.e _ 11 ((ueW η Qm).ad4 2)
  simpa only[add_zero] using c.add d
 obtain⟨z,u⟩:=a.cancel b 2048 4096
  (natDegree_mul_le.trans (Nat.add_le_add_left g _)) (f.cTF dt (by decide))
  (by decide) (by intro m j h;exact⟨by omega,axy 11 m j h⟩)
 refine⟨C z*LS S 4 (2^2),Hi+C z*(Lo^(2^2)),(f.cuM (by decide)).scale z,
  (f.pattern (ueW η Os) 4).add ((f.bYU (ueW η Qm) 2 4 (by decide)).scale z),?_,u⟩
 rw[awk,hi7,auM,ny9,mul_zero,add_zero]
private lemma nWq(f:Frame S 512 4096 Hi Lo p)
  (h:S.e.natDegree=0)(dt:S.U.natDegree=512*S.e.natDegree+1024):
  ∃ V:ℕ,32<=V/\(V<=512\/V=1536)/\abG S 1 (4*512) 2 (0+4*(512*0)) V:=by
 have t:=f.top
 have g:0+max 0 p.natDegree<=2:=by omega
 have j:p.natDegree<32:=by omega
 have n:=nWj η f dt
 have d:=f.ehw (ueW η Qm) dt 1 (by decide)
  (ny8 η) 1536 n (by decide) (by decide) (by
   intro m b a
   exact⟨by omega,axy 10 m (by omega) a⟩)
 by_cases k:uxX S 512 4 Hi η dtQ 1024
 ·have c:=f.ehw (ueW η Qm) dt 0 (by decide)
    (ny7 η) 512 k (by decide) (by decide) (by
     intro m b a
     exact⟨by omega,axy 9 m b a⟩)
  obtain⟨V,l,u,_,ax⟩:=f.eeJ h g j (by decide) c
  exact⟨V,l,Or.inl u,ax⟩
 obtain⟨V,l,u,off,ax⟩:=f.eeJ h g j (by decide) d
 refine⟨V,l,Or.inr ?_,ax⟩
 by_contra! o
 exact k (off.skip 1024 (show V<1536 by omega) (by
  intro m b a
  exact⟨by omega,axy 10 m b (by omega)⟩))
lemma unp(f:Frame S 512 4096 Hi Lo p)(M:ℕ)
  (s:S.U.natDegree<=4352/\S.U.natDegree+680<=2*M+1 \/
    4608<=S.U.natDegree/\S.U.natDegree<5376/\S.U.natDegree+520<=2*M+1):Pb S M:=by
 have t:=f.top
 by_cases o:S.U.natDegree=512*S.e.natDegree+256
 ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=18:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl o a
  apply FU u v (flat S) 2 15 0 255 42 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=256) (p:=16) (q:=1) (by decide) (by decide) (by decide)
  ·lia
  ·decide
 by_cases r:S.U.natDegree=512*S.e.natDegree+512
 ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=19:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl r a
  apply FU u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=512) (p:=8) (q:=1) (by decide) (by decide) (by decide)
  ·lia
  ·decide
 by_cases b:S.U.natDegree=512*S.e.natDegree+1024
 ·by_cases zero:S.e.natDegree=0
  ·have a:0+max 0 p.natDegree<=2:=by lia
   obtain⟨u,v⟩:=f.ae1 zero (show S.U.natDegree=512*0+1024 by lia) a
   obtain⟨V,lV,uV,w⟩:=nWq η f zero b
   apply FU u v w 2 3 1 31 20 _ (by decide)
    (by rw[f.len];decide)
   ·exact fOa (M:=1024) (p:=4) (q:=1) (by decide) (by decide) (by decide) (by omega) (by omega)
   ·lia
   ·decide
  by_cases y:S.e.natDegree=1
  ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by lia
   obtain⟨u,v⟩:=f.ae1 rfl b a
   apply FU u v (flat S) 7 3 0 1023 31 _ (by decide)
    (by rw[f.len];decide)
   ·exact b1f (g:=1024) (p:=4) (q:=1) (by decide) (by decide) (by decide)
   ·lia
   ·decide
  have a:S.e.natDegree+max S.e.natDegree p.natDegree<=18:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl b a
  apply FU u v (flat S) 3 3 0 1023 15 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=1024) (p:=4) (q:=1) (by decide) (by decide) (by decide)
  ·lia
  ·decide
 by_cases h:S.U.natDegree=512*S.e.natDegree+1536
 ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=17:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl h a
  apply FU u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=512) (p:=8) (q:=3) (by decide) (by decide) (by decide)
  ·lia
  ·decide
 by_cases c:S.U.natDegree=512*S.e.natDegree+2048
 ·by_cases x:4<=S.e.natDegree
  ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=16:=by lia
   obtain⟨u,v⟩:=f.ae1 rfl c a
   apply FU u v (flat S) 7 1 0 2047 15 _ (by decide)
    (by rw[f.len];decide)
   ·exact b1f (g:=2048) (p:=2) (q:=1) (by decide) (by decide) (by decide)
   ·lia
   ·decide
  have a:S.e.natDegree+max S.e.natDegree p.natDegree<=10:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl c a
  obtain⟨V,lV,uV,w⟩:=nWr η f rfl a (by lia) c
  by_cases z:V<=511
  ·apply FU u v w 1 1 3 63 9 _ (by decide) (by rw[f.len];decide)
    (hZh (by lia) (by lia) (by lia)) (by lia) (by decide)
  apply FU u v w 2 1 1 511 11 _ (by decide)
   (by rw[f.len];decide)
  ·exact fOa (M:=2048) (p:=2) (q:=1) (by decide) (by decide) (by decide) (by omega) (by omega)
  ·lia
  ·decide
 by_cases j:S.U.natDegree=512*S.e.natDegree+2560
 ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=15:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl j a
  apply FU u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=512) (p:=8) (q:=5) (by decide) (by decide) (by decide)
  ·lia
  ·decide
 by_cases k:S.U.natDegree=512*S.e.natDegree+3072
 ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=14:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl k a
  apply FU u v (flat S) 2 3 0 1023 11 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=1024) (p:=4) (q:=3) (by decide) (by decide) (by decide)
  ·lia
  ·decide
 by_cases l:S.U.natDegree=512*S.e.natDegree+3584
 ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=13:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl l a
  apply FU u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=512) (p:=8) (q:=7) (by decide) (by decide) (by decide)
  ·lia
  ·decide
 by_cases d:S.U.natDegree=512*S.e.natDegree+4096
 ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=12:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl d a
  obtain⟨V,lV,uV,w⟩:=hS6 η f rfl a (by lia) d
  by_cases z:V<=511
  ·apply FU u v w 1 0 4 63 5 _ (by decide) (by rw[f.len];decide)
    (hZh (by lia) (by lia) (by lia)) (by lia) (by decide)
  apply FU u v w 3 0 1 511 7 _ (by decide)
   (by rw[f.len];decide)
  ·exact fOa (M:=4096) (p:=1) (q:=1) (by decide) (by decide) (by decide) (by omega) (by omega)
  ·lia
  ·decide
 by_cases m:S.U.natDegree=512*S.e.natDegree+4608
 ·have a:S.e.natDegree+max S.e.natDegree p.natDegree<=11:=by lia
  obtain⟨u,v⟩:=f.ae1 rfl m a
  apply FU u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·exact b1f (g:=512) (p:=8) (q:=9) (by decide) (by decide) (by decide)
  ·lia
  ·decide
 have n:S.U.natDegree=512*S.e.natDegree+5120:=by lia
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=10:=by lia
 obtain⟨u,v⟩:=f.ae1 rfl n a
 apply FU u v (flat S) 2 3 0 1023 11 _ (by decide)
  (by rw[f.len];decide)
 ·exact b1f (g:=1024) (p:=4) (q:=5) (by decide) (by decide) (by decide)
 ·lia
 ·decide
end
end
end
section
set_option maxRecDepth 5300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{P D r:ℕ}{h l p:F[X]}
def ut6(S:Source F)(P r:ℕ)(h:F[X])(η:BF64 →+* F)
  (w:List BF64)(v:ℕ):Prop:=
 ∃ q g:F[X],GQ S 0 (r*S.ℓ) 0 q /\
  Pattern P (denom S r) (denom S r*h+q) g/\acv η 4 w g=1 /\
  (denom S r*h+q).natDegree<=(denom S r).natDegree+v
variable {η:BF64 →+* F}{w:List BF64}
lemma Frame.mHF(f:Frame S P D h l p)(sh:aa5 h)
  (a:h.natDegree<=D)(b:acv η 4 w h=1)(r:ℕ):ut6 S P r h η w D:=by
 have z:GQ S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.bF1 r).scale 0
 refine⟨0,h,z,by simpa using f.pattern sh r,b,?_⟩
 rw[add_zero]
 exact natDegree_mul_le.trans (Nat.add_le_add_left a _)
lemma Frame.fuH(f:Frame S P D h l p)(s:aa5 l){T v:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T)(i:ℕ)(c:2^i<=r)
  (b:acv η 4 w (l^(2^i))=0)
  (u:ℕ)(n:ut6 S P r h η w v)(t:v=2^i*T)(o:0< v)
  (k: ∀ m:ℕ,u < m->m<v -> ¬P∣m/\¬∃ j,m=2^j):
  ut6 S P r h η w u:=by
 obtain⟨q,g,z,pt,rd,d⟩:=n
 obtain⟨a,da⟩:=pt.cancel (f.bYU s i r c) u v d (by rw[t,f.cTF dt c]) o k
 let Q:=LS S r (2^i)
 refine⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.cuM c).scale a),?_,?_,?_⟩
 ·rw[<-add_assoc]
  exact pt.add ((f.bYU s i r c).scale a)
 ·rw[awk,rd,auM,b,mul_zero,add_zero]
 rw[<-add_assoc]
 exact da
end
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{P D r:ℕ}{h l p:F[X]}{η:BF64 →+* F}{w:List BF64}
lemma Frame.f8v(f:Frame S P D h l p){d c T:ℕ}{q:F[X]}
  (m:S.e.natDegree=d)(B:d+max d p.natDegree<=c)(C:p.natDegree<16)
  (A:16<=T)(z:GQ S 0 (r*S.ℓ) 0 q)
  (t:(denom S r*h+q).natDegree=(denom S r).natDegree+T):
  abG S 1 (r*P) c (d+r*(P*d)) T:=by
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=bOT S r f.en
 have n:E.natDegree=r*(P*d):=by unfold E;rw[bhP,f.len,m]
 change H.natDegree=E.natDegree+T at t
 have o:E.natDegree+16<=H.natDegree:=by omega
 have u:H≠0:=by intro z;rw[z,natDegree_zero] at o;omega
 obtain⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa [m])
 have g:GQ S 1 (r*P) c (S.e*E):=by
  simpa only[add_zero,zero_add,f.len] using b.mul (f.bF1 r)
 have j:GQ S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only[add_zero,zero_add,f.len] using (a.mul (f.bF1 r)).add (b.mul z)
 have k:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have w:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have s:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en u,t,m,n,add_assoc]
  have x:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[s,n];omega)
  rw[w,natDegree_add_eq_left_of_natDegree_lt x,s]
 have y:S.J*E+S.e*q≠0:=by intro v;rw[v,natDegree_zero] at k;omega
 exact⟨⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,m,n],g⟩,⟨_,y,k,j⟩⟩
lemma Frame.eeK(f:Frame S P D h l p){d c v:ℕ}
  (n:S.e.natDegree=d)(x:d+max d p.natDegree<=c)(G:p.natDegree<16)
  (len:2^(4+w.length)<=P)(b:ut6 S P r h η w v):
  ∃ T:ℕ,16<=T/\T<=v/\ut6 S P r h η w T/\abG S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain⟨q,g,z,pt,rd,dg⟩:=b
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=bOT S r f.en
 have J:E.natDegree=r*(P*d):=by unfold E;rw[bhP,f.len,n]
 have B:E.natDegree+16<=H.natDegree:=by
  by_contra! N
  have o:acv η 4 w g=acv η 4 w 0:=by
   apply aLq
   intro i A y
   have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) y).trans_le len
   have C: ¬P∣2^i:=fun u=>(not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have M:16<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) A
   have k:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have t:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ C).symm.trans k
   rw[coeff_zero]
   exact(mul_eq_zero.mp t).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,aJP] at o
  exact one_ne_zero o
 let T:=H.natDegree-E.natDegree
 have s:H.natDegree=E.natDegree+T:=by unfold T;omega
 have a:16<=T:=by omega
 have j:T<=v:=by change H.natDegree<=E.natDegree+v at dg;omega
 exact⟨T,a,j,⟨q,g,z,pt,rd,s.le⟩,f.f8v n x G a z s⟩
lemma ut6.skip{u v:ℕ}(a:ut6 S P r h η w u)(k:ℕ)(c:u<v)
  (b: ∀ i:ℕ,k < i->i<v -> ¬P∣i/\¬∃ j,i=2^j):
  ut6 S P r h η w k:=by
 obtain⟨q,g,z,pt,rd,dg⟩:=a
 exact⟨q,g,z,pt,rd,pt.skip k v (by omega) b⟩
end
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Lo" => (linear η Ih)
local notation "Hi" => (linear η FY)
private def cqs:List BF64:=[iU 10791671675667486613,iU 15333871742774600047,
 iU 4559076489600499328,iU 13685908500578007561]
private lemma nRh:acv η 4 cqs Hi=1:=by
 rw[ui0,show dot 4 cqs FY=1 by decide+kernel,map_one]
private lemma nw1:acv η 4 cqs (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 4 cqs (shift 0 Ih)=0 by decide+kernel,map_zero]
private lemma nw3:acv η 4 cqs (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 4 cqs (shift 1 Ih)=0 by decide+kernel,map_zero]
private lemma nw4:acv η 4 cqs (Lo^(2^2))=0:=by
 rw[ujc,ui0,show dot 4 cqs (shift 2 Ih)=0 by decide+kernel,map_zero]
private lemma nWk(f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048):
  ∃ w:F[X],LS S 4 3=(S.e*p^3)^256+w /\
   w.natDegree=(denom S 4).natDegree+4224:=by
 let a:=S.e^S.ℓ
 let b:=p^S.ℓ
 let c:=a*b*(Lo*a)^2
 refine⟨LS S 4 2*Lo+c,?_,?_⟩
 ·have l:S.U^2=(Lo*a)^2+b^2:=by rw[f.eu,add_pow_char _ _ 2]
  have d:(S.e*p^3)^256=a*b^3:=by
   unfold a b
   rw[f.len,mul_pow,<-pow_mul,<-pow_mul,show 3*256=256*3 by decide]
  rw[d,LS,LS,show 4-3=1 by decide,pow_one,show 4-2=2 by decide,
   pow_succ S.U 2,l,f.eu]
  change a*((((Lo*a)^2+b^2)*(Lo*a+b)))=a*b^3+(a^2*((Lo*a)^2+b^2)*Lo+c)
  unfold c
  ring
 have g:(Lo).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have k:Lo≠0:=by intro e;rw[e,natDegree_zero] at g;omega
 have h:(LS S 4 2).natDegree=(denom S 4).natDegree+4096:=
  f.cTF dt (by decide)
 have j:LS S 4 2≠0:=by intro e;rw[e,natDegree_zero] at h;omega
 have left:(LS S 4 2*Lo).natDegree=(denom S 4).natDegree+4224:=by
  rw[natDegree_mul j k,g,h]
 have right:c.natDegree<(denom S 4).natDegree+4224:=by
  have t:=f.top
  have n:a.natDegree=256*S.e.natDegree:=by unfold a;rw[natDegree_pow,f.len]
  have o:b.natDegree=256*p.natDegree:=by unfold b;rw[natDegree_pow,f.len]
  have m:(a*b).natDegree<=a.natDegree+b.natDegree:=natDegree_mul_le
  have q:(Lo*a).natDegree<=128+a.natDegree:=natDegree_mul_le.trans (by rw[g])
  unfold c
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow,bhP,f.len]
  omega
 rw[natDegree_add_eq_left_of_natDegree_lt (right.trans_eq left.symm),left]
private lemma nUb(f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048)(d:S.e.natDegree<=1)
  (k:ut6 S 256 4 Hi η cqs 6144)(D:¬ut6 S 256 4 Hi η cqs 5888):
  ∃ V:ℕ,4224<=V/\V<=5888/\abG S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 obtain⟨q,g,z,pt,rd,dg⟩:=k
 let E:=denom S 4
 let P:=(S.e*p^3)^256
 let H:=E*Hi+q
 have t:=f.top
 have o:p.natDegree=S.e.natDegree+8:=by omega
 have G:p≠0:=by intro e;rw[e,natDegree_zero] at o;omega
 have s:P.natDegree=E.natDegree+6144:=by
  unfold P E
  rw[natDegree_pow,natDegree_mul f.en (pow_ne_zero _ G),natDegree_pow,o,bhP,f.len]
  omega
 have j:Pattern 256 E P 0:=by
  refine⟨fun i _ h=>False.elim (h (coeff_zero _)),?_⟩
  intro i O
  rw[coeff_zero,mul_zero]
  apply a5k (S.e*p^3) 8
  unfold E
  rw[bhP,f.len]
  omega
 obtain⟨a,ad⟩:=pt.cancel j 5888 6144 dg s (by decide)
  (by intro i N M;exact⟨by omega,axy 12 i (by omega) (by omega)⟩)
 have r:a≠0:=by
  intro u
  apply D
  refine⟨q,g,z,pt,rd,?_⟩
  simpa only[u,map_zero,zero_mul,add_zero] using ad
 obtain⟨w,eq,wd⟩:=nWk η f dt
 let W:=H+C a*P
 let Q:=q+C a*LS S 4 3
 let A:=E*Hi+Q
 have m:A=W+C a*w:=by
  unfold A Q W H P
  rw[eq,mul_add]
  abel
 have b:(C a*w).natDegree=E.natDegree+4224:=by rw[natDegree_C_mul r,wd]
 have B:W.natDegree≠E.natDegree+4224:=by
  intro x
  exact axy 12 4224 (by decide) (by decide)
   ((pt.add (j.scale a)).degree 4224 x (by decide) (by decide))
 have y:E.natDegree+4224<=A.natDegree:=by
  rw[m]
  rcases lt_or_gt_of_ne B with J|n
  ·rw[natDegree_add_eq_right_of_natDegree_lt (J.trans_eq b.symm),b]
  rw[natDegree_add_eq_left_of_natDegree_lt (b.trans_lt n)]
  exact n.le
 have l:A.natDegree<=E.natDegree+5888:=by
  rw[m]
  exact(natDegree_add_le _ _).trans (max_le ad (by rw[b];omega))
 have c:GQ S 0 (4*S.ℓ) 0 Q:=z.add ((f.cuM (by decide)).scale a)
 let V:=A.natDegree-E.natDegree
 have v:A.natDegree=E.natDegree+V:=by unfold V;omega
 exact⟨V,by omega,by omega,f.f8v rfl (by omega) (by omega) (by omega) c v⟩
private lemma acg(f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048)(d:S.e.natDegree<=1):
  ∃ V:ℕ,16<=V/\(V<=1792\/2304<=V/\V<=3840\/4224<=V/\V<=5888\/6400<=V/\V<=7936)/\
   abG S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 have t:=f.top
 have n:S.e.natDegree+max S.e.natDegree p.natDegree<=10:=by lia
 have o:p.natDegree<16:=by lia
 have w:(Hi).natDegree<=8192:=ujC η FY 13 (by decide)
 have x:=f.mHF (ueW η FY) w (nRh η) 4
 have s:=f.fuH (ueW η Ih) dt 2 (by decide)
  (nw4 η) 7936 x (by decide) (by decide) (by
   intro m h g
   exact⟨by lia,axy 12 m (by omega) g⟩)
 by_cases k:ut6 S 256 4 Hi η cqs 4096
 ·have r:=f.fuH (ueW η Ih) dt 1 (by decide)
   (nw3 η) 3840 k (by decide) (by decide) (by
    intro m h g
    exact⟨by lia,axy 11 m (by omega) g⟩)
  by_cases v:ut6 S 256 4 Hi η cqs 2048
  ·have q:=f.fuH (ueW η Ih) dt 0 (by decide)
    (nw1 η) 1792 v (by decide) (by decide) (by
     intro m h g
     exact⟨by lia,axy 10 m (by omega) g⟩)
   obtain⟨V,l,u,_,a⟩:=f.eeK rfl n o (by decide) q
   exact⟨V,l,Or.inl u,a⟩
  obtain⟨V,l,u,off,a⟩:=f.eeK rfl n o (by decide) r
  refine⟨V,l,.inr (.inl ⟨?_,u⟩),a⟩
  by_contra! j
  exact v (off.skip 2048 j (by
   intro m h g
   exact⟨by lia,axy 11 m h (by omega)⟩))
 by_cases c:ut6 S 256 4 Hi η cqs 5888
 ·obtain⟨V,l,u,off,a⟩:=f.eeK rfl n o (by decide) c
  refine⟨V,l,.inr (.inr (.inl ⟨?_,u⟩)),a⟩
  by_contra! j
  exact k (off.skip 4096 j (by
   intro m h g
   exact⟨by lia,axy 12 m h (by omega)⟩))
 by_cases b:ut6 S 256 4 Hi η cqs 6144
 ·obtain⟨V,l,u,a⟩:=nUb η f dt d b c
  exact⟨V,by lia,.inr (.inr (.inl ⟨l,u⟩)),a⟩
 obtain⟨V,l,u,off,a⟩:=f.eeK rfl n o (by decide) s
 refine⟨V,l,.inr (.inr (.inr ⟨?_,u⟩)),a⟩
 by_contra! j
 exact b (off.skip 6144 j (by
  intro m h g
  exact⟨by lia,axy 12 m (by omega) (by omega)⟩))
