import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.hDL
open Polynomial LG sY BE
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
section Specialization
variable {K:Type*} [Field K] [CharP K 2]
private lemma nTv{d:K[X][X]}
  (r:d≠0)(l:(line d d.derivative).IsPrimitive):
  IsCoprime (d.map (algebraMap K[X] (FractionRing K[X])))
   (d.derivative.map (algebraMap K[X] (FractionRing K[X]))):=by
 let J:=FractionRing K[X]
 let j:=algebraMap K[X] J
 have n:Function.Injective j:=IsFractionRing.injective _ _
 apply EuclideanDomain.isCoprime_of_dvd
 ·exact fun h=>((Polynomial.map_ne_zero_iff n).mpr r) h.1
 intro p v w s t
 letI:NormalizedGCDMonoid K[X]:=Classical.choice inferInstance
 let P:=(IsLocalization.integerNormalization (nonZeroDivisors K[X]) p).primPart
 have o:P.map j∣p:=by
  obtain⟨c,cn,eq⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) p
  have m:j (c:K[X])≠0:=fun h=>(nonZeroDivisors.ne_zero cn) (n (h.trans (map_zero j).symm))
  rw[Algebra.smul_def,Polynomial.algebraMap_apply] at eq
  change (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p).map j =
    C (j c)*p at eq
  have a:=congrArg (Polynomial.map j)
   (eq_C_content_mul_primPart (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p))
  rw[eq,Polynomial.map_mul,Polynomial.map_C] at a
  have e:P.map j∣C (j c)*p:=by rw[a];exact dvd_mul_left _ _
  exact(isUnit_C.mpr (isUnit_iff_ne_zero.mpr m)).dvd_mul_left.mp e
 have b:P.IsPrimitive:=isPrimitive_primPart _
 have e:P∣d:=b.dvd_of_fraction_map_dvd_fraction_map (K:=J) (o.trans s)
 have f:P∣d.derivative:=b.dvd_of_fraction_map_dvd_fraction_map (K:=J) (o.trans t)
 have q:C P∣line d d.derivative:=by
  unfold line
  have g:C P∣C d:=_root_.map_dvd (C:K[X][X] →+* K[X][X][X]) e
  have k:C P∣C d.derivative:=_root_.map_dvd (C:K[X][X] →+* K[X][X][X]) f
  exact dvd_add (dvd_mul_of_dvd_left g _) k
 have u:IsUnit P:=(isPrimitive_iff_isUnit_of_C_dvd.mp l) P q
 exact v (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=K[X]) w u)
private lemma nVT{d:K[X][X]}
  (c:d≠0)(a:(line d d.derivative).IsPrimitive):
  resultant d d.derivative d.natDegree d.derivative.natDegree≠0:=by
 let j:=algebraMap K[X] (FractionRing K[X])
 have b:Function.Injective j:=IsFractionRing.injective _ _
 intro z
 have e:=congrArg j z
 rw[map_zero,<-resultant_map_map] at e
 rw[<-natDegree_map_eq_of_injective b d,<-natDegree_map_eq_of_injective b d.derivative] at e
 exact(resultant_eq_zero_iff.mp e).2 (nTv c a)
private lemma nUd(a d:K[X][X])(l:IsReduced a d)
  (z:K)(n:a.leadingCoeff.eval z≠0)(k:d.leadingCoeff.eval z≠0)
  (v:d.derivative.leadingCoeff.eval z≠0)
  (A:(resultant d d.derivative d.natDegree d.derivative.natDegree).eval z≠0):
  (denominator (a.map (evalRingHom z))).natDegree=d.natDegree:=by
 let j:=evalRingHom z
 let c:=a.map j
 let b:=d.map j
 have h:c≠0:=leadingCoeff_ne_zero.mp (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ n];exact n)
 have o:b≠0:=leadingCoeff_ne_zero.mp (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ k];exact k)
 have p:b.natDegree=d.natDegree:=natDegree_map_of_leadingCoeff_ne_zero j k
 have t:b.derivative.natDegree=d.derivative.natDegree:=by
  rw[derivative_map]
  exact natDegree_map_of_leadingCoeff_ne_zero j v
 have s:IsCoprime b b.derivative:=by
  by_contra w
  apply A
  change j (resultant d d.derivative d.natDegree d.derivative.natDegree)=0
  rw[<-resultant_map_map,<-p,<-t,<-derivative_map]
  exact resultant_eq_zero_iff.mpr ⟨Or.inl o,w⟩
 obtain⟨g,_,ga,gd⟩:=l.2.2
 have q:c=g.map j*b:=by simpa [c,b,Polynomial.map_mul] using congrArg (Polynomial.map j) ga
 have r:c.derivative=g.map j*b.derivative:=by
  simpa [c,b,derivative_map,Polynomial.map_mul] using congrArg (Polynomial.map j) gd
 have m:b*c.derivative=b.derivative*c:=by rw[r,q];ring
 obtain⟨pN,rel'⟩:=uta c h
 have e:denominator c*b.derivative=(denominator c).derivative*b:=by
  apply mul_left_cancel₀ h
  calc
   _=denominator c*(b*c.derivative):=by rw[m];ring
   _=_:=by linear_combination b*rel'
 have u:b∣denominator c:=s.dvd_of_dvd_mul_right (by rw[e];exact dvd_mul_left _ _)
 have x:=ueT c h
 have f:denominator c∣(denominator c).derivative*b:=by
  rw[<-e]
  exact dvd_mul_right _ _
 have y:denominator c∣b:=x.dvd_of_dvd_mul_left f
 exact(le_antisymm (natDegree_le_of_dvd y o) (natDegree_le_of_dvd u pN)).trans p
lemma mjY(a d:K[X][X])(J:a≠0)(c:IsReduced a d)
  (h:ℕ)(Q:∀ i,(a.coeff i).natDegree<=h)(w:∀ i,(d.coeff i).natDegree<=h):
  ∃ E:Finset K,E.card<=(2*d.natDegree+3)*h /\
   ∀ z∉E,a.map (evalRingHom z)≠0 /\
    (denominator (a.map (evalRingHom z))).natDegree=d.natDegree:=by
 classical
 have D:=Q a.natDegree
 rw[coeff_natDegree] at D
 have s:=leadingCoeff_ne_zero.mpr J
 by_cases zero:d.natDegree=0
 ·refine⟨a.leadingCoeff.roots.toFinset,
   (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (D.trans ?_)),?_⟩
  ·rw[zero]
   omega
  intro z A
  have t:a.leadingCoeff.eval z≠0:=fun B =>
   A (Multiset.mem_toFinset.mpr ((mem_roots s).mpr B))
  have f:a.map (evalRingHom z)≠0:=leadingCoeff_ne_zero.mp
   (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ t];exact t)
  have M:d.derivative=0:=by
   rw[eq_C_of_natDegree_eq_zero zero,derivative_C]
  obtain⟨g,gn,ga,gd⟩:=c.2.2
  have H:a.derivative=0:=by rw[gd,M,mul_zero]
  have L:(a.map (evalRingHom z)).derivative=0:=by simp[derivative_map,H]
  obtain⟨dn,rel⟩:=uta _ f
  have v:(denominator (a.map (evalRingHom z))).derivative=0:=by
   rw[L,mul_zero,eq_comm,mul_eq_zero] at rel
   exact rel.resolve_right f
  have o:=ueT _ f
  rw[v,isCoprime_zero_right] at o
  exact⟨f,(natDegree_eq_zero_of_isUnit o).trans zero.symm⟩
 have u:d.derivative≠0:=by
  intro v
  have k:=(isPrimitive_iff_isUnit_of_C_dvd.mp c.2.1) d
  have O:C d∣line d d.derivative:=by simp only[v,line,Polynomial.C_0,add_zero,dvd_mul_right]
  exact zero (natDegree_eq_zero_of_isUnit (k O))
 let R:=resultant d d.derivative d.natDegree d.derivative.natDegree
 let F:=a.leadingCoeff*d.leadingCoeff*d.derivative.leadingCoeff*R
 have dn:=c.1
 have U:R≠0:=nVT dn c.2.1
 have P:F≠0:=
  mul_ne_zero (mul_ne_zero (mul_ne_zero s (leadingCoeff_ne_zero.mpr dn))
   (leadingCoeff_ne_zero.mpr u)) U
 have r (i:ℕ):(d.derivative.coeff i).natDegree<=h:=by
  rw[coeff_derivative]
  exact natDegree_mul_le.trans (by simp[natDegree_natCast];exact w _)
 have V:R.natDegree<=(2*d.natDegree)*h:=by
  have b (p:K[X][X])(hp:∀ i,(p.coeff i).natDegree<=h):
    ukp.wdegBi 0 p<=h:=by
   apply(ukp.uoe 0 h p).mpr
   intro j i T
   simpa only[Nat.mul_zero,Nat.add_zero] using (le_natDegree_of_ne_zero T).trans (hp j)
  have e:=ukp.urX 0 h h d.natDegree d.derivative.natDegree
   d d.derivative (b d w) (b d.derivative r) le_rfl le_rfl
  simp only[Nat.mul_zero,Nat.sub_zero] at e
  change R.natDegree<=d.derivative.natDegree*h+d.natDegree*h at e
  have N:d.derivative.natDegree<=d.natDegree:=(natDegree_derivative_le d).trans (Nat.sub_le _ _)
  have m:=Nat.mul_le_mul_right h N
  rw[two_mul,add_mul]
  omega
 have G:F.natDegree<=(2*d.natDegree+3)*h:=by
  have l:=w d.natDegree
  have S:=r d.derivative.natDegree
  rw[coeff_natDegree] at l S
  have x:=natDegree_mul_le (p:=a.leadingCoeff) (q:=d.leadingCoeff)
  have y:=natDegree_mul_le (p:=a.leadingCoeff*d.leadingCoeff) (q:=d.derivative.leadingCoeff)
  have z:=natDegree_mul_le (p:=a.leadingCoeff*d.leadingCoeff*d.derivative.leadingCoeff) (q:=R)
  change F.natDegree<=_ at z
  rw[add_mul]
  omega
 refine⟨F.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans G),?_⟩
 intro z A
 have n:F.eval z≠0:=fun B=>A (Multiset.mem_toFinset.mpr ((mem_roots P).mpr B))
 simp only[F,eval_mul,mul_ne_zero_iff] at n
 have t:a.map (evalRingHom z)≠0:=leadingCoeff_ne_zero.mp
  (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ n.1.1.1];exact n.1.1.1)
 exact⟨t,nUd a d c z n.1.1.1 n.1.1.2 n.1.2 n.2⟩
end Specialization
end ProximityPrize.SubmissionBinaryLower.hDL
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucZ ucK
open LG BE sY hDL
open ukA (uep)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma Hz.cN7{b c:I->K}{q:ℕ}{f:Model b c q}
  {z:K}{P:K[X]}{Az:Finset I}(n:Hz f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have a:n.D.f1.coeff 4=n.D.gj 2:=by simpa only[Fin.val_two] using n.D.ukh 2
 have d:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.aed]
  unfold lY.kA.f1
  rfl
 rw[<-a,d]
 simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
lemma eel(F:ContactPoly (Polynomial K))(q H k j a:ℕ)
  (height:mixed q F<=H):(((F.coeff k).coeff j).coeff a).natDegree<=H:=by
 by_cases zero:((F.coeff k).coeff j).coeff a=0
 ·simp[zero]
 ·have h:=(ujW q H F).mp height k j a zero
  exact(Nat.le_add_right _ _).trans h
private lemma nTA(t q:ℕ)(a:t<=434716):
  (2*t+3)*(106*q)<=100000000*q:=by
 rw[<-Nat.mul_assoc]
 exact Nat.mul_le_mul_right q (by omega:(2*t+3)*106<=100000000)
lemma dsG{j k:I->K}{q:ℕ}(f:Model j k q)
  (e:f.WF<=5677590)(height:mixed q f.F<106*q):
  ∃ (den:K[X][X])(E:Finset K),IsReduced ((f.F.coeff 1).coeff 4) den /\
   E.card<=100000000*q /\
   ∀ z∉E,∀ (P:K[X])(Az:Finset I),∀ d:Hz f z P Az,
    (denominator (d.D.gj 2)).natDegree=den.natDegree:=by
 let a:=(f.F.coeff 1).coeff 4
 have o:a≠0:=by
  change (f.F.coeff 1).coeff 4≠0
  rw[<-f.quartic,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  rw[<-f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain⟨g,d,gn,dn,_,ad,ae,prim⟩:=hJQ a o
 have c:IsReduced a d:=⟨dn,prim,g,gn,ad,ae⟩
 have b:=ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d c
 have h:d.natDegree<=434716:=by
  have w:=b.2.1
  rw[f.fw] at w
  change d.natDegree+4*1048575+(1048575-1)<=f.WF at w
  omega
 have l (i:ℕ):(a.coeff i).natDegree<=106*q:=eel f.F q _ 1 4 i height.le
 have m (i:ℕ):(d.coeff i).natDegree<=106*q:=by
  apply(uur d (106*q)).mp
  have u:=b.2.2
  omega
 obtain⟨E,ec,keep⟩:=mjY a d o c (106*q) l m
 refine⟨d,E,c,ec.trans (nTA _ _ h),?_⟩
 intro z p P Az n
 rw[n.cN7]
 exact(keep z p).2
lemma Hz.cqT{b c:I->K}{q:ℕ}{f:Model b c q}
  {z:K}{P:K[X]}{Az:Finset I}(n:Hz f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have a:n.D.f1.coeff 2=n.D.gj 1:=by simpa only[Fin.val_one] using n.D.ukh 1
 have d:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.aed]
  unfold lY.kA.f1
  rfl
 rw[<-a,d]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
def bl6{a b:I->K}{q:ℕ}(f:Model a b q)(z:K):Prop:=
 (((f.F.coeff 1).coeff 2).map (evalRingHom z)=0)->(f.F.coeff 1).coeff 2=0
lemma hS4{e g:I->K}{q:ℕ}(f:Model e g q)
  (height:mixed q f.F<=106*q):
  ∃ E:Finset K,E.card<=106*q/\∀ z∉E,bl6 f z:=by
 let b:=(f.F.coeff 1).coeff 2
 by_cases zero:b=0
 ·exact⟨∅,by simp,fun _ _ _=>zero⟩
 let E:=b.leadingCoeff.roots.toFinset
 have c:=eel f.F q (106*q) 1 2 b.natDegree height
 change (b.coeff b.natDegree).natDegree<=106*q at c
 rw[coeff_natDegree] at c
 refine⟨E,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans c),?_⟩
 intro z k a
 have j:b.leadingCoeff.eval z≠0:=fun h =>
  k (Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mpr zero)).mpr h))
 have d:(b.map (evalRingHom z)).leadingCoeff≠0:=by
  rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ j]
  exact j
 change b.map (evalRingHom z)=0 at a
 exact(d (by rw[a,leadingCoeff_zero])).elim
lemma Hz.caQ{b c:I->K}{q:ℕ}{f:Model b c q}
  {z:K}{P:K[X]}{Az:Finset I}(n:Hz f z P Az)
  (a:bl6 f z)(zero:n.D.gj 1=0):
  (f.F.coeff 1).coeff 2=0:=
 a (n.cqT.symm.trans zero)
end ProximityPrize.SubmissionBinaryLower.ucb
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open Fl (ji Ec)
open ubi ucZ lY
open ubx (A ufs)
open udD (G_val)
open LG BE sY
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
abbrev acH(q:ℕ):=2000000000*q
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucq ucZ
open uck ucz ucK ujb
open LA Sc ueK und
open Fa ufW
open ubl (wY)
open ubx (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private lemma nTr(F:ContactPoly (Polynomial K))(c:F.natDegree=1)
  (b:contactDeriv F=0):
  (F.coeff 1).derivative=0/\(F.coeff 0).derivative=KN (F.coeff 1):=by
 have d:F.coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 have z:KN (0:BiPoly (Polynomial K))=0:=by ext j a;simp[coeff_dXBi]
 constructor
 ·have h:=congrArg (fun g:ContactPoly (Polynomial K)=>g.coeff 2) b
  simpa [uhv,d,z] using h
 ·have h:=congrArg (fun g:ContactPoly (Polynomial K)=>g.coeff 1) b
  simp only[uhv,one_ne_zero,ite_false,Nat.sub_self,coeff_zero] at h
  linear_combination h-CharTwo.add_self_eq_zero (KN (F.coeff 1))
private lemma nUI{R:Type*} [CommRing R] [CharP R 2]
  (p:R[X])(dg:p.natDegree<=4)(b:p.derivative=0)(a:p.coeff 2=0):
  p=C (p.coeff 0)+C (p.coeff 4)*X^4:=by
 have first:p.coeff 1=0:=by
  have h:=congrArg (fun q:R[X]=>q.coeff 0) b
  simpa [coeff_derivative] using h
 have c:p.coeff 3=0:=by
  have h:=congrArg (fun q:R[X]=>q.coeff 2) b
  simpa only[coeff_derivative,show 2+1=3 by decide,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add,mul_one,coeff_zero] using h
 rw[C_mul_X_pow_eq_monomial]
 apply Polynomial.ext
 intro n
 by_cases d:n<=4
 ·interval_cases n<;>simp[first,c,a,coeff_monomial]
 ·simp[coeff_eq_zero_of_natDegree_lt (dg.trans_lt (by omega:4< n)),coeff_monomial,coeff_C,
   show n≠0 by omega,show n≠4 by omega,show 4≠n by omega]
private lemma flI(x:K)(y:K[X])(p:BiPoly (Polynomial K))
  (a:p=C (p.coeff 0)+C (p.coeff 4)*X^4):
  al1 x y p=
   C (((p.coeff 0).eval (C x))+((p.coeff 4).eval (C x))*y^4)+
   C ((p.coeff 4).eval (C x))*X^4:=by
 have t:(X+C y:K[X][X])^4=X^4+(C y)^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 calc
  al1 x y p=al1 x y (C (p.coeff 0)+C (p.coeff 4)*X^4):=
   congrArg (al1 x y) a
  _=_:=by
   unfold al1
   simp only[RingHom.comp_apply,coe_compRingHom,Polynomial.coe_mapRingHom,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.coe_evalRingHom,add_comp,mul_comp,C_comp,pow_comp,X_comp,t,map_mul,map_pow,map_add]
   ring
private lemma nVm(F:ContactPoly (Polynomial K))(x:K)(y:K[X])
  (c:F.natDegree=1)(f:contactDeriv F=0)
  (deg:(F.coeff 1).natDegree<=4)(g:(F.coeff 1).coeff 2=0):
  (al1 x y (F.coeff 0)).coeff 3=0:=by
 have l:=nTr F c f
 have d:=nUI (F.coeff 1) deg l.1 g
 have m:KN (F.coeff 1)=C ((KN (F.coeff 1)).coeff 0)+C ((KN (F.coeff 1)).coeff 4)*X^4:=by
  rw[C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro j
  simp only[coeff_dXBi]
  have h:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff j) d
  rw[C_mul_X_pow_eq_monomial] at h
  by_cases a:j=0
  ·subst j;simp
  by_cases b:j=4
  ·subst j;simp
  ·simp[a,b,show 4≠j from Ne.symm b] at h
   simp[h,coeff_C,a,b,show 4≠j from Ne.symm b]
 have k:(al1 x y (F.coeff 0)).derivative=al1 x y ((F.coeff 0).derivative):=by
  change (taylor y (GU (F.coeff 0) x)).derivative =
   taylor y (GU ((F.coeff 0).derivative) x)
  unfold GU
  rw[<-taylor_derivative,derivative_map]
 rw[l.2,flI x y _ m] at k
 have h (a b:K[X]):(C a+C b*X^4:K[X][X]).coeff 2=0:=by
  rw[coeff_add,coeff_C,ite_eq_right (by decide:(2:ℕ)≠0),coeff_C_mul_X_pow,
   ite_eq_right (by decide:(2:ℕ)≠4),zero_add]
 have e:=(congrArg (fun p:K[X][X]=>p.coeff 2) k).trans (h _ _)
 simpa [coeff_derivative,CharTwo.two_eq_zero] using e
lemma lNg{d m:I->K}{q H:ℕ}(f:Model d m q)
  (height:mixed q f.F<=H)(r:(f.F.coeff 1).coeff 2=0)(i:I)
  (p:f.k i=2)(b:exceptional f i):
  ∃ L:Nu K,L≠0/\Pl L 0 1 H /\
   (localized (BinaryIRSProfile.domain i) (linePow d m q i) f.fc).coeff 0=(X:Nu K)^4*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow d m q i
 let g:=al1 x y (f.F.coeff 0)
 obtain⟨A,ad,al,ae⟩:=bOM f i b
 have z:g.coeff 3=0:=nVm f.F x y f.slope f.invariant f.quartic.le r
 have o:g=X^3*A:=by simpa only[p] using ae
 rw[o,coeff_X_pow_mul',ite_eq_left le_rfl,show 3-3=0 by decide] at z
 obtain⟨L,Lf⟩:=X_dvd_iff.mpr z
 have s:L≠0:=by
  intro h
  have a:A=0:=by rw[Lf,h,mul_zero]
  exact leading_ne f i b (by rw[<-al,a,leadingCoeff_zero])
 have w:L.natDegree<=1:=by
  rw[Lf,natDegree_mul X_ne_zero s,natDegree_X,p] at ad
  omega
 have D (j:ℕ):(L.coeff j).natDegree<=H:=by
  have h:=u1F f i height b A ae (j+1)
  rw[Lf,coeff_X_mul] at h
  exact h
 let Q:Nu K:=L.map C
 have B:(localized x y f.fc).coeff 0=g.map C:=by
  have v:al1 x y (f.F.coeff 1)=0:=by
   change taylor y (GU (f.F.coeff 1) x)=0
   rw[show GU (f.F.coeff 1) x=0 from b,map_zero]
  change (localized x y f.fc).coeff 0=_
  rw[u2N,<-f.eq,u2M _ _ f.F f.slope.le,v,Polynomial.map_zero,zero_mul,add_zero]
 have eq:g=X^4*L:=by
  rw[o,Lf,<-mul_assoc,<-pow_succ]
 refine⟨Q,(Polynomial.map_ne_zero_iff C_injective).mpr s,?_,?_⟩
 ·have c (a j l:ℕ)(nz:c3 Q a j l≠0):a=0/\j<=1/\l<=H:=by
   have t:a=0:=by
    by_contra n
    apply nz
    simp[Q,c3,coeff_map,coeff_C,n]
   have u:(L.coeff j).coeff l≠0:=by
    simpa only[Q,c3,coeff_map,coeff_C_zero,t] using nz
   exact⟨t,(le_natDegree_of_ne_zero (fun h=>u (by rw[h,coeff_zero]))).trans w,
    (le_natDegree_of_ne_zero u).trans (D j)⟩
  exact⟨fun a j l e=>by simp[(c a j l e).1],
   fun a j l e=>by simpa using (c a j l e).2.1,
   fun a j l e=>by simpa using (c a j l e).2.2⟩
 ·change (localized x y f.fc).coeff 0=_
  rw[B,eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end ProximityPrize.SubmissionBinaryLower.uoj
namespace ProximityPrize.SubmissionBinaryLower.uld
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ucb
open udj (regular three)
open ueK (exceptional)
open MX (UL)
open udD (G_val)
open ucg (frg u7M)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def avd {a b:I->K}{q:ℕ}(f:Model a b q)(marks:Bool:=true):Finset I:=
 if marks then Finset.univ.filter (fun i=>f.k i=1/\exceptional f i) else ∅
lemma co7{b c:I->K}{q:ℕ}{f:Model b c q}{marks:Bool}
  {i:I}(a:i∈avd f marks):f.k i=1/\exceptional f i:=by
 unfold avd at a
 split_ifs at a
 ·exact(Finset.mem_filter.mp a).2
 ·simp at a
lemma upI{a b:I->K}{q:ℕ}{f:Model a b q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az):
  three f⊆Az:=by
 intro i c
 rw[<-d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp c).2)
lemma uz9{b c:I->K}{q:ℕ}{f:Model b c q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(cap:∀ i,f.k i<=3):
  G_val f.WF f.k Az=(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1)):=by
 have e:G_val f.WF f.k Az=G_val d.D.W_F d.D.k d.D.Az:=by rw[d.weight,d.orders,d.fitSet]
 rw[e,cbV]
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,<-Nat.cast_sum]
 have s:=frg d cap id
 have a:=d.D.u9z
 rw[d.fitSet] at a
 simp only[id_eq,zero_mul,zero_add,one_mul] at s
 rw[s,d.weight]
 push_cast
 have g:=u7M d cap
 omega
end ProximityPrize.SubmissionBinaryLower.uld
namespace ProximityPrize.SubmissionBinaryLower.uqb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ueK
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def cbT {a b:I->K}{q:ℕ}(f:Model a b q):Finset I:=
 Finset.univ.filter (fun i=>f.k i=1/\¬exceptional f i)
lemma mjt{d e:I->K}{q:ℕ}(f:Model d e q):
  (cbT f).card=ucg.count f.k 1-(uld.avd f).card:=by
 classical
 let a:=Finset.univ.filter (fun i:I=>f.k i=1)
 have h:=Finset.card_filter_add_card_filter_not (s:=a) (exceptional f)
 have b:a.filter (exceptional f)=uld.avd f:=by
  simp only[a,uld.avd,Bool.true_eq,ite_true,Finset.filter_filter]
 have c:a.filter (fun i => ¬exceptional f i)=cbT f:=by
  simp only[a,cbT,Finset.filter_filter]
 rw[b,c] at h
 change (uld.avd f).card+(cbT f).card=ucg.count f.k 1 at h
 omega
end ProximityPrize.SubmissionBinaryLower.uqb
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ucb
open ueK (exceptional)
open udj (regular three)
open MX (UL)
open udD (G_val)
open scoped BigOperators Classical
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Do where
 m:ℕ
 s:ℕ
 b:ℕ
 J:ℕ
 lI:ℕ
 seed:ℕ
 r:ℕ
 u:ℕ
 v:ℕ
 ag3:ℕ
def Do.base(p:Do):ℕ:=p.m-p.b
noncomputable def bhi {a b:I->K}{q:ℕ}(f:Model a b q):Finset I:=
 Finset.univ.filter fun i=>(f.k i=1\/f.k i=2)/\¬exceptional f i
noncomputable def bcq {a b:I->K}{q:ℕ}(f:Model a b q):Finset I:=
 Finset.univ.filter fun i=>(f.k i=1\/f.k i=2)/\exceptional f i
noncomputable def ex1 {a b:I->K}{q:ℕ}(f:Model a b q):Finset I:=
 Finset.univ.filter fun i=>f.k i=1/\exceptional f i
noncomputable def ex2 {a b:I->K}{q:ℕ}(f:Model a b q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\exceptional f i
noncomputable def abw {a c:I->K}{q:ℕ}(p:Do)(f:Model a c q)(i:I):ℕ:=
 if f.k i=1 then (if exceptional f i then p.u else p.r)
 else if f.k i=2 then (if exceptional f i then p.v else p.b) else 0
noncomputable def primary {a c:I->K}{q:ℕ}(p:Do)(f:Model a c q)(i:I):ℕ:=
 (p.base+(4-2*f.k i)*p.ag3)+abw p f i+(if f.k i=3 then p.b+p.lI else 0)
noncomputable def bcB {a b:I->K}{q:ℕ}(p:Do)(f:Model a b q)(i:I):ℕ:=
 primary p f i-(if f.k i=1 then p.s else 0)
noncomputable def aOW {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=1 then 4 else 1
noncomputable def cci {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=1 then 1 else 4
lemma l3d{c d:I->K}{q:ℕ}(p:Do)(f:Model c d q)(i:I)
  (n:abw p f i≠0):i∈bhi f\/i∈bcq f:=by
 have b:f.k i=1\/f.k i=2:=by
  by_contra h
  push_neg at h
  exact n (by simp[abw,h.1,h.2])
 by_cases a:exceptional f i
 ·exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,a⟩)
 ·exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,a⟩)
private lemma k37{J:Type} [Fintype J] [DecidableEq J](s:Finset J)(c:ℕ):
  (∑ i:J,if i∈s then c else 0)=c*s.card:=by
 classical
 rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,smul_eq_mul,mul_comm]
lemma dsr{g h:I->K}{q:ℕ}(p:Do)(l:p.r=0)(f:Model g h q)
  (cap:∀ i,f.k i<=3):
  (∑ i,abw p f i)=p.b*(regular f).card+p.u*(ex1 f).card+p.v*(ex2 f).card:=by
 have n (i:I):abw p f i=
   (if i∈regular f then p.b else 0)+(if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0):=by
  have d:i∈regular f↔f.k i=2/\¬exceptional f i:=by
   simp only[regular,Finset.mem_filter,Finset.mem_univ,true_and]
  have a:i∈ex1 f↔f.k i=1/\exceptional f i:=by
   simp only[ex1,Finset.mem_filter,Finset.mem_univ,true_and]
  have c:i∈ex2 f↔f.k i=2/\exceptional f i:=by
   simp only[ex2,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only[d,a,c]
  have o:=cap i
  by_cases j:f.k i=1
  ·by_cases e:exceptional f i<;>simp[abw,l,j,e]
  ·by_cases m:f.k i=2
   ·by_cases e:exceptional f i<;>simp[abw,l,j,m,e]
   ·simp[abw,l,j,m]
 calc
  (∑ i,abw p f i)
   = ∑ i,((if i∈regular f then p.b else 0)+(if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)):=
    Finset.sum_congr rfl fun i _=>n i
  _=(∑ i,if i∈regular f then p.b else 0)+(∑ i,if i∈ex1 f then p.u else 0) +
    (∑ i,if i∈ex2 f then p.v else 0):=by
    rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
  _=p.b*(regular f).card+p.u*(ex1 f).card+p.v*(ex2 f).card:=by
    rw[k37,k37,k37]
lemma lK1{h j:I->K}{q:ℕ}(p:Do)(n:p.r=0)(m:p.lI=0)
  (f:Model h j q)(cap:∀ i,f.k i<=3)(i:I):
  primary p f i=(p.base+(4-2*f.k i)*p.ag3)+(if i∈regular f then p.b else 0)+(if i∈three f then p.b else 0)+
   ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)):=by
 have d:i∈regular f↔f.k i=2/\¬exceptional f i:=by
  simp only[regular,Finset.mem_filter,Finset.mem_univ,true_and]
 have g:i∈three f↔f.k i=3:=by
  simp only[three,Finset.mem_filter,Finset.mem_univ,true_and]
 have a:i∈ex1 f↔f.k i=1/\exceptional f i:=by
  simp only[ex1,Finset.mem_filter,Finset.mem_univ,true_and]
 have c:i∈ex2 f↔f.k i=2/\exceptional f i:=by
  simp only[ex2,Finset.mem_filter,Finset.mem_univ,true_and]
 simp only[d,g,a,c]
 by_cases l:f.k i=1
 ·by_cases e:exceptional f i<;>simp[primary,abw,n,m,l,e,Nat.add_assoc]
 ·by_cases o:f.k i=2
  ·by_cases e:exceptional f i<;>simp[primary,abw,n,m,l,o,e,Nat.add_assoc]
  ·by_cases s:f.k i=3<;>simp[primary,abw,n,m,l,o,s,Nat.add_assoc]
private lemma nUh(base s k r t e l:ℕ)(b:k<=3)
  (a:UL (base+r+t+e) k s<=l+2*r):
  (2*(base:ℤ))+2*t+(s:ℤ)*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[UL] at a<;>omega
private lemma nWs{J:Type} [DecidableEq J](A B:Finset J)(a:B⊆A)(c:ℤ):
  (∑ i∈A,if i∈B then c else 0)=c*(B.card:ℤ):=by
 classical
 rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr a,
  Finset.sum_const,nsmul_eq_mul,mul_comm]
lemma dsA{e g:I->K}{q:ℕ}(p:Do)
  (a:p.lI=0)(n:p.r=0)
  {f:Model e g q}{z:K}{P:K[X]}{Az:Finset I}
  (d:Hz f z P Az)(cap:∀ i,f.k i<=3)(L:I->ℕ)
  (j:∀ i,UL (primary p f i) (f.k i) p.s<=L i+(if i∈regular f then 2*p.b else 0)):
  (2*((p.base:ℤ)+3*p.ag3))*Az.card+2*((p.b:ℤ)+2*p.ag3)*(three f).card+((p.s:ℤ)-2*p.ag3)*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=∑ i∈Az,(L i:ℤ):=by
 have c (i:I):
   (2*((p.base:ℤ)+3*p.ag3))+(if i∈three f then (2*((p.b:ℤ)+2*p.ag3)) else 0)+((p.s:ℤ)-2*p.ag3)*(2*(f.k i:ℤ)-1)<=L i:=by
  have l:=j i
  rw[lK1 p n a f cap i] at l
  have h:=nUh (p.base+(4-2*f.k i)*p.ag3) p.s (f.k i) (if i∈regular f then p.b else 0)
   (if i∈three f then p.b else 0)
   ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)) (L i) (cap i)
   (by simpa only[mul_ite,mul_zero] using l)
  have m:
    2*((p.base:ℤ)+3*p.ag3)+(if i∈three f then 2*((p.b:ℤ)+2*p.ag3) else 0)+
     ((p.s:ℤ)-2*p.ag3)*(2*(f.k i:ℤ)-1)=
    2*((p.base+(4-2*f.k i)*p.ag3:ℕ):ℤ)+2*((if i∈three f then p.b else 0:ℕ):ℤ)+
     (p.s:ℤ)*(2*(f.k i:ℤ)-1):=by
   have t:=cap i
   have o:i∈three f↔f.k i=3:=by simp[three]
   simp only[o]
   interval_cases v:f.k i<;>norm_num<;>ring
  exact m.trans_le h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>c i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  nWs Az (three f) (uld.upI d) (2*((p.b:ℤ)+2*p.ag3)),
  <- Finset.mul_sum] at h
 linarith only[h]
end ProximityPrize.SubmissionBinaryLower.uoj
namespace ProximityPrize.SubmissionBinaryLower.MX
section
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW (bGG)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
end
section
open Polynomial ubi ubw ucq
open ucK uck ucz
open scoped Classical BigOperators
variable {K:Type} [Field K] [CharP K 2]
variable {w W s q T:ℕ}
noncomputable def l43 (F:ContactPoly (Polynomial K)):
  afD K w W s q T→ₗ[K] BiPoly (Polynomial K) where
 toFun u:=resultant F (source q T u) 1 s
 map_add' u v:=by
  simp only[cbY,unr,coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  rw[cMh]
  simp only[unr,cC,coeff_C_mul,mul_assoc,<-Finset.mul_sum]
  rw[Algebra.smul_def];rfl
end
section
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
lemma lpP{w W WF s q T H J:ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(f:R->I)(ex:E->I)
  (c:Finset I)(d:ℕ)
  (k m b:I->ℕ)(br:R->ℕ)(be er:E->ℕ)
  (wk:∀ i∈c,∃ r,f r=i/\br r=d)
  (wr:∀ i,b i≠0 ->
   (∃ r:R,f r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wl:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wp:Irreducible F)(B:F.natDegree=1)(wo:contactDeriv F=0)
  (S:wdeg w F<=WF)(wv:w-1<=WF)
  (wb:(F.coeff 1).natDegree=4)
  (ws:∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wh:∀ r,k (f r)=2)
  (wj:∀ r,GU (F.coeff 1) (x (f r))≠0)
  (u:afD K w W s q T)(v:Aux K m k s 1 q T H)
  (A:K[X])(pn:A≠0)(wg:∀ i,A.eval (x i)≠0)(extra V:ℕ)
  (wz:W=V+extra*A.natDegree)(D:umZ (A^extra)∣resultant F (source q T u) 1 s)
  (g:resultant F (source q T u) 1 s≠0)
  (wa:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (o:∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (n:∀ r,∀ l< br r,∀ j,2*m (f r)+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0)
  (L:E->Nu K)
  (wc:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Nu K)^(er r)*L r)
  (O:∀ r,ato (localized (x (ex r)) (y (ex r)) fc)
   ((X:Nu K)^(er r)) (L r) (be r) (ug8.alc (x (ex r)) (y (ex r)) u)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*d*c.card<=V+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈c then 2*d else 0)) /\
   ∀ z∉afx,∀ (P:K[X])(M:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈M↔P.eval (x i)=(y i).eval z) ->
    IsCoprime A (((ubu F z).coeff 1).eval P) ->
    V<(∑ i,if i∈M then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wn:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wn u
 have wm:F.coeff 1≠0:=by rw[<-B,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wp.ne_zero
 have wi (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[wl]
  have p:=u2Y wn hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (wl ▸ wm) (ws i) (o i)
  simpa only[G,source,UL] using p
 have we (r:R):ahY Q (x (f r)) (y (f r)) (2*m (f r)+3*s):=by
  simpa only[UL,wh r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using wi (f r)
 have wx (i:I)(hi:i∈c):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*d)∣Q:=by
  obtain⟨r,hr,hb⟩:=wk i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   B.le Gs wo Gi _ wa (we r) (n r)
  rintro⟨a,h⟩
  exact wj r (by simp[GU,h])
 obtain⟨afx,Di,zcap,_,captures⟩:=lkr hw hs x y f ex k m b br be er
  wr fc F wl height wp B wo wb ws wh wj u v A pn wg extra D g wa o n L wc O
 have wd:amW x c d∣Q:=by
  obtain⟨u,_,eq⟩:=a2h x c d Q g wx
  exact⟨u,eq⟩
 have wf:tG Q w<=(V+s*(WF-(w-1)))+extra*A.natDegree:=by
  have h:tG Q w<=W+s*(WF-(w-1)):=by
   simpa only[one_mul] using
    uu4 F G w WF W 1 s S Gw (by simpa using wv)
  omega
 obtain⟨U,un,eq,deg,wt,zs,ords,drop⟩:=lNY A pn x c d extra w _
  (T+s*H) wg Q g wd D wf zcap
 refine⟨U,afx,un,deg.trans wa,Di,zs,wt,?_,?_⟩
 ·intro i
  have h:UL (m i) (k i) s<=Da Q (x i) (y i):=(aOZ g _ _ _).mp (wi i)
  have t:=ords i (y i)
  omega
 ·intro z hz P M pd wy N wu wq
  have ww:V<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine wq.trans_le (Finset.sum_le_sum ?_)
   intro i _
   by_cases h:i∈M
   ·simp only[ite_eq_left h,ite_eq_left ((N i).mp h),le_refl]
   ·simp only[ite_eq_right h,ite_eq_right (fun e=>h ((N i).mpr e)),le_refl]
  exact drop z P (captures z hz P pd wy wu (by omega))
open LG BE sY Sc
variable [Fintype E]
