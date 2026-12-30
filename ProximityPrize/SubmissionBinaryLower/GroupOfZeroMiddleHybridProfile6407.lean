import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.uAno
open Polynomial udR uby ucF
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
section Specialization
variable {K:Type*} [Field K] [CharP K 2]
private theorem L7 {d:K[X][X]}
  (dn:d≠0) (prim:(line d d.derivative).IsPrimitive):
  IsCoprime (d.map (algebraMap K[X] (FractionRing K[X])))
   (d.derivative.map (algebraMap K[X] (FractionRing K[X]))):=by
 let J:=FractionRing K[X]
 let j:=algebraMap K[X] J
 have ji:Function.Injective j:=IsFractionRing.injective _ _
 apply EuclideanDomain.isCoprime_of_dvd
 .exact fun h=>((Polynomial.map_ne_zero_iff ji).mpr dn) h.1
 intro p hp pn hd he
 letI:NormalizedGCDMonoid K[X]:=Classical.choice inferInstance
 let P:=(IsLocalization.integerNormalization (nonZeroDivisors K[X]) p).primPart
 have pd:P.map j∣p:=by
  obtain ⟨c,cn,eq⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) p
  have cn':j (c:K[X])≠0:=fun h=>(nonZeroDivisors.ne_zero cn) (ji (h.trans (map_zero j).symm))
  rw[Algebra.smul_def,Polynomial.algebraMap_apply] at eq
  change (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p).map j=
    C (j c)*p at eq
  have factor:=congrArg (Polynomial.map j)
   (eq_C_content_mul_primPart (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p))
  rw[eq,Polynomial.map_mul,Polynomial.map_C] at factor
  have APg:P.map j∣C (j c)*p:=by rw[factor];exact dvd_mul_left _ _
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr cn')).dvd_mul_left.mp APg
 have K7:P.IsPrimitive:=isPrimitive_primPart _
 have APg:P∣d:=K7.dvd_of_fraction_map_dvd_fraction_map (K:=J) (pd.trans hd)
 have AHl:P∣d.derivative:=K7.dvd_of_fraction_map_dvd_fraction_map (K:=J) (pd.trans he)
 have PL:C P∣line d d.derivative:=by
  unfold line
  have h₀:C P∣C d:=_root_.map_dvd (C:K[X][X]→+*K[X][X][X]) APg
  have ACX:C P∣C d.derivative:=_root_.map_dvd (C:K[X][X]→+*K[X][X][X]) AHl
  exact dvd_add (dvd_mul_of_dvd_left h₀ _) ACX
 have u:IsUnit P:=(isPrimitive_iff_isUnit_of_C_dvd.mp prim) P PL
 exact hp (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=K[X]) pn u)
private theorem LP {d:K[X][X]}
  (dn:d≠0) (prim:(line d d.derivative).IsPrimitive):
  resultant d d.derivative d.natDegree d.derivative.natDegree≠0:=by
 let j:=algebraMap K[X] (FractionRing K[X])
 have ji:Function.Injective j:=IsFractionRing.injective _ _
 intro z
 have e:=congrArg j z
 rw[map_zero,<-resultant_map_map] at e
 rw[<-natDegree_map_eq_of_injective ji d,<-natDegree_map_eq_of_injective ji d.derivative] at e
 exact (resultant_eq_zero_iff.mp e).2 (L7 dn prim)
private theorem L9 (a d:K[X][X]) (red:IsReduced a d)
  (z:K) (an:a.leadingCoeff.eval z≠0) (dn:d.leadingCoeff.eval z≠0)
  (en:d.derivative.leadingCoeff.eval z≠0)
  (rn:(resultant d d.derivative d.natDegree d.derivative.natDegree).eval z≠0):
  (Px (a.map (evalRingHom z))).natDegree=d.natDegree:=by
 let j:=evalRingHom z
 let a':=a.map j
 let d':=d.map j
 have aN:a'≠0:=leadingCoeff_ne_zero.mp (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ an];exact an)
 have dN:d'≠0:=leadingCoeff_ne_zero.mp (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ dn];exact dn)
 have dd:d'.natDegree=d.natDegree:=natDegree_map_of_leadingCoeff_ne_zero j dn
 have de:d'.derivative.natDegree=d.derivative.natDegree:=by
  rw[derivative_map]
  exact natDegree_map_of_leadingCoeff_ne_zero j en
 have cp:IsCoprime d' d'.derivative:=by
  by_contra no
  apply rn
  change j (resultant d d.derivative d.natDegree d.derivative.natDegree)=0
  rw[<-resultant_map_map,<-dd,<-de,<-derivative_map]
  exact resultant_eq_zero_iff.mpr ⟨Or.inl dN,no⟩
 obtain ⟨g,_,ga,gd⟩:=red.2.2
 have aa:a'=g.map j*d':=by simpa [a',d',Polynomial.map_mul] using congrArg (Polynomial.map j) ga
 have ae:a'.derivative=g.map j*d'.derivative:=by
  simpa [a',d',derivative_map,Polynomial.map_mul] using congrArg (Polynomial.map j) gd
 have rel:d'*a'.derivative=d'.derivative*a':=by rw[ae,aa];ring
 obtain ⟨pN,EOW⟩:=uta a' aN
 have e:Px a'*d'.derivative=(Px a').derivative*d':=by
  apply mul_left_cancel₀ aN
  calc
   _=Px a'*(d'*a'.derivative):=by rw[rel];ring
   _=_:=by linear_combination d'*EOW
 have dp:d'∣Px a':=cp.dvd_of_dvd_mul_right (by rw[e];exact dvd_mul_left _ _)
 have pc:=ueT a' aN
 have Fru:Px a'∣(Px a').derivative*d':=by
  rw[<-e]
  exact dvd_mul_right _ _
 have pd:Px a'∣d':=pc.dvd_of_dvd_mul_left Fru
 exact (le_antisymm (natDegree_le_of_dvd pd dN) (natDegree_le_of_dvd dp pN)).trans dd
theorem SjF (a d:K[X][X]) (an:a≠0) (red:IsReduced a d)
  (h:ℕ) (ha:∀ i,(a.coeff i).natDegree<=h) (hd:∀ i,(d.coeff i).natDegree<=h):
  ∃ E:Finset K,E.card<=(2*d.natDegree+3)*h/\
   ∀ z∉E,a.map (evalRingHom z)≠0/\
    (Px (a.map (evalRingHom z))).natDegree=d.natDegree:=by
 classical
 have lc:=ha a.natDegree
 rw[coeff_natDegree] at lc
 have K8:=leadingCoeff_ne_zero.mpr an
 by_cases zero:d.natDegree=0
 .refine ⟨a.leadingCoeff.roots.toFinset,
   (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (lc.trans ?_)),?_⟩
  .rw[zero]
   omega
  intro z hz
  have az:a.leadingCoeff.eval z≠0:=fun zz=>
   hz (Multiset.mem_toFinset.mpr ((mem_roots K8).mpr zz))
  have K2:a.map (evalRingHom z)≠0:=leadingCoeff_ne_zero.mp
   (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ az];exact az)
  have d0:d.derivative=0:=by
   rw[eq_C_of_natDegree_eq_zero zero,derivative_C]
  obtain ⟨g,gn,ga,gd⟩:=red.2.2
  have aa:a.derivative=0:=by rw[gd,d0,mul_zero]
  have ap:(a.map (evalRingHom z)).derivative=0:=by simp[derivative_map,aa]
  obtain ⟨dn,rel⟩:=uta _ K2
  have dz:(Px (a.map (evalRingHom z))).derivative=0:=by
   rw[ap,mul_zero,eq_comm,mul_eq_zero] at rel
   exact rel.resolve_right K2
  have WU:=ueT _ K2
  rw[dz,isCoprime_zero_right] at WU
  exact ⟨K2,(natDegree_eq_zero_of_isUnit WU).trans zero.symm⟩
 have ddn:d.derivative≠0:=by
  intro dz
  have CRy:=(isPrimitive_iff_isUnit_of_C_dvd.mp red.2.1) d
  have dv:C d∣line d d.derivative:=by simp only[dz,line,Polynomial.C_0,add_zero,dvd_mul_right]
  exact zero (natDegree_eq_zero_of_isUnit (CRy dv))
 let R:=resultant d d.derivative d.natDegree d.derivative.natDegree
 let F:=a.leadingCoeff*d.leadingCoeff*d.derivative.leadingCoeff*R
 have dn:=red.1
 have rn:R≠0:=LP dn red.2.1
 have fn:F≠0:=
  mul_ne_zero (mul_ne_zero (mul_ne_zero K8 (leadingCoeff_ne_zero.mpr dn))
   (leadingCoeff_ne_zero.mpr ddn)) rn
 have hd' (i:ℕ):(d.derivative.coeff i).natDegree<=h:=by
  rw[coeff_derivative]
  exact natDegree_mul_le.trans (by simp[natDegree_natCast];exact hd _)
 have rh:R.natDegree<=(2*d.natDegree)*h:=by
  have b (p:K[X][X]) (hp:∀ i,(p.coeff i).natDegree<=h):
    ukp.Arr 0 p<=h:=by
   apply (ukp.uoe 0 h p).mpr
   intro j i nz
   simpa only [Nat.mul_zero,Nat.add_zero] using (le_natDegree_of_ne_zero nz).trans (hp j)
  have e:=ukp.urX 0 h h d.natDegree d.derivative.natDegree
   d d.derivative (b d hd) (b d.derivative hd') le_rfl le_rfl
  simp only[Nat.mul_zero,Nat.sub_zero] at e
  change R.natDegree<=d.derivative.natDegree*h+d.natDegree*h at e
  have dd:d.derivative.natDegree<=d.natDegree:=(natDegree_derivative_le d).trans (Nat.sub_le _ _)
  have m:=Nat.mul_le_mul_right h dd
  rw[two_mul,add_mul]
  omega
 have Fh:F.natDegree<=(2*d.natDegree+3)*h:=by
  have l:=hd d.natDegree
  have l':=hd' d.derivative.natDegree
  rw[coeff_natDegree] at l l'
  have x:=natDegree_mul_le (p:=a.leadingCoeff) (q:=d.leadingCoeff)
  have y:=natDegree_mul_le (p:=a.leadingCoeff*d.leadingCoeff) (q:=d.derivative.leadingCoeff)
  have z:=natDegree_mul_le (p:=a.leadingCoeff*d.leadingCoeff*d.derivative.leadingCoeff) (q:=R)
  change F.natDegree<=_ at z
  rw[add_mul]
  omega
 refine ⟨F.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans Fh),?_⟩
 intro z hz
 have ne:F.eval z≠0:=fun zz=>hz (Multiset.mem_toFinset.mpr ((mem_roots fn).mpr zz))
 simp only[F,eval_mul,mul_ne_zero_iff] at ne
 have az:a.map (evalRingHom z)≠0:=leadingCoeff_ne_zero.mp
  (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ ne.1.1.1];exact ne.1.1.1)
 exact ⟨az,L9 a d red z ne.1.1.1 ne.1.1.2 ne.1.2 ne.2⟩
end Specialization
end ProximityPrize.SubmissionBinaryLower.uAno
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucZ ucK
open udR ucF uby uAno
open ukA (uep)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem yK.leading_specialization {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (n:yK f z P Az):
  n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have even:n.D.f1.coeff 4=n.D.gj 2:=by simpa only [Fin.val_two] using n.D.ukh 2
 have eq:n.D.f1=(ZG f.F z).coeff 1:=by
  rw[<-n.AV0]
  unfold ubY.Mt.f1
  rfl
 rw[<-even,eq]
 simp only[ZG,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem IA3 (F:Wa (Polynomial K)) (q H k j a:ℕ)
  (height:UT q F<=H):(((F.coeff k).coeff j).coeff a).natDegree<=H:=by
 by_cases zero:((F.coeff k).coeff j).coeff a=0
 .simp[zero]
 .have h:=(ujW q H F).mp height k j a zero
  exact (Nat.le_add_right _ _).trans h
private theorem L8 (t q:ℕ) (ht:t<=428676):
  (2*t+3)*(106*q)<=100000000*q:=by
 rw[<-Nat.mul_assoc]
 exact Nat.mul_le_mul_right q (by omega:(2*t+3)*106<=100000000)
theorem IEp {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (Opr:f.WF<=5671550) (height:UT q f.F<106*q):
  ∃ (den:K[X][X]) (E:Finset K),IsReduced ((f.F.coeff 1).coeff 4) den/\
   E.card<=100000000*q/\
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),∀ d:yK f z P Az,
    (Px (d.D.gj 2)).natDegree=den.natDegree:=by
 let a:=(f.F.coeff 1).coeff 4
 have an:a≠0:=by
  change (f.F.coeff 1).coeff 4≠0
  rw[<-f.Uu,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  rw[<-f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨g,d,gn,dn,_,ad,ae,prim⟩:=Mxy a an
 have red:IsReduced a d:=⟨dn,prim,g,gn,ad,ae⟩
 have part:=ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red
 have COE:d.natDegree<=428676:=by
  have w:=part.2.1
  rw[f.fw] at w
  change d.natDegree+4*1048575+(1048575-1)<=f.WF at w
  omega
 have asd (i:ℕ):(a.coeff i).natDegree<=106*q:=IA3 f.F q _ 1 4 i height.le
 have dsd (i:ℕ):(d.coeff i).natDegree<=106*q:=by
  apply (uur d (106*q)).mp
  have u:=part.2.2
  omega
 obtain ⟨E,ec,keep⟩:=SjF a d an red (106*q) asd dsd
 refine ⟨d,E,red,ec.trans (L8 _ _ COE),?_⟩
 intro z hz P Az n
 rw[n.leading_specialization]
 exact (keep z hz).2
theorem yK.middle_specialization {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (n:yK f z P Az):
  n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have even:n.D.f1.coeff 2=n.D.gj 1:=by simpa only [Fin.val_one] using n.D.ukh 1
 have eq:n.D.f1=(ZG f.F z).coeff 1:=by
  rw[<-n.AV0]
  unfold ubY.Mt.f1
  rfl
 rw[<-even,eq]
 simp only[ZG,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
def DO9 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (z:K):Prop:=
 (((f.F.coeff 1).coeff 2).map (evalRingHom z)=0) ->(f.F.coeff 1).coeff 2=0
theorem M5s {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=106*q):
  ∃ E:Finset K,E.card<=106*q/\∀ z∉E,DO9 f z:=by
 let b:=(f.F.coeff 1).coeff 2
 by_cases zero:b=0
 .exact ⟨∅,by simp,fun _ _ _=>zero⟩
 let E:=b.leadingCoeff.roots.toFinset
 have Kw:=IA3 f.F q (106*q) 1 2 b.natDegree height
 change (b.coeff b.natDegree).natDegree<=106*q at Kw
 rw[coeff_natDegree] at Kw
 refine ⟨E,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans Kw),?_⟩
 intro z hz Adi
 have nz:b.leadingCoeff.eval z≠0:=fun h=>
  hz (Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mpr zero)).mpr h))
 have ADK:(b.map (evalRingHom z)).leadingCoeff≠0:=by
  rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ nz]
  exact nz
 change b.map (evalRingHom z)=0 at Adi
 exact (ADK (by rw[Adi,leadingCoeff_zero])).elim
theorem yK.generic_middle_zero {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (n:yK f z P Az)
  (clean:DO9 f z) (zero:n.D.gj 1=0):
  (f.F.coeff 1).coeff 2=0:=
 clean (n.middle_specialization.symm.trans zero)
end ProximityPrize.SubmissionBinaryLower.ucb
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ucB (KT iV)
open ubi ucZ ubY
open ubx (A ufs)
open udD (VJ)
open udR ucF uby
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
abbrev ASp (q:ℕ):=2000000000*q
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucq ucZ
open uck ucz ucK ujb
open udC ueF ueK und
open ucV ufW
open ubl (wY)
open ubx (Tg)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem L6 (F:Wa (Polynomial K)) (slope:F.natDegree=1)
  (inv:ADM F=0):
  (F.coeff 1).derivative=0/\(F.coeff 0).derivative=ABp (F.coeff 1):=by
 have f2:F.coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 have z:ABp (0:Nd (Polynomial K))=0:=by ext j a;simp[ATa]
 constructor
 .have h:=congrArg (fun g:Wa (Polynomial K)=>g.coeff 2) inv
  simpa [uhv,f2,z] using h
 .have h:=congrArg (fun g:Wa (Polynomial K)=>g.coeff 1) inv
  simp only[uhv,one_ne_zero,ite_false,Nat.sub_self,coeff_zero] at h
  linear_combination h-CharTwo.add_self_eq_zero (ABp (F.coeff 1))
private theorem LI {R:Type*} [CommRing R] [CharP R 2]
  (p:R[X]) (dg:p.natDegree<=4) (even:p.derivative=0) (middle:p.coeff 2=0):
  p=C (p.coeff 0)+C (p.coeff 4)*X^4:=by
 have first:p.coeff 1=0:=by
  have h:=congrArg (fun q:R[X]=>q.coeff 0) even
  simpa [coeff_derivative] using h
 have AYb:p.coeff 3=0:=by
  have h:=congrArg (fun q:R[X]=>q.coeff 2) even
  simpa only [coeff_derivative,show 2+1=3 by decide,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add,mul_one,coeff_zero] using h
 rw[C_mul_X_pow_eq_monomial]
 apply Polynomial.ext
 intro n
 by_cases hi:n<=4
 .interval_cases n<;>simp[first,AYb,middle,coeff_monomial]
 .simp[coeff_eq_zero_of_natDegree_lt (dg.trans_lt (by omega:4<n)),coeff_monomial,coeff_C,
   show n≠0 by omega,show n≠4 by omega,show 4≠n by omega]
private theorem IC5 (x:K) (y:K[X]) (p:Nd (Polynomial K))
  (form:p=C (p.coeff 0)+C (p.coeff 4)*X^4):
  A3P x y p=
   C (((p.coeff 0).eval (C x))+((p.coeff 4).eval (C x))*y^4)+
   C ((p.coeff 4).eval (C x))*X^4:=by
 have t:(X+C y:K[X][X])^4=X^4+(C y)^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 calc
  A3P x y p=A3P x y (C (p.coeff 0)+C (p.coeff 4)*X^4):=
   congrArg (A3P x y) form
  _=_:=by
   unfold A3P
   simp only[RingHom.comp_apply,coe_compRingHom,Polynomial.coe_mapRingHom,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.coe_evalRingHom,add_comp,mul_comp,C_comp,pow_comp,X_comp,t,map_mul,map_pow,map_add]
   ring
private theorem LL (F:Wa (Polynomial K)) (x:K) (y:K[X])
  (slope:F.natDegree=1) (inv:ADM F=0)
  (deg:(F.coeff 1).natDegree<=4) (mid:(F.coeff 1).coeff 2=0):
  (A3P x y (F.coeff 0)).coeff 3=0:=by
 have sd:=L6 F slope inv
 have form:=LI (F.coeff 1) deg sd.1 mid
 have dx:ABp (F.coeff 1)=C ((ABp (F.coeff 1)).coeff 0)+C ((ABp (F.coeff 1)).coeff 4)*X^4:=by
  rw[C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro j
  simp only[ATa]
  have h:=congrArg (fun p:Nd (Polynomial K)=>p.coeff j) form
  rw[C_mul_X_pow_eq_monomial] at h
  by_cases a:j=0
  .subst j;simp
  by_cases b:j=4
  .subst j;simp
  .simp[a,b,show 4≠j from Ne.symm b] at h
   simp[h,coeff_C,a,b,show 4≠j from Ne.symm b]
 have ds:(A3P x y (F.coeff 0)).derivative=A3P x y ((F.coeff 0).derivative):=by
  change (taylor y (yN (F.coeff 0) x)).derivative=
   taylor y (yN ((F.coeff 0).derivative) x)
  unfold yN
  rw[<-taylor_derivative,derivative_map]
 rw[sd.2,IC5 x y _ dx] at ds
 have h (a b:K[X]):(C a+C b*X^4:K[X][X]).coeff 2=0:=by
  rw[coeff_add,coeff_C,ite_eq_right (by decide:(2:ℕ)≠0),coeff_C_mul_X_pow,
   ite_eq_right (by decide:(2:ℕ)≠4),zero_add]
 have e:=(congrArg (fun p:K[X][X]=>p.coeff 2) ds).trans (h _ _)
 simpa [coeff_derivative,CharTwo.two_eq_zero] using e
theorem SCF {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (mid:(f.F.coeff 1).coeff 2=0) (i:I)
  (two:f.k i=2) (exception:yY f i):
  ∃ L:AEG K,L≠0/\Bounds L 0 1 H/\
   (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=(X:AEG K)^4*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=Tg Kc Kl q i
 let g:=A3P x y (f.F.coeff 0)
 obtain ⟨A,ad,al,ae⟩:=EWU f i exception
 have z:g.coeff 3=0:=LL f.F x y f.slope f.invariant f.Uu.le mid
 have expr:g=X^3*A:=by simpa only [two] using ae
 rw[expr,coeff_X_pow_mul',ite_eq_left le_rfl,show 3-3=0 by decide] at z
 obtain ⟨L,Lf⟩:=X_dvd_iff.mpr z
 have Ln:L≠0:=by
  intro h
  have a:A=0:=by rw[Lf,h,mul_zero]
  exact B4r f i exception (by rw[<-al,a,leadingCoeff_zero])
 have hd:L.natDegree<=1:=by
  rw[Lf,natDegree_mul X_ne_zero Ln,natDegree_X,two] at ad
  omega
 have hz (j:ℕ):(L.coeff j).natDegree<=H:=by
  have h:=u1F f i height exception A ae (j+1)
  rw[Lf,coeff_X_mul] at h
  exact h
 let Q:AEG K:=L.map C
 have hp:(localized x y f.fc).coeff 0=g.map C:=by
  have ex:A3P x y (f.F.coeff 1)=0:=by
   change taylor y (yN (f.F.coeff 1) x)=0
   rw[show yN (f.F.coeff 1) x=0 from exception,map_zero]
  change (localized x y f.fc).coeff 0=_
  rw[u2N,<-f.eq,u2M _ _ f.F f.slope.le,ex,Polynomial.map_zero,zero_mul,add_zero]
 have eq:g=X^4*L:=by
  rw[expr,Lf,<-mul_assoc,<-pow_succ]
 refine ⟨Q,(Polynomial.map_ne_zero_iff C_injective).mpr Ln,?_,?_⟩
 .have support (a j l:ℕ) (nz:c3 Q a j l≠0):a=0/\j<=1/\l<=H:=by
   have a0:a=0:=by
    by_contra n
    apply nz
    simp[Q,c3,coeff_map,coeff_C,n]
   have ne:(L.coeff j).coeff l≠0:=by
    simpa only [Q,c3,coeff_map,coeff_C_zero,a0] using nz
   exact ⟨a0,(le_natDegree_of_ne_zero (fun h=>ne (by rw[h,coeff_zero]))).trans hd,
    (le_natDegree_of_ne_zero ne).trans (hz j)⟩
  exact ⟨fun a j l e=>by simp[(support a j l e).1],
   fun a j l e=>by simpa using (support a j l e).2.1,
   fun a j l e=>by simpa using (support a j l e).2.2⟩
 .change (localized x y f.fc).coeff 0=_
  rw[hp,eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end ProximityPrize.SubmissionBinaryLower.uoj
namespace ProximityPrize.SubmissionBinaryLower.uld
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ucb
open udj (regular three)
open ueK (yY)
open uda (ALw)
open udD (VJ)
open ucg (JnF u7M)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def BW8 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (marks:Bool:=true):Finset I:=
 if marks then Finset.univ.filter (fun i=>f.k i=1/\yY f i) else ∅
theorem FWl {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {marks:Bool}
  {i:I} (UZ:i∈BW8 f marks):f.k i=1/\yY f i:=by
 unfold BW8 at UZ
 split_ifs at UZ
 .exact (Finset.mem_filter.mp UZ).2
 .simp at UZ
theorem upI {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az):
  three f⊆Az:=by
 intro i hi
 rw[<-d.ARs]
 exact d.BO1 i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem uz9 {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (Kw:∀ i,f.k i<=3):
  VJ f.WF f.k Az=(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1)):=by
 have gp:VJ f.WF f.k Az=VJ d.D.Mg d.D.k d.D.Az:=by rw[d.weight,d.orders,d.ARs]
 rw[gp,FDu]
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,<-Nat.cast_sum]
 have s:=JnF d Kw id
 have a:=d.D.u9z
 rw[d.ARs] at a
 simp only[id_eq,zero_mul,zero_add,one_mul] at s
 rw[s,d.weight]
 push_cast
 have h3:=u7M d Kw
 omega
end ProximityPrize.SubmissionBinaryLower.uld
namespace ProximityPrize.SubmissionBinaryLower.uqb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ueK
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def FDr {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter (fun i=>f.k i=1/\¬yY f i)
theorem Sip {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (FDr f).card=ucg.count f.k 1-(uld.BW8 f).card:=by
 classical
 let allOnes:=Finset.univ.filter (fun i:I=>f.k i=1)
 have h:=Finset.card_filter_add_card_filter_not (s:=allOnes) (yY f)
 have AeD:allOnes.filter (yY f)=uld.BW8 f:=by
  simp only[allOnes,uld.BW8,Bool.true_eq,ite_true,Finset.filter_filter]
 have AdM:allOnes.filter (fun i=>¬yY f i)=FDr f:=by
  simp only[allOnes,FDr,Finset.filter_filter]
 rw[AeD,AdM] at h
 change (uld.BW8 f).card+(FDr f).card=ucg.count f.k 1 at h
 omega
end ProximityPrize.SubmissionBinaryLower.uqb
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ucb
open ueK (yY)
open udj (regular three)
open uda (ALw)
open udD (VJ)
open scoped BigOperators Classical
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Yf where
 m:ℕ
 s:ℕ
 b:ℕ
 J:ℕ
 Ov:ℕ
 AAq:ℕ
 r:ℕ
 u:ℕ
 v:ℕ
 Aap:ℕ
def Yf.base (p:Yf):ℕ:=p.m-p.b
noncomputable def AZg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>(f.k i=1\/f.k i=2)/\¬yY f i
noncomputable def DY6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>(f.k i=1\/f.k i=2)/\yY f i
noncomputable def ex1 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>f.k i=1/\yY f i
noncomputable def ex2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\yY f i
noncomputable def ATl {Kc Kl:I->K} {q:ℕ} (p:Yf) (f:Model Kc Kl q) (i:I):ℕ:=
 if f.k i=1 then (if yY f i then p.u else p.r)
 else if f.k i=2 then (if yY f i then p.v else p.b) else 0
noncomputable def ABd {Kc Kl:I->K} {q:ℕ} (p:Yf) (f:Model Kc Kl q) (i:I):ℕ:=
 (p.base+(4-2*f.k i)*p.Aap)+ATl p f i+(if f.k i=3 then p.b+p.Ov else 0)
noncomputable def DZQ {Kc Kl:I->K} {q:ℕ} (p:Yf) (f:Model Kc Kl q) (i:I):ℕ:=
 ABd p f i-(if f.k i=1 then p.s else 0)
noncomputable def CLs {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if f.k i=1 then 4 else 1
noncomputable def FEy {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if f.k i=1 then 1 else 4
theorem SQJ {Kc Kl:I->K} {q:ℕ} (p:Yf) (f:Model Kc Kl q) (i:I)
  (n:ATl p f i≠0):i∈AZg f\/i∈DY6 f:=by
 have possible:f.k i=1\/f.k i=2:=by
  by_contra h
  push_neg at h
  exact n (by simp[ATl,h.1,h.2])
 by_cases a:yY f i
 .exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,possible,a⟩)
 .exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,possible,a⟩)
private theorem K5 {J:Type} [Fintype J] [DecidableEq J] (s:Finset J) (c:ℕ):
  (∑ i:J,if i∈s then c else 0)=c*s.card:=by
 classical
 rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,smul_eq_mul,mul_comm]
theorem JpU {Kc Kl:I->K} {q:ℕ} (p:Yf) (hr:p.r=0) (f:Model Kc Kl q)
  (Kw:∀ i,f.k i<=3):
  (∑ i,ATl p f i)=p.b*(regular f).card+p.u*(ex1 f).card+p.v*(ex2 f).card:=by
 have pt (i:I):ATl p f i=
   (if i∈regular f then p.b else 0)+(if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0):=by
  have BLY:i∈regular f↔f.k i=2/\¬yY f i:=by
   simp only[regular,Finset.mem_filter,Finset.mem_univ,true_and]
  have K3:i∈ex1 f↔f.k i=1/\yY f i:=by
   simp only[ex1,Finset.mem_filter,Finset.mem_univ,true_and]
  have K4:i∈ex2 f↔f.k i=2/\yY f i:=by
   simp only[ex2,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only[BLY,K3,K4]
  have hk:=Kw i
  by_cases h1:f.k i=1
  .by_cases e:yY f i<;>simp[ATl,hr,h1,e]
  .by_cases h2:f.k i=2
   .by_cases e:yY f i<;>simp[ATl,hr,h1,h2,e]
   .simp[ATl,hr,h1,h2]
 calc
  (∑ i,ATl p f i)
   =∑ i,((if i∈regular f then p.b else 0)+(if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)):=
    Finset.sum_congr rfl fun i _=>pt i
  _=(∑ i,if i∈regular f then p.b else 0)+(∑ i,if i∈ex1 f then p.u else 0)+
    (∑ i,if i∈ex2 f then p.v else 0):=by
    rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
  _=p.b*(regular f).card+p.u*(ex1 f).card+p.v*(ex2 f).card:=by
    rw[K5,K5,K5]
theorem SAP {Kc Kl:I->K} {q:ℕ} (p:Yf) (hr:p.r=0) (hb:p.Ov=0)
  (f:Model Kc Kl q) (Kw:∀ i,f.k i<=3) (i:I):
  ABd p f i=(p.base+(4-2*f.k i)*p.Aap)+(if i∈regular f then p.b else 0)+(if i∈three f then p.b else 0)+
   ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)):=by
 have BLY:i∈regular f↔f.k i=2/\¬yY f i:=by
  simp only[regular,Finset.mem_filter,Finset.mem_univ,true_and]
 have L5:i∈three f↔f.k i=3:=by
  simp only[three,Finset.mem_filter,Finset.mem_univ,true_and]
 have K3:i∈ex1 f↔f.k i=1/\yY f i:=by
  simp only[ex1,Finset.mem_filter,Finset.mem_univ,true_and]
 have K4:i∈ex2 f↔f.k i=2/\yY f i:=by
  simp only[ex2,Finset.mem_filter,Finset.mem_univ,true_and]
 simp only[BLY,L5,K3,K4]
 by_cases h1:f.k i=1
 .by_cases e:yY f i<;>simp[ABd,ATl,hr,hb,h1,e,Nat.add_assoc]
 .by_cases h2:f.k i=2
  .by_cases e:yY f i<;>simp[ABd,ATl,hr,hb,h1,h2,e,Nat.add_assoc]
  .by_cases h3:f.k i=3<;>simp[ABd,ATl,hr,hb,h1,h2,h3,Nat.add_assoc]
private theorem LC (base s k r t e l:ℕ) (hk:k<=3)
  (eq:ALw (base+r+t+e) k s<=l+2*r):
  (2*(base:ℤ))+2*t+(s:ℤ)*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[ALw] at eq<;>omega
private theorem LR {J:Type} [DecidableEq J] (A B:Finset J) (Lg:B ⊆ A) (c:ℤ):
  (∑ i∈A,if i∈B then c else 0)=c*(B.card:ℤ):=by
 classical
 rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr Lg,
  Finset.sum_const,nsmul_eq_mul,mul_comm]
theorem Jp7 {Kc Kl:I->K} {q:ℕ} (p:Yf)
  (K9:p.Ov=0) (hr:p.r=0)
  {f:Model Kc Kl q} {z:K} {P:K[X]} {Az:Finset I}
  (d:yK f z P Az) (Kw:∀ i,f.k i<=3) (L:I->ℕ)
  (low:∀ i,ALw (ABd p f i) (f.k i) p.s<=L i+(if i∈regular f then 2*p.b else 0)):
  (2*((p.base:ℤ)+3*p.Aap))*Az.card+2*((p.b:ℤ)+2*p.Aap)*(three f).card+((p.s:ℤ)-2*p.Aap)*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*((p.base:ℤ)+3*p.Aap))+(if i∈three f then (2*((p.b:ℤ)+2*p.Aap)) else 0)+((p.s:ℤ)-2*p.Aap)*(2*(f.k i:ℤ)-1)<=L i:=by
  have li:=low i
  rw[SAP p hr K9 f Kw i] at li
  have h:=LC (p.base+(4-2*f.k i)*p.Aap) p.s (f.k i) (if i∈regular f then p.b else 0)
   (if i∈three f then p.b else 0)
   ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)) (L i) (Kw i)
   (by simpa only [mul_ite,mul_zero] using li)
  have eq:
    2*((p.base:ℤ)+3*p.Aap)+(if i∈three f then 2*((p.b:ℤ)+2*p.Aap) else 0)+
      ((p.s:ℤ)-2*p.Aap)*(2*(f.k i:ℤ)-1)=
    2*((p.base+(4-2*f.k i)*p.Aap:ℕ):ℤ)+2*((if i∈three f then p.b else 0:ℕ):ℤ)+
      (p.s:ℤ)*(2*(f.k i:ℤ)-1):=by
   have hi:=Kw i
   have ht:i∈three f↔f.k i=3:=by simp[three]
   simp only [ht]
   interval_cases v:f.k i<;>norm_num<;>ring
  exact eq.trans_le h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  LR Az (three f) (uld.upI d) (2*((p.b:ℤ)+2*p.Aap)),
  <-Finset.mul_sum] at h
 linarith only[h]
end ProximityPrize.SubmissionBinaryLower.uoj
namespace ProximityPrize.SubmissionBinaryLower.uda
section
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (Eqd)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
end
section
open Polynomial ubi ubw ucq
open ucK uck ucz
open scoped Classical BigOperators
variable {K:Type} [Field K] [CharP K 2]
variable {w W s q T:ℕ}
noncomputable def SR6 (F:Wa (Polynomial K)):
  Ajn K w W s q T→ₗ[K] Nd (Polynomial K) where
 toFun u:=resultant F (source q T u) 1 s
 map_add' u v:=by
  simp only[FEP,unr,coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  rw[GAj]
  simp only[unr,cC,coeff_C_mul,mul_assoc,<-Finset.mul_sum]
  rw[Algebra.smul_def];rfl
end
section
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
theorem RpC {w W WF s q T H J:ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w W s q T) (v:Aux K m k s 1 q T H)
  (rho:K[X]) (pn:rho≠0) (away:∀ i,rho.eval (x i)≠0) (extra yL:ℕ)
  (Yw:W=yL+extra*rho.natDegree) (K6:umZ (rho^extra)∣resultant F (source q T u) 1 s)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,2*m (reg r)+3*s<=2*l+j ->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (CWg:∀ r,BW5 (localized (x (ex r)) (y (ex r)) fc)
   ((X:AEG K)^(er r)) (L r) (be r) (ug8.A4t (x (ex r)) (y (ex r)) u)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=yL+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=w ->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    IsCoprime rho (((ZG F z).coeff 1).eval P) ->
    yL<(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0<w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Cjl:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have BSt (i:I):Asn Q (x i) (y i) (ALw (m i) (k i) s):=by
  change Asn (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (A4u q (T-H)) (v i)) (heq ▸ Cjl) (ord i) (ABd i)
  simpa only [G,source,ALw] using p
 have regOrd (r:R):Asn Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [ALw,AsU r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using BSt (reg r)
 have loc (i:I) (hi:i∈AZg):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 obtain ⟨AkO,XC,BCL,_,captures⟩:=Rk0 hw hs x y reg ex k m b br be er
  Ya fc F heq height irr slope inv Uu ord AsU AsA u v rho pn away extra K6 proper AjB ABd Buh L BTn CWg
 have Kj:A1h x AZg depth∣Q:=by
  obtain ⟨u,_,eq⟩:=CRK x AZg depth Q proper loc
  exact ⟨u,eq⟩
 have weight:Vi Q w<=(yL+s*(WF-(w-1)))+extra*rho.natDegree:=by
  have h:Vi Q w<=W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    uu4 F G w WF W 1 s A5d Gw (by simpa using hwf)
  omega
 obtain ⟨U,un,eq,deg,wt,zs,AVO,drop⟩:=SCw rho pn x AZg depth extra w _
  (T+s*H) away Q proper Kj K6 weight BCL
 refine ⟨U,AkO,un,deg.trans AjB,XC,zs,wt,?_,?_⟩
 .intro i
  have h:ALw (m i) (k i) s<=YJ Q (x i) (y i):=(CRI proper _ _ _).mp (BSt i)
  have t:=AVO i (y i)
  omega
 .intro z hz P AGy pd onF agree WU load
  have Hen:yL<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Finset.sum_le_sum ?_)
   intro i _
   by_cases h:i∈AGy
   .simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   .simp only[ite_eq_right h,ite_eq_right (fun e=>h ((agree i).mpr e)),le_refl]
  exact drop z P (captures z hz P pd onF WU (by omega))
open udR ucF uby ueF
variable [Fintype E]
