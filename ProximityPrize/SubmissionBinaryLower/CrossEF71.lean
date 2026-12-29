import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
import ProximityPrize.SubmissionBinaryLower.CrossFour73
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
section
namespace ProximityPrize.SubmissionBinaryLower.uAno
open Polynomial udR uby ucF
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
section Specialization
variable {K:Type*} [Field K] [CharP K 2]
private theorem uC98 {d:K[X][X]}
 (dn:d≠0) (prim:(line d d.derivative).IsPrimitive):
 IsCoprime (d.map (algebraMap K[X] (FractionRing K[X])))
  (d.derivative.map (algebraMap K[X] (FractionRing K[X]))):=by
 let J:=FractionRing K[X]
 let j:=algebraMap K[X] J
 have ji:Function.Injective j:=IsFractionRing.injective _ _
 apply EuclideanDomain.isCoprime_of_dvd
 ·exact fun h =>((Polynomial.map_ne_zero_iff ji).mpr dn) h.1
 intro p hp pn hd he
 letI:NormalizedGCDMonoid K[X]:=Classical.choice inferInstance
 let P:=(IsLocalization.integerNormalization (nonZeroDivisors K[X]) p).primPart
 have pd:P.map j∣p:=by
  obtain ⟨c,cn,eq⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) p
  have cn':j (c:K[X])≠0:=fun h =>(nonZeroDivisors.ne_zero cn) (ji (h.trans (map_zero j).symm))
  rw[Algebra.smul_def,Polynomial.algebraMap_apply] at eq
  change (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p).map j=
   C (j c)*p at eq
  have factor:=congrArg (Polynomial.map j)
   (eq_C_content_mul_primPart (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p))
  rw[eq,Polynomial.map_mul,Polynomial.map_C] at factor
  have d₀:P.map j∣C (j c)*p:=by rw[factor];exact dvd_mul_left _ _
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr cn')).dvd_mul_left.mp d₀
 have Pprim:P.IsPrimitive:=isPrimitive_primPart _
 have d₀:P∣d:=Pprim.dvd_of_fraction_map_dvd_fraction_map (K:=J) (pd.trans hd)
 have d₁:P∣d.derivative:=Pprim.dvd_of_fraction_map_dvd_fraction_map (K:=J) (pd.trans he)
 have PL:C P∣line d d.derivative:=by
  unfold line
  have h₀:C P∣C d:=_root_.map_dvd (C:K[X][X]→+* K[X][X][X]) d₀
  have h₁:C P∣C d.derivative:=_root_.map_dvd (C:K[X][X]→+* K[X][X][X]) d₁
  exact dvd_add (dvd_mul_of_dvd_left h₀ _) h₁
 have u:IsUnit P:=(isPrimitive_iff_isUnit_of_C_dvd.mp prim) P PL
 exact hp (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=K[X]) pn u)
private theorem uDc6 {d:K[X][X]}
 (dn:d≠0) (prim:(line d d.derivative).IsPrimitive):
 resultant d d.derivative d.natDegree d.derivative.natDegree≠0:=by
 let j:=algebraMap K[X] (FractionRing K[X])
 have ji:Function.Injective j:=IsFractionRing.injective _ _
 intro z
 have e:=congrArg j z
 rw[map_zero,<-resultant_map_map] at e
 rw[<-natDegree_map_eq_of_injective ji d,<-natDegree_map_eq_of_injective ji d.derivative] at e
 exact (resultant_eq_zero_iff.mp e).2 (uC98 dn prim)
private theorem uCZL (a d:K[X][X]) (red:IsReduced a d)
 (z:K) (an:a.leadingCoeff.eval z≠0) (dn:d.leadingCoeff.eval z≠0)
 (en:d.derivative.leadingCoeff.eval z≠0)
 (rn:(resultant d d.derivative d.natDegree d.derivative.natDegree).eval z≠0):
 (denominator (a.map (evalRingHom z))).natDegree=d.natDegree:=by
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
 obtain ⟨pN,rel'⟩:=uta a' aN
 have e:denominator a' * d'.derivative=(denominator a').derivative*d':=by
  apply mul_left_cancel₀ aN
  calc
   _=denominator a'*(d'*a'.derivative):=by rw[rel];ring
   _=_:=by linear_combination d'*rel'
 have dp:d'∣denominator a':=cp.dvd_of_dvd_mul_right (by rw[e];exact dvd_mul_left _ _)
 have pc:=ueT a' aN
 have divis:denominator a'∣(denominator a').derivative*d':=by
  rw[<-e]
  exact dvd_mul_right _ _
 have pd:denominator a'∣d':=pc.dvd_of_dvd_mul_left divis
 exact (le_antisymm (natDegree_le_of_dvd pd dN) (natDegree_le_of_dvd dp pN)).trans dd
theorem uDGw (a d:K[X][X]) (an:a≠0) (red:IsReduced a d)
 (h:ℕ) (ha:∀ i,(a.coeff i).natDegree<=h) (hd:∀ i,(d.coeff i).natDegree<=h):
 ∃ E:Finset K,E.card<=(2*d.natDegree+3)*h/\
  ∀ z∉E,a.map (evalRingHom z)≠0/\
   (denominator (a.map (evalRingHom z))).natDegree=d.natDegree:=by
 classical
 have lc:=ha a.natDegree
 rw[coeff_natDegree] at lc
 have lcn:=leadingCoeff_ne_zero.mpr an
 by_cases zero:d.natDegree=0
 ·refine ⟨a.leadingCoeff.roots.toFinset,
   (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (lc.trans ?_)),?_⟩
  ·rw[zero]
   omega
  intro z hz
  have az:a.leadingCoeff.eval z≠0:=fun zz =>
   hz (Multiset.mem_toFinset.mpr ((mem_roots lcn).mpr zz))
  have ann:a.map (evalRingHom z)≠0:=leadingCoeff_ne_zero.mp
   (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ az];exact az)
  have d0:d.derivative=0:=by
   rw[eq_C_of_natDegree_eq_zero zero,derivative_C]
  obtain ⟨g,gn,ga,gd⟩:=red.2.2
  have aa:a.derivative=0:=by rw[gd,d0,mul_zero]
  have ap:(a.map (evalRingHom z)).derivative=0:=by simp[derivative_map,aa]
  obtain ⟨dn,rel⟩:=uta _ ann
  have dz:(denominator (a.map (evalRingHom z))).derivative=0:=by
   rw[ap,mul_zero,eq_comm,mul_eq_zero] at rel
   exact rel.resolve_right ann
  have cop:=ueT _ ann
  rw[dz,isCoprime_zero_right] at cop
  exact ⟨ann,(natDegree_eq_zero_of_isUnit cop).trans zero.symm⟩
 have ddn:d.derivative≠0:=by
  intro dz
  have hunit:=(isPrimitive_iff_isUnit_of_C_dvd.mp red.2.1) d
  have dv:C d∣line d d.derivative:=by simp only[dz,line,Polynomial.C_0,add_zero,dvd_mul_right]
  exact zero (natDegree_eq_zero_of_isUnit (hunit dv))
 let R:=resultant d d.derivative d.natDegree d.derivative.natDegree
 let F:=a.leadingCoeff*d.leadingCoeff*d.derivative.leadingCoeff*R
 have dn:=red.1
 have rn:R≠0:=uDc6 dn red.2.1
 have fn:F≠0:=
  mul_ne_zero (mul_ne_zero (mul_ne_zero lcn (leadingCoeff_ne_zero.mpr dn))
   (leadingCoeff_ne_zero.mpr ddn)) rn
 have hd' (i:ℕ):(d.derivative.coeff i).natDegree<=h:=by
  rw[coeff_derivative]
  exact natDegree_mul_le.trans (by simp[natDegree_natCast];exact hd _)
 have rh:R.natDegree<=(2*d.natDegree)*h:=by
  have b (p:K[X][X]) (hp:∀ i,(p.coeff i).natDegree<=h):
   ukp.wdegBi 0 p<=h:=by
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
 have ne:F.eval z≠0:=fun zz =>hz (Multiset.mem_toFinset.mpr ((mem_roots fn).mpr zz))
 simp only[F,eval_mul,mul_ne_zero_iff] at ne
 have az:a.map (evalRingHom z)≠0:=leadingCoeff_ne_zero.mp
  (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ ne.1.1.1];exact ne.1.1.1)
 exact ⟨az,uCZL a d red z ne.1.1.1 ne.1.1.2 ne.1.2 ne.2⟩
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem NativeAt.wka {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
 n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z):=by
 have even:n.D.f1.coeff 4=n.D.gj 2:=by simpa only [Fin.val_two] using n.D.ukh 2
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[<-even,eq]
 simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem VFr (F:ContactPoly (Polynomial K)) (q H k j a:ℕ)
 (height:mixed q F<=H):(((F.coeff k).coeff j).coeff a).natDegree<=H:=by
 by_cases zero:((F.coeff k).coeff j).coeff a=0
 ·simp[zero]
 ·have h:=(ujW q H F).mp height k j a zero
  exact (Nat.le_add_right _ _).trans h
private theorem uCBU (t q:ℕ) (ht:t<=426756):
 (2*t+3)*(106*q)<=100000000*q:=by
 rw[<-Nat.mul_assoc]
 exact Nat.mul_le_mul_right q (by omega:(2*t+3)*106<=100000000)
theorem uAmW {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (weightHi:f.WF<=5669630) (height:mixed q f.F<106*q):
 ∃ (den:K[X][X]) (E:Finset K),IsReduced ((f.F.coeff 1).coeff 4) den/\
  E.card<=100000000*q/\
  ∀ z∉E,∀ (P:K[X]) (Az:Finset I),∀ d:NativeAt f z P Az,
   (denominator (d.D.gj 2)).natDegree=den.natDegree:=by
 let a:=(f.F.coeff 1).coeff 4
 have an:a≠0:=by
  change (f.F.coeff 1).coeff 4≠0
  rw[<-f.quartic,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  rw[<-f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨g,d,gn,dn,_,ad,ae,prim⟩:=uAuf a an
 have red:IsReduced a d:=⟨dn,prim,g,gn,ad,ae⟩
 have part:=ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red
 have ddeg:d.natDegree<=426756:=by
  have w:=part.2.1
  rw[f.fw] at w
  change d.natDegree+4*1048575+(1048575-1)<=f.WF at w
  omega
 have asd (i:ℕ):(a.coeff i).natDegree<=106*q:=VFr f.F q _ 1 4 i height.le
 have dsd (i:ℕ):(d.coeff i).natDegree<=106*q:=by
  apply (uur d (106*q)).mp
  have u:=part.2.2
  omega
 obtain ⟨E,ec,keep⟩:=uDGw a d an red (106*q) asd dsd
 refine ⟨d,E,red,ec.trans (uCBU _ _ ddeg),?_⟩
 intro z hz P Az n
 rw[n.wka]
 exact (keep z hz).2
theorem NativeAt.wje {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az):
 n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z):=by
 have even:n.D.f1.coeff 2=n.D.gj 1:=by simpa only [Fin.val_one] using n.D.ukh 1
 have eq:n.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-n.contact]
  unfold ubY.ubN.f1
  rfl
 rw[<-even,eq]
 simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
def wjh {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (z:K):Prop:=
 (((f.F.coeff 1).coeff 2).map (evalRingHom z)=0)->(f.F.coeff 1).coeff 2=0
theorem uBOT {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=106*q):
 ∃ E:Finset K,E.card<=106*q/\∀ z∉E,wjh f z:=by
 let b:=(f.F.coeff 1).coeff 2
 by_cases zero:b=0
 ·exact ⟨∅,by simp,fun _ _ _ =>zero⟩
 let E:=b.leadingCoeff.roots.toFinset
 have cap:=VFr f.F q (106*q) 1 2 b.natDegree height
 change (b.coeff b.natDegree).natDegree<=106*q at cap
 rw[coeff_natDegree] at cap
 refine ⟨E,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans cap),?_⟩
 intro z hz vanish
 have nz:b.leadingCoeff.eval z≠0:=fun h =>
  hz (Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mpr zero)).mpr h))
 have lead:(b.map (evalRingHom z)).leadingCoeff≠0:=by
  rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ nz]
  exact nz
 change b.map (evalRingHom z)=0 at vanish
 exact (lead (by rw[vanish,leadingCoeff_zero])).elim
theorem NativeAt.wi3 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (n:NativeAt f z P Az)
 (clean:wjh f z) (zero:n.D.gj 1=0):
 (f.F.coeff 1).coeff 2=0:=
 clean (n.wje.symm.trans zero)
end ProximityPrize.SubmissionBinaryLower.ucb
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ucB (planeMap planeValue)
open ubi ucZ ubY
open ubx (A ufs)
open udD (G_val)
open udR ucF uby
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
abbrev wcl (q:ℕ):=2000000000*q
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucq ucZ
open uck ucz ucK ujb
open udC ueF ueK und
open ucV ufW
open ubl (wY)
open ubx (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
private theorem uBlG (F:ContactPoly (Polynomial K)) (slope:F.natDegree=1)
 (inv:contactDeriv F=0):
 (F.coeff 1).derivative=0/\(F.coeff 0).derivative=dXBi (F.coeff 1):=by
 have f2:F.coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 have z:dXBi (0:BiPoly (Polynomial K))=0:=by ext j a;simp[coeff_dXBi]
 constructor
 ·have h:=congrArg (fun g:ContactPoly (Polynomial K) =>g.coeff 2) inv
  simpa [uhv,f2,z] using h
 ·have h:=congrArg (fun g:ContactPoly (Polynomial K) =>g.coeff 1) inv
  simp only[uhv,one_ne_zero,ite_false,Nat.sub_self,coeff_zero] at h
  linear_combination h-CharTwo.add_self_eq_zero (dXBi (F.coeff 1))
private theorem uDBC {R:Type*} [CommRing R] [CharP R 2]
 (p:R[X]) (dg:p.natDegree<=4) (even:p.derivative=0) (middle:p.coeff 2=0):
 p=C (p.coeff 0)+C (p.coeff 4)*X^4:=by
 have first:p.coeff 1=0:=by
  have h:=congrArg (fun q:R[X] =>q.coeff 0) even
  simpa [coeff_derivative] using h
 have third:p.coeff 3=0:=by
  have h:=congrArg (fun q:R[X] =>q.coeff 2) even
  simpa only [coeff_derivative,show 2+1=3 by decide,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add,mul_one,coeff_zero] using h
 rw[C_mul_X_pow_eq_monomial]
 apply Polynomial.ext
 intro n
 by_cases hi:n<=4
 ·interval_cases n<;>simp[first,third,middle,coeff_monomial]
 ·simp[coeff_eq_zero_of_natDegree_lt (dg.trans_lt (by omega:4< n)),coeff_monomial,coeff_C,
   show n≠0 by omega,show n≠4 by omega,show 4≠n by omega]
private theorem uAW7 (x:K) (y:K[X]) (p:BiPoly (Polynomial K))
 (form:p=C (p.coeff 0)+C (p.coeff 4)*X^4):
 ordinateHom x y p=
  C (((p.coeff 0).eval (C x))+((p.coeff 4).eval (C x))*y^4)+
  C ((p.coeff 4).eval (C x))*X^4:=by
 have t:(X+C y:K[X][X])^4=X^4+(C y)^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 calc
  ordinateHom x y p=ordinateHom x y (C (p.coeff 0)+C (p.coeff 4)*X^4):=
   congrArg (ordinateHom x y) form
  _=_:=by
   unfold ordinateHom
   simp only[RingHom.comp_apply,coe_compRingHom,Polynomial.coe_mapRingHom,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.coe_evalRingHom,add_comp,mul_comp,C_comp,pow_comp,X_comp,t,map_mul,map_pow,map_add]
   ring
private theorem uDLk (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
 (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (deg:(F.coeff 1).natDegree<=4) (mid:(F.coeff 1).coeff 2=0):
 (ordinateHom x y (F.coeff 0)).coeff 3=0:=by
 have sd:=uBlG F slope inv
 have form:=uDBC (F.coeff 1) deg sd.1 mid
 have dx:dXBi (F.coeff 1)=C ((dXBi (F.coeff 1)).coeff 0)+C ((dXBi (F.coeff 1)).coeff 4)*X^4:=by
  rw[C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro j
  simp only[coeff_dXBi]
  have h:=congrArg (fun p:BiPoly (Polynomial K) =>p.coeff j) form
  rw[C_mul_X_pow_eq_monomial] at h
  by_cases a:j=0
  ·subst j;simp
  by_cases b:j=4
  ·subst j;simp
  ·simp[a,b,show 4≠j from Ne.symm b] at h
   simp[h,coeff_C,a,b,show 4≠j from Ne.symm b]
 have ds:(ordinateHom x y (F.coeff 0)).derivative=ordinateHom x y ((F.coeff 0).derivative):=by
  change (taylor y (evalXAt (F.coeff 0) x)).derivative=
   taylor y (evalXAt ((F.coeff 0).derivative) x)
  unfold evalXAt
  rw[<-taylor_derivative,derivative_map]
 rw[sd.2,uAW7 x y _ dx] at ds
 have h (a b:K[X]):(C a+C b*X^4:K[X][X]).coeff 2=0:=by
  rw[coeff_add,coeff_C,ite_eq_right (by decide:(2:ℕ)≠0),coeff_C_mul_X_pow,
   ite_eq_right (by decide:(2:ℕ)≠4),zero_add]
 have e:=(congrArg (fun p:K[X][X] =>p.coeff 2) ds).trans (h _ _)
 simpa [coeff_derivative,CharTwo.two_eq_zero] using e
theorem uCBW {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (mid:(f.F.coeff 1).coeff 2=0) (i:I)
 (two:f.k i=2) (exception:exceptional f i):
 ∃ L:Fibre K,L≠0/\Bounds L 0 1 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(X:Fibre K)^4*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 obtain ⟨A,ad,al,ae⟩:=tail_data f i exception
 have z:g.coeff 3=0:=uDLk f.F x y f.slope f.invariant f.quartic.le mid
 have expr:g=X^3*A:=by simpa only [two] using ae
 rw[expr,coeff_X_pow_mul',ite_eq_left le_rfl,show 3-3=0 by decide] at z
 obtain ⟨L,Lf⟩:=X_dvd_iff.mpr z
 have Ln:L≠0:=by
  intro h
  have a:A=0:=by rw[Lf,h,mul_zero]
  exact leading_ne f i exception (by rw[<-al,a,leadingCoeff_zero])
 have hd:L.natDegree<=1:=by
  rw[Lf,natDegree_mul X_ne_zero Ln,natDegree_X,two] at ad
  omega
 have hz (j:ℕ):(L.coeff j).natDegree<=H:=by
  have h:=u1F f i height exception A ae (j+1)
  rw[Lf,coeff_X_mul] at h
  exact h
 let Q:Fibre K:=L.map C
 have hp:(localized x y f.fc).coeff 0=g.map C:=by
  have ex:ordinateHom x y (f.F.coeff 1)=0:=by
   change taylor y (evalXAt (f.F.coeff 1) x)=0
   rw[show evalXAt (f.F.coeff 1) x=0 from exception,map_zero]
  change (localized x y f.fc).coeff 0=_
  rw[u2N,<-f.eq,u2M _ _ f.F f.slope.le,ex,Polynomial.map_zero,zero_mul,add_zero]
 have eq:g=X^4*L:=by
  rw[expr,Lf,<-mul_assoc,<-pow_succ]
 refine ⟨Q,(Polynomial.map_ne_zero_iff C_injective).mpr Ln,?_,?_⟩
 ·have support (a j l:ℕ) (nz:c3 Q a j l≠0):a=0/\j<=1/\l<=H:=by
   have a0:a=0:=by
    by_contra n
    apply nz
    simp[Q,c3,coeff_map,coeff_C,n]
   have ne:(L.coeff j).coeff l≠0:=by
    simpa only [Q,c3,coeff_map,coeff_C_zero,a0] using nz
   exact ⟨a0,(le_natDegree_of_ne_zero (fun h =>ne (by rw[h,coeff_zero]))).trans hd,
    (le_natDegree_of_ne_zero ne).trans (hz j)⟩
  exact ⟨fun a j l e =>by simp[(support a j l e).1],
   fun a j l e =>by simpa using (support a j l e).2.1,
   fun a j l e =>by simpa using (support a j l e).2.2⟩
 ·change (localized x y f.fc).coeff 0=_
  rw[hp,eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end ProximityPrize.SubmissionBinaryLower.uoj
namespace ProximityPrize.SubmissionBinaryLower.uld
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ucb
open udj (regular three)
open ueK (exceptional)
open uda (resultantOrder)
open udD (G_val)
open ucg (uAed u7M)
open scoped Classical BigOperators
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
noncomputable def finiteOnes {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):Finset I:=
 if marks then Finset.univ.filter (fun i =>f.k i=1/\exceptional f i) else ∅
theorem zvn {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {marks:Bool}
 {i:I} (hit:i∈finiteOnes f marks):f.k i=1/\exceptional f i:=by
 unfold finiteOnes at hit
 split_ifs at hit
 ·exact (Finset.mem_filter.mp hit).2
 ·simp at hit
theorem upI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 three f⊆Az:=by
 intro i hi
 rw[<-d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem uz9 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (cap:∀ i,f.k i<=3):
 G_val f.WF f.k Az=(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1)):=by
 have gp:G_val f.WF f.k Az=G_val d.D.W_F d.D.k d.D.Az:=by rw[d.weight,d.orders,d.fitSet]
 rw[gp,gap_native]
 rw[Finset.sum_sub_distrib,<-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,<-Nat.cast_sum]
 have s:=uAed d cap id
 have a:=d.D.u9z
 rw[d.fitSet] at a
 simp only[id_eq,zero_mul,zero_add,one_mul] at s
 rw[s,d.weight]
 push_cast
 have h3:=u7M d cap
 omega
end ProximityPrize.SubmissionBinaryLower.uld
namespace ProximityPrize.SubmissionBinaryLower.uqb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ueK
open scoped Classical
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
noncomputable def wtG {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter (fun i =>f.k i=1/\¬exceptional f i)
theorem uDG9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (wtG f).card=ucg.count f.k 1-(uld.finiteOnes f).card:=by
 classical
 let allOnes:=Finset.univ.filter (fun i:I =>f.k i=1)
 have h:=Finset.card_filter_add_card_filter_not (s:=allOnes) (exceptional f)
 have e₀:allOnes.filter (exceptional f)=uld.finiteOnes f:=by
  simp only[allOnes,uld.finiteOnes,Bool.true_eq,ite_true,Finset.filter_filter]
 have e₁:allOnes.filter (fun i => ¬exceptional f i)=wtG f:=by
  simp only[allOnes,wtG,Finset.filter_filter]
 rw[e₀,e₁] at h
 change (uld.finiteOnes f).card+(wtG f).card=ucg.count f.k 1 at h
 omega
end ProximityPrize.SubmissionBinaryLower.uqb
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ucb
open ueK (exceptional)
open udj (regular three)
open uda (resultantOrder)
open udD (G_val)
open scoped BigOperators Classical
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
structure Plan where
 m:ℕ
 s:ℕ
 b:ℕ
 J:ℕ
 boost:ℕ
 seed:ℕ
 r:ℕ
 u:ℕ
 v:ℕ
 tilt:ℕ
noncomputable def Plan.base (p:Plan):ℕ:=p.m-p.b
noncomputable def regularSites {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i =>(f.k i=1\/f.k i=2)/\¬exceptional f i
noncomputable def wfV {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i =>(f.k i=1\/f.k i=2)/\exceptional f i
noncomputable def ex1 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i =>f.k i=1/\exceptional f i
noncomputable def ex2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i =>f.k i=2/\exceptional f i
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (p:Plan) (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=1 then (if exceptional f i then p.u else p.r)
 else if f.k i=2 then (if exceptional f i then p.v else p.b) else 0
noncomputable def primary {u₀ u₁:I->K} {q:ℕ} (p:Plan) (f:Model u₀ u₁ q) (i:I):ℕ:=
 (p.base+(4-2*f.k i)*p.tilt)+missed p f i+(if f.k i=3 then p.b+p.boost else 0)
noncomputable def wja {u₀ u₁:I->K} {q:ℕ} (p:Plan) (f:Model u₀ u₁ q) (i:I):ℕ:=
 primary p f i-(if f.k i=1 then p.s else 0)
noncomputable def tailDegree {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=1 then 4 else 1
noncomputable def zc8 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=1 then 1 else 4
theorem uCXZ {u₀ u₁:I->K} {q:ℕ} (p:Plan) (f:Model u₀ u₁ q) (i:I)
 (n:missed p f i≠0):i∈regularSites f\/i∈wfV f:=by
 have possible:f.k i=1\/f.k i=2:=by
  by_contra h
  push_neg at h
  exact n (by simp[missed,h.1,h.2])
 by_cases a:exceptional f i
 ·exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,possible,a⟩)
 ·exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,possible,a⟩)
private theorem uAma {J:Type} [Fintype J] [DecidableEq J] (s:Finset J) (c:ℕ):
 (∑ i:J,if i∈s then c else 0)=c*s.card:=by
 classical
 rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,smul_eq_mul,mul_comm]
theorem Vok {u₀ u₁:I->K} {q:ℕ} (p:Plan) (hr:p.r=0) (f:Model u₀ u₁ q)
 (cap:∀ i,f.k i<=3):
 (∑ i,missed p f i)=p.b*(regular f).card+p.u*(ex1 f).card+p.v*(ex2 f).card:=by
 have pt (i:I):missed p f i=
  (if i∈regular f then p.b else 0)+(if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0):=by
  have hreg:i∈regular f↔f.k i=2/\¬exceptional f i:=by
   simp only[regular,Finset.mem_filter,Finset.mem_univ,true_and]
  have hex1:i∈ex1 f↔f.k i=1/\exceptional f i:=by
   simp only[ex1,Finset.mem_filter,Finset.mem_univ,true_and]
  have hex2:i∈ex2 f↔f.k i=2/\exceptional f i:=by
   simp only[ex2,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only[hreg,hex1,hex2]
  have hk:=cap i
  by_cases h1:f.k i=1
  ·by_cases e:exceptional f i<;>simp[missed,hr,h1,e]
  ·by_cases h2:f.k i=2
   ·by_cases e:exceptional f i<;>simp[missed,hr,h1,h2,e]
   ·simp[missed,hr,h1,h2]
 calc
  (∑ i,missed p f i)
   =∑ i,((if i∈regular f then p.b else 0)+(if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)):=
    Finset.sum_congr rfl fun i _ =>pt i
  _=(∑ i,if i∈regular f then p.b else 0)+(∑ i,if i∈ex1 f then p.u else 0) +
   (∑ i,if i∈ex2 f then p.v else 0):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
  _=p.b*(regular f).card+p.u*(ex1 f).card+p.v*(ex2 f).card:=by
   rw[uAma,uAma,uAma]
theorem uC96 {u₀ u₁:I->K} {q:ℕ} (p:Plan) (hr:p.r=0) (hb:p.boost=0)
 (f:Model u₀ u₁ q) (cap:∀ i,f.k i<=3) (i:I):
 primary p f i=(p.base+(4-2*f.k i)*p.tilt)+(if i∈regular f then p.b else 0)+(if i∈three f then p.b else 0)+
  ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)):=by
 have hreg:i∈regular f↔f.k i=2/\¬exceptional f i:=by
  simp only[regular,Finset.mem_filter,Finset.mem_univ,true_and]
 have hthr:i∈three f↔f.k i=3:=by
  simp only[three,Finset.mem_filter,Finset.mem_univ,true_and]
 have hex1:i∈ex1 f↔f.k i=1/\exceptional f i:=by
  simp only[ex1,Finset.mem_filter,Finset.mem_univ,true_and]
 have hex2:i∈ex2 f↔f.k i=2/\exceptional f i:=by
  simp only[ex2,Finset.mem_filter,Finset.mem_univ,true_and]
 simp only[hreg,hthr,hex1,hex2]
 by_cases h1:f.k i=1
 ·by_cases e:exceptional f i<;>simp[primary,missed,hr,hb,h1,e,Nat.add_assoc]
 ·by_cases h2:f.k i=2
  ·by_cases e:exceptional f i<;>simp[primary,missed,hr,hb,h1,h2,e,Nat.add_assoc]
  ·by_cases h3:f.k i=3<;>simp[primary,missed,hr,hb,h1,h2,h3,Nat.add_assoc]
private theorem uCc4 (base s k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (base+r+t+e) k s<=l+2*r):
 (2*(base:ℤ))+2*t+(s:ℤ)*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem uDg2 {J:Type} [DecidableEq J] (A B:Finset J) (hBA:B ⊆ A) (c:ℤ):
 (∑ i∈A,if i∈B then c else 0)=c*(B.card:ℤ):=by
 classical
 rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hBA,
  Finset.sum_const,nsmul_eq_mul,mul_comm]
theorem Fha {u₀ u₁:I->K} {q:ℕ} (p:Plan)
 (hboost:p.boost=0) (hr:p.r=0)
 {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I}
 (d:NativeAt f z P Az) (cap:∀ i,f.k i<=3) (L:I->ℕ)
 (low:∀ i,resultantOrder (primary p f i) (f.k i) p.s<=L i+(if i∈regular f then 2*p.b else 0)):
 (2*((p.base:ℤ)+3*p.tilt))*Az.card+2*((p.b:ℤ)+2*p.tilt)*(three f).card+((p.s:ℤ)-2*p.tilt)*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
  (2*((p.base:ℤ)+3*p.tilt))+(if i∈three f then (2*((p.b:ℤ)+2*p.tilt)) else 0)+((p.s:ℤ)-2*p.tilt)*(2*(f.k i:ℤ)-1)<=L i:=by
  have li:=low i
  rw[uC96 p hr hboost f cap i] at li
  have h:=uCc4 (p.base+(4-2*f.k i)*p.tilt) p.s (f.k i) (if i∈regular f then p.b else 0)
   (if i∈three f then p.b else 0)
   ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)) (L i) (cap i)
   (by simpa only [mul_ite,mul_zero] using li)
  have eq:
   2*((p.base:ℤ)+3*p.tilt)+(if i∈three f then 2*((p.b:ℤ)+2*p.tilt) else 0)+
    ((p.s:ℤ)-2*p.tilt)*(2*(f.k i:ℤ)-1)=
   2*((p.base+(4-2*f.k i)*p.tilt:ℕ):ℤ)+2*((if i∈three f then p.b else 0:ℕ):ℤ)+
    (p.s:ℤ)*(2*(f.k i:ℤ)-1):=by
   have hi:=cap i
   have ht:i∈three f↔f.k i=3:=by simp[three]
   simp only [ht]
   interval_cases v:f.k i<;>norm_num<;>ring
  exact eq.trans_le h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _ =>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  uDg2 Az (three f) (uld.upI d) (2*((p.b:ℤ)+2*p.tilt)),
  <- Finset.mul_sum] at h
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
open udH (BadRows)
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
noncomputable def uCZY (F:ContactPoly (Polynomial K)):
 Global K w W s q T→ₗ[K] BiPoly (Polynomial K) where
 toFun u:=resultant F (source q T u) 1 s
 map_add' u v:=by
  simp only[source_add,unr,coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  rw[uACE]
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
local notation (priority:=high) "X" =>Polynomial.X
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
theorem uBdp {w W WF s q T H J:ℕ}
 (hw:1< w) (hs:1<=s)
 (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
 (regularSites:Finset I) (depth:ℕ)
 (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
 (cover:∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
 (mark:∀ i,b i≠0->
  (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (quartic:(F.coeff 1).natDegree=4)
 (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (kreg:∀ r,k (reg r)=2)
 (regF:∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
 (rho:K[X]) (pn:rho≠0) (away:∀ i,rho.eval (x i)≠0) (extra old:ℕ)
 (wide:W=old+extra*rho.natDegree) (extDiv:umZ (rho^extra)∣resultant F (source q T u) 1 s)
 (proper:resultant F (source q T u) 1 s≠0)
 (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
 (primary:∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
  localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
 (regTests:∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s->
  ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
 (L:E->Fibre K)
 (exForm:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
  (X:Fibre K)^(er r)*L r)
 (exTests:∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
  ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
 ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
  excluded.card<=Fintype.card R*H/\
  (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q' w+2*depth*regularSites.card<=old+s*(WF-(w-1))/\
  (∀ i,resultantOrder (m i) (k i) s<=
   lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
  ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0->
   (∀ i,i∈fits↔P.eval (x i)=(y i).eval z)->
   IsCoprime rho (((ubu F z).coeff 1).eval P)->
   old<(∑ i,if i∈fits then 2*m i else 2*b i)->
   BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Ftop:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
 have loc (i:I) (hi:i∈regularSites):
  C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 obtain ⟨excluded,loss,zcap,_,captures⟩:=uBXJ hw hs x y reg ex k m b br be er
  mark fc F heq height irr slope inv quartic ord kreg regF u v rho pn away extra extDiv proper qcap primary regTests L exForm exTests
 have oldLoc:locator x regularSites depth∣Q:=by
  obtain ⟨u,_,eq⟩:=factored x regularSites depth Q proper loc
  exact ⟨u,eq⟩
 have weight:ubm Q w<=(old+s*(WF-(w-1)))+extra*rho.natDegree:=by
  have h:ubm Q w<=W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    uu4 F G w WF W 1 s fweight Gw (by simpa using hwf)
  omega
 obtain ⟨U,un,eq,deg,wt,zs,ords,drop⟩:=uCCJ rho pn x regularSites depth extra w _
  (T+s*H) away Q proper oldLoc extDiv weight zcap
 refine ⟨U,excluded,un,deg.trans qcap,loss,zs,wt,?_,?_⟩
 ·intro i
  have h:resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i):=(ordGE_iff proper _ _ _).mp (ordR i)
  have t:=ords i (y i)
  omega
 ·intro z hz P fits pd onF agree cop load
  have load':old<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Finset.sum_le_sum ?_)
   intro i _
   by_cases h:i∈fits
   ·simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   ·simp only[ite_eq_right h,ite_eq_right (fun e =>h ((agree i).mpr e)),le_refl]
  exact drop z P (captures z hz P pd onF cop (by omega))
open udR ucF uby ueF
variable [Fintype E]
end
end ProximityPrize.SubmissionBinaryLower.uda
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.B71EF
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
private theorem uAmE:affineMoments 1048575 2664 8119 2665=![3552445,6309142320,0,6615605753622840,0xb7759342ff54ef5e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2664 8119 8119=![18084628,84659408328,0,88771716579726048,0x1ac6c13247781b454a,0,0,0]:=by
 apply udB 1048575 2664 8119 2665 2727 0 2664 0 2665 0 0 (by decide) _ _ uAmE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2664 8119 8120=![18087292,84681037344,0,88794396221631132,0x1ac94f6101cf1e40ae,0,0,0]:=by
 rw[show (8120:ℕ)=8119+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2664 8119 10784=![21635740,116643682260,3152795604,0x1b287f39f55192c,0x2b3b36373ddaaa7968,0x1b19d8bfd8bfe7fca,29797859008416,4200311499540]:=by
 apply udB 1048575 2664 8119 8120 1332 1 2664 2 2662 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAa0:affineMoments 1048575 2663 8115 2664=![3549780,6302042760,0,6608161336045620,0xb72f1e3a564e5dbe,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2663 8115 8116=![18071182,84565140202,0,88672869404673676,0x1abc96faa2dfc5c014,0,0,0]:=by
 apply udB 1048575 2663 8115 2664 2726 0 2663 0 2664 0 0 (by decide) _ _ uAa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2663 8115 10778=![21616966,116488424518,3149247156,0x1b1f3e2f1d89280,0x2b2749e8886ace2922,0x1b0ebd14ee7818172,29750150127720,4194009456780]:=by
 apply udB 1048575 2663 8115 8116 1331 1 2662 2 2662 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2663 8115 10779=![21616966,116488424518,3149247156,0x1b1f3e2f1d89280,0x2b2749e8886ace2922,0x1b0ebd14ee7818172,29750150127720,4194009456780]:=by
 rw[show (10779:ℕ)=10778+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,867,7193231360,180,149,428016,8917330620,(if q=1 then 16108464828 else 27759351509),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 2679 18775 20231156119 227012999 q (665632634*q)
  (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem xpF:rankKerD 2679 2664=12771524700/\localMoment 2679 2664=36260591009890:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xrn:rankKerD 2679 2663=12767934720/\localMoment 2679 2663=36244618205330:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xtv:rankKerD 2680 2664=12782256640/\localMoment 2680 2664=36298855287550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xqw:rankKerD 2678 2663=12757210803/\localMoment 2678 2663=36206396831840:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xqU:rankKerD 3854 2664=29057098725/\localMoment 3854 2664=0x5e66f64a32cc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xtk:rankKerD 3852 2663=29015000538/\localMoment 3852 2663=0x5e3883938182:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xqV:rankKerD 2716 2664=13172155594/\localMoment 2716 2664=37695475347010:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xtA:rankKerD 2713 2663=13135717463/\localMoment 2713 2663=37561197163690:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
 (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i))=
  (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
   5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
  ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
   (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
   (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\exceptional f i
private theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1))=2665:=by
 decide +kernel
private theorem uf7:
 (∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*(i:ℤ)+10783+5*i+1))=28739360:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ExceptionalRows (Fin n) 2664 10783 T H (fun _=>1)):ℤ) -
  Fintype.card (ExceptionalColumns (Fin n) 2664 10783 T H (fun _=>1) (fun _=>2))<=
  n*(5330*((T:ℤ)+1)+28739360*H):=by
 have single:
  (∑ i:Fin 1,(((testBox 2664 10783 T H i.val).card:ℤ)-(auxBox 2664 10783 T H 2 i.val).card))<=
   5330*((T:ℤ)+1)+28739360*H:=by
  have hsum:(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(10783+5*(i:ℤ)+1)*H))=
   5330*((T:ℤ)+1)+28739360*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(10783+5*(i:ℤ)+1)*H))=
    (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*(i:ℤ)+10783+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=10783+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2664:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2664 10783 T H (fun _=>1)):ℤ)=
  (n:ℤ)*(∑ i:Fin 1,((testBox 2664 10783 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2664 10783 T H (fun _=>1) (fun _=>2)):ℤ)=
  (n:ℤ)*(∑ i:Fin 1,((auxBox 2664 10783 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(2679*A+1175*(regular f).card+37*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 2679+(if i∈regular f then 1175 else 0)+(if i∈three f then 37 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1175 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (12840680119:ℤ)-2350*(n₀+n₁)+(-2276)*n₃-2348*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2664:ℤ)*(T+1)-q*(localMoment m 2664) -
  ((rankKerD (m-k) 2663:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2663))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=665520746*q
 (W+1)*((T+1)*21635740-q*116643682260-h*3152795604) -
  (T+1)*0x1b287f39f55192c+q*0x2b3b36373ddaaa7968+h*0x1b19d8bfd8bfe7fca -
  tau*((T+1)*3152795604-q*29797859008416-h*4200311499540)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=665520746*q
 (W-WF+2)*((T-H+1)*21616966-q*116488424518-h*3149247156) -
  (T-H+1)*0x1b1f3e2f1d89280+q*0x2b2749e8886ace2922+h*0x1b0ebd14ee7818172 -
  tau*((T-H+1)*3149247156-q*29750150127720-h*4194009456780)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=665520746*q
 n₀*localCost q T H 2679 0 +
 n₁*localCost q T H 2679 1 +
 nₑ*localCost q T H 2680 2 +
 nᵣ*localCost q T H 3854 2 +
 n₃*localCost q T H 2716 3 +
 nᵣ*((feeRows 3854 2664 1175 8119)*((T:ℤ)+2664*H+1)-82878062175*q) +
 nₑ*(5330*((T:ℤ)+1)+28739360*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def direct (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(8119+2664)+2664*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(8119+2664-5)+2663*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem direct_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:27355629278825<100000000*t+198386635*n₀+99168767*n₁-99098231*n₃+1052*E-16415829*tau):
 direct q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    xpF.1,xpF.2,
    xrn.1,xrn.2,
    xtv.1,xtv.2,
    xqw.1,xqw.2,
    xqU.1,xqU.2,
    xtk.1,xtk.2,
    xqV.1,xqV.2,
    xtA.1,xtA.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau:ℤ) (pass:direct q t n₀ n₁ n₃ E tau):
 0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau=
  (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
  ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
  (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
 ((2*(2679*1476740+1175*nr+37*n₃+1*E)-1:ℕ):ℤ)=
  affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(2679*1476740+1175*nr+37*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
 weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
  (if i∈Az then 2*primaryDepth f i else 2*missDepth f i)=
   (if i∈Az then 2*2679 else 0) +
   (if i∈regular f then 2*1175 else 0) +
   (if i∈three f then 2*37 else 0) +
   (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476740:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476740<=a)=>
  (by omega:2*(2679*1476740+1175*r+37*t+1*e)-1 <
   a*(2*2679)+r*(2*1175)+t*(2*37)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (2679+r+t+e) k 2664<=l+2*r):
 (2*2679:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2664*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5669630) (h2:ne+3*nt<=285962)
 (h3:w+2*1175*nr<=2*(2679*1476740+1175*nr+37*nt+1*ne)-1+2664*(wf-1048574)):
 w<=20231156119:=by
 omega
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 (hi:f.WF<=5669630) (charge:(excTwo f).card+3*(three f).card<=285962)
 (wt:ubm Q wY+2*1175*(regular f).card<=weight f+2664*(f.WF-(wY-1))):
 ubm Q wY<=20231156119:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476740:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=285962)
 (wt:ubm Q wY+2*1175*(regular f).card<=weight f+2664*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2664<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2350 else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(2679:ℤ)*((Az.card:ℤ)-(A:ℤ))<=227012999:=by
 classical
 have site (i:I):
  (5358:ℤ)+(if i∈three f then (74:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2664*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1175 else 0) (if i∈three f then 37 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2350*((regular f).card:ℤ)<=
  2*(2679*1476740+1175*((regular f).card:ℤ)+37*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2664*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(2679*1476740+1175*(regular f).card+37*(three f).card+1*(excTwo f).card):=
   (fun r t e=>(by omega:1<=2*(2679*1476740+1175*r+37*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(2679*1476740+1175*((regular f).card:ℤ)+37*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:((excTwo f).card:ℤ)<=285962:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(2679:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(227012999:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,localCost q T H (primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*localCost q T H 2679 0 +
  (count f.k 1:ℤ)*localCost q T H 2679 1 +
  (exceptionalCount f:ℤ)*localCost q T H 2680 2 +
  ((regular f).card:ℤ)*localCost q T H 3854 2 +
  (count f.k 3:ℤ)*localCost q T H 2716 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  localCost q T H (primaryDepth f i) (f.k i)=
  (if i∈s0 then localCost q T H 2679 0 else 0) +
  (if i∈s1 then localCost q T H 2679 1 else 0) +
  (if i∈s2e then localCost q T H 2680 2 else 0) +
  (if i∈s2r then localCost q T H 3854 2 else 0) +
  (if i∈s3 then localCost q T H 2716 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
 ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=3854/\missDepth f i=1175:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=>fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
 ∃ L:Fibre K,L≠0/\Bounds L 0 2 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 primaryDepth f i<=6782:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
 count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152/\
 (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=665520746*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5669630):
 wf<=2*(2679*1476740+1175*r+37*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(8119+2664)+h*2664<=665520746*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(8119+2664-5)+h*2663<=665520746*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=6782):
 q*(2664+2*pd)<=665520746*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=6782):
 q*(2663+2*(pd-k))<=665520746*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
 (h1:d<=665520746*q+2664*H):d<=665632634*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
private theorem payDirect {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:direct q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=665520746*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=285962:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  clear*-hc;omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(8119+2664)+2664*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476740:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(8119+2664-5)+2663*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(8119+2664)+h*2664<=T+1:=ugw hq height hseed
 have cr:q*(8119+2664-5)+h*2663<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2664 q T 8119 d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (weight f) 2664 q T 8119 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2664 q T 8119 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2663 q (T-H) 8115 d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (weight f-f.WF) 2663 q (T-H) 8115 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2663 q (T-H) 8115 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2664 q T 8119 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2663 q (T-H) 8115 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 2664 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 2663 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2664+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2663+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2664 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2663 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2663 q (T-H) 8115 d.natDegree h 2 +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows 3854 2664 1175 8119)*((T:ℤ)+2664*H+1)-82878062175*q) +
   (exceptionalCount f:ℤ)*(5330*((T:ℤ)+1)+28739360*H)) <
  rectangleDimension 1048575 (weight f) 2664 q T 8119 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 3854 2664 1175 8119 q (T+2664*H)):ℤ)=
  (feeRows 3854 2664 1175 8119:ℤ)*((T:ℤ)+2664*H+1)-82878062175*q:=by
  have hc:q*(8119+4*2664)<=T+2664*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 3854 2664 1175 8119 q (T+2664*H) (by decide) (by decide) hc
  have tm:ubo.usd 3854 2664 1175 8119=497268373050:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 3854 2664 1175 8119 q (T+2664*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2664 q T)) +
   (regular f).card*Fintype.card (ubo.TightTests 3854 2664 1175 8119 q (T+2664*H)) +
   Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2664 10783 T H (fun _=>1)) +
   Fintype.card (GradedSlots wY (weight f-f.WF) 2663 q (T-H) 8115 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2664 q T 8119 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2663 q (T-H))) +
   Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2664 10783 T H (fun _=>1) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=>exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2664 q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2664 1175 8119 q (T+2664*H))) +
   Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2664 10783 T H (fun _=>1)) +
   Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2663 q (T-mixed q f.F) 8115 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2664 q T 8119 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2663 q (T-H))) +
   Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2664 10783 T H (fun _=>1) (fun _=>2)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2664 1175 8119 q (T+2664*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 3854 2664 1175 8119 q (T+2664*H)):=by
   exact ugx (fun j=>primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2663 q (T-mixed q f.F) 8115 d.natDegree h)=
   Fintype.card (GradedSlots wY (weight f-f.WF) 2663 q (T-H) 8115 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1175:ℕ)=1175:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,r j=i/\1175=missDepth f i)\/(∃ j,e j=i/\1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=u7V
  (J:=8119) (JB:=10783) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1175 f.k (primaryDepth f) (missDepth f)
  (fun _=>1175) (fun _=>1) (fun _=>3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>2) (fun _=>by decide) Ln (fun _=>by decide) Lb Lf num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=665632634*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=285962:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=20231156119:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2679:ℤ)*((Az z).card-(A:ℤ))<=227012999:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 2679 18775 (665632634*q) 20231156119 227012999
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.B71EF
end
namespace ProximityPrize.SubmissionBinaryLower.B76Eighth
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K76" =>BinaryIRSProfile.Field
local notation "I76" =>BinaryIRSProfile.Index
private theorem uAmE:affineMoments 1048575 2484 7255 2485=![3088855,5115143880,0,5363609436399060,0x8ab0ea629b6eb341,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2484 7255 7255=![14939920,62823906090,0,0xea09790c708de2,0x11caf316ebfd553947,0,0,0]:=by
 apply udB 1048575 2484 7255 2485 2385 0 2484 0 2485 0 0 (by decide) _ _ uAmE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2484 7255 7256=![14942404,62841927510,0,0xea1aa8cdee8348,0x11ccda275085fac6f1,0,0,0]:=by
 rw[show (7256:ℕ)=7255+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2484 7255 9740=![18027532,87780559284,2556028134,92044477565531532,0x1d51c7937c15b00570,0x13c0e445b31107963,21719209675680,3175225563510]:=by
 apply udB 1048575 2484 7255 7256 1242 1 2484 2 2482 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAa0:affineMoments 1048575 2483 7251 2484=![3086370,5108971140,0,5357136858639930,0x8a77cba2b95130f9,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2483 7251 7252=![14927698,62746636372,0,0xe9bfc864ed869a,0x11c377ea94df83ddc9,0,0,0]:=by
 apply udB 1048575 2483 7251 2484 2384 0 2483 0 2484 0 0 (by decide) _ _ uAa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2483 7251 9734=![18010342,87651831022,2552943006,91909496358555736,0x1d42de1050b11dff36,0x13b81cfaf19cb70d3,21681506328876,3170116592370]:=by
 apply udB 1048575 2483 7251 7252 1241 1 2482 2 2482 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2483 7251 9735=![18010342,87651831022,2552943006,91909496358555736,0x1d42de1050b11dff36,0x13b81cfaf19cb70d3,21681506328876,3170116592370]:=by
 rw[show (9735:ℕ)=9734+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,855,6575084158,180,151,428014,8789306366,(if q=1 then 15362293372 else 26331017409),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 2368 17191 18492440839 223745999 q (675334925*q)
  (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem xpF:rankKerD 2368 2484=9183229504/\localMoment 2368 2484=23585162956272:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xrn:rankKerD 2368 2483=9180424608/\localMoment 2368 2483=23573769468720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zno:rankKerD 2367 2483=9171739968/\localMoment 2367 2483=23545910283792:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xtv:rankKerD 2390 2484=9375573260/\localMoment 2390 2484=24204225270120:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xqw:rankKerD 2388 2483=9355137658/\localMoment 2388 2483=24135853435345:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xqU:rankKerD 3475 2484=21839873770/\localMoment 3475 2484=71100156900135:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xtk:rankKerD 3473 2483=21804994773/\localMoment 3473 2483=70949725275795:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xqV:rankKerD 2403 2484=9490339314/\localMoment 2403 2484=24575379999507:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xtA:rankKerD 2400 2483=9460900400/\localMoment 2400 2483=24477609636200:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem charge_gap (wf:ℕ) (k:I76->ℕ) (Az:Finset I76):
 (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i))=
  (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
   5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
  ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I76):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
   (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
   (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q):Finset I76:=
 Finset.univ.filter fun i:I76=>f.k i=2/\exceptional f i
private theorem ue9 {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I76=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 22,((2484:ℤ)+2*i+1))=55132:=by
 rw[(stepTwoSums 2484 9739 22).1];norm_num
private theorem uf7:
 (∑ i∈Finset.range 22,((2484:ℤ)+2*i+1)*(2*(i:ℤ)+9739+5*i+1))=541050279:=by
 apply mul_left_cancel₀ (by decide:(6:ℤ)≠0)
 rw[(stepTwoSums 2484 9739 22).2];norm_num
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 2484 9739 T H (fun _=>22)):ℤ) -
  Fintype.card (ud7 (Fin n) 2484 9739 T H (fun _=>22) (fun _=>2))<=
  n*(110264*((T:ℤ)+1)+541050279*H):=by
 have single:
  (∑ i:Fin 22,(((ugH 2484 9739 T H i.val).card:ℤ)-(ugN 2484 9739 T H 2 i.val).card))<=
   110264*((T:ℤ)+1)+541050279*H:=by
  have hsum:(∑ i∈Finset.range 22,((2484:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(9739+5*(i:ℤ)+1)*H))=
   110264*((T:ℤ)+1)+541050279*H:=by
   have hsplit:(∑ i∈Finset.range 22,((2484:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(9739+5*(i:ℤ)+1)*H))=
    (2*((T:ℤ)+1))*(∑ i∈Finset.range 22,((2484:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 22,((2484:ℤ)+2*i+1)*(2*(i:ℤ)+9739+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=9739+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2484:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2484 9739 T H (fun _=>22)):ℤ)=
  (n:ℤ)*(∑ i:Fin 22,((ugH 2484 9739 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2484 9739 T H (fun _=>22) (fun _=>2)):ℤ)=
  (n:ℤ)*(∑ i:Fin 22,((ugN 2484 9739 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(2368*A+1107*(regular f).card+35*(three f).card+22*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) (i:I76):ℕ:=
 2368+(if i∈regular f then 1107 else 0)+(if i∈three f then 35 else 0)+(if i∈excTwo f then 22 else 0)
noncomputable def missDepth {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) (i:I76):ℕ:=
 (if i∈regular f then 1107 else 0)+(if i∈excTwo f then 22 else 0)
noncomputable def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (11636935167:ℤ)-2214*(n₀+n₁)+(-2144)*n₃-2170*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2484:ℤ)*(T+1)-q*(localMoment m 2484) -
  ((rankKerD (m-k) 2483:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2483))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=675230597*q
 (W+1)*((T+1)*18027532-q*87780559284-h*2556028134) -
  (T+1)*92044477565531532+q*0x1d51c7937c15b00570+h*0x13c0e445b31107963 -
  tau*((T+1)*2556028134-q*21719209675680-h*3175225563510)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=675230597*q
 (W-WF+2)*((T-H+1)*18010342-q*87651831022-h*2552943006) -
  (T-H+1)*91909496358555736+q*0x1d42de1050b11dff36+h*0x13b81cfaf19cb70d3 -
  tau*((T-H+1)*2552943006-q*21681506328876-h*3170116592370)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=675230597*q
 n₀*localCost q T H 2368 0 +
 n₁*localCost q T H 2368 1 +
 nₑ*localCost q T H 2390 2 +
 nᵣ*localCost q T H 3475 2 +
 n₃*localCost q T H 2403 3 +
 nᵣ*((feeRows 3475 2484 1107 7255)*((T:ℤ)+2484*H+1)-65517169176*q) +
 nₑ*(110264*((T:ℤ)+1)+541050279*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(7255+2484)+2484*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(7255+2484-5)+2483*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:27210548828190<100000000*t+192752603*n₀+96311776*n₁-96330547*n₃-57034*E-17130455*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    xpF.1,xpF.2,
    xrn.1,xrn.2,zno.1,zno.2,
    xtv.1,xtv.2,
    xqw.1,xqw.2,
    xqU.1,xqU.2,
    xtk.1,xtk.2,
    xqV.1,xqV.2,
    xtA.1,xtA.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
 0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau=
  (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
  ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
  (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
 ((2*(2368*1476740+1107*nr+35*n₃+22*E)-1:ℕ):ℤ)=
  affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(2368*1476740+1107*nr+35*n₃+22*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I76) (many:A<=Az.card) (forced:three f ⊆ Az):
 weight f < ∑ i:I76,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I76):
  (if i∈Az then 2*primaryDepth f i else 2*missDepth f i)=
   (if i∈Az then 2*2368 else 0) +
   (if i∈regular f then 2*1107 else 0) +
   (if i∈three f then 2*35 else 0) +
   (if i∈excTwo f then 2*22 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I76) (c:ℕ):(∑ i:I76,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476740:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476740<=a)=>
  (by omega:2*(2368*1476740+1107*r+35*t+22*e)-1 <
   a*(2*2368)+r*(2*1107)+t*(2*35)+e*(2*22)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (2368+r+t+e) k 2484<=l+2*r):
 (2*2368:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2484*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5669630) (h2:ne+3*nt<=285962)
 (h3:w+2*1107*nr<=2*(2368*1476740+1107*nr+35*nt+22*ne)-1+2484*(wf-1048574)):
 w<=18492440839:=by
 have hh:wf-1048574<=4621056:=by clear*-h1;omega
 have step:=h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left _ hh))
 linarith only[step,h2,Nat.zero_le nt]
private theorem ufw {u₀ u₁:I76->K76} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K76)}
 (hi:f.WF<=5669630) (charge:(excTwo f).card+3*(three f).card<=285962)
 (wt:ubm Q wY+2*1107*(regular f).card<=weight f+2484*(f.WF-(wY-1))):
 ubm Q wY<=18492440839:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476740:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I76->K76} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K76)}
 {Az:Finset I76} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=285962)
 (wt:ubm Q wY+2*1107*(regular f).card<=weight f+2484*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2484<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2214 else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(2368:ℤ)*((Az.card:ℤ)-(A:ℤ))<=223745999:=by
 classical
 have site (i:I76):
  (4736:ℤ)+(if i∈three f then (70:ℤ) else 0)+(if i∈excTwo f then (44:ℤ) else 0)+2484*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1107 else 0) (if i∈three f then 35 else 0)
   (if i∈excTwo f then 22 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2214*((regular f).card:ℤ)<=
  2*(2368*1476740+1107*((regular f).card:ℤ)+35*((three f).card:ℤ)+22*((excTwo f).card:ℤ))-1+2484*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(2368*1476740+1107*(regular f).card+35*(three f).card+22*(excTwo f).card):=
   (fun r t e=>(by omega:1<=2*(2368*1476740+1107*r+35*t+22*e))) _ _ _
  have hW:(weight f:ℤ)=2*(2368*1476740+1107*((regular f).card:ℤ)+35*((three f).card:ℤ)+22*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:((excTwo f).card:ℤ)<=285962:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(2368:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(223745999:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I76->K76} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I76,localCost q T H (primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*localCost q T H 2368 0 +
  (count f.k 1:ℤ)*localCost q T H 2368 1 +
  (exceptionalCount f:ℤ)*localCost q T H 2390 2 +
  ((regular f).card:ℤ)*localCost q T H 3475 2 +
  (count f.k 3:ℤ)*localCost q T H 2403 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I76=>f.k i=0
 let s1:=Finset.univ.filter fun i:I76=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I76=>f.k i=3
 have hpart: ∀ i:I76,
  localCost q T H (primaryDepth f i) (f.k i)=
  (if i∈s0 then localCost q T H 2368 0 else 0) +
  (if i∈s1 then localCost q T H 2368 1 else 0) +
  (if i∈s2e then localCost q T H 2390 2 else 0) +
  (if i∈s2r then localCost q T H 3475 2 else 0) +
  (if i∈s3 then localCost q T H 2403 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I76):
 ∃ r:Fin S.card->I76,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I76) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=3475/\missDepth f i=1107:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=>fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I76) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=22:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I76->K76} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I76) (hi:i∈excTwo f):
 ∃ L:Fibre K76,L≠0/\Bounds L 0 2 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K76)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) (i:I76):
 primaryDepth f i<=3532:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
 count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152/\
 (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I76) f.k kcap (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) {i:I76} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=675230597*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5669630):
 wf<=2*(2368*1476740+1107*r+35*t+22*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(7255+2484)+h*2484<=675230597*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(7255+2484-5)+h*2483<=675230597*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=3532):
 q*(2484+2*pd)<=675230597*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=3532):
 q*(2483+2*(pd-k))<=675230597*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
 (h1:d<=675230597*q+2484*H):d<=675334925*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I76->K76} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K76[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K76) (P:K76->K76[X]) (Az:K76->Finset I76)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=675230597*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=285962:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  clear*-hc;omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(7255+2484)+2484*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476740:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(7255+2484-5)+2483*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(7255+2484)+h*2484<=T+1:=ugw hq height hseed
 have cr:q*(7255+2484-5)+h*2483<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2484 q T 7255 d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (weight f) 2484 q T 7255 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2484 q T 7255 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2483 q (T-H) 7251 d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (weight f-f.WF) 2483 q (T-H) 7251 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2483 q (T-H) 7251 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2484 q T 7255 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2483 q (T-H) 7251 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I76):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 2484 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 2483 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2484+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2483+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2484 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2483 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2483 q (T-H) 7251 d.natDegree h 2 +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows 3475 2484 1107 7255)*((T:ℤ)+2484*H+1)-65517169176*q) +
   (exceptionalCount f:ℤ)*(110264*((T:ℤ)+1)+541050279*H)) <
  rectangleDimension 1048575 (weight f) 2484 q T 7255 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 3475 2484 1107 7255 q (T+2484*H)):ℤ)=
  (feeRows 3475 2484 1107 7255:ℤ)*((T:ℤ)+2484*H+1)-65517169176*q:=by
  have hc:q*(7255+4*2484)<=T+2484*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 3475 2484 1107 7255 q (T+2484*H) (by decide) (by decide) hc
  have tm:ubo.usd 3475 2484 1107 7255=393103015056:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 3475 2484 1107 7255 q (T+2484*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2484 q T)) +
   (regular f).card*Fintype.card (ubo.TightTests 3475 2484 1107 7255 q (T+2484*H)) +
   Fintype.card (ud2 (Fin (excTwo f).card) 2484 9739 T H (fun _=>22)) +
   Fintype.card (GradedSlots wY (weight f-f.WF) 2483 q (T-H) 7251 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2484 q T 7255 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2483 q (T-H))) +
   Fintype.card (ud7 (Fin (excTwo f).card) 2484 9739 T H (fun _=>22) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=>exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2484 q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2484 1107 7255 q (T+2484*H))) +
   Fintype.card (ud2 (Fin (excTwo f).card) 2484 9739 T H (fun _=>22)) +
   Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2483 q (T-mixed q f.F) 7251 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2484 q T 7255 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2483 q (T-H))) +
   Fintype.card (ud7 (Fin (excTwo f).card) 2484 9739 T H (fun _=>22) (fun _=>2)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2484 1107 7255 q (T+2484*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 3475 2484 1107 7255 q (T+2484*H)):=by
   exact ugx (fun j=>primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2483 q (T-mixed q f.F) 7251 d.natDegree h)=
   Fintype.card (GradedSlots wY (weight f-f.WF) 2483 q (T-H) 7251 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I76) (hi':i∈regular f): ∃ j,r j=i/\(1107:ℕ)=1107:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I76) (non:missDepth f i≠0):
  (∃ j,r j=i/\1107=missDepth f i)\/(∃ j,e j=i/\22=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uAFu
  (J:=7255) (JB:=9739) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1107 f.k (primaryDepth f) (missDepth f)
  (fun _=>1107) (fun _=>22) (fun _=>3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>2) (fun _=>by decide) Ln (fun _=>by decide) Lb Lf (fun j=>(exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=675334925*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=285962:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=18492440839:=ufw hi hcharge wt
 have forced (z:K76) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I76):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K76) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2368:ℤ)*((Az z).card-(A:ℤ))<=223745999:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 2368 17191 (675334925*q) 18492440839 223745999
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.B76Eighth
namespace ProximityPrize.SubmissionBinaryLower.B76Ha
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K76" =>BinaryIRSProfile.Field
local notation "I76" =>BinaryIRSProfile.Index
private theorem uAmE:affineMoments 1048575 2324 7989 2325=![2703975,4189358600,0,0xf9b4729f130f4,0x6a4620585ba89989,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2324 7989 7989=![15869943,72079674008,0,75580926782695268,0x1650bf8b07fc2509c9,0,0,0]:=
by
 apply udB 1048575 2324 7989 2325 2832 0 2324 0 2325 0 0 (by decide) _ _ uAmE
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
private theorem ulY:affineMoments 1048575 2324 7989 7990=![15872267,72098240444,0,75600395080624642,0x1652e81ac5b508367f,0,0,0]:=
by
 rw[show (7990:ℕ)=7989+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2324 7989 10314=![18572755,95765766970,2093327894,0x164c13ee1750296,0x2229246862fe0b5c0a,0x116c3b0c530c822e7,19156566552116,2432970006950]:=
by
 apply udB 1048575 2324 7989 7990 1162 1 2324 2 2322 2 (-2) (by decide) _ _ ulY
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
private theorem uAa0:affineMoments 1048575 2323 7985 2324=![2701650,4183955300,0,0xf9620002cdcea,0x6a1758d1315daec1,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2323 7985 7986=![15857307,71994790722,0,75491920312336101,0x1647dd912bc19b45d1,0,0,0]:=
by
 apply udB 1048575 2323 7985 2324 2831 0 2323 0 2324 0 0 (by decide) _ _ uAa0
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
private theorem ulT:affineMoments 1048575 2323 7985 10308=![18555471,95630257668,2090627406,0x164400397e8ad3b,0x2218806e2d87b6c06e,0x1164494ce7846b227,19122445888560,2428786051650]:=
by
 apply udB 1048575 2323 7985 7986 1161 1 2322 2 2322 2 (-2) (by decide) _ _ ulS
 all_goals first | (intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega) | decide +kernel
theorem ufa:affineMoments 1048575 2323 7985 10309=![18555471,95630257668,2090627406,0x164400397e8ad3b,0x2218806e2d87b6c06e,0x1164494ce7846b227,19122445888560,2428786051650]:=
by
 rw[show (10309:ℕ)=10308+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,757,6606215214,180,168,427997,7784858079,(if q=1 then 14388976141 else 24886607257),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 2640 17285 18580063399 198112999 q (762473694*q)
  (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem xpF:rankKerD 2640 2324=11166593530/\localMoment 2640 2324=29734991242705:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xrn:rankKerD 2640 2323=11163057324/\localMoment 2640 2323=29720629334781:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zno:rankKerD 2639 2323=11153488570/\localMoment 2639 2323=29688251172335:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xtv:rankKerD 2641 2324=11176169889/\localMoment 2641 2324=29767407888115:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xqw:rankKerD 2639 2323=11153488570/\localMoment 2639 2323=29688251172335:=zno
theorem xqU:rankKerD 3757 2324=24761043147/\localMoment 3757 2324=83403731150563:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xtk:rankKerD 3755 2323=24723442024/\localMoment 3755 2323=83235158812511:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xqV:rankKerD 2862 2324=13406589847/\localMoment 2862 2324=37550596745403:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem xtA:rankKerD 2859 2323=13370560680/\localMoment 2859 2323=37418792523615:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem charge_gap (wf:ℕ) (k:I76->ℕ) (Az:Finset I76):
 (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i))=
  (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
   5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
  ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I76):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
   (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
   (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q):Finset I76:=
 Finset.univ.filter fun i:I76=>f.k i=2/\exceptional f i
private theorem ue9 {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I76=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((2324:ℤ)+3*i+1))=2325:=by
 decide +kernel
private theorem uf7:
 (∑ i∈Finset.range 1,((2324:ℤ)+3*i+1)*(2*(i:ℤ)+10313+5*i+1))=23980050:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ExceptionalRows (Fin n) 2324 10313 T H (fun _=>1)):ℤ) -
  Fintype.card (ExceptionalColumns (Fin n) 2324 10313 T H (fun _=>1) (fun _=>2))<=
  n*(4650*((T:ℤ)+1)+23980050*H):=by
 have single:
  (∑ i:Fin 1,(((testBox 2324 10313 T H i.val).card:ℤ)-(auxBox 2324 10313 T H 2 i.val).card))<=
   4650*((T:ℤ)+1)+23980050*H:=by
  have hsum:(∑ i∈Finset.range 1,((2324:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(10313+5*(i:ℤ)+1)*H))=
   4650*((T:ℤ)+1)+23980050*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2324:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(10313+5*(i:ℤ)+1)*H))=
    (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2324:ℤ)+3*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 1,((2324:ℤ)+3*i+1)*(2*(i:ℤ)+10313+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=10313+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2324:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2324 10313 T H (fun _=>1)):ℤ)=
  (n:ℤ)*(∑ i:Fin 1,((testBox 2324 10313 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2324 10313 T H (fun _=>1) (fun _=>2)):ℤ)=
  (n:ℤ)*(∑ i:Fin 1,((auxBox 2324 10313 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(2640*A+1117*(regular f).card+222*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) (i:I76):ℕ:=
 2640+(if i∈regular f then 1117 else 0)+(if i∈three f then 222 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) (i:I76):ℕ:=
 (if i∈regular f then 1117 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (12482224767:ℤ)-2234*(n₀+n₁)+(-1790)*n₃-2232*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2324:ℤ)*(T+1)-q*(localMoment m 2324) -
  ((rankKerD (m-k) 2323:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2323))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=762376086*q
 (W+1)*((T+1)*18572755-q*95765766970-h*2093327894) -
  (T+1)*0x164c13ee1750296+q*0x2229246862fe0b5c0a+h*0x116c3b0c530c822e7 -
  tau*((T+1)*2093327894-q*19156566552116-h*2432970006950)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=762376086*q
 (W-WF+2)*((T-H+1)*18555471-q*95630257668-h*2090627406) -
  (T-H+1)*0x164400397e8ad3b+q*0x2218806e2d87b6c06e+h*0x1164494ce7846b227 -
  tau*((T-H+1)*2090627406-q*19122445888560-h*2428786051650)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=762376086*q
 n₀*localCost q T H 2640 0 +
 n₁*localCost q T H 2640 1 +
 nₑ*localCost q T H 2641 2 +
 nᵣ*localCost q T H 3757 2 +
 n₃*localCost q T H 2862 3 +
 nᵣ*((feeRows 3757 2324 1117 7989)*((T:ℤ)+2324*H+1)-66812843414*q) +
 nₑ*(4650*((T:ℤ)+1)+23980050*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(7989+2324)+2324*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(7989+2324-5)+2323*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:27611093253197<100000000*t+206224016*n₀+103087036*n₁-102644240*n₃+4259*E-14554074*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    xpF.1,xpF.2,
    xrn.1,xrn.2,
    xtv.1,xtv.2,
    xqw.1,xqw.2,
    xqU.1,xqU.2,
    xtk.1,xtk.2,
    xqV.1,xqV.2,
    xtA.1,xtA.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
 0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau=
  (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
  ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
  (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
 ((2*(2640*1476740+1117*nr+222*n₃+1*E)-1:ℕ):ℤ)=
  affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(2640*1476740+1117*nr+222*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I76) (many:A<=Az.card) (forced:three f ⊆ Az):
 weight f < ∑ i:I76,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I76):
  (if i∈Az then 2*primaryDepth f i else 2*missDepth f i)=
   (if i∈Az then 2*2640 else 0) +
   (if i∈regular f then 2*1117 else 0) +
   (if i∈three f then 2*222 else 0) +
   (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I76) (c:ℕ):(∑ i:I76,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476740:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476740<=a)=>
  (by omega:2*(2640*1476740+1117*r+222*t+1*e)-1 <
   a*(2*2640)+r*(2*1117)+t*(2*222)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (2640+r+t+e) k 2324<=l+2*r):
 (2*2640:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2324*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5669630) (h2:ne+3*nt<=285962)
 (h3:w+2*1117*nr<=2*(2640*1476740+1117*nr+222*nt+1*ne)-1+2324*(wf-1048574)):
 w<=18580063399:=by
 omega
private theorem ufw {u₀ u₁:I76->K76} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K76)}
 (hi:f.WF<=5669630) (charge:(excTwo f).card+3*(three f).card<=285962)
 (wt:ubm Q wY+2*1117*(regular f).card<=weight f+2324*(f.WF-(wY-1))):
 ubm Q wY<=18580063399:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476740:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I76->K76} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K76)}
 {Az:Finset I76} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=285962)
 (wt:ubm Q wY+2*1117*(regular f).card<=weight f+2324*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2324<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2234 else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(2640:ℤ)*((Az.card:ℤ)-(A:ℤ))<=198112999:=by
 classical
 have site (i:I76):
  (5280:ℤ)+(if i∈three f then (444:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2324*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1117 else 0) (if i∈three f then 222 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2234*((regular f).card:ℤ)<=
  2*(2640*1476740+1117*((regular f).card:ℤ)+222*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2324*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(2640*1476740+1117*(regular f).card+222*(three f).card+1*(excTwo f).card):=
   (fun r t e=>(by omega:1<=2*(2640*1476740+1117*r+222*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(2640*1476740+1117*((regular f).card:ℤ)+222*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:((excTwo f).card:ℤ)<=285962:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(2640:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(198112999:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I76->K76} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I76,localCost q T H (primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*localCost q T H 2640 0 +
  (count f.k 1:ℤ)*localCost q T H 2640 1 +
  (exceptionalCount f:ℤ)*localCost q T H 2641 2 +
  ((regular f).card:ℤ)*localCost q T H 3757 2 +
  (count f.k 3:ℤ)*localCost q T H 2862 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I76=>f.k i=0
 let s1:=Finset.univ.filter fun i:I76=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I76=>f.k i=3
 have hpart: ∀ i:I76,
  localCost q T H (primaryDepth f i) (f.k i)=
  (if i∈s0 then localCost q T H 2640 0 else 0) +
  (if i∈s1 then localCost q T H 2640 1 else 0) +
  (if i∈s2e then localCost q T H 2641 2 else 0) +
  (if i∈s2r then localCost q T H 3757 2 else 0) +
  (if i∈s3 then localCost q T H 2862 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I76):
 ∃ r:Fin S.card->I76,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I76) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=3757/\missDepth f i=1117:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=>fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I76) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I76->K76} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I76) (hi:i∈excTwo f):
 ∃ L:Fibre K76,L≠0/\Bounds L 0 2 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K76)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) (i:I76):
 primaryDepth f i<=3980:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
 count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152/\
 (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I76) f.k kcap (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I76->K76} {q:ℕ} (f:Model u₀ u₁ q) {i:I76} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=762376086*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5669630):
 wf<=2*(2640*1476740+1117*r+222*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(7989+2324)+h*2324<=762376086*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
 q*(7989+2324-5)+h*2323<=762376086*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=3980):
 q*(2324+2*pd)<=762376086*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=3980):
 q*(2323+2*(pd-k))<=762376086*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
 (h1:d<=762376086*q+2324*H):d<=762473694*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I76->K76} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K76[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K76) (P:K76->K76[X]) (Az:K76->Finset I76)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=762376086*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=285962:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  clear*-hc;omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476740:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(7989+2324)+2324*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476740:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(7989+2324-5)+2323*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(7989+2324)+h*2324<=T+1:=ugw hq height hseed
 have cr:q*(7989+2324-5)+h*2323<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2324 q T 7989 d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (weight f) 2324 q T 7989 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2324 q T 7989 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2323 q (T-H) 7985 d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (weight f-f.WF) 2323 q (T-H) 7985 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2323 q (T-H) 7985 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2324 q T 7989 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2323 q (T-H) 7985 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I76):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 2324 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 2323 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2324+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2323+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2324 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2323 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2323 q (T-H) 7985 d.natDegree h 2 +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows 3757 2324 1117 7989)*((T:ℤ)+2324*H+1)-66812843414*q) +
   (exceptionalCount f:ℤ)*(4650*((T:ℤ)+1)+23980050*H)) <
  rectangleDimension 1048575 (weight f) 2324 q T 7989 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 3757 2324 1117 7989 q (T+2324*H)):ℤ)=
  (feeRows 3757 2324 1117 7989:ℤ)*((T:ℤ)+2324*H+1)-66812843414*q:=by
  have hc:q*(7989+4*2324)<=T+2324*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 3757 2324 1117 7989 q (T+2324*H) (by decide) (by decide) hc
  have tm:ubo.usd 3757 2324 1117 7989=400877060484:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 3757 2324 1117 7989 q (T+2324*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2324 q T)) +
   (regular f).card*Fintype.card (ubo.TightTests 3757 2324 1117 7989 q (T+2324*H)) +
   Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2324 10313 T H (fun _=>1)) +
   Fintype.card (GradedSlots wY (weight f-f.WF) 2323 q (T-H) 7985 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2324 q T 7989 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2323 q (T-H))) +
   Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2324 10313 T H (fun _=>1) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=>exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2324 q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2324 1117 7989 q (T+2324*H))) +
   Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2324 10313 T H (fun _=>1)) +
   Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2323 q (T-mixed q f.F) 7985 d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 2324 q T 7989 d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2323 q (T-H))) +
   Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2324 10313 T H (fun _=>1) (fun _=>2)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 2324 1117 7989 q (T+2324*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 3757 2324 1117 7989 q (T+2324*H)):=by
   exact ugx (fun j=>primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2323 q (T-mixed q f.F) 7985 d.natDegree h)=
   Fintype.card (GradedSlots wY (weight f-f.WF) 2323 q (T-H) 7985 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I76) (hi':i∈regular f): ∃ j,r j=i/\(1117:ℕ)=1117:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I76) (non:missDepth f i≠0):
  (∃ j,r j=i/\1117=missDepth f i)\/(∃ j,e j=i/\1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=u7V
  (J:=7989) (JB:=10313) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1117 f.k (primaryDepth f) (missDepth f)
  (fun _=>1117) (fun _=>1) (fun _=>3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>2) (fun _=>by decide) Ln (fun _=>by decide) Lb Lf num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=762473694*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=285962:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=18580063399:=ufw hi hcharge wt
 have forced (z:K76) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I76):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K76) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2640:ℤ)*((Az z).card-(A:ℤ))<=198112999:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 2640 17285 (762473694*q) 18580063399 198112999
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.B76Ha
namespace ProximityPrize.SubmissionBinaryLower.B71EF
set_option maxHeartbeats 4800000
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ucb udR
open udj (three)
open ucg (count)
open udD (G_val)
open ucu (exceptionalCount)
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 direct q t n₀ n₁ n₃ E tau\/B76Eighth.udx q t n₀ n₁ n₃ E tau\/B76Ha.udx q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:274300000000<=1000000*t+1978040*n₀+988800*n₁-987960*n₃-163660*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 exact Or.inl (direct_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht
  (by linarith only[row,hn1,he,ec,tight42,upper]))
theorem zvW (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:273700000000<=1000000*t+1980449*n₀+989979*n₁-989228*n₃+11*E-163876*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases ha:27611093253197<100000000*t+206224016*n₀+103087036*n₁-102644240*n₃+4259*E-14554074*tau
 ·exact Or.inr (Or.inr (B76Ha.cross_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht ha))
 by_cases ei:27210548828190<100000000*t+192752603*n₀+96311776*n₁-96330547*n₃-57034*E-17130455*tau
 ·exact Or.inr (Or.inl (B76Eighth.cross_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht ei))
 exact Or.inl (direct_pass q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz plane ec tight42 upper ht
  (by linarith only[row,hn0,hv,ec,not_lt.mp ha,not_lt.mp ei]))
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 rcases pass with p | p | p
 ·exact payDirect hq f window kcap hi n3 d red S P Az native gap p
 ·exact B76Eighth.ugZ hq f window kcap hi n3 d red S P Az native gap p
 ·exact B76Ha.ugZ hq f window kcap hi n3 d red S P Az native gap p
end ProximityPrize.SubmissionBinaryLower.B71EF
namespace ProximityPrize.SubmissionBinaryLower.uAQh
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
attribute [local irreducible] rankKerD localMoment in
theorem znB (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:28593096706359<100000000*t+228473269*n₀+114222381*n₁-110065081*n₃-9932674*tau+9621*E):
 udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,ec,tight42,ht]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uqL.1,uqL.2,
    uqK.1,uqK.2,
    uqM.1,uqM.2,
    uqJ.1,uqJ.2,
    uqQ.1,uqQ.2,
    uqP.1,uqP.2,
    uqO.1,uqO.2,
    uqN.1,uqN.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz]
end ProximityPrize.SubmissionBinaryLower.uAQh
namespace ProximityPrize.SubmissionBinaryLower.uAC3
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
attribute [local irreducible] rankKerD localMoment in
theorem znB (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (room0:15914222775+2796*tau<=affineWeight n₀ n₁ n₃ E)
 (room1:15908979900+2795*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874))
 (row:28404358456737<100000000*t+227735768*n₀+113851811*n₁-115990465*n₃-11296765*tau+6732*E):
 udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·exact room0
 ·exact room1
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    Xht.1,Xht.2,
    VOO.1,VOO.2,
    VRJ.1,VRJ.2,
    VSO.1,VSO.2,
    VGP.1,VGP.2,
    VYi.1,VYi.2,
    XbG.1,XbG.2,
    VPI.1,VPI.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz]
end ProximityPrize.SubmissionBinaryLower.uAC3
end
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open Residual6477
namespace Guard77
namespace p13
def plan:Plan:=⟨4676,2770,1275,717,1,13967,661043722,26747486483,228542923,5936200000000000000,170981628025,5542,46380998⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![38698344,323837415432,3544239930,339567764299075800,3527292770517069983880,57055115290792083465,54412056985440,4909657883130],
  ![38673298,323531140998,3540403480,339246612638463348,3522917094574759323988,56976650481898265740,54337227030960,4902573239720],
  (46186476111,191307663202020,46173723914,191235951347460),
  (46186476111,191307663202020,46151658615,191114863310695),
  (46208553533,191428846781587,46151658615,191114863310695),
  (78835450836,391731396932745,78754430180,391195144667105),
  (63438284811,292178418698223,63342204845,291587257995500)⟩
private theorem readData:inputs plan=values:=
 readAll 4676 2770 1275 717 1 13967 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,873,10903373759,157,145,428020,8977241009,(if q=1 then 19878517616 else 35269514319),0,0⟩,82300,
  ⟨100000000000000,228195091040181,114083307407998,-109868041304955,-9920567261799,9692485793,0,-28594416260941201414⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2770) (b:=2271593204) (c:=2769074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p13
namespace p193
def plan:Plan:=⟨4913,2933,1348,992,2,14671,622984858,28253119375,242529747,5936200000000000000,200581327666,11740,103361902⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![43040312,378830064312,4207333506,397231671578096096,4338301434398906742768,71194978205237533737,67896895748796,6171105882270],
  ![43013910,378490145734,4203032262,396875241515388634,4333192395740832888304,71102361734648826267,67808569703256,6162695516502],
  (53887934688,235020834505170,53873902257,234937560631179),
  (53887934688,235020834505170,53849387290,234796018303961),
  (53936996009,235304188655256,53873902257,234937560631179),
  (92277830910,483091373163302,92187852154,482463853468247),
  (81103281584,405781625028786,80990444695,405026917356131)⟩
private theorem readData:inputs plan=values:=
 readAll 4913 2933 1348 992 2 14671 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,927,10827532988,167,139,428026,9525358590,(if q=1 then 20350794426 else 35940012021),0,0⟩,82300,
  ⟨100000000000000,227946484918865,113959702228601,-109684011236981,-10000129315525,17909382061,0,-28572309419633068579⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2933) (b:=2399771814) (c:=2932074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p193
namespace p207
def plan:Plan:=⟨5053,2983,1370,1034,1,15078,614027326,28905666251,246072823,5936200000000000000,213542192495,5968,53897008⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![44988197,406254668590,4426158248,425988422028107843,4775618371312461107682,76902834281008833526,73340337298600,6602723235256],
  ![44961188,405898367597,4421709103,425614813777130634,4770125613604802477721,76804667843551464005,73246718386527,6593875367905],
  (58127079753,259934792104770,58112167337,259844346027924),
  (58127079753,259934792104770,58086473845,259692068515731),
  (58152786335,260087180977960,58086473845,259692068515731),
  (98940740848,530371542555170,98846466533,529698423351708),
  (87894427528,451908953474882,87775513729,451091436132547)⟩
private theorem readData:inputs plan=values:=
 readAll 5053 2983 1370 1034 1 15078 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,940,10755561044,172,138,428027,9664215469,(if q=1 then 20417679361 else 36004354696),0,0⟩,82300,
  ⟨100000000000000,228558561950354,114266111479113,-109842082552319,-9896003421607,9026781853,0,-28602698341807986281⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2983) (b:=2440781982) (c:=2982074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p207
namespace p220
def plan:Plan:=⟨4901,2912,1343,278,1,14641,628939622,27984518475,240229523,5936200000000000000,198268803668,5826,51134802⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![42644825,374261643576,4117621872,392441340832498376,4274659746981695130208,69502046160655565912,66282388148704,5996286320752],
  ![42618537,373924387174,4113382000,392087702260349251,4269606104578987100994,69411071283994152440,66195627650880,5988055316880],
  (53300697983,231589833351968,53286706577,231507227123536),
  (53300697983,231589833351968,53262406470,231367384122420),
  (53325010805,231729781482446,53262406470,231367384122420),
  (91202034154,475696287758972,91112749517,475075954303078),
  (60283942474,272735522015152,60190218852,272170492526736)⟩
private theorem readData:inputs plan=values:=
 readAll 4901 2912 1343 278 1 14641 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,918,10789164834,166,140,428025,9435218363,(if q=1 then 20222286045 else 35728064860),0,0⟩,82300,
  ⟨100000000000000,228044731524666,114008796210917,-111828528904097,-9948882508397,9213520732,0,-28586145081106557784⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2912) (b:=2393021464) (c:=2911074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p220
end Guard77
namespace nqFour76
open Guard77
def Win (x:Point):Prop:=
 0 < p13.ticket.row.eval x\/
 0 < p193.ticket.row.eval x\/
 0 < p207.ticket.row.eval x\/
 0 < p220.ticket.row.eval x
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice_proj:Row:=⟨-1000000,-2282276,-1140995,1098913,99221,0,0,285941782302⟩
private theorem select77_proj (x:Point) (d:Domain x)
 (h:invoice_proj.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp13,hp193,hp207,hp220⟩:=bad
 exact Row.reject d.nn
  (Row.combine 214271455967343759608452094479521 hp220
  (Row.combine 1536032117466208279123438500758227 hp207
  (Row.combine 618597372028449978362803609704995 hp193
  (Row.combine 9083269417386853368600229256697801 hp13
  (Row.times 1145217036284885538569492346164054400000000 h))))) (by decide +kernel)
theorem cross_pass_proj (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:285941782302<=1000000*t+2282276*n₀+1140995*n₁-1098913*n₃-99221*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77_proj _ d ?_⟩
 ·dsimp only [invoice_proj,Row.eval]
  omega
private def invoice:Row:=⟨-1000000,-2282276,-1140995,1098913,99221,-95,0,285941782302⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp13,hp193,hp207,hp220⟩:=bad
 exact Row.reject d.nn
  (Row.combine 214271455967343759608452094479521 hp220
  (Row.combine 1536032117466208279123438500758227 hp207
  (Row.combine 618597372028449978362803609704995 hp193
  (Row.combine 9083269417386853368600229256697801 hp13
  (Row.times 1145217036284885538569492346164054400000000 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:285941782302<=1000000*t+2282276*n₀+1140995*n₁-1098913*n₃-99221*tau+95*E):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end nqFour76
namespace nqFour76
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p13.ticket_ok rfl d hs h
 ·exact b.redeem p193.ticket_ok rfl d hs h
 ·exact b.redeem p207.ticket_ok rfl d hs h
 ·exact b.redeem p220.ticket_ok rfl d hs h
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact dispatch77 ⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩ pass.1 pass.2
theorem pay77_proj {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:285941782302<=1000000*((f.WF:ℤ)-5242874)+2282276*(count f.k 0:ℤ)+1140995*(count f.k 1:ℤ)-1098913*(count f.k 3:ℤ)-99221*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass_proj q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
theorem pay77_full {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:285941782302<=1000000*((f.WF:ℤ)-5242874)+2282276*(count f.k 0:ℤ)+1140995*(count f.k 1:ℤ)-1098913*(count f.k 3:ℤ)-99221*(d.natDegree:ℤ)+95*(exceptionalCount f:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
end nqFour76
end ProximityPrize.SubmissionBinaryLower
