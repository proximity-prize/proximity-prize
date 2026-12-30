import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Basic.Real.Basic
import ProximityPrize.SubmissionBinaryLower.TipBranch60
import Mathlib.Tactic.ComputeDegree
set_option Elab.async false
set_option linter.all false
section UnitFourthFactors49
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial
local notation (priority := high) "X" => Polynomial.X
abbrev Ext (L:Type) [Field L]:=AlgebraicClosure (FractionRing L[X])
def emb (L:Type) [Field L]:L[X]→+*Ext L:=
 (algebraMap (FractionRing L[X]) (Ext L)).comp (algebraMap L[X] (FractionRing L[X]))
structure Measure (L:Type) [Field L] where
 val:Ext L->ℝ
 prod:∀ {u v:Ext L},u≠0->v≠0->val (u*v)=val u+val v
 add:∀ {u v:Ext L} {s:ℝ},(u=0\/s<=val u)->(v=0\/s<=val v) ->
  (u+v=0\/s<=val (u+v))
 OJ:∀ {p:L[X]},p≠0->val (emb L p)=(p.rootMultiplicity 0:ℝ)
private theorem K4 (L:Type) [Field L]:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
private theorem LC (L:Type) [Field L]:
  ∃ B:ValuationSubring (Ext L),B.valuation (emb L X)<1/\
   ∀ p:L[X],B.valuation (emb L p)<=1:=by
 let f:=(emb L).rangeRestrict
 have hn:¬ IsUnit (f X):=by
  intro h
  obtain ⟨y,hy⟩:=isUnit_iff_exists_inv.mp h
  obtain ⟨p,rfl⟩:=(emb L).rangeRestrict_surjective y
  apply not_isUnit_X (R:=L)
  refine isUnit_iff_exists_inv.mpr ⟨p,K4 L ?_⟩
  rw[map_mul,map_one]
  exact congrArg Subtype.val hy
 let I:=Ideal.span ({f X}:Set (emb L).range)
 obtain ⟨B,hA,hB⟩:=I.image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top hn)
 refine ⟨B,(B.mem_nonunits_iff).mp (hB ⟨f X,Ideal.subset_span (by simp),rfl⟩),?_⟩
 exact fun p=>(B.valuation_le_one_iff _).mpr (hA ⟨p,rfl⟩)
section
variable {L:Type} [Field L] {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private theorem K6 (h:v (emb L X)<1)
  (bd:∀ p:L[X],v (emb L p)<=1) (p:L[X]) (hp:p≠0):
  v (emb L p)=v (emb L X)^p.rootMultiplicity 0:=by
 obtain ⟨q,e,nd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
 rw[map_zero,sub_zero] at e nd
 have hn:q.coeff 0≠0:=mt X_dvd_iff.mpr nd
 have hc:v (emb L (C (q.coeff 0)))=1:=by
  refine le_antisymm (bd _) ?_
  have f:=mul_le_mul_of_nonneg_left (bd (C (q.coeff 0)⁻¹))
   (show 0<=v (emb L (C (q.coeff 0))) from zero_le)
  rw[<-map_mul,<-map_mul,<-map_mul,mul_inv_cancel₀ hn,
   map_one,map_one,map_one,mul_one] at f
  exact f
 have hq:v (emb L q)=1:=by
  apply Eq.trans _ hc
  apply v.map_eq_of_sub_lt
  rw[hc,<-map_sub]
  obtain ⟨r,hr⟩:=X_dvd_sub_C (p:=q)
  rw[hr,map_mul,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (bd r)) h
 calc
  v (emb L p)
  _=v (emb L (X^(p.rootMultiplicity 0)*q)):=congrArg (fun p=>v (emb L p)) e
  _=_:=by rw[map_mul,map_pow,map_mul,map_pow,hq,mul_one]
end
private def Represents {Γ:Type*} [LinearOrderedCommGroupWithZero Γ] (g u:Γ) (r:ℝ):Prop:=
 ∃ (m:ℕ) (z:ℤ),0<m/\u^m=g^z/\r*m=z
section
variable {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable {g u v:Γ} {r s:ℝ}
private theorem Represents.compare (hg:0<g) (ht:g<1)
  (hu:Represents g u r) (hv:Represents g v s) (h:u<=v):s<=r:=by
 obtain ⟨m,z,hm,hu,hr⟩:=hu
 obtain ⟨n,w,hn,hv,hs⟩:=hv
 have hp:g^(z*n)<=g^(w*m):=by
  rw[zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,<-hu,<-hv,
   <-pow_mul,<-pow_mul,Nat.mul_comm n m]
  exact pow_le_pow_left₀ zero_le h _
 have hz:(w:ℝ)*m<=(z:ℝ)*n:=by
  exact_mod_cast (zpow_le_zpow_iff_right_of_lt_one₀ hg ht).mp hp
 apply le_of_mul_le_mul_right _ (show (0:ℝ)<m*(n:ℝ) by positivity)
 rw[<-hs,<-hr] at hz
 linarith
private theorem Represents.product (hg:0<g)
  (hu:Represents g u r) (hv:Represents g v s):Represents g (u*v) (r+s):=by
 obtain ⟨m,z,hm,hu,hr⟩:=hu
 obtain ⟨n,w,hn,hv,hs⟩:=hv
 refine ⟨m*n,z*n+w*m,Nat.mul_pos hm hn,?_,?_⟩
 .rw[mul_pow,zpow_add₀ hg.ne',zpow_mul,zpow_mul,zpow_natCast,
   zpow_natCast,<-hu,<-hv,<-pow_mul,<-pow_mul,Nat.mul_comm n m]
 .push_cast
  rw[<-hr,<-hs]
  ring
end
section
variable {L:Type} [Field L] {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private theorem L9 (h:v (emb L X)<1)
  (bd:∀ p:L[X],v (emb L p)<=1) (u:Ext L) (hu:u≠0):
  ∃ r:ℝ,Represents (v (emb L X)) (v u) r:=by
 obtain ⟨m,t,hm,_,hv⟩:=v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
  (Algebra.IsAlgebraic.isAlgebraic (R:=FractionRing L[X]) u)
 obtain ⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective L[X] t
 have pq:p≠0:=by
  rintro rfl
  simp only[map_zero,zero_div] at hv
  exact (pow_ne_zero m ((v.ne_zero_iff).mpr hu)) hv
 have qq:q≠0:=nonZeroDivisors.ne_zero hq
 let z:ℤ:=(p.rootMultiplicity 0:ℤ)-q.rootMultiplicity 0
 refine ⟨(z:ℝ)/m,m,z,hm,?_,div_mul_cancel₀ _ (by positivity)⟩
 rw[hv,map_div₀,map_div₀]
 change v (emb L p)/v (emb L q)=_^((p.rootMultiplicity 0:ℤ)-q.rootMultiplicity 0)
 rw[zpow_sub₀,zpow_natCast,zpow_natCast,K6 v h bd p pq,
  K6 v h bd q qq]
 apply (v.ne_zero_iff).mpr
 intro hx
 exact X_ne_zero (K4 L (hx.trans (map_zero _).symm))
end
theorem SQA (L:Type) [Field L] [CharP L 2]:Nonempty (Measure L):=by
 classical
 obtain ⟨B,h,bd⟩:=LC L
 let v:=B.valuation
 let g:=v (emb L X)
 have hg:0<g:=by
  refine pos_of_ne_zero ((v.ne_zero_iff).mpr ?_)
  intro hx
  exact X_ne_zero (K4 L (hx.trans (map_zero _).symm))
 have spec:∀ u:Ext L,∃ r:ℝ,u≠0->Represents g (v u) r:=by
  intro u
  by_cases hn:u≠0
  .obtain ⟨r,hr⟩:=L9 v h bd u hn
   exact ⟨r,fun _=>hr⟩
  .exact ⟨0,fun h=>False.elim (hn h)⟩
 choose ord ho using spec
 have uniq {u:Ext L} {a:ℝ} (hu:u≠0) (ha:Represents g (v u) a):ord u=a:=
  le_antisymm (Represents.compare hg h ha (ho u hu) le_rfl)
   (Represents.compare hg h (ho u hu) ha le_rfl)
 refine ⟨⟨ord,?_,?_,?_⟩⟩
 .intro u z hu hz
  refine uniq (mul_ne_zero hu hz) ?_
  rw[map_mul]
  exact Represents.product hg (ho u hu) (ho z hz)
 .intro u z s hu hz
  rcases hu with rfl | hu
  .simpa only [zero_add] using hz
  rcases hz with rfl | hz
  .simp only[add_zero]
   exact Or.inr hu
  by_cases hz0:z=0
  .rw[hz0,add_zero]
   exact Or.inr hu
  by_cases hu0:u=0
  .rw[hu0,zero_add]
   exact Or.inr hz
  by_cases he:u+z=0
  .exact Or.inl he
  right
  rcases v.map_add' u z with hw|hw
  .exact le_trans hu (Represents.compare hg h (ho _ he) (ho _ hu0) hw)
  .exact le_trans hz (Represents.compare hg h (ho _ he) (ho _ hz0) hw)
 .intro p hp
  apply uniq
  .intro he
   exact hp (K4 L (he.trans (map_zero _).symm))
  refine ⟨1,p.rootMultiplicity 0,one_pos,?_,?_⟩
  .rw[pow_one,zpow_natCast]
   exact K6 v h bd p hp
  .simp
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
section
structure Curve (L:Type) [Field L] where
 a:L[X]
 b:L[X]
 c:L[X]
 u:L[X]
 v:L[X]
 w:L[X]
namespace Curve
variable (g:Curve L)
def h:Nd L:=C g.a*X^4+C g.b*X^2+C g.c
def f:Nd L:=C g.a.derivative*X^5+C g.u*X^4+C g.b.derivative*X^3+
 C g.v*X^2+C g.c.derivative*X+C g.w
def E (p:L[X]):=g.u+(g.a*p).derivative
def D (p:L[X]):=g.v+(g.b*p).derivative
theorem FKB (p z:L[X]):
  g.h.eval (p+z)=g.h.eval p+g.a*z^4+g.b*z^2:=by
 simp only[h,eval_add,eval_mul,eval_pow,eval_X,eval_C,CharTwo.add_sq]
 rw[show (p+z)^4=p^4+z^4 from add_pow_char_pow p z 2 2];ring
theorem Fow (p:L[X]):g.h.eval p=g.a*p^4+g.b*p^2+g.c:=by simp[h]
theorem LWl (p:L[X]):g.f.eval p=g.a.derivative*p^5+g.u*p^4+g.b.derivative*p^3+
  g.v*p^2+g.c.derivative*p+g.w:=by simp[f]
theorem LRc (p z:L[X]) (eq:g.f.eval p=g.h.eval p*p.derivative):
  g.f.eval (p+z)+g.h.eval (p+z)*p.derivative=
  (g.h.eval p).derivative*z+g.D p*z^2+g.b.derivative*z^3+g.E p*z^4+g.a.derivative*z^5:=by
 have two:(p+z)^2=p^2+z^2:=CharTwo.add_sq p z
 have four:(p+z)^4=p^4+z^4:=by
  rw[show 4=2*2 by decide,pow_mul,two,CharTwo.add_sq,<-pow_mul,<-pow_mul]
 have AYb:(p+z)^3=(p^2+z^2)*(p+z):=by rw[<-two];ring
 have CdB:(p+z)^5=(p^4+z^4)*(p+z):=by rw[<-four];ring
 have pp:(p^2).derivative=0:=by simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have p4:(p^4).derivative=0:=by rw[show 4=2*2 by decide,pow_mul];simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have h0:g.f.eval p+g.h.eval p*p.derivative=0:=by rw[eq,CharTwo.add_self_eq_zero]
 rw[g.FKB,g.LWl,CdB,four,AYb,two]
 rw[g.LWl,g.Fow] at h0
 simp only[g.Fow,derivative_add,derivative_mul,p4,pp,D,E]
 linear_combination h0
structure AAw (B:ℕ) where
 P:L[X]
 good:g.h.eval P≠0
 eq:g.f.eval P=g.h.eval P*P.derivative
 Kw:rootMultiplicity 0 (g.h.eval P)<=B
end Curve
def BwZ (B:ℕ) (p:L[X]):ℕ:=if p=0 then B else rootMultiplicity 0 p
def MG (p:L[X]) (k:ℕ):=(X:L[X])^k∣p
theorem CCw {p:L[X]} {n:ℕ} (pn:p≠0):MG p n↔n<=rootMultiplicity 0 p:=by
 rw[le_rootMultiplicity_iff pn,C_0,sub_zero];rfl
theorem MG.toOrd {p:L[X]} {n B:ℕ} (h:MG p n) (le:n<=B):n<=BwZ B p:=by
 unfold BwZ
 split_ifs with z
 .exact le
 exact (CCw z).mp h
theorem MG.down {p:L[X]} {n m:ℕ} (h:MG p n) (le:m<=n):MG p m:=
 dvd_trans (pow_dvd_pow _ le) h
theorem BVa (p:L[X]) (B:ℕ):MG p (BwZ B p):=by
 unfold BwZ;split_ifs with z
 .rw[z];exact dvd_zero _
 exact (CCw z).mpr le_rfl
theorem MG.mul {p q:L[X]} {n m:ℕ} (h:MG p n) (k:MG q m):MG (p*q) (n+m):=by
 unfold MG;rw[pow_add];exact mul_dvd_mul h k
theorem MG.pow {p:L[X]} {n:ℕ} (h:MG p n) (m:ℕ):MG (p^m) (m*n):=by
 unfold MG;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h m
theorem MG.add {p q:L[X]} {n:ℕ} (h:MG p n) (k:MG q n):MG (p+q) n:=dvd_add h k
theorem MG.deriv {p:L[X]} {n:ℕ} (h:MG p n):MG p.derivative (n-1):=by
 obtain ⟨q,rfl⟩:=h
 rw[derivative_mul,derivative_X_pow]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
end
section
set_option linter.unusedSectionVars false
namespace Curve
variable {g:Curve L} {B:ℕ}
namespace AAw
section
def r (s:g.AAw B):ℕ:=rootMultiplicity 0 (g.h.eval s.P)
def a (g:Curve L) (B:ℕ):ℕ:=BwZ B g.a
def b (g:Curve L) (B:ℕ):ℕ:=BwZ B g.b
def d (s:g.AAw B):ℕ:=BwZ B (g.D s.P)
def e (s:g.AAw B):ℕ:=BwZ B (g.E s.P)
def M (s:g.AAw B) (j:ℕ):ℕ:=if j=0 then 0 else
 min s.r (min (a g B+4*j) (min (b g B+2*j) (min (s.e+3*j+1) (s.d+j+1))))
def m (s:g.AAw B) (j:ℕ):ℕ:=s.M (j+1)-s.M j
variable (s:g.AAw B)
@[simp] theorem zero:s.M 0=0:=by simp[M]
theorem rc:s.r<=B:=s.Kw
theorem leR (j:ℕ):s.M j<=s.r:=by unfold M;split_ifs<;>omega
theorem ca (j:ℕ):s.M j<=a g B+4*j:=by unfold M;split_ifs<;>omega
theorem cb (j:ℕ):s.M j<=b g B+2*j:=by unfold M;split_ifs<;>omega
theorem ce (j:ℕ):s.M j<=s.e+3*j+1:=by unfold M;split_ifs<;>omega
theorem cd (j:ℕ):s.M j<=s.d+j+1:=by unfold M;split_ifs<;>omega
theorem mono (j:ℕ):s.M j<=s.M (j+1):=by
 simp only[M,Nat.succ_ne_zero,ite_false]
 split<;>omega
theorem step (j:ℕ):s.M j+s.m j=s.M (j+1):=Nat.add_sub_of_le (s.mono j)
theorem full:s.M B=s.r:=by
 have:=s.rc;unfold M;split_ifs<;>omega
theorem DrG (j:ℕ) (jp:0<j):s.m j<=s.m (j-1):=by
 have h:=s.step j
 have h':=s.step (j-1)
 rw[Nat.sub_add_cancel jp] at h'
 have r:=s.leR (j-1)
 have a:=s.ca (j-1)
 have b:=s.cb (j-1)
 have e:=s.ce (j-1)
 have d:=s.cd (j-1)
 have r':=s.leR (j+1)
 have a':=s.ca (j+1)
 have b':=s.cb (j+1)
 have e':=s.ce (j+1)
 have d':=s.cd (j+1)
 have h0:s.M j=min s.r (min (AAw.a g B+4*j) (min (AAw.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=ite_eq_right (by omega)
 omega
theorem CeN:MG (g.h.eval s.P) s.r:=(CCw s.good).mpr le_rfl
theorem LSX (t:g.AAw B) (j:ℕ) (share:MG (s.P+t.P) j):s.M j<=t.M j:=by
 by_cases z:j=0
 .simp[z]
 have aa:=s.ca j
 have bb:=s.cb j
 have rr:=s.leR j
 have top:=s.rc
 have dp:=s.cd j
 have ep:=s.ce j
 have a0:MG g.a (a g B):=BVa _ _
 have b0:MG g.b (b g B):=BVa _ _
 have T:=s.CeN.down rr
 have R:=((T.add ((a0.mul (share.pow 4)).down aa)).add ((b0.mul (share.pow 2)).down bb))
 rw[<-g.FKB,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at R
 have R0:s.M j<=t.r:=(CCw t.good).mp R
 have E:MG (g.E s.P+g.E t.P) (a g B+j-1):=by
  convert (a0.mul share).deriv using 1
  unfold E;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-derivative_add,<-mul_add]
 have D:MG (g.D s.P+g.D t.P) (b g B+j-1):=by
  convert (b0.mul share).deriv using 1
  unfold D;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-derivative_add,<-mul_add]
 have EE:=((BVa _ B).down (show s.M j-(3*j+1)<=s.e by omega)).add (E.down (by omega))
 have DD:=((BVa _ B).down (show s.M j-(j+1)<=s.d by omega)).add (D.down (by omega))
 rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at EE DD
 have E0:s.M j-(3*j+1)<=t.e:=EE.toOrd (by omega)
 have D0:s.M j-(j+1)<=t.d:=DD.toOrd (by omega)
 conv_rhs=>unfold M;rw[ite_eq_right z]
 omega
theorem oY (t:g.AAw B) (j:ℕ) (share:MG (s.P+t.P) j):s.M j=t.M j:=
 le_antisymm (s.LSX t j share) (t.LSX s j (by rwa[add_comm]))
end
section
variable (s:g.AAw B)
theorem HXc:
  g.h.comp (C s.P+X)=C (g.h.eval s.P)+C g.a*X^4+C g.b*X^2:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow,g.FKB]
theorem IjA:
  g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative=
   C (g.h.eval s.P).derivative*X+C (g.D s.P)*X^2+C g.b.derivative*X^3+
   C (g.E s.P)*X^4+C g.a.derivative*X^5:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow]
 exact g.LRc s.P z s.eq
private theorem K7 (p:Nd L) (y:L[X]):
  residue (p.comp (C y+X))=taylor (y.eval 0) (residue p):=by
 simp only[residue,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
  coe_evalRingHom,taylor_apply,add_comm]
private theorem at_zero {p:L[X]} {n j r:ℕ} (h:MG p n) (le:r<=n+j):
  (X:L[X])^r∣C (p.eval 0)*X^j:=by
 by_cases z:r<=j
 .exact dvd_mul_of_dvd_right (pow_dvd_pow _ z) _
 have q:MG p 1:=h.down (by omega)
 have e:p.eval 0=0:=by
  obtain ⟨a,h⟩:=q
  rw[h,eval_mul,eval_pow,eval_X,pow_one,zero_mul]
 simp[e]
theorem IiC:(X-C (s.P.eval 0))^s.m 0∣residue g.h:=by
 have r:=s.leR 1;have a0:=s.ca 1;have b0:=s.cb 1
 have h0:s.m 0=s.M 1:=by simp[m]
 rw[h0,<-uqU,<-K7,s.HXc]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 refine dvd_add (dvd_add ?_ (at_zero (BVa _ B) (by change s.M 1<=a g B+4;omega)))
  (at_zero (BVa _ B) (by change s.M 1<=b g B+2;omega))
 simpa using at_zero (j:=0) s.CeN (by simpa using r)
theorem LRg:(X-C (s.P.eval 0))^s.m 0∣residue g.f:=by
 have r:=s.leR 1;have a0:=s.ca 1;have b0:=s.cb 1;have e0:=s.ce 1;have d0:=s.cd 1
 have h0:s.m 0=s.M 1:=by simp[m]
 have z:=s.IiC
 rw[h0,<-uqU,<-K7] at z ⊢
 suffices v:(X:L[X])^s.M 1∣residue (g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative) by
  rw[residue,Polynomial.map_add,Polynomial.map_mul] at v
  exact (dvd_add_left (dvd_mul_of_dvd_left z _)).mp v
 rw[s.IjA]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 apply dvd_add
 .apply dvd_add
  .apply dvd_add
   .apply dvd_add
    .simpa only [pow_one] using at_zero (j:=1) (r:=s.M 1) s.CeN.deriv (by omega)
    .exact at_zero (BVa _ B) (by change s.M 1<=s.d+2;omega)
   .exact at_zero (BVa _ B).deriv (by change s.M 1<=b g B-1+3;omega)
  .exact at_zero (BVa _ B) (by change s.M 1<=s.e+4;omega)
 .exact at_zero (BVa _ B).deriv (by change s.M 1<=a g B-1+5;omega)
end
end AAw
end Curve
end
section
set_option linter.unusedSectionVars false
section
theorem MG.flip {p q:L[X]} {n:ℕ} (h:MG (p+q) n):MG p n↔MG q n:=by
 constructor
 .intro hp
  simpa [<-add_assoc,CharTwo.add_self_eq_zero] using hp.add h
 .intro hq
  simpa [add_assoc,CharTwo.add_self_eq_zero] using h.add hq
structure Exact (p:L[X]) (k:ℕ):Prop where
 low:MG p k
 strict:¬MG p (k+1)
theorem Exact.ne {p:L[X]} {k:ℕ} (h:Exact p k):p≠0:=by
 intro z;exact h.strict (z ▸ (dvd_zero ((X:L[X])^(k+1))))
theorem Exact.order {p:L[X]} {k:ℕ} (h:Exact p k):rootMultiplicity 0 p=k:=by
 have lo:=(CCw h.ne).mp h.low
 have hi:=mt (CCw h.ne).mpr h.strict
 omega
theorem Exact.lo {p q:L[X]} {j m k B:ℕ} (h:Exact p j) (c:MG (q*p^m) k)
  (kb:k<=B+m*j):k<=BwZ B q+m*j:=by
 by_cases z:q=0
 .simpa [BwZ,z] using kb
 have R:=(CCw (mul_ne_zero z (pow_ne_zero m h.ne))).mp c
 have pw (l:ℕ):rootMultiplicity 0 (p^l)=l*j:=by
  induction l with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n h.ne) h.ne),ih,h.order,Nat.succ_mul]
 rw[rootMultiplicity_mul (mul_ne_zero z (pow_ne_zero m h.ne)),pw] at R
 rwa [BwZ,ite_eq_right z]
theorem Exact.crit {p q:L[X]} {j m k B:ℕ} (h:Exact p j) (kb:k<=B+m*j):
  MG (q*p^m) k↔k<=BwZ B q+m*j:=
 ⟨fun c=>h.lo c kb,fun le=>((BVa q B).mul (h.low.pow m)).down le⟩
theorem Exact.branch {p q u v:L[X]} {j k B:ℕ} (h:Exact u j) (g:Exact v j)
  (sum:Exact (u+v) j) (kb:k<=B+2*j)
  (a:MG (p*u^4+q*u^2) k) (b:MG (p*v^4+q*v^2) k):k<=BwZ B p+4*j:=by
 have kill:MG (p*(u+v)^2) (k-2*j):=by
  have af:MG ((p*u^2+q)*u^2) k:=by convert a using 1;ring
  have bf:MG ((p*v^2+q)*v^2) k:=by convert b using 1;ring
  have aa:=(BVa (p*u^2+q) B).down (show k-2*j<=BwZ B (p*u^2+q) by
   have:=h.lo af kb;omega)
  have bb:=(BVa (p*v^2+q) B).down (show k-2*j<=BwZ B (p*v^2+q) by
   have:=g.lo bf kb;omega)
  rw[CharTwo.add_sq,mul_add]
  simpa [add_add_add_comm (p*u^2) q _ q,CharTwo.add_self_eq_zero] using aa.add bb
 have:=sum.lo kill (show k-2*j<=B+2*j by omega)
 omega
namespace Curve.AAw
variable {g:Curve L} {B:ℕ}
variable (s t:g.AAw B) {j:ℕ} (oY:Exact (s.P+t.P) j)
  (hs:0<s.m j) (ht:0<t.m j)
include oY hs ht
theorem IiZ:MG (g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2) (s.M j+1):=by
 have H:s.M j=t.M j:=s.oY t j oY.low
 have s0:=s.step j;have t0:=t.step j;have s1:=s.leR (j+1);have t1:=t.leR (j+1)
 have e:=g.FKB s.P (s.P+t.P)
 rw[<-add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,add_assoc] at e
 have D:=s.CeN.down (show s.M j+1<=s.r by omega)
 exact (MG.flip (p:=g.h.eval s.P) (q:=g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2)
  (n:=s.M j+1) (e ▸ t.CeN.down (by omega))).mp D
theorem IiG (ha:s.M j<a g B+4*j) (hb:s.M j<b g B+2*j):
  MG (g.E s.P*(s.P+t.P)^4+g.D s.P*(s.P+t.P)^2) (s.M j+j):=by
 let z:=s.P+t.P
 have H:s.M j=t.M j:=s.oY t j oY.low
 have s0:=s.step j;have t0:=t.step j;have s1:=s.leR (j+1);have t1:=t.leR (j+1)
 have e:=g.LRc s.P (s.P+t.P) s.eq
 rw[<-add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,t.eq,<-mul_add,add_comm t.P.derivative,
  <-derivative_add] at e
 have zd:MG (g.h.eval t.P*z.derivative) (s.M j+j):=(t.CeN.mul oY.low.deriv).down (by omega)
 have h0:MG ((g.h.eval s.P).derivative*z) (s.M j+j):=(s.CeN.deriv.mul oY.low).down (by omega)
 have ac:MG (g.a.derivative*z^5) (s.M j+j):=by
  have x:MG g.a (a g B):=BVa _ _
  exact (x.deriv.mul (oY.low.pow 5)).down (by omega)
 have bc:MG (g.b.derivative*z^3) (s.M j+j):=by
  have x:MG g.b (b g B):=BVa _ _
  exact (x.deriv.mul (oY.low.pow 3)).down (by omega)
 have eq:g.E s.P*z^4+g.D s.P*z^2=g.h.eval t.P*z.derivative+
   (g.h.eval s.P).derivative*z+g.b.derivative*z^3+g.a.derivative*z^5:=by
  dsimp[z]
  rw[e]
  calc
   _=g.E s.P*(s.P+t.P)^4+g.D s.P*(s.P+t.P)^2+((g.h.eval s.P).derivative*(s.P+t.P)+(g.h.eval s.P).derivative*(s.P+t.P))+
     (g.b.derivative*(s.P+t.P)^3+g.b.derivative*(s.P+t.P)^3)+
     (g.a.derivative*(s.P+t.P)^5+g.a.derivative*(s.P+t.P)^5):=by
     simp[CharTwo.add_self_eq_zero]
   _=_:=by ring
 exact eq.symm ▸ ((zd.add h0).add bc).add ac
end Curve.AAw
end
namespace Curve.AAw
variable {g:Curve L} {B:ℕ}
variable (s t:g.AAw B) {j:ℕ} (jp:0<j)
  (oY:Exact (s.P+t.P) j) (hs:0<s.m j) (ht:0<t.m j)
include jp oY hs ht
theorem active:
  (s.M j=a g B+4*j/\s.M j=b g B+2*j) \/
  (s.M j<a g B+4*j/\s.M j<b g B+2*j/\s.M j=s.e+3*j+1/\s.M j=s.d+j+1):=by
 have r:=s.leR (j+1)
 have st:=s.step j
 have rc:=s.rc
 have a0:=s.ca j;have b0:=s.cb j
 have p:=s.IiZ t oY hs ht
 have h:=p.flip
 rw[oY.crit (B:=B) (by omega),oY.crit (B:=B) (by omega)] at h
 change s.M j+1<=a g B+4*j↔s.M j+1<=b g B+2*j at h
 by_cases aa:s.M j<a g B+4*j
 .have bb:=h.mp aa
  have pe:=(s.IiG t oY hs ht aa bb).flip
  rw[oY.crit (B:=B) (by omega),oY.crit (B:=B) (by omega)] at pe
  change s.M j+j<=s.e+4*j↔s.M j+j<=s.d+2*j at pe
  have h0:s.M j=min s.r (min (AAw.a g B+4*j) (min (AAw.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right jp.ne'
  right;omega
 left;omega
theorem fork:s.m j+t.m j<=s.m (j-1):=by
 have H:=s.oY t j oY.low
 have ss:=s.step j;have tt:=t.step j;have low:=s.step (j-1)
 rw[Nat.sub_add_cancel jp] at low
 rcases s.active t jp oY hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
 .have la:=s.ca (j-1);have bs:=s.cb (j+1);have bt:=t.cb (j+1)
  omega
 .have sw:Exact (t.P+s.P) j:=by rwa [add_comm]
  have ta:=t.active s jp sw ht hs
  have le:=s.ce (j-1);have ds:=s.cd (j+1);have dt:=t.cd (j+1)
  omega
theorem two (u:g.AAw B) (su:Exact (s.P+u.P) j) (tu:Exact (t.P+u.P) j)
  (hu:0<u.m j):False:=by
 have h:(s.P+t.P)+(s.P+u.P)=t.P+u.P:=by
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
 have AYb:Exact ((s.P+t.P)+(s.P+u.P)) j:=h.symm ▸ tu
 have rc:=s.rc;have sr:=s.leR j;have st:=s.step j;have sn:=s.leR (j+1)
 rcases s.active t jp oY hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
 .have r:=oY.branch su AYb (B:=B) (by omega) (s.IiZ t oY hs ht) (s.IiZ u su hs hu)
  change s.M j+1<=a g B+4*j at r
  omega
 .have r:=oY.branch su AYb (B:=B) (by omega) (s.IiG t oY hs ht av bv)
   (s.IiG u su hs hu av bv)
  change s.M j+j<=s.e+4*j at r
  omega
end Curve.AAw
namespace Curve
section
variable {g:Curve L} {B:ℕ}
def Prim (g:Curve L):=residue g.f≠0\/residue g.h≠0
theorem OuI (g:Curve L):1<(rootMultiplicity 0 g.a)→g.a.derivative.eval 0=0:=by
 intro hi
 have an:g.a≠0:=by intro z;simp[z] at hi
 have h:=((CCw an).mpr (show 2<=_ from hi)).deriv
 obtain ⟨q,hq⟩:=h
 rw[hq,eval_mul,eval_pow,eval_X];simp
def CWd (g:Curve L):ℕ:=if 1<rootMultiplicity 0 g.a then 4 else 5
theorem M1V (g:Curve L) (hp:g.Prim):
  ∃p:L[X],p≠0/\p.natDegree<=g.CWd/\(p=residue g.f\/p=residue g.h)/\∀ {B:ℕ} (s:g.AAw B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 rcases hp with h|h
 .refine ⟨_,h,?_,Or.inl rfl,fun s=>s.LRg⟩
  simp only[CWd,residue,f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
  split_ifs with high
  .simp only[g.OuI high,C_0,zero_mul,zero_add]
   compute_degree!
  .compute_degree!
 .refine ⟨_,h,?_,Or.inr rfl,fun s=>s.IiC⟩
  have d:(residue g.h).natDegree<=4:=by
   simp only[residue,Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
     Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
   compute_degree!
  exact d.trans (by unfold CWd;split_ifs<;>decide)
theorem Oiw (g:Curve L) (hp:g.Prim):
  ∃p:L[X],p≠0/\p.natDegree<=g.CWd/\∀ {B:ℕ} (s:g.AAw B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 obtain ⟨p,h,d,_,s⟩:=g.M1V hp
 exact ⟨p,h,d,s⟩
namespace AAw
variable (s t:g.AAw B)
def key (s:g.AAw B) (j:ℕ):=List.ofFn (fun k:Fin (j+1)=>s.P.coeff k.val)
@[simp] theorem EXi (j:ℕ):(s.key j).length=j+1:=by simp[key]
theorem C2V:s.key 0=[s.P.eval 0]:=by simp[key,List.ofFn_succ,coeff_zero_eq_eval_zero]
theorem CDJ (j:ℕ):s.key j=t.key j↔MG (s.P+t.P) (j+1):=by
 rw[MG,<-CharTwo.sub_eq_add,X_pow_dvd_iff]
 constructor
 .intro z k hk
  rw[coeff_sub,sub_eq_zero]
  have a:=congrArg (fun l:List L=>l[k]?) z
  simpa [-List.ofFn_succ,key,hk] using a
 intro h
 apply congrArg List.ofFn
 funext k
 have e:=h k.val k.isLt
 rwa [coeff_sub,sub_eq_zero] at e
theorem Eq4 (j:ℕ):Arq (s.key j) t.P↔t.key j=s.key j:=by
 rw[t.CDJ,MG,<-CharTwo.sub_eq_add,X_pow_dvd_iff]
 constructor
 .intro h k hk
  rw[coeff_sub,sub_eq_zero]
  simpa [-List.ofFn_succ,key] using h ⟨k,by rw[EXi];exact hk⟩
 intro h i
 have e:=h i.val (by simpa only [EXi] using i.isLt)
 rw[coeff_sub,sub_eq_zero] at e
 exact e.trans (List.get_ofFn (fun k:Fin (j+1)=>s.P.coeff k.val) i).symm
theorem DP7 {j:ℕ} (h:s.key j=t.key j):s.m j=t.m j:=by
 have v:=(s.CDJ t j).mp h
 rw[m,m,s.oY t (j+1) v,s.oY t j (v.down (by omega))]
theorem EW3 (hp:g.Prim) (S:Finset (g.AAw B))
  (inj:Set.InjOn (fun s:g.AAw B=>s.key 0) ↑S):
  (∑s∈S,s.m 0)<=g.CWd:=by
 obtain ⟨p,hp,hc,h⟩:=g.Oiw hp
 have dvd:(∏s∈S,(X-C (s.P.eval 0))^s.m 0)∣p:=by
  apply Finset.prod_dvd_of_coprime
  .intro i hi j hj ne
   refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro e
   exact ne (inj hi hj (by simp[C2V,e]))
  exact fun s _=>h s
 have d:=(natDegree_le_of_dvd dvd hp).trans hc
 rw[natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using d
theorem HUl (hp:g.Prim):s.m 0<=5:=by
 have t:=EW3 hp {s} (by simp)
 simp only[Finset.sum_singleton] at t
 exact t.trans (by unfold CWd;split_ifs<;>decide)
theorem Dnu (hp:g.Prim) (j:ℕ):s.M j<=4*j+1:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  by_cases z:j=0
  .have h:=s.HUl hp
   rw[z,<-s.step,zero];omega
  have a:=s.ca (j+1);have b:=s.cb (j+1);have e:=s.ce (j+1)
  have d:=s.cd (j+1);have r:=s.leR (j+1)
  have h0:s.M j=min s.r (min (AAw.a g B+4*j) (min (AAw.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right z
  omega
end AAw
end
section
variable {g:Curve L} {B:ℕ} {j:ℕ}
structure BmZ (g:Curve L) (B j:ℕ) where
 S:Finset (g.AAw B)
 pos:∀s∈S,0<s.m j
 inj:Set.InjOn (fun s:g.AAw B=>s.key j) ↑S
 cover:∀s:g.AAw B,0<s.m j->∃t∈S,t.key j=s.key j
namespace BmZ
variable (p:BmZ g B j)
def children (j:ℕ) (S:Finset (g.AAw B)) (a:g.AAw B):=S.filter (fun s=>s.key j=a.key j)
theorem Fne (S:Finset (g.AAw B))
  (inj:Set.InjOn (fun s:g.AAw B=>s.key (j+1)) ↑S) (a:g.AAw B)
  {s t:g.AAw B} (hs:s∈children j S a) (ht:t∈children j S a) (ne:s≠t):
  Exact (s.P+t.P) (j+1):=by
 obtain ⟨sm,se⟩:=Finset.mem_filter.mp hs
 obtain ⟨tm,te⟩:=Finset.mem_filter.mp ht
 exact ⟨(s.CDJ t j).mp (se.trans te.symm),fun h=>ne (inj sm tm ((s.CDJ t _).mpr h))⟩
theorem LHC (S:Finset (g.AAw B))
  (pos:∀s∈S,0<s.m (j+1))
  (inj:Set.InjOn (fun s:g.AAw B=>s.key (j+1)) ↑S) (a:g.AAw B):
  (∑s∈children j S a,s.m (j+1))<=a.m j:=by
 let A:=children j S a
 change (∑s∈A,s.m (j+1))<=_
 by_cases q:A.Nonempty
 .obtain ⟨s,hs⟩:=q
  have act (t:g.AAw B) (ht:t∈A):=pos t (Finset.mem_of_mem_filter t ht)
  have h:s.m j=a.m j:=s.DP7 a (Finset.mem_filter.mp hs).2
  rw[<-h]
  by_cases v:∃t∈A,s≠t
  .obtain ⟨t,ht,st⟩:=v
   have ex:=Fne S inj a hs ht st
   have pair:A={s,t}:=by
    ext u
    simp only[Finset.mem_insert,Finset.mem_singleton]
    constructor
    .intro hu
     by_contra! e
     exact s.two t (Nat.succ_pos j) ex (act s hs) (act t ht) u
      (Fne S inj a hs hu e.1.symm) (Fne S inj a ht hu e.2.symm) (act u hu)
    rintro (rfl|rfl)<;>assumption
   rw[pair,Finset.sum_pair st]
   simpa using s.fork t (Nat.succ_pos j) ex (act s hs) (act t ht)
  push_neg at v
  have one:A={s}:=by
   ext t;rw[Finset.mem_singleton]
   exact ⟨fun ht=>(v t ht).symm,fun h=>h.symm ▸ hs⟩
  rw[one,Finset.sum_singleton]
  simpa using s.DrG (j+1) (Nat.succ_pos j)
 simp[Finset.not_nonempty_iff_eq_empty.mp q]
theorem group {M:Type*} [AddCommMonoid M] (S:Finset (g.AAw B))
  (pos:∀s∈S,0<s.m (j+1)) (F:g.AAw B->M):
  (∑a∈p.S,∑s∈children j S a,F s)=∑s∈S,F s:=by
 have H:Set.MapsTo (fun s:g.AAw B=>s.key j) ↑S ↑(p.S.image (fun a=>a.key j)):=by
  intro s hs
  have ms:=s.DrG (j+1) (Nat.succ_pos j)
  simp only[Nat.succ_sub_one] at ms
  exact Finset.mem_image.mpr (p.cover s (lt_of_lt_of_le (pos s hs) ms))
 have a:=Finset.sum_fiberwise_of_maps_to H F
 rw[Finset.sum_image p.inj] at a
 exact a
theorem Oe0 (S:Finset (g.AAw B)) (pos:∀s∈S,0<s.m (j+1))
  (inj:Set.InjOn (fun s:g.AAw B=>s.key (j+1)) ↑S):
  (∑s∈S,s.m (j+1))<=∑a∈p.S,a.m j:=by
 rw[<-p.group S pos]
 exact Finset.sum_le_sum (fun a _=>LHC S pos inj a)
theorem build (Kw:∀S:Finset (g.AAw B),(∀s∈S,0<s.m j)->
  Set.InjOn (fun s:g.AAw B=>s.key j) ↑S->(∑s∈S,s.m j)<=5):
  ∃p:BmZ g B j,(∑s∈p.S,s.m j)<=5:=by
 let A:=(Finset.range 6).filter (fun n=>∃S:Finset (g.AAw B),(∀s∈S,0<s.m j)/\
  Set.InjOn (fun s:g.AAw B=>s.key j) ↑S/\S.card=n)
 have ex:A.Nonempty:=by
  refine ⟨0,Finset.mem_filter.mpr ⟨by decide,∅,?_⟩⟩
  simp
 obtain ⟨n,hn,hi⟩:=Finset.exists_max_image A id ex
 obtain ⟨_,S,pos,inj,rfl⟩:=Finset.mem_filter.mp hn
 refine ⟨⟨S,pos,inj,?_⟩,Kw S pos inj⟩
 intro s hs
 by_contra! h
 have AP9:s∉S:=fun sm=>h s sm rfl
 have jp:∀t∈insert s S,0<t.m j:=by
  intro t ht;rcases Finset.mem_insert.mp ht with rfl|tm
  .exact hs
  exact pos _ tm
 have ji:Set.InjOn (fun t:g.AAw B=>t.key j) ↑(insert s S):=by
  intro a ha b hb k
  rcases Finset.mem_insert.mp ha with rfl|ha'<;>rcases Finset.mem_insert.mp hb with rfl|hb'
  .rfl
  .exact False.elim (h b hb' k.symm)
  .exact False.elim (h a ha' k)
  .exact inj ha' hb' k
 have le:(insert s S).card<=5:=by
  apply le_trans _ (Kw _ jp ji)
  simpa using Finset.sum_le_sum (s:=insert s S) (f:=fun _=>1)
   (g:=fun t=>t.m j) (fun t ht=>jp t ht)
 have upper:(insert s S).card<=S.card:=hi (insert s S).card (Finset.mem_filter.mpr
  ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),_,jp,ji,rfl⟩)
 rw[Finset.card_insert_of_notMem AP9] at upper
 omega
theorem SCU (g:Curve L) (hp:g.Prim) (B j:ℕ):
  ∃p:BmZ g B j,(∑s∈p.S,s.m j)<=5:=by
 induction j with
 | zero=>exact build (fun S _ inj=>(AAw.EW3 hp S inj).trans (by unfold CWd;split_ifs<;>decide))
 | succ j ih=>
  obtain ⟨p,hp⟩:=ih
  exact build (fun S pos inj=>(p.Oe0 S pos inj).trans hp)
end BmZ
end
end Curve
section
def BNy (j:ℕ) (u:ℝ):ℝ:=min ((j+1:ℕ):ℝ) u-min (j:ℝ) u
theorem GWO (j:ℕ) (u:ℝ):0<=BNy j u:=by
 unfold BNy
 exact sub_nonneg.mpr (min_le_min (by norm_num) le_rfl)
theorem D1G {j:ℕ} {u:ℝ} (low:u<=j):BNy j u=0:=by
 unfold BNy
 rw[min_eq_right low,min_eq_right (low.trans (by norm_num)),sub_self]
namespace Curve.AAw
variable {g:Curve L} {B:ℕ} (s:g.AAw B)
def MO (s:g.AAw B) (n:ℕ) (z:ℝ):ℝ:=∑j∈Finset.range n,(s.m j:ℝ)*BNy j z
theorem Dmz (j:ℕ) (z:ℝ):
  s.MO (j+1) z=s.MO j z+s.m j*BNy j z:=Finset.sum_range_succ _ _
theorem Ik9 {z:ℝ} {j:ℕ} (le:(j:ℝ)<=z):s.MO j z=s.M j:=by
 induction j with
 | zero=>simp[MO]
 | succ j ih=>
  have h:(j:ℝ)<=z:=le_trans (by norm_num) le
  rw[s.Dmz,ih h,BNy,min_eq_left le,min_eq_left h,<-s.step,Nat.cast_succ,Nat.cast_add];ring
theorem D1p (z:ℝ) (zn:0<=z) {a b:ℝ} (bn:0<=b) (bound:∀j:ℕ,(s.M j:ℝ)<=a+b*j)
  (n:ℕ):s.MO n z<=a+b*min (n:ℝ) z:=by
 induction n with
 | zero=>
  simp only[MO,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,min_eq_left zn,mul_zero,add_zero]
  have h:=bound 0
  simp only[zero,Nat.cast_zero,mul_zero,add_zero] at h
  exact h
 | succ n ih=>
  rcases le_total z (n:ℝ) with lo|hi
  .have h:z<=((n+1:ℕ):ℝ):=lo.trans (by norm_num)
   rw[s.Dmz,D1G lo,mul_zero,add_zero,min_eq_right h]
   rwa [min_eq_right lo] at ih
  rcases le_total ((n+1:ℕ):ℝ) z with be|mid
  .rw[s.Ik9 be,min_eq_left be]
   exact bound _
  rw[s.Dmz,s.Ik9 hi,BNy,min_eq_left hi,min_eq_right mid]
  have first:=bound n
  have second:=bound (n+1)
  rw[<-s.step,Nat.cast_add,Nat.cast_succ] at second
  have i:=mul_le_mul_of_nonneg_right first (sub_nonneg.mpr mid)
  have k:=mul_le_mul_of_nonneg_right second (sub_nonneg.mpr hi)
  rw[Nat.cast_succ] at i
  linarith
theorem FHj {z:ℝ} (zn:0<=z) {a b:ℝ} (bn:0<=b) (bound:∀j:ℕ,(s.M j:ℝ)<=a+b*j):
  s.MO B z<=a+b*z:=
 (s.D1p z zn bn bound B).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) bn))
theorem HUZ:s.MO B 0=0:=by
 exact Finset.sum_eq_zero (fun j _=>by rw[D1G (show (0:ℝ)<=j by positivity),mul_zero])
theorem small (hp:g.Prim) {z:ℝ} (zn:0<=z):s.MO B z<=1+4*z:=
 s.FHj zn (by norm_num) (fun j=>by rw[add_comm];exact_mod_cast s.Dnu hp j)
theorem Itx {z:ℝ} (zn:0<=z):s.MO B z<=s.r:=by
 simpa using s.FHj zn (a:=s.r) (b:=0) le_rfl (fun j=>by simpa using s.leR j)
theorem O9C {z:ℝ} (zn:0<=z):s.MO B z<=a g B+4*z:=
 s.FHj zn (by norm_num) (fun j=>by exact_mod_cast s.ca j)
theorem Itv {z:ℝ} (zn:0<=z):s.MO B z<=b g B+2*z:=
 s.FHj zn (by norm_num) (fun j=>by exact_mod_cast s.cb j)
theorem O9D {z:ℝ} (zn:0<=z):s.MO B z<=s.e+1+3*z:=
 s.FHj zn (by norm_num) (fun j=>by rw[add_right_comm];exact_mod_cast s.ce j)
theorem Itw {z:ℝ} (zn:0<=z):s.MO B z<=s.d+1+1*z:=
 s.FHj zn (by norm_num) (fun j=>by rw[add_right_comm,one_mul];exact_mod_cast s.cd j)
end Curve.AAw
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
structure Factors (g:Curve L) (m:Measure L) where
 θ:Fin 4 ->Ext L
 V:ℝ
 zero:0<=V
 Kw:V<=if g.a=0 then 0 else (g.a.rootMultiplicity 0:ℝ)
 root:∀ j,(g.h.map (emb L)).eval (θ j)=0
 fn:∀ j,(g.f.map (emb L)).eval (θ j)≠0
 many:((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)=
  5*V+∑ j,(m.val ((g.f.map (emb L)).eval (θ j))-5*min 0 (m.val (θ j)))
 val:∀ P:L[X],g.h.eval P≠0 ->
  ((g.h.eval P).rootMultiplicity 0:ℝ)=V+∑ j,max 0 (m.val (emb L P+θ j))
omit [CharP L 2] in
private theorem K3 {p:L[X]} (hp:p≠0):emb L p≠0:=by
 intro e
 apply hp
 apply IsFractionRing.injective L[X] (FractionRing L[X])
 apply (algebraMap (FractionRing L[X]) (Ext L)).injective
 rw[map_zero,map_zero]
 exact e
theorem uqR (L:Type) [Field L] [CharP L 2]:∃ m:Measure L,m.val 0=0:=by
 obtain ⟨m⟩:=SQA L
 let v:Ext L ->ℝ:=fun u=>if u=0 then 0 else m.val u
 have vn {u:Ext L} (h:u≠0):v u=m.val u:=ite_eq_right h
 refine ⟨⟨v,?_,?_,?_⟩,ite_eq_left rfl⟩
 .intro u z hu hz
  rw[vn (mul_ne_zero hu hz),vn hu,vn hz,m.prod hu hz]
 .intro u z s hu hz
  by_cases hn:u+z=0
  .exact Or.inl hn
  rw[vn hn]
  apply m.add
  .by_cases he:u=0
   .exact Or.inl he
   rwa [vn he] at hu
  .by_cases he:z=0
   .exact Or.inl he
   rwa [vn he] at hz
 .intro p hp
  rw[vn (K3 hp),m.OJ hp]
private theorem FIF {K:Type} [Field K] [CharP K 2] [IsAlgClosed K]
  (a b c:K) (ha:a≠0):
  ∃ x y:K,b=a*(x^2+y^2)/\c=a*x^2*y^2:=by
 let q:K[X]:=C a*X^4+(C b*X^2+C c)
 have dn:q.natDegree=4:=by
  have d:(C a*X^4).natDegree=4:=by rw[natDegree_C_mul ha,natDegree_X_pow]
  unfold q
  rw[natDegree_add_eq_left_of_natDegree_lt,d]
  rw[d]
  exact lt_of_le_of_lt (show (C b*X^2+C c).natDegree<=2 by compute_degree) (by decide)
 obtain ⟨x,hx⟩:=IsAlgClosed.exists_root q (by
  intro h
  have hz:q.natDegree=0:=natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h)
  omega)
 change q.eval x=0 at hx
 simp only[q,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hx
 obtain ⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq (b/a+x^2) (n:=2) (by decide)
 refine ⟨x,y,?_,?_⟩
 .rw[hy,add_left_comm,CharTwo.add_self_eq_zero,add_zero,mul_div_cancel₀ _ ha]
 .have zz:a*x^4+b*x^2=c:=by
   rw[<-add_assoc] at hx
   exact (add_eq_zero_iff_eq_neg.mp hx).trans (CharTwo.neg_eq _)
  rw[<-zz,hy]
  calc
   _=a*x^2*x^2+x^2*(a*(b/a)):=by rw[mul_div_cancel₀ _ ha];ring
   _=_:=by ring
private theorem L8 {K:Type} [Field K] [CharP K 2] (a b c x y:K)
  (hb:b=a*(x^2+y^2)) (hc:c=a*x^2*y^2):
  C a*X^4+C b*X^2+C c=C a*((X-C x)^2*(X-C y)^2):=by
 rw[hb,hc,sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,CharTwo.add_sq,CharTwo.add_sq]
 simp only[map_mul,map_add,map_pow]
 ring
private theorem L7 {K:Type} [Field K] (a x y:K)
  (F:K[X]) (hf:F.natDegree<=5):
  resultant F (C a*((X-C x)^2*(X-C y)^2)) 5 4=
   a^5*(F.eval x)^2*(F.eval y)^2:=by
 have he:=resultant_mul_right F ((X-C x)^2) ((X-C y)^2) 5 hf
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at he
 rw[resultant_C_mul_right,he,resultant_X_sub_C_pow_right F x 5 2 hf,
  resultant_X_sub_C_pow_right F y 5 2 hf]
 ring
omit [CharP L 2] in
private theorem K5 (m:Measure L) (mz:m.val 0=0) (p:L[X]):
  0<=m.val (emb L p):=by
 by_cases z:p=0
 .rw[z,map_zero,mz]
 rw[m.OJ z]
 positivity
omit [CharP L 2] in
private theorem K2 (m:Measure L) {x:Ext L} (h:x≠0):
  m.val (x^2)=2*m.val x:=by rw[sq,m.prod h h,two_mul]
private theorem L6 (m:Measure L) {x:Ext L} (h:x≠0):
  m.val (x^5)=5*m.val x:=by
 have h2:=pow_ne_zero 2 h
 rw[show x^5=x^2*x^2*x by ring,m.prod (mul_ne_zero h2 h2) h,m.prod h2 h2,K2 m h]
 ring
private theorem L5 (m:Measure L)
  {x y:Ext L} (xn:x≠0) (h:m.val x<m.val y):
  x+y≠0/\m.val (x+y)=m.val x:=by
 have hn:x+y≠0:=by
  intro he
  have e:=add_eq_zero_iff_eq_neg.mp he
  rw[CharTwo.neg_eq] at e
  exact h.ne (congrArg m.val e)
 refine ⟨hn,le_antisymm ?_ ((m.add (u:=x) (v:=y) (s:=m.val x) (Or.inr le_rfl) (Or.inr h.le)).resolve_left hn)⟩
 by_contra! h'
 have d:=m.add (u:=x+y) (v:=y) (s:=min (m.val (x+y)) (m.val y))
  (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at d
 exact (not_le_of_gt (lt_min h' h)) (d.resolve_left xn)
private theorem K8 (m:Measure L) (mz:m.val 0=0) (p:L[X])
  (x:Ext L) (h:emb L p+x≠0):
  m.val (emb L p+x)=min 0 (m.val x)+max 0 (m.val (emb L p+x)):=by
 have hp:=K5 m mz p
 obtain hx|hx:=le_or_gt 0 (m.val x)
 .have u:=(m.add (u:=emb L p) (v:=x) (s:=0) (Or.inr hp) (Or.inr hx)).resolve_left h
  rw[min_eq_left hx,max_eq_right u,zero_add]
 .have xn:x≠0:=by
   intro he
   rw[he,mz] at hx
   exact lt_irrefl _ hx
  rw[add_comm,(L5 m xn (hx.trans_le hp)).2,min_eq_right hx.le,max_eq_left hx.le,add_zero]
private theorem Kj (m:Measure L) (mz:m.val 0=0)
  {a b:L[X]} {x y:Ext L}
  (ha:a≠0) (hb:emb L b=emb L a*(x^2+y^2))
  (hx:m.val x<0) (hy:0<=m.val y):0<=m.val (emb L a)+2*m.val x:=by
 have xn:x≠0:=by
  intro he
  rw[he,mz] at hx
  exact (lt_irrefl _) hx
 obtain ⟨n,d⟩:=L5 m xn (hx.trans_le hy)
 have hc:=K5 m mz b
 rw[hb,<-CharTwo.add_sq,m.prod (K3 ha) (pow_ne_zero _ n),K2 m n,d] at hc
 exact hc
private theorem LI (m:Measure L) (mz:m.val 0=0)
  {a b c:L[X]} {x y:Ext L}
  (ha:a≠0) (hb:emb L b=emb L a*(x^2+y^2))
  (hc:emb L c=emb L a*x^2*y^2):
  0<=m.val (emb L a)+2*min 0 (m.val x)+2*min 0 (m.val y):=by
 rcases le_or_gt 0 (m.val x) with hx|hx<;>obtain hy|hy:=le_or_gt 0 (m.val y)
 .rw[min_eq_left hx,min_eq_left hy,mul_zero,add_zero,add_zero]
  exact K5 m mz a
 .rw[min_eq_left hx,min_eq_right hy.le,mul_zero,add_zero]
  rw[add_comm (x^2)] at hb
  exact Kj m mz ha hb hy hx
 .rw[min_eq_right hx.le,min_eq_left hy,mul_zero,add_zero]
  exact Kj m mz ha hb hx hy
 .have xn:x≠0:=by
   intro he
   rw[he,mz] at hx
   exact (lt_irrefl _) hx
  have yn:y≠0:=by
   intro he
   rw[he,mz] at hy
   exact (lt_irrefl _) hy
  rw[min_eq_right hx.le,min_eq_right hy.le]
  have h:=K5 m mz c
  rw[hc,m.prod (mul_ne_zero (K3 ha) (pow_ne_zero _ xn)) (pow_ne_zero _ yn),
   m.prod (K3 ha) (pow_ne_zero _ xn),K2 m xn,K2 m yn] at h
  exact h
theorem G1m (g:Curve L) (m:Measure L) (mz:m.val 0=0)
  (ha:g.a≠0) (rn:resultant g.f g.h 5 4≠0):Nonempty (Factors g m):=by
 let a:=emb L g.a
 let F:=g.f.map (emb L)
 have an:a≠0:=K3 ha
 obtain ⟨x,y,hb,hc⟩:=FIF a (emb L g.b) (emb L g.c) an
 have hh:g.h.map (emb L)=C a*((X-C x)^2*(X-C y)^2):=by
  simp only[Curve.h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X]
  exact L8 _ _ _ _ _ hb hc
 have fd:F.natDegree<=5:=by
  apply natDegree_map_le.trans
  unfold Curve.f
  compute_degree
 have er:emb L (resultant g.f g.h 5 4)=a^5*(F.eval x)^2*(F.eval y)^2:=by
  rw[<-resultant_map_map,hh]
  exact L7 a x y F fd
 have nn:=K3 rn
 rw[er] at nn
 have fx:F.eval x≠0:=by intro e;rw[e,zero_pow (by decide:2≠0),mul_zero,zero_mul] at nn;contradiction
 have fy:F.eval y≠0:=by intro e;rw[e,zero_pow (by decide:2≠0),mul_zero] at nn;contradiction
 let V:=m.val a+2*min 0 (m.val x)+2*min 0 (m.val y)
 let t:Fin 4 ->Ext L:=![x,x,y,y]
 have cases' (j:Fin 4):t j=x\/t j=y:=by
  fin_cases j<;>simp[t]
 have sumt (f:Ext L ->ℝ):∑ j,f (t j)=2*f x+2*f y:=by
  rw[Fin.sum_univ_four]
  change f x+f x+f y+f y=_
  ring
 refine ⟨⟨t,V,LI m mz ha hb hc,?_,?_,?_,?_,?_⟩⟩
 .rw[ite_eq_right ha,<-m.OJ ha]
  change V<=m.val a
  unfold V
  linarith [min_le_left (0:ℝ) (m.val x),min_le_left (0:ℝ) (m.val y)]
 .intro j
  rw[hh]
  rcases cases' j with e|e<;>rw[e]<;>simp
 .intro j
  change F.eval (t j)≠0
  rcases cases' j with e|e
  .rwa [e]
  .rwa [e]
 .rw[<-m.OJ rn,er,m.prod (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ fx)) (pow_ne_zero _ fy),
   m.prod (pow_ne_zero _ an) (pow_ne_zero _ fx),L6 m an,K2 m fx,K2 m fy,
   sumt (fun z=>m.val ((g.f.map (emb L)).eval z)-5*min 0 (m.val z))]
  unfold V F
  ring
 .intro p hp
  have e:emb L (g.h.eval p)=a*((emb L p+x)^2*(emb L p+y)^2):=by
   rw[<-eval_map_apply,hh]
   simp only[eval_mul,eval_C,eval_pow,eval_add,eval_X,sub_eq_add_neg,CharTwo.neg_eq]
  have hn:=K3 hp
  rw[e] at hn
  have nx:emb L p+x≠0:=by intro z;simp[z] at hn
  have ny:emb L p+y≠0:=by intro z;simp[z] at hn
  rw[<-m.OJ hp,e,m.prod an (mul_ne_zero (pow_ne_zero _ nx) (pow_ne_zero _ ny)),
   m.prod (pow_ne_zero _ nx) (pow_ne_zero _ ny),K2 m nx,K2 m ny,
   sumt (fun z=>max 0 (m.val (emb L p+z)))]
  unfold V
  linarith [K8 m mz p x nx,K8 m mz p y ny]
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end UnitFourthFactors49
section UnitFourthJetMark49
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Measure
variable (m:Measure L)
def low (m:Measure L) (x:Ext L) (r:ℝ):Prop:=x=0\/r<=m.val x
lemma injective:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
theorem CCp {p:L[X]} {j:ℕ} (d:MG p j):m.low (emb L p) j:=by
 by_cases z:p=0
 .exact Or.inl (by rw[z,map_zero])
 right
 rw[m.OJ z]
 exact_mod_cast (CCw z).mp d
variable {m:Measure L} {x y:Ext L} {a b:ℝ}
lemma low.weaken (h:m.low x a) (le:b<=a):m.low x b:=h.imp_right (le.trans ·)
lemma low.plus (h:m.low x a) (k:m.low y a):m.low (x+y) a:=m.add h k
lemma low.mul (h:m.low x a) (k:m.low y b):m.low (x*y) (a+b):=by
 by_cases u:x=0
 .exact Or.inl (by simp[u])
 by_cases v:y=0
 .exact Or.inl (by simp[v])
 right;rw[m.prod u v];exact add_le_add (h.resolve_left u) (k.resolve_left v)
lemma low.pow (h:m.low x a) (j:ℕ):m.low (x^j) (j*a):=by
 induction j with
 | zero=>
  rw[pow_zero,Nat.cast_zero,zero_mul]
  simpa using m.CCp (p:=1) (j:=0) (by simp[MG])
 | succ j ih=>
  rw[pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact ih.mul h
lemma low.bound (h:m.low x a) (n:x≠0):a<=m.val x:=h.resolve_left n
variable (m:Measure L)
def dist (m:Measure L) (p:L[X]) (θ:Ext L):ℝ:=max 0 (m.val (emb L p+θ))
theorem D1D (p:L[X]) (θ:Ext L):0<=m.dist p θ:=le_max_left _ _
theorem FEf {p q:L[X]} {j:ℕ} (d:MG (p+q) j)
  (θ:Ext L) (n:emb L p+θ≠0):
  min (j:ℝ) (m.dist q θ)<=m.dist p θ:=by
 by_cases z:m.val (emb L q+θ)<=0
 .simp only[dist,max_eq_left z]
  exact (min_le_right _ _).trans (le_max_left _ _)
 have h:m.low (emb L q+θ) (m.dist q θ):=Or.inr (max_le (by linarith) le_rfl)
 have l:=((m.CCp d).weaken (min_le_left _ _)).plus (h.weaken (min_le_right (j:ℝ) _))
 rw[map_add,add_assoc,<-add_assoc (emb L q),CharTwo.add_self_eq_zero,zero_add] at l
 exact (l.bound n).trans (le_max_right _ _)
lemma Fk6 {p q:L[X]} {j:ℕ} {θ:Ext L}
  (a:(j:ℝ)<m.dist p θ) (b:(j:ℝ)<m.dist q θ):MG (p+q) (j+1):=by
 let t:=min (m.dist p θ) (m.dist q θ)
 have t0:(j:ℝ)<t:=lt_min a b
 have P:m.low (emb L p+θ) t:=by
  have v:=(lt_max_iff.mp a).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact (min_le_left _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have Q:m.low (emb L q+θ) t:=by
  have v:=(lt_max_iff.mp b).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact (min_le_right _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have w:=P.plus Q
 rw[add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,<-map_add] at w
 by_cases z:p+q=0
 .exact z ▸ dvd_zero _
 have h:=t0.trans_le (w.bound (fun h=>z (injective (by rwa [map_zero]))))
 rw[m.OJ z] at h
 exact (CCw z).mpr (Nat.succ_le_of_lt (by exact_mod_cast h))
theorem test {c:L} (cn:c≠0) (j:ℕ):
  m.val (emb L (C c*X^j))=j:=by
 have n:C c≠(0:L[X]):=C_ne_zero.mpr cn
 rw[m.OJ (mul_ne_zero n (pow_ne_zero _ X_ne_zero))]
 conv_lhs=>rw[<-sub_zero (X:L[X]),<-C_0]
 simp only[rootMultiplicity_mul_X_sub_C_pow n,rootMultiplicity_C,zero_add,add_zero]
theorem AhT [Infinite L] (p:L[X]) (j:ℕ) (H:Nd L) (hn:H≠0) (θ:Fin 4->Ext L):
  ∃q:L[X],MG (p+q) j/\H.eval q≠0/\∀i,m.dist q (θ i)<=j:=by
 let u:=fun c:L=>p+C c*X^j
 have inj:Function.Injective u:=by
  intro a b h
  exact C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) (add_left_cancel h))
 let W:=fun i:Fin 4=>{a:L| (j:ℝ)<m.dist (u a) (θ i)}
 have sub (i:Fin 4):(W i).Subsingleton:=by
  intro a ha b hb
  have d:=m.Fk6 (p:=u a) (q:=u b) (j:=j) (θ:=θ i) ha hb
  by_contra v
  have h:a+b≠0:=by rwa [<-CharTwo.sub_eq_add,sub_ne_zero]
  have n:C (a+b)*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr h) (pow_ne_zero _ X_ne_zero)
  unfold u at d
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-add_mul,<-map_add] at d
  have low:=(m.CCp d).bound (fun z=>n (injective (by rwa [map_zero])))
  rw[m.test h j,Nat.cast_succ] at low
  linarith
 have KG:=(Set.finite_iUnion (fun i=>(sub i).finite)).union
  ((finite_setOfPred_isRoot hn).preimage inj.injOn)
 obtain ⟨a,ok⟩:=KG.exists_notMem
 refine ⟨u a,?_,fun h=>ok (Or.inr h),fun i=>le_of_not_gt (fun h=>ok (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))⟩
 unfold u;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add];exact dvd_mul_left _ _
end Measure
namespace Factors
variable {g:Curve L} {m:Measure L} {B:ℕ} (f:Factors g m) (s:g.AAw B)
theorem away (i:Fin 4):emb L s.P+f.θ i≠0:=by
 intro z
 have e:=eq_neg_of_add_eq_zero_left z
 rw[CharTwo.neg_eq] at e
 have q:emb L (g.h.eval s.P)=0:=by
  rw[<-eval_map_apply,e,f.root]
 exact s.good (Measure.injective (by rwa [map_zero]))
def H (f:Factors g m) (s:g.AAw B) (j:ℕ):ℝ:=
 (if j=0 then 0 else f.V)+∑i,min (j:ℝ) (m.dist s.P (f.θ i))
def O1 (f:Factors g m) (s:g.AAw B) (j:ℕ):ℝ:=f.H s j-s.M j
theorem head:f.H s 0=0:=by
 unfold H
 simp only[Nat.cast_zero,↓reduceIte,zero_add]
 exact Finset.sum_eq_zero (fun i _=>min_eq_left (m.D1D _ _))
@[simp] theorem start:f.O1 s 0=0:=by rw[O1,f.head,s.zero,Nat.cast_zero,sub_zero]
theorem oY {t:g.AAw B} {j:ℕ} (q:MG (s.P+t.P) j):f.O1 s j=f.O1 t j:=by
 rw[O1,O1,s.oY t j q,H,H]
 congr 2
 apply Finset.sum_congr rfl
 intro i _
 exact le_antisymm (le_min (min_le_left _ _) (m.FEf (by rwa [add_comm]) _ (f.away t i)))
  (le_min (min_le_left _ _) (m.FEf q _ (f.away s i)))
theorem nonneg [Infinite L] (j:ℕ):0<=f.O1 s j:=by
 by_cases z:j=0
 .rw[z,f.start]
 have hn:g.h≠0:=fun v=>s.good (by rw[v,eval_zero])
 obtain ⟨p,hp,pn,h⟩:=m.AhT s.P j g.h hn f.θ
 have A:MG g.a (Curve.AAw.a g B):=BVa _ _
 have B':MG g.b (Curve.AAw.b g B):=BVa _ _
 have d:=((s.CeN.down (s.leR j)).add ((A.mul (hp.pow 4)).down (s.ca j))).add
   ((B'.mul (hp.pow 2)).down (s.cb j))
 rw[<-g.FKB,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at d
 have top:(s.M j:ℝ)<=((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (CCw pn).mp d
 rw[O1,H,if_neg z]
 apply sub_nonneg.mpr
 rw[f.val p pn] at top
 apply top.trans
 apply add_le_add le_rfl
 refine Finset.sum_le_sum (fun i _=>le_min (h i) ?_)
 have w:=m.FEf hp (f.θ i) (f.away s i)
 rw[min_eq_right (h i)] at w
 exact w
theorem Hgf (hp:g.Prim) (S:Finset (g.AAw B))
  (inj:Set.InjOn (fun s:g.AAw B=>s.key 0) ↑S):
  (∑t∈S,(t.m 0:ℝ)*f.V)<=4*f.V+1:=by
 have h:(∑t∈S,(t.m 0:ℝ))<=(g.CWd:ℝ):=by exact_mod_cast Curve.AAw.EW3 hp S inj
 rw[<-Finset.sum_mul]
 apply (mul_le_mul_of_nonneg_right h f.zero).trans
 unfold Curve.CWd
 split_ifs with high
 .norm_num
 have upper:f.V<=1:=f.Kw.trans (by
  split_ifs
  .norm_num
  exact_mod_cast le_of_not_gt high)
 norm_num;linarith
end Factors
section
variable {g:Curve L} {m:Measure L} {B:ℕ}
lemma Measure.low_deriv (m:Measure L) {p:L[X]} {n:ℕ} (h:MG p n):
  m.low (emb L p.derivative) ((n:ℝ)-1):=by
 apply (m.CCp h.deriv).weaken
 have e:(n:ℝ)<=((n-1:ℕ):ℝ)+1:=by exact_mod_cast (show n<=n-1+1 by omega)
 linarith
lemma Measure.any (m:Measure L) (p:L[X]):m.low (emb L p) 0:=by
 simpa using m.CCp (p:=p) (j:=0) (by simp[MG])
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
def F (f:Factors g m) (i:Fin 4):ℝ:=m.val ((g.f.map (emb L)).eval (f.θ i))-5*min 0 (m.val (f.θ i))
theorem DpL (i:Fin 4):0<=f.F i:=by
 let t:=min 0 (m.val (f.θ i))
 have neg:t<=0:=min_le_left _ _
 have x:m.low (f.θ i) t:=Or.inr (min_le_right _ _)
 rw[F,sub_nonneg]
 apply Measure.low.bound _ (f.fn i)
 change m.low _ (5*t)
 simp only[Curve.f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
  eval_mul,eval_add,eval_C,eval_X,eval_pow]
 apply Measure.low.plus
 .apply Measure.low.plus
  .apply Measure.low.plus
   .apply Measure.low.plus
    .apply Measure.low.plus
     .exact ((m.any _).mul (x.pow 5)).weaken (by norm_num)
     .exact ((m.any _).mul (x.pow 4)).weaken (by norm_num;linarith)
    .exact ((m.any _).mul (x.pow 3)).weaken (by norm_num;linarith)
   .exact ((m.any _).mul (x.pow 2)).weaken (by norm_num;linarith)
  .exact ((m.any _).mul x).weaken (by linarith)
 .exact (m.any _).weaken (by linarith)
theorem IcS (i:Fin 4) (z:Ext L) (e:z=emb L s.P+f.θ i):
  (g.f.map (emb L)).eval (f.θ i)=
  emb L (g.h.eval s.P).derivative*z+emb L (g.D s.P)*z^2+emb L g.b.derivative*z^3+
   emb L (g.E s.P)*z^4+emb L g.a.derivative*z^5:=by
 have h:=congrArg (fun p:Nd L=>(p.map (emb L)).eval z) s.IjA
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
  Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
 have k:emb L s.P+z=f.θ i:=by rw[e,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rwa [k,f.root,zero_mul,add_zero] at h
theorem APy (i:Fin 4) (a:0<m.dist s.P (f.θ i)):
  s.MO B (m.dist s.P (f.θ i))+m.dist s.P (f.θ i)-1<=f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tn:0<=t:=a.le
 rw[F]
 apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith [min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i)
 rw[f.IcS s i z rfl]
 change m.low _ (s.MO B t+t-1)
 apply Measure.low.plus
 .apply Measure.low.plus
  .apply Measure.low.plus
   .apply Measure.low.plus
    .exact ((m.low_deriv s.CeN).mul zt).weaken (by linarith [s.Itx tn])
    .have d:MG (g.D s.P) s.d:=BVa _ _
     exact ((m.CCp d).mul (zt.pow 2)).weaken (by norm_num;linarith [s.Itw tn])
   .have d:MG g.b (Curve.AAw.b g B):=BVa _ _
    exact ((m.low_deriv d).mul (zt.pow 3)).weaken (by norm_num;linarith [s.Itv tn])
  .have d:MG (g.E s.P) s.e:=BVa _ _
   exact ((m.CCp d).mul (zt.pow 4)).weaken (by norm_num;linarith [s.O9D tn])
 .have d:MG g.a (Curve.AAw.a g B):=BVa _ _
  exact ((m.low_deriv d).mul (zt.pow 5)).weaken (by norm_num;linarith [s.O9C tn])
theorem OsR (hp:g.Prim) (i:Fin 4):
  5*s.MO B (m.dist s.P (f.θ i))<=4*f.F i+5:=by
 rcases (m.D1D s.P (f.θ i)).eq_or_lt with z|pos
 .rw[<-z,s.HUZ];linarith [f.DpL i]
 linarith [s.small hp pos.le,f.APy s i pos]
end Factors
end
namespace Curve
structure Aps (g:Curve L) (B:ℕ) where
 row:∀j,BmZ g B j
 hp:g.Prim
def FtT (g:Curve L) (B:ℕ) (hp:g.Prim):Aps g B:=
 ⟨fun j=>(BmZ.SCU g hp B j).choose,hp⟩
namespace Aps
variable {g:Curve L} {m:Measure L} {B:ℕ} (p:Aps g B) (f:Factors g m)
def S (p:Aps g B) (j:ℕ):Finset (g.AAw B):=(p.row j).S
def carry (p:Aps g B) (f:Factors g m) (j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*f.O1 s j
theorem OcH [Infinite L] (j:ℕ):
  p.carry f (j+1)<=∑s∈p.S j,(s.m j:ℝ)*f.O1 s (j+1):=by
 let a:=p.row j
 let b:=p.row (j+1)
 unfold carry S
 rw[<-a.group b.S b.pos]
 apply Finset.sum_le_sum
 intro t _
 have bound:(∑s∈BmZ.children j b.S t,(s.m (j+1):ℝ))<=t.m j:=by
  exact_mod_cast BmZ.LHC b.S b.pos b.inj t
 apply le_trans _ (mul_le_mul_of_nonneg_right bound (f.nonneg t _))
 rw[Finset.sum_mul]
 apply Finset.sum_le_sum
 intro s hs
 have e:=(Finset.mem_filter.mp hs).2
 exact le_of_eq (congrArg (fun r:ℝ=>(s.m (j+1):ℝ)*r) (f.oY s ((s.CDJ t j).mp e)))
def E (p:Aps g B) (j:ℕ):ℝ:=∑s∈p.S j,(s.m j:ℝ)^2
def X7 (p:Aps g B) (f:Factors g m) (j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*(f.H s (j+1)-f.H s j)
theorem BXD (s:g.AAw B) (j:ℕ):
  (s.m j:ℝ)^2+(s.m j:ℝ)*f.O1 s (j+1)=
  (s.m j:ℝ)*(f.H s (j+1)-f.H s j)+(s.m j:ℝ)*f.O1 s j:=by
 rw[Factors.O1,Factors.O1,<-s.step,Nat.cast_add];ring
theorem move [Infinite L] (j:ℕ):p.E j+p.carry f (j+1)<=p.X7 f j+p.carry f j:=by
 apply le_trans (add_le_add le_rfl (p.OcH f j))
 rw[E,X7,carry,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 exact le_of_eq (Finset.sum_congr rfl (fun s _=>BXD f s j))
theorem total_le [Infinite L]:
  (∑j∈Finset.range B,p.E j)<=∑j∈Finset.range B,p.X7 f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,p.E j)+p.carry f n<=∑j∈Finset.range n,p.X7 f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ]
   linarith [p.move f j]
 have q:0<=p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right q) (e B)
def root (p:Aps g B) (m:Measure L) (θ:Ext L) (j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*BNy j (m.dist s.P θ)
theorem Eqa (j:ℕ):
  p.X7 f j=(if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+
   ∑i,p.root m (f.θ i) j:=by
 have loc (s:g.AAw B):(s.m j:ℝ)*(f.H s (j+1)-f.H s j)=
  (if j=0 then (s.m j:ℝ)*f.V else 0)+∑i,(s.m j:ℝ)*BNy j (m.dist s.P (f.θ i)):=by
   simp only[Factors.H,Nat.succ_ne_zero,ite_false,BNy,<-Finset.mul_sum,Finset.sum_sub_distrib]
   split_ifs<;>ring
 unfold X7
 rw[Finset.sum_congr (s₂:=p.S j) rfl (fun s _=>loc s),Finset.sum_add_distrib,Finset.sum_comm
  (s:=p.S j) (t:=Finset.univ)]
 unfold root
 by_cases z:j=0<;>simp[z]
end Aps
end Curve
namespace Curve.Aps
variable {g:Curve L} {m:Measure L} {B:ℕ} (p:Aps g B) (f:Factors g m)
section
theorem one (m:Measure L) (θ:Ext L) (t:g.AAw B) (j:ℕ)
  (BNv:∀s∈p.S j,m.dist s.P θ<=m.dist t.P θ):
  p.root m θ j<=(t.m j:ℝ)*BNy j (m.dist t.P θ):=by
 by_cases z:∃s∈p.S j,(j:ℝ)<m.dist s.P θ
 .obtain ⟨s,hs,pos⟩:=z
  have d:s.key j=t.key j:=(s.CDJ t j).mpr (m.Fk6 pos (pos.trans_le (BNv s hs)))
  unfold root
  rw[Finset.sum_eq_single_of_mem s hs]
  .rw[s.DP7 t d]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   unfold BNy
   rw[min_eq_left pos.le,min_eq_left (pos.le.trans (BNv s hs))]
   exact sub_le_sub_right (min_le_min le_rfl (BNv s hs)) _
  intro a ha ne
  have l:m.dist a.P θ<=j:=by
   by_contra! h
   exact ne ((p.row j).inj ha hs ((a.CDJ s j).mpr (m.Fk6 h pos)))
  rw[D1G l,mul_zero]
 push Not at z
 unfold root
 rw[Finset.sum_eq_zero (fun s hs=>by rw[D1G (z s hs),mul_zero])]
 exact mul_nonneg (by positivity) (GWO _ _)
theorem LSS (i:Fin 4):
  5*(∑j∈Finset.range B,p.root m (f.θ i) j)<=4*f.F i+5:=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 .obtain ⟨t,_,BNv⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (f.OsR t p.hp i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>BNv s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.DpL i]
theorem S20:
  5*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4)]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.LSS f i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 exact z
theorem S2x:
  5*(∑j∈Finset.range B,p.X7 f j)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
 have t:=f.Hgf p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  .exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.Eqa f j),Finset.sum_add_distrib,f.many]
 have u:=p.S20 f
 unfold Factors.F at u
 linarith
include f in
theorem budget [Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)<=5 by norm_num)).trans (p.S2x f)
 unfold E at h
 exact_mod_cast h
end
section
def keys (p:Aps g B) (j:ℕ):Finset (List L):=(p.S j).image (fun s=>s.key j)
def Ftk (p:Aps g B):Finset (List L):=(Finset.range B).biUnion p.keys
def units (p:Aps g B) (k:List L):ℕ:=
 if h:∃s∈p.S (k.length-1),s.key (k.length-1)=k then h.choose.m (k.length-1) else 0
theorem Ice (j:ℕ) (s:g.AAw B) (hs:s∈p.S j):p.units (s.key j)=s.m j:=by
 unfold units;simp only[AAw.EXi,Nat.add_sub_cancel]
 have h:∃t∈p.S j,t.key j=s.key j:=⟨s,hs,rfl⟩
 rw[dif_pos h]
 exact h.choose.DP7 s h.choose_spec.2
theorem mem {k:List L} (h:k∈p.Ftk):∃j,∃s∈p.S j,s.key j=k:=by
 obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp h
 exact ⟨j,Finset.mem_image.mp hj⟩
def Bsr (p:Aps g B):AL1 L where
 keys:=p.Ftk
 wt:=fun k=>10000*p.units k
 pos:=by
  intro k hk
  obtain ⟨j,s,_,rfl⟩:=p.mem hk
  intro h
  have e:=congrArg List.length h
  simp at e
 unit:=by
  intro k hk
  obtain ⟨j,s,hs,rfl⟩:=p.mem hk
  rw[p.Ice _ _ hs]
  have:=(p.row j).pos s hs
  exact ⟨by omega,⟨2000*s.m j,by ring⟩⟩
theorem sum (F:List L->ℕ):
  (∑k∈p.Bsr.keys,F k)=∑j∈Finset.range B,∑s∈p.S j,F (s.key j):=by
 have dis:Set.PairwiseDisjoint ↑(Finset.range B) p.keys:=by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro k hk hl
  obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨t,_,e⟩:=Finset.mem_image.mp hl
  exact ne (by simpa using (congrArg List.length e).symm)
 change (∑k∈p.Ftk,F k)=_
 rw[Ftk,Finset.sum_biUnion dis]
 exact Finset.sum_congr rfl (fun j _=>Finset.sum_image (p.row j).inj)
theorem weight (j:ℕ) (s:g.AAw B) (hs:s∈p.S j):
  p.Bsr.wt (s.key j)=10000*s.m j:=congrArg (10000*·) (p.Ice _ _ hs)
theorem cost:
  p.Bsr.cost=10000^2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2):=by
 rw[AL1.cost,p.sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[Finset.mul_sum]
 exact Finset.sum_congr rfl (fun s hs=>by rw[p.weight j s hs,mul_pow])
theorem Ojw (t:g.AAw B) (j:ℕ):
  (∑s∈p.S j,if Arq (s.key j) t.P then p.Bsr.wt (s.key j) else 0)=10000*t.m j:=by
 by_cases z:0<t.m j
 .obtain ⟨s,hs,e⟩:=(p.row j).cover t z
  change s∈p.S j at hs
  rw[Finset.sum_eq_single_of_mem s hs,if_pos ((s.Eq4 t _).mpr e.symm),
   p.weight _ _ hs,s.DP7 t e]
  intro u hu ne
  refine if_neg (fun h=>ne ((p.row j).inj hu hs ?_))
  exact ((u.Eq4 t j).mp h).symm.trans e.symm
 have h:t.m j=0:=by omega
 rw[h,mul_zero]
 apply Finset.sum_eq_zero
 intro s hs
 refine if_neg (fun a=>?_)
 have e:=t.DP7 s ((s.Eq4 t j).mp a)
 exact z (e.symm ▸ (p.row j).pos s hs)
theorem APv (t:g.AAw B):p.Bsr.APv t.P=10000*t.r:=by
 have total (n:ℕ):(∑j∈Finset.range n,t.m j)=t.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,t.step]
 rw[AL1.APv,p.sum,<-t.full,<-total,Finset.mul_sum]
 exact Finset.sum_congr rfl (fun j _=>p.Ojw t j)
theorem count (t:g.AAw B):p.Bsr.count t.P<=t.r:=by
 suffices q:10000*p.Bsr.count t.P<=p.Bsr.APv t.P by rw[p.APv t] at q;omega
 rw[AL1.count,AL1.APv,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro k hk
 split_ifs
 .obtain ⟨j,s,hs,rfl⟩:=p.mem hk
  rw[p.weight _ _ hs]
  have:=(p.row j).pos s hs
  omega
 simp
end
end Curve.Aps
section
def Azn (q:Nd L) (n:ℕ):Prop:=C (X:L[X])^n∣q
lemma Azn.add {p q:Nd L} {n:ℕ} (a:Azn p n) (b:Azn q n):Azn (p+q) n:=dvd_add a b
lemma Azn.mul {p q:Nd L} {n j:ℕ} (a:Azn p n) (b:Azn q j):Azn (p*q) (n+j):=by
 unfold Azn;rw[pow_add];exact mul_dvd_mul a b
lemma Azn.pow {p:Nd L} {n:ℕ} (a:Azn p n) (k:ℕ):Azn (p^k) (k*n):=by
 unfold Azn;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd a k
lemma Azn.down {p:Nd L} {n j:ℕ} (a:Azn p n) (le:j<=n):Azn p j:=
 dvd_trans (pow_dvd_pow _ le) a
lemma MG.lift {p:L[X]} {n:ℕ} (q:MG p n):Azn (C p) n:=by
 unfold Azn;rw[<-map_pow];exact map_dvd C q
lemma Azn.comp {p:Nd L} {n:ℕ} (a:Azn p n) (q:Nd L):Azn (p.comp q) n:=by
 obtain ⟨r,h⟩:=a
 rw[h,mul_comp,pow_comp,C_comp];exact dvd_mul_right _ _
lemma Azn.see {p:Nd L} {n:ℕ} (a:Azn p n) (j:ℕ):MG (p.coeff j) n:=by
 unfold Azn at a
 rw[<-map_pow,C_dvd_iff_dvd_coeff] at a
 exact a j
lemma Azn.ord {p:Nd L} {n:ℕ} (a:Azn (Afb p) n):AE8 p n:=by
 intro i j ij
 have v:=a.see j
 rw[CWU] at v
 have u:=X_pow_dvd_iff.mp v (i+j) (by omega)
 rwa [coeff_X_pow_mul] at u
lemma Azn.offset (p:Nd L) (r:L[X]) (n:ℕ):
  Azn (p.comp (C (X*r)+C (X:L[X])*X)) n↔Azn (Afb p) n:=by
 constructor
 .intro h
  have e:=h.comp (X-C r)
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,map_mul] at e
  rw[show C (X:L[X])*C r+C X*(X-C r)=C X*X by ring] at e
  exact e
 intro h
 have e:=h.comp (X+C r)
 change Azn ((p.comp (C X*X)).comp _) _ at e
 rw[comp_assoc,mul_comp,C_comp,X_comp] at e
 rw[map_mul,<-show C (X:L[X])*(X+C r)=C X*C r+C X*X by ring]
 exact e
lemma HDw {P:L[X]} (f:P.eval 0=0):X∣P:=X_dvd_iff.mpr (by rw[coeff_zero_eq_eval_zero];exact f)
namespace Curve.AAw
variable {g:Curve L} {B:ℕ} (s:g.AAw B)
theorem h_j (j:ℕ) (Z':Nd L) (sz:Azn Z' j):
  Azn (g.h.comp (C s.P+Z')) (s.M j):=by
 have h:=congrArg (fun p:Nd L=>p.comp Z') s.HXc
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
 rw[h]
 exact ((s.CeN.lift.down (s.leR j)).add
  (((BVa g.a B).lift.mul (sz.pow 4)).down (s.ca j))).add
   (((BVa g.b B).lift.mul (sz.pow 2)).down (s.cb j))
theorem f_j (j:ℕ) (Z':Nd L) (sz:Azn Z' j):
  Azn (g.f.comp (C s.P+Z')+g.h.comp (C s.P+Z')*C s.P.derivative) (s.M j+j-1):=by
 have h:=congrArg (fun p:Nd L=>p.comp Z') s.IjA
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
 rw[h]
 have aa:=s.ca j;have bb:=s.cb j;have rr:=s.leR j;have dp:=s.cd j;have ep:=s.ce j
 have A:MG g.a (a g B):=BVa _ _
 have B':MG g.b (b g B):=BVa _ _
 have D:MG (g.D s.P) s.d:=BVa _ _
 have E:MG (g.E s.P) s.e:=BVa _ _
 exact ((((s.CeN.deriv.lift.mul sz).down (by omega) |>.add
  ((D.lift.mul (sz.pow 2)).down (by omega))).add
  ((B'.deriv.lift.mul (sz.pow 3)).down (by omega))).add
  ((E.lift.mul (sz.pow 4)).down (by omega))).add
  ((A.deriv.lift.mul (sz.pow 5)).down (by omega))
theorem Oeb {n:ℕ} (SP:s.P.eval 0=0)
  (ex:¬AE8 g.f (n+1)\/¬AE8 g.h (n+1)):s.m 0<=n:=by
 by_contra! h
 have en:s.m 0=s.M 1:=by simp[m]
 let Z':Nd L:=C (X:L[X])*X
 have sz:Azn Z' 1:=by simp[Azn,Z']
 have hh:=(s.h_j 1 Z' sz).down (show n+1<=s.M 1 by omega)
 have f':=(s.f_j 1 Z' sz).down (show n+1<=s.M 1+1-1 by omega)
 have ff:Azn (g.f.comp (C s.P+Z')) (n+1):=(dvd_add_left (dvd_mul_of_dvd_left hh _)).mp f'
 unfold Z' at hh ff
 obtain ⟨r,e⟩:=HDw SP
 rw[e] at hh ff
 exact ex.elim (fun h=>h ((Azn.offset g.f r _).mp ff).ord)
  (fun h=>h ((Azn.offset g.h r _).mp hh).ord)
end Curve.AAw
end
section
lemma LHg {p:Nd L} {n:ℕ} (h:AE8 p n) (P:L[X]) (f:P.eval 0=0):
  MG (p.eval P) n:=by
 obtain ⟨r,e⟩:=HDw f
 obtain ⟨q,hq⟩:=upL p _ h
 have v:=congrArg (fun u:Nd L=>u.eval r) hq
 simp only[Afb,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v
 exact ⟨q.eval r,by rw[e];exact v⟩
lemma EGw {p:Nd L} {n:ℕ} (h:AE8 p n) (j:ℕ):MG (p.coeff j) (n-j):=
 X_pow_dvd_iff.mpr (fun k hk=>h k j (by omega))
namespace Curve
theorem Ilh {g:Curve L} {n:ℕ} (h:AE8 g.h n):
  MG g.a (n-4)/\MG g.b (n-2)/\MG g.c n:=by
 refine ⟨?_,?_,?_⟩
 .simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using EGw h 4
 .simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using EGw h 2
 .simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using EGw h 0
theorem O0p {g:Curve L} {n:ℕ} (h:AE8 g.f n):
  MG g.u (n-4)/\MG g.v (n-2)/\MG g.w n:=by
 refine ⟨?_,?_,?_⟩
 .simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using EGw h 4
 .simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using EGw h 2
 .simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using EGw h 0
theorem Onk {g:Curve L} {n B:ℕ} (p:AE8 g.f n) (h:AE8 g.h n)
  (s:g.AAw B) (SP:s.P.eval 0=0):n<=s.m 0:=by
 have r:n<=s.r:=(CCw s.good).mp (LHg h s.P SP)
 have c:=s.rc
 have P:MG s.P 1:=by rw[MG,pow_one];exact HDw SP
 obtain ⟨a,b,_⟩:=Ilh h
 obtain ⟨u,v,_⟩:=O0p p
 have A:n-4<=AAw.a g B:=a.toOrd (by omega)
 have B':n-2<=AAw.b g B:=b.toOrd (by omega)
 have E:n-4<=s.e:=(u.add ((a.mul P).deriv.down (by omega))).toOrd (by omega)
 have D:n-2<=s.d:=(v.add ((b.mul P).deriv.down (by omega))).toOrd (by omega)
 rw[AAw.m,s.zero,Nat.sub_zero,AAw.M,ite_eq_right (by decide)]
 omega
theorem Oiq (p q:Nd L) (pc:p.natDegree<=5) (qc:q.natDegree=4)
  (he:∀j,j%2=1->q.coeff j=0)
  (fe:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative):
  ∃g:Curve L,g.f=p/\g.h=q/\g.a≠0:=by
 let g:Curve L:=⟨q.coeff 4,q.coeff 2,q.coeff 0,p.coeff 4,p.coeff 2,p.coeff 0⟩
 refine ⟨g,?_,?_,?_⟩
 .unfold g f
  apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
  have f1:p.coeff 1=(q.coeff 0).derivative:=fe 0
  have f3:p.coeff 3=(q.coeff 2).derivative:=fe 1
  have f5:p.coeff 5=(q.coeff 4).derivative:=fe 2
  by_cases h5:j<=5
  .interval_cases j<;>norm_num[f1,f3,f5]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree<j)]
  simp[show 1≠j by omega,show j≠0 by omega,show j≠2 by omega,show j≠3 by omega,
   show j≠4 by omega,show j≠5 by omega]
 .unfold g h
  apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
  by_cases h4:j<=4
  .interval_cases j<;>norm_num[he 1 (by decide),he 3 (by decide)]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:q.natDegree<j)]
  split_ifs<;>first | omega | simp
 .change q.coeff 4≠0
  rw[<-qc];exact leadingCoeff_ne_zero.mpr (by intro z;simp[z] at qc)
end Curve
end
namespace Measure
variable (m:Measure L) (θ:Ext L)
def depth (m:Measure L) (θ:Ext L):ℝ:=if θ=0 then 1 else min 1 (m.dist 0 θ)
lemma GUV:m.depth θ<=1:=by unfold depth;split_ifs<;>first |exact min_le_left _ _|exact le_rfl
lemma HUU:0<=m.depth θ:=by unfold depth;split_ifs<;>first |exact le_min (by norm_num) (m.D1D _ _)|norm_num
lemma depth_pos (v:0<m.depth θ):m.low θ (m.depth θ):=by
 by_cases z:θ=0
 .exact Or.inl z
 rw[depth,ite_eq_right z,dist,map_zero,zero_add] at v ⊢
 right
 exact (min_le_right _ _).trans (max_le
  ((lt_max_iff.mp (lt_min_iff.mp v).2).resolve_left (lt_irrefl _)).le le_rfl)
lemma Ibu (v:0<m.depth θ) (p:L[X]) (h:p.eval 0≠0):m.dist p θ<=0:=by
 by_contra! a
 let t:=min (m.dist p θ) (m.depth θ)
 have f:m.low (emb L p+θ) t:=by
  right;exact (min_le_left _ _).trans (max_le
   ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl)
 have p0:p≠0:=by intro z;simp[z] at h
 have n:emb L p≠0:=fun v=>p0 (injective (by rwa [map_zero]))
 have q:=f.plus ((m.depth_pos θ v).weaken (min_le_right _ _))
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at q
 have w:=(show 0<t from lt_min a v).trans_le (q.bound n)
 rw[m.OJ p0] at w
 have z:0<rootMultiplicity 0 p:=by exact_mod_cast w
 have d:=(CCw p0).mpr z
 exact h (by rw[MG,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d)
lemma IAX {n:ℕ} (p:Nd L) (h:AE8 p n) (v:0<m.depth θ):
  m.low ((p.map (emb L)).eval θ) (n*m.depth θ):=by
 rw[eval_eq_sum_range]
 apply Finset.sum_induction _ (fun y=>m.low y (n*m.depth θ))
 .intro a b ha hb;exact ha.plus hb
 .exact Or.inl rfl
 intro j hj
 rw[coeff_map]
 apply ((m.CCp (EGw h j)).mul ((m.depth_pos θ v).pow j)).weaken
 have a:(n:ℝ)<=((n-j:ℕ):ℝ)+j:=by exact_mod_cast (show n<=n-j+j by omega)
 have b:=mul_le_mul_of_nonneg_right a v.le
 have c:=mul_le_mul_of_nonneg_left (m.GUV θ) (show (0:ℝ)<=(n-j:ℕ) by positivity)
 linarith
end Measure
variable {g:Curve L} {m:Measure L} {B n:ℕ}
namespace Factors
variable (f:Factors g m)
theorem HUg [Infinite L] (hn:g.h≠0) (h:AE8 g.h n):
  (n:ℝ)<=f.V+∑i,m.depth (f.θ i):=by
 obtain ⟨p,hp,pn,hp'⟩:=m.AhT 0 1 g.h hn f.θ
 have d:MG p 1:=by simpa using hp
 have z:p.eval 0=0:=by rw[MG,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d
 have a:(n:ℝ)<=((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (CCw pn).mp (LHg h p z)
 rw[f.val p pn] at a
 apply a.trans
 apply add_le_add le_rfl
 apply Finset.sum_le_sum
 intro i _
 have hi:m.dist p (f.θ i)<=1:=by simpa using hp' i
 rw[Measure.depth]
 split_ifs with b
 .exact hi
 refine le_min hi ?_
 have t:=m.FEf hp (f.θ i) (by rwa [map_zero,zero_add])
 rw[Nat.cast_one,min_eq_right hi] at t
 exact t
theorem OnS (p:AE8 g.f n) (t:n<=5) (i:Fin 4):
  5*(n*m.depth (f.θ i))<=4*f.F i+5:=by
 by_cases z:0<m.depth (f.θ i)
 .have c:=(m.IAX _ _ p z).bound (f.fn i)
  have u:(n:ℝ)<=5:=by exact_mod_cast t
  have v:=mul_le_mul_of_nonneg_left (m.GUV (f.θ i)) (show (0:ℝ)<=n by positivity)
  rw[F]
  linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
 have e:m.depth (f.θ i)=0:=le_antisymm (le_of_not_gt z) (m.HUU _)
 rw[e,mul_zero,mul_zero]
 linarith [f.DpL i]
end Factors
namespace Curve.Aps
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Aps g B) (f:Factors g m)
def Empty (p:Aps g B):=∀s:g.AAw B,s.P.eval 0≠0
theorem LJ9 (e:p.Empty) (pf:AE8 g.f n) (ph:AE8 g.h n):
  (∑s∈p.S 0,s.m 0)+n<=g.CWd:=by
 obtain ⟨q,qn,hc,v,h⟩:=g.M1V p.hp
 have dvd:(∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0)∣q:=by
  apply Finset.prod_dvd_of_coprime
  .intro i hi j hj ne
   refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro u
   exact ne ((p.row 0).inj hi hj (by simp[AAw.C2V,u]))
  exact fun s _=>h s
 have x:X^n∣q:=by
  rcases v with v|v
  .rw[v,residue,X_pow_dvd_iff]
   intro j hj
   rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero]
   exact pf 0 j (by omega)
  rw[v,residue,X_pow_dvd_iff]
  intro j hj
  rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero]
  exact ph 0 j (by omega)
 have hc':IsCoprime (∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0) (X^n):=by
  apply IsCoprime.prod_left
  intro i _
  have c:=Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
   (sub_ne_zero.mpr (e i)))
  rw[C_0,sub_zero] at c
  exact c.pow
 have d:=(natDegree_le_of_dvd (hc'.mul_dvd dvd x) qn).trans hc
 rw[natDegree_mul (Finset.prod_ne_zero_iff.mpr (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _)))
  (pow_ne_zero _ X_ne_zero),natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,natDegree_X,mul_one] using d
theorem Idu (e:p.Empty) (pf:AE8 g.f n) (ph:AE8 g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V<=4*f.V+1:=by
 have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)<=(g.CWd:ℝ):=by exact_mod_cast p.LJ9 e pf ph
 rw[<-Finset.sum_mul,<-add_mul]
 apply (mul_le_mul_of_nonneg_right h f.zero).trans
 unfold Curve.CWd
 split_ifs with high
 .norm_num
 have upper:f.V<=1:=f.Kw.trans (by
  split_ifs
  .norm_num
  exact_mod_cast le_of_not_gt high)
 norm_num;linarith
theorem Orj (e:p.Empty) (pf:AE8 g.f n) (t:n<=5) (i:Fin 4):
  5*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))<=4*f.F i+5:=by
 rcases (m.HUU (f.θ i)).eq_or_lt with z|h
 .rw[<-z,mul_zero,add_zero];exact p.LSS f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[D1G ((m.Ibu _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 exact f.OnS pf t i
theorem Ogn (e:p.Empty) (pf:AE8 g.f n) (t:n<=5):
  5*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))<=4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4),Finset.mul_sum (a:=(n:ℝ)),<-Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.Orj f e pf t i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 exact z
include f in
theorem Rju [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:AE8 g.f n)
  (ph:AE8 g.h n) (t:n<=5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have H:(5:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
  have d:=p.Idu f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V<=4*f.V+1:=by
   rw[Finset.sum_ite_eq']
   split_ifs
   .exact d
   have z:0<=∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.Eqa f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have u:=p.Ogn f e pf t
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.HUg hn ph) (show (0:ℝ)<=n by positivity)
  linarith
 unfold E at H
 exact_mod_cast H
end Curve.Aps
namespace Curve
section
variable {g:Curve L}
theorem M5c (p:AE8 g.f 4) (q:AE8 g.h 4)
  (ex:¬AE8 g.f 5\/¬AE8 g.h 5):¬AE8 (AqW g.f g.h) 6:=by
 intro o
 have F0:(g.f.coeff 0).coeff 4=0:=by
  have r:=o 5 0 (by decide)
  rwa [AqW,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have F2:(g.f.coeff 2).coeff 2=0:=by
  have r:=o 3 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [AqW,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have F4:(g.f.coeff 4).coeff 0=0:=by
  have r:=o 1 4 (by decide)
  have h:g.h.coeff 3=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [AqW,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have F1:(g.f.coeff 1).coeff 3=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,
   show (3:L)+1=0 by rw[show (3:L)+1=2+2 by norm_num,CharTwo.two_eq_zero,zero_add]]
 have F3:(g.f.coeff 3).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:AE8 g.f 5:=by
  intro i j ij
  by_cases v:i+j<4
  .exact p i j v
  have s:i+j=4:=by omega
  have hv:j<=4:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=3:=by omega;rw[d];exact F1) | (have d:i=2:=by omega;rw[d];exact F2) | (have d:i=1:=by omega;rw[d];exact F3)
 have H:AE8 g.h 5:=by
  intro i j ij
  have b:=o i (j+1) (by omega)
  rw[AqW,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=>simpa using b
  | succ i=>rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact ex.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ} (s:g.AAw B)
theorem MwH (SP:s.P.eval 0=0):
  Azn ((AqW g.f g.h).comp (C s.P+C (X:L[X])^2*X)) (s.M 2+2):=by
 let Z':Nd L:=C (X:L[X])^2*X
 have sz:Azn Z' 2:=dvd_mul_right _ _
 have f':=s.f_j 2 Z' sz
 have h':=s.h_j 2 Z' sz
 have cx:Azn (C (X:L[X])) 1:=by simp[Azn]
 have yy:MG (s.P+X*s.P.derivative) 2:=by
  rw[MG,X_pow_dvd_iff]
  intro i hi
  interval_cases i
  .simp[coeff_add,coeff_zero_eq_eval_zero,SP]
  .rw[coeff_add,coeff_X_mul,coeff_derivative];simp[CharTwo.add_self_eq_zero]
 have e:=((cx.mul f').down (show s.M 2+2<=1+(s.M 2+2-1) by omega)).add (h'.mul (yy.lift.add sz))
 rw[AqW,add_comp,mul_comp,C_comp,mul_comp,X_comp]
 convert e using 1
 unfold Z'
 rw[map_add,map_mul]
 have ww:(2:Nd L)=0:=CharTwo.two_eq_zero
 linear_combination (-C (X:L[X])*C s.P.derivative*g.h.comp (C s.P+C (X:L[X])^2*X))*ww
theorem F9v (SP:s.P.eval 0=0) (first:s.m 0=4)
  {w:Nd L} (d:Afb (AqW g.f g.h)=C (X:L[X])^5*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain ⟨r,er⟩:=HDw SP
 have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:Azn (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=MwH s SP
  have n:s.M 2+2=5+(s.m 1+1):=by
   have m:=s.step 1
   change s.M 1+s.m 1=s.M 2 at m
   have a:=s.step 0
   rw[s.zero,first,zero_add] at a
   change 4=s.M 1 at a
   omega
  have h:=congrArg (fun z:Nd L=>z.comp (C r+C X*X)) d
  change ((AqW g.f g.h).comp (C X*X)).comp _=_ at h
  rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h
  rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[Azn,pow_add] at H
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have eu:r=C (s.P.coeff 1)+X*CRC r:=by rw[<-c];exact GAd r
 have t:Azn (Afb (VZ 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (CRC r))
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have eq:C r+C X*(X-C (CRC r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*Nd L) eu
   rw[map_add,map_mul] at z
   rw[z];ring
  rw[eq] at a
  have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold Afb VZ
  rw[e,Polynomial.map_id,coe_compRingHom]
  dsimp only
  rw[comp_assoc,add_comp,C_comp,X_comp]
  exact a
 exact Jjl _ _ _ t.ord
end
section
structure Core (g:Curve L) (n:ℕ):Prop where
 pf:AE8 g.f n
 ph:AE8 g.h n
 ex:¬AE8 g.f (n+1)\/¬AE8 g.h (n+1)
 top:n<=5
namespace Core
variable {g:Curve L} {n B:ℕ} (a:Core g n)
include a in
theorem first (s:g.AAw B) (v:s.P.eval 0=0):s.m 0=n:=
 le_antisymm (s.Oeb v a.ex) (Onk a.pf a.ph s v)
include a in
theorem Ie9 (p:Aps g B) (h:[0]∈p.Bsr.keys):
  p.Bsr.wt [0]=10000*n:=by
 obtain ⟨j,s,hs,k⟩:=p.mem h
 have z:j=0:=by simpa using congrArg List.length k
 subst j
 have v:s.P.eval 0=0:=by simpa [AAw.C2V] using k
 rw[<-k,p.weight _ _ hs,a.first s v]
include a in
theorem head_mem (p:Aps g B) (s:g.AAw B) (v:s.P.eval 0=0) (nz:0<n):
  [0]∈p.Bsr.keys:=by
 obtain ⟨t,mt,k⟩:=(p.row 0).cover s (by rwa [a.first s v])
 have b:0<B:=by
  have q:=s.leR 1;have u:=s.rc;have l:=a.first s v
  rw[AAw.m,s.zero,Nat.sub_zero,zero_add] at l;omega
 exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr b,
  Finset.mem_image.mpr ⟨t,mt,k.trans (by rw[s.C2V,v])⟩⟩
theorem single (P:L[X]):Arq [0] P↔P.eval 0=0:=by
 simp[Arq,coeff_zero_eq_eval_zero]
include a in
theorem Oea (p:Aps g B) (s:g.AAw B) (v:s.P.eval 0=0) (nz:0<n):
  p.Bsr.count s.P+n<=s.r+1:=by
 have add:10000*p.Bsr.count s.P+10000*n<=p.Bsr.APv s.P+10000:=by
  rw[AL1.count,AL1.APv,Finset.mul_sum]
  have h:=a.head_mem p s v nz
  rw[<-Finset.add_sum_erase _ _ h,<-Finset.add_sum_erase _ (fun k=>
   if Arq k s.P then p.Bsr.wt k else 0) h,ite_eq_left ((single _).mpr v),
   ite_eq_left ((single _).mpr v),a.Ie9 p h]
  have low:(∑k∈p.Bsr.keys.erase [0],10000*(if Arq k s.P then 1 else 0))<=
    ∑k∈p.Bsr.keys.erase [0],if Arq k s.P then p.Bsr.wt k else 0:=by
   apply Finset.sum_le_sum
   intro k hk
   split_ifs
   .obtain ⟨j,t,ht,rfl⟩:=p.mem (Finset.mem_of_mem_erase hk)
    rw[p.weight _ _ ht]
    have:=(p.row j).pos t ht;omega
   simp
  omega
 rw[p.APv s] at add;omega
end Core
end
end Curve
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end UnitFourthJetMark49
section UnitFourthJetMint49
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
section
open Polynomial
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
def uiW (R A B:ℕ):ℕ:=(2*R+20-(20*B+10*A))/3
def upW (x:L) (R:ℕ) (a b:L[X]):ℕ:=
 if b=0 then 0 else uiW R (a.rootMultiplicity x) (b.rootMultiplicity x)
def CRb (x:L) (a b:L[X]) (R vZ:ℕ):ℕ:=
 (R-vZ)+(if vZ<=R then upW x R a b else 0)
theorem Rld {x:L} {a b:L[X]} {R vZ cost:ℕ} (h:cost<=vZ):
  CRb x a b R vZ<=CRb x a b R cost:=by
 unfold CRb
 split_ifs<;>omega
theorem Rkp {x:L} {a b:L[X]} {R vZ:ℕ}:
  R-vZ<=CRb x a b R vZ:=Nat.le_add_right _ _
theorem G09 {x:L} {a b:L[X]} {R vZ:ℕ}:
  CRb x a b R vZ<=2*(R-vZ)+vZ+7/\(R<vZ ->CRb x a b R vZ=0):=by
 unfold CRb upW uiW
 split_ifs<;>omega
def uqw (x:L) (a b:L[X]) (R vZ B3F:ℕ):ℕ:=
 min (CRb x a b R vZ) ((R-vZ)+4*(R-vZ+34-B3F))
theorem RWQ {x:L} {a b:L[X]} {R vZ B3F:ℕ}:
  R-vZ<=uqw x a b R vZ B3F:=le_min Rkp (Nat.le_add_right _ _)
theorem M1R {x:L} {a b:L[X]} {R vZ B3F cost:ℕ} (h:cost<=vZ):
  uqw x a b R vZ B3F<=CRb x a b R cost:=
 (min_le_left _ _).trans (Rld h)
theorem SLC {x:L} {a b:L[X]} {R vZ B3F EIt MO:ℕ}
  (d:EIt<=B3F) (f:MO+34<=vZ+EIt) (e:MO<=R):
  uqw x a b R vZ B3F-EIt+5*MO<=5*R:=by
 by_cases h:R<vZ
 .rw[uqw,(G09).2 h]
  omega
 unfold uqw
 omega
end
section
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
section
theorem M47 {R A B U:ℕ} (h:5*U<=4*R+25) (u:3*U<=2*R+4*B+2*A+11):
  5*U+uiW R A B<=4*R+25:=by unfold uiW;omega
namespace Curve.Aps
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Aps g B) (f:Factors g m)
theorem O9A (s:g.AAw B) (i:Fin 4):
  3*s.MO B (m.dist s.P (f.θ i))<=2*f.F i+((AAw.b g B:ℝ)+2):=by
 rcases (m.D1D s.P (f.θ i)).eq_or_lt with z|pos
 .rw[<-z,s.HUZ];linarith [f.DpL i,Nat.cast_nonneg (α:=ℝ) (AAw.b g B)]
 linarith [s.Itv pos.le,f.APy s i pos]
theorem Eth:f.V<=(g.a.rootMultiplicity 0:ℝ):=by
 apply f.Kw.trans
 split_ifs<;>first |exact le_rfl|positivity
theorem M3i (i:Fin 4):
  3*(∑j∈Finset.range B,p.root m (f.θ i) j)<=2*f.F i+((AAw.b g B:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 .obtain ⟨t,_,BNv⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (O9A f t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>BNv s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.DpL i,Nat.cast_nonneg (α:=ℝ) (AAw.b g B)]
theorem S21:
  3*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=2*(∑i,f.F i)+4*(AAw.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2)]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.M3i f i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
theorem S2y:
  3*(∑j∈Finset.range B,p.X7 f j)<=2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(AAw.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
 have t:=f.Hgf p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  .exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.Eqa f j),Finset.sum_add_distrib,f.many]
 have u:=p.S21 f
 unfold Factors.F at u
 linarith [Eth f]
include f in
theorem RjI [Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+upW 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have yL:=p.budget f
 unfold upW
 split_ifs with bn
 .simpa using yL
 apply M47 yL
 have hb:AAw.b g B=g.b.rootMultiplicity 0:=by simp[AAw.b,BwZ,bn]
 rw[<-hb]
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)<=3 by norm_num)).trans (p.S2y f)
 unfold E at h
 exact_mod_cast h
theorem Rih (e:p.Empty) (pf:AE8 g.f n) (hn:n<=AAw.b g B+2) (i:Fin 4):
  3*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))<=2*f.F i+((AAw.b g B:ℝ)+2):=by
 rcases (m.HUU (f.θ i)).eq_or_lt with z|h
 .rw[<-z,mul_zero,add_zero];exact p.M3i f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[D1G ((m.Ibu _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)<=(AAw.b g B:ℝ)+2:=by
  exact (mul_le_of_le_one_right (by positivity) (m.GUV _)).trans (by exact_mod_cast hn)
 have c:=(m.IAX _ _ pf h).bound (f.fn i)
 unfold Factors.F
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
theorem Rik (e:p.Empty) (pf:AE8 g.f n) (hn:n<=AAw.b g B+2):
  3*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))<=2*(∑i,f.F i)+4*(AAw.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2),Finset.mul_sum (a:=(n:ℝ)),<-Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.Rih f e pf hn i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith [Eth f]
include f in
theorem Rjv [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:AE8 g.f n)
  (ph:AE8 g.h n) (t:n<=5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+upW 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have yL:=p.Rju f e hn pf ph t
 unfold upW
 split_ifs with bn
 .simpa using yL
 apply M47 yL
 have hb:AAw.b g B=g.b.rootMultiplicity 0:=by simp[AAw.b,BwZ,bn]
 rw[<-hb]
 have H:(3:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)<=2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(AAw.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
  have d:=p.Idu f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V<=4*f.V+1:=by
   rw[Finset.sum_ite_eq']
   split_ifs
   .exact d
   have z:0<=∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.Eqa f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have hc:=EGw ph 2
  have he:g.h.coeff 2=g.b:=by
   simp only[Curve.h,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
   norm_num
  rw[he] at hc
  have bnd:=(CCw bn).mp hc
  have u:=p.Rik f e pf (by omega)
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.HUg hn ph) (show (0:ℝ)<=n by positivity)
  linarith [Eth f]
 unfold E at H
 exact_mod_cast H
end Curve.Aps
namespace Curve
def uct (g:Curve L) (B O:ℕ):Prop:=
 ∀s:g.AAw B,s.r<=O\/s.r+AAw.b g B<=2*O\/s.d<O
def uzP (g:Curve L):ℕ:=
 if g.b=0 then g.a.rootMultiplicity 0 else min (g.a.rootMultiplicity 0) (g.b.rootMultiplicity 0)
def Es0 (g:Curve L) (n B bon:ℕ):Prop:=
 bon<=upW 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b \/
 (uct g B 0/\n<=2/\bon<=4*(resultant g.f g.h 5 4).rootMultiplicity 0) \/
 ∃O:ℕ,n<=O+1/\uct g B O/\
 2*bon+20*O+15*uzP g<=3*(resultant g.f g.h 5 4).rootMultiplicity 0+20+(if g.a.rootMultiplicity 0≠1 then 10 else 0)
namespace Aps
variable {g:Curve L} {m:Measure L} {B n bon O:ℕ} (p:Aps g B) (f:Factors g m)
variable (lit:uct g B O)
include lit
omit lit in
theorem M1k (s:uct g B 0):
  (∑j∈Finset.range B,∑t∈p.S j,(t.m j)^2)=0:=by
 apply Finset.sum_eq_zero
 intro j _
 apply Finset.sum_eq_zero
 intro t _
 have h:=s t
 have a:=t.leR (j+1)
 have v:t.m j=0:=by unfold AAw.m;omega
 rw[v];decide
theorem O9B (s:g.AAw B) (i:Fin 4):
  2*s.MO B (m.dist s.P (f.θ i))<=f.F i+((O:ℝ)+1):=by
 rcases (m.D1D s.P (f.θ i)).eq_or_lt with z|pos
 .rw[<-z,s.HUZ];linarith [f.DpL i,Nat.cast_nonneg (α:=ℝ) O]
 have v:=f.APy s i pos
 rcases lit s with h|h|h
 .linarith [s.Itx pos.le,Nat.cast_le (α:=ℝ) |>.mpr h]
 .have k:(s.r:ℝ)+(AAw.b g B:ℝ)<=2*(O:ℝ):=by exact_mod_cast h
  linarith [s.Itx pos.le,s.Itv pos.le]
 .have k:(s.d:ℝ)+1<=(O:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
  linarith [s.Itw pos.le]
theorem M3j (i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)<=f.F i+((O:ℝ)+1):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 .obtain ⟨t,_,BNv⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (O9B f lit t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>BNv s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.DpL i,Nat.cast_nonneg (α:=ℝ) O]
theorem Rij (e:p.Empty) (pf:AE8 g.f n) (hn:n<=O+1) (i:Fin 4):
  2*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))<=f.F i+((O:ℝ)+1):=by
 rcases (m.HUU (f.θ i)).eq_or_lt with z|h
 .rw[<-z,mul_zero,add_zero];exact p.M3j f lit i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[D1G ((m.Ibu _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)<=(O:ℝ)+1:=by
  exact (mul_le_of_le_one_right (by positivity) (m.GUV _)).trans (by exact_mod_cast hn)
 have c:=(m.IAX _ _ pf h).bound (f.fn i)
 unfold Factors.F
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
theorem Ril (e:p.Empty) (pf:AE8 g.f n) (hn:n<=O+1):
  2*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))<=(∑i,f.F i)+4*(O:ℝ)+4:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=(n:ℝ)),<-Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.Rij f lit e pf hn i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith [Eth f]
def uvt (g:Curve L):ℕ:=if g.a.rootMultiplicity 0≠1 then 0 else 1
include f
omit lit in
theorem JnC:
  (∑t∈p.S 0,(t.m 0:ℝ)*f.V)<=4*f.V+(uvt g:ℝ):=by
 unfold uvt
 split_ifs with hnz
 .by_cases az:g.a.rootMultiplicity 0=0
  .have k:=Eth f
   rw[az,Nat.cast_zero] at k
   have vz:=le_antisymm k f.zero
   simp[vz]
  have high:1<g.a.rootMultiplicity 0:=by omega
  have h:(∑t∈p.S 0,(t.m 0:ℝ))<=(g.CWd:ℝ):=by
   exact_mod_cast Curve.AAw.EW3 p.hp (p.S 0) (p.row 0).inj
  rw[<-Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right h f.zero).trans
  simp [Curve.CWd,high]
 simpa using f.Hgf p.hp (p.S 0) (p.row 0).inj
omit lit in
theorem O8X (e:p.Empty) (pf:AE8 g.f n) (ph:AE8 g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V<=4*f.V+(uvt g:ℝ):=by
 unfold uvt
 split_ifs with hnz
 .by_cases az:g.a.rootMultiplicity 0=0
  .have k:=Eth f
   rw[az,Nat.cast_zero] at k
   have vz:=le_antisymm k f.zero
   simp[vz]
  have high:1<g.a.rootMultiplicity 0:=by omega
  have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)<=(g.CWd:ℝ):=by exact_mod_cast p.LJ9 e pf ph
  rw[<-Finset.sum_mul,<-add_mul]
  apply (mul_le_mul_of_nonneg_right h f.zero).trans
  simp [Curve.CWd,high]
 simpa using p.Idu f e pf ph
omit lit in
theorem LWF:f.V<=(uzP g:ℝ):=by
 have va:=Eth f
 unfold uzP
 split_ifs with hb
 .exact va
 rw[Nat.cast_min]
 refine le_min va ?_
 by_contra! KG
 let n:=g.b.rootMultiplicity 0+1
 have van:MG g.a n:=by
  by_cases ha:g.a=0
  .rw[ha];exact dvd_zero _
  apply (CCw ha).mpr
  exact Nat.succ_le_of_lt (by exact_mod_cast KG.trans_le va)
 have step (P:L[X]):MG (g.h.eval P) n:=by
  by_cases hp:g.h.eval P=0
  .rw[hp];exact dvd_zero _
  have cmp:(g.b.rootMultiplicity 0:ℝ)<((g.h.eval P).rootMultiplicity 0:ℝ):=by
   rw[f.val P hp]
   exact KG.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>le_max_left _ _)))
  exact (CCw hp).mpr (Nat.succ_le_of_lt (by exact_mod_cast cmp))
 have hs:=step 1
 have hz:=step 0
 rw[g.Fow] at hs hz
 simp only[one_pow,mul_one,zero_pow (by decide:4≠0),zero_pow (by decide:2≠0),mul_zero,zero_add] at hs hz
 have bp:MG g.b n:=by
  unfold MG at*
  convert dvd_sub (dvd_sub hs hz) van using 1<;>ring
 exact (Nat.not_succ_le_self _) ((CCw hb).mp bp)
omit lit in
theorem MtN [Infinite L] (SP:Es0 g n B bon):
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+bon<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases SP with yL|⟨a,b,c⟩|⟨O,no,lit,cost⟩
 .have:=p.RjI f;omega
 .rw[p.M1k a];omega
 have total:2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=(∑i,f.F i)+4*(O:ℝ)+4:=by
  rw[Finset.sum_comm]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.M3j f lit i)
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
  norm_num at z
  linarith
 have H:(2:ℝ)*(∑j∈Finset.range B,p.E j)<=((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(uzP g:ℝ)+4+2*(uvt g:ℝ):=by
  have z:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.Eqa f j),Finset.sum_add_distrib] at z
  rw[f.many]
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+(uvt g:ℝ):=by
   rw[Finset.sum_ite_eq']
   split_ifs
   .exact p.JnC f
   linarith [f.zero,Nat.cast_nonneg (α:=ℝ) (uvt g)]
  unfold Factors.F at total
  linarith [LWF f]
 unfold E at H
 have bound:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)<=(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*uzP g+4+2*uvt g:=by exact_mod_cast H
 unfold uvt at bound
 split_ifs at bound cost<;>omega
omit lit in
theorem Rjw [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:AE8 g.f n)
  (ph:AE8 g.h n) (t:n<=5) (SP:Es0 g n B bon):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+bon<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases SP with yL|⟨a,b,c⟩|⟨O,no,lit,cost⟩
 .have:=p.Rjv f e hn pf ph t;omega
 .rw[p.M1k a];have:=Nat.pow_le_pow_left b 2;omega
 have H:(2:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)<=((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(uzP g:ℝ)+4+2*(uvt g:ℝ):=by
  have d:=p.O8X f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V<=4*f.V+(uvt g:ℝ):=by
   rw[Finset.sum_ite_eq']
   split_ifs
   .exact d
   have z:0<=∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.Eqa f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have u:=p.Ril f lit e pf no
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.HUg hn ph) (show (0:ℝ)<=n by positivity)
  linarith [LWF f]
 unfold E at H
 have bound:2*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)<=(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*uzP g+4+2*uvt g:=by exact_mod_cast H
 unfold uvt at bound
 split_ifs at bound cost<;>omega
end Aps
end Curve
theorem PeE [Infinite L] (g:Curve L) (hp:g.Prim) (B:ℕ)
  (an:g.a≠0) (rn:resultant g.f g.h 5 4≠0) {bon:ℕ} (SP:Curve.Es0 g 0 B bon):
  ∃d:AL1 L,5*d.cost+10000^2*bon<=10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)/\
   ∀s:g.AAw B,d.APv s.P=10000*s.r/\d.count s.P<=s.r:=by
 obtain ⟨m,mz⟩:=uqR L
 obtain ⟨f⟩:=G1m g m mz an rn
 let p:=g.FtT B hp
 refine ⟨p.Bsr,?_,fun s=>⟨p.APv s,p.count s⟩⟩
 rw[p.cost,mul_left_comm,<-Nat.mul_add]
 exact Nat.mul_le_mul_left _ (p.MtN f SP)
end
section
def uoT (x:L) (R:ℕ) (a b v:L[X]):ℕ:=
 if 25<=R/\v≠0/\v.rootMultiplicity x+2<=b.rootMultiplicity x then
  (5*R-(20*v.rootMultiplicity x+15*a.rootMultiplicity x+50))/2 else 0
theorem Rr3 (x:L) (R:ℕ) (a b v:L[X]):uoT x R a b v<=5*R:=by
 unfold uoT
 split<;>omega
namespace Curve.Aps
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Aps g B) (f:Factors g m)
variable (vn:g.v≠0) (high:g.v.rootMultiplicity 0+2<=g.b.rootMultiplicity 0)
include vn high
theorem R9g (s:g.AAw B):s.d<=g.v.rootMultiplicity 0:=by
 let j:=g.v.rootMultiplicity 0
 have good:¬X^(j+1)∣g.v:=by
  simpa only [map_zero,sub_zero] using (rootMultiplicity_le_iff vn 0 j).mp le_rfl
 have h:X^(j+2)∣g.b*s.P:=by
  apply dvd_mul_of_dvd_left
  simpa only [map_zero,sub_zero] using (pow_dvd_pow (X-C (0:L)) high).trans (pow_rootMultiplicity_dvd g.b 0)
 have hd:X^(j+1)∣(g.b*s.P).derivative:=by
  obtain ⟨q,eq⟩:=h
  rw[eq,derivative_mul,derivative_pow,derivative_X,mul_one]
  apply dvd_add
  .exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _
  .exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 have nd:¬X^(j+1)∣g.D s.P:=by
  intro a
  apply good
  simpa only [D,add_sub_cancel_right] using dvd_sub a hd
 have dn:g.D s.P≠0:=fun z=>nd (by rw[z];exact dvd_zero _)
 rw[AAw.d,BwZ,ite_eq_right dn]
 apply (rootMultiplicity_le_iff dn 0 j).mpr
 simpa only [map_zero,sub_zero] using nd
theorem O0r (s:g.AAw B) (i:Fin 4):
  2*s.MO B (m.dist s.P (f.θ i))<=f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 rcases (m.D1D s.P (f.θ i)).eq_or_lt with z|pos
 .rw[<-z,s.HUZ];linarith [f.DpL i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
 have h:(s.d:ℝ)<=g.v.rootMultiplicity 0:=by exact_mod_cast R9g vn high s
 linarith [s.Itw pos.le,f.APy s i pos]
theorem SjJ (i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)<=f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 .obtain ⟨t,_,BNv⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (O0r f vn high t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>BNv s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.DpL i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
theorem S2w:
  2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=(∑i,f.F i)+4*(g.v.rootMultiplicity 0:ℝ)+8:=by
 rw[Finset.sum_comm]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.SjJ f vn high i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
theorem S2z:
  2*(∑j∈Finset.range B,p.X7 f j)<=((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)
   +4*(g.v.rootMultiplicity 0:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+10:=by
 have t:=f.Hgf p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  .exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.Eqa f j),Finset.sum_add_distrib,f.many]
 have u:=p.S2w f vn high
 unfold Factors.F at u
 linarith [Eth f]
omit vn high in
include f in
theorem Rjt [Infinite L] (Qm:25<=(resultant g.f g.h 5 4).rootMultiplicity 0):
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+uoT 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v<=
   5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 unfold uoT
 split
 .next valid=>
  have ht:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)<=2 by norm_num)).trans
   (p.S2z f valid.2.1 valid.2.2)
  unfold E at ht
  have h:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)<=(resultant g.f g.h 5 4).rootMultiplicity 0+
    4*g.v.rootMultiplicity 0+3*g.a.rootMultiplicity 0+10:=by exact_mod_cast ht
  have:=p.budget f
  omega
 have:=p.budget f
 omega
end Curve.Aps
theorem O3q [Infinite L] (g:Curve L) (hp:g.Prim) (B:ℕ)
  (an:g.a≠0) (rn:resultant g.f g.h 5 4≠0) (Qm:25<=(resultant g.f g.h 5 4).rootMultiplicity 0):
  ∃d:AL1 L,d.cost+20000000*uoT 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v<=
    10000^2*(resultant g.f g.h 5 4).rootMultiplicity 0/\
   ∀s:g.AAw B,d.APv s.P=10000*s.r/\d.count s.P<=s.r:=by
 obtain ⟨m,mz⟩:=uqR L
 obtain ⟨f⟩:=G1m g m mz an rn
 let p:=g.FtT B hp
 refine ⟨p.Bsr,?_,fun s=>⟨p.APv s,p.count s⟩⟩
 rw[p.cost,show (10000:ℕ)^2=20000000*5 from by decide]
 have:=p.Rjt f Qm
 omega
end
namespace Curve
section
variable {g:Curve L} {n B:ℕ} (a:Core g n) (p:Aps g B)
def Ya (p:Aps g B) (n w:ℕ):ℕ:=if [0]∈p.Bsr.keys then w else 10000*n+w
def singleton (L:Type) [Field L] (v:ℕ) (h:10000<=v/\5∣v):AL1 L:=
 ⟨{[0]},fun _=>v,by simp,fun _ _=>h⟩
private theorem K9 (p:Aps g B) (n w:ℕ) (hw:10000<=w/\5∣w):10000<=Ya p n w/\5∣Ya p n w:=by
 unfold Ya
 split_ifs
 .exact hw
 .exact ⟨by omega,dvd_add ⟨2000*n,by ring⟩ hw.2⟩
def Ov (p:Aps g B) (n w:ℕ) (hw:10000<=w/\5∣w):AL1 L:=
 p.Bsr.Bjr (singleton L (Ya p n w) (K9 p n w hw))
variable (w:ℕ) (hw:10000<=w/\5∣w)
theorem LIF:[0]∈(Ov p n w hw).keys:=
 Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
include a in
theorem LJo:(Ov p n w hw).wt [0]=10000*n+w:=by
 by_cases z:[0]∈p.Bsr.keys
 .simp[Ov,AL1.Bjr,singleton,Ya,z,a.Ie9 p z]
 simp[Ov,AL1.Bjr,singleton,Ya,z]
theorem Rjl (z:L) (v:[0,z]∈(Ov p n w hw).keys):
  [0,z]∈p.Bsr.keys/\(Ov p n w hw).wt [0,z]=p.Bsr.wt [0,z]:=by
 have h:[0,z]∈p.Bsr.keys:=by simpa [Ov,AL1.Bjr,singleton] using v
 exact ⟨h,by simp[Ov,AL1.Bjr,singleton,h]⟩
include a in
theorem LG9 (s:g.AAw B):
  (Ov p n w hw).APv s.P=10000*s.r+(if s.P.eval 0=0 then w else 0)/\
  (Ov p n w hw).count s.P+(if s.P.eval 0=0 then n else 0)<=
   s.r+(if s.P.eval 0=0 then 1 else 0):=by
 have k:=p.count s
 constructor
 .rw[Ov,AL1.u49,p.APv]
  simp only[singleton,AL1.APv,Finset.sum_singleton,Core.single]
  split_ifs with z
  .by_cases h:0<n
   .rw[Ya,ite_eq_left (a.head_mem p s z h)]
   unfold Ya;split_ifs<;>omega
  rfl
 by_cases v:s.P.eval 0=0
 .by_cases h:0<n
  .have eq:(Ov p n w hw).keys=p.Bsr.keys:=by
    simp[Ov,AL1.Bjr,singleton,a.head_mem p s v h]
   rw[AL1.count,eq,ite_eq_left v,ite_eq_left v]
   exact a.Oea p s v h
  have q:=AL1.u48 p.Bsr (singleton L (Ya p n w) (K9 p n w hw)) s.P
  simp only[singleton,AL1.count,Finset.sum_singleton,Core.single] at q
  rw[Ov,ite_eq_left v,ite_eq_left v]
  simp only[AL1.count,singleton]
  rw[AL1.count] at k
  rw[ite_eq_left v] at q
  omega
 apply le_trans (Nat.add_le_add_right (AL1.u48 _ _ _) _)
 simp only[singleton,AL1.count,Finset.sum_singleton,Core.single,ite_eq_right v,add_zero]
 exact k
include a in
theorem LG8 [Infinite L] (hn:g.h≠0) (m:Measure L) (f:Factors g m) {bon:ℕ} (Dn8:Es0 g n B bon):
  5*(Ov p n w hw).cost+10000^2*bon<=
   10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w)):=by
 rw[Ov,AL1.u7x,p.cost]
 have z:=p.MtN f Dn8
 simp only[singleton,AL1.cost,Finset.sum_singleton]
 by_cases h:[0]∈p.Bsr.keys
 .rw[ite_eq_left h,a.Ie9 p h,Ya,ite_eq_left h]
  linarith
 rw[ite_eq_right h,Ya,ite_eq_right h]
 by_cases b:n=0
 .rw[b];simp;linarith
 have e:p.Empty:=fun s k=>h (a.head_mem p s k (by omega))
 linarith [p.Rjw f e hn a.pf a.ph a.top Dn8]
end
section
variable {g:Curve L} {B:ℕ} (a:Core g 4)
include a in
theorem Ofh:
  ∃q:L[X],q≠0/\q.natDegree<=5/\
   ∀s:g.AAw B,s.P.eval 0=0->(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:AE8 (AqW g.f g.h) 5:=by
  intro i j ij
  rw[AqW,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=>simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=upL _ _ t
 have n:=uxE _ _ _ t (M5c a.pf a.ph a.ex) h
 exact ⟨_,n,uzK _ _ _ h,fun s v=>F9v s v (a.first s v) h⟩
def DUO (U:Finset L):AL1 L:=⟨U.image (fun z=>[0,z]),fun _=>10000,by
  intro k hk
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hk
  simp,fun _ _=>⟨by decide,by decide⟩⟩
theorem LSe (P:L[X]) (U:Finset L):
  (DUO U).APv P=(if P.eval 0=0/\P.coeff 1∈U then 10000 else 0)/\
  (DUO U).count P=(if P.eval 0=0/\P.coeff 1∈U then 1 else 0):=by
 have H (z:L):Arq [0,z] P↔P.eval 0=0/\P.coeff 1=z:=by
  rw[us6]
  simp only[Arq,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,u2w,zero_add]
  simp[eq_comm]
 have F:(DUO U).keys.filter (fun k=>Arq k P)=if P.eval 0=0/\P.coeff 1∈U then
  {[0,P.coeff 1]} else ∅:=by
  ext k
  rw[Finset.mem_filter]
  constructor
  .rintro ⟨hk,matchk⟩
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hk
   obtain ⟨eq,rfl⟩:=(H _).mp matchk
   rw[ite_eq_left ⟨eq,hz⟩]
   exact Finset.mem_singleton_self _
  .split_ifs with h
   .intro hk
    obtain rfl:=Finset.mem_singleton.mp hk
    exact ⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
   simp
 rw[AL1.APv,AL1.count,<-Finset.sum_filter,F,<-Finset.sum_filter,F]
 split_ifs<;>simp[DUO]
theorem OkW (d:AL1 L) (U:Finset L) (w:L->ℕ)
  (e:∀z∈U,(if [0,z]∈d.keys then d.wt [0,z] else 0)=10000*w z)
  (b:(∑z∈U,(w z+1))<=5):
  (d.Bjr (DUO U)).cost<=d.cost+10000^2*9:=by
 have inj:Function.Injective (fun z:L=>[0,z]):=by simp[Function.Injective]
 have first:(DUO U).cost=U.card*10000^2:=by
  simp only[AL1.cost,DUO]
  rw[Finset.sum_const,Finset.card_image_of_injective U inj,smul_eq_mul]
 have AFX:(∑k∈(DUO U).keys,if k∈d.keys then d.wt k*(DUO U).wt k else 0)=
  10000^2*∑z∈U,w z:=by
  rw[DUO,Finset.sum_image inj.injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have h:=e z hz
  change (if [0,z]∈d.keys then d.wt [0,z]*10000 else 0)=_
  split_ifs at*<;>omega
 rw[AL1.u7x,first,AFX]
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at b
 by_cases z:U=∅
 .simp[z]
 have:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
 omega
variable (p:Aps g B)
include a in
theorem Oj7 (d:AL1 L) (oY:∀z:L,[0,z]∈d.keys->
  [0,z]∈p.Bsr.keys/\d.wt [0,z]=p.Bsr.wt [0,z]):
  ∃U:Finset L,(∀s:g.AAw B,s.P.eval 0=0->s.P.coeff 1∈U)/\
   (d.Bjr (DUO U)).cost<=d.cost+10000^2*9:=by
 obtain ⟨q,qn,hq,h⟩:=Ofh (B:=B) a
 let U:=q.roots.toFinset
 let w:L->ℕ:=fun z=>if [0,z]∈d.keys then p.units [0,z] else 0
 have dvd (z:L) (v:z∈U):(X-C z)^(w z+1)∣q:=by
  unfold w
  split_ifs with j
  .obtain ⟨l,s,hs,k⟩:=p.mem (oY z j).1
   have u:l=1:=by simpa using congrArg List.length k
   subst l
   rw[<-k,p.Ice _ _ hs]
   have m:s.P.eval 0=0/\s.P.coeff 1=z:=by
    simpa [AAw.key,List.ofFn_succ,coeff_zero_eq_eval_zero] using k
   rw[<-m.2]
   exact h s m.1
  rw[zero_add,pow_one,dvd_iff_isRoot]
  exact (mem_roots qn).mp (Multiset.mem_toFinset.mp v)
 have pd:(∏z∈U,(X-C z)^(w z+1))∣q:=by
  apply Finset.prod_dvd_of_coprime _ dvd
  intro i _ j _ ne
  exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
 have Kw:=(natDegree_le_of_dvd pd qn).trans hq
 rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at Kw
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at Kw
 refine ⟨U,?_,OkW d U w ?_ Kw⟩
 .intro s e
  apply Multiset.mem_toFinset.mpr
  rw[mem_roots qn,<-dvd_iff_isRoot]
  exact dvd_trans (dvd_pow_self _ (by omega)) (h s e)
 intro z _
 unfold w
 split_ifs with v
 .rw[(oY z v).2];rfl
 simp
end
section
variable {g:Curve L}
theorem S1W (p:AE8 g.f 2) (q:AE8 g.h 2)
  (ex:¬AE8 g.f 3\/¬AE8 g.h 3):¬AE8 (AqW g.f g.h) 4:=by
 intro o
 have F0:(g.f.coeff 0).coeff 2=0:=by
  have r:=o 3 0 (by decide)
  rwa [AqW,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have F2:(g.f.coeff 2).coeff 0=0:=by
  have r:=o 1 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [AqW,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have F1:(g.f.coeff 1).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:AE8 g.f 3:=by
  intro i j ij
  by_cases v:i+j<2
  .exact p i j v
  have s:i+j=2:=by omega
  have hv:j<=2:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=1:=by omega;rw[d];exact F1)
 have H:AE8 g.h 3:=by
  intro i j ij
  have b:=o i (j+1) (by omega)
  rw[AqW,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=>simpa using b
  | succ i=>rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact ex.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ} (s:g.AAw B)
theorem Sxf (SP:s.P.eval 0=0) (first:s.m 0=2)
  {w:Nd L} (d:Afb (AqW g.f g.h)=C (X:L[X])^3*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain ⟨r,er⟩:=HDw SP
 have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:Azn (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=MwH s SP
  have n:s.M 2+2=3+(s.m 1+1):=by
   have m:=s.step 1
   change s.M 1+s.m 1=s.M 2 at m
   have a:=s.step 0
   rw[s.zero,first,zero_add] at a
   change 2=s.M 1 at a
   omega
  have h:=congrArg (fun z:Nd L=>z.comp (C r+C X*X)) d
  change ((AqW g.f g.h).comp (C X*X)).comp _=_ at h
  rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h
  rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[Azn,pow_add] at H
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have eu:r=C (s.P.coeff 1)+X*CRC r:=by rw[<-c];exact GAd r
 have t:Azn (Afb (VZ 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (CRC r))
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have eq:C r+C X*(X-C (CRC r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*Nd L) eu
   rw[map_add,map_mul] at z
   rw[z];ring
  rw[eq] at a
  have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold Afb VZ
  rw[e,Polynomial.map_id,coe_compRingHom]
  dsimp only
  rw[comp_assoc,add_comp,C_comp,X_comp]
  exact a
 exact Jjl _ _ _ t.ord
variable (a:Core g 2)
include a in
theorem Swm:
  ∃q:L[X],q≠0/\q.natDegree<=3/\
   ∀s:g.AAw B,s.P.eval 0=0->(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:AE8 (AqW g.f g.h) 3:=by
  intro i j ij
  rw[AqW,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=>simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=upL _ _ t
 have n:=uxE _ _ _ t (S1W a.pf a.ph a.ex) h
 refine ⟨_,n,?_,fun s v=>Sxf s v (a.first s v) h⟩
 exact uzK _ _ _ h
include a in
theorem M5X (S:Finset (g.AAw B)) (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.AAw B=>s.key 1) ↑S):
  (∑s∈S,(s.m 1+1))<=3:=by
  obtain ⟨q,qn,hq,dvd⟩:=Swm (B:=B) a
  have one (s t:g.AAw B) (hs:s∈S) (ht:t∈S) (ne:s≠t):
    s.P.coeff 1≠t.P.coeff 1:=by
   intro eq
   apply ne
   apply inj hs ht
   simp[AAw.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s hs,z t ht,eq]
  have pd:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
   apply Finset.prod_dvd_of_coprime _ (fun s hs=>dvd s (z s hs))
   intro i hi j hj ne
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (one i j hi hj ne)))).pow
  have Kw:=(natDegree_le_of_dvd pd qn).trans hq
  rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at Kw
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using Kw
end
end Curve
end
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Curve
variable {g:Curve L} {B n:ℕ} (a:Core g n) (p:Aps g B) (w:ℕ) (hw:10000<=w/\5∣w)
  (m:Measure L) (f:Factors g m) [Infinite L]
def Ink (g:Curve L) (n B w bon:ℕ):Prop:=
 ∃d:AL1 L,5*d.cost+10000^2*bon<=
  10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w))/\
  [0]∈d.keys/\d.wt [0]=10000*n+w/\
  ∀s:g.AAw B,d.APv s.P=10000*s.r+(if s.P.eval 0=0 then w else 0)/\
   d.count s.P+(if s.P.eval 0=0 then n else 0)<=s.r+(if s.P.eval 0=0 then 1 else 0)
include a p hw f in
theorem ink (hn:g.h≠0) {bon:ℕ} (Dn8:Es0 g n B bon):Ink g n B w bon:=
 ⟨Ov p n w hw,LG8 a p w hw hn m f Dn8,LIF p w hw,LJo a p w hw,LG9 a p w hw⟩
theorem Pjn (t:Core g 4) (hp:g.Prim) (B:ℕ) (hn:g.h≠0) (m:Measure L) (f:Factors g m) {bon:ℕ} (Dn8:Es0 g 4 B bon):
  ∃d:AL1 L,5*d.cost+10000^2*bon<=10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+
   5*(30500^2+2*(10000*4*30500))+5*(10000^2*9)/\
   [0]∈d.keys/\d.wt [0]=70500/\
   ∀s:g.AAw B,d.APv s.P=10000*s.r+(if s.P.eval 0=0 then 40500 else 0)/\
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)<=s.r:=by
 let p:=g.FtT B hp
 let d:=Ov p 4 30500 ⟨by decide,by decide⟩
 obtain ⟨U,cover,c⟩:=Oj7 t p d (fun z hz=>Rjl p _ _ z hz)
 have yL:[0]∈d.keys:=LIF p _ _
 have val:d.wt [0]=70500:=LJo t p _ _
 refine ⟨d.Bjr (DUO U),?_,Finset.mem_union.mpr (Or.inl yL),?_,?_⟩
 .have u:=LG8 t p 30500 (by decide) hn m f Dn8
  unfold d at c ⊢
  omega
 .simp[AL1.Bjr,yL,val,DUO]
 intro s
 have b:=LG9 t p 30500 (by decide) s
 change d.APv _=_/\d.count _+_<=_ at b
 have k:=AL1.u48 d (DUO U) s.P
 rw[AL1.u49,b.1,(LSe s.P U).1]
 rw[(LSe s.P U).2] at k
 by_cases v:s.P.eval 0=0
 .simp only[v,true_and,cover s v,ite_true] at b k ⊢
  omega
 simp[v] at b k ⊢
 exact k.trans b.2
end Curve
def SK (d:AL1 L) (n r e:ℕ):Prop:=
 5*(d.cost+3050000000*(if n=0 then 1 else 0)+1420000000*(if n=1\/n=2 then 1 else 0))+10000^2*(e+(if n=3 then 8 else 0))<=
 10000^2*(4*r+45+21*(if n<=2 then 1 else 0))+5*(3870250000+3229750000*(if n=5 then 1 else 0))
theorem O9r {e:ℕ} (d:AL1 L) (n r:ℕ) (nn:n<=3)
  (b:5*d.cost+10000^2*e<=10000^2*(4*r+25)+5*(40500^2+2*(10000*n*40500))):SK d n r e:=by
 interval_cases n<;>norm_num[SK] at*<;>omega
theorem SL3 (b q y r:ℕ) (v:q^2+8*b*q+5*b^2=y):
  b^2*(4*r+25)+5*(q^2+2*(b*4*q))+5*(b^2*9)=
  b^2*(4*r+45)+5*y:=by rw[<-v];ring
theorem O9s {e:ℕ} (d:AL1 L) (r:ℕ)
  (b:5*d.cost+10000^2*e<=10000^2*(4*r+25)+5*(30500^2+2*(10000*4*30500))+5*(10000^2*9)):
  SK d 4 r e:=by
 simp only[SK,show ¬(4:ℕ)=3 by decide,show ¬(4:ℕ)=0 by decide,show ¬((4:ℕ)=1\/4=2) by decide,show ¬(4:ℕ)<=2 by decide,
  ite_false,mul_zero,add_zero]
 apply le_trans b
 rw[ite_eq_right (by decide:(4:ℕ)≠5),mul_zero,add_zero]
 exact (SL3 10000 30500 3870250000 r (by decide)).le
theorem O9t {e:ℕ} (d:AL1 L) (r:ℕ)
  (b:5*d.cost+10000^2*e<=10000^2*(4*r+25)+5*(50000^2+2*(10000*5*50000))):
  SK d 5 r e:=by
 simp only[SK,show ¬(5:ℕ)=0 by decide,show ¬((5:ℕ)=1\/5=2) by decide,show ¬(5:ℕ)<=2 by decide,
  ite_false,mul_zero,add_zero]
 apply le_trans b
 apply le_of_eq
 norm_num
 ring
theorem MEA (n t r:ℕ) (v:Prop) [Decidable v] (l:n<=3\/n=5)
  (b:t+(if v then n else 0)<=r+(if v then 1 else 0)):
  t+(if v then 2 else 0)<=r+(if n<=2 then 4 else 0):=by
 split_ifs at*<;>omega
theorem Curve.mint [Infinite L] (g:Curve L) (n B:ℕ) (a:g.Core n) (hp:g.Prim) (an:g.a≠0)
  (rn:resultant g.f g.h 5 4≠0) {bon:ℕ} (Dn8:Curve.Es0 g n B bon):
  ∃d:AL1 L,SK d n ((resultant g.f g.h 5 4).rootMultiplicity 0) (bon)/\
   (3<=n->n<=4->[0]∈d.keys/\d.wt [0]=70500)/\
   (n=5->[0]∈d.keys/\d.wt [0]=100000)/\
   (1<=n->n<=2->[0]∈d.keys/\40500<=d.wt [0])/\
   ∀s:g.AAw B,d.APv s.P=10000*s.r+(if s.P.eval 0=0 then (if n=5 then 50000 else 40500) else 0)/\
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)<=s.r+(if n<=2 then 4 else 0):=by
 obtain ⟨m,mz⟩:=uqR L
 obtain ⟨f⟩:=G1m g m mz an rn
 have hn:g.h≠0:=by intro z;apply rn;rw[z,resultant_zero_right];simp
 let p:=g.FtT B hp
 by_cases e:n=4
 .subst n
  obtain ⟨d,c,k,w,j⟩:=Pjn a hp B hn m f Dn8
  refine ⟨d,?_,fun _ _=>⟨k,w⟩,fun h=>False.elim ((by decide:(4:ℕ)≠5) h),fun _ h=>False.elim ((by decide:¬(4:ℕ)<=2) h),?_⟩
  .exact O9s d _ c
  intro s
  simpa using j s
 by_cases h:n=5
 .subst n
  obtain ⟨d,c,k,w,j⟩:=ink a p 50000 ⟨by decide,by decide⟩ m f hn Dn8
  refine ⟨d,?_,fun _ l=>False.elim ((by decide:¬(5:ℕ)<=4) l),fun _=>⟨k,w⟩,fun _ l=>False.elim ((by decide:¬(5:ℕ)<=2) l),?_⟩
  .exact O9t d _ c
  intro s
  obtain ⟨v,u⟩:=j s
  exact ⟨v,MEA 5 _ _ _ (Or.inr rfl) u⟩
 obtain ⟨d,c,k,w,j⟩:=ink a p 40500 ⟨by decide,by decide⟩ m f hn Dn8
 have top:=a.top
 refine ⟨d,?_,?_,fun hn5=>False.elim (h hn5),fun _ _=>⟨k,by omega⟩,?_⟩
 .exact O9r d n _ (by omega) c
 .intro l hi
  have e:n=3:=by omega
  rw[e] at w
  exact ⟨k,w⟩
 intro s
 obtain ⟨v,u⟩:=j s
 rw[ite_eq_right h]
 exact ⟨v,MEA _ _ _ _ (Or.inl (by omega)) u⟩
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end UnitFourthJetMint49
